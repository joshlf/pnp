/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
import PNP.GM07SuccinctCellProbeCore
import PNP.MNSW98CellProbePredecessorTheorem

/-!
# Static Cell-Probe Lower Bounds for Random Access to Grammar-Compressed Strings (`Verbin–Yu 2013`)

This module formalizes the static cell-probe lower bound for random access to Straight-Line Program
(SLP) grammar-compressed strings via Lopsided Set Disjointness (`LSD`), constructs an explicit
piecewise-run SLP compiler from Colored Predecessor Search to SLP random access, and proves the
necessity of the Word-RAM `w = Θ(log N)` word-size hypothesis via an explicit `1`-cell, `1`-probe
large-word counterexample:

1. **Asymmetric Communication Lower Bound for Lopsided Set Disjointness (`LSD`, `Verbin–Yu 2013`):**
   - Formalizes bit-budgeted two-party asymmetric communication trees (`AsymTree X Y A a b`) and
     proves the row/column leaf-sum inequalities `∑_ℓ |R_ℓ| ≤ 2 ^ b * |R|` and
     `∑_ℓ |C_ℓ| ≤ 2 ^ a * |C|`.
   - Defines `lsdDisjoint K m` (`Alice: Fin K → Fin (2 * m)`,
     `Bob: Fin K → {S ⊆ Fin (2 * m) : |S| = m}`).
   - Proves Pascal's central halving identity `2 * C(2m - 1, m) = C(2m, m)`, coordinate binomial
     decay `2 ^ r * C(2m - r, m) ≤ C(2m, m)`, and a `Classical.choice`-free integer Bernoulli /
     AM-GM inequality `K ^ K * ∏ s_j ≤ (∑ s_j) ^ K`, establishing the unconditional asymmetric
     communication lower bound (`vy13_lsd_asymmetric_comm_lb`):
     `(K * (2 * m)) ^ K ≤ 2 ^ (K + a + 2) * (K + b + 1) ^ K`,
     together with its randomized public-coin extension (`vy13_lsd_asymmetric_rand_comm_lb`).
2. **Batch `K`-Query Cell-Probe Simulation & `Ω(log N / log log N)` Word-RAM Lower Bound:**
   - Following Elad Verbin and Wei Yu, *Data Structure Lower Bounds on Random Access to
     Grammar-Compressed Strings*, *Proceedings of CPM 2013*, LNCS 7922, pp. 247–258 (2013),
     `doi:10.1007/978-3-642-38905-4_24`, simulates `K` parallel adaptive queries of a `t`-probe
     `SuccinctDS` (`s` cells of `w`-bit words) by transmitting unordered `≤ K`-sublists of `Fin s`
     in each round (`vy13_batch_cell_probe_to_asymTree`).
   - Proves the elementary unordered-sublist counting bounds `∑_{i=0}^K C(s, i) ≤ C(s + K, K)` and
     `K ^ K * C(s + K, K) ≤ (3 * (s + K)) ^ K`, yielding the unconditional batch cell-probe
     trade-off (`vy13_batch_lsd_cell_probe_lb`):
     `2 * m ≤ 8 * (6 * (s / K + 2)) ^ t * (t * w + 2)`.
   - Introduces the explicit Word-RAM word-size regime predicate `WordSizeThetaLogN c_lo c_hi N w`
     (`w = Θ(log N)`) and derives the `Ω(log N / log log N)` probe lower bound
     (`vy13_word_ram_log_over_loglog_lb`) matching the `O(log N)` upper bounds of
     `BLRSSW 2015` (`doi:10.1137/130936889`) and `GJL 2021` (`doi:10.1145/3457389`) up to
     `log log N`.
3. **Constructive Colored-Predecessor-to-SLP Compiler & Unconditional Randomized SLP Lower Bound:**
   - Builds an executable run-length SLP compiler `colorPredToSLP` turning every `S : ColorDB m ℓ`
     into an acyclic `SLP Bool` of length `N = 2 ^ ℓ` and grammar size `g ≤ (m + 3) * (ℓ + 2)`
     whose character at index `x` equals `colorPredFn m ℓ x S` identically (`colorPredToSLP_spec`).
   - Chains `colorPredToSLP` directly into `colorPred_asymComm_round_elim_lb` to establish an
     unconditional single-query randomized (`error ≤ 1 / 6`) and deterministic `SuccinctDS`
     cell-probe lower bound on `SLPRandomAccessFamily` (`vy13_unconditional_slp_cell_probe_rand_lb`,
     `vy13_unconditional_slp_succinctDS_lb`).
4. **Word-Size Guard Necessity (`n ≤ w ⟹ s = 1, t = 1` Counterexample) & Concrete `decide` Witnesses:**
   - Constructs an explicit `1`-cell, `1`-probe `SuccinctDS`
     (`vy13_large_word_size_one_probe_counterexample`) packing all `n` uncompressed bits into a
     single `w`-bit cell whenever `n ≤ w` (`w = Ω(n)`), proving formally that the `w = O(log N)`
     word-size upper bound in `WordSizeThetaLogN` is strictly necessary
     (`vy13_word_size_guard_dichotomy`), plus concrete `decide` witnesses.

## Prior-Art Credit

This module builds on the live `GM07SuccinctCellProbeCore` and `MNSW98CellProbePredecessorTheorem`
infrastructure and credits `https://github.com/google-deepmind/formal-papers` (`CellProbe.lean` and
`StaticCellProbe.lean`) for complementary formalizations of static cell-probe models.
-/

set_option autoImplicit false

namespace PNP.VY13CompressedRandomAccessCellProbeTheorem

open scoped BigOperators
open PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
open PNP.GM07SuccinctCellProbeCore
open PNP.MNSW98AsymmetricCommCore
open PNP.MNSW98RoundEliminationCore
open PNP.MNSW98CellProbePredecessorTheorem

/-! ## Section 1: Asymmetric Communication Lower Bound for Lopsided Set Disjointness (`LSD`) -/

/-- Bit-budgeted two-party asymmetric communication tree where Alice sends at most `a` bits and
Bob sends at most `b` bits along every root-to-leaf execution path. -/
inductive AsymTree (X Y A : Type) : Nat → Nat → Type where
  | leaf {a b : Nat} (ans : A) : AsymTree X Y A a b
  | alice {a b : Nat} (bit : X → Bool) (next : Bool → AsymTree X Y A a b) :
      AsymTree X Y A (a + 1) b
  | bob {a b : Nat} (bit : Y → Bool) (next : Bool → AsymTree X Y A a b) :
      AsymTree X Y A a (b + 1)

/-- Evaluate an `AsymTree` on an input pair `(x, y)`. -/
def AsymTree.eval {X Y A : Type} : ∀ {a b : Nat}, AsymTree X Y A a b → X → Y → A
  | _, _, .leaf ans, _, _ => ans
  | _, _, .alice bit next, x, y => (next (bit x)).eval x y
  | _, _, .bob bit next, x, y => (next (bit y)).eval x y

/-- Post-compose leaf outputs of an `AsymTree` with `f : A → B`. -/
def AsymTree.map {X Y A B : Type} (f : A → B) :
    ∀ {a b : Nat}, AsymTree X Y A a b → AsymTree X Y B a b
  | _, _, .leaf ans => .leaf (f ans)
  | _, _, .alice bit next => .alice bit (fun u => (next u).map f)
  | _, _, .bob bit next => .bob bit (fun u => (next u).map f)

/-- Mapping leaves commutes with `AsymTree.eval`. -/
theorem AsymTree.eval_map {X Y A B : Type} (f : A → B) :
    ∀ {a b : Nat} (T : AsymTree X Y A a b) (x : X) (y : Y),
      (T.map f).eval x y = f (T.eval x y)
  | _, _, .leaf _, _, _ => rfl
  | _, _, .alice bit next, x, y => (next (bit x)).eval_map f x y
  | _, _, .bob bit next, x, y => (next (bit y)).eval_map f x y

/-- Monotonicity of `AsymTree` in Alice's and Bob's bit budgets `(a, b)`. -/
def AsymTree.weaken {X Y A : Type} :
    ∀ {a₁ b₁ a₂ b₂ : Nat}, a₁ ≤ a₂ → b₁ ≤ b₂ → AsymTree X Y A a₁ b₁ → AsymTree X Y A a₂ b₂
  | _, _, _, _, _, _, .leaf ans => .leaf ans
  | _ + 1, _, a₂, _, ha, hb, .alice bit next =>
    match a₂, ha with
    | _ + 1, ha' =>
      .alice bit (fun u => (next u).weaken (Nat.le_of_succ_le_succ ha') hb)
  | _, _ + 1, _, b₂, ha, hb, .bob bit next =>
    match b₂, hb with
    | _ + 1, hb' =>
      .bob bit (fun u => (next u).weaken ha (Nat.le_of_succ_le_succ hb'))

/-- Budget weakening preserves `AsymTree.eval` on every input pair `(x, y)`. -/
theorem AsymTree.eval_weaken {X Y A : Type} :
    ∀ {a₁ b₁ a₂ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
      (T : AsymTree X Y A a₁ b₁) (x : X) (y : Y),
      (T.weaken ha hb).eval x y = T.eval x y
  | _, _, _, _, _, _, .leaf _, _, _ => rfl
  | _ + 1, _, _ + 1, _, ha, hb, .alice bit next, x, y =>
    AsymTree.eval_weaken (Nat.le_of_succ_le_succ ha) hb (next (bit x)) x y
  | _, _ + 1, _, _ + 1, ha, hb, .bob bit next, x, y =>
    AsymTree.eval_weaken ha (Nat.le_of_succ_le_succ hb) (next (bit y)) x y

/-- Partition a combinatorial rectangle `R ×ˢ C` along the leaves of `T`, returning monochromatic
`(ans, R_ℓ, C_ℓ)` triples. -/
def AsymTree.leaves {X Y A : Type} :
    ∀ {a b : Nat}, AsymTree X Y A a b → Finset X → Finset Y → List (A × Finset X × Finset Y)
  | _, _, .leaf ans, R, C => [(ans, R, C)]
  | _, _, .alice bit next, R, C =>
    (next false).leaves (R.filter fun x => !bit x) C ++
      (next true).leaves (R.filter fun x => bit x) C
  | _, _, .bob bit next, R, C =>
    (next false).leaves R (C.filter fun y => !bit y) ++
      (next true).leaves R (C.filter fun y => bit y)

/-- Helper: filtering a `Finset` by `!p` and `p` splits its cardinality additively. -/
theorem card_filter_not_add_card_filter {α : Type} (S : Finset α) (p : α → Bool) :
    (S.filter fun x => !p x).card + (S.filter fun x => p x).card = S.card := by
  classical
  have hdisj : Disjoint (S.filter fun x => !p x) (S.filter fun x => p x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h2.2] at h1
    exact Bool.false_ne_true h1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  cases p x <;> simp

/-- **Asymmetric Row-Sum Bound (`AsymTree.sum_row_card_le`):**
Across all leaf rectangles `(ans_ℓ, R_ℓ, C_ℓ)` of `T : AsymTree X Y A a b`, the sum of row-set
sizes `∑_ℓ |R_ℓ|` is at most `2 ^ b * |R|` (independent of Alice's bit budget `a`). -/
theorem AsymTree.sum_row_card_le {X Y A : Type} :
    ∀ {a b : Nat} (T : AsymTree X Y A a b) (R : Finset X) (C : Finset Y),
      ((T.leaves R C).map fun t => t.2.1.card).sum ≤ 2 ^ b * R.card
  | _, b, .leaf _, R, _ => by
    simp only [AsymTree.leaves, List.map_singleton, List.sum_singleton]
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    exact le_trans (by simp) (Nat.mul_le_mul_right R.card h1)
  | _, b, .alice bit next, R, C => by
    simp only [AsymTree.leaves, List.map_append, List.sum_append]
    have hF := (next false).sum_row_card_le (R.filter fun x => !bit x) C
    have hT := (next true).sum_row_card_le (R.filter fun x => bit x) C
    have hpart := card_filter_not_add_card_filter R bit
    calc (((next false).leaves (R.filter fun x => !bit x) C).map fun t => t.2.1.card).sum +
          (((next true).leaves (R.filter fun x => bit x) C).map fun t => t.2.1.card).sum
        ≤ 2 ^ b * (R.filter fun x => !bit x).card + 2 ^ b * (R.filter fun x => bit x).card :=
          Nat.add_le_add hF hT
      _ = 2 ^ b * ((R.filter fun x => !bit x).card + (R.filter fun x => bit x).card) :=
          (Nat.mul_add _ _ _).symm
      _ = 2 ^ b * R.card := by rw [hpart]
  | _, b + 1, .bob bit next, R, C => by
    simp only [AsymTree.leaves, List.map_append, List.sum_append]
    have hF := (next false).sum_row_card_le R (C.filter fun y => !bit y)
    have hT := (next true).sum_row_card_le R (C.filter fun y => bit y)
    rw [Nat.pow_succ]
    linarith

/-- **Asymmetric Column-Sum Bound (`AsymTree.sum_col_card_le`):**
Across all leaf rectangles `(ans_ℓ, R_ℓ, C_ℓ)` of `T : AsymTree X Y A a b`, the sum of column-set
sizes `∑_ℓ |C_ℓ|` is at most `2 ^ a * |C|` (independent of Bob's bit budget `b`). -/
theorem AsymTree.sum_col_card_le {X Y A : Type} :
    ∀ {a b : Nat} (T : AsymTree X Y A a b) (R : Finset X) (C : Finset Y),
      ((T.leaves R C).map fun t => t.2.2.card).sum ≤ 2 ^ a * C.card
  | a, _, .leaf _, _, C => by
    simp only [AsymTree.leaves, List.map_singleton, List.sum_singleton]
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    exact le_trans (by simp) (Nat.mul_le_mul_right C.card h1)
  | a + 1, _, .alice bit next, R, C => by
    simp only [AsymTree.leaves, List.map_append, List.sum_append]
    have hF := (next false).sum_col_card_le (R.filter fun x => !bit x) C
    have hT := (next true).sum_col_card_le (R.filter fun x => bit x) C
    rw [Nat.pow_succ]
    linarith
  | a, _, .bob bit next, R, C => by
    simp only [AsymTree.leaves, List.map_append, List.sum_append]
    have hF := (next false).sum_col_card_le R (C.filter fun y => !bit y)
    have hT := (next true).sum_col_card_le R (C.filter fun y => bit y)
    have hpart := card_filter_not_add_card_filter C bit
    calc (((next false).leaves R (C.filter fun y => !bit y)).map fun t => t.2.2.card).sum +
          (((next true).leaves R (C.filter fun y => bit y)).map fun t => t.2.2.card).sum
        ≤ 2 ^ a * (C.filter fun y => !bit y).card + 2 ^ a * (C.filter fun y => bit y).card :=
          Nat.add_le_add hF hT
      _ = 2 ^ a * ((C.filter fun y => !bit y).card + (C.filter fun y => bit y).card) :=
          (Nat.mul_add _ _ _).symm
      _ = 2 ^ a * C.card := by rw [hpart]

/-- Monochromaticity and subset invariant of every leaf rectangle in `T.leaves R C`. -/
theorem AsymTree.mem_leaves_spec {X Y A : Type} :
    ∀ {a b : Nat} (T : AsymTree X Y A a b) (R : Finset X) (C : Finset Y)
      (t : A × Finset X × Finset Y),
      t ∈ T.leaves R C →
      t.2.1 ⊆ R ∧ t.2.2 ⊆ C ∧ ∀ x ∈ t.2.1, ∀ y ∈ t.2.2, T.eval x y = t.1
  | _, _, .leaf ans, R, C, t, ht => by
    simp only [AsymTree.leaves, List.mem_singleton] at ht
    subst ht
    exact ⟨Finset.Subset.refl R, Finset.Subset.refl C, fun _ _ _ _ => rfl⟩
  | _, _, .alice bit next, R, C, t, ht => by
    simp only [AsymTree.leaves, List.mem_append] at ht
    rcases ht with hF | hT
    · obtain ⟨hR, hC, hev⟩ := (next false).mem_leaves_spec _ C t hF
      refine ⟨Finset.Subset.trans hR (Finset.filter_subset _ _), hC, fun x hx y hy => ?_⟩
      have hbit : bit x = false := by
        have hfx := hR hx
        simp only [Finset.mem_filter, Bool.not_eq_true'] at hfx
        exact hfx.2
      simp only [AsymTree.eval, hbit]
      exact hev x hx y hy
    · obtain ⟨hR, hC, hev⟩ := (next true).mem_leaves_spec _ C t hT
      refine ⟨Finset.Subset.trans hR (Finset.filter_subset _ _), hC, fun x hx y hy => ?_⟩
      have hbit : bit x = true := (Finset.mem_filter.mp (hR hx)).2
      simp only [AsymTree.eval, hbit]
      exact hev x hx y hy
  | _, _, .bob bit next, R, C, t, ht => by
    simp only [AsymTree.leaves, List.mem_append] at ht
    rcases ht with hF | hT
    · obtain ⟨hR, hC, hev⟩ := (next false).mem_leaves_spec R _ t hF
      refine ⟨hR, Finset.Subset.trans hC (Finset.filter_subset _ _), fun x hx y hy => ?_⟩
      have hbit : bit y = false := by
        have hfy := hC hy
        simp only [Finset.mem_filter, Bool.not_eq_true'] at hfy
        exact hfy.2
      simp only [AsymTree.eval, hbit]
      exact hev x hx y hy
    · obtain ⟨hR, hC, hev⟩ := (next true).mem_leaves_spec R _ t hT
      refine ⟨hR, Finset.Subset.trans hC (Finset.filter_subset _ _), fun x hx y hy => ?_⟩
      have hbit : bit y = true := (Finset.mem_filter.mp (hC hy)).2
      simp only [AsymTree.eval, hbit]
      exact hev x hx y hy

/-- Exact `true`-pair partition identity: the number of pairs `(x, y) ∈ R ×ˢ C` on which a Boolean
`AsymTree` evaluates to `true` equals `∑_{ℓ : ans_ℓ = true} |R_ℓ| * |C_ℓ|`. -/
theorem AsymTree.true_pairs_eq_sum_leaves {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    ∀ {a b : Nat} (T : AsymTree X Y Bool a b) (R : Finset X) (C : Finset Y),
      ((R ×ˢ C).filter fun xy => T.eval xy.1 xy.2).card =
        (((T.leaves R C).filter fun t => t.1).map fun t => t.2.1.card * t.2.2.card).sum
  | _, _, .leaf ans, R, C => by
    cases ans with
    | false => simp [AsymTree.leaves, AsymTree.eval]
    | true => simp [AsymTree.leaves, AsymTree.eval, Finset.card_product]
  | _, _, .alice bit next, R, C => by
    simp only [AsymTree.leaves, List.filter_append, List.map_append, List.sum_append]
    rw [← (next false).true_pairs_eq_sum_leaves, ← (next true).true_pairs_eq_sum_leaves]
    let RF := R.filter fun x => !bit x
    let RT := R.filter fun x => bit x
    let PF := (RF ×ˢ C).filter fun xy => (next false).eval xy.1 xy.2
    let PT := (RT ×ˢ C).filter fun xy => (next true).eval xy.1 xy.2
    have hdisj : Disjoint PF PT := by
      rw [Finset.disjoint_left]
      intro xy h1 h2
      simp only [PF, PT, RF, RT, Finset.mem_filter, Finset.mem_product] at h1 h2
      rw [h2.1.1.2] at h1
      exact Bool.false_ne_true h1.1.1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext ⟨x, y⟩
    dsimp only [PF, PT, RF, RT]
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_product, Finset.mem_filter, AsymTree.eval]
    cases bit x <;> simp [and_assoc]
  | _, _, .bob bit next, R, C => by
    simp only [AsymTree.leaves, List.filter_append, List.map_append, List.sum_append]
    rw [← (next false).true_pairs_eq_sum_leaves, ← (next true).true_pairs_eq_sum_leaves]
    let CF := C.filter fun y => !bit y
    let CT := C.filter fun y => bit y
    let PF := (R ×ˢ CF).filter fun xy => (next false).eval xy.1 xy.2
    let PT := (R ×ˢ CT).filter fun xy => (next true).eval xy.1 xy.2
    have hdisj : Disjoint PF PT := by
      rw [Finset.disjoint_left]
      intro xy h1 h2
      simp only [PF, PT, CF, CT, Finset.mem_filter, Finset.mem_product] at h1 h2
      rw [h2.1.2.2] at h1
      exact Bool.false_ne_true h1.1.2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext ⟨x, y⟩
    dsimp only [PF, PT, CF, CT]
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_product, Finset.mem_filter, AsymTree.eval]
    cases bit y <;> simp [and_assoc]

/-- Scaled row-cap rectangle sum bound: if `K * |R_t| ≤ M` for all `t ∈ L`, then
`K * ∑_{t ∈ L} |R_t| * |C_t| ≤ M * ∑_{t ∈ L} |C_t|`. -/
theorem sum_scaled_row_le {X Y A : Type} (K M : Nat) :
    ∀ (L : List (A × Finset X × Finset Y)),
      (∀ t ∈ L, K * t.2.1.card ≤ M) →
      K * (L.map fun t => t.2.1.card * t.2.2.card).sum ≤ M * (L.map fun t => t.2.2.card).sum
  | [], _ => by simp
  | t :: rest, hle => by
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have hhead : K * (t.2.1.card * t.2.2.card) ≤ M * t.2.2.card := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (hle t List.mem_cons_self)
    exact Nat.add_le_add hhead
      (sum_scaled_row_le K M rest (fun u hu => hle u (List.mem_cons_of_mem t hu)))

/-- Scaled column-cap rectangle sum bound: if `K * |C_t| ≤ M` for all `t ∈ L`, then
`K * ∑_{t ∈ L} |R_t| * |C_t| ≤ M * ∑_{t ∈ L} |R_t|`. -/
theorem sum_scaled_col_le {X Y A : Type} (K M : Nat) :
    ∀ (L : List (A × Finset X × Finset Y)),
      (∀ t ∈ L, K * t.2.2.card ≤ M) →
      K * (L.map fun t => t.2.1.card * t.2.2.card).sum ≤ M * (L.map fun t => t.2.1.card).sum
  | [], _ => by simp
  | t :: rest, hle => by
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have hhead : K * (t.2.1.card * t.2.2.card) ≤ M * t.2.1.card := by
      calc K * (t.2.1.card * t.2.2.card)
          = (K * t.2.2.card) * t.2.1.card := by ring
        _ ≤ M * t.2.1.card := Nat.mul_le_mul_right _ (hle t List.mem_cons_self)
    exact Nat.add_le_add hhead
      (sum_scaled_col_le K M rest (fun u hu => hle u (List.mem_cons_of_mem t hu)))

/-- Filtering a list of nonnegative numbers cannot increase its sum. -/
theorem list_sum_map_filter_le {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ (L : List α), ((L.filter p).map f).sum ≤ (L.map f).sum
  | [] => by simp
  | x :: rest => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_trans (list_sum_map_filter_le f p rest) (Nat.le_add_left _ _)
    | true =>
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left (list_sum_map_filter_le f p rest) (f x)

/-- Union bound on filtered nonnegative list sums: if every `x ∈ L` satisfies `p x = true` or
`q x = true`, then `(L.map f).sum ≤ ((L.filter p).map f).sum + ((L.filter q).map f).sum`. -/
theorem list_sum_le_filter_add_filter {α : Type} (f : α → Nat) (p q : α → Bool) :
    ∀ (L : List α), (∀ x ∈ L, p x = true ∨ q x = true) →
      (L.map f).sum ≤ ((L.filter p).map f).sum + ((L.filter q).map f).sum
  | [], _ => by simp
  | x :: rest, hcov => by
    have hih := list_sum_le_filter_add_filter f p q rest
      (fun u hu => hcov u (List.mem_cons_of_mem x hu))
    have hx := hcov x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · rcases hx with h1 | h2
      · rw [hp] at h1; exact False.elim (Bool.false_ne_true h1)
      · rw [hq] at h2; exact False.elim (Bool.false_ne_true h2)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega

/-- **Asymmetric Rich-Rectangle Extraction Lemma (`AsymTree.exists_large_true_leaf`):**
If `T : AsymTree X Y Bool a b` accepts `P ≥ 1` pairs in `R ×ˢ C` where
`R.card * C.card ≤ 2 ^ D * P`, then `T.leaves R C` contains a `true`-monochromatic leaf
`(true, R_ℓ, C_ℓ)` satisfying **both**
`R.card < 4 * 2 ^ (D + a) * R_ℓ.card` and `C.card < 4 * 2 ^ (D + b) * C_ℓ.card`. -/
theorem AsymTree.exists_large_true_leaf {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {a b D : Nat} (T : AsymTree X Y Bool a b) (R : Finset X) (C : Finset Y)
    (hP_pos : 1 ≤ ((R ×ˢ C).filter fun xy => T.eval xy.1 xy.2).card)
    (hP_den : R.card * C.card ≤
      2 ^ D * ((R ×ˢ C).filter fun xy => T.eval xy.1 xy.2).card) :
    ∃ R_ℓ C_ℓ,
      (true, R_ℓ, C_ℓ) ∈ T.leaves R C ∧
      R.card < 4 * 2 ^ (D + a) * R_ℓ.card ∧
      C.card < 4 * 2 ^ (D + b) * C_ℓ.card := by
  set P := ((R ×ˢ C).filter fun xy => T.eval xy.1 xy.2).card
  set L1 := (T.leaves R C).filter fun t => t.1
  have hP_eq : P = (L1.map fun t => t.2.1.card * t.2.2.card).sum :=
    T.true_pairs_eq_sum_leaves R C
  by_contra hnone
  push Not at hnone
  let pSmallR (t : Bool × Finset X × Finset Y) : Bool :=
    decide (4 * 2 ^ (D + a) * t.2.1.card ≤ R.card)
  let pSmallC (t : Bool × Finset X × Finset Y) : Bool :=
    decide (4 * 2 ^ (D + b) * t.2.2.card ≤ C.card)
  have hcov : ∀ t ∈ L1, pSmallR t = true ∨ pSmallC t = true := by
    intro t ht
    have hL1 := List.mem_filter.mp ht
    rcases t with ⟨ans, R_ℓ, C_ℓ⟩
    have hans : ans = true := hL1.2
    subst hans
    have hnot := hnone R_ℓ C_ℓ hL1.1
    by_cases h1 : 4 * 2 ^ (D + a) * R_ℓ.card ≤ R.card
    · left; simp [pSmallR, h1]
    · right
      have h2 : 4 * 2 ^ (D + b) * C_ℓ.card ≤ C.card := hnot (Nat.lt_of_not_ge h1)
      simp [pSmallC, h2]
  have hsplit := list_sum_le_filter_add_filter (fun t => t.2.1.card * t.2.2.card)
    pSmallR pSmallC L1 hcov
  have hSmallR :
      4 * (((L1.filter pSmallR).map fun t => t.2.1.card * t.2.2.card).sum) ≤ P := by
    have h1 := sum_scaled_row_le (4 * 2 ^ (D + a)) R.card (L1.filter pSmallR) (fun t ht => by
      have := (List.mem_filter.mp ht).2
      simpa [pSmallR] using this)
    have h2 : ((L1.filter pSmallR).map fun t => t.2.2.card).sum ≤ 2 ^ a * C.card :=
      le_trans (list_sum_map_filter_le _ _ L1)
        (le_trans (list_sum_map_filter_le _ _ (T.leaves R C)) (T.sum_col_card_le R C))
    have h3 : 4 * 2 ^ (D + a) *
        (((L1.filter pSmallR).map fun t => t.2.1.card * t.2.2.card).sum) ≤
        2 ^ a * (2 ^ D * P) := by
      calc 4 * 2 ^ (D + a) * (((L1.filter pSmallR).map fun t => t.2.1.card * t.2.2.card).sum)
          ≤ R.card * (((L1.filter pSmallR).map fun t => t.2.2.card).sum) := h1
        _ ≤ R.card * (2 ^ a * C.card) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ a * (R.card * C.card) := by ring
        _ ≤ 2 ^ a * (2 ^ D * P) := Nat.mul_le_mul_left _ hP_den
    have hpow_pos : 0 < 2 ^ (D + a) := Nat.two_pow_pos (D + a)
    have hrew : 4 * 2 ^ (D + a) *
        (((L1.filter pSmallR).map fun t => t.2.1.card * t.2.2.card).sum) =
        2 ^ (D + a) * (4 * (((L1.filter pSmallR).map fun t => t.2.1.card * t.2.2.card).sum)) := by
      ring
    have hrew2 : 2 ^ a * (2 ^ D * P) = 2 ^ (D + a) * P := by
      rw [Nat.pow_add]; ring
    rw [hrew, hrew2] at h3
    exact Nat.le_of_mul_le_mul_left h3 hpow_pos
  have hSmallC :
      4 * (((L1.filter pSmallC).map fun t => t.2.1.card * t.2.2.card).sum) ≤ P := by
    have h1 := sum_scaled_col_le (4 * 2 ^ (D + b)) C.card (L1.filter pSmallC) (fun t ht => by
      have := (List.mem_filter.mp ht).2
      simpa [pSmallC] using this)
    have h2 : ((L1.filter pSmallC).map fun t => t.2.1.card).sum ≤ 2 ^ b * R.card :=
      le_trans (list_sum_map_filter_le _ _ L1)
        (le_trans (list_sum_map_filter_le _ _ (T.leaves R C)) (T.sum_row_card_le R C))
    have h3 : 4 * 2 ^ (D + b) *
        (((L1.filter pSmallC).map fun t => t.2.1.card * t.2.2.card).sum) ≤
        2 ^ b * (2 ^ D * P) := by
      calc 4 * 2 ^ (D + b) * (((L1.filter pSmallC).map fun t => t.2.1.card * t.2.2.card).sum)
          ≤ C.card * (((L1.filter pSmallC).map fun t => t.2.1.card).sum) := h1
        _ ≤ C.card * (2 ^ b * R.card) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ b * (R.card * C.card) := by ring
        _ ≤ 2 ^ b * (2 ^ D * P) := Nat.mul_le_mul_left _ hP_den
    have hpow_pos : 0 < 2 ^ (D + b) := Nat.two_pow_pos (D + b)
    have hrew : 4 * 2 ^ (D + b) *
        (((L1.filter pSmallC).map fun t => t.2.1.card * t.2.2.card).sum) =
        2 ^ (D + b) * (4 * (((L1.filter pSmallC).map fun t => t.2.1.card * t.2.2.card).sum)) := by
      ring
    have hrew2 : 2 ^ b * (2 ^ D * P) = 2 ^ (D + b) * P := by
      rw [Nat.pow_add]; ring
    rw [hrew, hrew2] at h3
    exact Nat.le_of_mul_le_mul_left h3 hpow_pos
  omega

/-! ### Combinatorial & Arithmetic Helpers for `LSD(K, 2 * m)` -/

/-- Pascal absorption identity `(r + 1) * C(d, r + 1) = (d - r) * C(d, r)` for `r ≤ d`. -/
theorem succ_mul_choose_eq_sub_mul :
    ∀ (d r : Nat), r ≤ d → (r + 1) * Nat.choose d (r + 1) = (d - r) * Nat.choose d r
  | 0, 0, _ => by simp
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | d + 1, 0, _ => by simp
  | d + 1, r + 1, h => by
    have hr_le : r ≤ d := Nat.le_of_succ_le_succ h
    by_cases hrd : r + 1 ≤ d
    · have ih1 := succ_mul_choose_eq_sub_mul d (r + 1) hrd
      have ih0 := succ_mul_choose_eq_sub_mul d r hr_le
      simp only [Nat.choose_succ_succ]
      have hsub1 : d + 1 - (r + 1) = d - r := Nat.succ_sub_succ d r
      rw [hsub1, Nat.mul_add, Nat.mul_add]
      have hsplit : (r + 1 + 1) * Nat.choose d (r + 1) =
          (r + 1) * Nat.choose d (r + 1) + Nat.choose d (r + 1) := by ring
      have hsub2 : (d - r) * Nat.choose d (r + 1) =
          (d - (r + 1)) * Nat.choose d (r + 1) + Nat.choose d (r + 1) := by
        have hd : d - r = (d - (r + 1)) + 1 := by omega
        rw [hd]; ring
      linarith
    · have heq : d = r := by omega
      subst heq
      simp

/-- Central binomial halving identity `2 * C(2m - 1, m) = C(2m, m)` for `1 ≤ m`. -/
theorem two_mul_choose_two_mul_pred {m : Nat} (hm : 1 ≤ m) :
    2 * Nat.choose (2 * m - 1) m = Nat.choose (2 * m) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
    have hsub : 2 * k + 1 - (k + 1) = k := by omega
    have h := @Nat.choose_symm (2 * k + 1) (k + 1) (by omega)
    rwa [hsub] at h
  have hrhs : Nat.choose (2 * (k + 1)) (k + 1) =
      Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
    rw [h2, Nat.choose_succ_succ]
  rw [h1, hrhs, hsym]
  omega

/-- Monotone binomial halving step: for `1 ≤ m` and `k ≤ 2 * m`,
`2 * C(k - 1, m) ≤ C(k, m)`. -/
theorem two_mul_choose_pred_le {m k : Nat} (hm : 1 ≤ m) (hk : k ≤ 2 * m) :
    2 * Nat.choose (k - 1) m ≤ Nat.choose k m := by
  by_cases hkm : k ≤ m
  · have hlt : k - 1 < m := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ]
    change 2 * Nat.choose d (r + 1) ≤ Nat.choose d r + Nat.choose d (r + 1)
    have habs := succ_mul_choose_eq_sub_mul d r (by omega)
    have hsub_le : d - r ≤ r + 1 := by omega
    have hmul : (r + 1) * Nat.choose d (r + 1) ≤ (r + 1) * Nat.choose d r := by
      rw [habs]
      exact Nat.mul_le_mul_right _ hsub_le
    have hle : Nat.choose d (r + 1) ≤ Nat.choose d r :=
      Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos r)
    omega

/-- Coordinate binomial decay (`two_pow_mul_choose_sub_le`): for `1 ≤ m` and all `r : Nat`,
`2 ^ r * C(2m - r, m) ≤ C(2m, m)`. -/
theorem two_pow_mul_choose_sub_le {m : Nat} (hm : 1 ≤ m) :
    ∀ r : Nat, 2 ^ r * Nat.choose (2 * m - r) m ≤ Nat.choose (2 * m) m
  | 0 => by simp
  | r + 1 => by
    have ih := two_pow_mul_choose_sub_le hm r
    have hsub : 2 * m - (r + 1) = (2 * m - r) - 1 := by omega
    rw [hsub, Nat.pow_succ, Nat.mul_assoc]
    calc 2 ^ r * (2 * Nat.choose (2 * m - r - 1) m)
        ≤ 2 ^ r * Nat.choose (2 * m - r) m :=
          Nat.mul_le_mul_left _ (two_mul_choose_pred_le hm (Nat.sub_le (2 * m) r))
      _ ≤ Nat.choose (2 * m) m := ih

/-- Homogeneous integer Bernoulli inequality: for `B, d : Int` with `0 ≤ B` and `0 ≤ B + d`,
`B ^ (n + 1) + (n + 1) * d * B ^ n ≤ (B + d) ^ (n + 1)`. -/
theorem int_bernoulli_homog {B d : Int} (hB : 0 ≤ B) (hBd : 0 ≤ B + d) :
    ∀ n : Nat, B ^ (n + 1) + (n + 1 : Int) * d * B ^ n ≤ (B + d) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := int_bernoulli_homog hB hBd n
    have hmul : (B + d) * (B ^ (n + 1) + (n + 1 : Int) * d * B ^ n) ≤
        (B + d) * (B + d) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left ih hBd
    have hsq : 0 ≤ (n + 1 : Int) * d ^ 2 * B ^ n :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg d)) (pow_nonneg hB n)
    have h1 : (B + d) * (B ^ (n + 1) + (n + 1 : Int) * d * B ^ n) =
        B ^ (n + 2) + (n + 1 + 1 : Int) * d * B ^ (n + 1) +
          (n + 1 : Int) * d ^ 2 * B ^ n := by
      ring
    have h2 : (B + d) * (B + d) ^ (n + 1) = (B + d) ^ (n + 2) := by ring
    push_cast
    linarith

/-- Elementary `Nat` weighted power step `(k + 1) ^ (k + 1) * u * v ^ k ≤ (u + k * v) ^ (k + 1)`. -/
theorem nat_pow_step_am_gm (k u v : Nat) :
    (k + 1) ^ (k + 1) * u * v ^ k ≤ (u + k * v) ^ (k + 1) := by
  let B : Int := (k + 1 : Int) * (v : Int)
  let d : Int := (u : Int) - (v : Int)
  have hB : 0 ≤ B := by positivity
  have hBd_eq : B + d = (u : Int) + (k : Int) * (v : Int) := by dsimp [B, d]; ring
  have hBd : 0 ≤ B + d := by rw [hBd_eq]; positivity
  have hbern := int_bernoulli_homog hB hBd k
  have hlhs : B ^ (k + 1) + (k + 1 : Int) * d * B ^ k =
      ((k + 1 : Int) ^ (k + 1)) * (u : Int) * (v : Int) ^ k := by
    dsimp [B, d]
    rw [mul_pow, mul_pow]
    ring
  rw [hlhs, hBd_eq] at hbern
  exact_mod_cast hbern

/-- **`Classical.choice`-Free Integer AM-GM Inequality (`nat_am_gm_fin`):**
For every `K : Nat` and `f : Fin K → Nat`,
`K ^ K * ∏ j : Fin K, f j ≤ (∑ j : Fin K, f j) ^ K`. -/
theorem nat_am_gm_fin :
    ∀ (K : Nat) (f : Fin K → Nat),
      K ^ K * (∏ j : Fin K, f j) ≤ (∑ j : Fin K, f j) ^ K
  | 0, _ => by simp
  | 1, f => by
    rw [Fin.prod_univ_one, Fin.sum_univ_one]
    simp
  | k' + 2, f => by
    have hk_pos : 0 < k' + 1 := Nat.succ_pos k'
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    set a := f 0
    set P := ∏ i : Fin (k' + 1), f i.succ
    set S := ∑ i : Fin (k' + 1), f i.succ
    have ih : (k' + 1) ^ (k' + 1) * P ≤ S ^ (k' + 1) := nat_am_gm_fin (k' + 1) (fun i => f i.succ)
    by_cases hS : S = 0
    · have hall0 : ∀ i : Fin (k' + 1), f i.succ = 0 :=
        (Finset.sum_eq_zero_iff.mp hS) |> fun h i => h i (Finset.mem_univ i)
      have hP0 : P = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk_pos⟩) (hall0 ⟨0, hk_pos⟩)
      rw [hP0, Nat.mul_zero, Nat.mul_zero]
      exact Nat.zero_le _
    · have hS_pos : 0 < S := Nat.pos_of_ne_zero hS
      have hSk_pos : 0 < S ^ (k' + 1) := Nat.pow_pos hS_pos
      have hstep := nat_pow_step_am_gm (k' + 1) ((k' + 1) * a) S
      have hrhs_eq : ((k' + 1) * a + (k' + 1) * S) ^ (k' + 2) =
          (k' + 1) ^ (k' + 2) * (a + S) ^ (k' + 2) := by
        rw [← Nat.mul_add, Nat.mul_pow]
      rw [hrhs_eq] at hstep
      have hlhs_eq : (k' + 2) ^ (k' + 2) * ((k' + 1) * a) * S ^ (k' + 1) =
          (k' + 1) * ((k' + 2) ^ (k' + 2) * a * S ^ (k' + 1)) := by ring
      have hrhs_eq2 : (k' + 1) ^ (k' + 2) * (a + S) ^ (k' + 2) =
          (k' + 1) * ((k' + 1) ^ (k' + 1) * (a + S) ^ (k' + 2)) := by
        rw [Nat.pow_succ]; ring
      rw [hlhs_eq, hrhs_eq2] at hstep
      have hstep' : (k' + 2) ^ (k' + 2) * a * S ^ (k' + 1) ≤
          (k' + 1) ^ (k' + 1) * (a + S) ^ (k' + 2) :=
        Nat.le_of_mul_le_mul_left hstep hk_pos
      have hmulP : ((k' + 2) ^ (k' + 2) * (a * P)) * S ^ (k' + 1) ≤
          ((a + S) ^ (k' + 2)) * S ^ (k' + 1) := by
        calc ((k' + 2) ^ (k' + 2) * (a * P)) * S ^ (k' + 1)
            = ((k' + 2) ^ (k' + 2) * a * S ^ (k' + 1)) * P := by ring
          _ ≤ ((k' + 1) ^ (k' + 1) * (a + S) ^ (k' + 2)) * P := Nat.mul_le_mul_right P hstep'
          _ = (a + S) ^ (k' + 2) * ((k' + 1) ^ (k' + 1) * P) := by ring
          _ ≤ (a + S) ^ (k' + 2) * S ^ (k' + 1) := Nat.mul_le_mul_left _ ih
      exact Nat.le_of_mul_le_mul_right hmulP hSk_pos

/-- Alice's domain for `K`-block balanced Lopsided Set Disjointness `LSD(K, 2 * m)`:
one singleton element in `Fin (2 * m)` per block `j : Fin K`. -/
abbrev LSDAlice (K m : Nat) : Type := Fin K → Fin (2 * m)

/-- Bob's finite domain of `K`-tuples of `m`-element subsets of `Fin (2 * m)`. -/
def lsdBobFinset (K m : Nat) : Finset (Fin K → Finset (Fin (2 * m))) :=
  Fintype.piFinset fun _ : Fin K => Finset.powersetCard m Finset.univ

/-- Boolean disjointness predicate `lsdDisjoint K m x y`: `true` iff `x j ∉ y j` for all `j : Fin K`. -/
def lsdDisjoint (K m : Nat) (x : LSDAlice K m) (y : Fin K → Finset (Fin (2 * m))) : Bool :=
  (List.finRange K).all fun j => decide (x j ∉ y j)

/-- Exact characterization of `lsdDisjoint K m x y = true`. -/
theorem lsdDisjoint_eq_true_iff {K m : Nat} {x : LSDAlice K m}
    {y : Fin K → Finset (Fin (2 * m))} :
    lsdDisjoint K m x y = true ↔ ∀ j : Fin K, x j ∉ y j := by
  simp [lsdDisjoint, List.mem_finRange]

/-- Cardinality of `lsdBobFinset K m`: `(C(2m, m)) ^ K`. -/
theorem card_lsdBobFinset (K m : Nat) :
    (lsdBobFinset K m).card = (Nat.choose (2 * m) m) ^ K := by
  simp [lsdBobFinset, Fintype.card_piFinset, Finset.card_powersetCard]

/-- Exact disjoint-pair count on `(Finset.univ : Finset (LSDAlice K m)) ×ˢ lsdBobFinset K m` for
`1 ≤ m`: `2 ^ K * |DisjointPairs| = (2 * m) ^ K * C(2m, m) ^ K`. -/
theorem lsd_disjoint_pairs_density {K m : Nat} (hm : 1 ≤ m) :
    let R : Finset (LSDAlice K m) := Finset.univ
    let C := lsdBobFinset K m
    2 ^ K * ((R ×ˢ C).filter fun xy => lsdDisjoint K m xy.1 xy.2).card =
      R.card * C.card ∧
    1 ≤ ((R ×ˢ C).filter fun xy => lsdDisjoint K m xy.1 xy.2).card := by
  dsimp only
  let R : Finset (LSDAlice K m) := Finset.univ
  let C := lsdBobFinset K m
  have hper_x : ∀ x : LSDAlice K m,
      (C.filter fun y => lsdDisjoint K m x y).card = (Nat.choose (2 * m - 1) m) ^ K := by
    intro x
    have heq : C.filter (fun y => lsdDisjoint K m x y) =
        Fintype.piFinset (fun j : Fin K => Finset.powersetCard m (Finset.univ.erase (x j))) := by
      ext y
      simp only [C, lsdBobFinset, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_powersetCard, lsdDisjoint_eq_true_iff, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hcard, hdisj⟩ j
        refine ⟨?_, hcard j⟩
        intro u hu
        exact Finset.mem_erase.mpr ⟨fun hux => hdisj j (hux ▸ hu), Finset.mem_univ u⟩
      · intro h
        exact ⟨fun j => (h j).2, fun j hmem => (Finset.mem_erase.mp ((h j).1 hmem)).1 rfl⟩
    rw [heq, Fintype.card_piFinset]
    simp [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _)]
  have hprod_filter :
      ((R ×ˢ C).filter fun xy => lsdDisjoint K m xy.1 xy.2).card =
        ∑ x ∈ R, (C.filter fun y => lsdDisjoint K m x y).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_filter]
  rw [hprod_filter]
  simp_rw [hper_x]
  have hR_card : R.card = (2 * m) ^ K := by
    simp [R, Fintype.card_fin]
  have hC_card : C.card = (Nat.choose (2 * m) m) ^ K := card_lsdBobFinset K m
  rw [Finset.sum_const, smul_eq_mul, hR_card, hC_card]
  have hhalv : 2 * Nat.choose (2 * m - 1) m = Nat.choose (2 * m) m :=
    two_mul_choose_two_mul_pred hm
  have h1 : 2 ^ K * ((2 * m) ^ K * (Nat.choose (2 * m - 1) m) ^ K) =
      (2 * m) ^ K * (Nat.choose (2 * m) m) ^ K := by
    calc 2 ^ K * ((2 * m) ^ K * (Nat.choose (2 * m - 1) m) ^ K)
        = (2 * m) ^ K * (2 ^ K * (Nat.choose (2 * m - 1) m) ^ K) := by ring
      _ = (2 * m) ^ K * (2 * Nat.choose (2 * m - 1) m) ^ K := by rw [← Nat.mul_pow]
      _ = (2 * m) ^ K * (Nat.choose (2 * m) m) ^ K := by rw [hhalv]
  refine ⟨h1, ?_⟩
  have hm2_pos : 1 ≤ 2 * m := by omega
  have hch_pos : 1 ≤ Nat.choose (2 * m - 1) m :=
    Nat.choose_pos (by omega : m ≤ 2 * m - 1)
  exact Nat.mul_le_mul (Nat.one_le_pow K (2 * m) hm2_pos) (Nat.one_le_pow K _ hch_pos)

/-- **`Verbin–Yu 2013` Asymmetric Communication Lower Bound for `LSD(K, 2 * m)`
(`vy13_lsd_asymmetric_comm_lb`):**
For every `1 ≤ K`, `1 ≤ m`, and every deterministic asymmetric protocol `T : AsymTree _ _ Bool a b`
correctly deciding `lsdDisjoint K m` on `LSDAlice K m × lsdBobFinset K m`:
`(K * (2 * m)) ^ K ≤ 2 ^ (K + a + 2) * (K + b + 1) ^ K`. -/
theorem vy13_lsd_asymmetric_comm_lb {K m a b : Nat} (_hK : 1 ≤ K) (hm : 1 ≤ m)
    (T : AsymTree (LSDAlice K m) (Fin K → Finset (Fin (2 * m))) Bool a b)
    (hcorr : ∀ x, ∀ y ∈ lsdBobFinset K m, T.eval x y = lsdDisjoint K m x y) :
    (K * (2 * m)) ^ K ≤ 2 ^ (K + a + 2) * (K + b + 1) ^ K := by
  let R : Finset (LSDAlice K m) := Finset.univ
  let C := lsdBobFinset K m
  have hfilt_eq : (R ×ˢ C).filter (fun xy => T.eval xy.1 xy.2) =
      (R ×ˢ C).filter (fun xy => lsdDisjoint K m xy.1 xy.2) := by
    apply Finset.filter_congr
    intro ⟨x, y⟩ hxy
    have hy : y ∈ C := (Finset.mem_product.mp hxy).2
    rw [hcorr x y hy]
  obtain ⟨hden0, hpos0⟩ := lsd_disjoint_pairs_density (K := K) hm
  change 2 ^ K * ((R ×ˢ C).filter fun xy => lsdDisjoint K m xy.1 xy.2).card = R.card * C.card
    at hden0
  change 1 ≤ ((R ×ˢ C).filter fun xy => lsdDisjoint K m xy.1 xy.2).card at hpos0
  rw [← hfilt_eq] at hden0 hpos0
  obtain ⟨R_ℓ, C_ℓ, hmem, hR_big, hC_big⟩ :=
    T.exists_large_true_leaf R C hpos0 (le_of_eq hden0.symm)
  obtain ⟨_, hC_sub, hmono⟩ := T.mem_leaves_spec R C (true, R_ℓ, C_ℓ) hmem
  dsimp only at hC_sub hmono
  have hR_card : R.card = (2 * m) ^ K := by
    simp [R, Fintype.card_fin]
  have hC_card : C.card = (Nat.choose (2 * m) m) ^ K := card_lsdBobFinset K m
  have hC_pos : 0 < C_ℓ.card := by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hC_big
  let S : Fin K → Finset (Fin (2 * m)) := fun j => R_ℓ.image (fun x => x j)
  have hR_box : R_ℓ.card ≤ ∏ j : Fin K, (S j).card := by
    have hsub : R_ℓ ⊆ Fintype.piFinset S := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro j
      exact Finset.mem_image_of_mem _ hx
    exact le_trans (Finset.card_le_card hsub) (le_of_eq (Fintype.card_piFinset S))
  have hC_box : C_ℓ.card ≤ ∏ j : Fin K, Nat.choose (2 * m - (S j).card) m := by
    have hsub : C_ℓ ⊆
        Fintype.piFinset (fun j : Fin K => Finset.powersetCard m (Finset.univ \ S j)) := by
      intro y hy
      rw [Fintype.mem_piFinset]
      intro j
      have hyC : y ∈ lsdBobFinset K m := hC_sub hy
      simp only [lsdBobFinset, Fintype.mem_piFinset, Finset.mem_powersetCard] at hyC ⊢
      refine ⟨?_, (hyC j).2⟩
      intro v hv
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ v, fun hvS => ?_⟩
      obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hvS
      have htr : lsdDisjoint K m x y = true := by
        rw [← hcorr x y (hC_sub hy)]
        exact hmono x hxR y hy
      exact (lsdDisjoint_eq_true_iff.mp htr j) hv
    calc C_ℓ.card
        ≤ (Fintype.piFinset (fun j : Fin K => Finset.powersetCard m (Finset.univ \ S j))).card :=
          Finset.card_le_card hsub
      _ = ∏ j : Fin K, Nat.choose (2 * m - (S j).card) m := by
          rw [Fintype.card_piFinset]
          apply Finset.prod_congr rfl
          intro j _
          simp [Finset.card_powersetCard, Finset.card_sdiff]
  have hpow_C : 2 ^ (∑ j : Fin K, (S j).card) * C_ℓ.card ≤ C.card := by
    rw [hC_card, ← Finset.prod_pow_eq_pow_sum]
    calc (∏ j : Fin K, 2 ^ (S j).card) * C_ℓ.card
        ≤ (∏ j : Fin K, 2 ^ (S j).card) *
            (∏ j : Fin K, Nat.choose (2 * m - (S j).card) m) :=
          Nat.mul_le_mul_left _ hC_box
      _ = ∏ j : Fin K, (2 ^ (S j).card * Nat.choose (2 * m - (S j).card) m) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ _j : Fin K, Nat.choose (2 * m) m :=
          Finset.prod_le_prod (fun j _ => two_pow_mul_choose_sub_le hm (S j).card)
      _ = (Nat.choose (2 * m) m) ^ K := by simp
  have hsum_lt : 2 ^ (∑ j : Fin K, (S j).card) < 2 ^ (K + b + 2) := by
    have h4 : 4 * 2 ^ (K + b) = 2 ^ (K + b + 2) := by
      rw [Nat.pow_add]; ring
    have hlt : 2 ^ (∑ j : Fin K, (S j).card) * C_ℓ.card < 2 ^ (K + b + 2) * C_ℓ.card := by
      rw [← h4]
      exact lt_of_le_of_lt hpow_C hC_big
    exact (Nat.mul_lt_mul_right hC_pos).mp hlt
  have hsum_le : ∑ j : Fin K, (S j).card ≤ K + b + 1 := by
    by_contra hgt
    have hge : 2 ^ (K + b + 2) ≤ 2 ^ (∑ j : Fin K, (S j).card) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hamgm : K ^ K * R_ℓ.card ≤ (K + b + 1) ^ K := by
    calc K ^ K * R_ℓ.card
        ≤ K ^ K * (∏ j : Fin K, (S j).card) := Nat.mul_le_mul_left _ hR_box
      _ ≤ (∑ j : Fin K, (S j).card) ^ K := nat_am_gm_fin K (fun j => (S j).card)
      _ ≤ (K + b + 1) ^ K := Nat.pow_le_pow_left hsum_le K
  have h4a : 4 * 2 ^ (K + a) = 2 ^ (K + a + 2) := by
    rw [Nat.pow_add]; ring
  calc (K * (2 * m)) ^ K
      = K ^ K * R.card := by rw [hR_card, Nat.mul_pow]
    _ ≤ K ^ K * (2 ^ (K + a + 2) * R_ℓ.card) := by
        rw [← h4a]; exact Nat.mul_le_mul_left _ (le_of_lt hR_big)
    _ = 2 ^ (K + a + 2) * (K ^ K * R_ℓ.card) := by ring
    _ ≤ 2 ^ (K + a + 2) * (K + b + 1) ^ K := Nat.mul_le_mul_left _ hamgm

/-- Public-coin randomized asymmetric tree ensemble over `Fin R_coins`. -/
structure RandAsymTree (X Y A : Type) (a b R_coins : Nat) where
  -- Positivity of coin space.
  hR : 0 < R_coins
  -- Deterministic tree for each coin outcome.
  tree : Fin R_coins → AsymTree X Y A a b

/-- **Randomized Public-Coin Extension (`vy13_lsd_asymmetric_rand_comm_lb`):**
For any public-coin randomized `(a, b)`-asymmetric protocol `P : RandAsymTree _ _ Bool a b R_coins`
having one-sided zero false-positive error on non-disjoint pairs and accepting each disjoint pair
with probability at least `1 / 2` (`2 * acceptCount ≥ R_coins`),
`(K * (2 * m)) ^ K ≤ 2 ^ (K + a + 3) * (K + b + 2) ^ K`. -/
theorem vy13_lsd_asymmetric_rand_comm_lb {K m a b R_coins : Nat}
    (_hK : 1 ≤ K) (hm : 1 ≤ m)
    (P : RandAsymTree (LSDAlice K m) (Fin K → Finset (Fin (2 * m))) Bool a b R_coins)
    (hno_fp : ∀ c x, ∀ y ∈ lsdBobFinset K m,
      (P.tree c).eval x y = true → lsdDisjoint K m x y = true)
    (hacc : ∀ x, ∀ y ∈ lsdBobFinset K m, lsdDisjoint K m x y = true →
      R_coins ≤ 2 * (Finset.univ.filter fun c : Fin R_coins => (P.tree c).eval x y).card) :
    (K * (2 * m)) ^ K ≤ 2 ^ (K + a + 3) * (K + b + 2) ^ K := by
  let R : Finset (LSDAlice K m) := Finset.univ
  let C := lsdBobFinset K m
  let Disj := (R ×ˢ C).filter fun xy => lsdDisjoint K m xy.1 xy.2
  obtain ⟨hden0, hpos0⟩ := lsd_disjoint_pairs_density (K := K) hm
  change 2 ^ K * Disj.card = R.card * C.card at hden0
  change 1 ≤ Disj.card at hpos0
  have hdouble : R_coins * Disj.card ≤
      2 * ∑ c : Fin R_coins, ((R ×ˢ C).filter fun xy => (P.tree c).eval xy.1 xy.2).card := by
    have hsub : ∀ xy ∈ Disj,
        R_coins ≤ 2 * (Finset.univ.filter fun c : Fin R_coins => (P.tree c).eval xy.1 xy.2).card := by
      intro ⟨x, y⟩ hxy
      have hmem := Finset.mem_filter.mp hxy
      exact hacc x y (Finset.mem_product.mp hmem.1).2 hmem.2
    have hsum1 : R_coins * Disj.card ≤
        ∑ xy ∈ Disj, 2 * (Finset.univ.filter fun c : Fin R_coins => (P.tree c).eval xy.1 xy.2).card := by
      calc R_coins * Disj.card
          = ∑ _xy ∈ Disj, R_coins := by simp [Nat.mul_comm]
        _ ≤ ∑ xy ∈ Disj,
              2 * (Finset.univ.filter fun c : Fin R_coins => (P.tree c).eval xy.1 xy.2).card :=
          Finset.sum_le_sum hsub
    rw [← Finset.mul_sum] at hsum1
    refine le_trans hsum1 (Nat.mul_le_mul_left 2 ?_)
    have hle_RC : ∑ xy ∈ Disj,
        (Finset.univ.filter fun c : Fin R_coins => (P.tree c).eval xy.1 xy.2).card ≤
        ∑ xy ∈ R ×ˢ C,
          (Finset.univ.filter fun c : Fin R_coins => (P.tree c).eval xy.1 xy.2).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine le_trans hle_RC (le_of_eq ?_)
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hex_c : ∃ c : Fin R_coins,
      Disj.card ≤ 2 * ((R ×ˢ C).filter fun xy => (P.tree c).eval xy.1 xy.2).card := by
    by_contra hnone
    push Not at hnone
    have hlt_sum : 2 * ∑ c : Fin R_coins,
        ((R ×ˢ C).filter fun xy => (P.tree c).eval xy.1 xy.2).card < R_coins * Disj.card := by
      have : Nonempty (Fin R_coins) := ⟨⟨0, P.hR⟩⟩
      rw [Finset.mul_sum]
      calc ∑ c : Fin R_coins, 2 * ((R ×ˢ C).filter fun xy => (P.tree c).eval xy.1 xy.2).card
          < ∑ _c : Fin R_coins, Disj.card :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hnone c)
        _ = R_coins * Disj.card := by simp
    omega
  obtain ⟨c, hc⟩ := hex_c
  set T := P.tree c
  have hP_pos : 1 ≤ ((R ×ˢ C).filter fun xy => T.eval xy.1 xy.2).card := by omega
  have hP_den : R.card * C.card ≤
      2 ^ (K + 1) * ((R ×ˢ C).filter fun xy => T.eval xy.1 xy.2).card := by
    calc R.card * C.card
        = 2 ^ K * Disj.card := hden0.symm
      _ ≤ 2 ^ K * (2 * ((R ×ˢ C).filter fun xy => T.eval xy.1 xy.2).card) :=
          Nat.mul_le_mul_left _ hc
      _ = 2 ^ (K + 1) * ((R ×ˢ C).filter fun xy => T.eval xy.1 xy.2).card := by
          rw [Nat.pow_succ]; ring
  obtain ⟨R_ℓ, C_ℓ, hmem, hR_big, hC_big⟩ :=
    T.exists_large_true_leaf (D := K + 1) R C hP_pos hP_den
  obtain ⟨_, hC_sub, hmono⟩ := T.mem_leaves_spec R C (true, R_ℓ, C_ℓ) hmem
  dsimp only at hC_sub hmono
  have hR_card : R.card = (2 * m) ^ K := by
    simp [R, Fintype.card_fin]
  have hC_card : C.card = (Nat.choose (2 * m) m) ^ K := card_lsdBobFinset K m
  have hC_pos : 0 < C_ℓ.card := by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hC_big
  let S : Fin K → Finset (Fin (2 * m)) := fun j => R_ℓ.image (fun x => x j)
  have hR_box : R_ℓ.card ≤ ∏ j : Fin K, (S j).card := by
    have hsub : R_ℓ ⊆ Fintype.piFinset S := fun x hx =>
      Fintype.mem_piFinset.mpr (fun j => Finset.mem_image_of_mem _ hx)
    exact le_trans (Finset.card_le_card hsub) (le_of_eq (Fintype.card_piFinset S))
  have hC_box : C_ℓ.card ≤ ∏ j : Fin K, Nat.choose (2 * m - (S j).card) m := by
    have hsub : C_ℓ ⊆
        Fintype.piFinset (fun j : Fin K => Finset.powersetCard m (Finset.univ \ S j)) := by
      intro y hy
      rw [Fintype.mem_piFinset]
      intro j
      have hyC : y ∈ lsdBobFinset K m := hC_sub hy
      simp only [lsdBobFinset, Fintype.mem_piFinset, Finset.mem_powersetCard] at hyC ⊢
      refine ⟨?_, (hyC j).2⟩
      intro v hv
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ v, fun hvS => ?_⟩
      obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hvS
      have htr : lsdDisjoint K m x y = true :=
        hno_fp c x y (hC_sub hy) (hmono x hxR y hy)
      exact (lsdDisjoint_eq_true_iff.mp htr j) hv
    calc C_ℓ.card
        ≤ (Fintype.piFinset (fun j : Fin K => Finset.powersetCard m (Finset.univ \ S j))).card :=
          Finset.card_le_card hsub
      _ = ∏ j : Fin K, Nat.choose (2 * m - (S j).card) m := by
          rw [Fintype.card_piFinset]
          apply Finset.prod_congr rfl
          intro j _
          simp [Finset.card_powersetCard, Finset.card_sdiff]
  have hpow_C : 2 ^ (∑ j : Fin K, (S j).card) * C_ℓ.card ≤ C.card := by
    rw [hC_card, ← Finset.prod_pow_eq_pow_sum]
    calc (∏ j : Fin K, 2 ^ (S j).card) * C_ℓ.card
        ≤ (∏ j : Fin K, 2 ^ (S j).card) *
            (∏ j : Fin K, Nat.choose (2 * m - (S j).card) m) :=
          Nat.mul_le_mul_left _ hC_box
      _ = ∏ j : Fin K, (2 ^ (S j).card * Nat.choose (2 * m - (S j).card) m) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ _j : Fin K, Nat.choose (2 * m) m :=
          Finset.prod_le_prod (fun j _ => two_pow_mul_choose_sub_le hm (S j).card)
      _ = (Nat.choose (2 * m) m) ^ K := by simp
  have hsum_lt : 2 ^ (∑ j : Fin K, (S j).card) < 2 ^ (K + b + 3) := by
    have h4 : 4 * 2 ^ (K + 1 + b) = 2 ^ (K + b + 3) := by
      have : K + 1 + b = K + b + 1 := by omega
      rw [this, show K + b + 3 = (K + b + 1) + 2 from by omega, Nat.pow_add]; ring
    have hlt : 2 ^ (∑ j : Fin K, (S j).card) * C_ℓ.card < 2 ^ (K + b + 3) * C_ℓ.card := by
      rw [← h4]; exact lt_of_le_of_lt hpow_C hC_big
    exact (Nat.mul_lt_mul_right hC_pos).mp hlt
  have hsum_le : ∑ j : Fin K, (S j).card ≤ K + b + 2 := by
    by_contra hgt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : K + b + 3 ≤ ∑ j, (S j).card)
    omega
  have hamgm : K ^ K * R_ℓ.card ≤ (K + b + 2) ^ K :=
    le_trans (Nat.mul_le_mul_left _ hR_box)
      (le_trans (nat_am_gm_fin K (fun j => (S j).card)) (Nat.pow_le_pow_left hsum_le K))
  have h4a : 4 * 2 ^ (K + 1 + a) = 2 ^ (K + a + 3) := by
    have : K + 1 + a = K + a + 1 := by omega
    rw [this, show K + a + 3 = (K + a + 1) + 2 from by omega, Nat.pow_add]; ring
  calc (K * (2 * m)) ^ K
      = K ^ K * R.card := by rw [hR_card, Nat.mul_pow]
    _ ≤ K ^ K * (2 ^ (K + a + 3) * R_ℓ.card) := by
        rw [← h4a]; exact Nat.mul_le_mul_left _ (le_of_lt hR_big)
    _ = 2 ^ (K + a + 3) * (K ^ K * R_ℓ.card) := by ring
    _ ≤ 2 ^ (K + a + 3) * (K + b + 2) ^ K := Nat.mul_le_mul_left _ hamgm

/-! ## Section 2: `Verbin–Yu 2013` Batch Cell-Probe Simulation & `w = Θ(log N)` Word-RAM Bound -/

/-- Helper: `Eq.rec` on `a₁ = a₂` preserves `AsymTree.eval`. -/
theorem AsymTree.eval_cast_alice {X Y A : Type} {a₁ a₂ b : Nat} (h : a₁ = a₂)
    (T : AsymTree X Y A a₁ b) (x : X) (y : Y) :
    (h ▸ T).eval x y = T.eval x y := by
  subst h; rfl

/-- Helper: `Eq.rec` on `b₁ = b₂` preserves `AsymTree.eval`. -/
theorem AsymTree.eval_cast_bob {X Y A : Type} {a b₁ b₂ : Nat} (h : b₁ = b₂)
    (T : AsymTree X Y A a b₁) (x : X) (y : Y) :
    (h ▸ T).eval x y = T.eval x y := by
  subst h; rfl

/-- Alice transmits a bounded natural number `f x < 2 ^ k` bit-by-bit in `k` bits. -/
def AsymTree.sendBitsAlice {X Y A : Type} :
    ∀ (k : Nat) {a b : Nat}, (X → Fin (2 ^ k)) → (Fin (2 ^ k) → AsymTree X Y A a b) →
      AsymTree X Y A (k + a) b
  | 0, a, _, _, cont => (Nat.zero_add a).symm ▸ cont ⟨0, Nat.zero_lt_one⟩
  | k + 1, a, _, f, cont =>
    have hshift : k + 1 + a = (k + a) + 1 := by omega
    hshift ▸ AsymTree.alice
      (fun x => decide (2 ^ k ≤ (f x).val))
      (fun bit =>
        if bit then
          AsymTree.sendBitsAlice k
            (fun x =>
              if h : (f x).val - 2 ^ k < 2 ^ k then ⟨(f x).val - 2 ^ k, h⟩
              else ⟨0, Nat.two_pow_pos k⟩)
            (fun u => cont ⟨u.val + 2 ^ k, by have := u.isLt; rw [Nat.pow_succ]; omega⟩)
        else
          AsymTree.sendBitsAlice k
            (fun x =>
              if h : (f x).val < 2 ^ k then ⟨(f x).val, h⟩
              else ⟨0, Nat.two_pow_pos k⟩)
            (fun u => cont ⟨u.val, by have := u.isLt; rw [Nat.pow_succ]; omega⟩))

/-- Exact evaluation semantics of `AsymTree.sendBitsAlice`. -/
theorem AsymTree.eval_sendBitsAlice {X Y A : Type} :
    ∀ (k : Nat) {a b : Nat} (f : X → Fin (2 ^ k)) (cont : Fin (2 ^ k) → AsymTree X Y A a b)
      (x : X) (y : Y),
      (AsymTree.sendBitsAlice k f cont).eval x y = (cont (f x)).eval x y
  | 0, _, _, f, cont, x, y => by
    unfold AsymTree.sendBitsAlice
    rw [AsymTree.eval_cast_alice]
    have hfx : f x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := (f x).isLt; omega)
    rw [hfx]
  | k + 1, _, _, f, cont, x, y => by
    unfold AsymTree.sendBitsAlice
    rw [AsymTree.eval_cast_alice]
    dsimp only [AsymTree.eval]
    by_cases hge : 2 ^ k ≤ (f x).val
    · simp only [decide_eq_true hge, ↓reduceIte]
      rw [AsymTree.eval_sendBitsAlice]
      have horig : (f x).val < 2 ^ (k + 1) := (f x).isLt
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hsub : (f x).val - 2 ^ k < 2 ^ k := by omega
      simp only [hsub, ↓reduceDIte]
      have hfin : (⟨(f x).val - 2 ^ k + 2 ^ k, by omega⟩ : Fin (2 ^ (k + 1))) = f x :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
    · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      rw [AsymTree.eval_sendBitsAlice]
      have hlt : (f x).val < 2 ^ k := Nat.lt_of_not_ge hge
      simp only [hlt, ↓reduceDIte]

/-- Bob transmits a `w`-bit word `g y : Fin (2 ^ w)` bit-by-bit in `w` bits. -/
def AsymTree.sendBitsBob {X Y A : Type} :
    ∀ (w : Nat) {a b : Nat}, (Y → Fin (2 ^ w)) → (Fin (2 ^ w) → AsymTree X Y A a b) →
      AsymTree X Y A a (w + b)
  | 0, _, b, _, cont => (Nat.zero_add b).symm ▸ cont ⟨0, Nat.zero_lt_one⟩
  | w + 1, _, b, g, cont =>
    have hshift : w + 1 + b = (w + b) + 1 := by omega
    hshift ▸ AsymTree.bob
      (fun y => decide (2 ^ w ≤ (g y).val))
      (fun bit =>
        if bit then
          AsymTree.sendBitsBob w
            (fun y =>
              if h : (g y).val - 2 ^ w < 2 ^ w then ⟨(g y).val - 2 ^ w, h⟩
              else ⟨0, Nat.two_pow_pos w⟩)
            (fun u => cont ⟨u.val + 2 ^ w, by have := u.isLt; rw [Nat.pow_succ]; omega⟩)
        else
          AsymTree.sendBitsBob w
            (fun y =>
              if h : (g y).val < 2 ^ w then ⟨(g y).val, h⟩
              else ⟨0, Nat.two_pow_pos w⟩)
            (fun u => cont ⟨u.val, by have := u.isLt; rw [Nat.pow_succ]; omega⟩))

/-- Exact evaluation semantics of `AsymTree.sendBitsBob`. -/
theorem AsymTree.eval_sendBitsBob {X Y A : Type} :
    ∀ (w : Nat) {a b : Nat} (g : Y → Fin (2 ^ w)) (cont : Fin (2 ^ w) → AsymTree X Y A a b)
      (x : X) (y : Y),
      (AsymTree.sendBitsBob w g cont).eval x y = (cont (g y)).eval x y
  | 0, _, _, g, cont, x, y => by
    unfold AsymTree.sendBitsBob
    rw [AsymTree.eval_cast_bob]
    have hgy : g y = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := (g y).isLt; omega)
    rw [hgy]
  | w + 1, _, _, g, cont, x, y => by
    unfold AsymTree.sendBitsBob
    rw [AsymTree.eval_cast_bob]
    dsimp only [AsymTree.eval]
    by_cases hge : 2 ^ w ≤ (g y).val
    · simp only [decide_eq_true hge, ↓reduceIte]
      rw [AsymTree.eval_sendBitsBob]
      have horig : (g y).val < 2 ^ (w + 1) := (g y).isLt
      have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ 2 w
      have hsub : (g y).val - 2 ^ w < 2 ^ w := by omega
      simp only [hsub, ↓reduceDIte]
      have hfin : (⟨(g y).val - 2 ^ w + 2 ^ w, by omega⟩ : Fin (2 ^ (w + 1))) = g y :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
    · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      rw [AsymTree.eval_sendBitsBob]
      have hlt : (g y).val < 2 ^ w := Nat.lt_of_not_ge hge
      simp only [hlt, ↓reduceDIte]

/-- Bob transmits the `w`-bit cell values `mem y c` for every cell `c` in a known list
`cells : List (Fin s)` using `cells.length * w` bits. -/
def AsymTree.sendCellListBob {X Y A : Type} {s : Nat} (w : Nat)
    (mem : Y → Fin s → Fin (2 ^ w)) :
    ∀ (cells : List (Fin s)) {a b : Nat},
      ((Fin s → Option (Fin (2 ^ w))) → AsymTree X Y A a b) →
      AsymTree X Y A a (cells.length * w + b)
  | [], _, b, cont =>
    (by simp : b = [].length * w + b) ▸ cont (fun _ => none)
  | c :: rest, _, b, cont =>
    have hlen : w + (rest.length * w + b) = (c :: rest).length * w + b := by
      simp only [List.length_cons]; ring
    hlen ▸ AsymTree.sendBitsBob w (fun y => mem y c) (fun val =>
      AsymTree.sendCellListBob w mem rest (fun env =>
        cont (fun c' => if c' = c then some val else env c')))

/-- Exact lookup guarantee of `AsymTree.sendCellListBob`. -/
theorem AsymTree.eval_sendCellListBob {X Y A : Type} {s : Nat} (w : Nat)
    (mem : Y → Fin s → Fin (2 ^ w)) :
    ∀ (cells : List (Fin s)) {a b : Nat}
      (cont : (Fin s → Option (Fin (2 ^ w))) → AsymTree X Y A a b) (x : X) (y : Y),
      ∃ env : Fin s → Option (Fin (2 ^ w)),
        (∀ c ∈ cells, env c = some (mem y c)) ∧
        (AsymTree.sendCellListBob w mem cells cont).eval x y = (cont env).eval x y
  | [], _, _, cont, x, y => by
    refine ⟨fun _ => none, by intro _ h; simp at h, ?_⟩
    unfold AsymTree.sendCellListBob
    exact AsymTree.eval_cast_bob _ _ x y
  | c :: rest, _, _, cont, x, y => by
    obtain ⟨envRest, henvRest, hevRest⟩ :=
      AsymTree.eval_sendCellListBob w mem rest
        (fun env => cont (fun c' => if c' = c then some (mem y c) else env c')) x y
    refine ⟨fun c' => if c' = c then some (mem y c) else envRest c', ?_, ?_⟩
    · intro c' hc'
      rw [List.mem_cons] at hc'
      by_cases heq : c' = c
      · subst heq; simp
      · rcases hc' with rfl | hmem
        · exact False.elim (heq rfl)
        · simp [heq, henvRest c' hmem]
    · unfold AsymTree.sendCellListBob
      rw [AsymTree.eval_cast_bob, AsymTree.eval_sendBitsBob]
      exact hevRest

/-! ### Unordered `≤ K`-Sublist Catalog & Binomial Entropy Bound -/

/-- Computable catalog of all sublists of `List.finRange s` of length at most `K`. -/
def smallSublists (s K : Nat) : List (List (Fin s)) :=
  (List.finRange s).sublists'.filter fun l => decide (l.length ≤ K)

/-- Helper: counting sublists of length `≤ K` of an `n`-element list gives at most `C(n + K, K)`. -/
theorem sublists_filter_length_le_choose :
    ∀ {α : Type} (xs : List α) (K : Nat),
      (xs.sublists'.filter fun l => decide (l.length ≤ K)).length ≤
        Nat.choose (xs.length + K) K := by
  intro α xs
  induction xs with
  | nil =>
    intro K
    simp [List.sublists']
  | cons a rest ih =>
    intro K
    cases K with
    | zero =>
      have h1 : ((a :: rest).sublists'.filter fun l => decide (l.length ≤ 0)) = [[]] := by
        rw [List.sublists'_cons, List.filter_append]
        have hmap : ((List.map (List.cons a) rest.sublists').filter
            fun l => decide (l.length ≤ 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro l hl
          obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
          simp
        rw [hmap, List.append_nil]
        clear ih hmap
        induction rest with
        | nil => rfl
        | cons b rs ihrs =>
          rw [List.sublists'_cons, List.filter_append, ihrs]
          have hm2 : ((List.map (List.cons b) rs.sublists').filter
              fun l => decide (l.length ≤ 0)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro l hl
            obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
            simp
          rw [hm2, List.append_nil]
      rw [h1]
      simp
    | succ k =>
      rw [List.sublists'_cons, List.filter_append, List.length_append]
      have hleft := ih (k + 1)
      have hmap_len : ((List.map (List.cons a) rest.sublists').filter
          fun l => decide (l.length ≤ k + 1)).length =
          (rest.sublists'.filter fun l => decide (l.length ≤ k)).length := by
        rw [List.filter_map, List.length_map]
        congr 2
        funext l
        simp
      rw [hmap_len]
      have hright : (rest.sublists'.filter fun l => decide (l.length ≤ k)).length ≤
          Nat.choose (rest.length + k + 1) k :=
        le_trans (ih k) (Nat.choose_le_choose k (Nat.le_succ (rest.length + k)))
      simp only [List.length_cons]
      have hadd1 : rest.length + 1 + (k + 1) = (rest.length + k + 1) + 1 := by omega
      have hadd2 : rest.length + (k + 1) = rest.length + k + 1 := by omega
      rw [hadd1, Nat.choose_succ_succ]
      rw [hadd2] at hleft
      rw [Nat.add_comm ((rest.length + k + 1).choose k)]
      exact Nat.add_le_add hleft hright

/-- Size bound on `smallSublists s K`: `(smallSublists s K).length ≤ C(s + K, K)`. -/
theorem length_smallSublists_le (s K : Nat) :
    (smallSublists s K).length ≤ Nat.choose (s + K) K := by
  unfold smallSublists
  have h := sublists_filter_length_le_choose (List.finRange s) K
  simpa [List.length_finRange] using h

/-- Elementary factorial lower bound `2 ^ (i - 1) ≤ i!` for `1 ≤ i`. -/
theorem two_pow_pred_le_factorial : ∀ {i : Nat}, 1 ≤ i → 2 ^ (i - 1) ≤ Nat.factorial i
  | 0, h => False.elim (Nat.not_succ_le_zero 0 h)
  | 1, _ => by simp
  | i + 2, _ => by
    have ih := two_pow_pred_le_factorial (i := i + 1) (by omega)
    have hsub1 : i + 1 - 1 = i := by omega
    have hsub2 : i + 2 - 1 = i + 1 := by omega
    rw [hsub1] at ih
    rw [hsub2, Nat.pow_succ, Nat.mul_comm _ 2, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega : 2 ≤ i + 2) ih

/-- Elementary descending-product bound `i! * C(N, i) ≤ N ^ i`. -/
theorem factorial_mul_choose_le_pow (N i : Nat) :
    Nat.factorial i * Nat.choose N i ≤ N ^ i := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow N i

/-- Reversed geometric sum bound `∑_{j < K} 2 ^ (K - j) ≤ 2 * 2 ^ K`. -/
theorem sum_two_pow_sub_le :
    ∀ K : Nat, (∑ j ∈ Finset.range K, 2 ^ (K - j)) ≤ 2 * 2 ^ K
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    have ih := sum_two_pow_sub_le K
    rw [Nat.pow_succ]
    omega

/-- Elementary integer bound `(K + 1) ^ K ≤ 3 * K ^ K` (`(1 + 1 / K) ^ K < e < 3`). -/
theorem succ_pow_self_le_three_mul_pow :
    ∀ K : Nat, (K + 1) ^ K ≤ 3 * K ^ K
  | 0 => by simp
  | K + 1 => by
    set m := K + 1
    have hexp : 2 ^ m * (m + 1) ^ m ≤ 3 * 2 ^ m * m ^ m := by
      have hbin' : (m + 1) ^ m =
          ∑ i ∈ Finset.range (m + 1), m ^ (m - i) * Nat.choose m i := by
        conv_lhs => rw [Nat.add_comm m 1, add_pow]
        apply Finset.sum_congr rfl
        intro i _
        simp
      rw [hbin', Finset.mul_sum, Finset.sum_range_succ']
      have hterm : ∀ j ∈ Finset.range m,
          2 ^ m * (m ^ (m - (j + 1)) * Nat.choose m (j + 1)) ≤ 2 ^ (m - j) * m ^ m := by
        intro j hj
        have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
        have hpow_split : 2 ^ m = 2 ^ (m - j) * 2 ^ j := by
          rw [← Nat.pow_add]; congr 1; omega
        have hfac : 2 ^ j ≤ Nat.factorial (j + 1) := by
          have h := two_pow_pred_le_factorial (i := j + 1) (Nat.succ_pos j)
          simpa using h
        have hch : Nat.factorial (j + 1) * Nat.choose m (j + 1) ≤ m ^ (j + 1) :=
          factorial_mul_choose_le_pow m (j + 1)
        have hmpow : m ^ (m - (j + 1)) * m ^ (j + 1) = m ^ m := by
          rw [← Nat.pow_add]; congr 1; omega
        calc 2 ^ m * (m ^ (m - (j + 1)) * Nat.choose m (j + 1))
            = 2 ^ (m - j) * (m ^ (m - (j + 1)) * (2 ^ j * Nat.choose m (j + 1))) := by
                rw [hpow_split]; ring
          _ ≤ 2 ^ (m - j) * (m ^ (m - (j + 1)) *
                (Nat.factorial (j + 1) * Nat.choose m (j + 1))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfac))
          _ ≤ 2 ^ (m - j) * (m ^ (m - (j + 1)) * m ^ (j + 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hch)
          _ = 2 ^ (m - j) * m ^ m := by rw [hmpow]
      have hsum_le : (∑ j ∈ Finset.range m,
          2 ^ m * (m ^ (m - (j + 1)) * Nat.choose m (j + 1))) ≤ 2 * 2 ^ m * m ^ m := by
        calc (∑ j ∈ Finset.range m, 2 ^ m * (m ^ (m - (j + 1)) * Nat.choose m (j + 1)))
            ≤ ∑ j ∈ Finset.range m, 2 ^ (m - j) * m ^ m := Finset.sum_le_sum hterm
          _ = (∑ j ∈ Finset.range m, 2 ^ (m - j)) * m ^ m := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * 2 ^ m) * m ^ m := Nat.mul_le_mul_right _ (sum_two_pow_sub_le m)
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.mul_one]
      linarith
    have h2pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hrew : 3 * 2 ^ m * m ^ m = 2 ^ m * (3 * m ^ m) := by ring
    rw [hrew] at hexp
    exact Nat.le_of_mul_le_mul_left hexp h2pos

/-- Stirling-direction lower bound `K ^ K ≤ 3 ^ K * K!` for all `K : Nat`. -/
theorem self_pow_le_three_pow_mul_factorial :
    ∀ K : Nat, K ^ K ≤ 3 ^ K * Nat.factorial K
  | 0 => by simp
  | K + 1 => by
    have ih := self_pow_le_three_pow_mul_factorial K
    calc (K + 1) ^ (K + 1)
        = (K + 1) * (K + 1) ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (K + 1) * (3 * K ^ K) :=
          Nat.mul_le_mul_left _ (succ_pow_self_le_three_mul_pow K)
      _ = 3 * (K + 1) * K ^ K := by ring
      _ ≤ 3 * (K + 1) * (3 ^ K * Nat.factorial K) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (K + 1) * Nat.factorial (K + 1) := by
          rw [Nat.pow_succ, Nat.factorial_succ]; ring

/-- Elementary binomial upper bound `K ^ K * C(N, K) ≤ (3 * N) ^ K`. -/
theorem pow_self_mul_choose_le (N K : Nat) :
    K ^ K * Nat.choose N K ≤ (3 * N) ^ K := by
  calc K ^ K * Nat.choose N K
      ≤ (3 ^ K * Nat.factorial K) * Nat.choose N K :=
        Nat.mul_le_mul_right _ (self_pow_le_three_pow_mul_factorial K)
    _ = 3 ^ K * (Nat.factorial K * Nat.choose N K) := by ring
    _ ≤ 3 ^ K * N ^ K := Nat.mul_le_mul_left _ (factorial_mul_choose_le_pow N K)
    _ = (3 * N) ^ K := (Nat.mul_pow 3 N K).symm

/-- Per-query Alice bit budget per round in the `Verbin–Yu 2013` batch simulation:
`Nat.log 2 (3 * (s / K + 2)) + 1`. -/
def batchRoundBitsPerQuery (s K : Nat) : Nat :=
  Nat.log 2 (3 * (s / K + 2)) + 1

/-- Catalog capacity theorem: for `1 ≤ K`, `(smallSublists s K).length < 2 ^ (K * batchRoundBitsPerQuery s K)`. -/
theorem length_smallSublists_lt_two_pow {s K : Nat} (hK : 1 ≤ K) :
    (smallSublists s K).length < 2 ^ (K * batchRoundBitsPerQuery s K) := by
  have hK_pos : 0 < K := hK
  have hKK_pos : 0 < K ^ K := Nat.pow_pos hK_pos
  have hsK : s + K ≤ K * (s / K + 2) := by
    have hdiv : s < K * (s / K + 1) := by
      have h1 := Nat.div_add_mod s K
      have h2 := Nat.mod_lt s hK_pos
      linarith
    have hexp : K * (s / K + 2) = K * (s / K + 1) + K := by ring
    omega
  have hch_le : Nat.choose (s + K) K ≤ (3 * (s / K + 2)) ^ K := by
    have h1 := pow_self_mul_choose_le (s + K) K
    have h2 : (3 * (s + K)) ^ K ≤ K ^ K * (3 * (s / K + 2)) ^ K := by
      rw [← Nat.mul_pow]
      apply Nat.pow_le_pow_left _ K
      calc 3 * (s + K)
          ≤ 3 * (K * (s / K + 2)) := Nat.mul_le_mul_left 3 hsK
        _ = K * (3 * (s / K + 2)) := by ring
    exact Nat.le_of_mul_le_mul_left (le_trans h1 h2) hKK_pos
  have hlt_pow : 3 * (s / K + 2) < 2 ^ batchRoundBitsPerQuery s K :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 * (s / K + 2))
  have hpowK : (3 * (s / K + 2)) ^ K < (2 ^ batchRoundBitsPerQuery s K) ^ K :=
    Nat.pow_lt_pow_left hlt_pow (by omega : K ≠ 0)
  rw [← Nat.pow_mul, Nat.mul_comm _ K] at hpowK
  exact lt_of_le_of_lt (le_trans (length_smallSublists_le s K) hch_le) hpowK

/-- Optional root cell probed by a `CellProbeTree` (`none` at a leaf). -/
def rootCellOpt {s : Nat} {W A : Type} : CellProbeTree s W A → Option (Fin s)
  | .leaf _ => none
  | .branch c _ => some c

/-- Sorted sublist of distinct cells probed at the current frontier of `K` parallel trees. -/
def activeCellSublist {s K : Nat} {W A : Type}
    (Ts : Fin K → CellProbeTree s W A) : List (Fin s) :=
  (List.finRange s).filter fun c =>
    (List.finRange K).any fun j => rootCellOpt (Ts j) == some c

/-- Every `activeCellSublist Ts` has length at most `K` and belongs to `smallSublists s K`. -/
theorem activeCellSublist_mem_smallSublists {s K : Nat} {W A : Type}
    (Ts : Fin K → CellProbeTree s W A) :
    (activeCellSublist Ts).length ≤ K ∧ activeCellSublist Ts ∈ smallSublists s K := by
  have hlen : (activeCellSublist Ts).length ≤ K := by
    have hnodup : (activeCellSublist Ts).Nodup :=
      (List.nodup_finRange s).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    let B : Fin K → Finset (Fin s) := fun j =>
      match rootCellOpt (Ts j) with
      | none => ∅
      | some c => {c}
    have hsub : (activeCellSublist Ts).toFinset ⊆ Finset.univ.biUnion B := by
      intro c hc
      rw [List.mem_toFinset] at hc
      unfold activeCellSublist at hc
      have hfilt := List.mem_filter.mp hc
      have hany := List.any_eq_true.mp hfilt.2
      obtain ⟨j, _, hj⟩ := hany
      have hreq : rootCellOpt (Ts j) = some c := eq_of_beq hj
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      dsimp only [B]
      rw [hreq]
      exact Finset.mem_singleton_self c
    calc (activeCellSublist Ts).toFinset.card
        ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin K, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin K, 1 := by
          apply Finset.sum_le_sum
          intro j _
          dsimp only [B]
          cases rootCellOpt (Ts j) <;> simp
      _ = K := by simp
  refine ⟨hlen, ?_⟩
  unfold smallSublists
  exact List.mem_filter.mpr ⟨List.mem_sublists'.mpr List.filter_sublist, decide_eq_true hlen⟩

/-- Advance a single `CellProbeTree` by one probe using the Partial cell map `env`. -/
def stepProbeTree {s w : Nat} {A : Type} (env : Fin s → Option (Fin (2 ^ w))) :
    CellProbeTree s (Fin (2 ^ w)) A → CellProbeTree s (Fin (2 ^ w)) A
  | .leaf ans => .leaf ans
  | .branch c next =>
    match env c with
    | some v => next v
    | none => .branch c next

/-- If `env` agrees with `mem` on `activeCellSublist Ts`, stepping every `Ts j` preserves `.eval mem`
and decrements `HasDepthLe (t + 1)` to `HasDepthLe t`. -/
theorem stepProbeTree_spec {s K w t : Nat} {A : Type}
    (Ts : Fin K → CellProbeTree s (Fin (2 ^ w)) A)
    (mem : Fin s → Fin (2 ^ w))
    (env : Fin s → Option (Fin (2 ^ w)))
    (henv : ∀ c ∈ activeCellSublist Ts, env c = some (mem c))
    (hdepth : ∀ j : Fin K, (Ts j).HasDepthLe (t + 1)) :
    ∀ j : Fin K,
      (stepProbeTree env (Ts j)).eval mem = (Ts j).eval mem ∧
      (stepProbeTree env (Ts j)).HasDepthLe t := by
  intro j
  cases hT : Ts j with
  | leaf ans =>
    exact ⟨rfl, .leaf ans t⟩
  | branch c next =>
    have hc_mem : c ∈ activeCellSublist Ts := by
      unfold activeCellSublist
      refine List.mem_filter.mpr ⟨List.mem_finRange c, List.any_eq_true.mpr ?_⟩
      exact ⟨j, List.mem_finRange j, by simp [rootCellOpt, hT]⟩
    have hec : env c = some (mem c) := henv c hc_mem
    have hd_j := hT ▸ hdepth j
    cases hd_j with
    | branch _ _ _ hnext =>
      dsimp only [stepProbeTree]
      rw [hec]
      exact ⟨rfl, hnext (mem c)⟩

/-- Extract the leaf answer of a depth-`0` `CellProbeTree` (with fallback `defaultAns` on unreachable
branches). -/
def extractLeafAns {s : Nat} {W A : Type} (defaultAns : A) : CellProbeTree s W A → A
  | .leaf ans => ans
  | .branch _ _ => defaultAns

/-- On any `CellProbeTree` satisfying `HasDepthLe 0`, `extractLeafAns` equals `T.eval mem`. -/
theorem extractLeafAns_eq_eval {s : Nat} {W A : Type} (defaultAns : A)
    {T : CellProbeTree s W A} (hd : T.HasDepthLe 0) (mem : Fin s → W) :
    extractLeafAns defaultAns T = T.eval mem := by
  cases hd with
  | leaf _ _ => rfl

/-- Constructive `t`-round batch `AsymTree` simulating the conjunction of `K` parallel adaptive
Boolean `CellProbeTree`s using `t * (K * batchRoundBitsPerQuery s K) + 1` Alice bits and
`t * (K * w)` Bob bits. -/
def simBatchConjunction {X Y : Type} {s K : Nat} (hK : 1 ≤ K) (w : Nat)
    (mem : Y → Fin s → Fin (2 ^ w)) :
    ∀ (t : Nat), (X → Fin K → CellProbeTree s (Fin (2 ^ w)) Bool) →
      AsymTree X Y Bool (t * (K * batchRoundBitsPerQuery s K) + 1) (t * (K * w))
  | 0, Ts =>
    have ha0 : 1 = 0 * (K * batchRoundBitsPerQuery s K) + 1 := by simp
    have hb0 : 0 = 0 * (K * w) := by simp
    ha0 ▸ (hb0 ▸ AsymTree.alice
      (fun x => (List.finRange K).all fun j => extractLeafAns false (Ts x j))
      (fun ans => AsymTree.leaf ans))
  | t + 1, Ts =>
    let aq := batchRoundBitsPerQuery s K
    let cat := smallSublists s K
    have hcat_lt : cat.length < 2 ^ (K * aq) := length_smallSublists_lt_two_pow hK
    have ha_eq : K * aq + (t * (K * aq) + 1) = (t + 1) * (K * aq) + 1 := by ring
    have hb_eq : K * w + t * (K * w) = (t + 1) * (K * w) := by ring
    ha_eq ▸ (hb_eq ▸ AsymTree.sendBitsAlice (K * aq)
      (fun x =>
        let idx := cat.idxOf (activeCellSublist (Ts x))
        if h : idx < 2 ^ (K * aq) then ⟨idx, h⟩
        else ⟨0, Nat.two_pow_pos (K * aq)⟩)
      (fun code =>
        let cells := (cat[code.val]?).getD []
        let cellsCap := cells.take K
        have hcap_le : cellsCap.length * w + t * (K * w) ≤ K * w + t * (K * w) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right w (List.length_take_le K cells)) _
        (AsymTree.sendCellListBob w mem cellsCap (fun env =>
          simBatchConjunction hK w mem t
            (fun x j => stepProbeTree env (Ts x j)))).weaken (le_refl _) hcap_le))

/-- Exact pointwise evaluation guarantee of `simBatchConjunction` whenever `(Ts x j)` has probe
depth at most `t` for every `j : Fin K`. -/
theorem simBatchConjunction_eval {X Y : Type} {s K : Nat} (hK : 1 ≤ K) (w : Nat)
    (mem : Y → Fin s → Fin (2 ^ w)) :
    ∀ (t : Nat) (Ts : X → Fin K → CellProbeTree s (Fin (2 ^ w)) Bool) (x : X) (y : Y),
      (∀ j : Fin K, (Ts x j).HasDepthLe t) →
      (simBatchConjunction hK w mem t Ts).eval x y =
        ((List.finRange K).all fun j => (Ts x j).eval (mem y))
  | 0, Ts, x, y, hdepth => by
    unfold simBatchConjunction
    rw [AsymTree.eval_cast_alice, AsymTree.eval_cast_bob]
    dsimp only [AsymTree.eval]
    congr 1
    funext j
    exact extractLeafAns_eq_eval false (hdepth j) (mem y)
  | t + 1, Ts, x, y, hdepth => by
    unfold simBatchConjunction
    rw [AsymTree.eval_cast_alice, AsymTree.eval_cast_bob, AsymTree.eval_sendBitsAlice]
    let aq := batchRoundBitsPerQuery s K
    let cat := smallSublists s K
    have hcat_lt : cat.length < 2 ^ (K * aq) := length_smallSublists_lt_two_pow hK
    obtain ⟨hlen_act, hmem_act⟩ := activeCellSublist_mem_smallSublists (Ts x)
    have hidx_lt_cat : cat.idxOf (activeCellSublist (Ts x)) < cat.length :=
      List.idxOf_lt_length_of_mem hmem_act
    have hidx_lt_pow : cat.idxOf (activeCellSublist (Ts x)) < 2 ^ (K * aq) :=
      lt_trans hidx_lt_cat hcat_lt
    dsimp only [cat, aq] at hidx_lt_cat hidx_lt_pow
    have hcode :
        (if h : (smallSublists s K).idxOf (activeCellSublist (Ts x)) <
            2 ^ (K * batchRoundBitsPerQuery s K)
         then (⟨(smallSublists s K).idxOf (activeCellSublist (Ts x)), h⟩ :
           Fin (2 ^ (K * batchRoundBitsPerQuery s K)))
         else ⟨0, Nat.two_pow_pos (K * batchRoundBitsPerQuery s K)⟩).val =
        (smallSublists s K).idxOf (activeCellSublist (Ts x)) := by
      simp [hidx_lt_pow]
    dsimp only
    rw [AsymTree.eval_weaken, hcode]
    have hget : ((smallSublists s K)[(smallSublists s K).idxOf (activeCellSublist (Ts x))]?).getD [] =
        activeCellSublist (Ts x) := by
      rw [List.getElem?_eq_getElem hidx_lt_cat, Option.getD_some, List.getElem_idxOf hidx_lt_cat]
    have htake : (((smallSublists s K)[(smallSublists s K).idxOf
        (activeCellSublist (Ts x))]?).getD []).take K = activeCellSublist (Ts x) := by
      rw [hget]
      exact List.take_of_length_le hlen_act
    obtain ⟨env, henv, hev_bob⟩ := AsymTree.eval_sendCellListBob w mem
      ((((smallSublists s K)[(smallSublists s K).idxOf (activeCellSublist (Ts x))]?).getD []).take K)
      (fun env => simBatchConjunction hK w mem t (fun x' j => stepProbeTree env (Ts x' j))) x y
    rw [hev_bob]
    rw [htake] at henv
    have hstep := stepProbeTree_spec (Ts x) (mem y) env henv hdepth
    rw [simBatchConjunction_eval hK w mem t
      (fun x' j => stepProbeTree env (Ts x' j)) x y (fun j => (hstep j).2)]
    congr 1
    funext j
    exact (hstep j).1

/-- **`Verbin–Yu 2013` Batch `K`-Query Cell-Probe-to-Asymmetric-Communication Simulation
(`vy13_batch_cell_probe_to_asymTree`):**
Given any deterministic `t`-probe `SuccinctDS` `D` (`s` cells of `w`-bit words) solving a Boolean
query problem `target : Dom → Q → Bool`, `K ≥ 1` parallel queries `(qs x 0, ..., qs x (K - 1))`
against database `db y : Dom` can be simulated by an `AsymTree` using
`t * (K * batchRoundBitsPerQuery s K) + 1` Alice bits and `t * (K * w)` Bob bits. -/
def vy13_batch_cell_probe_to_asymTree {Dom Q X Y : Type} {s K w t : Nat} (hK : 1 ≤ K)
    {target : Dom → Q → Bool}
    (D : SuccinctDS Dom Q Bool s (Fin (2 ^ w)) t target)
    (qs : X → Fin K → Q) (db : Y → Dom) :
    AsymTree X Y Bool (t * (K * batchRoundBitsPerQuery s K) + 1) (t * (K * w)) :=
  simBatchConjunction hK w (fun y => D.encode (db y)) t (fun x j => D.query (qs x j))

/-- Exact correctness of `vy13_batch_cell_probe_to_asymTree`. -/
theorem vy13_batch_cell_probe_to_asymTree_eval {Dom Q X Y : Type} {s K w t : Nat} (hK : 1 ≤ K)
    {target : Dom → Q → Bool}
    (D : SuccinctDS Dom Q Bool s (Fin (2 ^ w)) t target)
    (qs : X → Fin K → Q) (db : Y → Dom) (x : X) (y : Y) :
    (vy13_batch_cell_probe_to_asymTree hK D qs db).eval x y =
      ((List.finRange K).all fun j => target (db y) (qs x j)) := by
  unfold vy13_batch_cell_probe_to_asymTree
  rw [simBatchConjunction_eval hK w (fun y => D.encode (db y)) t
    (fun x j => D.query (qs x j)) x y (fun j => D.depth_le (qs x j))]
  congr 1
  funext j
  exact D.correct (db y) (qs x j)

/-- Helper logarithm upper bound `2 ^ (Nat.log 2 n + 1) ≤ 2 * n` for `1 ≤ n`. -/
theorem two_pow_log2_succ_le_two_mul {n : Nat} (hn : 1 ≤ n) :
    2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
  rw [Nat.pow_succ, Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

/-- **`Verbin–Yu 2013` Batch `LSD(K, 2 * m)` Cell-Probe Trade-Off (`vy13_batch_lsd_cell_probe_lb`):**
Whenever a deterministic `t`-probe `[s, w]` cell-probe data structure `D` embeds `LSD(K, 2 * m)`
(`1 ≤ K`, `1 ≤ m`) via `K` parallel queries `qOf : Fin K → Fin (2 * m) → Q` and database map
`dbOf : (Fin K → Finset (Fin (2 * m))) → Dom` satisfying
`∀ y ∈ lsdBobFinset K m, ∀ j i, target (dbOf y) (qOf j i) = decide (i ∉ y j)`,
the parameters `(K, m, s, w, t)` satisfy:
`2 * m ≤ 16 * (6 * (s / K + 2)) ^ t * (t * w + 2)`. -/
theorem vy13_batch_lsd_cell_probe_lb {Dom Q : Type} {s K m w t : Nat}
    (hK : 1 ≤ K) (hm : 1 ≤ m)
    {target : Dom → Q → Bool}
    (D : SuccinctDS Dom Q Bool s (Fin (2 ^ w)) t target)
    (qOf : Fin K → Fin (2 * m) → Q)
    (dbOf : (Fin K → Finset (Fin (2 * m))) → Dom)
    (hemb : ∀ y ∈ lsdBobFinset K m, ∀ (j : Fin K) (i : Fin (2 * m)),
      target (dbOf y) (qOf j i) = decide (i ∉ y j)) :
    2 * m ≤ 16 * (6 * (s / K + 2)) ^ t * (t * w + 2) := by
  let T := vy13_batch_cell_probe_to_asymTree hK D (fun (x : LSDAlice K m) j => qOf j (x j)) dbOf
  have hcorr : ∀ x, ∀ y ∈ lsdBobFinset K m, T.eval x y = lsdDisjoint K m x y := by
    intro x y hy
    dsimp only [T]
    rw [vy13_batch_cell_probe_to_asymTree_eval]
    unfold lsdDisjoint
    congr 1
    funext j
    exact hemb y hy j (x j)
  have hlb := vy13_lsd_asymmetric_comm_lb hK hm T hcorr
  -- Simplify `2 ^ (K + a + 2) * (K + b + 1) ^ K ≤ (K * (16 * (6 * (s / K + 2)) ^ t * (t * w + 2))) ^ K`:
  let aq := batchRoundBitsPerQuery s K
  have haq_pow : 2 ^ aq ≤ 6 * (s / K + 2) := by
    dsimp only [aq, batchRoundBitsPerQuery]
    have hpos3 : 1 ≤ 3 * (s / K + 2) :=
      Nat.succ_le_of_lt (Nat.mul_pos (by decide) (Nat.succ_pos _))
    calc 2 ^ (Nat.log 2 (3 * (s / K + 2)) + 1)
        ≤ 2 * (3 * (s / K + 2)) := two_pow_log2_succ_le_two_mul hpos3
      _ = 6 * (s / K + 2) := by ring
  have hexp_a : K + (t * (K * aq) + 1) + 2 ≤ K * (4 + t * aq) := by
    have hK3 : K + 3 ≤ 4 * K := by omega
    have hmul : t * (K * aq) = K * (t * aq) := by ring
    linarith
  have hpow_a : 2 ^ (K + (t * (K * aq) + 1) + 2) ≤ (16 * (6 * (s / K + 2)) ^ t) ^ K := by
    calc 2 ^ (K + (t * (K * aq) + 1) + 2)
        ≤ 2 ^ (K * (4 + t * aq)) := Nat.pow_le_pow_right (by decide) hexp_a
      _ = (2 ^ (4 + t * aq)) ^ K := by rw [Nat.mul_comm K, Nat.pow_mul]
      _ = (16 * (2 ^ aq) ^ t) ^ K := by
          rw [Nat.pow_add, show (2 ^ 4 : Nat) = 16 from by decide, Nat.mul_comm t aq, Nat.pow_mul]
      _ ≤ (16 * (6 * (s / K + 2)) ^ t) ^ K :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left haq_pow t)) K
  have hpow_b : (K + t * (K * w) + 1) ^ K ≤ (K * (t * w + 2)) ^ K := by
    apply Nat.pow_le_pow_left _ K
    have : t * (K * w) = K * (t * w) := by ring
    have : K * (t * w + 2) = K * (t * w) + 2 * K := by ring
    omega
  have hcomb : (K * (2 * m)) ^ K ≤ (K * (16 * (6 * (s / K + 2)) ^ t * (t * w + 2))) ^ K := by
    calc (K * (2 * m)) ^ K
        ≤ 2 ^ (K + (t * (K * aq) + 1) + 2) * (K + t * (K * w) + 1) ^ K := hlb
      _ ≤ (16 * (6 * (s / K + 2)) ^ t) ^ K * (K * (t * w + 2)) ^ K :=
          Nat.mul_le_mul hpow_a hpow_b
      _ = ((16 * (6 * (s / K + 2)) ^ t) * (K * (t * w + 2))) ^ K := (Nat.mul_pow _ _ K).symm
      _ = (K * (16 * (6 * (s / K + 2)) ^ t * (t * w + 2))) ^ K := by
          congr 1; ring
  have hbase : K * (2 * m) ≤ K * (16 * (6 * (s / K + 2)) ^ t * (t * w + 2)) := by
    by_contra hgt
    have hlt_pow : (K * (16 * (6 * (s / K + 2)) ^ t * (t * w + 2))) ^ K < (K * (2 * m)) ^ K :=
      Nat.pow_lt_pow_left (Nat.lt_of_not_ge hgt) (by omega : K ≠ 0)
    omega
  exact Nat.le_of_mul_le_mul_left hbase (by omega : 0 < K)

/-- Explicit Word-RAM word-size guard `w = Θ(log N)`: `Nat.log 2 N ≤ c_lo * w` and
`w ≤ c_hi * Nat.log 2 N` (`1 ≤ c_lo ≤ c_hi`). -/
def WordSizeThetaLogN (c_lo c_hi N w : Nat) : Prop :=
  1 ≤ c_lo ∧ c_lo ≤ c_hi ∧ Nat.log 2 N ≤ c_lo * w ∧ w ≤ c_hi * Nat.log 2 N

/-- **`Verbin–Yu 2013` Word-RAM `Ω(log N / log log N)` Lower Bound under `w = Θ(log N)`
(`vy13_word_ram_log_over_loglog_lb`):**
Under the explicit Word-RAM word-size hypothesis `WordSizeThetaLogN c_lo c_hi N w` (`w = Θ(log N)`),
polylogarithmic per-query space overhead `s / K ≤ (Nat.log 2 N) ^ c_s`, and polynomial LSD block
width `Nat.log 2 N ≤ c_gap * Nat.log 2 (2 * m)` (`4 ≤ N`, `1 ≤ t`), any deterministic `t`-probe
`[s, w]` cell-probe data structure `D` embedding `LSD(K, 2 * m)` satisfies:
`Nat.log 2 N ≤ c_gap * (t * ((2 * c_s + 5) * Nat.log 2 (c_hi * Nat.log 2 N + 2) + Nat.log 2 (t + 2) + 8))`
(forcing `t = Ω(log N / log log N)`). -/
theorem vy13_word_ram_log_over_loglog_lb {Dom Q : Type}
    {s K m w t N c_lo c_hi c_s c_gap : Nat}
    (hK : 1 ≤ K) (hm : 1 ≤ m) (ht : 1 ≤ t) (hN : 4 ≤ N)
    (hword : WordSizeThetaLogN c_lo c_hi N w)
    (hspace : s / K ≤ (Nat.log 2 N) ^ c_s)
    (hgap : Nat.log 2 N ≤ c_gap * Nat.log 2 (2 * m))
    {target : Dom → Q → Bool}
    (D : SuccinctDS Dom Q Bool s (Fin (2 ^ w)) t target)
    (qOf : Fin K → Fin (2 * m) → Q)
    (dbOf : (Fin K → Finset (Fin (2 * m))) → Dom)
    (hemb : ∀ y ∈ lsdBobFinset K m, ∀ (j : Fin K) (i : Fin (2 * m)),
      target (dbOf y) (qOf j i) = decide (i ∉ y j)) :
    Nat.log 2 N ≤
      c_gap * (t * ((2 * c_s + 5) * Nat.log 2 (c_hi * Nat.log 2 N + 2) +
        Nat.log 2 (t + 2) + 8)) := by
  have hbatch := vy13_batch_lsd_cell_probe_lb hK hm D qOf dbOf hemb
  rcases hword with ⟨hclo, hclohi, _hlog_le_w, hw_le_log⟩
  have hlogN_ge2 : 2 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ N)
  have hchi_pos : 1 ≤ c_hi := le_trans hclo hclohi
  set L := c_hi * Nat.log 2 N + 2
  have hL_ge4 : 4 ≤ L := by
    have : 2 ≤ c_hi * Nat.log 2 N := by nlinarith
    omega
  have hlogL_ge2 : 2 ≤ Nat.log 2 L :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ L)
  have hL_pow : L ≤ 2 ^ (Nat.log 2 L + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L)
  have hbase_le : 6 * (s / K + 2) ≤ 2 ^ ((2 * c_s + 4) * Nat.log 2 L) := by
    have hlogN_le_L : Nat.log 2 N ≤ L := by
      have : 1 * Nat.log 2 N ≤ c_hi * Nat.log 2 N := Nat.mul_le_mul_right _ hchi_pos
      omega
    have hsK_le : 6 * (s / K + 2) ≤ 8 * L ^ (c_s + 1) := by
      have h1 : s / K ≤ L ^ c_s :=
        le_trans hspace (Nat.pow_le_pow_left hlogN_le_L c_s)
      have h2 : 1 ≤ L ^ c_s := Nat.one_le_pow c_s L (by omega)
      have h3 : s / K + 2 ≤ 3 * L ^ c_s := by omega
      calc 6 * (s / K + 2)
          ≤ 6 * (3 * L ^ c_s) := Nat.mul_le_mul_left 6 h3
        _ = 18 * L ^ c_s := by ring
        _ ≤ (8 * L) * L ^ c_s := Nat.mul_le_mul_right _ (by omega : 18 ≤ 8 * L)
        _ = 8 * L ^ (c_s + 1) := by rw [Nat.pow_succ]; ring
    calc 6 * (s / K + 2)
        ≤ 8 * L ^ (c_s + 1) := hsK_le
      _ ≤ 2 ^ 3 * (2 ^ (Nat.log 2 L + 1)) ^ (c_s + 1) :=
          Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hL_pow (c_s + 1))
      _ = 2 ^ (3 + (Nat.log 2 L + 1) * (c_s + 1)) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ ((2 * c_s + 4) * Nat.log 2 L) := by
          apply Nat.pow_le_pow_right (by decide)
          have hcmul : c_s * 2 ≤ c_s * Nat.log 2 L := Nat.mul_le_mul_left c_s hlogL_ge2
          nlinarith
  have htw_le : t * w + 2 ≤ 2 ^ (Nat.log 2 (t + 2) + Nat.log 2 L + 3) := by
    have hw_L : w + 2 ≤ 2 * L := by
      have : w ≤ c_hi * Nat.log 2 N := hw_le_log
      dsimp only [L]; omega
    have ht_pow : t + 2 ≤ 2 ^ (Nat.log 2 (t + 2) + 1) :=
      le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t + 2))
    calc t * w + 2
        ≤ (t + 2) * (w + 2) := by nlinarith
      _ ≤ (t + 2) * (2 * L) := Nat.mul_le_mul_left _ hw_L
      _ ≤ 2 ^ (Nat.log 2 (t + 2) + 1) * (2 * 2 ^ (Nat.log 2 L + 1)) :=
          Nat.mul_le_mul ht_pow (Nat.mul_le_mul_left 2 hL_pow)
      _ = 2 ^ (Nat.log 2 (t + 2) + Nat.log 2 L + 3) := by
          have hdouble : 2 * 2 ^ (Nat.log 2 L + 1) = 2 ^ ((Nat.log 2 L + 1) + 1) := by
            conv_rhs => rw [Nat.pow_succ, Nat.mul_comm]
          rw [hdouble, ← Nat.pow_add]
          congr 1; omega
  let E := t * ((2 * c_s + 5) * Nat.log 2 L + Nat.log 2 (t + 2) + 8)
  have h2m_pow : 2 * m ≤ 2 ^ E := by
    calc 2 * m
        ≤ 16 * (6 * (s / K + 2)) ^ t * (t * w + 2) := hbatch
      _ ≤ 2 ^ 4 * (2 ^ ((2 * c_s + 4) * Nat.log 2 L)) ^ t *
            2 ^ (Nat.log 2 (t + 2) + Nat.log 2 L + 3) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hbase_le t)) htw_le
      _ = 2 ^ (4 + ((2 * c_s + 4) * Nat.log 2 L) * t +
            (Nat.log 2 (t + 2) + Nat.log 2 L + 3)) := by
          rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ E := by
          apply Nat.pow_le_pow_right (by decide)
          dsimp only [E]
          have h1 : 1 * Nat.log 2 L ≤ t * Nat.log 2 L := Nat.mul_le_mul_right _ ht
          have h2 : 1 * Nat.log 2 (t + 2) ≤ t * Nat.log 2 (t + 2) := Nat.mul_le_mul_right _ ht
          nlinarith
  have hlog2m : Nat.log 2 (2 * m) ≤ E := by
    have h1 := Nat.log_mono_right (b := 2) h2m_pow
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  exact le_trans hgap (Nat.mul_le_mul_left c_gap hlog2m)

/-! ## Section 3: Constructive Colored-Predecessor-to-SLP Compiler & Unconditional SLP Bound -/

/-- Shared binary-power base SLP `powerBaseSLP ℓ` of exact size `2 * (ℓ + 1)` where variable `2 * i`
expands to `List.replicate (2 ^ i) false` and variable `2 * i + 1` expands to
`List.replicate (2 ^ i) true` for every `i ≤ ℓ`. -/
def powerBaseSLP : Nat → SLP Bool
  | 0 => (((SLP.empty Bool).pushTerm false).1.pushTerm true).1
  | ℓ + 1 =>
    let G := powerBaseSLP ℓ
    if h : 2 * ℓ + 1 < G.size then
      let pF := G.pushConcat (2 * ℓ) (2 * ℓ) (by omega) (by omega)
      have hF : 2 * ℓ + 1 < pF.1.size := lt_of_lt_of_le h (G.pushConcat_spec _ _ _ _).1.size_le
      (pF.1.pushConcat (2 * ℓ + 1) (2 * ℓ + 1) hF hF).1
    else
      G

/-- Exact size and binary-power expansion invariants of `powerBaseSLP ℓ`. -/
theorem powerBaseSLP_spec :
    ∀ ℓ : Nat,
      (powerBaseSLP ℓ).size = 2 * (ℓ + 1) ∧
      ∀ i ≤ ℓ,
        (powerBaseSLP ℓ).evalVar (2 * i) = List.replicate (2 ^ i) false ∧
        (powerBaseSLP ℓ).evalVar (2 * i + 1) = List.replicate (2 ^ i) true
  | 0 => by
    refine ⟨by decide, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    decide
  | ℓ + 1 => by
    obtain ⟨hsz, hev⟩ := powerBaseSLP_spec ℓ
    have hlt_raw : 2 * ℓ + 1 < (powerBaseSLP ℓ).size := by omega
    unfold powerBaseSLP
    simp only [hlt_raw, ↓reduceDIte]
    set G := powerBaseSLP ℓ
    have hlt : 2 * ℓ + 1 < G.size := hlt_raw
    have h0 : 2 * ℓ < G.size := by omega
    let pF := G.pushConcat (2 * ℓ) (2 * ℓ) h0 h0
    have hspF := G.pushConcat_spec (2 * ℓ) (2 * ℓ) h0 h0
    have hevF := G.pushConcat_eval (2 * ℓ) (2 * ℓ) h0 h0
    have h1 : 2 * ℓ + 1 < pF.1.size := lt_of_lt_of_le hlt hspF.1.size_le
    let pT := pF.1.pushConcat (2 * ℓ + 1) (2 * ℓ + 1) h1 h1
    have hspT := pF.1.pushConcat_spec (2 * ℓ + 1) (2 * ℓ + 1) h1 h1
    have hevT := pF.1.pushConcat_eval (2 * ℓ + 1) (2 * ℓ + 1) h1 h1
    have hszT : pT.1.size = 2 * (ℓ + 1 + 1) := by
      have : pT.1.size = pF.1.size + 1 := hspT.2.1
      have : pF.1.size = G.size + 1 := hspF.2.1
      omega
    refine ⟨hszT, fun i hi => ?_⟩
    by_cases hilt : i ≤ ℓ
    · have hiF : 2 * i < G.size := by omega
      have hiT : 2 * i + 1 < G.size := by omega
      have hext : G.Extends pT.1 := hspF.1.trans hspT.1
      rw [hext.evalVar_eq hiF, hext.evalVar_eq hiT]
      exact hev i hilt
    · have hieq : i = ℓ + 1 := by omega
      subst hieq
      obtain ⟨heF0, heT0⟩ := hev ℓ (le_refl ℓ)
      have hpF_idx : pF.2 = 2 * (ℓ + 1) := by
        have : pF.2 = G.size := hspF.2.2.1
        omega
      have hpT_idx : pT.2 = 2 * (ℓ + 1) + 1 := by
        have : pT.2 = pF.1.size := hspT.2.2.1
        have : pF.1.size = G.size + 1 := hspF.2.1
        omega
      have hpF_lt : pF.2 < pF.1.size := hspF.2.2.2.1
      refine ⟨?_, ?_⟩
      · rw [← hpF_idx, hspT.1.evalVar_eq hpF_lt]
        have h1' : pF.1.evalVar pF.2 = G.evalVar (2 * ℓ) ++ G.evalVar (2 * ℓ) := hevF.1
        rw [h1', heF0, ← List.replicate_add, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]
      · rw [← hpT_idx]
        have h2' : pT.1.evalVar pT.2 = pF.1.evalVar (2 * ℓ + 1) ++ pF.1.evalVar (2 * ℓ + 1) :=
          hevT.1
        rw [h2', hspF.1.evalVar_eq hlt, heT0, ← List.replicate_add, ← Nat.two_mul,
          Nat.pow_succ, Nat.mul_comm]

/-- Append at most `k` concatenation rules over `powerBaseSLP ℓ` to synthesize a monochromatic run
`List.replicate len b` (`0 ≤ len < 2 ^ k`, `k ≤ ℓ + 1`). -/
def appendRunBits (b : Bool) : Nat → SLP Bool → Nat → SLP Bool × Option Nat
  | 0, G, _ => (G, none)
  | k + 1, G, len =>
    let half := 2 ^ k
    let idx := 2 * k + (if b then 1 else 0)
    if len < half then
      appendRunBits b k G len
    else
      let (G₁, optRest) := appendRunBits b k G (len - half)
      match optRest with
      | none =>
        if idx < G₁.size then (G₁, some idx) else (G₁, none)
      | some rVar =>
        if h : idx < G₁.size ∧ rVar < G₁.size then
          let p := G₁.pushConcat idx rVar h.1 h.2
          (p.1, some p.2)
        else
          (G₁, none)

/-- Exact specification of `appendRunBits` on any SLP `G` extending `powerBaseSLP ℓ`. -/
theorem appendRunBits_spec (ℓ : Nat) (b : Bool) :
    ∀ (k : Nat) (G : SLP Bool) (len : Nat),
      k ≤ ℓ + 1 → len < 2 ^ k → (powerBaseSLP ℓ).Extends G →
      (len = 0 → appendRunBits b k G len = (G, none)) ∧
      (1 ≤ len →
        ∃ G₁ v,
          appendRunBits b k G len = (G₁, some v) ∧
          G.Extends G₁ ∧
          v < G₁.size ∧
          G₁.size ≤ G.size + k ∧
          G₁.evalVar v = List.replicate len b)
  | 0, G, len, _, hlt, _ => by
    have hlen0 : len = 0 := by simp at hlt; exact hlt
    subst hlen0
    exact ⟨fun _ => rfl, fun h => False.elim (by omega)⟩
  | k + 1, G, len, hk_le, hlt, hextBase => by
    have hk_ell : k ≤ ℓ := Nat.le_of_succ_le_succ hk_le
    obtain ⟨hbase_sz, hbase_ev⟩ := powerBaseSLP_spec ℓ
    let half := 2 ^ k
    let idx := 2 * k + (if b then 1 else 0)
    have hidx_base : idx < (powerBaseSLP ℓ).size := by
      dsimp only [idx]; cases b <;> simp <;> omega
    have hidx_ev : (powerBaseSLP ℓ).evalVar idx = List.replicate half b := by
      dsimp only [idx, half]
      cases b
      · simpa using (hbase_ev k hk_ell).1
      · simpa using (hbase_ev k hk_ell).2
    by_cases hlow : len < half
    · have ih := appendRunBits_spec ℓ b k G len (by omega) hlow hextBase
      refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · unfold appendRunBits; simp [half, hlow, ih.1 h0]
      · obtain ⟨G₁, v, hres, hext₁, hv, hsz₁, hev₁⟩ := ih.2 h1
        refine ⟨G₁, v, ?_, hext₁, hv, by omega, hev₁⟩
        unfold appendRunBits; simp [half, hlow, hres]
    · refine ⟨fun h0 => by subst h0; exfalso; exact hlow (Nat.two_pow_pos k), fun _ => ?_⟩
      have hsub_lt : len - half < half := by
        dsimp only [half] at hlow ⊢
        rw [Nat.pow_succ] at hlt
        omega
      have ih := appendRunBits_spec ℓ b k G (len - half) (by omega) hsub_lt hextBase
      by_cases hrem0 : len - half = 0
      · have hlen_eq : len = half := by omega
        have hidx_G : idx < G.size := lt_of_lt_of_le hidx_base hextBase.size_le
        refine ⟨G, idx, ?_, SLP.Extends.refl G, hidx_G, by omega, ?_⟩
        · unfold appendRunBits
          simp [half, idx, hlow, ih.1 hrem0, hidx_G]
        · rw [hextBase.evalVar_eq hidx_base, hidx_ev, hlen_eq]
      · obtain ⟨G₁, rVar, hres, hext₁, hr_lt, hsz₁, hev₁⟩ := ih.2 (by omega)
        have hextBase₁ : (powerBaseSLP ℓ).Extends G₁ := hextBase.trans hext₁
        have hidx_G₁ : idx < G₁.size := lt_of_lt_of_le hidx_base hextBase₁.size_le
        let p := G₁.pushConcat idx rVar hidx_G₁ hr_lt
        have hsp := G₁.pushConcat_spec idx rVar hidx_G₁ hr_lt
        have hevp := G₁.pushConcat_eval idx rVar hidx_G₁ hr_lt
        refine ⟨p.1, p.2, ?_, hext₁.trans hsp.1, hsp.2.2.2.1, ?_, ?_⟩
        · unfold appendRunBits
          simp [half, idx, hlow, hres, hidx_G₁, hr_lt, p]
        · have : p.1.size = G₁.size + 1 := hsp.2.1
          omega
        · have hp1 : p.1.evalVar p.2 = G₁.evalVar idx ++ G₁.evalVar rVar := hevp.1
          rw [hp1, hextBase₁.evalVar_eq hidx_base, hidx_ev, hev₁, ← List.replicate_add]
          have hadd : half + (len - half) = len := Nat.add_sub_of_le (Nat.le_of_not_lt hlow)
          rw [hadd]

/-- Count adjacent value transitions in a Boolean list. -/
def transitions : List Bool → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a == b then 0 else 1) + transitions (b :: rest)

/-- Run-length encode a Boolean list into maximal `(bit, length)` runs. -/
def toRuns : List Bool → List (Bool × Nat)
  | [] => []
  | b :: rest =>
    match toRuns rest with
    | [] => [(b, 1)]
    | (b', n) :: rs =>
      if b == b' then (b', n + 1) :: rs else (b, 1) :: (b', n) :: rs

/-- Structural properties of `toRuns xs`: exact flatten reconstruction, positive bounded run lengths,
and `(toRuns xs).length ≤ transitions xs + 1`. -/
theorem toRuns_spec :
    ∀ (xs : List Bool),
      ((toRuns xs).map fun p => List.replicate p.2 p.1).flatten = xs ∧
      (xs ≠ [] → toRuns xs ≠ []) ∧
      (toRuns xs).length ≤ transitions xs + 1 ∧
      ∀ p ∈ toRuns xs, 1 ≤ p.2 ∧ p.2 ≤ xs.length
  | [] => by simp [toRuns, transitions]
  | [b] => by simp [toRuns, transitions]
  | b₁ :: b₂ :: rest => by
    obtain ⟨hflat, hne, hlen, hbounds⟩ := toRuns_spec (b₂ :: rest)
    have htr_ne : toRuns (b₂ :: rest) ≠ [] := hne (List.cons_ne_nil _ _)
    cases htr : toRuns (b₂ :: rest) with
    | nil => exact False.elim (htr_ne htr)
    | cons head rs =>
      rcases head with ⟨b', n⟩
      rw [htr] at hflat hlen hbounds
      simp only [List.map_cons, List.flatten_cons] at hflat
      have hb'_eq : b' = b₂ := by
        have hn_pos : 1 ≤ n := (hbounds (b', n) List.mem_cons_self).1
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hflat
        exact hflat.1
      subst b'
      unfold toRuns transitions
      simp only [htr]
      by_cases heq : (b₁ == b₂) = true
      · have hb12 : b₁ = b₂ := eq_of_beq heq
        subst hb12
        simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]
        refine ⟨?_, fun _ => List.cons_ne_nil _ _, hlen, ?_⟩
        · simp only [List.map_cons, List.flatten_cons]
          have : n + 1 = 1 + n := Nat.add_comm n 1
          rw [this, List.replicate_add, List.replicate_one, List.singleton_append,
            List.cons_append, hflat]
        · intro p hp
          rw [List.mem_cons] at hp
          rcases hp with rfl | hrs
          · have hb0 := hbounds (b₁, n) List.mem_cons_self
            simp only [List.length_cons] at hb0 ⊢
            omega
          · have hbr := hbounds p (List.mem_cons_of_mem _ hrs)
            simp only [List.length_cons] at hbr ⊢
            omega
      · have hbeqF : (b₁ == b₂) = false := Bool.eq_false_iff.mpr heq
        simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, fun _ => List.cons_ne_nil _ _, ?_, ?_⟩
        · simp only [List.map_cons, List.flatten_cons, List.replicate_one,
            List.singleton_append, hflat]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro p hp
          rw [List.mem_cons] at hp
          rcases hp with rfl | hrs
          · simp
          · have hbr := hbounds p hrs
            simp only [List.length_cons] at hbr ⊢
            omega

/-- Append a non-empty list of `(bit, length)` runs (`1 ≤ len < 2 ^ (ℓ + 1)`) onto `G` extending
`powerBaseSLP ℓ`. -/
def compileRunsSLP (ℓ : Nat) : SLP Bool → List (Bool × Nat) → Option (SLP Bool × Nat)
  | _, [] => none
  | G, [(b, len)] =>
    match appendRunBits b (ℓ + 1) G len with
    | (G₁, some v) => some (G₁, v)
    | (_, none) => none
  | G, (b, len) :: r₂ :: rs =>
    match appendRunBits b (ℓ + 1) G len with
    | (_, none) => none
    | (G₁, some vHead) =>
      match compileRunsSLP ℓ G₁ (r₂ :: rs) with
      | none => none
      | some (G₂, vTail) =>
        if h : vHead < G₂.size ∧ vTail < G₂.size then
          some (G₂.pushConcat vHead vTail h.1 h.2)
        else
          none

/-- Exact specification of `compileRunsSLP`. -/
theorem compileRunsSLP_spec (ℓ : Nat) :
    ∀ (runs : List (Bool × Nat)) (G : SLP Bool),
      runs ≠ [] →
      (powerBaseSLP ℓ).Extends G →
      (∀ p ∈ runs, 1 ≤ p.2 ∧ p.2 < 2 ^ (ℓ + 1)) →
      ∃ G' root,
        compileRunsSLP ℓ G runs = some (G', root) ∧
        G.Extends G' ∧
        root < G'.size ∧
        G'.size ≤ G.size + runs.length * (ℓ + 2) ∧
        G'.evalVar root = (runs.map fun p => List.replicate p.2 p.1).flatten
  | [], _, hne, _, _ => False.elim (hne rfl)
  | [(b, len)], G, _, hextBase, hbounds => by
    obtain ⟨h1, hlt⟩ := hbounds (b, len) (by simp)
    obtain ⟨G₁, v, hres, hext₁, hv, hsz₁, hev₁⟩ :=
      (appendRunBits_spec ℓ b (ℓ + 1) G len (le_refl _) hlt hextBase).2 h1
    refine ⟨G₁, v, ?_, hext₁, hv, by simp; omega, by simp [hev₁]⟩
    simp [compileRunsSLP, hres]
  | (b, len) :: r₂ :: rs, G, _, hextBase, hbounds => by
    obtain ⟨h1, hlt⟩ := hbounds (b, len) List.mem_cons_self
    obtain ⟨G₁, vHead, hres, hext₁, hvHead, hsz₁, hevHead⟩ :=
      (appendRunBits_spec ℓ b (ℓ + 1) G len (le_refl _) hlt hextBase).2 h1
    obtain ⟨G₂, vTail, hcomp, hext₂, hvTail, hsz₂, hevTail⟩ :=
      compileRunsSLP_spec ℓ (r₂ :: rs) G₁ (List.cons_ne_nil _ _) (hextBase.trans hext₁)
        (fun p hp => hbounds p (List.mem_cons_of_mem _ hp))
    have hvHead₂ : vHead < G₂.size := lt_of_lt_of_le hvHead hext₂.size_le
    let p := G₂.pushConcat vHead vTail hvHead₂ hvTail
    have hsp := G₂.pushConcat_spec vHead vTail hvHead₂ hvTail
    have hevp := G₂.pushConcat_eval vHead vTail hvHead₂ hvTail
    refine ⟨p.1, p.2, ?_, hext₁.trans (hext₂.trans hsp.1), hsp.2.2.2.1, ?_, ?_⟩
    · simp [compileRunsSLP, hres, hcomp, hvHead₂, hvTail, p]
    · have hp_sz : p.1.size = G₂.size + 1 := hsp.2.1
      simp only [List.length_cons] at hsz₂ ⊢
      linarith
    · have hp_ev : p.1.evalVar p.2 = G₂.evalVar vHead ++ G₂.evalVar vTail := hevp.1
      rw [hp_ev, hext₂.evalVar_eq hvHead, hevHead, hevTail]
      simp

/-- Transition-index set `{x : Fin N | 0 < x.val ∧ f (x - 1) ≠ f x}` of a Boolean table `f`. -/
def changeIndices (N : Nat) (f : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N =>
    if h : 0 < x.val then f ⟨x.val - 1, by omega⟩ ≠ f x else False

/-- Exact equality `transitions (List.ofFn f) = (changeIndices N f).card`. -/
theorem transitions_ofFn_eq_card :
    ∀ (N : Nat) (f : Fin N → Bool),
      transitions (List.ofFn f) = (changeIndices N f).card
  | 0, f => by simp [transitions, changeIndices]
  | 1, f => by
    have hempty : changeIndices 1 f = ∅ := by
      ext x
      simp only [changeIndices, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      by_cases h : 0 < x.val
      · have hxlt : x.val < 1 := x.isLt
        omega
      · simp
    rw [hempty]
    simp [List.ofFn_succ, transitions]
  | n + 2, f => by
    rw [List.ofFn_succ, List.ofFn_succ]
    unfold transitions
    have htail : f (Fin.succ 0) :: List.ofFn (fun i : Fin n => f i.succ.succ) =
        List.ofFn (fun i : Fin (n + 1) => f i.succ) :=
      (List.ofFn_succ (f := fun i : Fin (n + 1) => f i.succ)).symm
    rw [htail, transitions_ofFn_eq_card (n + 1) (fun i : Fin (n + 1) => f i.succ)]
    have himg : (changeIndices (n + 1) (fun i => f i.succ)).image Fin.succ =
        (changeIndices (n + 2) f).filter (fun x => 2 ≤ x.val) := by
      ext x
      simp only [Finset.mem_image, changeIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        split_ifs at hi with hipos
        refine ⟨?_, by simp; omega⟩
        have hpos2 : 0 < i.succ.val := by simp
        simp only [hpos2, ↓reduceDIte]
        have hpred : (⟨i.succ.val - 1, by omega⟩ : Fin (n + 2)) =
            (⟨i.val - 1, by omega⟩ : Fin (n + 1)).succ :=
          Fin.ext (by simp; omega)
        rw [hpred]
        exact hi
      · rintro ⟨hx, hge2⟩
        have hxpos : 0 < x.val := by omega
        simp only [hxpos, ↓reduceDIte] at hx
        let i : Fin (n + 1) := ⟨x.val - 1, by omega⟩
        have hipos : 0 < i.val := by dsimp [i]; omega
        refine ⟨i, ?_, Fin.ext (by simp [i]; omega)⟩
        simp only [hipos, ↓reduceDIte]
        have h1 : i.succ = x := Fin.ext (by simp [i]; omega)
        have h2 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)).succ = ⟨x.val - 1, by omega⟩ :=
          Fin.ext (by simp [i]; omega)
        rw [h1, h2]
        exact hx
    have hsplit : changeIndices (n + 2) f =
        ((changeIndices (n + 2) f).filter fun x => x.val < 2) ∪
          ((changeIndices (n + 2) f).filter fun x => 2 ≤ x.val) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h2 : x.val < 2
      · simp [h2]
      · have hge : 2 ≤ x.val := by omega
        simp [h2, hge]
    have hdisj : Disjoint
        ((changeIndices (n + 2) f).filter fun x => x.val < 2)
        ((changeIndices (n + 2) f).filter fun x => 2 ≤ x.val) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have l1 := (Finset.mem_filter.mp h1).2
      have l2 := (Finset.mem_filter.mp h2).2
      omega
    have hhead : ((changeIndices (n + 2) f).filter fun x => x.val < 2).card =
        if f 0 == f 1 then 0 else 1 := by
      by_cases heq : (f 0 == f 1) = true
      · have hf01 : f 0 = f 1 := eq_of_beq heq
        simp only [heq, ↓reduceIte, Finset.card_eq_zero]
        ext x
        simp only [changeIndices, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hx hlt2
        split_ifs at hx with hpos
        have hx1 : x = 1 := Fin.ext (by change x.val = 1; omega)
        have hx0 : (⟨x.val - 1, by omega⟩ : Fin (n + 2)) = 0 :=
          Fin.ext (by change x.val - 1 = 0; omega)
        apply hx
        rw [hx0, hx1]
        exact hf01
      · have hneq : (f 0 == f 1) = false := Bool.eq_false_iff.mpr heq
        have hf01 : f 0 ≠ f 1 := fun h => heq (beq_iff_eq.mpr h)
        simp only [hneq, Bool.false_eq_true, ↓reduceIte]
        have hsing : ((changeIndices (n + 2) f).filter fun x => x.val < 2) = {1} := by
          ext x
          simp only [changeIndices, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hlt2⟩
            split_ifs at hx with hpos
            exact Fin.ext (by change x.val = 1; omega)
          · rintro rfl
            have h1pos : 0 < (1 : Fin (n + 2)).val := by change 0 < 1; omega
            refine ⟨?_, by change 1 < 2; omega⟩
            simp only [h1pos, ↓reduceDIte]
            have h0eq : (⟨(1 : Fin (n + 2)).val - 1, by omega⟩ : Fin (n + 2)) = 0 :=
              Fin.ext rfl
            rw [h0eq]
            exact hf01
        rw [hsing, Finset.card_singleton]
    have hcard_tail : ((changeIndices (n + 2) f).filter fun x => 2 ≤ x.val).card =
        (changeIndices (n + 1) (fun i => f i.succ)).card := by
      rw [← himg, Finset.card_image_of_injective _ (Fin.succ_injective _)]
    have h01 : (Fin.succ 0 : Fin (n + 2)) = 1 := Fin.ext (by change 0 + 1 = 1; omega)
    rw [h01, hsplit, Finset.card_union_of_disjoint hdisj, hhead, hcard_tail]

/-- The predecessor truth table `x ↦ colorPredFn m ℓ x S` has at most `m` value transitions across
`[0, 2 ^ ℓ)`. -/
theorem transitions_colorPredFn_le (m ℓ : Nat) (S : ColorDB m ℓ) :
    transitions (List.ofFn (fun x : Fin (2 ^ ℓ) => colorPredFn m ℓ x S)) ≤ m := by
  rw [transitions_ofFn_eq_card]
  have hsub : changeIndices (2 ^ ℓ) (fun x => colorPredFn m ℓ x S) ⊆
      Finset.univ.image (fun j : Fin m => (S j).1) := by
    intro x hx
    rw [changeIndices, Finset.mem_filter] at hx
    have hx' := hx.2
    split_ifs at hx' with hpos
    by_contra hnot
    rw [Finset.mem_image] at hnot
    push Not at hnot
    apply hx'
    let xPrev : Fin (2 ^ ℓ) := ⟨x.val - 1, by omega⟩
    have hfilt : (Finset.univ.filter fun j : Fin m =>
        (embedColorKey (S j)).val ≤ (embedColorQuery xPrev).val) =
        (Finset.univ.filter fun j : Fin m =>
          (embedColorKey (S j)).val ≤ (embedColorQuery x).val) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, embedColorKey, embedColorQuery, xPrev]
      have hne : (S j).1.val ≠ x.val := fun hv => hnot j (Finset.mem_univ j) (Fin.ext hv)
      cases (S j).2
      · simp; omega
      · simp; omega
    unfold colorPredFn predFn predVal
    dsimp only
    rw [hfilt]
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (by simp))

/-- Constructive Colored-Predecessor-to-SLP compiler: given `S : ColorDB m ℓ`, builds an acyclic
`SLP Bool` of size `≤ (m + 3) * (ℓ + 2)` whose root expands to the `2 ^ ℓ`-bit predecessor truth
table `List.ofFn (fun x => colorPredFn m ℓ x S)`. -/
def colorPredToSLP {m ℓ : Nat} (S : ColorDB m ℓ) : SLP Bool × Nat :=
  let table := List.ofFn (fun x : Fin (2 ^ ℓ) => colorPredFn m ℓ x S)
  let base := powerBaseSLP ℓ
  match compileRunsSLP ℓ base (toRuns table) with
  | some res => res
  | none => (base, 0)

/-- Exactness and `O(m log U)` size bound of `colorPredToSLP`. -/
theorem colorPredToSLP_spec {m ℓ : Nat} (S : ColorDB m ℓ) :
    let res := colorPredToSLP S
    res.1.size ≤ (m + 3) * (ℓ + 2) ∧
    res.2 < res.1.size ∧
    res.1.varLen res.2 = 2 ^ ℓ ∧
    res.1.evalVar res.2 = List.ofFn (fun x : Fin (2 ^ ℓ) => colorPredFn m ℓ x S) ∧
    ∀ x : Fin (2 ^ ℓ), (res.1.evalVar res.2)[x.val]? = some (colorPredFn m ℓ x S) := by
  dsimp only
  let table := List.ofFn (fun x : Fin (2 ^ ℓ) => colorPredFn m ℓ x S)
  have htab_len : table.length = 2 ^ ℓ := List.length_ofFn
  have htab_ne : table ≠ [] := by
    intro hnil
    have h0 : table.length = 0 := by simp [hnil]
    have hpos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
    omega
  obtain ⟨hflat, hruns_ne, hruns_len, hruns_bds⟩ := toRuns_spec table
  have hne : toRuns table ≠ [] := hruns_ne htab_ne
  have hbds : ∀ p ∈ toRuns table, 1 ≤ p.2 ∧ p.2 < 2 ^ (ℓ + 1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hruns_bds p hp
    refine ⟨h1, ?_⟩
    rw [htab_len] at h2
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
    omega
  obtain ⟨G', root, hcomp, _, hroot_lt, hsz, hev⟩ :=
    compileRunsSLP_spec ℓ (toRuns table) (powerBaseSLP ℓ) hne (SLP.Extends.refl _) hbds
  have hres_eq : colorPredToSLP S = (G', root) := by
    unfold colorPredToSLP
    change (match compileRunsSLP ℓ (powerBaseSLP ℓ) (toRuns table) with
      | some res => res | none => _) = _
    rw [hcomp]
  rw [hres_eq]
  have htr_le : transitions table ≤ m := transitions_colorPredFn_le m ℓ S
  have hbase_sz : (powerBaseSLP ℓ).size = 2 * (ℓ + 1) := (powerBaseSLP_spec ℓ).1
  have hsz_bound : G'.size ≤ (m + 3) * (ℓ + 2) := by
    have hrl : (toRuns table).length ≤ m + 1 := by omega
    calc G'.size
        ≤ (powerBaseSLP ℓ).size + (toRuns table).length * (ℓ + 2) := hsz
      _ ≤ 2 * (ℓ + 1) + (m + 1) * (ℓ + 2) :=
          Nat.add_le_add (le_of_eq hbase_sz) (Nat.mul_le_mul_right _ hrl)
      _ ≤ 2 * (ℓ + 2) + (m + 1) * (ℓ + 2) := by omega
      _ = (m + 3) * (ℓ + 2) := by ring
  have hev_eq : G'.evalVar root = table := hev.trans hflat
  have hvlen : G'.varLen root = 2 ^ ℓ := by
    rw [← G'.evalVar_length_eq_varLen, hev_eq, htab_len]
  refine ⟨hsz_bound, hroot_lt, hvlen, hev_eq, fun x => ?_⟩
  rw [hev_eq]
  have hx_lt : x.val < table.length := by rw [htab_len]; exact x.isLt
  rw [List.getElem?_eq_getElem hx_lt]
  dsimp only [table]
  rw [List.getElem_ofFn]

/-- Bounded-size, fixed-length SLP random-access database domain: pairs `(G, root)` where `G` has
at most `g_max` rules, `root < G.size`, and `G.varLen root = N`. -/
def SLPRandomAccessFamily (g_max N : Nat) : Type :=
  {p : SLP Bool × Nat // p.1.size ≤ g_max ∧ p.2 < p.1.size ∧ p.1.varLen p.2 = N}

/-- Target query function `slpCharAtTarget g_max N`: returns the character at position `pos : Fin N`
of `(G.evalVar root)`. -/
def slpCharAtTarget (g_max N : Nat) (p : SLPRandomAccessFamily g_max N) (pos : Fin N) : Bool :=
  ((p.1.1.evalVar p.1.2)[pos.val]?).getD false

/-- Embed `S : ColorDB m ℓ` into `SLPRandomAccessFamily ((m + 3) * (ℓ + 2)) (2 ^ ℓ)`. -/
def embedColorDBToSLPFamily {m ℓ : Nat} (S : ColorDB m ℓ) :
    SLPRandomAccessFamily ((m + 3) * (ℓ + 2)) (2 ^ ℓ) :=
  ⟨colorPredToSLP S,
    (colorPredToSLP_spec S).1,
    (colorPredToSLP_spec S).2.1,
    (colorPredToSLP_spec S).2.2.1⟩

/-- Zero-probe query equivalence: `slpCharAtTarget` on `embedColorDBToSLPFamily S` equals
`colorPredFn m ℓ x S` identically. -/
theorem slpCharAtTarget_embedColorDB {m ℓ : Nat} (S : ColorDB m ℓ) (x : Fin (2 ^ ℓ)) :
    slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ) (embedColorDBToSLPFamily S) x =
      colorPredFn m ℓ x S := by
  unfold slpCharAtTarget embedColorDBToSLPFamily
  dsimp only
  rw [(colorPredToSLP_spec S).2.2.2.2 x]
  rfl

/-- Public proof that `predHardDist kA cB t` is a valid probability distribution for `0 < kA`. -/
theorem isDist_predHardDist (kA cB : Nat) (hkA : 0 < kA) :
    ∀ t : Nat, IsDist (predHardDist kA cB t)
  | 0 => isDist_unifDist
  | t + 1 =>
    isDist_pushDist _
      (isDist_liftPrefixAliceDist hkA
        (isDist_pushDist _ (isDist_liftBlockBobDist (Nat.two_pow_pos cB)
          (isDist_predHardDist kA cB hkA t))))

/-- Pull back a `CellProbeQuery` along a query-domain map `f : Q' → Q`. -/
def mapCellProbeQuery {Q Q' A : Type} {s w : Nat} (f : Q' → Q) :
    ∀ {t' : Nat}, CellProbeQuery Q A s w t' → CellProbeQuery Q' A s w t'
  | _, .answer out => .answer (fun q' => out (f q'))
  | _, .probe addr next =>
    .probe (fun q' => addr (f q')) (fun v => mapCellProbeQuery f (next v))

/-- Exact evaluation identity for `mapCellProbeQuery`. -/
theorem mapCellProbeQuery_eval {Q Q' A : Type} {s w : Nat} (f : Q' → Q) :
    ∀ {t' : Nat} (P : CellProbeQuery Q A s w t') (q' : Q') (mem : Fin s → Fin (2 ^ w)),
      (mapCellProbeQuery f P).eval q' mem = P.eval (f q') mem
  | _, .answer _, _, _ => rfl
  | _, .probe addr next, q', mem =>
    mapCellProbeQuery_eval f (next (mem (addr (f q')))) q' mem

/-- **Unconditional Randomized Single-Query Cell-Probe Lower Bound for SLP Random Access
(`vy13_unconditional_slp_cell_probe_rand_lb`):**
Let `0 < t` and `s ≤ 2 ^ a`, and set `kA := 18 * t ^ 2 * a + 1` and
`cB := Nat.clog 2 (18 * t ^ 2 * w + 1)`. If there exists a randomized `t`-probe `[s, w]` cell-probe
data structure (`error ≤ 1 / 6`) solving random access on binary SLPs of length `N = 2 ^ ℓ` and
grammar size `g ≤ (m + 3) * (ℓ + 2)` (`0 < m`), then:
`m < (36 * t ^ 2 * w + 2) ^ t ∨ ℓ < Nat.clog 2 (18 * t ^ 2 * w + 1) * (18 * t ^ 2 * a + 2) ^ t`. -/
theorem vy13_unconditional_slp_cell_probe_rand_lb {m ℓ s w t a R : Nat}
    (_hm : 0 < m) (ht : 0 < t) (hs : s ≤ 2 ^ a)
    (D : MNSW98AsymmetricCommCore.RandCellProbeDS
      (Fin (2 ^ ℓ)) (SLPRandomAccessFamily ((m + 3) * (ℓ + 2)) (2 ^ ℓ)) Bool s w t R)
    (herr : ∀ (x : Fin (2 ^ ℓ)) (p : SLPRandomAccessFamily ((m + 3) * (ℓ + 2)) (2 ^ ℓ)),
      D.errCount (fun q db => slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ) db q) x p * 6 ≤ 1 * R) :
    m < (36 * t ^ 2 * w + 2) ^ t ∨
      ℓ < Nat.clog 2 (18 * t ^ 2 * w + 1) * (18 * t ^ 2 * a + 2) ^ t := by
  let kA := 18 * t ^ 2 * a + 1
  let cB := Nat.clog 2 (18 * t ^ 2 * w + 1)
  have hkA_pos : 0 < kA := Nat.succ_pos _
  by_contra hboth
  push Not at hboth
  obtain ⟨hm_ge, hℓ_ge⟩ := hboth
  have h2cB_le : 2 ^ cB ≤ 36 * t ^ 2 * w + 2 := by
    dsimp only [cB]
    cases hc : Nat.clog 2 (18 * t ^ 2 * w + 1) with
    | zero => simp
    | succ r =>
      have hlt' : 2 ^ r < 18 * t ^ 2 * w + 1 := by
        by_contra hge
        have hle : Nat.clog 2 (18 * t ^ 2 * w + 1) ≤ r :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
        omega
      have hmul2 : 36 * t ^ 2 * w = 2 * (18 * t ^ 2 * w) := by ring
      rw [Nat.pow_succ]; omega
  have hm0_le : predSize cB t ≤ m := by
    rw [predSize_eq_pow]
    exact le_trans (Nat.pow_le_pow_left h2cB_le t) hm_ge
  have hm0_pos : 0 < predSize cB t := by
    rw [predSize_eq_pow]; exact Nat.pow_pos (Nat.two_pow_pos cB)
  have hℓ0_le : predBits kA cB t ≤ ℓ :=
    le_trans (predBits_le kA cB hkA_pos t) hℓ_ge
  -- Embed `ColorDB (predSize cB t) (predBits kA cB t)` into `ColorDB m ℓ` by padding with key `0`:
  have hpow_ℓ : 2 ^ predBits kA cB t ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ0_le
  let embX (x0 : Fin (2 ^ predBits kA cB t)) : Fin (2 ^ ℓ) :=
    ⟨x0.val, lt_of_lt_of_le x0.isLt hpow_ℓ⟩
  let embDB (S0 : ColorDB (predSize cB t) (predBits kA cB t)) : ColorDB m ℓ :=
    fun j =>
      if h : j.val < predSize cB t then
        (embX (S0 ⟨j.val, h⟩).1, (S0 ⟨j.val, h⟩).2)
      else
        let z := S0 ⟨0, hm0_pos⟩
        (embX z.1, z.2)
  have hcolor_eq : ∀ (x0 : Fin (2 ^ predBits kA cB t))
      (S0 : ColorDB (predSize cB t) (predBits kA cB t)),
      colorPredFn m ℓ (embX x0) (embDB S0) =
        colorPredFn (predSize cB t) (predBits kA cB t) x0 S0 := by
    intro x0 S0
    unfold colorPredFn predFn predVal
    dsimp only
    have himg : ((Finset.univ.filter fun j : Fin m =>
        (embedColorKey (embDB S0 j)).val ≤ (embedColorQuery (embX x0)).val).image
          fun j => (embedColorKey (embDB S0 j)).val) =
        ((Finset.univ.filter fun j : Fin (predSize cB t) =>
          (embedColorKey (S0 j)).val ≤ (embedColorQuery x0).val).image
            fun j => (embedColorKey (S0 j)).val) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hlt : j.val < predSize cB t
        · refine ⟨⟨j.val, hlt⟩, ?_, ?_⟩
          · dsimp only [embDB, embX, embedColorKey, embedColorQuery] at hj ⊢
            simp [hlt] at hj; exact hj
          · dsimp only [embDB, embX, embedColorKey]; simp [hlt]
        · refine ⟨⟨0, hm0_pos⟩, ?_, ?_⟩
          · dsimp only [embDB, embX, embedColorKey, embedColorQuery] at hj ⊢
            simp [hlt] at hj; exact hj
          · dsimp only [embDB, embX, embedColorKey]; simp [hlt]
      · rintro ⟨j0, hj0, rfl⟩
        refine ⟨⟨j0.val, lt_of_lt_of_le j0.isLt hm0_le⟩, ?_, ?_⟩
        · dsimp only [embDB, embX, embedColorKey, embedColorQuery] at hj0 ⊢
          simp [j0.isLt]; exact hj0
        · dsimp only [embDB, embX, embedColorKey]; simp [j0.isLt]
    rw [himg]
  -- Pull back `D` along `(embX, embedColorDBToSLPFamily ∘ embDB)`:
  let Dcol : MNSW98AsymmetricCommCore.RandCellProbeDS
      (Fin (2 ^ predBits kA cB t))
      (ColorDB (predSize cB t) (predBits kA cB t)) Bool s w t R :=
    ⟨D.hR, fun c =>
      { table := fun S0 => (D.ds c).table (embedColorDBToSLPFamily (embDB S0))
        query := mapCellProbeQuery embX (D.ds c).query }⟩
  have hDcol : Dcol.HasErrorLe (colorPredFn (predSize cB t) (predBits kA cB t)) 1 6 := by
    intro x0 S0
    have heq_err : Dcol.errCount (colorPredFn (predSize cB t) (predBits kA cB t)) x0 S0 =
        D.errCount (fun q db => slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ) db q)
          (embX x0) (embedColorDBToSLPFamily (embDB S0)) := by
      unfold MNSW98AsymmetricCommCore.RandCellProbeDS.errCount
      congr 1
      ext c
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      dsimp only [Dcol, CellProbeDS.eval]
      rw [mapCellProbeQuery_eval, slpCharAtTarget_embedColorDB, hcolor_eq]
    rw [heq_err]
    exact herr (embX x0) (embedColorDBToSLPFamily (embDB S0))
  let P := cellProbe_to_asymComm_rand hs Dcol
  have hP : P.HasErrorLe (colorPredFn (predSize cB t) (predBits kA cB t)) 1 6 := by
    intro x0 S0
    rw [cellProbe_to_asymComm_rand_errCount]
    exact hDcol x0 S0
  have hHardDist : IsDist (predHardDist kA cB t) := isDist_predHardDist kA cB hkA_pos t
  obtain ⟨c, hc⟩ := randProto_to_det_jointDistErr (by decide : 0 < 6) hHardDist P hP
  have hlb := colorPred_asymComm_round_elim_lb hkA_pos t (P.proto c)
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hA_lt : Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) < 1 / (6 * (t : ℝ)) := by
    have hsq : (a : ℝ) * Real.log 2 / (2 * (kA : ℝ)) < (1 / (6 * (t : ℝ))) ^ 2 := by
      have hkA_posR : (0 : ℝ) < 2 * (kA : ℝ) := by positivity
      have h36 : (0 : ℝ) < (6 * (t : ℝ)) ^ 2 := by positivity
      rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ hkA_posR h36]
      have hkA_def : (kA : ℝ) = 18 * (t : ℝ) ^ 2 * (a : ℝ) + 1 := by
        dsimp only [kA]; push_cast; ring
      rw [hkA_def]
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have h1 : (a : ℝ) * Real.log 2 ≤ (a : ℝ) := by nlinarith
      nlinarith [sq_nonneg (t : ℝ)]
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  have hB_lt : Real.sqrt ((w : ℝ) * Real.log 2 / (2 * ((2 ^ cB : Nat) : ℝ))) <
      1 / (6 * (t : ℝ)) := by
    have h2cB_ge : 18 * t ^ 2 * w + 1 ≤ 2 ^ cB := Nat.le_pow_clog (by decide : 1 < 2) _
    have h2cB_geR : 18 * (t : ℝ) ^ 2 * (w : ℝ) + 1 ≤ ((2 ^ cB : Nat) : ℝ) := by
      exact_mod_cast h2cB_ge
    have hsq : (w : ℝ) * Real.log 2 / (2 * ((2 ^ cB : Nat) : ℝ)) < (1 / (6 * (t : ℝ))) ^ 2 := by
      have hposR : (0 : ℝ) < 2 * ((2 ^ cB : Nat) : ℝ) := by positivity
      have h36 : (0 : ℝ) < (6 * (t : ℝ)) ^ 2 := by positivity
      rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ hposR h36]
      have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      have h1 : (w : ℝ) * Real.log 2 ≤ (w : ℝ) := by nlinarith
      nlinarith [sq_nonneg (t : ℝ)]
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  have hsum_lt : (t : ℝ) * (Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
      Real.sqrt ((w : ℝ) * Real.log 2 / (2 * ((2 ^ cB : Nat) : ℝ)))) < 1 / 3 := by
    have hadd := add_lt_add hA_lt hB_lt
    have hmul := mul_lt_mul_of_pos_left hadd htpos
    have hrhs : (t : ℝ) * (1 / (6 * (t : ℝ)) + 1 / (6 * (t : ℝ))) = 1 / 3 := by
      field_simp [htpos.ne']; ring
    linarith
  push_cast at hc
  linarith

/-- Convert a family of `GM07SuccinctCellProbeCore.CellProbeTree`s of depth `≤ t` (`0 < s`) into a
single `MNSW98AsymmetricCommCore.CellProbeQuery`. -/
def treesToCellProbeQuery {Q A : Type} {s w : Nat} (hs_pos : 0 < s) :
    ∀ (t : Nat), (Q → CellProbeTree s (Fin (2 ^ w)) A) →
      CellProbeQuery Q A s w t
  | 0, T =>
    .answer (fun q =>
      match T q with
      | .leaf ans => ans
      | .branch _ next => (next ⟨0, Nat.two_pow_pos w⟩).eval (fun _ => ⟨0, Nat.two_pow_pos w⟩))
  | t + 1, T =>
    .probe
      (fun q =>
        match T q with
        | .leaf _ => ⟨0, hs_pos⟩
        | .branch c _ => c)
      (fun val =>
        treesToCellProbeQuery hs_pos t (fun q =>
          match T q with
          | .leaf ans => .leaf ans
          | .branch _ next => next val))

/-- Exact evaluation preservation of `treesToCellProbeQuery` on depth-`≤ t` trees. -/
theorem treesToCellProbeQuery_eval {Q A : Type} {s w : Nat} (hs_pos : 0 < s) :
    ∀ (t : Nat) (T : Q → CellProbeTree s (Fin (2 ^ w)) A) (q : Q) (mem : Fin s → Fin (2 ^ w)),
      (T q).HasDepthLe t →
      (treesToCellProbeQuery hs_pos t T).eval q mem = (T q).eval mem
  | 0, T, q, mem, hd => by
    unfold treesToCellProbeQuery CellProbeQuery.eval
    dsimp only
    cases hTq : T q with
    | leaf ans => rfl
    | branch c next =>
      rw [hTq] at hd
      cases hd
  | t + 1, T, q, mem, hd => by
    unfold treesToCellProbeQuery CellProbeQuery.eval
    cases hTq : T q with
    | leaf ans =>
      simp only
      have hd' : (CellProbeTree.leaf ans : CellProbeTree s (Fin (2 ^ w)) A).HasDepthLe t :=
        .leaf ans t
      have ih := treesToCellProbeQuery_eval hs_pos t
        (fun q' => match T q' with | .leaf a => .leaf a | .branch _ next => next (mem ⟨0, hs_pos⟩))
        q mem (by simp [hTq]; exact hd')
      simpa [hTq, CellProbeTree.eval] using ih
    | branch c next =>
      simp only
      rw [hTq] at hd
      cases hd with
      | branch _ _ _ hnext =>
        have ih := treesToCellProbeQuery_eval hs_pos t
          (fun q' => match T q' with | .leaf a => .leaf a | .branch _ nxt => nxt (mem c))
          q mem (by simp [hTq]; exact hnext (mem c))
        simpa [hTq, CellProbeTree.eval] using ih

/-- **Deterministic `SuccinctDS` Unconditional SLP Random-Access Lower Bound
(`vy13_unconditional_slp_succinctDS_lb`):**
For every `0 < m`, `0 < t`, `0 < s ≤ 2 ^ a`, and every deterministic `SuccinctDS` solving
`slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ)` using `s` cells of `w`-bit words and `t` probes:
`m < (36 * t ^ 2 * w + 2) ^ t ∨ ℓ < Nat.clog 2 (18 * t ^ 2 * w + 1) * (18 * t ^ 2 * a + 2) ^ t`. -/
theorem vy13_unconditional_slp_succinctDS_lb {m ℓ s w t a : Nat}
    (hm : 0 < m) (ht : 0 < t) (hs_pos : 0 < s) (hs : s ≤ 2 ^ a)
    (ds : SuccinctDS (SLPRandomAccessFamily ((m + 3) * (ℓ + 2)) (2 ^ ℓ))
      (Fin (2 ^ ℓ)) Bool s (Fin (2 ^ w)) t
      (slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ))) :
    m < (36 * t ^ 2 * w + 2) ^ t ∨
      ℓ < Nat.clog 2 (18 * t ^ 2 * w + 1) * (18 * t ^ 2 * a + 2) ^ t := by
  let rds : MNSW98AsymmetricCommCore.RandCellProbeDS
      (Fin (2 ^ ℓ)) (SLPRandomAccessFamily ((m + 3) * (ℓ + 2)) (2 ^ ℓ)) Bool s w t 1 :=
    ⟨Nat.zero_lt_one, fun _ =>
      { table := ds.encode
        query := treesToCellProbeQuery hs_pos t ds.query }⟩
  apply vy13_unconditional_slp_cell_probe_rand_lb hm ht hs rds
  intro x p
  have h0 : rds.errCount (fun q db => slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ) db q) x p = 0 := by
    unfold MNSW98AsymmetricCommCore.RandCellProbeDS.errCount
    rw [Finset.card_eq_zero]
    ext c
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
    dsimp only [rds, CellProbeDS.eval]
    rw [treesToCellProbeQuery_eval hs_pos t ds.query x (ds.encode p) (ds.depth_le x)]
    exact ds.correct p x
  rw [h0]
  omega

/-! ## Section 4: Word-Size Guard Necessity (`n ≤ w ⟹ s = 1, t = 1` Counterexample) & Witnesses -/

/-- Pack a Boolean list `xs` into a natural number in little-endian bit order (`< 2 ^ xs.length`). -/
def packBoolList : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * packBoolList rest

/-- Range bound `packBoolList xs < 2 ^ xs.length`. -/
theorem packBoolList_lt_two_pow :
    ∀ (xs : List Bool), packBoolList xs < 2 ^ xs.length
  | [] => by simp [packBoolList]
  | b :: rest => by
    have ih := packBoolList_lt_two_pow rest
    simp only [packBoolList, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Exact bit-extraction identity `Nat.testBit (packBoolList xs) i = (xs[i]?).getD false`. -/
theorem testBit_packBoolList :
    ∀ (xs : List Bool) (i : Nat),
      Nat.testBit (packBoolList xs) i = (xs[i]?).getD false
  | [], i => by simp [packBoolList]
  | b :: rest, 0 => by
    simp only [packBoolList, List.getElem?_cons_zero, Option.getD_some]
    cases b
    · simp [Nat.testBit_zero]
    · simp [Nat.testBit_zero, Nat.add_mul_mod_self_left]
  | b :: rest, i + 1 => by
    simp only [packBoolList, List.getElem?_cons_succ]
    rw [Nat.testBit_succ]
    have hdiv : ((if b then 1 else 0) + 2 * packBoolList rest) / 2 = packBoolList rest := by
      cases b
      · simp
      · simp; omega
    rw [hdiv]
    exact testBit_packBoolList rest i

/-- **Large-Word-Size `1`-Cell, `1`-Probe Counterexample
(`vy13_large_word_size_one_probe_counterexample`):**
When the Word-RAM `w = O(log n)` upper bound in `WordSizeThetaLogN` is omitted and `n ≤ w`
(`w = Ω(n)`), **every** binary SLP family `SLPRandomAccessFamily g_max n` admits a deterministic
static cell-probe data structure using **`s = 1` single `w`-bit cell** and answering every
random-access query `pos : Fin n` in **`t = 1` single cell probe**. -/
def vy13_large_word_size_one_probe_counterexample (g_max n w : Nat) (hnw : n ≤ w) :
    SuccinctDS (SLPRandomAccessFamily g_max n) (Fin n) Bool 1 (Fin (2 ^ w)) 1
      (slpCharAtTarget g_max n) where
  encode p := fun _ =>
    let val := packBoolList (p.1.1.evalVar p.1.2)
    have hlen : (p.1.1.evalVar p.1.2).length = n := by
      rw [p.1.1.evalVar_length_eq_varLen, p.2.2.2]
    have hlt : val < 2 ^ w :=
      lt_of_lt_of_le (hlen ▸ packBoolList_lt_two_pow (p.1.1.evalVar p.1.2))
        (Nat.pow_le_pow_right (by decide) hnw)
    ⟨val, hlt⟩
  query pos :=
    .branch ⟨0, Nat.zero_lt_one⟩ (fun word => .leaf (Nat.testBit word.val pos.val))
  depth_le _ := .branch ⟨0, Nat.zero_lt_one⟩ _ 0 (fun _ => .leaf _ 0)
  correct p pos := by
    dsimp only [CellProbeTree.eval, slpCharAtTarget]
    exact testBit_packBoolList (p.1.1.evalVar p.1.2) pos.val

/-- **Word-Size Guard Dichotomy (`vy13_word_size_guard_dichotomy`):**
Synthesizes the sharp regime boundary governing `Verbin–Yu (2013)`:
1. **Large word size (`N ≤ w`, `w = Ω(N)`):** `1` cell of `w` bits and `t = 1` probe always suffice
   for `slpCharAtTarget g_max N` regardless of `g_max`;
2. **Word-RAM word size (`WordSizeThetaLogN c_lo c_hi (2 ^ ℓ) w`, `w = Θ(log N)`):** no `1`-probe
   `[s, w]` `SuccinctDS` (`0 < s ≤ 2 ^ a`) can solve `slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ)`
   whenever `36 * (c_hi * ℓ) + 2 ≤ m` and
   `Nat.clog 2 (18 * (c_hi * ℓ) + 1) * (18 * a + 2) ≤ ℓ`. -/
theorem vy13_word_size_guard_dichotomy (g_max N : Nat) :
    (∀ w : Nat, N ≤ w →
      Nonempty (SuccinctDS (SLPRandomAccessFamily g_max N) (Fin N) Bool 1 (Fin (2 ^ w)) 1
        (slpCharAtTarget g_max N))) ∧
    (∀ {m ℓ s w a c_lo c_hi : Nat},
      0 < s → s ≤ 2 ^ a →
      WordSizeThetaLogN c_lo c_hi (2 ^ ℓ) w →
      36 * (c_hi * ℓ) + 2 ≤ m →
      Nat.clog 2 (18 * (c_hi * ℓ) + 1) * (18 * a + 2) ≤ ℓ →
      ¬ Nonempty (SuccinctDS (SLPRandomAccessFamily ((m + 3) * (ℓ + 2)) (2 ^ ℓ))
          (Fin (2 ^ ℓ)) Bool s (Fin (2 ^ w)) 1
          (slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ)))) := by
  refine ⟨fun w hNw => ⟨vy13_large_word_size_one_probe_counterexample g_max N w hNw⟩, ?_⟩
  intro m ℓ s w a c_lo c_hi hs_pos hs hword hm_big hℓ_big ⟨ds⟩
  have hw_le : w ≤ c_hi * ℓ := by
    have hlog_pow : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide : 1 < 2) ℓ
    have h := hword.2.2.2
    rwa [hlog_pow] at h
  have hm_pos : 0 < m := by omega
  have hlb := vy13_unconditional_slp_succinctDS_lb hm_pos Nat.zero_lt_one hs_pos hs ds
  simp only [Nat.pow_one, Nat.one_pow, Nat.mul_one] at hlb
  rcases hlb with hm_lt | hℓ_lt
  · have : 36 * w + 2 ≤ 36 * (c_hi * ℓ) + 2 := by omega
    omega
  · have hclog_le : Nat.clog 2 (18 * w + 1) ≤ Nat.clog 2 (18 * (c_hi * ℓ) + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hprod_le : Nat.clog 2 (18 * w + 1) * (18 * a + 2) ≤
        Nat.clog 2 (18 * (c_hi * ℓ) + 1) * (18 * a + 2) :=
      Nat.mul_le_mul_right _ hclog_le
    omega

/-! ### Concrete `decide` Witnesses -/

/-- Explicit catalog of the `C(4, 2) = 6` `2`-element subsets of `{0, 1, 2, 3}`. -/
def twoElemSubsets4 : List (List Nat) :=
  [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]

/-- Concrete `decide` witness 1 (`LSD(2, 4)` density): for `K = 2, m = 2` (`2 * m = 4`),
`twoElemSubsets4` has `6` blocks (`6^2 = 36` subset pairs), and across all `16 × 36 = 576`
query-database pairs in `LSD(2, 4)` exactly `144 = 576 / 4` pairs are disjoint. -/
theorem vy13_lsd_k2_m2_witness :
    twoElemSubsets4.length = 6 ∧
    (((List.range 4).map fun x0 =>
      ((List.range 4).map fun x1 =>
        ((twoElemSubsets4.map fun y0 =>
          twoElemSubsets4.countP fun y1 =>
            (!y0.contains x0 && !y1.contains x1)).sum)).sum).sum) = 144 := by
  decide

/-- Concrete 3-key colored database in `[0, 8)`: `(1, true), (4, false), (6, true)`. -/
def sampleColorDB3 : ColorDB 3 3
  | ⟨0, _⟩ => (⟨1, by decide⟩, true)
  | ⟨1, _⟩ => (⟨4, by decide⟩, false)
  | ⟨2, _⟩ => (⟨6, by decide⟩, true)

/-- Concrete `decide` witness 2 (`colorPredToSLP` on `sampleColorDB3`): compiles the 3-key
colored predecessor instance in universe `N = 8` into an `SLP Bool` of length `8` and size `≤ 30`
matching `[false, true, true, true, false, false, true, true]` at all `8` indices. -/
theorem vy13_colorPredToSLP_witness :
    let res := colorPredToSLP sampleColorDB3
    res.1.size ≤ 30 ∧
    res.1.varLen res.2 = 8 ∧
    res.1.evalVar res.2 = [false, true, true, true, false, false, true, true] ∧
    ((List.finRange 8).all fun x =>
      decide ((res.1.evalVar res.2)[x.val]? = some (colorPredFn 3 3 x sampleColorDB3))) = true := by
  decide

/-- Concrete `decide` witness 3 (large-word `n ≤ w` `1`-probe bit packing on `fibonacciSLP 5`):
`fibonacciSLP 5` (`7` rules, length `13 ≤ w = 16`) packs all `13` bits into `1` single `16`-bit
integer `< 65536` and recovers every character in `1` `Nat.testBit` operation. -/
theorem vy13_large_word_pack_witness :
    let G := fibonacciSLP 5
    let root := G.size - 1
    let packed := packBoolList (G.evalVar root)
    G.varLen root = 13 ∧
    packed < 2 ^ 16 ∧
    ((List.range 13).all fun pos =>
      decide (some (Nat.testBit packed pos) = (G.evalVar root)[pos]?)) = true := by
  decide

end PNP.VY13CompressedRandomAccessCellProbeTheorem
