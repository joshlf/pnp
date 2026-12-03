/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.BMRS02BitprobeMembershipCore

/-!
# Bipartite Expander & Explicit Polynomial-Hash `1`-Bitprobe Storage (`BMRS02BipartiteExpanderStorageCore`)

This module formalizes the randomized `1`-bitprobe upper bounds breaking the deterministic `s ≥ m`
bitvector barrier from H. Buhrman, P. B. Miltersen, J. Radhakrishnan, and S. Venkatesh (*Are
Bitvectors Optimal?*, *SIAM J. Comput.* 31(6):1723–1744, 2002, `doi:10.1137/s0097539702405292`;
preliminary *STOC 2000*, `doi:10.1145/335305.335357`):

1. **Bipartite Graphs, Dispersers, & Bloom-Filter Storage (`Section 1`):**
   - Left-`d`-regular bipartite multigraphs `BipartiteGraph m s d = Fin m → Fin d → Fin s`,
     neighborhoods `nbrs`, `IsBitprobeDisperser`, and `IsVertexExpander`.
   - `bloomExpanderScheme`: setting `T[j] = 1` iff `j ∈ nbrs G S` and probing a uniformly random
     neighbor of `x` yields a `RandBitprobeScheme m n s 1` with zero false negatives and
     false-positive rate `≤ ε` whenever `IsBitprobeDisperser G n ε`.
   - Direct vertex-expander-to-disperser bridge `vertexExpander_to_disperser`.
2. **BMRS Theorem 3 — `(2n, α)`-Vertex Expander ⇒ Two-Sided Error `≤ 2α` (`Section 2`):**
   - Unique-neighbor extraction (`exists_unique_neighbor_vertex`) and backward peeling coloring
     (`exists_peeling_table_on_closure`) on any subset `W` of size `≤ 2n`.
   - Maximal low-expansion closure (`exists_small_closure`) of any `S` (`|S| ≤ n`) to a set `U ⊇ S`
     with `|U| < 2n` such that every `y ∉ U` has at most `2 α d` edges into `nbrs G U`.
   - `expander_to_twoSided_rand1Probe`: every `(2n, α)`-vertex expander induces a deterministic-storage
     randomized `1`-bitprobe scheme with two-sided error `≤ 2 α`.
3. **Unconditional Existential `O((n / ε²) log m)` `1`-Bitprobe Scheme (`Section 3`):**
   - Pure finite counting (`Finset.card`) repeat-collision bound `card_repeat_seqs_le`, binomial bound
     `choose_mul_le_six_pow`, and union bound over all `1 ≤ |A| ≤ 2n` proving existence of a
     `(2n, 1 / (2 q))`-vertex expander with `d = 2 q (Nat.log 2 m + 2)` and
     `s = 96 * n * q ^ 2 * (Nat.log 2 m + 2)` (`exists_bmrs_vertex_expander`).
   - `bmrs02_existential_rand_1probe_ub`: for all `m ≥ 2, n ≥ 1, q ≥ 1`, there exists a randomized
     `1`-bitprobe scheme with `s = 96 * n * q ^ 2 * (Nat.log 2 m + 2)` bits and two-sided error
     `≤ 1 / q`.
4. **Explicit Computable Polynomial-Hash `1`-Bitprobe Scheme (`Section 4`):**
   - Base-`p` digit polynomial encoding `polyOfNat` over `ZMod p` and explicit computable bipartite
     graph `polyHashGraph m p k` (`x ↦ (α, P_x(α))` on `s = p²` bits, left-degree `p`).
   - Root-counting collision bound (`card_poly_collisions_le`) proving `polyHashScheme` achieves
     **one-sided error `≤ n * (k - 1) / p`** (zero false negatives) whenever `p` is prime and
     `m ≤ p ^ k`.
   - Bertrand-postulate parameter instantiation `bmrs02_explicit_polyhash_1probe_ub` yielding
     `s ≤ 4 * (n * Nat.log 2 m * q + 2) ^ 2 = O((n² / ε²) log² m)`, plus the concrete computable
     witness `bmrs02_concrete_1331_vs_121_witness` (`m = 1331, n = 1, s = 121 < 1331, ε = 2 / 11`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BMRS02BipartiteExpanderStorageCore

open scoped BigOperators
open PNP.BMRS02BitprobeMembershipCore

/-! ## Section 1: Bipartite Graphs, Dispersers, & Bloom-Filter `1`-Bitprobe Storage -/

section BipartiteDisperser

/-- Left-`d`-regular bipartite multigraph with left vertices `Fin m` and right vertices `Fin s`. -/
abbrev BipartiteGraph (m s d : Nat) : Type :=
  Fin m → Fin d → Fin s

/-- Right neighborhood `Γ(S) ⊆ Fin s` of a left subset `S ⊆ Fin m`. -/
def nbrs {m s d : Nat} (G : BipartiteGraph m s d) (S : Finset (Fin m)) : Finset (Fin s) :=
  S.biUnion (fun x => Finset.univ.image (G x))

/-- Every edge `(x, i)` with `x ∈ S` lands in `nbrs G S`. -/
theorem mem_nbrs_of_mem {m s d : Nat} (G : BipartiteGraph m s d) {S : Finset (Fin m)}
    {x : Fin m} (hx : x ∈ S) (i : Fin d) : G x i ∈ nbrs G S :=
  Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

/-- Neighborhood of `S` has cardinality at most `S.card * d`. -/
theorem card_nbrs_le {m s d : Nat} (G : BipartiteGraph m s d) (S : Finset (Fin m)) :
    (nbrs G S).card ≤ S.card * d := by
  calc
    (nbrs G S).card ≤ ∑ x ∈ S, (Finset.univ.image (G x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, d := by
        refine Finset.sum_le_sum ?_
        intro x _
        calc
          (Finset.univ.image (G x)).card ≤ (Finset.univ : Finset (Fin d)).card :=
            Finset.card_image_le
          _ = d := by simp
    _ = S.card * d := by simp

/-- Monotonicity of `nbrs G` under subset inclusion. -/
theorem nbrs_mono {m s d : Nat} (G : BipartiteGraph m s d) {A B : Finset (Fin m)} (h : A ⊆ B) :
    nbrs G A ⊆ nbrs G B := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨x, hx, hvx⟩
  exact Finset.mem_biUnion.mpr ⟨x, h hx, hvx⟩

/-- Adding a single left vertex `y` increases `|nbrs G U|` by at most the number of edges from `y`
landing outside `nbrs G U`. -/
theorem card_nbrs_insert_le {m s d : Nat} (G : BipartiteGraph m s d)
    (U : Finset (Fin m)) (y : Fin m) :
    (nbrs G (insert y U)).card ≤
      (nbrs G U).card + (Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G U)).card := by
  classical
  have hsub : nbrs G (insert y U) ⊆
      nbrs G U ∪ (Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G U)).image (G y) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨x, hx, hvx⟩
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · by_cases hvU : v ∈ nbrs G U
      · exact Finset.mem_union_left _ hvU
      · rcases Finset.mem_image.mp hvx with ⟨i, _, rfl⟩
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvU⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hxU, hvx⟩)
  calc
    (nbrs G (insert y U)).card
      ≤ (nbrs G U ∪ (Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G U)).image (G y)).card :=
        Finset.card_le_card hsub
    _ ≤ (nbrs G U).card +
          ((Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G U)).image (G y)).card :=
        Finset.card_union_le _ _
    _ ≤ (nbrs G U).card + (Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G U)).card :=
        Nat.add_le_add_left Finset.card_image_le _

/-- Bitprobe disperser / low-overlap property: for every `S ⊆ Fin m` of size `≤ n` and every
`y ∉ S`, at most an `ε` fraction of `y`'s `d` edges land inside `nbrs G S`. -/
def IsBitprobeDisperser {m s d : Nat} (G : BipartiteGraph m s d) (n : Nat) (ε : ℚ) : Prop :=
  ∀ (S : BoundedSubset m n) (y : Fin m), y ∉ S.val →
    (((Finset.univ.filter (fun i : Fin d => G y i ∈ nbrs G S.val)).card : ℚ) ≤ ε * (d : ℚ))

/-- Vertex-expansion property: every left subset `A ⊆ Fin m` of cardinality `≤ k` has right
neighborhood at least `(1 - α) * d * |A|`. -/
def IsVertexExpander {m s d : Nat} (G : BipartiteGraph m s d) (k : Nat) (α : ℚ) : Prop :=
  ∀ A : Finset (Fin m), A.card ≤ k →
    (1 - α) * (d : ℚ) * (A.card : ℚ) ≤ ((nbrs G A).card : ℚ)

/-- Constructive Bloom-filter / expander-storage randomized `1`-bitprobe scheme for any bipartite
graph `G : BipartiteGraph m s d` (`0 < d`): stores the indicator bitstring of `nbrs G S` and probes
a uniformly random neighbor `G x i` of `x`. -/
def bloomExpanderScheme {m n s d : Nat} (hd : 0 < d) (G : BipartiteGraph m s d) :
    RandBitprobeScheme m n s 1 where
  numCoins := d
  numCoins_pos := hd
  weight _ := (1 : ℚ) / (d : ℚ)
  weight_nonneg _ := by positivity
  weight_sum_one := by
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
    simp [hdq]
  store S j := decide (j ∈ nbrs G S.val)
  query i x := (OneProbeQuery.read (G x i) false).toTree
  depth_le i x := OneProbeQuery.toTree_depth_le_one _

/-- **BMRS Theorem 2 (Disperser ⇒ One-Sided Error `1`-Bitprobe Scheme):**
If `IsBitprobeDisperser G n ε` (with `0 < d`), then `bloomExpanderScheme hd G` has zero false
negatives and false-positive rate at most `ε`. -/
theorem bloomExpanderScheme_oneSidedError {m n s d : Nat} (hd : 0 < d)
    (G : BipartiteGraph m s d) {ε : ℚ} (hdisp : IsBitprobeDisperser G n ε) :
    (bloomExpanderScheme (n := n) hd G).HasOneSidedError ε := by
  have hdq_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  constructor
  · intro S x hx
    unfold RandBitprobeScheme.errorProb bloomExpanderScheme
    refine Finset.sum_eq_zero ?_
    intro i _
    have hmem : G x i ∈ nbrs G S.val := mem_nbrs_of_mem G hx i
    simp [OneProbeQuery.toTree_eval, OneProbeQuery.eval, hx, hmem]
  · intro S y hy
    unfold RandBitprobeScheme.errorProb bloomExpanderScheme
    have hsum :
        (∑ i : Fin d,
          if ((OneProbeQuery.read (G y i) false).toTree).eval
              (fun j => decide (j ∈ nbrs G S.val)) = decide (y ∈ S.val)
          then (0 : ℚ) else 1 / (d : ℚ)) =
        (((Finset.univ.filter (fun i : Fin d => G y i ∈ nbrs G S.val)).card : ℚ) / (d : ℚ)) := by
      have hterm : ∀ i : Fin d,
          (if ((OneProbeQuery.read (G y i) false).toTree).eval
              (fun j => decide (j ∈ nbrs G S.val)) = decide (y ∈ S.val)
          then (0 : ℚ) else 1 / (d : ℚ)) =
          (if G y i ∈ nbrs G S.val then (1 : ℚ) / (d : ℚ) else 0) := by
        intro i
        rw [OneProbeQuery.toTree_eval]
        simp only [OneProbeQuery.eval, Bool.xor_false, decide_eq_false hy]
        by_cases hmem : G y i ∈ nbrs G S.val <;> simp [hmem]
      calc
        ∑ i : Fin d, _ = ∑ i : Fin d, (if G y i ∈ nbrs G S.val then (1 : ℚ) / (d : ℚ) else 0) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
        _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => G y i ∈ nbrs G S.val),
              ((1 : ℚ) / (d : ℚ)) := by
          rw [Finset.sum_filter]
        _ = ((Finset.univ.filter (fun i : Fin d => G y i ∈ nbrs G S.val)).card : ℚ) / (d : ℚ) := by
          simp [div_eq_mul_inv]
    rw [hsum]
    have hbound := hdisp S y hy
    exact (div_le_iff₀ hdq_pos).mpr hbound

private theorem card_filter_add_not {α : Type} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Direct vertex-expander-to-disperser bridge: any `(n + 1, α)`-vertex expander (with `0 ≤ α`) is
an `(n, α * (n + 1))`-bitprobe disperser. -/
theorem vertexExpander_to_disperser {m s d n : Nat} (G : BipartiteGraph m s d) {α : ℚ}
    (hα : 0 ≤ α) (hexp : IsVertexExpander G (n + 1) α) :
    IsBitprobeDisperser G n (α * ((n + 1 : Nat) : ℚ)) := by
  intro S y hy
  have hcard_ins : (insert y S.val).card = S.val.card + 1 := Finset.card_insert_of_notMem hy
  have hle_n1 : (insert y S.val).card ≤ n + 1 := by rw [hcard_ins]; exact Nat.add_le_add_right S.2 1
  have h1 := hexp (insert y S.val) hle_n1
  rw [hcard_ins] at h1
  have h2 := card_nbrs_insert_le G S.val y
  have h3 := card_nbrs_le G S.val
  have hcomp :
      (Finset.univ.filter (fun i : Fin d => G y i ∈ nbrs G S.val)).card +
      (Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G S.val)).card = d := by
    simpa using card_filter_add_not (Finset.univ : Finset (Fin d)) (fun i : Fin d => G y i ∈ nbrs G S.val)
  have h2q : ((nbrs G (insert y S.val)).card : ℚ) ≤
      ((nbrs G S.val).card : ℚ) +
      ((Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G S.val)).card : ℚ) := by
    exact_mod_cast h2
  have h3q : ((nbrs G S.val).card : ℚ) ≤ (S.val.card : ℚ) * (d : ℚ) := by
    exact_mod_cast h3
  have hcompq :
      ((Finset.univ.filter (fun i : Fin d => G y i ∈ nbrs G S.val)).card : ℚ) +
      ((Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G S.val)).card : ℚ) = (d : ℚ) := by
    exact_mod_cast hcomp
  have hSn : (S.val.card : ℚ) + 1 ≤ ((n + 1 : Nat) : ℚ) := by
    have : S.val.card + 1 ≤ n + 1 := Nat.add_le_add_right S.2 1
    exact_mod_cast this
  have hcast : ((S.val.card + 1 : Nat) : ℚ) = (S.val.card : ℚ) + 1 := by push_cast; ring
  rw [hcast] at h1
  have hmul : α * ((S.val.card : ℚ) + 1) * (d : ℚ) ≤ α * ((n + 1 : Nat) : ℚ) * (d : ℚ) := by
    have hd0 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSn hα) hd0
  linarith

end BipartiteDisperser

/-! ## Section 2: BMRS Theorem 3 — `(2n, α)`-Vertex Expander ⇒ `t = 1` Error `≤ 2α` -/

section ExpanderPeelingScheme

/-- **Unique-Neighbor Extraction Lemma (`exists_unique_neighbor_vertex`):**
In any `(k, α)`-vertex expander `G`, every nonempty subset `W ⊆ Fin m` of size `≤ k` contains a
vertex `w ∈ W` with at most `2 * α * d` edges colliding into `nbrs G (W.erase w)`. -/
theorem exists_unique_neighbor_vertex {m s d k : Nat} (G : BipartiteGraph m s d) {α : ℚ}
    (hexp : IsVertexExpander G k α) {W : Finset (Fin m)} (hWne : W.Nonempty) (hWk : W.card ≤ k) :
    ∃ w ∈ W,
      ((Finset.univ.filter (fun i : Fin d => G w i ∈ nbrs G (W.erase w))).card : ℚ) ≤
        2 * α * (d : ℚ) := by
  classical
  let E : Finset (Fin m × Fin d) := W ×ˢ (Finset.univ : Finset (Fin d))
  let f : Fin m × Fin d → Fin s := fun p => G p.1 p.2
  have hEcard : E.card = W.card * d := by simp [E]
  have himg : E.image f = nbrs G W := by
    ext v
    simp only [E, f, nbrs, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      true_and, Finset.mem_biUnion, Prod.exists]
    constructor
    · rintro ⟨x, i, hx, rfl⟩
      exact ⟨x, hx, i, rfl⟩
    · rintro ⟨x, hx, i, rfl⟩
      exact ⟨x, i, hx, rfl⟩
  let fib : Fin s → Finset (Fin m × Fin d) := fun v => E.filter (fun p => f p = v)
  let U1 : Finset (Fin s) := (nbrs G W).filter (fun v => (fib v).card = 1)
  let U2 : Finset (Fin s) := (nbrs G W).filter (fun v => 2 ≤ (fib v).card)
  have hpart : U1.card + U2.card = (nbrs G W).card := by
    have hdisj : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      omega
    have hunion : U1 ∪ U2 = nbrs G W := by
      ext v
      simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        have hpos : 1 ≤ (fib v).card := by
          rw [← himg] at hv
          rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        by_cases h1 : (fib v).card = 1
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_fib : ∑ v ∈ nbrs G W, (fib v).card = E.card := by
    rw [← himg]
    have := Finset.card_eq_sum_card_fiberwise (s := E) (t := E.image f) (f := f)
      (fun p hp => Finset.mem_image_of_mem f hp)
    exact this.symm
  have hdeg_bound : U1.card + 2 * U2.card ≤ W.card * d := by
    have hdisj : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      omega
    have hunion : U1 ∪ U2 = nbrs G W := by
      ext v
      simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        have hpos : 1 ≤ (fib v).card := by
          rw [← himg] at hv
          rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        by_cases h1 : (fib v).card = 1
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, by omega⟩
    have h1 : ∑ v ∈ U1, (fib v).card = U1.card := by
      calc
        ∑ v ∈ U1, (fib v).card = ∑ _v ∈ U1, 1 :=
          Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
        _ = U1.card := by simp
    have h2 : 2 * U2.card ≤ ∑ v ∈ U2, (fib v).card := by
      calc
        2 * U2.card = ∑ _v ∈ U2, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ U2, (fib v).card :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
    have hsplit : ∑ v ∈ nbrs G W, (fib v).card =
        (∑ v ∈ U1, (fib v).card) + (∑ v ∈ U2, (fib v).card) := by
      rw [← hunion, Finset.sum_union hdisj]
    omega
  -- Every vertex in `U1` maps uniquely to a slot `(w, i)` with `G w i ∉ nbrs G (W.erase w)`.
  let goodSlots : Finset (Fin m × Fin d) :=
    E.filter (fun p => G p.1 p.2 ∉ nbrs G (W.erase p.1))
  have hU1_le_good : U1.card ≤ goodSlots.card := by
    have hsub : U1 ⊆ goodSlots.image f := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hcard1⟩
      rcases Finset.card_eq_one.mp hcard1 with ⟨p, hp_eq⟩
      have hp_mem : p ∈ fib v := by rw [hp_eq]; exact Finset.mem_singleton_self p
      rcases Finset.mem_filter.mp hp_mem with ⟨hpE, hfp⟩
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpE, ?_⟩, hfp⟩
      intro hcoll
      rcases Finset.mem_biUnion.mp hcoll with ⟨w', hw', hv'⟩
      rcases Finset.mem_image.mp hv' with ⟨j, _, hGw'⟩
      have hw'W : w' ∈ W := (Finset.mem_erase.mp hw').2
      have hne : w' ≠ p.1 := (Finset.mem_erase.mp hw').1
      have hp'_mem : (w', j) ∈ fib v := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw'W, Finset.mem_univ j⟩, ?_⟩
        simpa [f] using hGw'.trans hfp
      rw [hp_eq, Finset.mem_singleton] at hp'_mem
      exact hne (congrArg Prod.fst hp'_mem)
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hgood_sum :
      goodSlots.card =
        ∑ w ∈ W, (Finset.univ.filter (fun i : Fin d => G w i ∉ nbrs G (W.erase w))).card := by
    have hEq : goodSlots = W.biUnion (fun w =>
        (Finset.univ.filter (fun i : Fin d => G w i ∉ nbrs G (W.erase w))).image
          (fun i => (w, i))) := by
      ext p
      rcases p with ⟨w, i⟩
      simp only [goodSlots, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hw, hnot⟩
        exact ⟨w, hw, i, hnot, rfl, rfl⟩
      · rintro ⟨w', hw', i', hnot, rfl, rfl⟩
        exact ⟨hw', hnot⟩
    rw [hEq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl ?_
      intro w _
      refine Finset.card_image_of_injective _ ?_
      intro i j h
      exact (Prod.mk.inj h).2
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq2⟩
      exact hne (Prod.mk.inj hEq2).1.symm
  -- Combine `2 * |nbrs G W| - W.card * d ≤ U1.card ≤ goodSlots.card` with expansion.
  have h2U1 : 2 * (nbrs G W).card ≤ goodSlots.card + W.card * d := by omega
  have hexpW := hexp W hWk
  have hsum_coll :
      (∑ w ∈ W,
        ((Finset.univ.filter (fun i : Fin d => G w i ∈ nbrs G (W.erase w))).card : ℚ)) ≤
      (W.card : ℚ) * (2 * α * (d : ℚ)) := by
    have hcomp_each : ∀ w ∈ W,
        ((Finset.univ.filter (fun i : Fin d => G w i ∈ nbrs G (W.erase w))).card : ℚ) +
        ((Finset.univ.filter (fun i : Fin d => G w i ∉ nbrs G (W.erase w))).card : ℚ) =
        (d : ℚ) := by
      intro w _
      have h' : (Finset.univ.filter (fun i : Fin d => G w i ∈ nbrs G (W.erase w))).card +
          (Finset.univ.filter (fun i : Fin d => G w i ∉ nbrs G (W.erase w))).card = d := by
        simpa using card_filter_add_not (Finset.univ : Finset (Fin d))
          (fun i : Fin d => G w i ∈ nbrs G (W.erase w))
      exact_mod_cast h'
    have htot :
        (∑ w ∈ W,
          ((Finset.univ.filter (fun i : Fin d => G w i ∈ nbrs G (W.erase w))).card : ℚ)) +
        (goodSlots.card : ℚ) = (W.card : ℚ) * (d : ℚ) := by
      rw [hgood_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      calc
        ∑ w ∈ W, _ = ∑ _w ∈ W, (d : ℚ) := Finset.sum_congr rfl hcomp_each
        _ = (W.card : ℚ) * (d : ℚ) := by simp
    have h2U1q : 2 * ((nbrs G W).card : ℚ) ≤ (goodSlots.card : ℚ) + (W.card : ℚ) * (d : ℚ) := by
      exact_mod_cast h2U1
    linarith
  by_contra hall
  push Not at hall
  have hgt : (W.card : ℚ) * (2 * α * (d : ℚ)) <
      ∑ w ∈ W, ((Finset.univ.filter (fun i : Fin d => G w i ∈ nbrs G (W.erase w))).card : ℚ) := by
    calc
      (W.card : ℚ) * (2 * α * (d : ℚ)) = ∑ _w ∈ W, (2 * α * (d : ℚ)) := by simp
      _ < ∑ w ∈ W, ((Finset.univ.filter (fun i : Fin d => G w i ∈ nbrs G (W.erase w))).card : ℚ) :=
        Finset.sum_lt_sum_of_nonempty hWne (fun w hw => hall w hw)
  linarith

/-- **Peeling Coloring Lemma (`exists_peeling_table_on_closure`):**
For any `(k, α)`-vertex expander `G`, target set `S ⊆ Fin m`, and subset `W ⊆ Fin m` of size `≤ k`,
there exists a table `T : Fin s → Bool` supported on `nbrs G W` such that every `w ∈ W` agrees with
`decide (w ∈ S)` on all but at most `2 * α * d` of its `d` neighbors. -/
theorem exists_peeling_table_on_closure {m s d k : Nat} (G : BipartiteGraph m s d) {α : ℚ}
    (hexp : IsVertexExpander G k α) (S : Finset (Fin m)) :
    ∀ (W : Finset (Fin m)), W.card ≤ k →
      ∃ T : Fin s → Bool,
        (∀ j : Fin s, j ∉ nbrs G W → T j = false) ∧
        (∀ w ∈ W,
          ((Finset.univ.filter (fun i : Fin d => T (G w i) ≠ decide (w ∈ S))).card : ℚ) ≤
            2 * α * (d : ℚ)) := by
  classical
  intro W
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | h c ih =>
      intro hWk
      by_cases hW : W.Nonempty
      · have hWcard_k : W.card ≤ k := by omega
        rcases exists_unique_neighbor_vertex G hexp hW hWcard_k with ⟨w0, hw0, hcoll⟩
        let W' : Finset (Fin m) := W.erase w0
        have hW'card : W'.card < c := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem hw0
        have hW'k : W'.card ≤ k := by omega
        rcases ih W'.card hW'card W' rfl hW'k with ⟨T', hT'supp, hT'err⟩
        let T : Fin s → Bool := fun j =>
          if j ∈ nbrs G W' then T' j
          else if j ∈ nbrs G {w0} then decide (w0 ∈ S)
          else false
        refine ⟨T, ?_, ?_⟩
        · intro j hj
          have hj1 : j ∉ nbrs G W' := fun h => hj (nbrs_mono G (Finset.erase_subset w0 W) h)
          have hj2 : j ∉ nbrs G {w0} := fun h =>
            hj (nbrs_mono G (Finset.singleton_subset_iff.mpr hw0) h)
          simp [T, hj1, hj2]
        · intro w hw
          by_cases hww0 : w = w0
          · subst hww0
            have hsub :
                Finset.univ.filter (fun i : Fin d => T (G w i) ≠ decide (w ∈ S)) ⊆
                Finset.univ.filter (fun i : Fin d => G w i ∈ nbrs G W') := by
              intro i hi
              have hne := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
              by_contra hnot
              have hmem : G w i ∈ nbrs G {w} := mem_nbrs_of_mem G (Finset.mem_singleton_self w) i
              have hval : T (G w i) = decide (w ∈ S) := by simp [T, hnot, hmem]
              exact hne hval
            have hle : ((Finset.univ.filter (fun i : Fin d => T (G w i) ≠ decide (w ∈ S))).card : ℚ) ≤
                ((Finset.univ.filter (fun i : Fin d => G w i ∈ nbrs G W')).card : ℚ) := by
              exact_mod_cast Finset.card_le_card hsub
            exact le_trans hle hcoll
          · have hwW' : w ∈ W' := Finset.mem_erase.mpr ⟨hww0, hw⟩
            have hEq :
                Finset.univ.filter (fun i : Fin d => T (G w i) ≠ decide (w ∈ S)) =
                Finset.univ.filter (fun i : Fin d => T' (G w i) ≠ decide (w ∈ S)) := by
              ext i
              have hmem : G w i ∈ nbrs G W' := mem_nbrs_of_mem G hwW' i
              simp [T, hmem]
            rw [hEq]
            exact hT'err w hwW'
      · have hWempty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
        subst hWempty
        exact ⟨fun _ => false, fun _ _ => rfl, fun _ hw => by simp at hw⟩

/-- **Maximal Low-Expansion Closure (`exists_small_closure`):**
In any `(2 * n, α)`-vertex expander `G` (`1 ≤ n`, `0 < d`, `0 < α`), every `S` of size `≤ n`
extends to a closure `U ⊇ S` with `U.card < 2 * n` such that every `y ∉ U` has at most `2 * α * d`
edges into `nbrs G U`. -/
theorem exists_small_closure {m s d n : Nat} (G : BipartiteGraph m s d) {α : ℚ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α)
    (hexp : IsVertexExpander G (2 * n) α) (S : BoundedSubset m n) :
    ∃ U : Finset (Fin m),
      S.val ⊆ U ∧ U.card < 2 * n ∧
      ∀ y : Fin m, y ∉ U →
        ((Finset.univ.filter (fun i : Fin d => G y i ∈ nbrs G U)).card : ℚ) ≤ 2 * α * (d : ℚ) := by
  classical
  let P : Finset (Fin m) → Prop := fun U =>
    S.val ⊆ U ∧ U.card ≤ 2 * n ∧
    (U = S.val ∨
      ((nbrs G U).card : ℚ) <
        (S.val.card : ℚ) * (d : ℚ) +
        ((U.card - S.val.card : Nat) : ℚ) * (1 - 2 * α) * (d : ℚ))
  have hS : P S.val := ⟨Finset.Subset.rfl, by have := S.2; omega, Or.inl rfl⟩
  let valid : Finset (Finset (Fin m)) := Finset.univ.filter P
  have hvalid_ne : valid.Nonempty := ⟨S.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
  rcases Finset.exists_max_image valid Finset.card hvalid_ne with ⟨U, hUmem, hUmax⟩
  have hPU : P U := (Finset.mem_filter.mp hUmem).2
  rcases hPU with ⟨hSU, hUle2n, hUcond⟩
  have hUlt2n : U.card < 2 * n := by
    by_contra hge
    have hUeq : U.card = 2 * n := by omega
    rcases hUcond with rfl | hstrict
    · have := S.2; omega
    · have hexpU := hexp U hUle2n
      rw [hUeq] at hexpU hstrict
      have hSsub : S.val.card ≤ n := S.2
      have hdiff : ((2 * n - S.val.card : Nat) : ℚ) = (2 * n : ℚ) - (S.val.card : ℚ) := by
        have : S.val.card ≤ 2 * n := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hdiff] at hstrict
      have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
      have h2n_cast : ((2 * n : Nat) : ℚ) = 2 * (n : ℚ) := by push_cast; ring
      rw [h2n_cast] at hexpU
      have hSq : (S.val.card : ℚ) ≤ (n : ℚ) := by exact_mod_cast hSsub
      have hkey : (2 * (n : ℚ) - (S.val.card : ℚ)) ≥ (n : ℚ) := by linarith
      have hmul : 2 * α * (d : ℚ) * (n : ℚ) ≤
          2 * α * (d : ℚ) * (2 * (n : ℚ) - (S.val.card : ℚ)) := by
        have hpos : 0 ≤ 2 * α * (d : ℚ) := by positivity
        exact mul_le_mul_of_nonneg_left hkey hpos
      linarith
  refine ⟨U, hSU, hUlt2n, ?_⟩
  intro y hy
  by_contra hgt
  push Not at hgt
  let U' : Finset (Fin m) := insert y U
  have hU'card : U'.card = U.card + 1 := Finset.card_insert_of_notMem hy
  have hU'le2n : U'.card ≤ 2 * n := by omega
  have hSU' : S.val ⊆ U' := Finset.Subset.trans hSU (Finset.subset_insert y U)
  have hcomp :
      ((Finset.univ.filter (fun i : Fin d => G y i ∈ nbrs G U)).card : ℚ) +
      ((Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G U)).card : ℚ) = (d : ℚ) := by
    have h' : (Finset.univ.filter (fun i : Fin d => G y i ∈ nbrs G U)).card +
        (Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G U)).card = d := by
      simpa using card_filter_add_not (Finset.univ : Finset (Fin d))
        (fun i : Fin d => G y i ∈ nbrs G U)
    exact_mod_cast h'
  have hins_q : ((nbrs G U').card : ℚ) ≤
      ((nbrs G U).card : ℚ) +
      ((Finset.univ.filter (fun i : Fin d => G y i ∉ nbrs G U)).card : ℚ) := by
    exact_mod_cast card_nbrs_insert_le G U y
  have hU_nbr_le : ((nbrs G U).card : ℚ) ≤
      (S.val.card : ℚ) * (d : ℚ) +
      ((U.card - S.val.card : Nat) : ℚ) * (1 - 2 * α) * (d : ℚ) := by
    rcases hUcond with rfl | hstrict
    · have hle : ((nbrs G S.val).card : ℚ) ≤ (S.val.card : ℚ) * (d : ℚ) := by
        exact_mod_cast card_nbrs_le G S.val
      simpa using hle
    · exact le_of_lt hstrict
  have hScard_le_U : S.val.card ≤ U.card := Finset.card_le_card hSU
  have hsub_step : ((U'.card - S.val.card : Nat) : ℚ) =
      ((U.card - S.val.card : Nat) : ℚ) + 1 := by
    have : U'.card - S.val.card = (U.card - S.val.card) + 1 := by omega
    rw [this]; push_cast; ring
  have hPU' : P U' := by
    refine ⟨hSU', hU'le2n, Or.inr ?_⟩
    rw [hsub_step]
    linarith
  have hU'mem : U' ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPU'⟩
  have hmax := hUmax U' hU'mem
  omega

/-- **BMRS Theorem 3 (`expander_to_twoSided_rand1Probe`):**
Every `(2 * n, α)`-vertex expander `G : BipartiteGraph m s d` (`1 ≤ n`, `0 < d`, `0 < α`) yields a
deterministic-storage randomized `1`-bitprobe scheme `R : RandBitprobeScheme m n s 1` with
two-sided error at most `2 * α`. -/
theorem expander_to_twoSided_rand1Probe {m n s d : Nat} (G : BipartiteGraph m s d) {α : ℚ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α)
    (hexp : IsVertexExpander G (2 * n) α) :
    ∃ R : RandBitprobeScheme m n s 1, R.HasTwoSidedError (2 * α) := by
  classical
  have hex_table : ∀ S : BoundedSubset m n,
      ∃ T : Fin s → Bool, ∀ x : Fin m,
        ((Finset.univ.filter (fun i : Fin d => T (G x i) ≠ decide (x ∈ S.val))).card : ℚ) ≤
          2 * α * (d : ℚ) := by
    intro S
    rcases exists_small_closure G hn hd hα hexp S with ⟨U, hSU, hUlt2n, hUout⟩
    rcases exists_peeling_table_on_closure G hexp S.val U (le_of_lt hUlt2n) with
      ⟨T, hTsupp, hTerr⟩
    refine ⟨T, fun x => ?_⟩
    by_cases hxU : x ∈ U
    · exact hTerr x hxU
    · have hxS : x ∉ S.val := fun h => hxU (hSU h)
      have hsub :
          Finset.univ.filter (fun i : Fin d => T (G x i) ≠ decide (x ∈ S.val)) ⊆
          Finset.univ.filter (fun i : Fin d => G x i ∈ nbrs G U) := by
        intro i hi
        have hne := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        by_contra hnot
        have hTf : T (G x i) = false := hTsupp (G x i) hnot
        simp [hTf, hxS] at hne
      have hle : ((Finset.univ.filter (fun i : Fin d => T (G x i) ≠ decide (x ∈ S.val))).card : ℚ) ≤
          ((Finset.univ.filter (fun i : Fin d => G x i ∈ nbrs G U)).card : ℚ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact le_trans hle (hUout x hxU)
  let storeFn : BoundedSubset m n → (Fin s → Bool) := fun S => (hex_table S).choose
  have hstore_spec : ∀ (S : BoundedSubset m n) (x : Fin m),
      ((Finset.univ.filter (fun i : Fin d => storeFn S (G x i) ≠ decide (x ∈ S.val))).card : ℚ) ≤
        2 * α * (d : ℚ) := fun S => (hex_table S).choose_spec
  let R : RandBitprobeScheme m n s 1 :=
    { numCoins := d
      numCoins_pos := hd
      weight := fun _ => (1 : ℚ) / (d : ℚ)
      weight_nonneg := fun _ => by positivity
      weight_sum_one := by
        have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
        simp [hdq]
      store := storeFn
      query := fun i x => (OneProbeQuery.read (G x i) false).toTree
      depth_le := fun _ _ => OneProbeQuery.toTree_depth_le_one _ }
  refine ⟨R, fun S x => ?_⟩
  have hdq_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hsum :
      R.errorProb S x =
        ((Finset.univ.filter (fun i : Fin d => storeFn S (G x i) ≠ decide (x ∈ S.val))).card : ℚ) /
        (d : ℚ) := by
    unfold RandBitprobeScheme.errorProb
    have hterm : ∀ i : Fin d,
        (if ((OneProbeQuery.read (G x i) false).toTree).eval (storeFn S) = decide (x ∈ S.val)
        then (0 : ℚ) else 1 / (d : ℚ)) =
        (if storeFn S (G x i) ≠ decide (x ∈ S.val) then (1 : ℚ) / (d : ℚ) else 0) := by
      intro i
      rw [OneProbeQuery.toTree_eval]
      simp only [OneProbeQuery.eval, Bool.xor_false]
      by_cases hEq : storeFn S (G x i) = decide (x ∈ S.val) <;> simp [hEq]
    calc
      ∑ i : Fin d, _ =
          ∑ i : Fin d, (if storeFn S (G x i) ≠ decide (x ∈ S.val) then (1 : ℚ) / (d : ℚ) else 0) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => storeFn S (G x i) ≠ decide (x ∈ S.val)),
            ((1 : ℚ) / (d : ℚ)) := by
        rw [Finset.sum_filter]
      _ = _ := by simp [div_eq_mul_inv]
  rw [hsum]
  exact (div_le_iff₀ hdq_pos).mpr (hstore_spec S x)

end ExpanderPeelingScheme

/-! ## Section 3: Probabilistic Existence of `O((n / ε²) log m)` Vertex Expanders -/

section ProbabilisticExpanderExistence

private theorem succ_pow_le_three_mul_pow (k : Nat) :
    (k + 1) ^ k ≤ 3 * k ^ k := by
  cases k with
  | zero => simp
  | succ k' =>
      let m := k' + 1
      have hbin : (m + 1) ^ m = ∑ j ∈ Finset.range (m + 1), Nat.choose m j * m ^ (m - j) := by
        have h := add_pow 1 m m
        rw [add_comm] at h
        rw [h]
        refine Finset.sum_congr rfl ?_
        intro j _
        simp [mul_comm]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          Nat.choose m j * m ^ (m - j) * (2 ^ (j - 1)) ≤ m ^ m * (if j = 0 then 1 else 1) := by
        intro j hj
        have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hpow_fac : 2 ^ (j - 1) ≤ j.factorial := by
          clear hj hjm hbin
          induction j with
          | zero => simp
          | succ r ih =>
              cases r with
              | zero => simp
              | succ r' =>
                  rw [Nat.factorial_succ]
                  have h1 : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [Nat.pow_succ]; ring
                  have h2 : 2 ≤ r' + 2 := by omega
                  calc
                    2 ^ (r' + 1) = 2 * 2 ^ r' := h1
                    _ ≤ (r' + 2) * (r' + 1).factorial := Nat.mul_le_mul h2 ih
        have hch_fac : Nat.choose m j * j.factorial ≤ m ^ j := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          clear hj hjm hbin hpow_fac
          induction j with
          | zero => simp
          | succ r ih =>
              rw [Nat.descFactorial_succ, Nat.pow_succ]
              calc
                (m - r) * m.descFactorial r ≤ m * m ^ r := Nat.mul_le_mul (Nat.sub_le m r) ih
                _ = m ^ r * m := mul_comm _ _
        have hexp : m ^ j * m ^ (m - j) = m ^ m := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hjm]
        simp only [ite_self]
        calc
          Nat.choose m j * m ^ (m - j) * 2 ^ (j - 1)
            = (Nat.choose m j * 2 ^ (j - 1)) * m ^ (m - j) := by ring
          _ ≤ (Nat.choose m j * j.factorial) * m ^ (m - j) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_fac)
          _ ≤ m ^ j * m ^ (m - j) := Nat.mul_le_mul_right _ hch_fac
          _ = m ^ m := hexp
          _ = m ^ m * 1 := (mul_one _).symm
      -- Sum in `ℚ`: `∑_{j=0}^m (C(m, j) * m^{m-j}) / m^m ≤ 1 + ∑_{j=1}^m 1 / 2^{j-1} < 3`.
      have hm_pos : (0 : ℚ) < (m ^ m : ℚ) := by positivity
      have hq : ((m + 1 : Nat) ^ m : ℚ) ≤ 3 * (m ^ m : ℚ) := by
        have hbinq : (((m + 1 : Nat) ^ m : Nat) : ℚ) =
            ∑ j ∈ Finset.range (m + 1), ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ) := by
          exact_mod_cast hbin
        have hbound_each : ∀ j ∈ Finset.range (m + 1),
            ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ) ≤
              (m ^ m : ℚ) * ((1 : ℚ) / (2 ^ (j - 1) : ℚ)) := by
          intro j hj
          have hnat := hterm j hj
          simp only [ite_self, mul_one] at hnat
          have hqnat : ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ) * (2 ^ (j - 1) : ℚ) ≤
              (m ^ m : ℚ) := by
            exact_mod_cast hnat
          have h2pos : (0 : ℚ) < (2 ^ (j - 1) : ℚ) := by positivity
          calc
            ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ)
              ≤ (m ^ m : ℚ) / (2 ^ (j - 1) : ℚ) := (le_div_iff₀ h2pos).mpr hqnat
            _ = (m ^ m : ℚ) * (1 / (2 ^ (j - 1) : ℚ)) := by ring
        have hgeom : ∀ t : Nat, ∑ j ∈ Finset.range (t + 1), ((1 : ℚ) / (2 ^ (j - 1) : ℚ)) ≤ 3 := by
          intro t
          have hsub : ∀ r : Nat,
              ∑ j ∈ Finset.range r, ((1 : ℚ) / (2 ^ j : ℚ)) = 2 - (2 : ℚ) / (2 ^ r : ℚ) := by
            intro r
            induction r with
            | zero => norm_num
            | succ r' ih =>
                rw [Finset.sum_range_succ, ih]
                have hpow : (2 ^ (r' + 1) : ℚ) = 2 * (2 ^ r' : ℚ) := by rw [pow_succ]; ring
                rw [hpow]
                have hpos : (0 : ℚ) < (2 ^ r' : ℚ) := by positivity
                field_simp
                ring
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_sub, pow_zero, div_one, Nat.add_sub_cancel]
          rw [hsub t]
          have hpos : (0 : ℚ) ≤ (2 : ℚ) / (2 ^ t : ℚ) := by positivity
          linarith
        calc
          ((m + 1 : Nat) ^ m : ℚ)
            = (((m + 1 : Nat) ^ m : Nat) : ℚ) := by push_cast; rfl
          _ = ∑ j ∈ Finset.range (m + 1), ((Nat.choose m j * m ^ (m - j) : Nat) : ℚ) := hbinq
          _ ≤ ∑ j ∈ Finset.range (m + 1), (m ^ m : ℚ) * ((1 : ℚ) / (2 ^ (j - 1) : ℚ)) :=
              Finset.sum_le_sum hbound_each
          _ = (m ^ m : ℚ) * ∑ j ∈ Finset.range (m + 1), ((1 : ℚ) / (2 ^ (j - 1) : ℚ)) := by
              rw [← Finset.mul_sum]
          _ ≤ (m ^ m : ℚ) * 3 :=
              mul_le_mul_of_nonneg_left (hgeom m) (le_of_lt hm_pos)
          _ = 3 * (m ^ m : ℚ) := by ring
      exact_mod_cast hq

/-- Elementary factorial lower bound `r ^ r ≤ 3 ^ r * r.factorial` for every `r : Nat`. -/
theorem pow_le_three_pow_mul_factorial (r : Nat) : r ^ r ≤ 3 ^ r * r.factorial := by
  induction r with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.factorial_succ]
      calc
        (k + 1) ^ k * (k + 1)
          ≤ (3 * k ^ k) * (k + 1) := Nat.mul_le_mul_right _ (succ_pow_le_three_mul_pow k)
        _ ≤ (3 * (3 ^ k * k.factorial)) * (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
        _ = 3 ^ k * 3 * ((k + 1) * k.factorial) := by ring

/-- Elementary binomial upper bound `Nat.choose a r * r ^ r ≤ (3 * a) ^ r`. -/
theorem choose_mul_pow_le_three_pow (a r : Nat) :
    Nat.choose a r * r ^ r ≤ (3 * a) ^ r := by
  have h1 : Nat.choose a r * r.factorial ≤ a ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    induction r with
    | zero => simp
    | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.pow_succ]
        calc
          (a - k) * a.descFactorial k ≤ a * a ^ k := Nat.mul_le_mul (Nat.sub_le a k) ih
          _ = a ^ k * a := mul_comm _ _
  calc
    Nat.choose a r * r ^ r
      ≤ Nat.choose a r * (3 ^ r * r.factorial) :=
        Nat.mul_le_mul_left _ (pow_le_three_pow_mul_factorial r)
    _ = 3 ^ r * (Nat.choose a r * r.factorial) := by ring
    _ ≤ 3 ^ r * a ^ r := Nat.mul_le_mul_left _ h1
    _ = (3 * a) ^ r := (Nat.mul_pow 3 a r).symm

/-- Corollary: `Nat.choose (2 * q * r) r ≤ (6 * q) ^ r` for all `q, r : Nat`. -/
theorem choose_two_mul_le_six_pow (q r : Nat) :
    Nat.choose (2 * q * r) r ≤ (6 * q) ^ r := by
  cases r with
  | zero => simp
  | succ r' =>
      let R := r' + 1
      have hpos : 0 < R ^ R := Nat.pos_of_ne_zero (by positivity)
      have hmul : Nat.choose (2 * q * R) R * R ^ R ≤ (6 * q) ^ R * R ^ R := by
        calc
          Nat.choose (2 * q * R) R * R ^ R
            ≤ (3 * (2 * q * R)) ^ R := choose_mul_pow_le_three_pow (2 * q * R) R
          _ = ((6 * q) * R) ^ R := by congr 1; ring
          _ = (6 * q) ^ R * R ^ R := Nat.mul_pow (6 * q) R R
      exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Repeat-Sequence Counting Lemma (`card_repeat_seqs_le`):**
Among all sequences `v : Fin N → Fin s`, the number of sequences where every index `i ∈ I` repeats
some earlier value `v j` (`j < i`) is at most `N ^ I.card * s ^ (N - I.card)`. -/
theorem card_repeat_seqs_le (N s : Nat) :
    ∀ (n' : Nat) (_hn' : n' ≤ N) (I : Finset (Fin n')),
      ((Finset.univ : Finset (Fin n' → Fin s)).filter
        (fun v => ∀ i ∈ I, ∃ j : Fin n', j < i ∧ v j = v i)).card ≤
      N ^ I.card * s ^ (n' - I.card) := by
  classical
  intro n'
  induction n' with
  | zero =>
      intro _ I
      have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
      subst hI
      simp
  | succ k ih =>
      intro hkN I
      let I' : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.castSucc ∈ I)
      let last : Fin (k + 1) := Fin.last k
      let S_prev : Finset (Fin k → Fin s) :=
        Finset.univ.filter (fun v => ∀ i ∈ I', ∃ j : Fin k, j < i ∧ v j = v i)
      let S_cur : Finset (Fin (k + 1) → Fin s) :=
        Finset.univ.filter (fun v => ∀ i ∈ I, ∃ j : Fin (k + 1), j < i ∧ v j = v i)
      have hIH := ih (by omega) I'
      let split : (Fin (k + 1) → Fin s) → (Fin k → Fin s) × Fin s :=
        fun v => (fun i => v i.castSucc, v last)
      have hsplit_inj : Function.Injective split := by
        intro u v hEq
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact congrArg Prod.snd hEq
        · intro j
          exact congrFun (congrArg Prod.fst hEq) j
      have hcard_eq : S_cur.card = (S_cur.image split).card :=
        (Finset.card_image_of_injective S_cur hsplit_inj).symm
      by_cases hlast : last ∈ I
      · -- `last ∈ I`: `I.card = I'.card + 1`, and `v last` must lie in `Finset.image v_prev univ`.
        have hIcard : I.card = I'.card + 1 := by
          have hEqI : I = insert last (I'.image Fin.castSucc) := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [last, hlast]
            · intro j
              simp only [Finset.mem_insert, Finset.mem_image, I', Finset.mem_filter,
                Finset.mem_univ, true_and]
              have hne : j.castSucc ≠ last := Fin.castSucc_ne_last j
              constructor
              · intro hj
                exact Or.inr ⟨j, hj, rfl⟩
              · rintro (h | ⟨j', hj', hEqj⟩)
                · exact absurd h hne
                · rw [← hEqj]; exact hj'
          have hnotmem : last ∉ I'.image Fin.castSucc := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨j, _, hEq⟩
            exact Fin.castSucc_ne_last j hEq
          rw [hEqI, Finset.card_insert_of_notMem hnotmem,
            Finset.card_image_of_injective _ (Fin.castSucc_injective k)]
        have hsub : S_cur.image split ⊆
            S_prev.biUnion (fun u => (Finset.univ.image u).image (fun y => (u, y))) := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
          have hvP := (Finset.mem_filter.mp hv).2
          refine Finset.mem_biUnion.mpr ⟨fun i => v i.castSucc, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro i hi
            have hiI : i.castSucc ∈ I := (Finset.mem_filter.mp hi).2
            rcases hvP i.castSucc hiI with ⟨j, hjlt, hvj⟩
            have hj_lt_k : j.1 < k := lt_trans hjlt i.2
            exact ⟨⟨j.1, hj_lt_k⟩, hjlt, hvj⟩
          · rcases hvP last hlast with ⟨j, hjlt, hvj⟩
            have hj_lt_k : j.1 < k := hjlt
            refine Finset.mem_image.mpr ⟨v last, ?_, rfl⟩
            exact Finset.mem_image.mpr ⟨⟨j.1, hj_lt_k⟩, Finset.mem_univ _, hvj⟩
        have hle_sum : S_cur.card ≤ S_prev.card * N := by
          rw [hcard_eq]
          calc
            (S_cur.image split).card
              ≤ (S_prev.biUnion (fun u => (Finset.univ.image u).image (fun y => (u, y)))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ u ∈ S_prev, ((Finset.univ.image u).image (fun y => (u, y))).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ S_prev, N := by
                refine Finset.sum_le_sum ?_
                intro u _
                calc
                  ((Finset.univ.image u).image (fun y => (u, y))).card
                    ≤ (Finset.univ.image u).card := Finset.card_image_le
                  _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
                  _ = k := by simp
                  _ ≤ N := by omega
            _ = S_prev.card * N := by simp
        have hsub_eq : k + 1 - I.card = k - I'.card := by omega
        rw [hsub_eq, hIcard]
        calc
          S_cur.card ≤ S_prev.card * N := hle_sum
          _ ≤ (N ^ I'.card * s ^ (k - I'.card)) * N := Nat.mul_le_mul_right N hIH
          _ = N ^ (I'.card + 1) * s ^ (k - I'.card) := by rw [Nat.pow_succ]; ring
      · -- `last ∉ I`: `I.card = I'.card`, and `v last` is unconstrained (`≤ s` choices).
        have hIcard : I.card = I'.card := by
          have hEqI : I = I'.image Fin.castSucc := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · constructor
              · intro h; exact absurd h hlast
              · intro hm
                rcases Finset.mem_image.mp hm with ⟨j, _, hEq⟩
                exact absurd hEq (Fin.castSucc_ne_last j)
            · intro j
              simp only [Finset.mem_image, I', Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hj; exact ⟨j, hj, rfl⟩
              · rintro ⟨j', hj', hEq⟩; rw [← hEq]; exact hj'
          rw [hEqI, Finset.card_image_of_injective _ (Fin.castSucc_injective k)]
        have hsub : S_cur.image split ⊆ S_prev ×ˢ (Finset.univ : Finset (Fin s)) := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
          have hvP := (Finset.mem_filter.mp hv).2
          refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro i hi
          have hiI : i.castSucc ∈ I := (Finset.mem_filter.mp hi).2
          rcases hvP i.castSucc hiI with ⟨j, hjlt, hvj⟩
          have hj_lt_k : j.1 < k := lt_trans hjlt i.2
          exact ⟨⟨j.1, hj_lt_k⟩, hjlt, hvj⟩
        have hI'le : I'.card ≤ k := by
          calc
            I'.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = k := by simp
        have hsub_eq : k + 1 - I.card = (k - I'.card) + 1 := by omega
        rw [hsub_eq, hIcard]
        calc
          S_cur.card = (S_cur.image split).card := hcard_eq
          _ ≤ (S_prev ×ˢ (Finset.univ : Finset (Fin s))).card := Finset.card_le_card hsub
          _ = S_prev.card * s := by simp
          _ ≤ (N ^ I'.card * s ^ (k - I'.card)) * s := Nat.mul_le_mul_right s hIH
          _ = N ^ I'.card * s ^ ((k - I'.card) + 1) := by rw [Nat.pow_succ]; ring

/-- For a fixed left subset `A` of size `k` (`1 ≤ k ≤ 2 * n`) and parameters `d = 2 * q * L`,
`s = 96 * n * q ^ 2 * L`, at most `1 / 4 ^ (k * L)` fraction of all `BipartiteGraph m s d` graphs
fail `(1 - 1 / (2 * q))`-expansion on `A`. -/
theorem card_bad_graphs_for_set {m n q L k : Nat}
    (_hn : 1 ≤ n) (hq : 1 ≤ q) (_hL : 1 ≤ L) (_hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n)
    (A : Finset (Fin m)) (hAcard : A.card = k) :
    let d := 2 * q * L
    let s := 96 * n * q ^ 2 * L
    4 ^ (k * L) *
      ((Finset.univ : Finset (BipartiteGraph m s d)).filter
        (fun G => (nbrs G A).card < (2 * q - 1) * (k * L))).card ≤
      s ^ (m * d) := by
  classical
  intro d s
  let N := k * d
  let r := k * L
  have hN_eq : N = 2 * q * r := by
    show k * (2 * q * L) = 2 * q * (k * L); ring
  -- Order the `N = k * d` edge slots of `A × Fin d`.
  have hcard_prod : Fintype.card ({ x : Fin m // x ∈ A } × Fin d) = N := by
    simp [Fintype.card_prod, Fintype.card_coe, hAcard, N]
  let eA : Fin N ≃ { x : Fin m // x ∈ A } × Fin d :=
    (Fintype.equivFinOfCardEq hcard_prod).symm
  -- Split `BipartiteGraph m s d` into slots on `A` (`Fin N → Fin s`) and outside `A`.
  let outsideType := { x : Fin m // x ∉ A } → Fin d → Fin s
  let splitG : BipartiteGraph m s d ≃ (Fin N → Fin s) × outsideType :=
    { toFun := fun G => (fun i => G (eA i).1.val (eA i).2, fun x i => G x.val i)
      invFun := fun p x i =>
        if hx : x ∈ A then p.1 (eA.symm (⟨x, hx⟩, i)) else p.2 ⟨x, hx⟩ i
      left_inv := fun G => by
        funext x i
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx]
      right_inv := fun p => by
        rcases p with ⟨v, w⟩
        apply Prod.ext
        · funext i
          have hmem : (eA i).1.val ∈ A := (eA i).1.property
          simp [hmem]
        · funext x i
          have hnot : x.val ∉ A := x.property
          simp [hnot] }
  have hcard_out : Fintype.card outsideType = s ^ ((m - k) * d) := by
    have hcomp_card : Fintype.card { x : Fin m // x ∉ A } = m - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hAcard]
    simp only [outsideType, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, hcomp_card, ← Nat.pow_mul, mul_comm d (m - k)]
  -- For any `v : Fin N → Fin s`, relate `|image v|` to the number of repeat indices.
  let repeats : (Fin N → Fin s) → Finset (Fin N) :=
    fun v => Finset.univ.filter (fun i : Fin N => ∃ j : Fin N, j < i ∧ v j = v i)
  have hrep_add_img : ∀ v : Fin N → Fin s,
      (repeats v).card + (Finset.univ.image v).card = N := by
    intro v
    let nonrep : Finset (Fin N) :=
      Finset.univ.filter (fun i : Fin N => ¬ ∃ j : Fin N, j < i ∧ v j = v i)
    have hsum : (repeats v).card + nonrep.card = N := by
      simpa [repeats, nonrep] using card_filter_add_not (Finset.univ : Finset (Fin N))
        (fun i : Fin N => ∃ j : Fin N, j < i ∧ v j = v i)
    have himg_eq : nonrep.image v = Finset.univ.image v := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact Finset.mem_image_of_mem v (Finset.mem_univ i)
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨i0, _, rfl⟩
        let fiber := Finset.univ.filter (fun i : Fin N => v i = v i0)
        have hfib_ne : fiber.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, rfl⟩⟩
        let imin := fiber.min' hfib_ne
        have himin_mem : imin ∈ fiber := Finset.min'_mem fiber hfib_ne
        have hval : v imin = v i0 := (Finset.mem_filter.mp himin_mem).2
        refine Finset.mem_image.mpr ⟨imin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hval⟩
        rintro ⟨j, hjlt, hvj⟩
        have hjmem : j ∈ fiber := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj.trans hval⟩
        have hle := Finset.min'_le fiber j hjmem
        exact not_lt_of_ge hle hjlt
    have hinjOn : Set.InjOn v (nonrep : Set (Fin N)) := by
      intro i₁ hi₁ i₂ hi₂ hEq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact False.elim (h2 ⟨i₁, hlt, hEq⟩)
      · rfl
      · exact False.elim (h1 ⟨i₂, hgt, hEq.symm⟩)
    have hcard_nr : nonrep.card = (Finset.univ.image v).card := by
      rw [← himg_eq, Finset.card_image_of_injOn hinjOn]
    omega
  -- If `G` is bad on `A`, then `(repeats (splitG G).1).card ≥ r`, so it contains some `r`-subset `I`.
  have hnbrs_eq : ∀ G : BipartiteGraph m s d,
      nbrs G A = Finset.univ.image (splitG G).1 := by
    intro G
    ext y
    simp only [nbrs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, i, rfl⟩
      refine ⟨eA.symm (⟨x, hx⟩, i), ?_⟩
      simp [splitG]
    · rintro ⟨idx, rfl⟩
      exact ⟨(eA idx).1.val, (eA idx).1.property, (eA idx).2, rfl⟩
  let badV : Finset (Fin N → Fin s) :=
    Finset.univ.filter (fun v => (Finset.univ.image v).card < (2 * q - 1) * r)
  have hbadG_card :
      ((Finset.univ : Finset (BipartiteGraph m s d)).filter
        (fun G => (nbrs G A).card < (2 * q - 1) * r)).card =
      badV.card * Fintype.card outsideType := by
    let badG := (Finset.univ : Finset (BipartiteGraph m s d)).filter
      (fun G => (nbrs G A).card < (2 * q - 1) * r)
    have himgG : badG.image splitG = badV ×ˢ (Finset.univ : Finset outsideType) := by
      ext p
      rcases p with ⟨v, w⟩
      simp only [badG, badV, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true]
      constructor
      · rintro ⟨G, hGbad, hEq⟩
        have h1 : (splitG G).1 = v := congrArg Prod.fst hEq
        rw [hnbrs_eq, h1] at hGbad
        exact hGbad
      · intro hv
        refine ⟨splitG.symm (v, w), ?_, splitG.apply_symm_apply (v, w)⟩
        rw [hnbrs_eq, splitG.apply_symm_apply]
        exact hv
    rw [← Finset.card_image_of_injective badG splitG.injective, himgG, Finset.card_product,
      Finset.card_univ]
  have hbadV_sub : badV ⊆
      (Finset.powersetCard r (Finset.univ : Finset (Fin N))).biUnion
        (fun I => Finset.univ.filter (fun v : Fin N → Fin s =>
          ∀ i ∈ I, ∃ j : Fin N, j < i ∧ v j = v i)) := by
    intro v hv
    have hlt := (Finset.mem_filter.mp hv).2
    have hrep := hrep_add_img v
    have hge_r : r ≤ (repeats v).card := by
      have hq2 : (2 * q - 1) * r + r = 2 * q * r := by
        have h2q : 1 ≤ 2 * q := by omega
        calc
          (2 * q - 1) * r + r = (2 * q - 1 + 1) * r := by ring
          _ = 2 * q * r := by rw [Nat.sub_add_cancel h2q]
      omega
    rcases Finset.exists_subset_card_eq hge_r with ⟨I, hIsub, hIcard⟩
    refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    intro i hi
    exact (Finset.mem_filter.mp (hIsub hi)).2
  have hbadV_bound : badV.card ≤ Nat.choose N r * (N ^ r * s ^ (N - r)) := by
    calc
      badV.card
        ≤ ((Finset.powersetCard r (Finset.univ : Finset (Fin N))).biUnion
            (fun I => Finset.univ.filter (fun v : Fin N → Fin s =>
              ∀ i ∈ I, ∃ j : Fin N, j < i ∧ v j = v i))).card :=
          Finset.card_le_card hbadV_sub
      _ ≤ ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin N)),
            (Finset.univ.filter (fun v : Fin N → Fin s =>
              ∀ i ∈ I, ∃ j : Fin N, j < i ∧ v j = v i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin N)),
            (N ^ r * s ^ (N - r)) := by
          refine Finset.sum_le_sum ?_
          intro I hI
          have hIcard := (Finset.mem_powersetCard.mp hI).2
          have h := card_repeat_seqs_le N s N le_rfl I
          rwa [hIcard] at h
      _ = (Finset.powersetCard r (Finset.univ : Finset (Fin N))).card * (N ^ r * s ^ (N - r)) := by
          simp
      _ = Nat.choose N r * (N ^ r * s ^ (N - r)) := by
          rw [Finset.card_powersetCard, Finset.card_fin]
  -- Algebraic cleanup: `4 ^ r * C(N, r) * N ^ r ≤ s ^ r`.
  have h4CN : 4 ^ r * (Nat.choose N r * N ^ r) ≤ s ^ r := by
    have hch : Nat.choose N r ≤ (6 * q) ^ r := by
      rw [hN_eq]; exact choose_two_mul_le_six_pow q r
    have hbase : 4 * (6 * q) * N ≤ s := by
      have hk_le : k ≤ 2 * n := hk2
      calc
        4 * (6 * q) * N = 4 * (6 * q) * (k * (2 * q * L)) := rfl
        _ = 48 * k * q ^ 2 * L := by ring
        _ ≤ 48 * (2 * n) * q ^ 2 * L := by
            have := Nat.mul_le_mul_left 48 hk_le
            have := Nat.mul_le_mul_right (q ^ 2) this
            exact Nat.mul_le_mul_right L this
        _ = 96 * n * q ^ 2 * L := by ring
    calc
      4 ^ r * (Nat.choose N r * N ^ r)
        ≤ 4 ^ r * ((6 * q) ^ r * N ^ r) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch)
      _ = (4 ^ r * (6 * q) ^ r) * N ^ r := by rw [← mul_assoc]
      _ = (4 * (6 * q)) ^ r * N ^ r := by rw [← Nat.mul_pow]
      _ = (4 * (6 * q) * N) ^ r := by rw [← Nat.mul_pow]
      _ ≤ s ^ r := Nat.pow_le_pow_left hbase r
  have hkm : k ≤ m := by
    rw [← hAcard]
    calc
      A.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  have hrN : r ≤ N := by
    rw [hN_eq]
    have h1 : 1 ≤ 2 * q := by omega
    calc
      r = 1 * r := (one_mul r).symm
      _ ≤ (2 * q) * r := Nat.mul_le_mul_right r h1
  have hexp_sum : r + (N - r) + (m - k) * d = m * d := by
    have h1 : r + (N - r) = N := Nat.add_sub_of_le hrN
    have h2 : k * d + (m - k) * d = m * d := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hkm]
    omega
  rw [hbadG_card, hcard_out]
  calc
    4 ^ r * (badV.card * s ^ ((m - k) * d))
      ≤ 4 ^ r * ((Nat.choose N r * (N ^ r * s ^ (N - r))) * s ^ ((m - k) * d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbadV_bound)
    _ = (4 ^ r * (Nat.choose N r * N ^ r)) * s ^ (N - r) * s ^ ((m - k) * d) := by ring
    _ ≤ s ^ r * s ^ (N - r) * s ^ ((m - k) * d) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4CN)
    _ = s ^ (r + (N - r) + (m - k) * d) := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ = s ^ (m * d) := by rw [hexp_sum]

/-- **Unconditional Probabilistic Existence of a `(2n, 1 / (2q))`-Vertex Expander
(`exists_bmrs_vertex_expander`):**
For every `m ≥ 2`, `n ≥ 1`, and `q ≥ 1`, there exists a bipartite graph `G : BipartiteGraph m s d`
with `d = 2 * q * (Nat.log 2 m + 2)` and `s = 96 * n * q ^ 2 * (Nat.log 2 m + 2)` that is a
`(2 * n, 1 / (2 * q))`-vertex expander. -/
theorem exists_bmrs_vertex_expander {m n q : Nat} (hm : 2 ≤ m) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    let L := Nat.log 2 m + 2
    let d := 2 * q * L
    let s := 96 * n * q ^ 2 * L
    ∃ G : BipartiteGraph m s d, IsVertexExpander G (2 * n) (1 / (2 * (q : ℚ))) := by
  classical
  intro L d s
  have hL : 1 ≤ L := by omega
  have hs_pos : 0 < s := by
    have : 1 ≤ 96 * n * q ^ 2 * L := by
      have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
      have h2 : 1 ≤ 96 * n := by omega
      have h3 : 1 ≤ 96 * n * q ^ 2 := Nat.mul_le_mul h2 h1
      exact Nat.mul_le_mul h3 hL
    omega
  have h4L : 4 * m ≤ 4 ^ L := by
    have hlog : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    have h2L : 2 * m < 2 ^ L := by
      have : 2 ^ L = 2 * 2 ^ (Nat.log 2 m + 1) := by
        show 2 ^ (Nat.log 2 m + 2) = 2 * 2 ^ (Nat.log 2 m + 1)
        rw [Nat.pow_succ]; ring
      omega
    have hsq : 4 * m * m < 4 ^ L := by
      have h4eq : 4 ^ L = 2 ^ L * 2 ^ L := by
        rw [← Nat.mul_pow]
      rw [h4eq]
      have : (2 * m) * (2 * m) < 2 ^ L * 2 ^ L := Nat.mul_lt_mul'' h2L h2L
      linarith
    have h4m : 4 * m ≤ 4 * m * m := by
      have : 4 * m * 1 ≤ 4 * m * m := Nat.mul_le_mul_left (4 * m) (by omega)
      simpa using this
    omega
  let sets : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Finset (Fin m))).filter (fun A => 1 ≤ A.card ∧ A.card ≤ 2 * n)
  let badAll : Finset (BipartiteGraph m s d) :=
    sets.biUnion (fun A =>
      (Finset.univ : Finset (BipartiteGraph m s d)).filter
        (fun G => (nbrs G A).card < (2 * q - 1) * (A.card * L)))
  have htotal_card : (Finset.univ : Finset (BipartiteGraph m s d)).card = s ^ (m * d) := by
    simp [Finset.card_univ, Fintype.card_pi, ← Nat.pow_mul, mul_comm d m]
  -- Bound `badAll.card` strictly below `s ^ (m * d)` in `ℚ`.
  have hbad_lt : (badAll.card : ℚ) < (s ^ (m * d) : ℚ) := by
    have hΩpos : (0 : ℚ) < (s ^ (m * d) : ℚ) := by positivity
    have hstep1 : (badAll.card : ℚ) ≤
        ∑ A ∈ sets,
          (((Finset.univ : Finset (BipartiteGraph m s d)).filter
            (fun G => (nbrs G A).card < (2 * q - 1) * (A.card * L))).card : ℚ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := sets))
    have hperA : ∀ A ∈ sets,
        (((Finset.univ : Finset (BipartiteGraph m s d)).filter
          (fun G => (nbrs G A).card < (2 * q - 1) * (A.card * L))).card : ℚ) ≤
        (s ^ (m * d) : ℚ) / (4 ^ (A.card * L) : ℚ) := by
      intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hk1, hk2⟩
      have hnat := card_bad_graphs_for_set hn hq hL hk1 hk2 A rfl
      have hqnat : (4 ^ (A.card * L) : ℚ) *
          (((Finset.univ : Finset (BipartiteGraph m s d)).filter
            (fun G => (nbrs G A).card < (2 * q - 1) * (A.card * L))).card : ℚ) ≤
          (s ^ (m * d) : ℚ) := by
        exact_mod_cast hnat
      have h4pos : (0 : ℚ) < (4 ^ (A.card * L) : ℚ) := by positivity
      exact (le_div_iff₀' h4pos).mpr hqnat
    have hsets_eq : sets =
        (Finset.Icc 1 (2 * n)).biUnion
          (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin m))) := by
      ext A
      simp only [sets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨A.card, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    have hsum_by_k :
        ∑ A ∈ sets, (s ^ (m * d) : ℚ) / (4 ^ (A.card * L) : ℚ) =
        ∑ k ∈ Finset.Icc 1 (2 * n),
          (Nat.choose m k : ℚ) * ((s ^ (m * d) : ℚ) / (4 ^ (k * L) : ℚ)) := by
      rw [hsets_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl ?_
        intro k _
        calc
          ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
              (s ^ (m * d) : ℚ) / (4 ^ (A.card * L) : ℚ)
            = ∑ _A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
                (s ^ (m * d) : ℚ) / (4 ^ (k * L) : ℚ) := by
              refine Finset.sum_congr rfl ?_
              intro A hA
              rw [(Finset.mem_powersetCard.mp hA).2]
          _ = ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).card : ℚ) *
                ((s ^ (m * d) : ℚ) / (4 ^ (k * L) : ℚ)) := by simp
          _ = (Nat.choose m k : ℚ) * ((s ^ (m * d) : ℚ) / (4 ^ (k * L) : ℚ)) := by
              rw [Finset.card_powersetCard, Finset.card_fin]
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        exact hne ((Finset.mem_powersetCard.mp hA1).2.symm.trans (Finset.mem_powersetCard.mp hA2).2)
    have hchoose_le_pow : ∀ k : Nat, Nat.choose m k ≤ m ^ k := by
      intro k
      have h1 : Nat.choose m k * k.factorial ≤ m ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        induction k with
        | zero => simp
        | succ r ih =>
            rw [Nat.descFactorial_succ, Nat.pow_succ]
            calc
              (m - r) * m.descFactorial r ≤ m * m ^ r := Nat.mul_le_mul (Nat.sub_le m r) ih
              _ = m ^ r * m := mul_comm _ _
      exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)) h1
    have hterm_k : ∀ k ∈ Finset.Icc 1 (2 * n),
        (Nat.choose m k : ℚ) * ((s ^ (m * d) : ℚ) / (4 ^ (k * L) : ℚ)) ≤
        (s ^ (m * d) : ℚ) * ((1 : ℚ) / (4 ^ k : ℚ)) := by
      intro k _
      have hchq : (Nat.choose m k : ℚ) ≤ (m ^ k : ℚ) := by exact_mod_cast hchoose_le_pow k
      have h4L_pow : (4 ^ k : ℚ) * (m ^ k : ℚ) ≤ (4 ^ (k * L) : ℚ) := by
        have hnat : 4 ^ k * m ^ k ≤ 4 ^ (k * L) := by
          rw [← Nat.mul_pow, Nat.pow_mul']
          exact Nat.pow_le_pow_left h4L k
        exact_mod_cast hnat
      have h4kpos : (0 : ℚ) < (4 ^ k : ℚ) := by positivity
      have h4kLpos : (0 : ℚ) < (4 ^ (k * L) : ℚ) := by positivity
      have hfrac : (m ^ k : ℚ) / (4 ^ (k * L) : ℚ) ≤ (1 : ℚ) / (4 ^ k : ℚ) := by
        rw [div_le_div_iff₀ h4kLpos h4kpos]
        linarith
      calc
        (Nat.choose m k : ℚ) * ((s ^ (m * d) : ℚ) / (4 ^ (k * L) : ℚ))
          ≤ (m ^ k : ℚ) * ((s ^ (m * d) : ℚ) / (4 ^ (k * L) : ℚ)) :=
            mul_le_mul_of_nonneg_right hchq (by positivity)
        _ = (s ^ (m * d) : ℚ) * ((m ^ k : ℚ) / (4 ^ (k * L) : ℚ)) := by ring
        _ ≤ (s ^ (m * d) : ℚ) * ((1 : ℚ) / (4 ^ k : ℚ)) :=
            mul_le_mul_of_nonneg_left hfrac (le_of_lt hΩpos)
    have hgeom4 : ∀ t : Nat, ∑ k ∈ Finset.Icc 1 t, ((1 : ℚ) / (4 ^ k : ℚ)) < 1 := by
      intro t
      have hlt : ∑ k ∈ Finset.Icc 1 t, ((1 : ℚ) / (4 ^ k : ℚ)) ≤ 1 / 2 - 1 / (2 * (4 ^ t : ℚ)) := by
        induction t with
        | zero =>
            simp only [Nat.not_lt_zero, Finset.Icc_eq_empty, Finset.sum_empty, pow_zero, mul_one]
            norm_num
        | succ r ih =>
            have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
            rw [hIcc, Finset.sum_insert hnot]
            have hpow : (4 ^ (r + 1) : ℚ) = 4 * (4 ^ r : ℚ) := by rw [pow_succ]; ring
            have hpos : (0 : ℚ) < (4 ^ r : ℚ) := by positivity
            have hdiff : (1 : ℚ) / (4 ^ (r + 1) : ℚ) ≤
                1 / (2 * (4 ^ r : ℚ)) - 1 / (2 * (4 ^ (r + 1) : ℚ)) := by
              rw [hpow]
              field_simp
              linarith
            linarith
      have hpos : (0 : ℚ) < 1 / (2 * (4 ^ t : ℚ)) := by positivity
      linarith
    calc
      (badAll.card : ℚ)
        ≤ ∑ A ∈ sets, _ := hstep1
      _ ≤ ∑ A ∈ sets, (s ^ (m * d) : ℚ) / (4 ^ (A.card * L) : ℚ) := Finset.sum_le_sum hperA
      _ = ∑ k ∈ Finset.Icc 1 (2 * n),
            (Nat.choose m k : ℚ) * ((s ^ (m * d) : ℚ) / (4 ^ (k * L) : ℚ)) := hsum_by_k
      _ ≤ ∑ k ∈ Finset.Icc 1 (2 * n), (s ^ (m * d) : ℚ) * ((1 : ℚ) / (4 ^ k : ℚ)) :=
          Finset.sum_le_sum hterm_k
      _ = (s ^ (m * d) : ℚ) * ∑ k ∈ Finset.Icc 1 (2 * n), ((1 : ℚ) / (4 ^ k : ℚ)) := by
          rw [← Finset.mul_sum]
      _ < (s ^ (m * d) : ℚ) * 1 := mul_lt_mul_of_pos_left (hgeom4 (2 * n)) hΩpos
      _ = (s ^ (m * d) : ℚ) := mul_one _
  have hbad_lt_nat : badAll.card < (Finset.univ : Finset (BipartiteGraph m s d)).card := by
    rw [htotal_card]
    exact_mod_cast hbad_lt
  rcases Finset.exists_mem_notMem_of_card_lt_card hbad_lt_nat with ⟨G, _, hGgood⟩
  refine ⟨G, ?_⟩
  intro A hAle
  by_cases hA0 : A.card = 0
  · simp [hA0]
  · have hAmem : A ∈ sets := Finset.mem_filter.mpr ⟨Finset.mem_univ A, ⟨by omega, hAle⟩⟩
    have hnotbad : ¬ ((nbrs G A).card < (2 * q - 1) * (A.card * L)) := by
      intro hlt
      apply hGgood
      exact Finset.mem_biUnion.mpr ⟨A, hAmem, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hlt⟩⟩
    have hge : (2 * q - 1) * (A.card * L) ≤ (nbrs G A).card := Nat.le_of_not_lt hnotbad
    have hgeq : ((2 * q - 1 : Nat) : ℚ) * ((A.card : ℚ) * (L : ℚ)) ≤ ((nbrs G A).card : ℚ) := by
      exact_mod_cast hge
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2q_sub : ((2 * q - 1 : Nat) : ℚ) = 2 * (q : ℚ) - 1 := by
      have : 1 ≤ 2 * q := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hd_cast : (d : ℚ) = 2 * (q : ℚ) * (L : ℚ) := by
      show ((2 * q * L : Nat) : ℚ) = _; push_cast; ring
    rw [h2q_sub] at hgeq
    rw [hd_cast]
    have hEq : (1 - 1 / (2 * (q : ℚ))) * (2 * (q : ℚ) * (L : ℚ)) * (A.card : ℚ) =
        (2 * (q : ℚ) - 1) * ((A.card : ℚ) * (L : ℚ)) := by
      field_simp
    linarith

/-- **BMRS (2002) Existential `O((n / ε²) log m)` Randomized `1`-Bitprobe Upper Bound
(`bmrs02_existential_rand_1probe_ub`):**
For every `m ≥ 2`, `n ≥ 1`, and `q ≥ 1` (`ε = 1 / q`), there exists a randomized `1`-bitprobe
static membership scheme using `s = 96 * n * q ^ 2 * (Nat.log 2 m + 2)` bits with two-sided error
at most `1 / q`. -/
theorem bmrs02_existential_rand_1probe_ub {m n q : Nat}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ∃ R : RandBitprobeScheme m n (96 * n * q ^ 2 * (Nat.log 2 m + 2)) 1,
      R.HasTwoSidedError (1 / (q : ℚ)) := by
  rcases exists_bmrs_vertex_expander hm hn hq with ⟨G, hexp⟩
  have hd : 0 < 2 * q * (Nat.log 2 m + 2) := by
    have h1 : 1 ≤ 2 * q := by omega
    have h2 : 1 ≤ Nat.log 2 m + 2 := by omega
    have := Nat.mul_le_mul h1 h2
    omega
  have hα : (0 : ℚ) < 1 / (2 * (q : ℚ)) := by positivity
  rcases expander_to_twoSided_rand1Probe G hn hd hα hexp with ⟨R, herr⟩
  have h2α : 2 * (1 / (2 * (q : ℚ))) = 1 / (q : ℚ) := by
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [h2α] at herr
  exact ⟨R, herr⟩

end ProbabilisticExpanderExistence

/-! ## Section 4: Explicit Computable Polynomial-Hash `1`-Bitprobe Scheme (`O((n² / ε²) log² m)`) -/

section ExplicitPolyHashScheme

/-- Base-`p` `j`-th digit of a natural number `x`, cast into `ZMod p`. -/
def basePDigit (p j x : Nat) : ZMod p :=
  ((x / p ^ j) % p : Nat)

/-- Degree-`< k` polynomial over `ZMod p` whose coefficients are the first `k` base-`p` digits of
`x`. -/
noncomputable def polyOfNat (p k x : Nat) : Polynomial (ZMod p) :=
  ∑ j : Fin k, Polynomial.C (basePDigit p j.1 x) * Polynomial.X ^ j.1

/-- Direct computable evaluation of `polyOfNat p k x` at `α : ZMod p`. -/
def polyEvalNat (p k x : Nat) (α : ZMod p) : ZMod p :=
  ∑ j : Fin k, basePDigit p j.1 x * α ^ j.1

/-- `polyOfNat` evaluates identically to `polyEvalNat`. -/
theorem polyOfNat_eval_eq (p k x : Nat) (α : ZMod p) :
    (polyOfNat p k x).eval α = polyEvalNat p k x α := by
  unfold polyOfNat polyEvalNat
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Every coefficient `coeff (polyOfNat p k x) j` for `j < k` equals `basePDigit p j x`. -/
theorem polyOfNat_coeff (p k x j : Nat) (hj : j < k) :
    (polyOfNat p k x).coeff j = basePDigit p j x := by
  unfold polyOfNat
  rw [Polynomial.finsetSum_coeff]
  have hsum :
      ∑ i : Fin k, (Polynomial.C (basePDigit p i.1 x) * Polynomial.X ^ i.1).coeff j =
      ∑ i : Fin k, if i.1 = j then basePDigit p i.1 x else 0 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hij : j = i.1
    · subst hij; simp
    · have hne : i.1 ≠ j := Ne.symm hij
      simp [hij, hne]
  rw [hsum, Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro i _ hne
    have hval : i.1 ≠ j := fun h => hne (Fin.ext h)
    simp [hval]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Degree bound: `(polyOfNat p k x).natDegree < k` whenever `1 ≤ k` (in fact `≤ k - 1`). -/
theorem polyOfNat_natDegree_le (p k x : Nat) :
    (polyOfNat p k x).natDegree ≤ k - 1 := by
  unfold polyOfNat
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le ?_
  intro j _
  calc
    (Polynomial.C (basePDigit p j.1 x) * Polynomial.X ^ j.1).natDegree
      ≤ (Polynomial.C (basePDigit p j.1 x)).natDegree + (Polynomial.X ^ j.1).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + j.1 := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le j.1) 0
    _ ≤ k - 1 := by omega

private theorem eq_of_basePDigits_eq {p : Nat} (hp : 0 < p) :
    ∀ {k x y : Nat}, x < p ^ k → y < p ^ k →
      (∀ j < k, (x / p ^ j) % p = (y / p ^ j) % p) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | k + 1, x, y, hx, hy, hdig => by
      have h0 : x % p = y % p := by
        have := hdig 0 (Nat.zero_lt_succ k)
        simpa using this
      have hdiv_x : x / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul hp]
        rwa [Nat.pow_succ] at hx
      have hdiv_y : y / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul hp]
        rwa [Nat.pow_succ] at hy
      have hdig_div : ∀ j < k, ((x / p) / p ^ j) % p = ((y / p) / p ^ j) % p := by
        intro j hj
        have h := hdig (j + 1) (Nat.succ_lt_succ hj)
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        exact h
      have hdiv_eq : x / p = y / p := eq_of_basePDigits_eq hp hdiv_x hdiv_y hdig_div
      have hx_rec := Nat.div_add_mod x p
      have hy_rec := Nat.div_add_mod y p
      rw [← hx_rec, ← hy_rec, hdiv_eq, h0]

/-- Distinct integers `x ≠ y < p ^ k` produce distinct polynomials `polyOfNat p k x ≠ polyOfNat p k y`
over `ZMod p` (for `0 < p`). -/
theorem polyOfNat_ne_of_ne {p k x y : Nat} (hp : 0 < p) (hx : x < p ^ k) (hy : y < p ^ k)
    (hne : x ≠ y) : polyOfNat p k x ≠ polyOfNat p k y := by
  intro hEq
  apply hne
  refine eq_of_basePDigits_eq hp hx hy ?_
  intro j hj
  have hc : basePDigit p j x = basePDigit p j y := by
    rw [← polyOfNat_coeff p k x j hj, ← polyOfNat_coeff p k y j hj, hEq]
  have h1 : (x / p ^ j) % p < p := Nat.mod_lt _ hp
  have h2 : (y / p ^ j) % p < p := Nat.mod_lt _ hp
  have hval := congrArg ZMod.val hc
  have : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  simp only [basePDigit, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
  exact hval

/-- **Root-Counting Collision Bound (`card_poly_collisions_le`):**
For any prime `p` (`Fact p.Prime`) and distinct `x ≠ y < p ^ k`, the polynomials `polyEvalNat p k x`
and `polyEvalNat p k y` agree on at most `k - 1` points `α ∈ ZMod p`. -/
theorem card_poly_collisions_le {p k x y : Nat} [Fact p.Prime]
    (hx : x < p ^ k) (hy : y < p ^ k) (hne : x ≠ y) :
    (Finset.univ.filter (fun α : ZMod p => polyEvalNat p k x α = polyEvalNat p k y α)).card ≤
      k - 1 := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : Polynomial (ZMod p) := polyOfNat p k x - polyOfNat p k y
  have hf_ne : f ≠ 0 := sub_ne_zero.mpr (polyOfNat_ne_of_ne hp hx hy hne)
  have hf_deg : f.natDegree ≤ k - 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (polyOfNat_natDegree_le p k x) (polyOfNat_natDegree_le p k y))
  have hsub :
      Finset.univ.filter (fun α : ZMod p => polyEvalNat p k x α = polyEvalNat p k y α) ⊆
      f.roots.toFinset := by
    intro α hα
    have hEq := (Finset.mem_filter.mp hα).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, polyOfNat_eval_eq, hEq, sub_self]
  calc
    (Finset.univ.filter (fun α : ZMod p => polyEvalNat p k x α = polyEvalNat p k y α)).card
      ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ k - 1 := hf_deg

/-- Explicit, 100% computable bipartite polynomial-evaluation graph `x ↦ (α, P_x(α))` with
left-degree `p` and right side `p * p` (`Fin (p * p)`). -/
def polyHashGraph (m p k : Nat) (hp : 0 < p) : BipartiteGraph m (p * p) p :=
  letI : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  fun x i =>
    let val := (polyEvalNat p k x.1 (i.1 : ZMod p)).val
    ⟨i.1 * p + val, by
      have hv : val < p := ZMod.val_lt _
      have hi : i.1 + 1 ≤ p := i.2
      calc
        i.1 * p + val < i.1 * p + p := Nat.add_lt_add_left hv _
        _ = (i.1 + 1) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right p hi⟩

/-- Explicit, computable polynomial-hash randomized `1`-bitprobe scheme (`s = p * p`, `t = 1`,
zero false negatives). -/
def polyHashScheme (m n p k : Nat) (hp : 0 < p) : RandBitprobeScheme m n (p * p) 1 :=
  bloomExpanderScheme hp (polyHashGraph m p k hp)

/-- **Disperser Guarantee for `polyHashGraph`:**
For any prime `p` (`Fact p.Prime`) with `m ≤ p ^ k`, `polyHashGraph m p k hp` is an
`(n, (n * (k - 1) : ℚ) / (p : ℚ))`-bitprobe disperser. -/
theorem polyHashGraph_isBitprobeDisperser {m n p k : Nat} [Fact p.Prime] (hm : m ≤ p ^ k) :
    IsBitprobeDisperser (polyHashGraph m p k (Fact.out : p.Prime).pos) n
      (((n * (k - 1) : Nat) : ℚ) / (p : ℚ)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  intro S y hy
  -- Every colliding probe `i : Fin p` matches some `x ∈ S.val` at evaluation point `(i : ZMod p)`.
  have hsub :
      Finset.univ.filter (fun i : Fin p =>
        polyHashGraph m p k hp y i ∈ nbrs (polyHashGraph m p k hp) S.val) ⊆
      S.val.biUnion (fun x =>
        Finset.univ.filter (fun i : Fin p =>
          polyEvalNat p k y.1 (i.1 : ZMod p) = polyEvalNat p k x.1 (i.1 : ZMod p))) := by
    intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_biUnion.mp hmem with ⟨x, hxS, himg⟩
    rcases Finset.mem_image.mp himg with ⟨j, _, hEq⟩
    have hvalEq : j.1 * p + (polyEvalNat p k x.1 (j.1 : ZMod p)).val =
        i.1 * p + (polyEvalNat p k y.1 (i.1 : ZMod p)).val :=
      congrArg Fin.val hEq
    have hvx : (polyEvalNat p k x.1 (j.1 : ZMod p)).val < p := ZMod.val_lt _
    have hvy : (polyEvalNat p k y.1 (i.1 : ZMod p)).val < p := ZMod.val_lt _
    have hij_nat : j.1 = i.1 := by
      have hdiv1 : (j.1 * p + (polyEvalNat p k x.1 (j.1 : ZMod p)).val) / p = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hvx, Nat.add_zero]
      have hdiv2 : (i.1 * p + (polyEvalNat p k y.1 (i.1 : ZMod p)).val) / p = i.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hvy, Nat.add_zero]
      rw [← hdiv1, hvalEq, hdiv2]
    have hval_eq : (polyEvalNat p k y.1 (i.1 : ZMod p)).val =
        (polyEvalNat p k x.1 (i.1 : ZMod p)).val := by
      rw [hij_nat] at hvalEq
      omega
    have hzmod_eq : polyEvalNat p k y.1 (i.1 : ZMod p) = polyEvalNat p k x.1 (i.1 : ZMod p) :=
      ZMod.val_injective p hval_eq
    exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzmod_eq⟩⟩
  have hperX : ∀ x ∈ S.val,
      (Finset.univ.filter (fun i : Fin p =>
        polyEvalNat p k y.1 (i.1 : ZMod p) = polyEvalNat p k x.1 (i.1 : ZMod p))).card ≤
      k - 1 := by
    intro x hxS
    have hne : y.1 ≠ x.1 := fun h => hy (by have : y = x := Fin.ext h; rwa [this])
    have hy_lt : y.1 < p ^ k := lt_of_lt_of_le y.2 hm
    have hx_lt : x.1 < p ^ k := lt_of_lt_of_le x.2 hm
    have hcard_zmod := card_poly_collisions_le (p := p) (k := k) hy_lt hx_lt hne
    let castF : Fin p → ZMod p := fun i => (i.1 : ZMod p)
    have hcast_inj : Function.Injective castF := by
      intro i₁ i₂ hEq
      have h1 := congrArg ZMod.val hEq
      simp only [castF, ZMod.val_natCast, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at h1
      exact Fin.ext h1
    have himg_sub :
        (Finset.univ.filter (fun i : Fin p =>
          polyEvalNat p k y.1 (i.1 : ZMod p) = polyEvalNat p k x.1 (i.1 : ZMod p))).image castF ⊆
        Finset.univ.filter (fun α : ZMod p => polyEvalNat p k y.1 α = polyEvalNat p k x.1 α) := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    calc
      (Finset.univ.filter (fun i : Fin p =>
          polyEvalNat p k y.1 (i.1 : ZMod p) = polyEvalNat p k x.1 (i.1 : ZMod p))).card
        = ((Finset.univ.filter (fun i : Fin p =>
            polyEvalNat p k y.1 (i.1 : ZMod p) = polyEvalNat p k x.1 (i.1 : ZMod p))).image
              castF).card := (Finset.card_image_of_injective _ hcast_inj).symm
      _ ≤ (Finset.univ.filter (fun α : ZMod p =>
            polyEvalNat p k y.1 α = polyEvalNat p k x.1 α)).card := Finset.card_le_card himg_sub
      _ ≤ k - 1 := hcard_zmod
  have hnat :
      (Finset.univ.filter (fun i : Fin p =>
        polyHashGraph m p k hp y i ∈ nbrs (polyHashGraph m p k hp) S.val)).card ≤
      n * (k - 1) := by
    calc
      _ ≤ (S.val.biUnion (fun x =>
            Finset.univ.filter (fun i : Fin p =>
              polyEvalNat p k y.1 (i.1 : ZMod p) = polyEvalNat p k x.1 (i.1 : ZMod p)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ S.val,
            (Finset.univ.filter (fun i : Fin p =>
              polyEvalNat p k y.1 (i.1 : ZMod p) = polyEvalNat p k x.1 (i.1 : ZMod p))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S.val, (k - 1) := Finset.sum_le_sum hperX
      _ = S.val.card * (k - 1) := by simp
      _ ≤ n * (k - 1) := Nat.mul_le_mul_right (k - 1) S.2
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  have hq : (((Finset.univ.filter (fun i : Fin p =>
      polyHashGraph m p k hp y i ∈ nbrs (polyHashGraph m p k hp) S.val)).card : ℚ)) ≤
      ((n * (k - 1) : Nat) : ℚ) := by
    exact_mod_cast hnat
  calc
    _ ≤ ((n * (k - 1) : Nat) : ℚ) := hq
    _ = (((n * (k - 1) : Nat) : ℚ) / (p : ℚ)) * (p : ℚ) := by field_simp

/-- **One-Sided Error Bound for `polyHashScheme`:**
For any prime `p` (`Fact p.Prime`) with `m ≤ p ^ k`, the explicit computable `1`-bitprobe scheme
`polyHashScheme m n p k hp` has zero false negatives and false-positive rate at most
`(n * (k - 1) : ℚ) / (p : ℚ)`. -/
theorem polyHashScheme_oneSidedError {m n p k : Nat} [Fact p.Prime] (hm : m ≤ p ^ k) :
    (polyHashScheme m n p k (Fact.out : p.Prime).pos).HasOneSidedError
      (((n * (k - 1) : Nat) : ℚ) / (p : ℚ)) :=
  bloomExpanderScheme_oneSidedError (Fact.out : p.Prime).pos
    (polyHashGraph m p k (Fact.out : p.Prime).pos)
    (polyHashGraph_isBitprobeDisperser hm)

/-- **Explicit Polynomial-Hash `O((n² / ε²) log² m)` `1`-Bitprobe Upper Bound
(`bmrs02_explicit_polyhash_1probe_ub`):**
For every `m ≥ 2`, `n ≥ 1`, and `q ≥ 1` (`ε = 1 / q`), Bertrand's postulate yields a prime
`p ≤ 2 * (n * Nat.log 2 m * q + 2)` such that the explicit computable `1`-bitprobe scheme
`polyHashScheme m n p (Nat.log 2 m + 1)` uses `s = p * p ≤ 4 * (n * Nat.log 2 m * q + 2) ^ 2` bits
with zero false negatives and false-positive rate `≤ 1 / q`. -/
theorem bmrs02_explicit_polyhash_1probe_ub {m n q : Nat}
    (_hm : 2 ≤ m) (_hn : 1 ≤ n) (hq : 1 ≤ q) :
    ∃ (p : Nat) (hp : p.Prime),
      p ≤ 2 * (n * Nat.log 2 m * q + 2) ∧
      p * p ≤ 4 * (n * Nat.log 2 m * q + 2) ^ 2 ∧
      (polyHashScheme m n p (Nat.log 2 m + 1) hp.pos).HasOneSidedError (1 / (q : ℚ)) := by
  let B := n * Nat.log 2 m * q + 2
  have hBne : B ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul B hBne with ⟨p, hp, hBp, hp2B⟩
  have : Fact p.Prime := ⟨hp⟩
  have h2p : 2 ≤ p := hp.two_le
  have hmpk : m ≤ p ^ (Nat.log 2 m + 1) := by
    have hlog : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    exact le_trans (le_of_lt hlog) (Nat.pow_le_pow_left h2p _)
  have herr := polyHashScheme_oneSidedError (m := m) (n := n) (p := p) (k := Nat.log 2 m + 1) hmpk
  have herr_le : (((n * (Nat.log 2 m + 1 - 1) : Nat) : ℚ) / (p : ℚ)) ≤ 1 / (q : ℚ) := by
    have hsub : Nat.log 2 m + 1 - 1 = Nat.log 2 m := by omega
    rw [hsub]
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
    have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hp_pos hq_pos, one_mul]
    have hnat : n * Nat.log 2 m * q ≤ p := by omega
    exact_mod_cast hnat
  have hsq : p * p ≤ 4 * B ^ 2 := by
    calc
      p * p ≤ (2 * B) * (2 * B) := Nat.mul_le_mul hp2B hp2B
      _ = 4 * B ^ 2 := by ring
  refine ⟨p, hp, hp2B, hsq, herr.1, fun S y hy => le_trans (herr.2 S y hy) herr_le⟩

/-- **Concrete Explicit Witness Breaking `s ≥ m` (`bmrs02_concrete_1331_vs_121_witness`):**
At `m = 1331`, `n = 1`, `p = 11`, `k = 3`, the computable `1`-bitprobe scheme
`polyHashScheme 1331 1 11 3` uses `s = 121 < 1331` bits (an `11×` compression below the
deterministic `s ≥ 1331` bitvector barrier) with zero false negatives and false-positive error
`≤ 2 / 11`. -/
theorem bmrs02_concrete_1331_vs_121_witness :
    (polyHashScheme 1331 1 11 3 (by decide)).HasOneSidedError (2 / 11 : ℚ) ∧
    (∀ _D : DetBitprobeScheme 1331 1 121 1, False) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h1 := polyHashScheme_oneSidedError (m := 1331) (n := 1) (p := 11) (k := 3) (by decide)
  have hEq : (((1 * (3 - 1) : Nat) : ℚ) / ((11 : Nat) : ℚ)) = (2 / 11 : ℚ) := by norm_num
  rw [hEq] at h1
  refine ⟨h1, ?_⟩
  intro D
  have hlb := det_1probe_space_ge_m D (by omega)
  omega

end ExplicitPolyHashScheme

end PNP.BMRS02BipartiteExpanderStorageCore
