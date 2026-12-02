/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPZSparsificationLemmaBounds
import PNP.IndependentSetAndVertexCoverCNFCore

/-!
# Sub-Exponential Reduction Families, ETH, and SETH

This module develops the fine-grained framework of Impagliazzo, Paturi, and Zane on top of the
Sparsification Lemma (`PNP.IPZSparsificationLemmaBounds.ipz_sparsification_lemma`).

## Contents

1. **Parameterized problems and an abstract time model.** A `ParamProblem` has instances, a
   complexity parameter (number of variables or vertices), a size, and a yes-predicate. Running
   times are measured in an abstract `TimeModel`: a predicate `Decides A T` ("some algorithm
   decides `A` within time `T x` on input `x`") and a predicate `Computes f U` for list-valued
   maps, closed under weakening, under disjunctive oracle composition (`TimeModel.oracle`), and
   under sequential composition of maps (`TimeModel.computes_bind`). `ExpBound A a b T` says
   `T x ≤ K 2 ^ ((a / b) n) poly(size)` (stated without rounding as a bound on `T x ^ b`),
   `InTime M A a b` is decidability within such a bound, and `SubExp M A` is membership in
   `Time(2 ^ (ε n) poly)` for every `ε = 1 / b`.
2. **Sub-exponential reduction families (`SERF`).** A disjunctive SERF from `A` to a family of
   problems `B d` maps each instance to a list of at most `2 ^ (n / d)` (up to a constant)
   instances, with parameter growth `O_d(n)` and polynomial size growth, such that `x` is a
   yes-instance iff some output is. `SERF.Efficient` asks for a `Time(2 ^ (n / d) poly)`
   implementation in the model. The main structural results are closure of `SubExp` under
   efficient SERFs (`subExp_of_serf`) and transitivity (`SERF.comp`, `SERF.comp_efficient`).
3. **`k`-SAT and the width reduction.** `kSAT k` is satisfiability of `k`-CNF formulas
   parameterized by the number of variables. The classical clause-splitting width reduction
   `widthReduce` turns a CNF with `m` clauses of width `≤ k` over `n` variables into an
   equisatisfiable `3`-CNF over `n + m k + 1` variables with at most `m (k + 1)` clauses
   (`widthReduce_sat_iff`, `widthReduce_kcnf`, `card_widthReduce_le`).
4. **`k`-SAT reduces to `3`-SAT by a SERF.** Composing the Sparsification Lemma with the width
   reduction gives an unconditional SERF `kSAT k → kSAT 3` (`kSATtoThreeSAT`) whose parameter
   growth is linear because sparsified formulas have `O(n)` clauses, and a SERF from `3`-SAT to
   the family of linear-clause `3`-SAT problems (`sparsifySERF`).
5. **ETH and SETH.** `ETH M` is `¬ SubExp M (kSAT 3)` (that is, `s_3 > 0`) and `SETH M` says that
   for every `ε = 1 / b` some `k`-SAT is not in `Time(2 ^ ((1 - ε) n) poly)`. Under the stated
   implementability hypotheses for the explicit reductions, we prove
   `SETH ⇒ ETH` (`eth_of_seth`), `ETH ⇔` some linear-clause `3`-SAT problem is not
   sub-exponential (`eth_iff_sparse`), the IPZ equivalence `¬ ETH ⇒` every `k`-SAT is
   sub-exponential (`subExp_kSAT_of_not_eth`), and `ETH ⇒ 3`-SAT is not polynomial-time in the
   model, hence `P ≠ NP` for any class containing `3`-SAT (`not_inP_of_eth`, `p_ne_np_of_eth`).
6. **Graph problems.** Using the published graph infrastructure (`SimpleGraphSpec`, `HasIndSet`,
   `HasVertexCover`, `IsKColorable`, `kColorCNF`), parameter-preserving SERFs between
   Independent Set, Vertex Cover, and Clique in both directions, and a SERF from `k`-Coloring
   to `k`-SAT with `k n` variables.
7. **`3`-SAT reduces to Independent Set.** Sparsification followed by the clause-occurrence
   graph (`satGraph`, correctness `satisfiable_iff_hasIndSet`) gives a SERF
   `3`-SAT `→` Independent Set with at most `3 (C(3, d) + 1)(n + 1)` vertices
   (`threeSATtoIndSet`); hence, under ETH, Independent Set, Vertex Cover, and Clique are not
   sub-exponential in the number of vertices (`not_subExp_indSet_of_eth`,
   `not_subExp_vc_clique_of_eth`).

## Scope notes

* The time model is abstract: theorems about `SubExp`, `ETH`, and `SETH` hold in every model
  satisfying the listed closure laws, and the implementability of the explicit reductions in the
  model (in time `2 ^ (n / d) poly` for the sparsification-based ones) is an explicit hypothesis.
  The combinatorial content of every reduction (correctness, output count, parameter and size
  growth) is proved unconditionally.
* SERFs are formalized in their disjunctive truth-table form, which is the form produced by
  sparsification; IPZ allow general Turing reductions.
* Not formalized here: the reduction from `3`-SAT to `3`-Coloring, and SERFs from Independent
  Set, Vertex Cover, or Clique back to `3`-SAT (IPZ obtain these through size-constrained SNP
  closure). So the SERF-equivalence `3`-SAT `≡` `k`-SAT is proved in both directions, while for
  the graph problems only the directions listed above are formalized.

## Literature References

- **Russell Impagliazzo, Ramamohan Paturi, and Francis Zane (2001):** *Which Problems Have Strongly
  Exponential Complexity?*, *Journal of Computer and System Sciences* 63(4):512–530,
  `doi:10.1006/jcss.2001.1774`.
- **Russell Impagliazzo and Ramamohan Paturi (2001):** *On the Complexity of k-SAT*, *Journal of
  Computer and System Sciences* 62(2):367–375, `doi:10.1006/jcss.2000.1727`.
-/

namespace PNP.IPZSERFReductionsAndETHSETH

open Finset PNP.IPZSparsificationCore PNP.IPZSparsificationLemmaBounds

/-! ## Section 1: Arithmetic Helpers -/

/-- Extracting an `e`-th root: `x ^ e ≤ K y ^ e` implies `x ≤ K y` for `e ≥ 1`. -/
theorem le_mul_of_pow_le {x y K e : ℕ} (he : 1 ≤ e) (h : x ^ e ≤ K * y ^ e) :
    x ≤ K * y := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : (K * y) ^ e < x ^ e := Nat.pow_lt_pow_left hlt (by omega)
  have h2 : K * y ^ e ≤ (K * y) ^ e := by
    rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) K)
  omega

/-- `(x + y) ^ b ≤ 2 ^ b (x ^ b + y ^ b)`. -/
theorem add_pow_le_two_pow (x y b : ℕ) : (x + y) ^ b ≤ 2 ^ b * (x ^ b + y ^ b) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ b ≤ (2 * y) ^ b := Nat.pow_le_pow_left (by omega) b
      _ = 2 ^ b * y ^ b := mul_pow _ _ _
      _ ≤ 2 ^ b * (x ^ b + y ^ b) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · calc (x + y) ^ b ≤ (2 * x) ^ b := Nat.pow_le_pow_left (by omega) b
      _ = 2 ^ b * x ^ b := mul_pow _ _ _
      _ ≤ 2 ^ b * (x ^ b + y ^ b) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- Every member of a list of naturals is at most its `max`-fold. -/
theorem le_foldr_max {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- A uniform bound on the `e`-th powers of the members bounds the `e`-th power of the
`max`-fold. -/
theorem foldr_max_pow_le {xs : List ℕ} {e Z : ℕ} (he : 1 ≤ e) (h : ∀ x ∈ xs, x ^ e ≤ Z) :
    (xs.foldr max 0) ^ e ≤ Z := by
  induction xs with
  | nil => simp only [List.foldr_nil]; rw [zero_pow (by omega)]; exact Nat.zero_le _
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases le_total y (ys.foldr max 0) with hy | hy
    · rw [max_eq_right hy]; exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    · rw [max_eq_left hy]; exact h y List.mem_cons_self

/-- `(∑ xs) ^ e ≤ |xs| ^ e Z` when every member satisfies `x ^ e ≤ Z`. -/
theorem list_sum_pow_le {xs : List ℕ} {e Z : ℕ} (he : 1 ≤ e) (h : ∀ x ∈ xs, x ^ e ≤ Z) :
    xs.sum ^ e ≤ xs.length ^ e * Z := by
  have hsum : xs.sum ≤ xs.length * xs.foldr max 0 := by
    have := List.sum_le_length_nsmul xs (xs.foldr max 0) (fun x hx => le_foldr_max hx)
    simpa using this
  calc xs.sum ^ e ≤ (xs.length * xs.foldr max 0) ^ e := Nat.pow_le_pow_left hsum e
    _ = xs.length ^ e * (xs.foldr max 0) ^ e := mul_pow _ _ _
    _ ≤ xs.length ^ e * Z := Nat.mul_le_mul_left _ (foldr_max_pow_le he h)

/-- `x ^ b ≤ x ^ (2 b)` for `b ≥ 1`. -/
theorem pow_le_pow_two_mul (x b : ℕ) (hb : 1 ≤ b) : x ^ b ≤ x ^ (2 * b) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_pow (by omega), zero_pow (by omega)]
  · exact Nat.pow_le_pow_right hx (by omega)

/-! ## Section 2: Parameterized Problems and the Abstract Time Model -/

/-- A parameterized decision problem: instances, a complexity parameter `param` (for example
the number of variables), an instance size, and the set of yes-instances. -/
structure ParamProblem where
  -- Instances of the problem.
  Inst : Type
  -- The complexity parameter (number of variables, vertices, ...).
  param : Inst → ℕ
  -- The instance size.
  size : Inst → ℕ
  -- The yes-instances.
  Yes : Inst → Prop

/-- `ExpBound A a b T`: `T x ≤ K 2 ^ ((a / b) · param x) (size x + 1) ^ c` for some constants,
stated without rounding as `T x ^ b ≤ K 2 ^ (a · param x) (size x + 1) ^ c`. -/
def ExpBound (A : ParamProblem) (a b : ℕ) (T : A.Inst → ℕ) : Prop :=
  ∃ K c : ℕ, ∀ x, T x ^ b ≤ K * 2 ^ (a * A.param x) * (A.size x + 1) ^ c

/-- An abstract time model: decidability and computability within given time bounds, closed
under weakening of the bound, under disjunctive oracle composition, and under sequential
composition of list-valued maps. -/
structure TimeModel where
  -- `Decides A T`: some algorithm decides `A` within time `T x` on every input `x`.
  Decides : (A : ParamProblem) → (A.Inst → ℕ) → Prop
  -- `Computes f U`: the list-valued map `f` is computable within time `U x` on input `x`.
  Computes : {α β : Type} → (α → List β) → (α → ℕ) → Prop
  -- Weakening of decision time bounds.
  decides_mono : ∀ {A : ParamProblem} {T T' : A.Inst → ℕ}, Decides A T → (∀ x, T x ≤ T' x) →
    Decides A T'
  -- Weakening of computation time bounds.
  computes_mono : ∀ {α β : Type} {f : α → List β} {U U' : α → ℕ}, Computes f U →
    (∀ x, U x ≤ U' x) → Computes f U'
  -- Disjunctive oracle composition: compute the queries, then decide each of them.
  oracle : ∀ {A B : ParamProblem} {f : A.Inst → List B.Inst} {U : A.Inst → ℕ}
    {T : B.Inst → ℕ}, Computes f U → (∀ x, A.Yes x ↔ ∃ y ∈ f x, B.Yes y) → Decides B T →
      Decides A (fun x => U x + ((f x).map T).sum)
  -- Sequential composition of list-valued maps.
  computes_bind : ∀ {α β γ : Type} {f : α → List β} {g : β → List γ} {U : α → ℕ}
    {V : β → ℕ}, Computes f U → Computes g V →
      Computes (fun x => (f x).flatMap g) (fun x => U x + ((f x).map V).sum)

/-- `A` is decidable in the model within time `2 ^ ((a / b) n) poly(size)`. -/
def InTime (M : TimeModel) (A : ParamProblem) (a b : ℕ) : Prop :=
  ∃ T : A.Inst → ℕ, ExpBound A a b T ∧ M.Decides A T

/-- `A` is sub-exponential in the model: decidable in time `2 ^ (n / b) poly(size)` for every
`b ≥ 1` (that is, `A ∈ ⋂_{ε > 0} Time(2 ^ (ε n) poly)`). -/
def SubExp (M : TimeModel) (A : ParamProblem) : Prop := ∀ b, 1 ≤ b → InTime M A 1 b

/-- `A` is polynomial-time in the model. -/
def InP (M : TimeModel) (A : ParamProblem) : Prop :=
  ∃ (T : A.Inst → ℕ) (K c : ℕ), (∀ x, T x ≤ K * (A.size x + 1) ^ c) ∧ M.Decides A T

/-- Polynomial time is sub-exponential. -/
theorem subExp_of_inP {M : TimeModel} {A : ParamProblem} (h : InP M A) : SubExp M A := by
  obtain ⟨T, K, c, hT, hdec⟩ := h
  intro b _
  refine ⟨T, ⟨K ^ b, c * b, fun x => ?_⟩, hdec⟩
  calc T x ^ b ≤ (K * (A.size x + 1) ^ c) ^ b := Nat.pow_le_pow_left (hT x) b
    _ = K ^ b * 1 * (A.size x + 1) ^ (c * b) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ K ^ b * 2 ^ (1 * A.param x) * (A.size x + 1) ^ (c * b) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.one_le_two_pow)

/-! ## Section 3: Sub-Exponential Reduction Families -/

/-- A disjunctive sub-exponential reduction family from `A` to the problems `B d`: for each
`d ≥ 1` (that is, `ε = 1 / d`) every instance is mapped to at most `O_d(2 ^ (n / d))` instances
of `B d` with parameter `O_d(n)` and polynomial size, one of which is a yes-instance iff the
input is. -/
structure SERF (A : ParamProblem) (B : ℕ → ParamProblem) where
  -- The reduction for `ε = 1 / d`.
  red : (d : ℕ) → A.Inst → List (B d).Inst
  -- Correctness: a yes-instance iff some output is a yes-instance.
  correct : ∀ d x, A.Yes x ↔ ∃ y ∈ red d x, (B d).Yes y
  -- At most `O_d(2 ^ (n / d))` outputs.
  count_le : ∀ d, 1 ≤ d → ∃ K, ∀ x, (red d x).length ^ d ≤ K * 2 ^ A.param x
  -- The linear parameter blowup constant.
  blowup : ℕ → ℕ
  -- Linear parameter growth.
  param_le : ∀ d x, ∀ y ∈ red d x, (B d).param y ≤ blowup d * (A.param x + 1)
  -- Polynomial size growth.
  size_le : ∀ d, ∃ S e : ℕ, ∀ x, ∀ y ∈ red d x, (B d).size y + 1 ≤ S * (A.size x + 1) ^ e

/-- A SERF into a single problem `B`. -/
abbrev SERFTo (A B : ParamProblem) := SERF A (fun _ => B)

/-- A SERF is efficient in a model when each map `red d` is computable in time
`2 ^ (n / d) poly(size)`. -/
def SERF.Efficient {A : ParamProblem} {B : ℕ → ParamProblem} (M : TimeModel) (R : SERF A B) :
    Prop :=
  ∀ d, 1 ≤ d → ∃ U : A.Inst → ℕ, ExpBound A 1 d U ∧ M.Computes (R.red d) U

/-- Transfer of a time bound on the queries of a SERF: if `V` is `2 ^ (n' / (2 b C))`-bounded
on `B d`, where `C - 1` is the parameter blowup, then `V` is `2 ^ (n / (2 b))`-bounded in terms
of the original instance on every query. -/
theorem query_bound {A : ParamProblem} {B : ℕ → ParamProblem} (R : SERF A B) (d b : ℕ)
    (V : (B d).Inst → ℕ) (K₃ c₃ : ℕ)
    (hV : ∀ y, V y ^ (2 * b * (R.blowup d + 1)) ≤ K₃ * 2 ^ (B d).param y * ((B d).size y + 1) ^ c₃) :
    ∃ K c : ℕ, ∀ x, ∀ y ∈ R.red d x, V y ^ (2 * b) ≤ K * 2 ^ A.param x * (A.size x + 1) ^ c := by
  obtain ⟨S, e, hS⟩ := R.size_le d
  set C := R.blowup d + 1 with hC
  refine ⟨2 * (K₃ * S ^ c₃ + 1), e * c₃, fun x y hy => ?_⟩
  set P := (A.size x + 1) ^ (e * c₃) with hP
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2 : 2 ^ (B d).param y ≤ (2 ^ (A.param x + 1)) ^ C := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    have := R.param_le d x y hy
    calc (B d).param y ≤ R.blowup d * (A.param x + 1) := this
      _ ≤ (A.param x + 1) * C := by rw [hC, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h3 : ((B d).size y + 1) ^ c₃ ≤ S ^ c₃ * P := by
    calc ((B d).size y + 1) ^ c₃ ≤ (S * (A.size x + 1) ^ e) ^ c₃ :=
          Nat.pow_le_pow_left (hS x y hy) c₃
      _ = S ^ c₃ * P := by rw [mul_pow, ← pow_mul]
  have hPC : P ≤ P ^ C := Nat.le_self_pow (by omega) P
  have h4 : (V y ^ (2 * b)) ^ C ≤ (K₃ * S ^ c₃ + 1) * (2 ^ (A.param x + 1) * P) ^ C := by
    rw [← pow_mul]
    calc V y ^ (2 * b * C) ≤ K₃ * 2 ^ (B d).param y * ((B d).size y + 1) ^ c₃ := hV y
      _ ≤ K₃ * (2 ^ (A.param x + 1)) ^ C * (S ^ c₃ * P) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
      _ = (K₃ * S ^ c₃) * ((2 ^ (A.param x + 1)) ^ C * P) := by ring
      _ ≤ (K₃ * S ^ c₃ + 1) * ((2 ^ (A.param x + 1)) ^ C * P ^ C) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hPC)
      _ = (K₃ * S ^ c₃ + 1) * (2 ^ (A.param x + 1) * P) ^ C := by rw [mul_pow]
  have h5 := le_mul_of_pow_le (by omega) h4
  calc V y ^ (2 * b) ≤ (K₃ * S ^ c₃ + 1) * (2 ^ (A.param x + 1) * P) := h5
    _ = 2 * (K₃ * S ^ c₃ + 1) * 2 ^ A.param x * P := by rw [pow_succ]; ring

/-- Variant of `query_bound` without size factors, used for output counts: if
`V y ^ (2 b C) ≤ K₃ 2 ^ (param y)` on `B d`, then `V y ^ (2 b) ≤ K 2 ^ (param x)` on every query. -/
theorem query_bound_count {A : ParamProblem} {B : ℕ → ParamProblem} (R : SERF A B) (d b : ℕ)
    (V : (B d).Inst → ℕ) (K₃ : ℕ) (hV : ∀ y, V y ^ (2 * b * (R.blowup d + 1)) ≤ K₃ * 2 ^ (B d).param y) :
    ∃ K : ℕ, ∀ x, ∀ y ∈ R.red d x, V y ^ (2 * b) ≤ K * 2 ^ A.param x := by
  set C := R.blowup d + 1 with hC
  refine ⟨2 * K₃, fun x y hy => ?_⟩
  have h2 : 2 ^ (B d).param y ≤ (2 ^ (A.param x + 1)) ^ C := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    have := R.param_le d x y hy
    calc (B d).param y ≤ R.blowup d * (A.param x + 1) := this
      _ ≤ (A.param x + 1) * C := by rw [hC, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h4 : (V y ^ (2 * b)) ^ C ≤ K₃ * (2 ^ (A.param x + 1)) ^ C := by
    rw [← pow_mul]
    exact (hV y).trans (Nat.mul_le_mul_left _ h2)
  have h5 := le_mul_of_pow_le (by omega) h4
  calc V y ^ (2 * b) ≤ K₃ * 2 ^ (A.param x + 1) := h5
    _ = 2 * K₃ * 2 ^ A.param x := by rw [pow_succ]; ring

/-- Time bound for a disjunctive oracle composition: if computing the queries takes
`2 ^ (n / (2 b)) poly`, there are `O(2 ^ (n / (2 b)))` queries, and each query costs
`2 ^ (n / (2 b)) poly`, the total is `2 ^ (n / b) poly`. -/
theorem expBound_oracle {A B : ParamProblem} (f : A.Inst → List B.Inst) (U : A.Inst → ℕ)
    (V : B.Inst → ℕ) {b : ℕ} (hb : 1 ≤ b) (hU : ExpBound A 1 (2 * b) U) {K₂ : ℕ}
    (hL : ∀ x, (f x).length ^ (2 * b) ≤ K₂ * 2 ^ A.param x) {K₄ c₄ : ℕ}
    (hV : ∀ x, ∀ y ∈ f x, V y ^ (2 * b) ≤ K₄ * 2 ^ A.param x * (A.size x + 1) ^ c₄) :
    ExpBound A 1 b (fun x => U x + ((f x).map V).sum) := by
  obtain ⟨K₁, c₁, hK₁⟩ := hU
  refine ⟨2 ^ b * (K₁ + (K₂ * K₄ + 1)), c₁ + c₄, fun x => ?_⟩
  simp only [one_mul] at hK₁ ⊢
  set N := 2 ^ A.param x with hN
  set s := A.size x + 1 with hs
  have hs1 : 1 ≤ s := by omega
  have hUx : U x ^ b ≤ K₁ * N * s ^ c₁ :=
    (pow_le_pow_two_mul (U x) b hb).trans (by simpa using hK₁ x)
  have hsum : ((f x).map V).sum ^ (2 * b) ≤ (f x).length ^ (2 * b) * (K₄ * N * s ^ c₄) := by
    have := list_sum_pow_le (xs := (f x).map V) (e := 2 * b) (Z := K₄ * N * s ^ c₄) (by omega)
      (by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact hV x y hy)
    rwa [List.length_map] at this
  have hsum2 : (((f x).map V).sum ^ b) ^ 2 ≤ (K₂ * K₄ + 1) * (N * s ^ c₄) ^ 2 := by
    rw [← pow_mul, mul_comm b 2]
    have hs4 : s ^ c₄ ≤ (s ^ c₄) ^ 2 := Nat.le_self_pow (by norm_num) _
    calc ((f x).map V).sum ^ (2 * b) ≤ (f x).length ^ (2 * b) * (K₄ * N * s ^ c₄) := hsum
      _ ≤ (K₂ * N) * (K₄ * N * s ^ c₄) := Nat.mul_le_mul_right _ (hL x)
      _ = (K₂ * K₄) * (N ^ 2 * s ^ c₄) := by ring
      _ ≤ (K₂ * K₄ + 1) * (N ^ 2 * (s ^ c₄) ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hs4)
      _ = (K₂ * K₄ + 1) * (N * s ^ c₄) ^ 2 := by rw [mul_pow]
  have hsumb := le_mul_of_pow_le (by norm_num) hsum2
  have hc₁ : s ^ c₁ ≤ s ^ (c₁ + c₄) := Nat.pow_le_pow_right hs1 (by omega)
  have hc₄ : s ^ c₄ ≤ s ^ (c₁ + c₄) := Nat.pow_le_pow_right hs1 (by omega)
  calc (U x + ((f x).map V).sum) ^ b ≤ 2 ^ b * (U x ^ b + ((f x).map V).sum ^ b) :=
        add_pow_le_two_pow _ _ _
    _ ≤ 2 ^ b * (K₁ * N * s ^ c₁ + (K₂ * K₄ + 1) * (N * s ^ c₄)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hUx hsumb)
    _ ≤ 2 ^ b * (K₁ * N * s ^ (c₁ + c₄) + (K₂ * K₄ + 1) * (N * s ^ (c₁ + c₄))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hc₁)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc₄)))
    _ = 2 ^ b * (K₁ + (K₂ * K₄ + 1)) * N * s ^ (c₁ + c₄) := by ring

/-- **Closure of `SubExp` under SERFs.** If `A` has an efficient SERF to problems `B d` that are
all sub-exponential, then `A` is sub-exponential. -/
theorem subExp_of_serf (M : TimeModel) {A : ParamProblem} {B : ℕ → ParamProblem} (R : SERF A B)
    (hR : R.Efficient M) (hB : ∀ d, SubExp M (B d)) : SubExp M A := by
  intro b hb
  obtain ⟨U, hU, hcomp⟩ := hR (2 * b) (by omega)
  obtain ⟨T, ⟨K₃, c₃, hT⟩, hdec⟩ :=
    hB (2 * b) (2 * b * (R.blowup (2 * b) + 1)) (Nat.one_le_iff_ne_zero.2 (by positivity))
  obtain ⟨K₄, c₄, hV⟩ := query_bound R (2 * b) b T K₃ c₃ (fun y => by simpa using hT y)
  obtain ⟨K₂, hK₂⟩ := R.count_le (2 * b) (by omega)
  exact ⟨_, expBound_oracle (R.red (2 * b)) U T hb hU hK₂ hV,
    M.oracle hcomp (R.correct (2 * b)) hdec⟩

/-- **Transitivity of SERFs.** The composite of SERFs `A → B → C` runs the first family with
`ε / 2` and the second with `ε / (2 C)`, where `C - 1` is the parameter blowup of the first. -/
def SERF.comp {A B C : ParamProblem} (R₁ : SERFTo A B) (R₂ : SERFTo B C) : SERFTo A C where
  red d x := (R₁.red (2 * d) x).flatMap (R₂.red (2 * d * (R₁.blowup (2 * d) + 1)))
  correct d x := by
    rw [R₁.correct (2 * d) x]
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨y, hy, hyY⟩
      obtain ⟨z, hz, hzY⟩ := (R₂.correct _ y).1 hyY
      exact ⟨z, ⟨y, hy, hz⟩, hzY⟩
    · rintro ⟨z, ⟨y, hy, hz⟩, hzY⟩
      exact ⟨y, hy, (R₂.correct _ y).2 ⟨z, hz, hzY⟩⟩
  count_le d hd := by
    obtain ⟨K₁, hK₁⟩ := R₁.count_le (2 * d) (by omega)
    obtain ⟨K₂, hK₂⟩ := R₂.count_le (2 * d * (R₁.blowup (2 * d) + 1))
      (Nat.one_le_iff_ne_zero.2 (by positivity))
    obtain ⟨K₄, hV⟩ := query_bound_count R₁ (2 * d) d
      (fun y => (R₂.red (2 * d * (R₁.blowup (2 * d) + 1)) y).length) K₂ hK₂
    refine ⟨K₁ * K₄ + 1, fun x => ?_⟩
    rw [List.length_flatMap]
    have hsum := list_sum_pow_le (xs := (R₁.red (2 * d) x).map
      (fun y => (R₂.red (2 * d * (R₁.blowup (2 * d) + 1)) y).length)) (e := 2 * d)
      (Z := K₄ * 2 ^ A.param x) (by omega) (by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact hV x y hy)
    rw [List.length_map] at hsum
    apply le_mul_of_pow_le (e := 2) (by norm_num)
    rw [← pow_mul, mul_comm d 2]
    calc _ ≤ (R₁.red (2 * d) x).length ^ (2 * d) * (K₄ * 2 ^ A.param x) := hsum
      _ ≤ (K₁ * 2 ^ A.param x) * (K₄ * 2 ^ A.param x) := Nat.mul_le_mul_right _ (hK₁ x)
      _ = K₁ * K₄ * (2 ^ A.param x) ^ 2 := by ring
      _ ≤ (K₁ * K₄ + 1) * (2 ^ A.param x) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  blowup d := R₂.blowup (2 * d * (R₁.blowup (2 * d) + 1)) * (R₁.blowup (2 * d) + 1)
  param_le d x z hz := by
    obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 hz
    have h1 := R₁.param_le (2 * d) x y hy
    have h2 := R₂.param_le _ y z hzy
    calc C.param z ≤ R₂.blowup (2 * d * (R₁.blowup (2 * d) + 1)) * (B.param y + 1) := h2
      _ ≤ R₂.blowup (2 * d * (R₁.blowup (2 * d) + 1)) *
          ((R₁.blowup (2 * d) + 1) * (A.param x + 1)) := by
          apply Nat.mul_le_mul_left
          calc B.param y + 1 ≤ R₁.blowup (2 * d) * (A.param x + 1) + 1 := by omega
            _ ≤ (R₁.blowup (2 * d) + 1) * (A.param x + 1) := by ring_nf; omega
      _ = _ := by ring
  size_le d := by
    obtain ⟨S₁, e₁, h₁⟩ := R₁.size_le (2 * d)
    obtain ⟨S₂, e₂, h₂⟩ := R₂.size_le (2 * d * (R₁.blowup (2 * d) + 1))
    refine ⟨S₂ * S₁ ^ e₂, e₁ * e₂, fun x z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 hz
    calc C.size z + 1 ≤ S₂ * (B.size y + 1) ^ e₂ := h₂ y z hzy
      _ ≤ S₂ * (S₁ * (A.size x + 1) ^ e₁) ^ e₂ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h₁ x y hy) e₂)
      _ = S₂ * S₁ ^ e₂ * (A.size x + 1) ^ (e₁ * e₂) := by rw [mul_pow, ← pow_mul]; ring

/-- The composite of efficient SERFs is efficient. -/
theorem SERF.comp_efficient {M : TimeModel} {A B C : ParamProblem} (R₁ : SERFTo A B)
    (R₂ : SERFTo B C) (h₁ : R₁.Efficient M) (h₂ : R₂.Efficient M) : (R₁.comp R₂).Efficient M := by
  intro d hd
  obtain ⟨U₁, hU₁, hc₁⟩ := h₁ (2 * d) (by omega)
  obtain ⟨U₂, ⟨K₃, c₃, hU₂⟩, hc₂⟩ := h₂ (2 * d * (R₁.blowup (2 * d) + 1))
    (Nat.one_le_iff_ne_zero.2 (by positivity))
  obtain ⟨K₄, c₄, hV⟩ := query_bound R₁ (2 * d) d U₂ K₃ c₃ (fun y => by simpa using hU₂ y)
  obtain ⟨K₂, hK₂⟩ := R₁.count_le (2 * d) (by omega)
  exact ⟨_, expBound_oracle (R₁.red (2 * d)) U₁ U₂ hd hU₁ hK₂ hV, M.computes_bind hc₁ hc₂⟩

/-- The identity SERF (a single query, parameter and size unchanged). -/
def SERF.ofMap {A B : ParamProblem} (f : A.Inst → B.Inst) (hf : ∀ x, A.Yes x ↔ B.Yes (f x))
    (c : ℕ) (hparam : ∀ x, B.param (f x) ≤ c * (A.param x + 1)) (S e : ℕ)
    (hsize : ∀ x, B.size (f x) + 1 ≤ S * (A.size x + 1) ^ e) : SERFTo A B where
  red _ x := [f x]
  correct _ x := by simp [hf x]
  count_le _ _ := ⟨1, fun x => by simp [Nat.one_le_two_pow]⟩
  blowup _ := c
  param_le _ x y hy := by rw [List.mem_singleton.1 hy]; exact hparam x
  size_le _ := ⟨S, e, fun x y hy => by rw [List.mem_singleton.1 hy]; exact hsize x⟩

/-! ## Section 4: `k`-SAT Problems -/

/-- `k`-SAT: satisfiability of `k`-CNF formulas, parameterized by the number of variables; the
size is the number of clauses plus the number of variables. -/
abbrev kSAT (k : ℕ) : ParamProblem where
  Inst := Σ n : ℕ, {φ : CNF n // IsKCNF k φ}
  param x := x.1
  size x := x.2.1.card + x.1
  Yes x := Satisfiable x.2.1

/-- Linear-clause `k`-SAT: `k`-CNF formulas with at most `C (n + 1)` clauses. -/
abbrev sparseSAT (k C : ℕ) : ParamProblem where
  Inst := Σ n : ℕ, {φ : CNF n // IsKCNF k φ ∧ φ.card ≤ C * (n + 1)}
  param x := x.1
  size x := x.2.1.card + x.1
  Yes x := Satisfiable x.2.1

/-- Every linear-clause instance is a `k`-SAT instance (single query, nothing changes). -/
def sparseEmbed (k C : ℕ) : SERFTo (sparseSAT k C) (kSAT k) :=
  SERF.ofMap (B := kSAT k) (fun x => ⟨x.1, x.2.1, x.2.2.1⟩) (fun _ => Iff.rfl) 1
    (fun x => by show x.1 ≤ 1 * (x.1 + 1); omega) 1 1
    (fun x => by show x.2.1.card + x.1 + 1 ≤ 1 * (x.2.1.card + x.1 + 1) ^ 1; rw [pow_one, one_mul])

/-- A `k`-CNF is a `(k + j)`-CNF (single query, nothing changes). -/
def kSATWiden (k j : ℕ) : SERFTo (kSAT k) (kSAT (k + j)) :=
  SERF.ofMap (B := kSAT (k + j)) (fun x => ⟨x.1, x.2.1, fun C hC => (x.2.2 C hC).trans (by omega)⟩)
    (fun _ => Iff.rfl) 1 (fun x => by show x.1 ≤ 1 * (x.1 + 1); omega) 1 1
    (fun x => by show x.2.1.card + x.1 + 1 ≤ 1 * (x.2.1.card + x.1 + 1) ^ 1; rw [pow_one, one_mul])

/-- `3`-SAT is a special case of `k`-SAT for `k ≥ 3` (single query, nothing changes). -/
def threeSATtoKSAT (k : ℕ) (hk : 3 ≤ k) : SERFTo (kSAT 3) (kSAT k) :=
  SERF.ofMap (B := kSAT k) (fun x => ⟨x.1, x.2.1, fun C hC => (x.2.2 C hC).trans hk⟩)
    (fun _ => Iff.rfl) 1 (fun x => by show x.1 ≤ 1 * (x.1 + 1); omega) 1 1
    (fun x => by show x.2.1.card + x.1 + 1 ≤ 1 * (x.2.1.card + x.1 + 1) ^ 1; rw [pow_one, one_mul])

/-- A sparsified leaf satisfies the linear clause bound of `sparseSAT k (C(k, d) + 1)`. -/
theorem leaf_sparse {k d n : ℕ} {φ : CNF n} (hφ : IsKCNF k φ) {ψ : CNF n}
    (hψ : ψ ∈ ipzSparsify k d φ) : IsKCNF k ψ ∧ ψ.card ≤ (ipzClauseConst k d + 1) * (n + 1) := by
  obtain ⟨hk, hc⟩ := ipz_sparsify_leaf k d φ hφ ψ hψ
  refine ⟨hk, hc.trans ?_⟩
  nlinarith

/-- **Sparsification as a SERF.** For each `d`, the Sparsification Lemma maps a `k`-CNF to at
most `2 ^ (n / d)` linear-clause `k`-CNFs with at most `(C(k, d) + 1)(n + 1)` clauses each. -/
def sparsifySERF (k : ℕ) : SERF (kSAT k) (fun d => sparseSAT k (ipzClauseConst k d + 1)) where
  red d x := (ipzSparsify k d x.2.1).attach.map (fun ψ => ⟨x.1, ψ.1, leaf_sparse x.2.2 ψ.2⟩)
  correct d x := by
    show Satisfiable x.2.1 ↔ _
    rw [ipz_sparsify_sat_iff k d x.2.1]
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨ψ, hψ, hsat⟩
      exact ⟨_, ⟨ψ, hψ, rfl⟩, hsat⟩
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, hsat⟩
      exact ⟨ψ, hψ, hsat⟩
  count_le d hd := ⟨1, fun x => by
    rw [List.length_map, List.length_attach, one_mul]
    exact ipz_sparsify_length k d hd x.2.1 x.2.2⟩
  blowup _ := 1
  param_le d x y hy := by
    obtain ⟨ψ, -, rfl⟩ := List.mem_map.1 hy
    show x.1 ≤ 1 * (x.1 + 1)
    omega
  size_le d := ⟨ipzClauseConst k d + 2, 1, fun x y hy => by
    obtain ⟨ψ, -, rfl⟩ := List.mem_map.1 hy
    show ψ.1.card + x.1 + 1 ≤ (ipzClauseConst k d + 2) * (x.2.1.card + x.1 + 1) ^ 1
    have := (leaf_sparse x.2.2 ψ.2).2
    rw [pow_one]
    nlinarith⟩

/-! ## Section 5: The Clause-Splitting Width Reduction -/

section WidthReduction

variable {n : ℕ}

/-- The clauses of `φ` listed in colexicographic order. -/
def clauseList (φ : CNF n) : List (Clause n) :=
  ((φ.image (toColex : Clause n → Colex (Clause n))).sort).map ofColex

/-- Membership in the clause list. -/
theorem mem_clauseList {φ : CNF n} {C : Clause n} : C ∈ clauseList φ ↔ C ∈ φ := by
  unfold clauseList
  simp only [List.mem_map, mem_sort, mem_image]
  constructor
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    exact hD
  · intro h
    exact ⟨toColex C, ⟨C, h, rfl⟩, rfl⟩

/-- The clause list has one entry per clause. -/
theorem length_clauseList (φ : CNF n) : (clauseList φ).length = φ.card := by
  unfold clauseList
  rw [List.length_map, length_sort, card_image_of_injective _ toColex.injective]

/-- Number of variables after width reduction of `m` clauses of width `≤ k`: the original `n`,
one block of `k` auxiliary variables per clause, and one spare variable. -/
def wrVars (n m k : ℕ) : ℕ := n + m * k + 1

/-- Original variables inside the enlarged variable set. -/
def wrEmb (m k : ℕ) (v : Fin n) : Fin (wrVars n m k) := ⟨v.1, by unfold wrVars; omega⟩

/-- The `t`-th auxiliary variable of the block of clause `i`. -/
def wrAux (n m k i t : ℕ) : Fin (wrVars n m k) :=
  ⟨(n + i * k + t) % wrVars n m k, Nat.mod_lt _ (by unfold wrVars; omega)⟩

/-- Auxiliary variables of valid blocks have the expected index. -/
theorem wrAux_val {m k i t : ℕ} (hi : i < m) (ht : t < k) :
    (wrAux n m k i t).1 = n + i * k + t := by
  unfold wrAux
  apply Nat.mod_eq_of_lt
  unfold wrVars
  have h1 : (i + 1) * k ≤ m * k := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at h1
  omega

/-- Original variables are not auxiliary. -/
theorem wrEmb_ne_wrAux {m k i t : ℕ} (v : Fin n) (hi : i < m) (ht : t < k) :
    wrEmb m k v ≠ wrAux n m k i t := by
  intro h
  have := congrArg Fin.val h
  rw [wrAux_val hi ht] at this
  have := v.2
  simp only [wrEmb] at *
  omega

/-- Distinct auxiliary positions of a valid block are distinct variables. -/
theorem wrAux_inj {m k i j t t' : ℕ} (hi : i < m) (hj : j < m) (ht : t < k) (ht' : t' < k)
    (h : wrAux n m k i t = wrAux n m k j t') : i = j ∧ t = t' := by
  have hv := congrArg Fin.val h
  have e1 := wrAux_val (n := n) hi ht
  have e2 := wrAux_val (n := n) hj ht'
  have hk : 0 < k := by omega
  have hij : i * k + t = j * k + t' := by omega
  have hdiv : (t + k * i) / k = (t' + k * j) / k := by
    rw [show t + k * i = i * k + t by ring, show t' + k * j = j * k + t' by ring, hij]
  rw [Nat.add_mul_div_left _ _ hk, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ht,
    Nat.div_eq_of_lt ht'] at hdiv
  have hij' : i = j := by omega
  subst hij'
  omega

/-- An original literal inside the enlarged variable set. -/
def liftLit (m k : ℕ) (l : Lit n) : Lit (wrVars n m k) := ⟨wrEmb m k l.var, l.val⟩

/-- Positive auxiliary literal. -/
def posAux (n m k i t : ℕ) : Lit (wrVars n m k) := ⟨wrAux n m k i t, true⟩

/-- Negative auxiliary literal. -/
def negAux (n m k i t : ℕ) : Lit (wrVars n m k) := ⟨wrAux n m k i t, false⟩

/-- A list of literals, read as a disjunction, is satisfied by `σ`. -/
def listHolds {N : ℕ} (σ : Assignment N) (l : List (Lit N)) : Prop := ∃ x ∈ l, σ x.var = x.val

/-- The splitting chain of a clause written as a list `l₀, …, l_{r-1}` (block `i`, next auxiliary
position `t`): `(l₀ ∨ l₁ ∨ y_t)`, then recursively the chain of `¬y_t, l₂, …, l_{r-1}`; lists of
length `≤ 3` are kept as a single clause. -/
def chain (n m k i : ℕ) : ℕ → List (Lit (wrVars n m k)) → CNF (wrVars n m k)
  | _, [] => {∅}
  | _, [a] => {{a}}
  | _, [a, b] => {{a, b}}
  | _, [a, b, c] => {{a, b, c}}
  | t, a :: b :: c :: d :: rest =>
    insert {a, b, posAux n m k i t} (chain n m k i (t + 1) (negAux n m k i t :: c :: d :: rest))
termination_by _ l => l.length

/-- **Soundness of the chain.** Any assignment satisfying the chain satisfies the clause. -/
theorem chain_sound {m k i : ℕ} (σ : Assignment (wrVars n m k)) :
    ∀ (len t : ℕ) (l : List (Lit (wrVars n m k))), l.length = len →
      cnfHolds σ (chain n m k i t l) → listHolds σ l := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  intro t l hlen h
  match l with
  | [] =>
    obtain ⟨x, hx, -⟩ := h ∅ (by simp [chain])
    simp at hx
  | [a] =>
    obtain ⟨x, hx, hσ⟩ := h {a} (by simp [chain])
    exact ⟨x, by simpa using hx, hσ⟩
  | [a, b] =>
    obtain ⟨x, hx, hσ⟩ := h {a, b} (by simp [chain])
    refine ⟨x, ?_, hσ⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  | [a, b, c] =>
    obtain ⟨x, hx, hσ⟩ := h {a, b, c} (by simp [chain])
    refine ⟨x, ?_, hσ⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  | a :: b :: c :: d :: rest =>
    rw [chain] at h
    have h1 := h _ (mem_insert_self _ _)
    have h2 : cnfHolds σ (chain n m k i (t + 1) (negAux n m k i t :: c :: d :: rest)) :=
      fun C hC => h C (mem_insert_of_mem hC)
    simp only [List.length_cons] at hlen
    obtain ⟨x, hx, hσ⟩ := ih (rest.length + 3) (by omega) (t + 1) _ (by simp) h2
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨y, hy, hσy⟩ := h1
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨y, by simp, hσy⟩
      · exact ⟨y, by simp, hσy⟩
      · simp only [posAux, negAux] at hσ hσy
        rw [hσ] at hσy
        exact absurd hσy (by decide)
    · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), hσ⟩

/-- Every clause of the chain has at most three literals. -/
theorem chain_kcnf {m k i : ℕ} :
    ∀ (len t : ℕ) (l : List (Lit (wrVars n m k))), l.length = len → IsKCNF 3 (chain n m k i t l) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  intro t l hlen
  have h3 : ∀ a b c : Lit (wrVars n m k), ({a, b, c} : Clause (wrVars n m k)).card ≤ 3 := by
    intro a b c
    refine (card_insert_le _ _).trans ?_
    have := card_insert_le b ({c} : Clause (wrVars n m k))
    rw [card_singleton] at this
    omega
  match l with
  | [] => intro C hC; simp [chain] at hC; subst hC; simp
  | [a] => intro C hC; simp [chain] at hC; subst hC; simp
  | [a, b] =>
    intro C hC; simp [chain] at hC; subst hC
    refine (card_insert_le _ _).trans ?_; simp
  | [a, b, c] => intro C hC; simp [chain] at hC; subst hC; exact h3 a b c
  | a :: b :: c :: d :: rest =>
    intro C hC
    rw [chain] at hC
    simp only [List.length_cons] at hlen
    rcases mem_insert.1 hC with rfl | hC
    · exact h3 _ _ _
    · exact ih (rest.length + 3) (by omega) (t + 1) _ (by simp) C hC

/-- The chain of a list of `r` literals has at most `r + 1` clauses. -/
theorem card_chain_le {m k i : ℕ} :
    ∀ (len t : ℕ) (l : List (Lit (wrVars n m k))), l.length = len →
      (chain n m k i t l).card ≤ len + 1 := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  intro t l hlen
  match l with
  | [] => simp [chain]
  | [a] => simp [chain]
  | [a, b] => simp [chain]
  | [a, b, c] => simp [chain]
  | a :: b :: c :: d :: rest =>
    rw [chain]
    simp only [List.length_cons] at hlen
    have := ih (rest.length + 3) (by omega) (t + 1) (negAux n m k i t :: c :: d :: rest) (by simp)
    exact (card_insert_le _ _).trans (by omega)

/-- Variables of the chain: literals of the list, or auxiliary variables of block `i` at valid
positions `≥ t`. -/
theorem chain_vars {m k i : ℕ} :
    ∀ (len t : ℕ) (l : List (Lit (wrVars n m k))), l.length = len → t + len ≤ k + 3 →
      ∀ C ∈ chain n m k i t l, ∀ x ∈ C, x ∈ l ∨ ∃ t', t ≤ t' ∧ t' < k ∧ x.var = wrAux n m k i t' := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  intro t l hlen htk C hC x hx
  match l with
  | [] => simp [chain] at hC; subst hC; simp at hx
  | [a] => simp [chain] at hC; subst hC; left; simpa using hx
  | [a, b] =>
    simp [chain] at hC; subst hC; left
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  | [a, b, c] =>
    simp [chain] at hC; subst hC; left
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  | a :: b :: c :: d :: rest =>
    rw [chain] at hC
    simp only [List.length_cons] at hlen
    rcases mem_insert.1 hC with rfl | hC
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · left; simp
      · left; simp
      · right; exact ⟨t, le_refl t, by omega, rfl⟩
    · rcases ih (rest.length + 3) (by omega) (t + 1) _ (by simp) (by omega) C hC x hx with hx | hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · right; exact ⟨t, le_refl t, by omega, rfl⟩
        · left; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      · obtain ⟨t', ht', ht'k, hvar⟩ := hx
        right; exact ⟨t', by omega, ht'k, hvar⟩

/-- Satisfaction of a formula depends only on the variables occurring in it. -/
theorem cnfHolds_congr {N : ℕ} {σ τ : Assignment N} {F : CNF N}
    (h : ∀ C ∈ F, ∀ x ∈ C, σ x.var = τ x.var) : cnfHolds σ F ↔ cnfHolds τ F := by
  constructor
  · intro hσ C hC
    obtain ⟨x, hx, hv⟩ := hσ C hC
    exact ⟨x, hx, (h C hC x hx) ▸ hv⟩
  · intro hτ C hC
    obtain ⟨x, hx, hv⟩ := hτ C hC
    exact ⟨x, hx, (h C hC x hx).symm ▸ hv⟩

/-- **Completeness of the chain.** If `σ` satisfies the list and no literal of the list mentions
the auxiliary positions `≥ t` of block `i`, then changing `σ` only on those positions satisfies
the chain. -/
theorem chain_complete {m k i : ℕ} (hi : i < m) :
    ∀ (len t : ℕ) (l : List (Lit (wrVars n m k))) (σ : Assignment (wrVars n m k)),
      l.length = len → t + len ≤ k + 3 →
      (∀ x ∈ l, ∀ t', t ≤ t' → t' < k → x.var ≠ wrAux n m k i t') → listHolds σ l →
      ∃ σ' : Assignment (wrVars n m k),
        (∀ v, (∀ t', t ≤ t' → t' < k → v ≠ wrAux n m k i t') → σ' v = σ v) ∧
        cnfHolds σ' (chain n m k i t l) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  intro t l σ hlen htk hfresh hl
  have hshort : ∀ C : Clause (wrVars n m k), (∀ x ∈ C, x ∈ l) → (∀ x ∈ l, x ∈ C) →
      cnfHolds σ {C} := by
    intro C _ hlC D hD
    rw [mem_singleton] at hD
    subst hD
    obtain ⟨x, hx, hσ⟩ := hl
    exact ⟨x, hlC x hx, hσ⟩
  match l with
  | [] => obtain ⟨x, hx, -⟩ := hl; simp at hx
  | [a] => exact ⟨σ, fun _ _ => rfl, by rw [chain]; exact hshort {a} (by simp) (by simp)⟩
  | [a, b] => exact ⟨σ, fun _ _ => rfl, by rw [chain]; exact hshort {a, b} (by simp) (by simp)⟩
  | [a, b, c] => exact ⟨σ, fun _ _ => rfl, by rw [chain]; exact hshort {a, b, c} (by simp) (by simp)⟩
  | a :: b :: c :: d :: rest =>
    simp only [List.length_cons] at hlen
    have htk' : t < k := by omega
    set y := wrAux n m k i t with hy
    have hfa := hfresh a (by simp)
    have hfb := hfresh b (by simp)
    have hrest : ∀ x ∈ c :: d :: rest, ∀ t', t ≤ t' → t' < k → x.var ≠ wrAux n m k i t' :=
      fun x hx => hfresh x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    have hfresh' : ∀ (bv : Bool),
        ∀ x ∈ (⟨y, bv⟩ : Lit (wrVars n m k)) :: c :: d :: rest, ∀ t', t + 1 ≤ t' → t' < k →
          x.var ≠ wrAux n m k i t' := by
      intro bv x hx t' ht' ht'k
      rcases List.mem_cons.1 hx with rfl | hx
      · intro heq
        have := (wrAux_inj hi hi htk' ht'k heq).2
        omega
      · exact hrest x hx t' (by omega) ht'k
    rw [chain]
    by_cases hab : σ a.var = a.val ∨ σ b.var = b.val
    · set σ₁ := Function.update σ y false with hσ₁
      have hl₁ : listHolds σ₁ (negAux n m k i t :: c :: d :: rest) :=
        ⟨negAux n m k i t, List.mem_cons_self, by simp [σ₁, negAux, hy]⟩
      obtain ⟨σ₂, hag, hsat⟩ := ih (rest.length + 3) (by omega) (t + 1) _ σ₁ (by simp) (by omega)
        (hfresh' false) hl₁
      have hagree : ∀ v, (∀ t', t ≤ t' → t' < k → v ≠ wrAux n m k i t') → σ₂ v = σ v := by
        intro v hv
        rw [hag v (fun t' ht' ht'k => hv t' (by omega) ht'k), hσ₁,
          Function.update_of_ne (hv t (le_refl t) htk')]
      refine ⟨σ₂, hagree, ?_⟩
      intro C hC
      rcases mem_insert.1 hC with rfl | hC
      · rcases hab with ha | hb
        · exact ⟨a, by simp, by rw [hagree _ (hfa)]; exact ha⟩
        · exact ⟨b, by simp, by rw [hagree _ (hfb)]; exact hb⟩
      · exact hsat C hC
    · push Not at hab
      set σ₁ := Function.update σ y true with hσ₁
      have hl₁ : listHolds σ₁ (negAux n m k i t :: c :: d :: rest) := by
        obtain ⟨x, hx, hσx⟩ := hl
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hσx hab.1
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hσx hab.2
        refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
        rw [hσ₁, Function.update_of_ne (hrest x hx t (le_refl t) htk')]
        exact hσx
      obtain ⟨σ₂, hag, hsat⟩ := ih (rest.length + 3) (by omega) (t + 1) _ σ₁ (by simp) (by omega)
        (hfresh' false) hl₁
      have hagree : ∀ v, (∀ t', t ≤ t' → t' < k → v ≠ wrAux n m k i t') → σ₂ v = σ v := by
        intro v hv
        rw [hag v (fun t' ht' ht'k => hv t' (by omega) ht'k), hσ₁,
          Function.update_of_ne (hv t (le_refl t) htk')]
      refine ⟨σ₂, hagree, ?_⟩
      intro C hC
      rcases mem_insert.1 hC with rfl | hC
      · refine ⟨posAux n m k i t, by simp, ?_⟩
        have hyy : σ₂ y = σ₁ y := hag y (fun t' ht' ht'k heq => by
          have := (wrAux_inj hi hi htk' ht'k heq).2
          omega)
        simp only [posAux, ← hy]
        rw [hyy, hσ₁, Function.update_self]
      · exact hsat C hC

/-- The lifted, sorted literal list of an original clause. -/
def liftedList (m k : ℕ) (C : Clause n) : List (Lit (wrVars n m k)) := (C.sort).map (liftLit m k)

/-- The lifted literal list has one entry per literal. -/
theorem length_liftedList (m k : ℕ) (C : Clause n) : (liftedList m k C).length = C.card := by
  rw [liftedList, List.length_map, length_sort]

/-- The lifted literal list is satisfied iff the original clause is satisfied by the restriction
to original variables. -/
theorem listHolds_liftedList_iff {m k : ℕ} (σ : Assignment (wrVars n m k)) (C : Clause n) :
    listHolds σ (liftedList m k C) ↔ clauseHolds (fun v => σ (wrEmb m k v)) C := by
  simp only [listHolds, liftedList, List.mem_map, mem_sort, clauseHolds]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l, hl, h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨liftLit m k l, ⟨l, hl, rfl⟩, h⟩

/-- Chains of all clauses of a list, with blocks numbered from `i`. -/
def reduceList (n m k : ℕ) : ℕ → List (Clause n) → CNF (wrVars n m k)
  | _, [] => ∅
  | i, C :: cs => chain n m k i 0 (liftedList m k C) ∪ reduceList n m k (i + 1) cs

/-- **The width reduction.** Replace every clause of `φ` by its splitting chain, using one block
of `k` auxiliary variables per clause. -/
def widthReduce (k : ℕ) (φ : CNF n) : CNF (wrVars n φ.card k) :=
  reduceList n φ.card k 0 (clauseList φ)

/-- Each clause's chain occurs in the reduction of a list containing it. -/
theorem chain_subset_reduceList {m k : ℕ} {C : Clause n} :
    ∀ (cs : List (Clause n)) (j : ℕ), C ∈ cs →
      ∃ i, chain n m k i 0 (liftedList m k C) ⊆ reduceList n m k j cs := by
  intro cs
  induction cs with
  | nil => intro j h; simp at h
  | cons D cs ih =>
    intro j h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨j, subset_union_left⟩
    · obtain ⟨i, hi⟩ := ih (j + 1) h
      exact ⟨i, hi.trans subset_union_right⟩

/-- The width reduction produces a `3`-CNF. -/
theorem reduceList_kcnf {m k : ℕ} :
    ∀ (cs : List (Clause n)) (i : ℕ), IsKCNF 3 (reduceList n m k i cs) := by
  intro cs
  induction cs with
  | nil => intro i C hC; simp [reduceList] at hC
  | cons D cs ih =>
    intro i C hC
    rcases mem_union.1 hC with hC | hC
    · exact chain_kcnf _ _ _ rfl C hC
    · exact ih (i + 1) C hC

/-- Clause count of the reduction of a list of clauses of width `≤ k`. -/
theorem card_reduceList_le {m k : ℕ} :
    ∀ (cs : List (Clause n)) (i : ℕ), (∀ C ∈ cs, C.card ≤ k) →
      (reduceList n m k i cs).card ≤ cs.length * (k + 1) := by
  intro cs
  induction cs with
  | nil => intro i _; simp [reduceList]
  | cons D cs ih =>
    intro i h
    simp only [reduceList, List.length_cons]
    have h1 := card_chain_le (m := m) (k := k) (i := i) _ 0 (liftedList m k D) rfl
    rw [length_liftedList] at h1
    have h2 := ih (i + 1) (fun C hC => h C (List.mem_cons_of_mem _ hC))
    have hD := h D List.mem_cons_self
    refine (card_union_le _ _).trans ?_
    nlinarith

/-- Completeness of the reduction of a list: an assignment satisfying every lifted clause can be
modified on the auxiliary blocks `i, i + 1, …` to satisfy the reduction. -/
theorem reduceList_complete {m k : ℕ} :
    ∀ (cs : List (Clause n)) (i : ℕ) (σ : Assignment (wrVars n m k)), i + cs.length ≤ m →
      (∀ C ∈ cs, C.card ≤ k) → (∀ C ∈ cs, listHolds σ (liftedList m k C)) →
      ∃ σ' : Assignment (wrVars n m k),
        (∀ v, (∀ j t, i ≤ j → j < m → t < k → v ≠ wrAux n m k j t) → σ' v = σ v) ∧
        cnfHolds σ' (reduceList n m k i cs) := by
  intro cs
  induction cs with
  | nil => intro i σ _ _ _; exact ⟨σ, fun _ _ => rfl, by simp [reduceList, cnfHolds]⟩
  | cons C cs ih =>
    intro i σ hlen hwidth hhold
    simp only [List.length_cons] at hlen
    have hi : i < m := by omega
    have hfreshC : ∀ x ∈ liftedList m k C, ∀ t', 0 ≤ t' → t' < k → x.var ≠ wrAux n m k i t' := by
      intro x hx t' _ ht'
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      exact wrEmb_ne_wrAux l.var hi ht'
    obtain ⟨σ₁, hag₁, hsat₁⟩ := chain_complete hi _ 0 (liftedList m k C) σ rfl
      (by rw [length_liftedList]; have := hwidth C List.mem_cons_self; omega) hfreshC
      (hhold C List.mem_cons_self)
    have hhold₁ : ∀ D ∈ cs, listHolds σ₁ (liftedList m k D) := by
      intro D hD
      obtain ⟨x, hx, hσx⟩ := hhold D (List.mem_cons_of_mem _ hD)
      refine ⟨x, hx, ?_⟩
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      show σ₁ (wrEmb m k l.var) = l.val
      rw [hag₁ _ (fun t' _ ht' => wrEmb_ne_wrAux l.var hi ht')]
      exact hσx
    obtain ⟨σ₂, hag₂, hsat₂⟩ := ih (i + 1) σ₁ (by omega)
      (fun D hD => hwidth D (List.mem_cons_of_mem _ hD)) hhold₁
    refine ⟨σ₂, ?_, ?_⟩
    · intro v hv
      rw [hag₂ v (fun j t hj hjm ht => hv j t (by omega) hjm ht),
        hag₁ v (fun t _ ht => hv i t (le_refl i) hi ht)]
    · intro D hD
      rcases mem_union.1 hD with hD | hD
      · have hcongr : ∀ E ∈ chain n m k i 0 (liftedList m k C), ∀ x ∈ E, σ₂ x.var = σ₁ x.var := by
          intro E hE x hx
          apply hag₂
          intro j t hj hjm ht heq
          rcases chain_vars _ 0 (liftedList m k C) rfl
            (by rw [length_liftedList]; have := hwidth C List.mem_cons_self; omega) E hE x hx with
            hx | ⟨t', -, ht'k, hvar⟩
          · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
            exact wrEmb_ne_wrAux l.var hjm ht heq
          · rw [hvar] at heq
            have := (wrAux_inj hi hjm ht'k ht heq).1
            omega
        exact (cnfHolds_congr hcongr).2 hsat₁ D hD
      · exact hsat₂ D hD

/-- **Correctness of the width reduction.** For a `k`-CNF `φ`, `φ` is satisfiable iff
`widthReduce k φ` is satisfiable. -/
theorem widthReduce_sat_iff {k : ℕ} {φ : CNF n} (hφ : IsKCNF k φ) :
    Satisfiable φ ↔ Satisfiable (widthReduce k φ) := by
  constructor
  · rintro ⟨τ, hτ⟩
    set σ : Assignment (wrVars n φ.card k) := fun v => if h : v.1 < n then τ ⟨v.1, h⟩ else false
    have hσ : ∀ v : Fin n, σ (wrEmb φ.card k v) = τ v := by
      intro v
      simp only [σ, wrEmb, v.2, dite_true]
    obtain ⟨σ', -, hsat⟩ := reduceList_complete (m := φ.card) (k := k) (clauseList φ) 0 σ
      (by rw [length_clauseList]; omega) (fun C hC => hφ C (mem_clauseList.1 hC))
      (by
        intro C hC
        rw [listHolds_liftedList_iff]
        have := hτ C (mem_clauseList.1 hC)
        simpa only [hσ] using this)
    exact ⟨σ', hsat⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v => σ (wrEmb φ.card k v), fun C hC => ?_⟩
    obtain ⟨i, hi⟩ := chain_subset_reduceList (m := φ.card) (k := k) (clauseList φ) 0
      (mem_clauseList.2 hC)
    have := chain_sound σ _ 0 (liftedList φ.card k C) rfl (cnfHolds_anti hi hσ)
    exact (listHolds_liftedList_iff σ C).1 this

/-- The width reduction produces a `3`-CNF. -/
theorem widthReduce_kcnf (k : ℕ) (φ : CNF n) : IsKCNF 3 (widthReduce k φ) :=
  reduceList_kcnf _ _

/-- The width reduction of a `k`-CNF with `m` clauses has at most `m (k + 1)` clauses. -/
theorem card_widthReduce_le {k : ℕ} {φ : CNF n} (hφ : IsKCNF k φ) :
    (widthReduce k φ).card ≤ φ.card * (k + 1) := by
  have := card_reduceList_le (m := φ.card) (k := k) (clauseList φ) 0
    (fun C hC => hφ C (mem_clauseList.1 hC))
  rwa [length_clauseList] at this

end WidthReduction

/-! ## Section 6: `k`-SAT Reduces to `3`-SAT -/

/-- **`k`-SAT `≤_SERF` `3`-SAT.** Sparsify with `ε = 1 / d`, then apply the width reduction to
every leaf. Because every leaf has at most `C(k, d) n + 1` clauses, the number of variables grows
only linearly: `n' ≤ ((C(k, d) + 1) k + 2)(n + 1)`. -/
def kSATtoThreeSAT (k : ℕ) : SERFTo (kSAT k) (kSAT 3) where
  red d x := (ipzSparsify k d x.2.1).attach.map
    (fun ψ => ⟨wrVars x.1 ψ.1.card k, widthReduce k ψ.1, widthReduce_kcnf k ψ.1⟩)
  correct d x := by
    show Satisfiable x.2.1 ↔ _
    rw [ipz_sparsify_sat_iff k d x.2.1]
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨ψ, hψ, hsat⟩
      exact ⟨_, ⟨ψ, hψ, rfl⟩, (widthReduce_sat_iff (leaf_sparse x.2.2 hψ).1).1 hsat⟩
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, hsat⟩
      exact ⟨ψ, hψ, (widthReduce_sat_iff (leaf_sparse x.2.2 hψ).1).2 hsat⟩
  count_le d hd := ⟨1, fun x => by
    rw [List.length_map, List.length_attach, one_mul]
    exact ipz_sparsify_length k d hd x.2.1 x.2.2⟩
  blowup d := (ipzClauseConst k d + 1) * k + 2
  param_le d x y hy := by
    obtain ⟨ψ, -, rfl⟩ := List.mem_map.1 hy
    show x.1 + ψ.1.card * k + 1 ≤ ((ipzClauseConst k d + 1) * k + 2) * (x.1 + 1)
    have hc := (leaf_sparse x.2.2 ψ.2).2
    have : ψ.1.card * k ≤ (ipzClauseConst k d + 1) * (x.1 + 1) * k := Nat.mul_le_mul_right _ hc
    nlinarith
  size_le d := ⟨(ipzClauseConst k d + 1) * (2 * k + 1) + 2, 1, fun x y hy => by
    obtain ⟨ψ, -, rfl⟩ := List.mem_map.1 hy
    show (widthReduce k ψ.1).card + (x.1 + ψ.1.card * k + 1) + 1 ≤
      ((ipzClauseConst k d + 1) * (2 * k + 1) + 2) * (x.2.1.card + x.1 + 1) ^ 1
    have hc := (leaf_sparse x.2.2 ψ.2).2
    have hw := card_widthReduce_le (leaf_sparse x.2.2 ψ.2).1
    rw [pow_one]
    have h1 : ψ.1.card * (k + 1) + ψ.1.card * k ≤
        (ipzClauseConst k d + 1) * (x.1 + 1) * (2 * k + 1) := by
      have : ψ.1.card * (2 * k + 1) ≤ (ipzClauseConst k d + 1) * (x.1 + 1) * (2 * k + 1) :=
        Nat.mul_le_mul_right _ hc
      nlinarith
    have h2 : (ipzClauseConst k d + 1) * (x.1 + 1) * (2 * k + 1) ≤
        (ipzClauseConst k d + 1) * (2 * k + 1) * (x.2.1.card + x.1 + 1) := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have h3 : x.1 + 2 ≤ 2 * (x.2.1.card + x.1 + 1) := by omega
    have h4 : ((ipzClauseConst k d + 1) * (2 * k + 1) + 2) * (x.2.1.card + x.1 + 1) =
        (ipzClauseConst k d + 1) * (2 * k + 1) * (x.2.1.card + x.1 + 1) +
          2 * (x.2.1.card + x.1 + 1) := by ring
    omega⟩

/-! ## Section 7: ETH and SETH -/

/-- **Exponential Time Hypothesis** in the model `M`: `3`-SAT is not sub-exponential, that is,
`s_3 = inf { δ : 3-SAT ∈ Time(2 ^ (δ n) poly) } > 0`. -/
def ETH (M : TimeModel) : Prop := ¬ SubExp M (kSAT 3)

/-- **Strong Exponential Time Hypothesis** in the model `M`: for every `ε = 1 / b` there is a `k`
such that `k`-SAT is not in `Time(2 ^ ((1 - ε) n) poly)`, the usual quantitative form of
`lim_{k → ∞} s_k = 1`. -/
def SETH (M : TimeModel) : Prop := ∀ b, 1 ≤ b → ∃ k, ¬ InTime M (kSAT k) (b - 1) b

/-- **IPZ: if ETH fails, every `k`-SAT is sub-exponential** (given an efficient implementation of
the sparsify-then-split reduction `kSATtoThreeSAT k`). -/
theorem subExp_kSAT_of_not_eth (M : TimeModel) (k : ℕ) (hR : (kSATtoThreeSAT k).Efficient M)
    (h : ¬ ETH M) : SubExp M (kSAT k) :=
  subExp_of_serf M _ hR (fun _ => not_not.1 h)

/-- **`SETH ⇒ ETH`** (given efficient implementations of the reductions `kSATtoThreeSAT k`). -/
theorem eth_of_seth (M : TimeModel) (hR : ∀ k, (kSATtoThreeSAT k).Efficient M) (h : SETH M) :
    ETH M := by
  intro h3
  obtain ⟨k, hk⟩ := h 2 (by norm_num)
  exact hk (subExp_of_serf M _ (hR k) (fun _ => h3) 2 (by norm_num))

/-- **ETH via linear-clause `3`-SAT.** ETH holds iff for some `C` the `3`-SAT problem restricted
to formulas with at most `C (n + 1)` clauses is not sub-exponential (given efficient
implementations of the embedding and of sparsification). -/
theorem eth_iff_sparse (M : TimeModel) (hemb : ∀ C, (sparseEmbed 3 C).Efficient M)
    (hspars : (sparsifySERF 3).Efficient M) : ETH M ↔ ∃ C, ¬ SubExp M (sparseSAT 3 C) := by
  constructor
  · intro heth
    by_contra hall
    push Not at hall
    exact heth (subExp_of_serf M _ hspars (fun d => hall _))
  · rintro ⟨C, hC⟩ h3
    exact hC (subExp_of_serf M _ (hemb C) (fun _ => h3))

/-- **ETH rules out polynomial-time `3`-SAT** in the model. -/
theorem not_inP_of_eth (M : TimeModel) (h : ETH M) : ¬ InP M (kSAT 3) :=
  fun hp => h (subExp_of_inP hp)

/-- **`ETH ⇒ P ≠ NP`**: for any class `NP` of problems containing `3`-SAT, ETH implies that not
every problem of `NP` is polynomial-time in the model. -/
theorem p_ne_np_of_eth (M : TimeModel) (h : ETH M) (NP : ParamProblem → Prop) (h3 : NP (kSAT 3)) :
    ¬ ∀ A, NP A → InP M A :=
  fun hall => not_inP_of_eth M h (hall _ h3)

/-- **`SETH ⇒ P ≠ NP`** for any class containing `3`-SAT (given efficient reductions). -/
theorem p_ne_np_of_seth (M : TimeModel) (hR : ∀ k, (kSATtoThreeSAT k).Efficient M) (h : SETH M)
    (NP : ParamProblem → Prop) (h3 : NP (kSAT 3)) : ¬ ∀ A, NP A → InP M A :=
  p_ne_np_of_eth M (eth_of_seth M hR h) NP h3

/-- **`3`-SAT and `k`-SAT are SERF-equivalent for `k ≥ 3`**: sub-exponentiality transfers in both
directions (given efficient implementations). -/
theorem subExp_kSAT_iff_threeSAT (M : TimeModel) (k : ℕ) (hk : 3 ≤ k)
    (hR : (kSATtoThreeSAT k).Efficient M) (hW : (threeSATtoKSAT k hk).Efficient M) :
    SubExp M (kSAT k) ↔ SubExp M (kSAT 3) :=
  ⟨fun h => subExp_of_serf M _ hW (fun _ => h), fun h => subExp_of_serf M _ hR (fun _ => h)⟩

/-! ## Section 8: Graph Problems -/

section Graphs

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet HasIndSet HasVertexCover
  hasVertexCover_iff_hasIndSet_sub hasIndSet_le_n)
open PNP.GraphKColoringCNFCore (IsKColorable kColorCNF kColorCNF_sat_iff_properColoring
  mem_kColorCNF_iff colorTotalityClause edgeConflictClause orderedEdges nodup_orderedEdges
  kColorTotalityClauses kColorEdgeClauses)

/-- Independent Set: does `G` have an independent set with exactly `s` vertices? Parameter: the
number of vertices; size: the number of adjacency-matrix entries. -/
abbrev indSetProblem : ParamProblem where
  Inst := Σ N : ℕ, SimpleGraphSpec N × ℕ
  param x := x.1
  size x := x.1 * x.1
  Yes x := HasIndSet x.2.1 x.2.2

/-- Vertex Cover: does `G` have a vertex cover with at most `s` vertices? -/
abbrev vertexCoverProblem : ParamProblem where
  Inst := Σ N : ℕ, SimpleGraphSpec N × ℕ
  param x := x.1
  size x := x.1 * x.1
  Yes x := HasVertexCover x.2.1 x.2.2

/-- `G` has a clique with exactly `s` vertices. -/
def HasClique {N : ℕ} (G : SimpleGraphSpec N) (s : ℕ) : Prop :=
  ∃ S : Finset (Fin N), S.card = s ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true

/-- Clique: does `G` have a clique with exactly `s` vertices? -/
abbrev cliqueProblem : ParamProblem where
  Inst := Σ N : ℕ, SimpleGraphSpec N × ℕ
  param x := x.1
  size x := x.1 * x.1
  Yes x := HasClique x.2.1 x.2.2

/-- The complement graph: distinct vertices are adjacent iff they are not adjacent in `G`. -/
def complGraph {N : ℕ} (G : SimpleGraphSpec N) : SimpleGraphSpec N where
  adj u v := decide (u ≠ v) && !G.adj u v
  symm u v := by rw [G.symm u v]; simp only [ne_comm]
  irrefl u := by simp

/-- Cliques of `G` are the independent sets of the complement. -/
theorem hasClique_iff_hasIndSet_compl {N : ℕ} (G : SimpleGraphSpec N) (s : ℕ) :
    HasClique G s ↔ HasIndSet (complGraph G) s := by
  unfold HasClique HasIndSet IsIndSet
  refine exists_congr (fun S => and_congr_right (fun _ => ?_))
  constructor
  · intro h u hu v hv
    by_cases huv : u = v
    · subst huv; simp [complGraph]
    · simp [complGraph, huv, h u hu v hv huv]
  · intro h u hu v hv huv
    have := h u hu v hv
    simpa [complGraph, huv] using this

/-- Independent sets of `G` are the cliques of the complement. -/
theorem hasIndSet_iff_hasClique_compl {N : ℕ} (G : SimpleGraphSpec N) (s : ℕ) :
    HasIndSet G s ↔ HasClique (complGraph G) s := by
  unfold HasClique HasIndSet IsIndSet
  refine exists_congr (fun S => and_congr_right (fun _ => ?_))
  constructor
  · intro h u hu v hv huv
    simp [complGraph, huv, h u hu v hv]
  · intro h u hu v hv
    by_cases huv : u = v
    · subst huv; exact G.irrefl u
    · have := h u hu v hv huv
      simpa [complGraph, huv] using this

/-- **Clique `≤_SERF` Independent Set** (complement graph, parameter preserved). -/
def cliqueToIndSet : SERFTo cliqueProblem indSetProblem :=
  SERF.ofMap (B := indSetProblem) (fun x => ⟨x.1, complGraph x.2.1, x.2.2⟩)
    (fun x => hasClique_iff_hasIndSet_compl x.2.1 x.2.2) 1
    (fun x => by show x.1 ≤ 1 * (x.1 + 1); omega) 1 1
    (fun x => by show x.1 * x.1 + 1 ≤ 1 * (x.1 * x.1 + 1) ^ 1; rw [pow_one, one_mul])

/-- **Independent Set `≤_SERF` Clique** (complement graph, parameter preserved). -/
def indSetToClique : SERFTo indSetProblem cliqueProblem :=
  SERF.ofMap (B := cliqueProblem) (fun x => ⟨x.1, complGraph x.2.1, x.2.2⟩)
    (fun x => hasIndSet_iff_hasClique_compl x.2.1 x.2.2) 1
    (fun x => by show x.1 ≤ 1 * (x.1 + 1); omega) 1 1
    (fun x => by show x.1 * x.1 + 1 ≤ 1 * (x.1 * x.1 + 1) ^ 1; rw [pow_one, one_mul])

/-- **Vertex Cover `≤_SERF` Independent Set**: `G` has a cover of size `≤ s` iff it has an
independent set of size `N - s` (parameter preserved). -/
def vertexCoverToIndSet : SERFTo vertexCoverProblem indSetProblem :=
  SERF.ofMap (B := indSetProblem) (fun x => ⟨x.1, x.2.1, x.1 - x.2.2⟩)
    (fun x => hasVertexCover_iff_hasIndSet_sub x.2.1) 1
    (fun x => by show x.1 ≤ 1 * (x.1 + 1); omega) 1 1
    (fun x => by show x.1 * x.1 + 1 ≤ 1 * (x.1 * x.1 + 1) ^ 1; rw [pow_one, one_mul])

/-- The graph with two adjacent vertices. -/
def edgeGraph : SimpleGraphSpec 2 where
  adj u v := decide (u ≠ v)
  symm u v := by simp only [ne_comm]
  irrefl u := by simp

/-- The single-edge graph has no vertex cover with `0` vertices. -/
theorem not_hasVertexCover_edgeGraph : ¬ HasVertexCover edgeGraph 0 := by
  rintro ⟨C, hC, hcov⟩
  have hC0 : C = ∅ := card_eq_zero.1 (by omega)
  subst hC0
  have := hcov 0 1 (by decide)
  simp at this

/-- Independent Set to Vertex Cover: `(G, s) ↦ (G, N - s)` when `s ≤ N`, and a fixed
no-instance otherwise. -/
def indSetToVCMap : indSetProblem.Inst → vertexCoverProblem.Inst
  | ⟨N, G, s⟩ => if s ≤ N then ⟨N, G, N - s⟩ else ⟨2, edgeGraph, 0⟩

/-- The map `indSetToVCMap` on instances with `s ≤ N`. -/
theorem indSetToVCMap_of_le {N s : ℕ} (G : SimpleGraphSpec N) (h : s ≤ N) :
    indSetToVCMap ⟨N, G, s⟩ = ⟨N, G, N - s⟩ := by
  simp [indSetToVCMap, h]

/-- The map `indSetToVCMap` on instances with `s > N`. -/
theorem indSetToVCMap_of_not_le {N s : ℕ} (G : SimpleGraphSpec N) (h : ¬ s ≤ N) :
    indSetToVCMap ⟨N, G, s⟩ = ⟨2, edgeGraph, 0⟩ := by
  simp [indSetToVCMap, h]

/-- **Independent Set `≤_SERF` Vertex Cover.** -/
def indSetToVertexCover : SERFTo indSetProblem vertexCoverProblem :=
  SERF.ofMap (B := vertexCoverProblem) indSetToVCMap
    (by
      rintro ⟨N, G, s⟩
      show HasIndSet G s ↔ vertexCoverProblem.Yes (indSetToVCMap ⟨N, G, s⟩)
      by_cases h : s ≤ N
      · rw [indSetToVCMap_of_le G h]
        show HasIndSet G s ↔ HasVertexCover G (N - s)
        rw [hasVertexCover_iff_hasIndSet_sub, show N - (N - s) = s by omega]
      · rw [indSetToVCMap_of_not_le G h]
        show HasIndSet G s ↔ HasVertexCover edgeGraph 0
        exact ⟨fun hI => absurd (hasIndSet_le_n hI) h,
          fun hV => absurd hV not_hasVertexCover_edgeGraph⟩)
    2
    (by
      rintro ⟨N, G, s⟩
      simp only [indSetToVCMap]
      split_ifs
      · show N ≤ 2 * (N + 1); omega
      · show 2 ≤ 2 * (N + 1); omega)
    5 1
    (by
      rintro ⟨N, G, s⟩
      simp only [indSetToVCMap]
      split_ifs
      · show N * N + 1 ≤ 5 * (N * N + 1) ^ 1; rw [pow_one]; omega
      · show 2 * 2 + 1 ≤ 5 * (N * N + 1) ^ 1; rw [pow_one]; omega)

/-- `k`-Coloring: is `G` properly `k`-colorable? Parameter: number of vertices. -/
abbrev kColProblem (k : ℕ) : ParamProblem where
  Inst := Σ N : ℕ, SimpleGraphSpec N
  param x := x.1
  size x := x.1 * x.1
  Yes x := IsKColorable x.2 k

/-- Conversion of a published list-based literal to a literal of this development. -/
def convLit {N : ℕ} (l : PNP.PigeonholeTreeResolution.Lit N) : Lit N := ⟨l.var, l.sign⟩

/-- Conversion of a published list-based clause. -/
def convClause {N : ℕ} (c : PNP.PigeonholeTreeResolution.Clause N) : Clause N :=
  (c.map convLit).toFinset

/-- Conversion of a published list-based CNF formula. -/
def convCNF {N : ℕ} (F : PNP.PigeonholeTreeResolution.CNF N) : CNF N := (F.map convClause).toFinset

/-- The conversion preserves the semantics of CNF formulas. -/
theorem eval_iff_cnfHolds {N : ℕ} (F : PNP.PigeonholeTreeResolution.CNF N) (a : Assignment N) :
    PNP.PigeonholeTreeResolution.CNF.eval F a = true ↔ cnfHolds a (convCNF F) := by
  rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
  simp only [cnfHolds, convCNF, List.mem_toFinset, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall_congr' (fun c => imp_congr_right (fun _ => ?_))
  rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff]
  simp only [clauseHolds, convClause, List.mem_toFinset, List.mem_map,
    PNP.PigeonholeTreeResolution.Lit.eval, beq_iff_eq]
  constructor
  · rintro ⟨l, hl, h⟩
    exact ⟨convLit l, ⟨l, hl, rfl⟩, h⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l, hl, h⟩

/-- The converted `k`-coloring CNF is a `k`-CNF for `k ≥ 2`. -/
theorem kColorCNF_kcnf {N k : ℕ} (G : SimpleGraphSpec N) (hk : 2 ≤ k) :
    IsKCNF k (convCNF (kColorCNF G k)) := by
  intro C hC
  simp only [convCNF, List.mem_toFinset, List.mem_map] at hC
  obtain ⟨cl, hcl, rfl⟩ := hC
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  rcases (mem_kColorCNF_iff G k cl).mp hcl with ⟨v, rfl⟩ | ⟨u, v, c, _, _, rfl⟩
  · simp [colorTotalityClause, List.length_finRange]
  · exact le_trans (le_of_eq rfl) hk

/-- The number of edges is at most `N ^ 2`. -/
theorem length_orderedEdges_le {N : ℕ} (G : SimpleGraphSpec N) : (orderedEdges G).length ≤ N * N := by
  have := (nodup_orderedEdges G).length_le_card
  simpa [Fintype.card_prod, Fintype.card_fin] using this

/-- The `k`-coloring CNF has at most `N + N ^ 2 k` clauses. -/
theorem length_kColorCNF_le {N k : ℕ} (G : SimpleGraphSpec N) :
    (kColorCNF G k).length ≤ N + N * N * k := by
  have h1 : (kColorTotalityClauses N k).length = N := by
    simp [kColorTotalityClauses, List.length_finRange]
  have h2 : (kColorEdgeClauses G k).length ≤ N * N * k := by
    unfold kColorEdgeClauses
    rw [List.length_flatMap]
    have := List.sum_le_length_nsmul ((orderedEdges G).map
      (fun e => ((List.finRange k).map fun c => edgeConflictClause k e.1 e.2 c).length)) k
      (by intro x hx; obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx; simp [List.length_finRange])
    rw [List.length_map, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ (length_orderedEdges_le G))
  rw [PNP.GraphKColoringCNFCore.kColorCNF, List.length_append, h1]
  omega

/-- **`k`-Coloring `≤_SERF` `k`-SAT** for `k ≥ 2`: the published `k`-colorability CNF has `N k`
variables, linear in the number of vertices. -/
def kColToKSAT (k : ℕ) (hk : 2 ≤ k) : SERFTo (kColProblem k) (kSAT k) :=
  SERF.ofMap (B := kSAT k) (fun x => ⟨x.1 * k, convCNF (kColorCNF x.2 k), kColorCNF_kcnf x.2 hk⟩)
    (fun x => by
      show IsKColorable x.2 k ↔ Satisfiable (convCNF (kColorCNF x.2 k))
      rw [← kColorCNF_sat_iff_properColoring]
      exact exists_congr (fun a => eval_iff_cnfHolds _ a))
    k (fun x => by show x.1 * k ≤ k * (x.1 + 1); nlinarith) (2 * k + 2) 1
    (fun x => by
      show (convCNF (kColorCNF x.2 k)).card + x.1 * k + 1 ≤ (2 * k + 2) * (x.1 * x.1 + 1) ^ 1
      have h1 : (convCNF (kColorCNF x.2 k)).card ≤ (kColorCNF x.2 k).length := by
        refine (List.toFinset_card_le _).trans ?_
        rw [List.length_map]
      have h2 := length_kColorCNF_le (k := k) x.2
      have h3 : x.1 ≤ x.1 * x.1 + 1 := by nlinarith
      rw [pow_one]
      nlinarith)

end Graphs

/-! ## Section 9: `3`-SAT Reduces to Independent Set -/

section ThreeSATtoIndSet

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet HasIndSet hasIndSet_le_n)

variable {n : ℕ}

/-- The literal in slot `p` of clause `C` (slots beyond the width repeat the last literal; `d` is
a default used only for the empty clause). -/
def slotLit (d : Lit n) (C : Clause n) (p : ℕ) : Lit n := (C.sort).getD (min p (C.card - 1)) d

/-- Slot literals of a nonempty clause belong to it. -/
theorem slotLit_mem (d : Lit n) {C : Clause n} (hC : C.Nonempty) (p : ℕ) : slotLit d C p ∈ C := by
  have hpos := card_pos.2 hC
  have hlt : min p (C.card - 1) < (C.sort).length := by rw [length_sort]; omega
  unfold slotLit
  rw [List.getD_eq_getElem _ _ hlt]
  exact (mem_sort (· ≤ ·)).1 (List.getElem_mem hlt)

/-- Every literal of a clause of width `≤ 3` occupies one of the three slots. -/
theorem exists_slot (d : Lit n) {C : Clause n} (hC3 : C.card ≤ 3) {l : Lit n} (hl : l ∈ C) :
    ∃ p < 3, slotLit d C p = l := by
  obtain ⟨j, hj, hjl⟩ := List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hl)
  rw [length_sort] at hj
  refine ⟨j, by omega, ?_⟩
  unfold slotLit
  have hmin : min j (C.card - 1) = j := by omega
  rw [hmin, List.getD_eq_getElem _ _ (by rw [length_sort]; exact hj), hjl]

/-- Two literals clash when they are opposite literals of the same variable. -/
def Clash (l l' : Lit n) : Prop := l.var = l'.var ∧ l.val ≠ l'.val

/-- Clashing is decidable. -/
instance (l l' : Lit n) : Decidable (Clash l l') := by unfold Clash; infer_instance

/-- Clashing is symmetric. -/
theorem Clash.symm {l l' : Lit n} (h : Clash l l') : Clash l' l := ⟨h.1.symm, h.2.symm⟩

/-- The literal attached to vertex `u = 3 i + p` of the clause-occurrence graph. -/
def vertLit (d : Lit n) (cs : List (Clause n)) (u : Fin (3 * cs.length)) : Lit n :=
  slotLit d (cs.getD (u.1 / 3) ∅) (u.1 % 3)

/-- The clause-occurrence graph of a list of clauses: vertex `3 i + p` is slot `p` of clause `i`;
distinct vertices are adjacent when they belong to the same clause or carry clashing literals. -/
def satGraph (d : Lit n) (cs : List (Clause n)) : SimpleGraphSpec (3 * cs.length) where
  adj u v := decide (u ≠ v ∧ (u.1 / 3 = v.1 / 3 ∨ Clash (vertLit d cs u) (vertLit d cs v)))
  symm u v := by
    refine decide_eq_decide.2 ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, ?_⟩,
      fun ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, ?_⟩⟩
    · rcases h2 with h2 | h2
      · exact Or.inl h2.symm
      · exact Or.inr h2.symm
    · rcases h2 with h2 | h2
      · exact Or.inl h2.symm
      · exact Or.inr h2.symm
  irrefl u := by simp

/-- **Correctness of the clause-occurrence reduction.** A formula whose clauses are nonempty and
of width `≤ 3` is satisfiable iff its clause-occurrence graph has an independent set with one
vertex per clause. -/
theorem satisfiable_iff_hasIndSet (d : Lit n) {ψ : CNF n} (h3 : IsKCNF 3 ψ)
    (hne : ∀ C ∈ ψ, C.Nonempty) :
    Satisfiable ψ ↔ HasIndSet (satGraph d (clauseList ψ)) (clauseList ψ).length := by
  have hmem : ∀ C, C ∈ clauseList ψ ↔ C ∈ ψ := fun C => mem_clauseList
  generalize clauseList ψ = cs at hmem ⊢
  have hget : ∀ i (hi : i < cs.length), cs.getD i ∅ = cs[i] :=
    fun i hi => List.getD_eq_getElem _ _ hi
  have hmemψ : ∀ i (hi : i < cs.length), cs[i] ∈ ψ :=
    fun i hi => (hmem _).1 (List.getElem_mem hi)
  constructor
  · rintro ⟨σ, hσ⟩
    have hslot : ∀ i : Fin cs.length, ∃ p < 3,
        σ (slotLit d cs[i.1] p).var = (slotLit d cs[i.1] p).val := by
      intro i
      obtain ⟨l, hl, hσl⟩ := hσ _ (hmemψ i.1 i.2)
      obtain ⟨p, hp, hpl⟩ := exists_slot d (h3 _ (hmemψ i.1 i.2)) hl
      exact ⟨p, hp, by rw [hpl]; exact hσl⟩
    choose p hp hpσ using hslot
    let f : Fin cs.length → Fin (3 * cs.length) :=
      fun i => ⟨3 * i.1 + p i, by have := hp i; have := i.2; omega⟩
    have hfdiv : ∀ i, (f i).1 / 3 = i.1 := fun i => by simp only [f]; have := hp i; omega
    have hfmod : ∀ i, (f i).1 % 3 = p i := fun i => by simp only [f]; have := hp i; omega
    have hfinj : Function.Injective f := by
      intro i j hij
      have := congrArg (fun u : Fin (3 * cs.length) => u.1 / 3) hij
      simp only [hfdiv] at this
      exact Fin.ext this
    have hlit : ∀ i, vertLit d cs (f i) = slotLit d cs[i.1] (p i) := by
      intro i
      simp only [vertLit, hfdiv, hfmod, hget i.1 i.2]
    refine ⟨univ.image f, by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin], ?_⟩
    intro u hu v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hu
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    show decide _ = false
    rw [decide_eq_false_iff_not]
    rintro ⟨hne', hblock | hclash⟩
    · rw [hfdiv, hfdiv] at hblock
      exact hne' (congrArg f (Fin.ext hblock))
    · rw [hlit, hlit] at hclash
      have hi := hpσ i
      have hj := hpσ j
      rw [hclash.1] at hi
      exact hclash.2 (hi.symm.trans hj)
  · rintro ⟨S, hS, hind⟩
    have hadj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        ¬ (u.1 / 3 = v.1 / 3 ∨ Clash (vertLit d cs u) (vertLit d cs v)) := by
      intro u hu v hv huv h
      have := hind u hu v hv
      simp only [satGraph, decide_eq_false_iff_not] at this
      exact this ⟨huv, h⟩
    -- Every clause has a vertex in `S`.
    have hsurj : ∀ i < cs.length, ∃ v ∈ S, v.1 / 3 = i := by
      intro i hi
      have := surj_on_of_inj_on_of_card_le (s := S) (t := range cs.length)
        (fun v _ => v.1 / 3)
        (fun v _ => mem_range.2 (by have := v.2; omega))
        (fun u v hu hv huv => by
          by_contra hne'
          exact hadj u hu v hv hne' (Or.inl huv))
        (by rw [card_range, hS]) i (mem_range.2 hi)
      obtain ⟨v, hv, hveq⟩ := this
      exact ⟨v, hv, hveq.symm⟩
    refine ⟨fun x => decide (∃ v ∈ S, vertLit d cs v = ⟨x, true⟩), fun C hC => ?_⟩
    obtain ⟨i, hi, hCi⟩ := List.mem_iff_getElem.1 ((hmem C).2 hC)
    obtain ⟨v, hvS, hvi⟩ := hsurj i hi
    have hvlit : vertLit d cs v = slotLit d C (v.1 % 3) := by
      simp only [vertLit, hvi, hget i hi, hCi]
    refine ⟨vertLit d cs v, by rw [hvlit]; exact slotLit_mem d (hne C hC) _, ?_⟩
    cases hval : (vertLit d cs v).val with
    | true =>
      simp only [decide_eq_true_eq]
      refine ⟨v, hvS, ?_⟩
      rw [← hval]
    | false =>
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro w hwS hw
      have hwv : w ≠ v := by
        rintro rfl
        rw [hw] at hval
        simp at hval
      apply hadj w hwS v hvS hwv
      right
      rw [hw]
      exact ⟨rfl, by simp [hval]⟩

/-- The empty graph on no vertices. -/
def emptyGraph : SimpleGraphSpec 0 where
  adj u _ := u.elim0
  symm u _ := u.elim0
  irrefl u := u.elim0

/-- The reduction of a single formula to an Independent Set instance: a fixed no-instance if the
formula contains the empty clause, the trivial yes-instance if there are no variables (hence no
clauses), and the clause-occurrence graph with target `|ψ|` otherwise. -/
def satToIndSet (ψ : CNF n) : indSetProblem.Inst :=
  if ∅ ∈ ψ then ⟨0, emptyGraph, 1⟩
  else if hn : 0 < n then ⟨3 * (clauseList ψ).length, satGraph ⟨⟨0, hn⟩, true⟩ (clauseList ψ),
    (clauseList ψ).length⟩
  else ⟨0, emptyGraph, 0⟩

/-- `satToIndSet` on formulas containing the empty clause. -/
theorem satToIndSet_of_empty {ψ : CNF n} (h : ∅ ∈ ψ) : satToIndSet ψ = ⟨0, emptyGraph, 1⟩ := by
  simp [satToIndSet, h]

/-- `satToIndSet` on formulas without the empty clause, with at least one variable. -/
theorem satToIndSet_of_pos {ψ : CNF n} (h : ∅ ∉ ψ) (hn : 0 < n) :
    satToIndSet ψ = ⟨3 * (clauseList ψ).length, satGraph ⟨⟨0, hn⟩, true⟩ (clauseList ψ),
      (clauseList ψ).length⟩ := by
  simp [satToIndSet, h, hn]

/-- `satToIndSet` on formulas without the empty clause and without variables. -/
theorem satToIndSet_of_zero {ψ : CNF n} (h : ∅ ∉ ψ) (hn : ¬ 0 < n) :
    satToIndSet ψ = ⟨0, emptyGraph, 0⟩ := by
  simp [satToIndSet, h, hn]

/-- Correctness of `satToIndSet` on `3`-CNF formulas. -/
theorem satToIndSet_correct {ψ : CNF n} (h3 : IsKCNF 3 ψ) :
    Satisfiable ψ ↔ indSetProblem.Yes (satToIndSet ψ) := by
  by_cases hempty : ∅ ∈ ψ
  · rw [satToIndSet_of_empty hempty]
    show Satisfiable ψ ↔ HasIndSet emptyGraph 1
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨x, hx, -⟩ := hσ ∅ hempty
      simp at hx
    · intro hI
      exact absurd (hasIndSet_le_n hI) (by norm_num)
  · have hne : ∀ C ∈ ψ, C.Nonempty := fun C hC =>
      nonempty_iff_ne_empty.2 (fun h => hempty (h ▸ hC))
    by_cases hn : 0 < n
    · rw [satToIndSet_of_pos hempty hn]
      exact satisfiable_iff_hasIndSet _ h3 hne
    · rw [satToIndSet_of_zero hempty hn]
      show Satisfiable ψ ↔ HasIndSet emptyGraph 0
      have hψ : ψ = ∅ := by
        apply eq_empty_of_forall_notMem
        intro C hC
        obtain ⟨l, -⟩ := hne C hC
        exact hn (lt_of_le_of_lt (Nat.zero_le _) l.var.2)
      refine ⟨fun _ => ⟨∅, card_empty, fun u => u.elim0⟩, fun _ => ⟨fun _ => false, ?_⟩⟩
      rw [hψ]
      intro C hC
      simp at hC

/-- Parameter of `satToIndSet`: at most three vertices per clause. -/
theorem satToIndSet_param_le (ψ : CNF n) : indSetProblem.param (satToIndSet ψ) ≤ 3 * ψ.card := by
  unfold satToIndSet
  split_ifs
  · exact Nat.zero_le _
  · show 3 * (clauseList ψ).length ≤ 3 * ψ.card
    rw [length_clauseList]
  · exact Nat.zero_le _

/-- **`3`-SAT `≤_SERF` Independent Set.** Sparsify with `ε = 1 / d`, then build the
clause-occurrence graph of each leaf; the number of vertices is at most `3 (C(3, d) + 1)(n + 1)`. -/
def threeSATtoIndSet : SERFTo (kSAT 3) indSetProblem where
  red d x := (ipzSparsify 3 d x.2.1).map satToIndSet
  correct d x := by
    show Satisfiable x.2.1 ↔ _
    rw [ipz_sparsify_sat_iff 3 d x.2.1]
    simp only [List.mem_map]
    constructor
    · rintro ⟨ψ, hψ, hsat⟩
      exact ⟨_, ⟨ψ, hψ, rfl⟩, (satToIndSet_correct (leaf_sparse x.2.2 hψ).1).1 hsat⟩
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, hsat⟩
      exact ⟨ψ, hψ, (satToIndSet_correct (leaf_sparse x.2.2 hψ).1).2 hsat⟩
  count_le d hd := ⟨1, fun x => by
    rw [List.length_map, one_mul]
    exact ipz_sparsify_length 3 d hd x.2.1 x.2.2⟩
  blowup d := 3 * (ipzClauseConst 3 d + 1)
  param_le d x y hy := by
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hy
    have h1 := satToIndSet_param_le ψ
    have h2 := (leaf_sparse x.2.2 hψ).2
    calc indSetProblem.param (satToIndSet ψ) ≤ 3 * ψ.card := h1
      _ ≤ 3 * ((ipzClauseConst 3 d + 1) * (x.1 + 1)) := Nat.mul_le_mul_left _ h2
      _ = 3 * (ipzClauseConst 3 d + 1) * ((kSAT 3).param x + 1) := by ring
  size_le d := ⟨9 * (ipzClauseConst 3 d + 1) ^ 2 + 1, 2, fun x y hy => by
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hy
    have h1 := satToIndSet_param_le ψ
    have h2 := (leaf_sparse x.2.2 hψ).2
    show indSetProblem.param (satToIndSet ψ) * indSetProblem.param (satToIndSet ψ) + 1 ≤
      (9 * (ipzClauseConst 3 d + 1) ^ 2 + 1) * (x.2.1.card + x.1 + 1) ^ 2
    set N := indSetProblem.param (satToIndSet ψ)
    set C := ipzClauseConst 3 d + 1
    have hN : N ≤ 3 * C * (x.2.1.card + x.1 + 1) := by
      calc N ≤ 3 * ψ.card := h1
        _ ≤ 3 * (C * (x.1 + 1)) := Nat.mul_le_mul_left _ h2
        _ ≤ 3 * (C * (x.2.1.card + x.1 + 1)) := by
            apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; omega
        _ = 3 * C * (x.2.1.card + x.1 + 1) := by ring
    have hNN : N * N ≤ (3 * C * (x.2.1.card + x.1 + 1)) * (3 * C * (x.2.1.card + x.1 + 1)) :=
      Nat.mul_le_mul hN hN
    have h1' : 1 ≤ (x.2.1.card + x.1 + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith⟩

/-- **ETH lower bound for Independent Set**: under ETH, Independent Set is not sub-exponential
in the number of vertices (given an efficient implementation of `threeSATtoIndSet`). -/
theorem not_subExp_indSet_of_eth (M : TimeModel) (hR : threeSATtoIndSet.Efficient M) (h : ETH M) :
    ¬ SubExp M indSetProblem :=
  fun hIS => h (subExp_of_serf M _ hR (fun _ => hIS))

/-- **ETH lower bounds for Vertex Cover and Clique** (given efficient implementations of the
reductions). -/
theorem not_subExp_vc_clique_of_eth (M : TimeModel) (hR : threeSATtoIndSet.Efficient M)
    (hVC : indSetToVertexCover.Efficient M) (hCl : indSetToClique.Efficient M) (h : ETH M) :
    ¬ SubExp M vertexCoverProblem ∧ ¬ SubExp M cliqueProblem :=
  ⟨fun hV => not_subExp_indSet_of_eth M hR h (subExp_of_serf M _ hVC (fun _ => hV)),
    fun hC => not_subExp_indSet_of_eth M hR h (subExp_of_serf M _ hCl (fun _ => hC))⟩

end ThreeSATtoIndSet

end PNP.IPZSERFReductionsAndETHSETH
