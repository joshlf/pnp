/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Computability.NFA
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import PNP.Schutz61HankelMinimalRepCore
import PNP.Schutz61WeightedAutomataCore

/-!
# Decidable WFA Equivalence over `ℚ` and the Kleene–Schützenberger Theorem

This module formalizes the two remaining landmark results of M. P. Schützenberger (1961),
*"On the definition of a family of automata"*, *Information and Control* **4**(2–3):245–270,
`doi:10.1016/s0019-9958(61)80020-x`, together with sharpness and non-field contrast witnesses:

1. **Flagship Theorem 2 (Schützenberger's Decidable WFA Equivalence over `ℚ`):**
   - Sharp bounded-length criterion over any field `K`:
     `wfaSeries A = wfaSeries B ↔ ∀ w, w.length < n₁ + n₂ → wfaSeries A w = wfaSeries B w`
     (`wfaSeries_eq_iff_lt`).
   - Computable forward Krylov / BFS Gaussian-elimination basis algorithm (`decideWFAEquivOn`),
     terminating in at most `(n₁ + n₂) * |alphabet| + 1` steps with exact soundness and completeness
     `decideWFAEquivOn alphabet A B = true ↔ wfaSeries A = wfaSeries B` (`decideWFAEquivOn_iff`).
2. **Flagship Theorem 3 (Kleene–Schützenberger Theorem):**
   - Bidirectional equivalence between rational formal power series (`IsRationalSeries`, generated
     by constants, letters, scalar multiples, `+`, Cauchy `·`, and proper `*`) and `WFA`-recognizable
     series (`IsRecognizableSeries`) over any finite alphabet and field `K`
     (`kleene_schutzenberger_theorem`), also linked to finite Hankel rank.
3. **Sharpness, Kernel-Checked Witnesses, and Non-Field Contrast:**
   - Non-rationality of `{ a^n b^n }` (`anbnSeries_not_recognizable`, `anbnSeries_not_rational`) via
     unbounded identity Hankel submatrices.
   - Kernel-checked concrete `ℚ`-`WFA` equivalence (2-state vs. 3-state), non-equivalence, and
     `decide`-verified evaluation witnesses.
   - Exact contrast with Boolean NFA ambiguity (`nfa_equiv_strictly_coarser_than_wfa`) and tropical
     `(min, +)` automata (`minCountSeries_not_rational`: `min(#false, #true)` is computed by a
     2-state tropical automaton yet has infinite `ℚ`-Hankel rank via an explicit invertible
     Cholesky-factored `k × k` Hankel submatrix `min(i + 1, j + 1)`).
-/

namespace PNP.Schutz61EquivAndKleeneTheorem

open scoped Matrix BigOperators
open PNP.Schutz61WeightedAutomataCore
open PNP.Schutz61HankelMinimalRepCore

/-! ## Section 1: Bounded-Length Equivalence Theorem over Any Field `K` -/

/-- The `K`-linear span of all forward state vectors `A.stateVec w` with `w.length ≤ k`. -/
def reachSubspaceUpTo {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) (k : ℕ) :
    Submodule K (Fin n → K) :=
  Submodule.span K { v | ∃ w : List α, w.length ≤ k ∧ A.stateVec w = v }

/-- `reachSubspaceUpTo A` is monotone in the length bound `k`. -/
theorem reachSubspaceUpTo_mono {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    reachSubspaceUpTo A k₁ ≤ reachSubspaceUpTo A k₂ := by
  apply Submodule.span_mono
  rintro v ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans h, rfl⟩

/-- If `reachSubspaceUpTo A (k + 1) = reachSubspaceUpTo A k`, then `reachSubspaceUpTo A k` is
invariant under right-multiplication by every transition matrix `A.trans a`. -/
theorem reachSubspaceUpTo_closed_of_eq {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) {k : ℕ}
    (heq : reachSubspaceUpTo A (k + 1) = reachSubspaceUpTo A k)
    {v : Fin n → K} (hv : v ∈ reachSubspaceUpTo A k) (a : α) :
    v ᵥ* A.trans a ∈ reachSubspaceUpTo A k := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, hw, rfl⟩
    rw [← heq]
    apply Submodule.subset_span
    refine ⟨w ++ [a], ?_, WFA.stateVec_concat A w a⟩
    simp only [List.length_append, List.length_singleton]
    omega
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_vecMul]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [Matrix.smul_vecMul]
    exact Submodule.smul_mem _ c hx

/-- Any submodule containing `A.init` and closed under right-multiplication by `A.trans a` contains
every forward state vector `A.stateVec w`. -/
theorem stateVec_mem_of_closed {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n)
    {V : Submodule K (Fin n → K)}
    (hinit : A.init ∈ V)
    (hclosed : ∀ v ∈ V, ∀ a : α, v ᵥ* A.trans a ∈ V) (w : List α) :
    A.stateVec w ∈ V := by
  induction w using List.reverseRecOn with
  | nil => simpa using hinit
  | append_singleton u a ih =>
      rw [WFA.stateVec_concat]
      exact hclosed _ ih a

private theorem exists_stabilizing_step {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n)
    (hinit : A.init ≠ 0) :
    ∃ k < n, reachSubspaceUpTo A (k + 1) = reachSubspaceUpTo A k := by
  by_contra hno
  have hstrict : ∀ k < n, reachSubspaceUpTo A k < reachSubspaceUpTo A (k + 1) := by
    intro k hk
    have hle := reachSubspaceUpTo_mono A (Nat.le_succ k)
    exact lt_of_le_of_ne hle (fun heq => hno ⟨k, hk, heq.symm⟩)
  have h0 : 1 ≤ Module.finrank K (reachSubspaceUpTo A 0) := by
    have hne : reachSubspaceUpTo A 0 ≠ ⊥ := by
      intro hbot
      have hmem : A.init ∈ reachSubspaceUpTo A 0 := by
        apply Submodule.subset_span
        exact ⟨[], Nat.le_refl 0, WFA.stateVec_nil A⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hinit hmem
    have hpos : Module.finrank K (reachSubspaceUpTo A 0) ≠ 0 := by
      intro hz
      exact hne (Submodule.finrank_eq_zero.mp hz)
    omega
  have hgrow : ∀ k ≤ n, k + 1 ≤ Module.finrank K (reachSubspaceUpTo A k) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
        intro hk
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
        have hprev := ih (by omega)
        omega
  have htop := hgrow n (le_refl n)
  have hbound : Module.finrank K (reachSubspaceUpTo A n) ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (reachSubspaceUpTo A n)
  omega

/-- Every forward state vector `A.stateVec w` lies in the span of forward state vectors of words
strictly shorter than `n`. -/
theorem stateVec_mem_span_lt {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) (w : List α) :
    A.stateVec w ∈ Submodule.span K { v | ∃ u : List α, u.length < n ∧ A.stateVec u = v } := by
  by_cases hinit : A.init = 0
  · have hzero : A.stateVec w = 0 := by
      simp [WFA.stateVec, hinit]
    rw [hzero]
    exact Submodule.zero_mem _
  · obtain ⟨k, hkn, hstab⟩ := exists_stabilizing_step A hinit
    have hmem : A.stateVec w ∈ reachSubspaceUpTo A k :=
      stateVec_mem_of_closed A
        (Submodule.subset_span (show A.init ∈ { v | ∃ w : List α, w.length ≤ k ∧ A.stateVec w = v } from
          ⟨[], Nat.zero_le k, WFA.stateVec_nil A⟩))
        (fun _ hv a => reachSubspaceUpTo_closed_of_eq A hstab hv a)
        w
    have hle : reachSubspaceUpTo A k ≤
        Submodule.span K { v | ∃ u : List α, u.length < n ∧ A.stateVec u = v } := by
      apply Submodule.span_mono
      rintro v ⟨u, hu, rfl⟩
      exact ⟨u, lt_of_le_of_lt hu hkn, rfl⟩
    exact hle hmem

/-- A `WFA` of dimension `n` realizes the zero series iff it vanishes on all words of length `< n`. -/
theorem wfaSeries_eq_zero_iff_lt {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) :
    wfaSeries A = seriesZero ↔ ∀ w : List α, w.length < n → wfaSeries A w = 0 := by
  constructor
  · intro h w _
    rw [h]
    rfl
  · intro hlt
    funext w
    have hmem := stateVec_mem_span_lt A w
    change dotProduct (A.stateVec w) A.final = 0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨u, hu, rfl⟩
      exact hlt u hu
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_dotProduct, hx, smul_zero]

/-- **Bounded-Length Equivalence Theorem (`wfaSeries_eq_iff_lt`):**
Two `WFA`s `A` (dimension `n₁`) and `B` (dimension `n₂`) over any field `K` realize the same formal
power series if and only if they agree on all words of length `< n₁ + n₂`. -/
theorem wfaSeries_eq_iff_lt {α K : Type*} [Field K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) :
    wfaSeries A = wfaSeries B ↔ ∀ w : List α, w.length < n₁ + n₂ → wfaSeries A w = wfaSeries B w := by
  have hdiff : wfaSeries A = wfaSeries B ↔ wfaSeries (wfaSub A B) = seriesZero := by
    constructor
    · intro h
      funext w
      simp [wfaSub_series, seriesSub, seriesZero, h]
    · intro h
      funext w
      have hw := congrFun h w
      simp only [wfaSub_series, seriesSub, seriesZero, sub_eq_zero] at hw
      exact hw
  rw [hdiff, wfaSeries_eq_zero_iff_lt]
  constructor
  · intro h w hw
    have h0 := h w hw
    simp only [wfaSub_series, seriesSub, sub_eq_zero] at h0
    exact h0
  · intro h w hw
    simp only [wfaSub_series, seriesSub, sub_eq_zero]
    exact h w hw

/-! ## Section 2: Computable Krylov / BFS Echelon Equivalence Algorithm -/

/-- Sifting Gaussian reduction of a vector `v : Fin N → K` against an ordered pivot-echelon basis. -/
def siftingReduce {K : Type*} [Field K] {N : ℕ}
    (basis : List (Fin N × (Fin N → K))) (v : Fin N → K) : Fin N → K :=
  basis.foldl (fun acc pr => fun j => acc j - acc pr.1 * pr.2 j) v

/-- Finds the first coordinate `j : Fin N` at which `v j ≠ 0`, or `none` if `v = 0`. -/
def firstNonzero {K : Type*} [Zero K] [DecidableEq K] {N : ℕ} (v : Fin N → K) : Option (Fin N) :=
  (List.finRange N).find? (fun j => decide (v j ≠ 0))

/-- Invariant of an ordered monic echelon basis: every basis vector has `1` at its pivot, all pivots
are distinct, and every later basis vector vanishes at all earlier pivots. -/
def IsEchelonBasis {K : Type*} [Field K] {N : ℕ} (basis : List (Fin N × (Fin N → K))) : Prop :=
  (∀ pr ∈ basis, pr.2 pr.1 = 1) ∧
  (basis.map Prod.fst).Nodup ∧
  basis.Pairwise (fun pr₁ pr₂ => pr₂.2 pr₁.1 = 0)

/-- Computable `List.finRange`-based dot product for kernel reduction (`fastDot u v = dotProduct u v`). -/
def fastDot {K : Type*} [Add K] [Mul K] [Zero K] {N : ℕ} (u v : Fin N → K) : K :=
  (List.finRange N).foldl (fun acc i => acc + u i * v i) 0

/-- Computable `List.finRange`-based row-vector-matrix product (`fastVecMul v M = v ᵥ* M`). -/
def fastVecMul {K : Type*} [Add K] [Mul K] [Zero K] {N : ℕ}
    (v : Fin N → K) (M : Matrix (Fin N) (Fin N) K) : Fin N → K :=
  fun j => fastDot v (fun i => M i j)

private theorem foldl_add_eq_sum {K α : Type*} [AddCommMonoid K] (f : α → K) (l : List α) (a : K) :
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

/-- `fastDot` coincides extensionally with `dotProduct`. -/
theorem fastDot_eq_dotProduct {K : Type*} [Semiring K] {N : ℕ} (u v : Fin N → K) :
    fastDot u v = dotProduct u v := by
  unfold fastDot dotProduct
  rw [foldl_add_eq_sum, zero_add]
  have huniv : (Finset.univ : Finset (Fin N)) = (List.finRange N).toFinset := by
    ext i
    simp
  rw [huniv, List.sum_toFinset _ (List.nodup_finRange N)]

/-- `fastVecMul` coincides extensionally with `Matrix.vecMul`. -/
theorem fastVecMul_eq_vecMul {K : Type*} [Semiring K] {N : ℕ}
    (v : Fin N → K) (M : Matrix (Fin N) (Fin N) K) :
    fastVecMul v M = v ᵥ* M := by
  funext j
  exact fastDot_eq_dotProduct v (fun i => M i j)

/-- The `K`-linear span of the vectors stored in an echelon basis list. -/
def basisSpan {K : Type*} [Field K] {N : ℕ} (basis : List (Fin N × (Fin N → K))) :
    Submodule K (Fin N → K) :=
  Submodule.span K { x | x ∈ basis.map Prod.snd }

/-- The `K`-linear span of a list of vectors. -/
def vecListSpan {K : Type*} [Field K] {N : ℕ} (vs : List (Fin N → K)) :
    Submodule K (Fin N → K) :=
  Submodule.span K { x | x ∈ vs }

/-- One-step sifting preserves membership modulo `basisSpan`. -/
theorem siftingReduce_sub_mem_span {K : Type*} [Field K] {N : ℕ}
    (basis : List (Fin N × (Fin N → K))) (v : Fin N → K) :
    v - siftingReduce basis v ∈ basisSpan basis := by
  induction basis generalizing v with
  | nil =>
      simp [siftingReduce]
  | cons pr rest ih =>
      let v₁ : Fin N → K := fun j => v j - v pr.1 * pr.2 j
      have h1 : v - v₁ = v pr.1 • pr.2 := by
        funext j
        simp [v₁]
      have hstep : siftingReduce (pr :: rest) v = siftingReduce rest v₁ := rfl
      rw [hstep]
      have hsplit : v - siftingReduce rest v₁ = (v - v₁) + (v₁ - siftingReduce rest v₁) := by
        abel
      rw [hsplit]
      apply Submodule.add_mem
      · rw [h1]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact List.mem_cons_self ..
      · have hle : basisSpan rest ≤ basisSpan (pr :: rest) := by
          apply Submodule.span_mono
          intro x hx
          exact List.mem_cons_of_mem _ hx
        exact hle (ih v₁)

private theorem siftingReduce_preserves_zero_coord {K : Type*} [Field K] {N : ℕ}
    (basis : List (Fin N × (Fin N → K))) (p : Fin N) (v : Fin N → K)
    (hbasis : ∀ pr ∈ basis, pr.2 p = 0) :
    siftingReduce basis v p = v p := by
  induction basis generalizing v with
  | nil => rfl
  | cons pr rest ih =>
      have hpr : pr.2 p = 0 := hbasis pr (List.mem_cons_self ..)
      have hrest : ∀ pr' ∈ rest, pr'.2 p = 0 := fun pr' hmem =>
        hbasis pr' (List.mem_cons_of_mem _ hmem)
      change siftingReduce rest (fun j => v j - v pr.1 * pr.2 j) p = v p
      rw [ih _ hrest, hpr, mul_zero, sub_zero]

/-- After sifting `v` against a valid echelon basis, the residual vanishes at every basis pivot. -/
theorem siftingReduce_eq_zero_at_pivots {K : Type*} [Field K] {N : ℕ}
    {basis : List (Fin N × (Fin N → K))} (hE : IsEchelonBasis basis) (v : Fin N → K) :
    ∀ pr ∈ basis, siftingReduce basis v pr.1 = 0 := by
  induction basis generalizing v with
  | nil => intro pr hmem; cases hmem
  | cons pr₀ rest ih =>
      rcases hE with ⟨hones, hnodup, hpw⟩
      rw [List.pairwise_cons] at hpw
      have hErest : IsEchelonBasis rest :=
        ⟨fun pr hmem => hones pr (List.mem_cons_of_mem _ hmem),
         (List.nodup_cons.mp (by simpa using hnodup)).2,
         hpw.2⟩
      let v₁ : Fin N → K := fun j => v j - v pr₀.1 * pr₀.2 j
      have hv₁0 : v₁ pr₀.1 = 0 := by
        simp [v₁, hones pr₀ (List.mem_cons_self ..)]
      intro pr hmem
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · change siftingReduce rest v₁ pr.1 = 0
        rw [siftingReduce_preserves_zero_coord rest pr.1 v₁ hpw.1, hv₁0]
      · exact ih hErest v₁ pr hmem_rest

private theorem firstNonzero_eq_none_iff {K : Type*} [Zero K] [DecidableEq K] {N : ℕ}
    (v : Fin N → K) :
    firstNonzero v = none ↔ v = 0 := by
  simp only [firstNonzero, List.find?_eq_none, List.mem_finRange, true_implies,
    decide_eq_true_eq, not_not]
  exact ⟨fun h => funext h, fun h j => by simp [h]⟩

private theorem firstNonzero_eq_some_ne_zero {K : Type*} [Zero K] [DecidableEq K] {N : ℕ}
    {v : Fin N → K} {p : Fin N} (h : firstNonzero v = some p) :
    v p ≠ 0 := by
  have hpred := List.find?_some h
  simpa using hpred

/-- Every valid echelon basis in `Fin N → K` has length at most `N`. -/
theorem isEchelonBasis_length_le {K : Type*} [Field K] {N : ℕ}
    {basis : List (Fin N × (Fin N → K))} (hE : IsEchelonBasis basis) :
    basis.length ≤ N := by
  have hnodup : (basis.map Prod.fst).Nodup := hE.2.1
  have hcard : (basis.map Prod.fst).toFinset.card = (basis.map Prod.fst).length :=
    List.toFinset_card_of_nodup hnodup
  have hle : (basis.map Prod.fst).toFinset.card ≤ Fintype.card (Fin N) :=
    Finset.card_le_univ _
  simp only [List.length_map, Fintype.card_fin] at hcard hle
  omega

/-- Forward Krylov / BFS echelon-basis exploration over an explicit finite alphabet list. -/
def krylovBFS {α K : Type*} [Field K] [DecidableEq K] {N : ℕ}
    (alphabet : List α) (D : WFA α K N) :
    ℕ → List (Fin N × (Fin N → K)) → List (Fin N → K) → List (Fin N × (Fin N → K))
  | 0, basis, _ => basis
  | _ + 1, basis, [] => basis
  | fuel + 1, basis, v :: rest =>
      let r := siftingReduce basis v
      match firstNonzero r with
      | none => krylovBFS alphabet D fuel basis rest
      | some p =>
          let rNorm : Fin N → K := fun j => (r p)⁻¹ * r j
          let nextVecs := alphabet.map (fun a => fastVecMul rNorm (D.trans a))
          krylovBFS alphabet D fuel (basis ++ [(p, rNorm)]) (rest ++ nextVecs)

/-- Computes a complete echelon basis of the reachable subspace `span { D.stateVec w | w : List α }`
in at most `N * alphabet.length + 1` steps. -/
def krylovBasis {α K : Type*} [Field K] [DecidableEq K] {N : ℕ}
    (alphabet : List α) (D : WFA α K N) : List (Fin N × (Fin N → K)) :=
  krylovBFS alphabet D (N * alphabet.length + 1) [] [D.init]

/-- Decides whether `wfaSeries D = seriesZero` by checking orthogonality of `krylovBasis` to
`D.final`. -/
def decideWFAZeroOn {α K : Type*} [Field K] [DecidableEq K] {N : ℕ}
    (alphabet : List α) (D : WFA α K N) : Bool :=
  (krylovBasis alphabet D).all (fun pr => decide (fastDot pr.2 D.final = 0))

/-- Computable direct-index difference `WFA` of dimension `n₁ + n₂` (coincides with `wfaSub A B`
while reducing directly inside the Lean kernel). -/
def wfaSubFast {α K : Type*} [Ring K] {n₁ n₂ : ℕ} (A : WFA α K n₁) (B : WFA α K n₂) :
    WFA α K (n₁ + n₂) where
  init := fun k => if h : k.1 < n₁ then A.init ⟨k.1, h⟩ else -B.init ⟨k.1 - n₁, by omega⟩
  trans := fun a k₁ k₂ =>
    if h₁ : k₁.1 < n₁ then
      if h₂ : k₂.1 < n₁ then A.trans a ⟨k₁.1, h₁⟩ ⟨k₂.1, h₂⟩ else 0
    else
      if _ : k₂.1 < n₁ then 0 else B.trans a ⟨k₁.1 - n₁, by omega⟩ ⟨k₂.1 - n₁, by omega⟩
  final := fun k => if h : k.1 < n₁ then A.final ⟨k.1, h⟩ else B.final ⟨k.1 - n₁, by omega⟩

private theorem wfaSubFast_eq_wfaSub {α K : Type*} [Ring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) :
    wfaSubFast A B = wfaSub A B := by
  have hsymm_lt : ∀ (k : Fin (n₁ + n₂)) (h : k.1 < n₁),
      finSumFinEquiv.symm k = Sum.inl ⟨k.1, h⟩ := by
    intro k h
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp
  have hsymm_ge : ∀ (k : Fin (n₁ + n₂)) (h : ¬ k.1 < n₁),
      finSumFinEquiv.symm k = Sum.inr ⟨k.1 - n₁, by omega⟩ := by
    intro k h
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
    omega
  cases A; cases B
  unfold wfaSubFast wfaSub wfaAdd wfaSmul
  congr 1
  · funext k
    by_cases h : k.1 < n₁
    · simp [h, hsymm_lt k h]
    · simp [h, hsymm_ge k h]
  · funext a k₁ k₂
    by_cases h₁ : k₁.1 < n₁ <;> by_cases h₂ : k₂.1 < n₁
    · simp [h₁, h₂, hsymm_lt k₁ h₁, hsymm_lt k₂ h₂]
    · simp [h₁, h₂, hsymm_lt k₁ h₁, hsymm_ge k₂ h₂]
    · simp [h₁, h₂, hsymm_ge k₁ h₁, hsymm_lt k₂ h₂]
    · simp [h₁, h₂, hsymm_ge k₁ h₁, hsymm_ge k₂ h₂]
  · funext k
    by_cases h : k.1 < n₁
    · simp [h, hsymm_lt k h]
    · simp [h, hsymm_ge k h]

/-- **Schützenberger's Computable WFA Equivalence Procedure (`decideWFAEquivOn`):**
Decides `wfaSeries A = wfaSeries B` over any decidable field `K` (including `ℚ`) by Krylov BFS
Gaussian elimination on the difference automaton `wfaSubFast A B` of dimension `n₁ + n₂`. -/
def decideWFAEquivOn {α K : Type*} [Field K] [DecidableEq K] {n₁ n₂ : ℕ}
    (alphabet : List α) (A : WFA α K n₁) (B : WFA α K n₂) : Bool :=
  decideWFAZeroOn alphabet (wfaSubFast A B)

private def reachSpan {α K : Type*} [Field K] {N : ℕ} (D : WFA α K N) :
    Submodule K (Fin N → K) :=
  Submodule.span K (Set.range D.stateVec)

private theorem reachSpan_closed {α K : Type*} [Field K] {N : ℕ} (D : WFA α K N)
    {v : Fin N → K} (hv : v ∈ reachSpan D) (a : α) :
    v ᵥ* D.trans a ∈ reachSpan D := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, rfl⟩
    rw [← WFA.stateVec_concat]
    exact Submodule.subset_span ⟨w ++ [a], rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_vecMul]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [Matrix.smul_vecMul]
    exact Submodule.smul_mem _ c hx

private theorem basisSpan_append_single {K : Type*} [Field K] {N : ℕ}
    (basis : List (Fin N × (Fin N → K))) (p : Fin N) (r : Fin N → K) :
    basisSpan (basis ++ [(p, r)]) = basisSpan basis ⊔ Submodule.span K {r} := by
  have hset : { x : Fin N → K | x ∈ (basis ++ [(p, r)]).map Prod.snd } =
      { x | x ∈ basis.map Prod.snd } ∪ {r} := by
    ext x
    simp [or_comm]
  simp only [basisSpan, hset, Submodule.span_union]

private theorem vecListSpan_cons {K : Type*} [Field K] {N : ℕ}
    (v : Fin N → K) (rest : List (Fin N → K)) :
    vecListSpan (v :: rest) = Submodule.span K {v} ⊔ vecListSpan rest := by
  have hset : { x : Fin N → K | x ∈ v :: rest } = {v} ∪ { x | x ∈ rest } := by
    ext x
    simp
  simp only [vecListSpan, hset, Submodule.span_union]

private theorem vecListSpan_append {K : Type*} [Field K] {N : ℕ}
    (xs ys : List (Fin N → K)) :
    vecListSpan (xs ++ ys) = vecListSpan xs ⊔ vecListSpan ys := by
  have hset : { x : Fin N → K | x ∈ xs ++ ys } = { x | x ∈ xs } ∪ { x | x ∈ ys } := by
    ext x
    simp
  simp only [vecListSpan, hset, Submodule.span_union]

private theorem krylovBFS_spec {α K : Type*} [Field K] [DecidableEq K] {N : ℕ}
    (alphabet : List α) (halph : ∀ a : α, a ∈ alphabet) (D : WFA α K N) :
    ∀ (fuel : ℕ) (basis : List (Fin N × (Fin N → K))) (queue : List (Fin N → K)),
      IsEchelonBasis basis →
      (N - basis.length) * alphabet.length + queue.length ≤ fuel →
      basisSpan basis ≤ reachSpan D →
      vecListSpan queue ≤ reachSpan D →
      D.init ∈ basisSpan basis ⊔ vecListSpan queue →
      (∀ pr ∈ basis, ∀ a ∈ alphabet, pr.2 ᵥ* D.trans a ∈ basisSpan basis ⊔ vecListSpan queue) →
      basisSpan (krylovBFS alphabet D fuel basis queue) = reachSpan D := by
  intro fuel
  induction fuel with
  | zero =>
      intro basis queue _ hfuel hB_le _ hinit hclosed
      have hq : queue = [] := by
        cases queue with
        | nil => rfl
        | cons _ _ => simp at hfuel
      subst hq
      have hqbot : vecListSpan ([] : List (Fin N → K)) = ⊥ := by
        simp [vecListSpan]
      rw [hqbot, sup_bot_eq] at hinit hclosed
      simp only [krylovBFS]
      apply le_antisymm hB_le
      rw [reachSpan, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      refine stateVec_mem_of_closed D hinit (fun v hv a => ?_) w
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro x hx
        change x ∈ basis.map Prod.snd at hx
        rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩
        exact hclosed pr hpr a (halph a)
      · simp
      · intro x y _ _ hx hy
        rw [Matrix.add_vecMul]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [Matrix.smul_vecMul]
        exact Submodule.smul_mem _ c hx
  | succ fuel ih =>
      intro basis queue hE hfuel hB_le hQ_le hinit hclosed
      cases queue with
      | nil =>
          have hqbot : vecListSpan ([] : List (Fin N → K)) = ⊥ := by
            simp [vecListSpan]
          rw [hqbot, sup_bot_eq] at hinit hclosed
          simp only [krylovBFS]
          apply le_antisymm hB_le
          rw [reachSpan, Submodule.span_le]
          rintro _ ⟨w, rfl⟩
          refine stateVec_mem_of_closed D hinit (fun v hv a => ?_) w
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · intro x hx
            change x ∈ basis.map Prod.snd at hx
            rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩
            exact hclosed pr hpr a (halph a)
          · simp
          · intro x y _ _ hx hy
            rw [Matrix.add_vecMul]
            exact Submodule.add_mem _ hx hy
          · intro c x _ hx
            rw [Matrix.smul_vecMul]
            exact Submodule.smul_mem _ c hx
      | cons v rest =>
          simp only [krylovBFS]
          set r := siftingReduce basis v with hr_def
          have hv_sub : v - r ∈ basisSpan basis := siftingReduce_sub_mem_span basis v
          have hv_reach : v ∈ reachSpan D :=
            hQ_le (Submodule.subset_span (List.mem_cons_self ..))
          have hrest_reach : vecListSpan rest ≤ reachSpan D := by
            rw [vecListSpan_cons] at hQ_le
            exact le_trans le_sup_right hQ_le
          cases hfn : firstNonzero r with
          | none =>
              have hr0 : r = 0 := (firstNonzero_eq_none_iff r).mp hfn
              have hv_in_B : v ∈ basisSpan basis := by
                simpa [hr0] using hv_sub
              have hsup_eq : basisSpan basis ⊔ vecListSpan (v :: rest) =
                  basisSpan basis ⊔ vecListSpan rest := by
                rw [vecListSpan_cons, ← sup_assoc]
                congr 1
                rw [sup_eq_left, Submodule.span_singleton_le_iff_mem]
                exact hv_in_B
              rw [hsup_eq] at hinit
              have hclosed' : ∀ pr ∈ basis, ∀ a ∈ alphabet,
                  pr.2 ᵥ* D.trans a ∈ basisSpan basis ⊔ vecListSpan rest := by
                intro pr hpr a ha
                rw [← hsup_eq]
                exact hclosed pr hpr a ha
              have hfuel' : (N - basis.length) * alphabet.length + rest.length ≤ fuel := by
                simp only [List.length_cons] at hfuel
                omega
              exact ih basis rest hE hfuel' hB_le hrest_reach hinit hclosed'
          | some p =>
              have hrp_ne : r p ≠ 0 := firstNonzero_eq_some_ne_zero hfn
              let rNorm : Fin N → K := fun j => (r p)⁻¹ * r j
              let nextVecs := alphabet.map (fun a => fastVecMul rNorm (D.trans a))
              let basis' := basis ++ [(p, rNorm)]
              let queue' := rest ++ nextVecs
              have hrNorm_eq : rNorm = (r p)⁻¹ • r := rfl
              have hr_in_reach : r ∈ reachSpan D := by
                have hdiff : v - (v - r) = r := by abel
                rw [← hdiff]
                exact Submodule.sub_mem _ hv_reach (hB_le hv_sub)
              have hrNorm_in_reach : rNorm ∈ reachSpan D := by
                rw [hrNorm_eq]
                exact Submodule.smul_mem _ _ hr_in_reach
              have hE' : IsEchelonBasis basis' := by
                have hzeros := siftingReduce_eq_zero_at_pivots hE v
                refine ⟨?_, ?_, ?_⟩
                · intro pr hpr
                  simp only [basis', List.mem_append, List.mem_singleton] at hpr
                  rcases hpr with hmem | rfl
                  · exact hE.1 pr hmem
                  · simp [rNorm, inv_mul_cancel₀ hrp_ne]
                · simp only [basis', List.map_append, List.map_singleton]
                  rw [List.nodup_append]
                  refine ⟨hE.2.1, List.nodup_singleton p, ?_⟩
                  intro q hq x hx heq
                  simp only [List.mem_singleton] at hx
                  subst hx
                  subst heq
                  simp only [List.mem_map] at hq
                  rcases hq with ⟨pr, hpr, rfl⟩
                  exact hrp_ne (hzeros pr hpr)
                · simp only [basis']
                  rw [List.pairwise_append]
                  refine ⟨hE.2.2, List.pairwise_singleton _ _, ?_⟩
                  intro pr₁ hpr₁ pr₂ hpr₂
                  simp only [List.mem_singleton] at hpr₂
                  subst hpr₂
                  change (r p)⁻¹ * r pr₁.1 = 0
                  rw [hr_def, hzeros pr₁ hpr₁, mul_zero]
              have hlen_le : basis'.length ≤ N := isEchelonBasis_length_le hE'
              have hblen : basis.length < N := by
                simp only [basis', List.length_append, List.length_singleton] at hlen_le
                omega
              have hfuel' : (N - basis'.length) * alphabet.length + queue'.length ≤ fuel := by
                have h1 : basis'.length = basis.length + 1 := by simp [basis']
                have h2 : queue'.length = rest.length + alphabet.length := by simp [queue', nextVecs]
                have h3 : (N - basis.length) * alphabet.length =
                    (N - (basis.length + 1)) * alphabet.length + alphabet.length := by
                  have hsub : N - basis.length = (N - (basis.length + 1)) + 1 := by omega
                  rw [hsub, Nat.add_mul, Nat.one_mul]
                simp only [List.length_cons] at hfuel
                rw [h1, h2]
                omega
              have hB'_le : basisSpan basis' ≤ reachSpan D := by
                rw [basisSpan_append_single]
                refine sup_le hB_le ?_
                rw [Submodule.span_singleton_le_iff_mem]
                exact hrNorm_in_reach
              have hQ'_le : vecListSpan queue' ≤ reachSpan D := by
                rw [vecListSpan_append]
                refine sup_le hrest_reach ?_
                rw [vecListSpan, Submodule.span_le]
                intro x hx
                change x ∈ nextVecs at hx
                rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
                rw [fastVecMul_eq_vecMul]
                exact reachSpan_closed D hrNorm_in_reach a
              have hv_in_B' : v ∈ basisSpan basis' := by
                have hr_mem : r ∈ basisSpan basis' := by
                  have hr_eq : r = r p • rNorm := by
                    funext j
                    simp [rNorm, mul_inv_cancel_left₀ hrp_ne]
                  rw [hr_eq]
                  apply Submodule.smul_mem
                  rw [basisSpan_append_single]
                  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton rNorm))
                have hsplit : v = (v - r) + r := by abel
                rw [hsplit]
                apply Submodule.add_mem
                · rw [basisSpan_append_single]
                  exact Submodule.mem_sup_left hv_sub
                · exact hr_mem
              have hsup_le : basisSpan basis ⊔ vecListSpan (v :: rest) ≤
                  basisSpan basis' ⊔ vecListSpan queue' := by
                rw [vecListSpan_cons, vecListSpan_append]
                refine sup_le ?_ (sup_le ?_ ?_)
                · exact le_trans (by rw [basisSpan_append_single]; exact le_sup_left) le_sup_left
                · rw [Submodule.span_singleton_le_iff_mem]
                  exact Submodule.mem_sup_left hv_in_B'
                · exact le_trans le_sup_left le_sup_right
              have hinit' : D.init ∈ basisSpan basis' ⊔ vecListSpan queue' := hsup_le hinit
              have hclosed' : ∀ pr ∈ basis', ∀ a ∈ alphabet,
                  pr.2 ᵥ* D.trans a ∈ basisSpan basis' ⊔ vecListSpan queue' := by
                intro pr hpr a ha
                simp only [basis', List.mem_append, List.mem_singleton] at hpr
                rcases hpr with hmem | rfl
                · exact hsup_le (hclosed pr hmem a ha)
                · apply Submodule.mem_sup_right
                  rw [vecListSpan_append]
                  apply Submodule.mem_sup_right
                  apply Submodule.subset_span
                  change rNorm ᵥ* D.trans a ∈ nextVecs
                  rw [← fastVecMul_eq_vecMul]
                  exact List.mem_map_of_mem ha
              exact ih basis' queue' hE' hfuel' hB'_le hQ'_le hinit' hclosed'

/-- `krylovBasis alphabet D` spans the exact reachable state-vector subspace `reachSpan D` whenever
`alphabet` enumerates all symbols of `α`. -/
theorem krylovBasis_span_eq {α K : Type*} [Field K] [DecidableEq K] {N : ℕ}
    (alphabet : List α) (halph : ∀ a : α, a ∈ alphabet) (D : WFA α K N) :
    basisSpan (krylovBasis alphabet D) = reachSpan D := by
  apply krylovBFS_spec alphabet halph D (N * alphabet.length + 1) [] [D.init]
  · refine ⟨(fun _ h => nomatch h), List.nodup_nil, List.Pairwise.nil⟩
  · simp
  · simp [basisSpan]
  · rw [vecListSpan, Submodule.span_le]
    intro x hx
    change x ∈ [D.init] at hx
    rw [List.mem_singleton] at hx
    subst hx
    exact Submodule.subset_span ⟨[], WFA.stateVec_nil D⟩
  · apply Submodule.mem_sup_right
    apply Submodule.subset_span
    exact List.mem_singleton_self D.init
  · intro _ h
    cases h

/-- Soundness and completeness of `decideWFAZeroOn`. -/
theorem decideWFAZeroOn_iff {α K : Type*} [Field K] [DecidableEq K] {N : ℕ}
    (alphabet : List α) (halph : ∀ a : α, a ∈ alphabet) (D : WFA α K N) :
    decideWFAZeroOn alphabet D = true ↔ wfaSeries D = seriesZero := by
  simp only [decideWFAZeroOn, List.all_eq_true, decide_eq_true_eq, fastDot_eq_dotProduct]
  have hspan := krylovBasis_span_eq alphabet halph D
  constructor
  · intro hall
    funext w
    have hmem : D.stateVec w ∈ basisSpan (krylovBasis alphabet D) := by
      rw [hspan]
      exact Submodule.subset_span ⟨w, rfl⟩
    change dotProduct (D.stateVec w) D.final = 0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · intro x hx
      change x ∈ (krylovBasis alphabet D).map Prod.snd at hx
      rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩
      exact hall pr hpr
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_dotProduct, hx, smul_zero]
  · intro hzero pr hpr
    have hmem : pr.2 ∈ reachSpan D := by
      rw [← hspan]
      apply Submodule.subset_span
      change pr.2 ∈ (krylovBasis alphabet D).map Prod.snd
      exact List.mem_map_of_mem hpr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨w, rfl⟩
      have hw := congrFun hzero w
      simpa [wfaSeries, seriesZero] using hw
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_dotProduct, hx, smul_zero]

/-- **Flagship Theorem 2 (Schützenberger's Decidable WFA Equivalence Theorem):**
Over any decidable field `K` (and concretely `ℚ`), the computable Krylov / BFS algorithm
`decideWFAEquivOn alphabet A B` returns `true` if and only if `wfaSeries A = wfaSeries B`, and this
is simultaneously equivalent to agreement on all words of length `< n₁ + n₂`. -/
theorem decideWFAEquivOn_iff {α K : Type*} [Field K] [DecidableEq K] {n₁ n₂ : ℕ}
    (alphabet : List α) (halph : ∀ a : α, a ∈ alphabet)
    (A : WFA α K n₁) (B : WFA α K n₂) :
    (decideWFAEquivOn alphabet A B = true ↔ wfaSeries A = wfaSeries B) ∧
    (wfaSeries A = wfaSeries B ↔
      ∀ w : List α, w.length < n₁ + n₂ → wfaSeries A w = wfaSeries B w) := by
  refine ⟨?_, wfaSeries_eq_iff_lt A B⟩
  rw [decideWFAEquivOn, wfaSubFast_eq_wfaSub, decideWFAZeroOn_iff alphabet halph (wfaSub A B)]
  constructor
  · intro h
    funext w
    have hw := congrFun h w
    simp only [wfaSub_series, seriesSub, seriesZero, sub_eq_zero] at hw
    exact hw
  · intro h
    funext w
    simp [wfaSub_series, seriesSub, seriesZero, h]

/-- Concrete specialization of Flagship Theorem 2 to `ℚ`-weighted finite automata. -/
theorem decideWFAEquivRat_iff {α : Type*} {n₁ n₂ : ℕ}
    (alphabet : List α) (halph : ∀ a : α, a ∈ alphabet)
    (A : WFA α ℚ n₁) (B : WFA α ℚ n₂) :
    decideWFAEquivOn alphabet A B = true ↔ wfaSeries A = wfaSeries B :=
  (decideWFAEquivOn_iff alphabet halph A B).1

/-! ## Section 3: The Kleene–Schützenberger Theorem -/

/-- Inductive characterization of rational formal power series over `(α, K)`: generated by zero,
one, single letters, scalar multiples, pointwise sums, Cauchy products, and Kleene stars of proper
series. -/
inductive IsRationalSeries {α K : Type*} [DecidableEq α] [Field K] : WordSeries α K → Prop where
  -- The zero formal power series is rational.
  | zero : IsRationalSeries seriesZero
  -- The unit formal power series `1` is rational.
  | one : IsRationalSeries seriesOne
  -- Every single-letter indicator series is rational.
  | letter (a : α) : IsRationalSeries (seriesLetter a)
  -- Rational series are closed under scalar multiplication.
  | smul (c : K) {S : WordSeries α K} : IsRationalSeries S → IsRationalSeries (seriesSmul c S)
  -- Rational series are closed under pointwise addition.
  | add {S T : WordSeries α K} : IsRationalSeries S → IsRationalSeries T →
      IsRationalSeries (seriesAdd S T)
  -- Rational series are closed under Cauchy product.
  | cauchy {S T : WordSeries α K} : IsRationalSeries S → IsRationalSeries T →
      IsRationalSeries (seriesCauchy S T)
  -- Rational series are closed under Kleene star of proper series (`S [] = 0`).
  | star {S : WordSeries α K} : IsProper S → IsRationalSeries S → IsRationalSeries (seriesStar S)

/-- Predicate asserting that a formal power series is realized by some finite-dimensional `WFA`. -/
def IsRecognizableSeries {α K : Type*} [Field K] (S : WordSeries α K) : Prop :=
  ∃ (n : ℕ) (A : WFA α K n), wfaSeries A = S

/-- Every single-word indicator series `seriesWord u` is rational. -/
theorem isRationalSeries_word {α K : Type*} [DecidableEq α] [Field K] (u : List α) :
    IsRationalSeries (seriesWord (K := K) u) := by
  induction u with
  | nil =>
      have h : seriesWord (K := K) ([] : List α) = seriesOne := by
        funext w
        cases w <;> simp [seriesWord, seriesOne]
      rw [h]
      exact IsRationalSeries.one
  | cons a u ih =>
      have h : seriesWord (K := K) (a :: u) = seriesCauchy (seriesLetter a) (seriesWord u) := by
        funext w
        cases w with
        | nil => simp [seriesWord, seriesCauchy, seriesLetter]
        | cons b v =>
            simp only [seriesCauchy, List.length_cons]
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, List.take_zero, List.drop_zero, seriesLetter, seriesWord,
              show ([] : List α) ≠ [a] by simp, ite_false, zero_mul, zero_add]
            rw [Fin.sum_univ_succ]
            have hrest :
                (∑ i : Fin v.length,
                  (if (b :: v).take i.succ.succ.1 = [a] then (1 : K) else 0) *
                    (if (b :: v).drop i.succ.succ.1 = u then 1 else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              have hi : i.1 < v.length := i.isLt
              have hne : (b :: v).take i.succ.succ.1 ≠ [a] := by
                intro heq
                have hlen := congrArg List.length heq
                simp only [List.length_take, List.length_cons, List.length_nil, Fin.val_succ] at hlen
                omega
              simp only [hne, ite_false, zero_mul]
            rw [hrest, add_zero]
            simp only [Fin.val_succ, Fin.val_zero, List.take_succ_cons, List.drop_succ_cons,
              List.take_zero, List.drop_zero]
            by_cases hba : b = a <;> by_cases hvu : v = u <;> simp [hba, hvu]
      rw [h]
      exact IsRationalSeries.cauchy (IsRationalSeries.letter a) ih

/-- Finite sums of rational series (indexed over any `Finset`) are rational. -/
theorem isRationalSeries_finset_sum {α K ι : Type*} [DecidableEq α] [Field K]
    (s : Finset ι) (f : ι → WordSeries α K)
    (hf : ∀ i ∈ s, IsRationalSeries (f i)) :
    IsRationalSeries (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun w => ∑ i ∈ (∅ : Finset ι), f i w) = seriesZero := by
        funext w
        simp [seriesZero]
      rw [h0]
      exact IsRationalSeries.zero
  | insert a s ha ih =>
      have h : (fun w => ∑ i ∈ insert a s, f i w) =
          seriesAdd (f a) (fun w => ∑ i ∈ s, f i w) := by
        funext w
        simp [seriesAdd, Finset.sum_insert ha]
      rw [h]
      exact IsRationalSeries.add (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Direction 1 of Kleene–Schützenberger: every rational series is recognizable by a `WFA`. -/
theorem rational_implies_recognizable {α K : Type*} [DecidableEq α] [Field K]
    {S : WordSeries α K} (hS : IsRationalSeries S) :
    IsRecognizableSeries S := by
  induction hS with
  | zero => exact ⟨0, wfaZero, wfaZero_series⟩
  | one => exact ⟨1, wfaOne, wfaOne_series⟩
  | letter a => exact ⟨2, wfaLetter a, wfaLetter_series a⟩
  | smul c _ ih =>
      rcases ih with ⟨n, A, rfl⟩
      exact ⟨n, wfaSmul c A, wfaSmul_series c A⟩
  | add _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, A, rfl⟩
      rcases ih₂ with ⟨n₂, B, rfl⟩
      exact ⟨n₁ + n₂, wfaAdd A B, wfaAdd_series A B⟩
  | cauchy _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, A, rfl⟩
      rcases ih₂ with ⟨n₂, B, rfl⟩
      exact ⟨n₁ + n₂, wfaConcat A B, wfaConcat_series A B⟩
  | star hprop _ ih =>
      rcases ih with ⟨n, A, rfl⟩
      exact ⟨n + 1, wfaStar A, wfaStar_series A hprop⟩

/-- Nonempty path-weight series `combPosPath A k i j w`: sum of weights of all nonempty paths from
state `i` to state `j` labeled by `w` whose strictly intermediate states have index `< k`. -/
def combPosPath {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) (k : ℕ) (i j : Fin n) :
    WordSeries α K
  | [] => 0
  | [a] => A.trans a i j
  | a :: b :: rest =>
      ∑ r : Fin n, if r.1 < k then A.trans a i r * combPosPath A k r j (b :: rest) else 0

/-- Every `combPosPath A k i j` is proper (`[] ↦ 0`). -/
@[simp] theorem combPosPath_isProper {α K : Type*} [Field K] {n : ℕ}
    (A : WFA α K n) (k : ℕ) (i j : Fin n) :
    IsProper (combPosPath A k i j) := rfl

private theorem combPosPath_step_eq {α K : Type*} [Field K] {n : ℕ}
    (A : WFA α K n) {k : ℕ} (hk : k < n) (i j : Fin n) :
    let m : Fin n := ⟨k, hk⟩
    combPosPath A (k + 1) i j =
      seriesAdd (combPosPath A k i j)
        (seriesCauchy (combPosPath A k i m) (combPosPath A (k + 1) m j)) := by
  intro m
  funext w
  induction w generalizing i with
  | nil =>
      simp [combPosPath, seriesAdd, seriesCauchy]
  | cons a u ih =>
      cases u with
      | nil =>
          simp [combPosPath, seriesAdd, seriesCauchy, Fin.sum_univ_two]
      | cons b rest =>
          simp only [combPosPath, seriesAdd]
          have hsplit_sum :
              (∑ r : Fin n,
                if r.1 < k + 1 then A.trans a i r * combPosPath A (k + 1) r j (b :: rest) else 0) =
                A.trans a i m * combPosPath A (k + 1) m j (b :: rest) +
                  ∑ r : Fin n,
                    if r.1 < k then A.trans a i r * combPosPath A (k + 1) r j (b :: rest) else 0 := by
            have hterm : ∀ r : Fin n,
                (if r.1 < k + 1 then A.trans a i r * combPosPath A (k + 1) r j (b :: rest) else 0) =
                  (if r = m then A.trans a i m * combPosPath A (k + 1) m j (b :: rest) else 0) +
                    (if r.1 < k then A.trans a i r * combPosPath A (k + 1) r j (b :: rest) else 0) := by
              intro r
              by_cases hrm : r = m
              · subst hrm
                have h1 : m.1 < k + 1 := by simp [m]
                have h2 : ¬ (m.1 < k) := by simp [m]
                simp [h1, h2]
              · have hne : r.1 ≠ k := fun h => hrm (Fin.ext h)
                by_cases hrk : r.1 < k
                · have h1 : r.1 < k + 1 := by omega
                  simp [hrm, hrk, h1]
                · have h1 : ¬ (r.1 < k + 1) := by omega
                  simp [hrm, hrk, h1]
            simp_rw [hterm, Finset.sum_add_distrib]
            congr 1
            simp
          rw [hsplit_sum]
          have hih_sum :
              (∑ r : Fin n,
                if r.1 < k then A.trans a i r * combPosPath A (k + 1) r j (b :: rest) else 0) =
                (∑ r : Fin n,
                  if r.1 < k then A.trans a i r * combPosPath A k r j (b :: rest) else 0) +
                  ∑ r : Fin n,
                    if r.1 < k then
                      A.trans a i r *
                        seriesCauchy (combPosPath A k r m) (combPosPath A (k + 1) m j) (b :: rest)
                    else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hrk : r.1 < k
            · simp only [hrk, ite_true]
              rw [ih r]
              simp only [seriesAdd, mul_add]
            · simp [hrk]
          rw [hih_sum]
          have hcauchy :
              seriesCauchy (combPosPath A k i m) (combPosPath A (k + 1) m j) (a :: b :: rest) =
                A.trans a i m * combPosPath A (k + 1) m j (b :: rest) +
                  ∑ r : Fin n,
                    if r.1 < k then
                      A.trans a i r *
                        seriesCauchy (combPosPath A k r m) (combPosPath A (k + 1) m j) (b :: rest)
                    else 0 := by
            simp only [seriesCauchy, List.length_cons]
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, List.take_zero, List.drop_zero, combPosPath, zero_mul, zero_add]
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_succ, Fin.val_zero, List.take_succ_cons, List.drop_succ_cons,
              List.take_zero, List.drop_zero]
            change A.trans a i m * combPosPath A (k + 1) m j (b :: rest) +
                ∑ x : Fin (rest.length + 1),
                  combPosPath A k i m (a :: b :: rest.take x.1) *
                    combPosPath A (k + 1) m j (rest.drop x.1) = _
            congr 1
            have hconv :
                (∑ x : Fin (rest.length + 1),
                  combPosPath A k i m (a :: b :: rest.take x.1) *
                    combPosPath A (k + 1) m j (rest.drop x.1)) =
                  ∑ x : Fin (rest.length + 1),
                    (∑ r : Fin n,
                      if r.1 < k then
                        A.trans a i r *
                          (combPosPath A k r m (b :: rest.take x.1) *
                            combPosPath A (k + 1) m j (rest.drop x.1))
                      else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [combPosPath, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hrk : r.1 < k <;> simp [hrk, mul_assoc]
            rw [hconv, Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hrk : r.1 < k
            · simp only [hrk, ite_true, ← Finset.mul_sum]
              congr 1
              conv_rhs => rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, List.take_zero, List.drop_zero, combPosPath, zero_mul,
                zero_add, Fin.val_succ, List.take_succ_cons, List.drop_succ_cons]
            · simp [hrk]
          rw [hcauchy]
          ring

private theorem combPosPath_star_formula {α K : Type*} [Field K] {n : ℕ}
    (A : WFA α K n) {k : ℕ} (hk : k < n) (i j : Fin n) :
    let m : Fin n := ⟨k, hk⟩
    combPosPath A (k + 1) i j =
      seriesAdd (combPosPath A k i j)
        (seriesCauchy (combPosPath A k i m)
          (seriesCauchy (seriesStar (combPosPath A k m m)) (combPosPath A k m j))) := by
  intro m
  have hmj : combPosPath A (k + 1) m j =
      seriesCauchy (seriesStar (combPosPath A k m m)) (combPosPath A k m j) :=
    linear_fixed_point_eq_star_cauchy (combPosPath_isProper A k m m) (combPosPath_step_eq A hk m j)
  rw [combPosPath_step_eq A hk i j, hmj]

private theorem combPosPath_isRational {α K : Type*} [Fintype α] [DecidableEq α] [Field K]
    {n : ℕ} (A : WFA α K n) :
    ∀ k ≤ n, ∀ i j : Fin n, IsRationalSeries (combPosPath A k i j) := by
  intro k
  induction k with
  | zero =>
      intro _ i j
      have h0 : combPosPath A 0 i j = fun w => ∑ a : α, seriesSmul (A.trans a i j) (seriesLetter a) w := by
        funext w
        cases w with
        | nil => simp [combPosPath, seriesSmul, seriesLetter, seriesWord]
        | cons a u =>
            cases u with
            | nil =>
                simp [combPosPath, seriesSmul, seriesLetter, seriesWord]
            | cons b rest =>
                simp [combPosPath, seriesSmul, seriesLetter, seriesWord]
      rw [h0]
      exact isRationalSeries_finset_sum Finset.univ _ fun a _ =>
        IsRationalSeries.smul (A.trans a i j) (IsRationalSeries.letter a)
  | succ k ih =>
      intro hk i j
      let m : Fin n := ⟨k, by omega⟩
      rw [combPosPath_star_formula A (by omega) i j]
      have ih' := ih (by omega)
      exact IsRationalSeries.add (ih' i j)
        (IsRationalSeries.cauchy (ih' i m)
          (IsRationalSeries.cauchy
            (IsRationalSeries.star (combPosPath_isProper A k m m) (ih' m m))
            (ih' m j)))

private theorem combPosPath_full {α K : Type*} [Field K] {n : ℕ}
    (A : WFA α K n) (w : List α) (hw : w ≠ []) (i j : Fin n) :
    combPosPath A n i j w = A.transWord w i j := by
  induction w generalizing i with
  | nil => exact absurd rfl hw
  | cons a u ih =>
      cases u with
      | nil =>
          simp [combPosPath]
      | cons b rest =>
          simp only [combPosPath]
          conv_rhs => rw [WFA.transWord_cons, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [r.isLt, ite_true, ih (by simp) r]

/-- Direction 2 of Kleene–Schützenberger: every series recognized by a `WFA` over a finite alphabet
is rational. -/
theorem recognizable_implies_rational {α K : Type*} [Fintype α] [DecidableEq α] [Field K]
    {S : WordSeries α K} (hS : IsRecognizableSeries S) :
    IsRationalSeries S := by
  rcases hS with ⟨n, A, rfl⟩
  have hexpr : wfaSeries A =
      seriesAdd
        (seriesSmul (dotProduct A.init A.final) seriesOne)
        (fun w => ∑ i : Fin n, ∑ j : Fin n,
          seriesSmul (A.init i * A.final j) (combPosPath A n i j) w) := by
    funext w
    cases w with
    | nil =>
        simp [seriesAdd, seriesSmul, combPosPath]
    | cons a u =>
        simp only [seriesAdd, seriesSmul, seriesOne_cons, mul_zero, zero_add]
        simp_rw [combPosPath_full A (a :: u) (by simp)]
        simp only [wfaSeries, WFA.stateVec, dotProduct, Matrix.vecMul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  rw [hexpr]
  refine IsRationalSeries.add
    (IsRationalSeries.smul _ IsRationalSeries.one)
    (isRationalSeries_finset_sum Finset.univ _ fun i _ =>
      isRationalSeries_finset_sum Finset.univ _ fun j _ =>
        IsRationalSeries.smul _ (combPosPath_isRational A n (le_refl n) i j))

/-- **Flagship Theorem 3 (Kleene–Schützenberger Theorem):**
Over any finite alphabet `α` and field `K`, a formal power series `S : List α → K` is rational
(`IsRationalSeries S`) if and only if it is recognizable by a finite `WFA` (`IsRecognizableSeries S`),
and if and only if its Hankel row space is finite-dimensional (`HasFiniteHankelRank S`). -/
theorem kleene_schutzenberger_theorem {α K : Type*} [Fintype α] [DecidableEq α] [Field K]
    (S : WordSeries α K) :
    (IsRationalSeries S ↔ IsRecognizableSeries S) ∧
    (IsRecognizableSeries S ↔ HasFiniteHankelRank S) :=
  ⟨⟨rational_implies_recognizable, recognizable_implies_rational⟩,
   exists_wfa_iff_hasFiniteHankelRank S⟩

/-! ## Section 4: Sharpness, Kernel-Checked Witnesses, and Non-Field Contrast -/

/-- The indicator series of the non-regular language `{ false^n true^n | n : ℕ }` over `K`. -/
noncomputable def anbnSeries (K : Type*) [Zero K] [One K] : WordSeries Bool K :=
  fun w => by classical exact if ∃ n : ℕ, w = List.replicate n false ++ List.replicate n true then 1 else 0

private theorem replicate_false_true_inj {a b c d : ℕ}
    (h : List.replicate a false ++ List.replicate b true =
      List.replicate c false ++ List.replicate d true) :
    a = c ∧ b = d := by
  have ha : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[a]?) h
      have hl : (List.replicate a false ++ List.replicate b true)[a]? =
          if 0 < b then some true else none := by
        rw [List.getElem?_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, List.getElem?_replicate]
      have hr : (List.replicate c false ++ List.replicate d true)[a]? = some false := by
        rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
        simp [hlt]
      rw [hl, hr] at hget
      by_cases hb : 0 < b <;> simp [hb] at hget
    · have hget := congrArg (fun l => l[c]?) h
      have hl : (List.replicate a false ++ List.replicate b true)[c]? = some false := by
        rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_replicate]
        simp [hgt]
      have hr : (List.replicate c false ++ List.replicate d true)[c]? =
          if 0 < d then some true else none := by
        rw [List.getElem?_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, List.getElem?_replicate]
      rw [hl, hr] at hget
      by_cases hd : 0 < d <;> simp [hd] at hget
  subst ha
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_replicate] at hlen
  exact ⟨rfl, by omega⟩

/-- The `{ a^n b^n }` indicator series has infinite Hankel rank over every field `K`, hence is
neither `WFA`-recognizable nor rational. -/
theorem anbnSeries_not_rational (K : Type*) [Field K] :
    ¬ HasFiniteHankelRank (anbnSeries K) ∧
    ¬ IsRecognizableSeries (anbnSeries K) ∧
    ¬ IsRationalSeries (anbnSeries K) := by
  have hnotfin : ¬ HasFiniteHankelRank (anbnSeries K) := by
    apply not_hasFiniteHankelRank_of_unbounded_submatrix
    intro k
    let u : Fin k → List Bool := fun i => List.replicate i.1 false
    let v : Fin k → List Bool := fun j => List.replicate j.1 true
    refine ⟨u, v, 1, ?_⟩
    have hid : hankelSubmatrix (anbnSeries K) u v = 1 := by
      classical
      ext i j
      simp only [hankelSubmatrix, anbnSeries, u, v, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have hex : ∃ n : ℕ, List.replicate i.1 false ++ List.replicate i.1 true =
            List.replicate n false ++ List.replicate n true := ⟨i.1, rfl⟩
        simp [hex]
      · have hnot : ¬ ∃ n : ℕ, List.replicate i.1 false ++ List.replicate j.1 true =
            List.replicate n false ++ List.replicate n true := by
          rintro ⟨n, hn⟩
          have ⟨h1, h2⟩ := replicate_false_true_inj hn
          exact hij (Fin.ext (by omega))
        simp [hij, hnot]
    rw [hid, Matrix.one_mul]
  have hnotrec : ¬ IsRecognizableSeries (anbnSeries K) := fun h =>
    hnotfin ((exists_wfa_iff_hasFiniteHankelRank (anbnSeries K)).mp h)
  have hnotrat : ¬ IsRationalSeries (anbnSeries K) := fun h =>
    hnotrec (rational_implies_recognizable h)
  exact ⟨hnotfin, hnotrec, hnotrat⟩

/-- Concrete 3-state `ℚ`-`WFA` equivalent to the 2-state `binValWFA` via a non-trivial basis change
plus a redundant unreachable/unobservable coordinate. -/
def binValWFA3 : WFA Bool ℚ 3 where
  init := ![1, 1, 0]
  trans := fun b =>
    if b then !![1, 0, 1; 0, 1, 0; 0, 0, 2]
    else !![1, 0, 0; 0, 1, 0; 0, 0, 2]
  final := ![0, 0, 1]

private theorem binValWFA3_stateVec (w : List Bool) :
    binValWFA3.stateVec w = ![1, 1, (binValNat w : ℚ)] := by
  induction w using List.reverseRecOn with
  | nil =>
      ext i
      fin_cases i <;> simp [binValWFA3, binValNat]
  | append_singleton u b ih =>
      rw [WFA.stateVec_concat, ih, binValNat_concat]
      ext i
      fin_cases i <;> cases b <;>
        simp [binValWFA3, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

/-- Semantic equivalence of the 2-state `binValWFA` and 3-state `binValWFA3`. -/
theorem binValWFA_equiv_binValWFA3 :
    wfaSeries binValWFA = wfaSeries binValWFA3 := by
  funext w
  rw [binValWFA_series, wfaSeries, binValWFA3_stateVec]
  simp [binValWFA3, dotProduct, Fin.sum_univ_three]

/-- Kernel-checked certification that `decideWFAEquivOn [false, true]` returns `true` for the
2-state `binValWFA` and the 3-state `binValWFA3`. -/
theorem binValWFA_equiv_binValWFA3_decide :
    decideWFAEquivOn [false, true] binValWFA binValWFA3 = true := by
  have halph : ∀ b : Bool, b ∈ ([false, true] : List Bool) := by
    intro b; cases b <;> simp
  exact (decideWFAEquivRat_iff [false, true] halph binValWFA binValWFA3).mpr
    binValWFA_equiv_binValWFA3

/-- Concrete 2-state `ℚ`-`WFA` that agrees with `binValWFA` on all words of length `≤ 1` yet
disagrees on `[true, true]` (returning `2` instead of `3`). -/
def nonEquivWitnessWFA : WFA Bool ℚ 2 where
  init := ![1, 0]
  trans := fun b => !![1, (if b then 1 else 0); 0, 1]
  final := ![0, 1]

/-- Non-equivalence witness: `binValWFA` and `nonEquivWitnessWFA` agree on all words of length
`≤ 1` yet realize distinct series (`wfaSeries binValWFA ≠ wfaSeries nonEquivWitnessWFA`, witnessed
at `[true, true]`). -/
theorem binValWFA_not_equiv_witness :
    (∀ w : List Bool, w.length ≤ 1 → wfaSeries binValWFA w = wfaSeries nonEquivWitnessWFA w) ∧
    wfaSeries binValWFA ≠ wfaSeries nonEquivWitnessWFA := by
  constructor
  · intro w hw
    cases w with
    | nil =>
        simp [binValWFA, nonEquivWitnessWFA, wfaSeries, dotProduct, Fin.sum_univ_two]
    | cons b u =>
        cases u with
        | nil =>
            cases b <;>
              simp [binValWFA, nonEquivWitnessWFA, wfaSeries, WFA.stateVec, Matrix.vecMul,
                dotProduct, Fin.sum_univ_two]
        | cons _ _ =>
            simp at hw
  · intro heq
    have h2 := congrFun heq [true, true]
    have hL : wfaSeries binValWFA [true, true] = 3 := by
      rw [binValWFA_series]
      norm_num [binValNat, binValNat.binValNatAux]
    have hR : wfaSeries nonEquivWitnessWFA [true, true] = 2 := by
      simp [nonEquivWitnessWFA, wfaSeries, WFA.stateVec, Matrix.vecMul, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hL, hR] at h2
    norm_num at h2

/-- Kernel-checked certification that `decideWFAEquivOn [false, true]` returns `false` for
`binValWFA` and `nonEquivWitnessWFA`. -/
theorem binValWFA_not_equiv_witness_decide :
    decideWFAEquivOn [false, true] binValWFA nonEquivWitnessWFA = false := by
  have halph : ∀ b : Bool, b ∈ ([false, true] : List Bool) := by
    intro b; cases b <;> simp
  cases h : decideWFAEquivOn [false, true] binValWFA nonEquivWitnessWFA with
  | false => rfl
  | true =>
      exact absurd
        ((decideWFAEquivRat_iff [false, true] halph binValWFA nonEquivWitnessWFA).mp h)
        binValWFA_not_equiv_witness.2

/-- Concrete `decide`-verified evaluations of `binValNat` and `fibNat` lifted to `binValWFA` and
`fibWFA` over `ℚ`. -/
theorem concrete_wfa_eval_witnesses :
    binValNat [true, false, true, true] = 11 ∧
    fibNat 10 = 55 ∧
    wfaSeries binValWFA [true, false, true, true] = 11 ∧
    wfaSeries fibWFA (List.replicate 10 ()) = 55 := by
  have hb : binValNat [true, false, true, true] = 11 := by decide
  have hf : fibNat 10 = 55 := by decide
  refine ⟨hb, hf, ?_, ?_⟩
  · rw [binValWFA_series, hb]
    norm_num
  · rw [fibWFA_series, List.length_replicate, hf]
    norm_num

/-- Unambiguous 1-state `NFA` accepting all binary words (`1` accepting path per word). -/
def unambigAllNFA : NFA Bool (Fin 1) where
  start := {0}
  step := fun _ _ => {0}
  accept := {0}

/-- Ambiguous 2-state `NFA` accepting all binary words (`2 ^ w.length` accepting paths per word). -/
def ambigAllNFA : NFA Bool (Fin 2) where
  start := {0}
  step := fun _ _ => Set.univ
  accept := Set.univ

private theorem unambigAllNFA_pathCount (w : List Bool) :
    nfaPathCount unambigAllNFA w = 1 := by
  classical
  have hfrom : ∀ v : List Bool, nfaPathCountFrom unambigAllNFA 0 v = 1 := by
    intro v
    induction v with
    | nil => simp [nfaPathCountFrom, unambigAllNFA]
    | cons a u ih =>
        rw [nfaPathCountFrom]
        simp only [Fin.sum_univ_one]
        rw [ih]
        have hstep : (0 : Fin 1) ∈ unambigAllNFA.step 0 a := by simp [unambigAllNFA]
        simp [hstep]
  rw [nfaPathCount]
  simp only [Fin.sum_univ_one]
  rw [hfrom]
  have hstart : (0 : Fin 1) ∈ unambigAllNFA.start := by simp [unambigAllNFA]
  simp [hstart]

private theorem ambigAllNFA_pathCount (w : List Bool) :
    nfaPathCount ambigAllNFA w = 2 ^ w.length := by
  classical
  have hfrom : ∀ (v : List Bool) (q : Fin 2), nfaPathCountFrom ambigAllNFA q v = 2 ^ v.length := by
    intro v
    induction v with
    | nil =>
        intro q
        simp [nfaPathCountFrom, ambigAllNFA]
    | cons _ u ih =>
        intro q
        rw [nfaPathCountFrom]
        simp_rw [ih]
        simp only [ambigAllNFA, Set.mem_univ, ite_true, Fin.sum_univ_two, List.length_cons,
          pow_succ]
        ring
  rw [nfaPathCount]
  simp_rw [hfrom]
  have hstart : ∀ q : Fin 2, q ∈ ambigAllNFA.start ↔ q = 0 := fun q => by
    simp [ambigAllNFA]
  simp [hstart]

/-- **Contrast with Boolean NFA Equivalence (`nfa_equiv_strictly_coarser_than_wfa`):**
Equal `ℚ`-`WFA` path-counting series always implies equal `NFA` languages, whereas the converse
fails on `unambigAllNFA` vs. `ambigAllNFA` (same language `Set.univ`, distinct `ℚ`-series `1` vs.
`2 ^ w.length`). -/
theorem nfa_equiv_strictly_coarser_than_wfa :
    (∀ {α : Type} {n₁ n₂ : ℕ} (N₁ : NFA α (Fin n₁)) (N₂ : NFA α (Fin n₂)),
      wfaSeries (nfaToWFA (K := ℚ) N₁) = wfaSeries (nfaToWFA (K := ℚ) N₂) →
      N₁.accepts = N₂.accepts) ∧
    (unambigAllNFA.accepts = ambigAllNFA.accepts ∧
      wfaSeries (nfaToWFA (K := ℚ) unambigAllNFA) ≠ wfaSeries (nfaToWFA (K := ℚ) ambigAllNFA)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α n₁ n₂ N₁ N₂ hser
    ext w
    rw [← nfaToWFA_rat_ne_zero_iff, ← nfaToWFA_rat_ne_zero_iff, hser]
  · ext w
    rw [← nfaPathCount_pos_iff_mem_accepts, ← nfaPathCount_pos_iff_mem_accepts,
      unambigAllNFA_pathCount, ambigAllNFA_pathCount]
    simp [Nat.pos_of_ne_zero (pow_ne_zero w.length (by norm_num : (2 : ℕ) ≠ 0))]
  · intro hser
    have h1 := congrFun hser [false]
    rw [nfaToWFA_series, nfaToWFA_series, unambigAllNFA_pathCount, ambigAllNFA_pathCount] at h1
    norm_num at h1

/-- Concrete 2-state tropical `(min, +)` automaton weight `min(#false(w), #true(w))`, lifted to `ℚ`
to contrast non-field tropical recognizability with field `ℚ`-Hankel rank. -/
def minCountSeries : WordSeries Bool ℚ :=
  fun w => ((min (w.count false) (w.count true) : ℕ) : ℚ)

private def unitLowerTri (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => if j.1 ≤ i.1 then 1 else 0

private def unitLowerTriInv (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0

private theorem unitLowerTri_mul_inv (k : ℕ) :
    unitLowerTri k * unitLowerTriInv k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, unitLowerTri, unitLowerTriInv, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hsum :
        (∑ r : Fin k,
          (if r.1 ≤ i.1 then (1 : ℚ) else 0) *
            (if r.1 = i.1 then 1 else if r.1 = i.1 + 1 then -1 else 0)) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        have hne : r.1 ≠ i.1 := fun h => hri (Fin.ext h)
        by_cases hr : r.1 ≤ i.1
        · have hne2 : r.1 ≠ i.1 + 1 := by omega
          simp [hr, hne, hne2]
        · simp [hr]
      · intro h; exact absurd (Finset.mem_univ i) h
    simpa using hsum
  · by_cases hjlt : j.1 < i.1
    · let j1 : Fin k := ⟨j.1 + 1, by omega⟩
      have hj_ne_j1 : j ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j1] at this
      have hsum :
          (∑ r : Fin k,
            (if r.1 ≤ i.1 then (1 : ℚ) else 0) *
              (if r.1 = j.1 then 1 else if r.1 = j.1 + 1 then -1 else 0)) = 0 := by
        rw [← Finset.sum_subset (s₁ := {j, j1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hj_ne_j1]
          have h1 : j.1 ≤ i.1 := by omega
          have h2 : j1.1 ≤ i.1 := by simp only [j1]; omega
          simp [h1, h2, j1]
        · intro r _ hrnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
          have h1 : r.1 ≠ j.1 := fun h => hrnot.1 (Fin.ext h)
          have h2 : r.1 ≠ j.1 + 1 := fun h => hrnot.2 (Fin.ext (by simpa [j1] using h))
          simp [h1, h2]
      simpa [hij] using hsum
    · have hilt : i.1 < j.1 := by
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        omega
      have hsum :
          (∑ r : Fin k,
            (if r.1 ≤ i.1 then (1 : ℚ) else 0) *
              (if r.1 = j.1 then 1 else if r.1 = j.1 + 1 then -1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        by_cases hr : r.1 ≤ i.1
        · have h1 : r.1 ≠ j.1 := by omega
          have h2 : r.1 ≠ j.1 + 1 := by omega
          simp [hr, h1, h2]
        · simp [hr]
      simpa [hij] using hsum

private theorem unitLowerTri_mul_transpose (k : ℕ) :
    unitLowerTri k * (unitLowerTri k)ᵀ = fun i j : Fin k => ((min (i.1 + 1) (j.1 + 1) : ℕ) : ℚ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unitLowerTri]
  have hsum :
      (∑ r : Fin k, (if r.1 ≤ i.1 then (1 : ℚ) else 0) * (if r.1 ≤ j.1 then 1 else 0)) =
        ((Finset.univ.filter (fun r : Fin k => r.1 ≤ min i.1 j.1)).card : ℚ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : r.1 ≤ i.1 <;> by_cases h2 : r.1 ≤ j.1
    · have hmin : r.1 ≤ min i.1 j.1 := le_min h1 h2
      simp [h1, h2, hmin]
    · have hmin : ¬ (r.1 ≤ min i.1 j.1) := by omega
      simp [h1, h2, hmin]
    · have hmin : ¬ (r.1 ≤ min i.1 j.1) := by omega
      simp [h1, h2, hmin]
    · have hmin : ¬ (r.1 ≤ min i.1 j.1) := by omega
      simp [h1, h2, hmin]
  rw [hsum]
  have hcard : (Finset.univ.filter (fun r : Fin k => r.1 ≤ min i.1 j.1)).card =
      min (i.1 + 1) (j.1 + 1) := by
    have hbij : (Finset.univ.filter (fun r : Fin k => r.1 ≤ min i.1 j.1)).card =
        (Finset.range (min i.1 j.1 + 1)).card := by
      refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [Finset.mem_range]
        omega
      · intro r₁ _ r₂ _ heq
        exact Fin.ext heq
      · intro m hm
        simp only [Finset.mem_range] at hm
        have hmk : m < k := by
          have hi : i.1 < k := i.isLt
          omega
        refine ⟨⟨m, hmk⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
    omega
  rw [hcard]

private theorem unitLowerTriInv_mul (k : ℕ) :
    unitLowerTriInv k * unitLowerTri k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, unitLowerTri, unitLowerTriInv, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hsum :
        (∑ r : Fin k,
          (if i.1 = r.1 then (1 : ℚ) else if i.1 = r.1 + 1 then -1 else 0) *
            (if i.1 ≤ r.1 then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        have hne : i.1 ≠ r.1 := fun h => hri (Fin.ext h.symm)
        by_cases hr : i.1 ≤ r.1
        · have hne2 : i.1 ≠ r.1 + 1 := by omega
          simp [hr, hne, hne2]
        · simp [hr]
      · intro h; exact absurd (Finset.mem_univ i) h
    simpa using hsum
  · by_cases hjlt : j.1 < i.1
    · let i1 : Fin k := ⟨i.1 - 1, by omega⟩
      have hi_ne_i1 : i ≠ i1 := by intro h; have := congrArg Fin.val h; simp only [i1] at this; omega
      have hsum :
          (∑ r : Fin k,
            (if i.1 = r.1 then (1 : ℚ) else if i.1 = r.1 + 1 then -1 else 0) *
              (if j.1 ≤ r.1 then 1 else 0)) = 0 := by
        rw [← Finset.sum_subset (s₁ := {i, i1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hi_ne_i1]
          have h1 : j.1 ≤ i1.1 + 1 := by simp only [i1]; omega
          have h2 : j.1 ≤ i1.1 := by simp only [i1]; omega
          have h4 : i.1 = i1.1 + 1 := by simp only [i1]; omega
          simp [h1, h2, h4]
        · intro r _ hrnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
          have h1 : i.1 ≠ r.1 := fun h => hrnot.1 (Fin.ext h.symm)
          have h2 : i.1 ≠ r.1 + 1 := fun h => hrnot.2 (Fin.ext (by simp only [i1]; omega))
          simp [h1, h2]
      simpa [hij] using hsum
    · have hilt : i.1 < j.1 := by
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        omega
      have hsum :
          (∑ r : Fin k,
            (if i.1 = r.1 then (1 : ℚ) else if i.1 = r.1 + 1 then -1 else 0) *
              (if j.1 ≤ r.1 then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        by_cases hr : j.1 ≤ r.1
        · have h1 : i.1 ≠ r.1 := by omega
          have h2 : i.1 ≠ r.1 + 1 := by omega
          simp [hr, h1, h2]
        · simp [hr]
      simpa [hij] using hsum

/-- **Contrast with Tropical `(min, +)` Automata (`minCountSeries_not_rational`):**
Although `min(#false(w), #true(w))` is computed by a trivial `2`-state tropical `(min, +)` weighted
automaton (tracking `#false` and `#true` in two additive states and taking their `min`), its
`ℚ`-Hankel matrix contains the invertible `k × k` submatrix `(min(i + 1, j + 1)) = L · Lᵀ` for
every `k : ℕ`, so it has infinite `ℚ`-Hankel rank and is neither `ℚ`-`WFA`-recognizable nor
`ℚ`-rational. -/
theorem minCountSeries_not_rational :
    ¬ HasFiniteHankelRank minCountSeries ∧
    ¬ IsRecognizableSeries minCountSeries ∧
    ¬ IsRationalSeries minCountSeries := by
  have hnotfin : ¬ HasFiniteHankelRank minCountSeries := by
    apply not_hasFiniteHankelRank_of_unbounded_submatrix
    intro k
    let u : Fin k → List Bool := fun i => List.replicate (i.1 + 1) false
    let v : Fin k → List Bool := fun j => List.replicate (j.1 + 1) true
    let L := unitLowerTri k
    let Linv := unitLowerTriInv k
    refine ⟨u, v, Linvᵀ * Linv, ?_⟩
    have hsub : hankelSubmatrix minCountSeries u v = L * Lᵀ := by
      rw [unitLowerTri_mul_transpose]
      ext i j
      simp [hankelSubmatrix, minCountSeries, u, v, List.count_append, List.count_replicate]
    rw [hsub]
    have hL : L * Linv = 1 := unitLowerTri_mul_inv k
    have hLT : Lᵀ * Linvᵀ = 1 := by
      rw [← Matrix.transpose_mul, unitLowerTriInv_mul, Matrix.transpose_one]
    calc
      (L * Lᵀ) * (Linvᵀ * Linv) = L * ((Lᵀ * Linvᵀ) * Linv) := by
        simp [Matrix.mul_assoc]
      _ = L * (1 * Linv) := by rw [hLT]
      _ = L * Linv := by rw [Matrix.one_mul]
      _ = 1 := hL
  have hnotrec : ¬ IsRecognizableSeries minCountSeries := fun h =>
    hnotfin ((exists_wfa_iff_hasFiniteHankelRank minCountSeries).mp h)
  have hnotrat : ¬ IsRationalSeries minCountSeries := fun h =>
    hnotrec (rational_implies_recognizable h)
  exact ⟨hnotfin, hnotrec, hnotrat⟩

end PNP.Schutz61EquivAndKleeneTheorem
