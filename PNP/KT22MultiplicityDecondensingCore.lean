/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GUV09ParvareshVardyCodeCore
import PNP.GUV09UnbalancedExpanderCore
import PNP.KT22RittDifferentialAlgebraCore

/-!
# Weighted Multiplicity Interpolation & Repaired Separant Decondensing (`KT22` Module 2)

This module formalizes Section 2.2 (`Lemma 7`) and Section 4 (`Claim 16`, `Claim 17`, `Algorithm 1
Solve`, `Algorithm 2 Decondensing`, `Lemma 18`, and `Lemma 19`) of Itay Kalev and Amnon Ta-Shma,
*"Unbalanced Expanders from Multiplicity Codes"*, *APPROX/RANDOM 2022*, LIPIcs Vol. 245, Article 12,
pp. 12:1–12:14, `doi:10.4230/LIPIcs.APPROX/RANDOM.2022.12`, incorporating all verified repairs
(`[KT22-E1]`, `[P2-KT22-LEM19]`, and `[KT22-E2]`):

1. **Univariate Multiplicity Graph & List-Recovery Equivalence (`Lemma 7`, `Section 1`):**
   - Defines the univariate multiplicity evaluation map `multNeighbor s : MsgPoly F n → F → MultRight F s`
     sending `(f, y) ↦ (y, f(y), f'(y), ..., f^{(s)}(y))` without lifting to an extension field.
   - Defines `listRecover Γ W` (`LIST(W)`), proves the empty-set boundary guard `listRecover_empty`
     (`[KT22-E2]`), and proves the exact `↔` equivalence between vertex expansion and list-recovery
     size bounds (`kt22_lemma7_fixed_card_iff` and `kt22_lemma7_isNatVertexExpander_iff`, `Lemma 7`).
2. **Weighted-Degree `(1, n, n - 1, ..., n - s)` Interpolation & Vanishing ODE (`Claims 16–17`,
   `Section 2`):**
   - Connects `weightedSimplex` (`Lemma 4` in Module 1) to `Module.finrank` over `F` to prove
     `kt22_claim16_exists_vanishing_poly`: whenever
     `|W| * (s + 2)! * (∏_{j=0}^s (n - j)) ≤ D ^ (s + 2)` and `s + 1 ≤ n`, there exists a nonzero
     `Q ∈ F[X, Y_0, ..., Y_s]` of `(1, n, ..., n - s)`-weighted degree `≤ D` vanishing on `W`.
   - Proves `kt22_claim17_compJet_eq_zero`: if `D < |F|`, every `f ∈ listRecover (multNeighbor s) W`
     satisfies the algebraic differential equation `compJet Q (msgToPoly f) = 0`.
3. **Repaired `Algorithm 1 Solve`, `Lemma 18`, & `Lemma 19` (`[KT22-E1]` + `[P2-KT22-LEM19]`,
   `Section 3`):**
   - Reconstructs candidate solutions from the top active variable `s* = maxVarOrder Q` (fixing
     `Algorithm 1` Line 5's `s` vs `s*` index slip, `[KT22-E1]`) and enforces
     `compJet Q (msgToPoly f) = 0` in `Algorithm 1` Line 7 (`[P2-KT22-LEM19]`).
   - Proves `separant_top_ne_zero_of_lt_char` under `ringChar F = 0 ∨ D < ringChar F` (`[KT22-E1]`),
     completeness of `solveODE` (`kt22_lemma18_solveODE_complete`), unconditional list-size bound
     `(solveODE n s Q W).card * (|F| - D) ≤ W.card` (`kt22_lemma19_solveODE_card_bound`), and
     combined `Algorithm 2` decondensing bound (`kt22_alg2_listRecover_card_mul_le`).
4. **Explicit Non-Prime Field Counterexample Witness (`[KT22-E1]`, `Section 4`):**
   - Over `GaloisField 17 2` (`p = 17, q = 289, n = 17, s = 13`, satisfying published
     `15 ≤ s + 2 ≤ n ≤ char(F_q)`), proves that `Q = Y_13 ^ 17 - C (a ^ 17)` is nonzero of weighted
     degree `68 < 289 = q`, yet `separant 13 Q = 0`, causing `solveODE` to return `∅` while missing
     explicit low-degree ODE solutions (`kt22_e1_nonprime_field_counterexample`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KT22MultiplicityDecondensingCore

open scoped BigOperators
open PNP.GUV09ParvareshVardyCodeCore
open PNP.GUV09UnbalancedExpanderCore
open PNP.KT22RittDifferentialAlgebraCore

/-! ## Section 1: Univariate Multiplicity Graph, `listRecover`, & `KT22 Lemma 7` -/

section MultiplicityGraphAndLemma7

/-- Right-hand vertex alphabet `F × F^{s + 1} ≅ F^{s + 2}` of the order-`s` univariate multiplicity
bipartite graph `(y, f(y), f'(y), ..., f^{(s)}(y))`. -/
abbrev MultRight (F : Type*) (s : Nat) : Type _ :=
  F × (Fin (s + 1) → F)

/-- Exact cardinality `|MultRight F s| = |F| ^ (s + 2)`. -/
theorem card_multRight (F : Type*) [Fintype F] (s : Nat) :
    Fintype.card (MultRight F s) = (Fintype.card F) ^ (s + 2) := by
  simp only [MultRight, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ']

/-- Explicit univariate multiplicity neighbor map `Γ(f, y) = (y, f(y), f'(y), ..., f^{(s)}(y))`
(`KT22` Section 1.1 Eq. (2) with `f_i = f^{(i)}`), requiring zero field extensions or irreducibles. -/
noncomputable def multNeighbor {F : Type*} [CommSemiring F] {n : Nat} (s : Nat)
    (f : MsgPoly F n) (y : F) : MultRight F s :=
  (y, fun i => (iterDeriv i.1 (msgToPoly f)).eval y)

/-- Exact list-recovery set `LIST(W) = { x ∈ L | ∀ d ∈ D, Γ(x, d) ∈ W }` (`KT22` Section 2.2). -/
def listRecover {L D R : Type} [Fintype L] [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (W : Finset R) : Finset L :=
  Finset.univ.filter fun x => ∀ d : D, Γ x d ∈ W

/-- Membership characterization for `listRecover Γ W`. -/
@[simp] theorem mem_listRecover_iff {L D R : Type} [Fintype L] [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (W : Finset R) (x : L) :
    x ∈ listRecover Γ W ↔ ∀ d : D, Γ x d ∈ W := by
  simp [listRecover]

/-- **`[KT22-E2]` Empty-Target Boundary Guard (`listRecover_empty`):**
Whenever the seed/degree alphabet `D` is nonempty, `listRecover Γ ∅ = ∅`. -/
@[simp] theorem listRecover_empty {L D R : Type} [Fintype L] [Fintype D] [Nonempty D]
    [DecidableEq R] (Γ : L → D → R) :
    listRecover Γ (∅ : Finset R) = ∅ := by
  ext x
  simp only [mem_listRecover_iff, Finset.notMem_empty, iff_false, not_forall]
  exact ⟨Classical.arbitrary D, not_false⟩

/-- Every left subset `S` is contained in `listRecover Γ (neighborSet Γ S)`. -/
theorem subset_listRecover_neighborSet {L D R : Type} [Fintype L] [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (S : Finset L) :
    S ⊆ listRecover Γ (neighborSet Γ S) := by
  intro x hx
  rw [mem_listRecover_iff]
  exact fun d => mem_neighborSet_of_mem Γ hx d

/-- Conversely, for any `S ⊆ listRecover Γ W`, `neighborSet Γ S ⊆ W`. -/
theorem neighborSet_subset_of_subset_listRecover {L D R : Type}
    [Fintype L] [Fintype D] [DecidableEq R]
    {Γ : L → D → R} {S : Finset L} {W : Finset R} (hS : S ⊆ listRecover Γ W) :
    neighborSet Γ S ⊆ W := by
  intro r hr
  rcases (mem_neighborSet_iff Γ S r).mp hr with ⟨x, hx, d, rfl⟩
  exact (mem_listRecover_iff Γ W x).mp (hS hx) d

/-- **`KT22 Lemma 7` (Fixed-Cardinality Expansion ↔ List-Recovery Characterization):**
For any `1 ≤ k`, every `k`-element left subset `S` has `|Γ(S)| ≥ A * k` if and only if every right
subset `W` with `|W| < A * k` (`|W| ≤ A * k - 1`) satisfies `|LIST(W)| < k` (`|LIST(W)| ≤ k - 1`). -/
theorem kt22_lemma7_fixed_card_iff {L D R : Type} [Fintype L] [Fintype D] [DecidableEq R]
    (Γ : L → D → R) {k : Nat} (_hk : 1 ≤ k) (A : Nat) :
    (∀ S : Finset L, S.card = k → A * k ≤ (neighborSet Γ S).card) ↔
      (∀ W : Finset R, W.card < A * k → (listRecover Γ W).card < k) := by
  constructor
  · intro hexp W hW
    by_contra hge
    push Not at hge
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge
    have hN_sub : neighborSet Γ S ⊆ W := neighborSet_subset_of_subset_listRecover hS_sub
    have h1 : A * k ≤ (neighborSet Γ S).card := hexp S hS_card
    have h2 : (neighborSet Γ S).card ≤ W.card := Finset.card_le_card hN_sub
    omega
  · intro hlist S hS_card
    by_contra hlt
    push Not at hlt
    have hcard_lt := hlist (neighborSet Γ S) hlt
    have hle : S.card ≤ (listRecover Γ (neighborSet Γ S)).card :=
      Finset.card_le_card (subset_listRecover_neighborSet Γ S)
    omega

/-- **`KT22 Lemma 7` (`IsNatVertexExpander` All-Sizes-`≤ K` Characterization):**
`IsNatVertexExpander Γ K A` holds if and only if for every `1 ≤ k ≤ K` and every `W` with
`|W| < A * k`, `(listRecover Γ W).card < k`. -/
theorem kt22_lemma7_isNatVertexExpander_iff {L D R : Type}
    [Fintype L] [Fintype D] [DecidableEq R] (Γ : L → D → R) (K A : Nat) :
    IsNatVertexExpander Γ K A ↔
      ∀ k : Nat, 1 ≤ k → k ≤ K → ∀ W : Finset R, W.card < A * k → (listRecover Γ W).card < k := by
  constructor
  · intro hexp k hk1 hkK
    refine (kt22_lemma7_fixed_card_iff Γ hk1 A).mp fun S hS => ?_
    simpa [hS] using hexp S (by omega)
  · intro hlist S hSK
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have hk1 : 1 ≤ S.card := by omega
      exact (kt22_lemma7_fixed_card_iff Γ hk1 A).mpr (hlist S.card hk1 hSK) S rfl

end MultiplicityGraphAndLemma7

/-! ## Section 2: `(1, n, ..., n - s)`-Weighted Interpolation (`Claim 16`) & Vanishing ODE (`Claim 17`) -/

section WeightedInterpolationAndClaim17

/-- Extends a finite jet tuple `w : MultRight R s` by `0` above order `s` to a total sequence `Nat → R`. -/
def rightToJet {R : Type*} [Zero R] {s : Nat} (w : MultRight R s) : Nat → R :=
  fun j => if h : j ≤ s then w.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0

/-- Evaluates a differential polynomial `Q : MvPolynomial DiffVar R` at `w = (α, w_0, ..., w_s)`. -/
noncomputable def evalMultRight {R : Type*} [CommSemiring R] {s : Nat}
    (w : MultRight R s) (Q : MvPolynomial DiffVar R) : R :=
  evalJetPoint w.1 (rightToJet w) Q

/-- `evalMultRight w` is an `R`-linear functional in `Q` (additivity). -/
theorem evalMultRight_add {R : Type*} [CommSemiring R] {s : Nat}
    (w : MultRight R s) (P Q : MvPolynomial DiffVar R) :
    evalMultRight w (P + Q) = evalMultRight w P + evalMultRight w Q := by
  simp [evalMultRight, evalJetPoint, map_add]

/-- `evalMultRight w` preserves scalar multiplication. -/
theorem evalMultRight_smul {R : Type*} [CommSemiring R] {s : Nat}
    (w : MultRight R s) (c : R) (Q : MvPolynomial DiffVar R) :
    evalMultRight w (c • Q) = c * evalMultRight w Q := by
  simp [evalMultRight, evalJetPoint, MvPolynomial.smul_eq_C_mul, map_mul]

/-- Whenever `UsesVarsUpTo s Q`, evaluating `compJet Q (msgToPoly f)` at `y` coincides with
`evalMultRight (multNeighbor s f y) Q`. -/
theorem eval_compJet_eq_evalMultRight {R : Type*} [CommSemiring R] {n s : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) (f : MsgPoly R n) (y : R) :
    (compJet Q (msgToPoly f)).eval y = evalMultRight (multNeighbor s f y) Q := by
  rw [eval_compJet]
  unfold evalMultRight
  refine evalJetPoint_congr_of_usesVarsUpTo hQ y fun j hj => ?_
  simp [rightToJet, multNeighbor, hj]

/-- Weight tuple `(1, n, n - 1, ..., n - s)` on `Fin (s + 2)` matching `ktWeight n` on
`(X, Y_0, ..., Y_s)` (`KT22 Claim 16`). -/
def ktSimplexWeight (n s : Nat) : Fin (s + 2) → Nat :=
  Fin.cons 1 (fun j : Fin (s + 1) => n - j.1)

/-- Positivity of `ktSimplexWeight n s`: when `s + 1 ≤ n`, every coordinate is `≥ 1`. -/
theorem one_le_ktSimplexWeight {n s : Nat} (hsn : s + 1 ≤ n) (i : Fin (s + 2)) :
    1 ≤ ktSimplexWeight n s i := by
  refine Fin.cases ?_ ?_ i
  · simp [ktSimplexWeight]
  · intro j
    simp only [ktSimplexWeight, Fin.cons_succ]
    have hj : j.1 ≤ s := Nat.le_of_lt_succ j.isLt
    omega

/-- Product of `ktSimplexWeight n s` equals `∏ j : Fin (s + 1), (n - j.1)`. -/
theorem prod_ktSimplexWeight (n s : Nat) :
    ∏ i : Fin (s + 2), ktSimplexWeight n s i = ∏ j : Fin (s + 1), (n - j.1) := by
  rw [Fin.prod_univ_succ]
  simp [ktSimplexWeight]

/-- Embeds an exponent `(s + 2)`-tuple `e : Fin (s + 2) → Nat` as a finitely supported monomial
`X ^ (e 0) * ∏_{j = 0}^s Y_j ^ (e (j + 1))` in `DiffVar →₀ Nat`. -/
noncomputable def tupleToDiffMonomial {s : Nat} (e : Fin (s + 2) → Nat) : DiffVar →₀ Nat :=
  Finsupp.single DiffVar.X (e 0) +
    ∑ j : Fin (s + 1), Finsupp.single (DiffVar.Y j.1) (e j.succ)

/-- Evaluating `tupleToDiffMonomial e` at `DiffVar.X` yields `e 0`. -/
@[simp] theorem tupleToDiffMonomial_X {s : Nat} (e : Fin (s + 2) → Nat) :
    tupleToDiffMonomial e DiffVar.X = e 0 := by
  unfold tupleToDiffMonomial
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finsetSum_apply]
  have hz : ∑ j : Fin (s + 1),
      (Finsupp.single (DiffVar.Y j.1) (e j.succ) : DiffVar →₀ Nat) DiffVar.X = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : DiffVar.Y j.1 ≠ DiffVar.X := fun h => DiffVar.noConfusion h
    simp [Finsupp.single_apply, hne]
  rw [hz, add_zero]

/-- Evaluating `tupleToDiffMonomial e` at `DiffVar.Y k` yields `e (k + 1)` for `k ≤ s` and `0` for `k > s`. -/
theorem tupleToDiffMonomial_Y {s : Nat} (e : Fin (s + 2) → Nat) (k : Nat) :
    tupleToDiffMonomial e (DiffVar.Y k) =
      if hk : k ≤ s then e (Fin.succ ⟨k, Nat.lt_succ_of_le hk⟩) else 0 := by
  unfold tupleToDiffMonomial
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
  have hX0 : (Finsupp.single DiffVar.X (e 0) : DiffVar →₀ Nat) (DiffVar.Y k) = 0 := by
    have hne : DiffVar.X ≠ DiffVar.Y k := fun h => DiffVar.noConfusion h
    simp [Finsupp.single_apply, hne]
  rw [hX0, zero_add]
  by_cases hk : k ≤ s
  · simp only [hk, ↓reduceIte]
    let jk : Fin (s + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    rw [Finset.sum_eq_single jk]
    · simp [jk]
    · intro j _ hne
      have hne_var : DiffVar.Y j.1 ≠ DiffVar.Y k := fun h => by
        cases h
        exact hne (Fin.ext rfl)
      simp [Finsupp.single_apply, hne_var]
    · intro hnot
      exact absurd (Finset.mem_univ jk) hnot
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne_var : DiffVar.Y j.1 ≠ DiffVar.Y k := fun h => by
      cases h
      have : j.1 ≤ s := Nat.le_of_lt_succ j.isLt
      exact hk this
    simp [Finsupp.single_apply, hne_var]

/-- `tupleToDiffMonomial` is injective on `Fin (s + 2) → Nat`. -/
theorem tupleToDiffMonomial_injective (s : Nat) :
    Function.Injective (tupleToDiffMonomial (s := s)) := by
  intro e₁ e₂ heq
  funext i
  refine Fin.cases ?_ ?_ i
  · have h := congrArg (fun m : DiffVar →₀ Nat => m DiffVar.X) heq
    simpa using h
  · intro j
    have hj : j.1 ≤ s := Nat.le_of_lt_succ j.isLt
    have h := congrArg (fun m : DiffVar →₀ Nat => m (DiffVar.Y j.1)) heq
    simpa [tupleToDiffMonomial_Y, hj] using h

/-- Exact weight preservation: `monomialWeight (ktWeight n) (tupleToDiffMonomial e) =
weightedTupleDeg (ktSimplexWeight n s) e`. -/
theorem monomialWeight_tupleToDiffMonomial (n s : Nat) (e : Fin (s + 2) → Nat) :
    monomialWeight (ktWeight n) (tupleToDiffMonomial e) =
      weightedTupleDeg (ktSimplexWeight n s) e := by
  unfold tupleToDiffMonomial
  rw [monomialWeight_add, monomialWeight_single]
  have hsum : ∀ (I : Finset (Fin (s + 1))),
      monomialWeight (ktWeight n)
        (∑ j ∈ I, Finsupp.single (DiffVar.Y j.1) (e j.succ)) =
      ∑ j ∈ I, (n - j.1) * e j.succ := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp [monomialWeight]
    | @insert a I ha ih =>
      rw [Finset.sum_insert ha, monomialWeight_add, monomialWeight_single, ih,
        Finset.sum_insert ha]
      rfl
  rw [hsum Finset.univ]
  unfold weightedTupleDeg
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [ktWeight, ktSimplexWeight, Fin.cons_zero, Fin.cons_succ]

/-- `F`-linear embedding from coefficient vectors on `weightedSimplex (ktSimplexWeight n s) D`
into `MvPolynomial DiffVar F`. -/
noncomputable def polyOfSimplexCoeffs (F : Type*) [CommSemiring F] (n s D : Nat) :
    (↥(weightedSimplex (ktSimplexWeight n s) D) → F) →ₗ[F] MvPolynomial DiffVar F where
  toFun c :=
    ∑ e : ↥(weightedSimplex (ktSimplexWeight n s) D),
      MvPolynomial.monomial (tupleToDiffMonomial e.1) (c e)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ext m
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]

/-- Injectivity of `polyOfSimplexCoeffs F n s D`. -/
theorem polyOfSimplexCoeffs_injective (F : Type*) [CommSemiring F] (n s D : Nat) :
    Function.Injective (polyOfSimplexCoeffs F n s D) := by
  classical
  intro c₁ c₂ heq
  funext e
  have hcoeff := congrArg (fun Q => Q.coeff (tupleToDiffMonomial e.1)) heq
  have hextract : ∀ c : ↥(weightedSimplex (ktSimplexWeight n s) D) → F,
      (polyOfSimplexCoeffs F n s D c).coeff (tupleToDiffMonomial e.1) = c e := by
    intro c
    unfold polyOfSimplexCoeffs
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single e]
    · simp [MvPolynomial.coeff_monomial]
    · intro e' _ hne
      have hne_m : tupleToDiffMonomial e'.1 ≠ tupleToDiffMonomial e.1 := fun hm =>
        hne (Subtype.ext (tupleToDiffMonomial_injective s hm))
      simp [MvPolynomial.coeff_monomial, hne_m]
    · intro hnot
      exact absurd (Finset.mem_univ e) hnot
  rwa [hextract c₁, hextract c₂] at hcoeff

/-- Every polynomial in the image of `polyOfSimplexCoeffs F n s D` uses variables at most up to `Y_s`. -/
theorem usesVarsUpTo_polyOfSimplexCoeffs {F : Type*} [CommSemiring F] (n s D : Nat)
    (c : ↥(weightedSimplex (ktSimplexWeight n s) D) → F) :
    UsesVarsUpTo s (polyOfSimplexCoeffs F n s D c) := by
  unfold polyOfSimplexCoeffs
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine usesVarsUpTo_finset_sum _ _ fun e _ m hm j hj => ?_
  have hm_eq : m = tupleToDiffMonomial e.1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  rw [hm_eq, tupleToDiffMonomial_Y]
  have hnot : ¬(j ≤ s) := by omega
  simp [hnot]

/-- When `s + 1 ≤ n`, every polynomial in the image of `polyOfSimplexCoeffs F n s D` has
`(1, n, ..., n - s)`-weighted degree `≤ D`. -/
theorem weightedDeg_polyOfSimplexCoeffs_le {F : Type*} [CommSemiring F] {n s : Nat}
    (hsn : s + 1 ≤ n) (D : Nat)
    (c : ↥(weightedSimplex (ktSimplexWeight n s) D) → F) :
    weightedDeg (ktWeight n) (polyOfSimplexCoeffs F n s D c) ≤ D := by
  unfold polyOfSimplexCoeffs
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine weightedDeg_finset_sum_le (ktWeight n) _ _ fun e _ => ?_
  refine le_trans (weightedDeg_monomial_le (ktWeight n) _ _) ?_
  rw [monomialWeight_tupleToDiffMonomial]
  exact (mem_weightedSimplex_iff (one_le_ktSimplexWeight hsn) D e.1).mp e.2

/-- **`KT22 Claim 16` (Existence of Non-Zero Low-Weighted-Degree Vanishing Polynomial):**
Over any field `F`, for any `s + 1 ≤ n`, target set `W : Finset (MultRight F s)`, and degree budget
`D : Nat` satisfying
`W.card * (s + 2).factorial * (∏ j : Fin (s + 1), (n - j.1)) ≤ D ^ (s + 2)`,
there exists a non-zero differential polynomial `Q : MvPolynomial DiffVar F` such that:
1. `Q ≠ 0`,
2. `UsesVarsUpTo s Q`,
3. `weightedDeg (ktWeight n) Q ≤ D`, and
4. `∀ w ∈ W, evalMultRight w Q = 0`. -/
theorem kt22_claim16_exists_vanishing_poly {F : Type*} [Field F] {n s D : Nat}
    (hsn : s + 1 ≤ n) (W : Finset (MultRight F s))
    (hD : W.card * (s + 2).factorial * (∏ j : Fin (s + 1), (n - j.1)) ≤ D ^ (s + 2)) :
    ∃ Q : MvPolynomial DiffVar F,
      Q ≠ 0 ∧
      UsesVarsUpTo s Q ∧
      weightedDeg (ktWeight n) Q ≤ D ∧
      ∀ w ∈ W, evalMultRight w Q = 0 := by
  let S := weightedSimplex (ktSimplexWeight n s) D
  have hw_pos : ∀ i : Fin (s + 2), 1 ≤ ktSimplexWeight n s i := one_le_ktSimplexWeight hsn
  have hbd := beged_dov_simplex_lower_bound_strict (by omega : 1 ≤ s + 2) hw_pos D
  rw [prod_ktSimplexWeight] at hbd
  have hpos_den : 0 < (s + 2).factorial * ∏ j : Fin (s + 1), (n - j.1) :=
    Nat.mul_pos (Nat.factorial_pos _)
      (Finset.prod_pos fun j _ => by have := Nat.le_of_lt_succ j.isLt; omega)
  have hcard_lt : W.card < S.card := by
    have hlt_mul :
        W.card * ((s + 2).factorial * ∏ j : Fin (s + 1), (n - j.1)) <
          S.card * ((s + 2).factorial * ∏ j : Fin (s + 1), (n - j.1)) := by
      calc
        W.card * ((s + 2).factorial * ∏ j : Fin (s + 1), (n - j.1))
            = W.card * (s + 2).factorial * ∏ j : Fin (s + 1), (n - j.1) := by ring
        _ ≤ D ^ (s + 2) := hD
        _ < (s + 2).factorial * (∏ j : Fin (s + 1), (n - j.1)) * S.card := hbd
        _ = S.card * ((s + 2).factorial * ∏ j : Fin (s + 1), (n - j.1)) := by ring
    exact (Nat.mul_lt_mul_right hpos_den).mp hlt_mul
  let evalMap : (↥S → F) →ₗ[F] (↥W → F) :=
    { toFun := fun c w => evalMultRight w.1 (polyOfSimplexCoeffs F n s D c)
      map_add' := fun c₁ c₂ => by
        funext w
        simp [map_add, evalMultRight_add]
      map_smul' := fun r c => by
        funext w
        simp [map_smul, evalMultRight_smul] }
  have hnot_inj : ¬Function.Injective evalMap := by
    intro hinj
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hfr
    omega
  have hex_ker : ∃ c : ↥S → F, c ≠ 0 ∧ evalMap c = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    exact hall c hne hc
  rcases hex_ker with ⟨c, hc_ne, hc_zero⟩
  refine ⟨polyOfSimplexCoeffs F n s D c, ?_, usesVarsUpTo_polyOfSimplexCoeffs n s D c,
    weightedDeg_polyOfSimplexCoeffs_le hsn D c, ?_⟩
  · intro hQ0
    apply hc_ne
    apply polyOfSimplexCoeffs_injective F n s D
    simpa using hQ0
  · intro w hw
    exact congrFun hc_zero ⟨w, hw⟩

/-- Univariate degree bound on `compJet Q (msgToPoly f)`:
`(compJet Q (msgToPoly f)).natDegree ≤ weightedDeg (ktWeight n) Q`. -/
theorem natDegree_compJet_msgToPoly_le {R : Type*} [CommSemiring R] {n : Nat}
    (Q : MvPolynomial DiffVar R) (f : MsgPoly R n) :
    (compJet Q (msgToPoly f)).natDegree ≤ weightedDeg (ktWeight n) Q := by
  classical
  have hvar_deg : ∀ v : DiffVar, (jetSubst (msgToPoly f) v).natDegree ≤ ktWeight n v := by
    intro v
    cases v with
    | X =>
      simp only [jetSubst, ktWeight]
      exact Polynomial.natDegree_X_le
    | Y j =>
      simp only [jetSubst, ktWeight]
      calc
        (iterDeriv j (msgToPoly f)).natDegree
            ≤ (msgToPoly f).natDegree - j := natDegree_iterDeriv_le j (msgToPoly f)
        _ ≤ (n - 1) - j := Nat.sub_le_sub_right (natDegree_msgToPoly_le f) j
        _ ≤ n - j := by omega
  unfold compJet
  conv_lhs => rw [Q.as_sum, map_sum]
  have hterm : ∀ m ∈ Q.support,
      (MvPolynomial.aeval (jetSubst (msgToPoly f))
          (MvPolynomial.monomial m (Q.coeff m))).natDegree ≤
        weightedDeg (ktWeight n) Q := by
    intro m hm
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    calc
      (Polynomial.C (Q.coeff m) *
          m.prod fun v k => (jetSubst (msgToPoly f) v) ^ k).natDegree
          ≤ (m.prod fun v k => (jetSubst (msgToPoly f) v) ^ k).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
      _ ≤ m.sum fun v k => ((jetSubst (msgToPoly f) v) ^ k).natDegree := by
            unfold Finsupp.prod Finsupp.sum
            exact Polynomial.natDegree_prod_le _ _
      _ ≤ m.sum fun v k => ktWeight n v * k := by
            unfold Finsupp.sum
            refine Finset.sum_le_sum fun v _ => ?_
            calc
              ((jetSubst (msgToPoly f) v) ^ (m v)).natDegree
                  ≤ m v * (jetSubst (msgToPoly f) v).natDegree := Polynomial.natDegree_pow_le
              _ ≤ m v * ktWeight n v := Nat.mul_le_mul_left (m v) (hvar_deg v)
              _ = ktWeight n v * m v := mul_comm _ _
      _ = monomialWeight (ktWeight n) m := rfl
      _ ≤ weightedDeg (ktWeight n) Q := Finset.le_sup hm
  have hsum_le : ∀ (I : Finset (DiffVar →₀ Nat)),
      (∀ m ∈ I,
        (MvPolynomial.aeval (jetSubst (msgToPoly f))
            (MvPolynomial.monomial m (Q.coeff m))).natDegree ≤
          weightedDeg (ktWeight n) Q) →
      (∑ m ∈ I, MvPolynomial.aeval (jetSubst (msgToPoly f))
          (MvPolynomial.monomial m (Q.coeff m))).natDegree ≤
        weightedDeg (ktWeight n) Q := by
    intro I
    induction I using Finset.induction_on with
    | empty => intro _; simp
    | @insert m I hmI ih =>
      intro hI
      rw [Finset.sum_insert hmI]
      exact le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (hI m (Finset.mem_insert_self m I))
          (ih fun m' hm' => hI m' (Finset.mem_insert_of_mem hm')))
  exact hsum_le Q.support hterm

/-- A univariate polynomial `P : Polynomial F` over a finite field `F` of degree `≤ D` has at most
`D` roots (`(Finset.univ.filter fun x : F => P.eval x = 0).card ≤ D` when `P ≠ 0`), hence at least
`|F| - D` non-roots! -/
theorem card_eval_ne_zero_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {P : Polynomial F} (hP : P ≠ 0) {D : Nat} (hdeg : P.natDegree ≤ D) :
    Fintype.card F - D ≤ (Finset.univ.filter fun x : F => P.eval x ≠ 0).card := by
  let Z : Finset F := Finset.univ.filter fun x : F => P.eval x = 0
  let NZ : Finset F := Finset.univ.filter fun x : F => P.eval x ≠ 0
  have hpart : Z.card + NZ.card = Fintype.card F := by
    have hdisj : Disjoint Z NZ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Z ∪ NZ = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Z, NZ]
      exact em (P.eval x = 0)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hZ_sub : Z ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
    exact (Finset.mem_filter.mp hx).2
  have hZ_le : Z.card ≤ D := by
    calc
      Z.card ≤ P.roots.toFinset.card := Finset.card_le_card hZ_sub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ D := hdeg
  change Fintype.card F - D ≤ NZ.card
  omega

/-- **`KT22 Claim 17` (Every `f ∈ LIST(W)` Solves the Algebraic ODE `Q ∘ df = 0`):**
Over any finite field `F`, if `UsesVarsUpTo s Q`, `weightedDeg (ktWeight n) Q ≤ D < Fintype.card F`,
`∀ w ∈ W, evalMultRight w Q = 0`, and `f ∈ listRecover (multNeighbor s) W`, then
`compJet Q (msgToPoly f) = 0`. -/
theorem kt22_claim17_compJet_eq_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n s D : Nat} {Q : MvPolynomial DiffVar F} (hQ_vars : UsesVarsUpTo s Q)
    (hQ_deg : weightedDeg (ktWeight n) Q ≤ D) (hDq : D < Fintype.card F)
    {W : Finset (MultRight F s)} (hW : ∀ w ∈ W, evalMultRight w Q = 0)
    {f : MsgPoly F n} (hf : f ∈ listRecover (multNeighbor s) W) :
    compJet Q (msgToPoly f) = 0 := by
  by_contra hne
  have hdeg : (compJet Q (msgToPoly f)).natDegree ≤ D :=
    le_trans (natDegree_compJet_msgToPoly_le Q f) hQ_deg
  have hnz_card := card_eval_ne_zero_ge hne hdeg
  have hpos : 1 ≤ (Finset.univ.filter fun y : F => (compJet Q (msgToPoly f)).eval y ≠ 0).card := by
    omega
  rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
  have heval_ne : (compJet Q (msgToPoly f)).eval y ≠ 0 := (Finset.mem_filter.mp hy).2
  rw [eval_compJet_eq_evalMultRight hQ_vars f y] at heval_ne
  exact heval_ne (hW (multNeighbor s f y) ((mem_listRecover_iff _ _ _).mp hf y))

end WeightedInterpolationAndClaim17

/-! ## Section 3: Repaired `Algorithm 1 Solve`, `Lemma 18`, `Lemma 19`, & `Algorithm 2` -/

section RepairedSolveAndAnalysis

/-- For every finite field `F`, `ringChar F ≤ Fintype.card F`, so `D < ringChar F` automatically
implies `D < Fintype.card F`. -/
theorem ringChar_le_card_of_finite_field (F : Type*) [Field F] [Fintype F] :
    ringChar F ≤ Fintype.card F := by
  let p := ringChar F
  have _hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hinj : Function.Injective φ := φ.injective
  simpa [ZMod.card p] using Fintype.card_le_of_injective φ hinj

/-- If `UsesVarsUpTo s Q`, then `maxVarOrder Q ≤ s`. -/
theorem maxVarOrder_le_of_usesVarsUpTo {R : Type*} [CommSemiring R] {s : Nat}
    {Q : MvPolynomial DiffVar R} (hQ : UsesVarsUpTo s Q) :
    maxVarOrder Q ≤ s := by
  unfold maxVarOrder
  refine Finset.sup_le fun v hv => ?_
  cases v with
  | X => exact Nat.zero_le s
  | Y j =>
    dsimp only
    by_contra hgt
    exact notMem_vars_of_usesVarsUpTo hQ (by omega) hv

/-- When `weightedDeg yTotalWeight Q = 0` and `Q ≠ 0`, `Q` depends only on `X` and `compJet Q g ≠ 0`
for EVERY univariate polynomial `g : Polynomial R` (`KT22 Lemma 18` Base Case). -/
theorem compJet_ne_zero_of_yTotal_eq_zero {R : Type*} [CommSemiring R]
    {Q : MvPolynomial DiffVar R} (hQ : Q ≠ 0) (hy0 : weightedDeg yTotalWeight Q = 0)
    (g : Polynomial R) :
    compJet Q g ≠ 0 := by
  classical
  have hm_single : ∀ m ∈ Q.support, m = Finsupp.single DiffVar.X (m DiffVar.X) := by
    intro m hm
    ext v
    cases v with
    | X => simp
    | Y j =>
      have hle : monomialWeight yTotalWeight m ≤ 0 := by
        rw [← hy0]
        exact Finset.le_sup hm
      have hj0 : m (DiffVar.Y j) = 0 := by
        by_contra hne
        have hmem : DiffVar.Y j ∈ m.support := Finsupp.mem_support_iff.mpr hne
        have h1 : 1 ≤ monomialWeight yTotalWeight m := by
          unfold monomialWeight Finsupp.sum
          dsimp only
          calc
            1 ≤ yTotalWeight (DiffVar.Y j) * m (DiffVar.Y j) := by
                  simp only [yTotalWeight, one_mul]
                  omega
            _ ≤ ∑ w ∈ m.support, yTotalWeight w * m w :=
                  Finset.single_le_sum (f := fun w => yTotalWeight w * m w)
                    (fun _ _ => Nat.zero_le _) hmem
        omega
      have hne_var : DiffVar.X ≠ DiffVar.Y j := fun h => DiffVar.noConfusion h
      simp [hj0, Finsupp.single_apply, hne_var]
  rcases MvPolynomial.support_nonempty.mpr hQ with ⟨m₀, hm₀⟩
  intro hcomp0
  have hcoeff0 : (compJet Q g).coeff (m₀ DiffVar.X) = 0 := by rw [hcomp0, Polynomial.coeff_zero]
  have hcomp_coeff : (compJet Q g).coeff (m₀ DiffVar.X) = Q.coeff m₀ := by
    unfold compJet
    rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single m₀]
    · let k₀ := m₀ DiffVar.X
      have hm₀_eq : m₀ = Finsupp.single DiffVar.X k₀ := hm_single m₀ hm₀
      have hmon : MvPolynomial.monomial m₀ (Q.coeff m₀) =
          MvPolynomial.monomial (Finsupp.single DiffVar.X k₀) (Q.coeff m₀) := by
        rw [← hm₀_eq]
      rw [hmon, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
      have hprod :
          ((Finsupp.single DiffVar.X k₀).prod fun i k => (jetSubst g i) ^ k) =
            (jetSubst g DiffVar.X) ^ k₀ :=
        Finsupp.prod_single_index (pow_zero (jetSubst g DiffVar.X))
      rw [hprod]
      simp [jetSubst, k₀]
    · intro m hm hne
      let km := m DiffVar.X
      have hm_eq : m = Finsupp.single DiffVar.X km := hm_single m hm
      have hne_deg : km ≠ m₀ DiffVar.X := fun hdeg => by
        apply hne
        rw [hm_eq, hdeg, ← hm_single m₀ hm₀]
      have hmon : MvPolynomial.monomial m (Q.coeff m) =
          MvPolynomial.monomial (Finsupp.single DiffVar.X km) (Q.coeff m) := by
        rw [← hm_eq]
      rw [hmon, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
      have hprod :
          ((Finsupp.single DiffVar.X km).prod fun i k => (jetSubst g i) ^ k) =
            (jetSubst g DiffVar.X) ^ km :=
        Finsupp.prod_single_index (pow_zero (jetSubst g DiffVar.X))
      rw [hprod]
      simp [jetSubst, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne_deg]
    · intro hnot
      exact absurd hm₀ hnot
  rw [hcomp_coeff] at hcoeff0
  exact MvPolynomial.mem_support_iff.mp hm₀ hcoeff0

/-- When `1 ≤ weightedDeg yTotalWeight Q`, the top variable `DiffVar.Y (maxVarOrder Q)` genuinely
appears in `Q.vars` (`KT22 Algorithm 1` Line 2). -/
theorem mem_vars_topY_of_yTotal_pos {R : Type*} [CommSemiring R]
    {Q : MvPolynomial DiffVar R} (hy : 1 ≤ weightedDeg yTotalWeight Q) :
    DiffVar.Y (maxVarOrder Q) ∈ Q.vars := by
  classical
  have hex_y : ∃ j : Nat, DiffVar.Y j ∈ Q.vars := by
    by_contra hall
    push Not at hall
    have h0 : weightedDeg yTotalWeight Q ≤ 0 := by
      unfold weightedDeg
      refine Finset.sup_le fun m hm => ?_
      unfold monomialWeight Finsupp.sum
      refine le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
      cases v with
      | X => simp [yTotalWeight]
      | Y j =>
        exfalso
        apply hall j
        rw [MvPolynomial.mem_vars_iff_mem_support]
        exact ⟨m, hm, hv⟩
    omega
  rcases hex_y with ⟨j₀, hj₀⟩
  let yIndices : Finset Nat :=
    Q.vars.biUnion fun
      | DiffVar.X => ∅
      | DiffVar.Y j => {j}
  have hj₀_mem : j₀ ∈ yIndices := by
    simp only [yIndices, Finset.mem_biUnion]
    exact ⟨DiffVar.Y j₀, hj₀, Finset.mem_singleton_self j₀⟩
  have hne : yIndices.Nonempty := ⟨j₀, hj₀_mem⟩
  let M := yIndices.max' hne
  have hM_mem : M ∈ yIndices := Finset.max'_mem yIndices hne
  have hM_vars : DiffVar.Y M ∈ Q.vars := by
    rcases Finset.mem_biUnion.mp hM_mem with ⟨v, hv, hvM⟩
    cases v with
    | X => simp at hvM
    | Y j =>
      dsimp only at hvM
      have hjM : M = j := Finset.mem_singleton.mp hvM
      rwa [hjM]
  have hM_eq : maxVarOrder Q = M := by
    apply le_antisymm
    · unfold maxVarOrder
      refine Finset.sup_le fun v hv => ?_
      cases v with
      | X => exact Nat.zero_le M
      | Y j =>
        have hjm : j ∈ yIndices := Finset.mem_biUnion.mpr ⟨DiffVar.Y j, hv, Finset.mem_singleton_self j⟩
        exact Finset.le_max' yIndices j hjm
    · exact Finset.le_sup (f := fun | DiffVar.X => 0 | DiffVar.Y k => k) hM_vars
  rwa [hM_eq]

/-- **`[KT22-E1]` Core Separant Non-Vanishing & Degree-Drop Lemma:**
Over any field `F`, if `s + 1 ≤ n`, `UsesVarsUpTo s Q`, `1 ≤ weightedDeg yTotalWeight Q`,
`weightedDeg (ktWeight n) Q ≤ D`, and **`ringChar F = 0 ∨ D < ringChar F`**, then for
`sStar := maxVarOrder Q`:
1. `separant sStar Q ≠ 0`,
2. `UsesVarsUpTo s (separant sStar Q)`,
3. `weightedDeg (ktWeight n) (separant sStar Q) ≤ weightedDeg (ktWeight n) Q`, and
4. `weightedDeg yTotalWeight (separant sStar Q) < weightedDeg yTotalWeight Q`. -/
theorem separant_top_ne_zero_of_lt_char {F : Type*} [Field F] {n s D : Nat}
    (hsn : s + 1 ≤ n) {Q : MvPolynomial DiffVar F}
    (hQ_vars : UsesVarsUpTo s Q) (hy_pos : 1 ≤ weightedDeg yTotalWeight Q)
    (hQ_deg : weightedDeg (ktWeight n) Q ≤ D)
    (hchar_D : ringChar F = 0 ∨ D < ringChar F) :
    let sStar := maxVarOrder Q
    separant sStar Q ≠ 0 ∧
    UsesVarsUpTo s (separant sStar Q) ∧
    weightedDeg (ktWeight n) (separant sStar Q) ≤ weightedDeg (ktWeight n) Q ∧
    weightedDeg yTotalWeight (separant sStar Q) < weightedDeg yTotalWeight Q := by
  classical
  intro sStar
  have hsStar_le : sStar ≤ s := maxVarOrder_le_of_usesVarsUpTo hQ_vars
  have hmem_vars : DiffVar.Y sStar ∈ Q.vars := mem_vars_topY_of_yTotal_pos hy_pos
  rw [MvPolynomial.mem_vars_iff_mem_support] at hmem_vars
  rcases hmem_vars with ⟨m, hm_supp, hm_var⟩
  have he_pos : 1 ≤ m (DiffVar.Y sStar) :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_var)
  have hwt_pos : 1 ≤ n - sStar := by omega
  have he_le_D : m (DiffVar.Y sStar) ≤ D := by
    have hmon_le : monomialWeight (ktWeight n) m ≤ D :=
      le_trans (Finset.le_sup hm_supp) hQ_deg
    have hterm_le : (n - sStar) * m (DiffVar.Y sStar) ≤ monomialWeight (ktWeight n) m := by
      unfold monomialWeight Finsupp.sum
      dsimp only
      simpa [ktWeight] using
        Finset.single_le_sum (f := fun v => ktWeight n v * m v) (fun _ _ => Nat.zero_le _) hm_var
    calc
      m (DiffVar.Y sStar) = 1 * m (DiffVar.Y sStar) := (one_mul _).symm
      _ ≤ (n - sStar) * m (DiffVar.Y sStar) := Nat.mul_le_mul_right _ hwt_pos
      _ ≤ monomialWeight (ktWeight n) m := hterm_le
      _ ≤ D := hmon_le
  have he_cast_ne : ((m (DiffVar.Y sStar) : Nat) : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ m (DiffVar.Y sStar) := (ringChar.spec F _).mp h0
    rcases hchar_D with hc0 | hlt
    · rw [hc0, zero_dvd_iff] at hdvd
      omega
    · have hle_c := Nat.le_of_dvd he_pos hdvd
      omega
  have hsep_ne : separant sStar Q ≠ 0 := by
    intro hsep0
    let m' : DiffVar →₀ Nat := m - Finsupp.single (DiffVar.Y sStar) 1
    have hm_add : m' + Finsupp.single (DiffVar.Y sStar) 1 = m := by
      ext v
      by_cases hv : v = DiffVar.Y sStar
      · subst hv
        simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [m', Finsupp.single_apply, hv]
    have hcoeff : (separant sStar Q).coeff m' = 0 := by simp [hsep0]
    unfold separant at hcoeff
    rw [MvPolynomial.coeff_pderiv, hm_add] at hcoeff
    have hm'_succ : m' (DiffVar.Y sStar) + 1 = m (DiffVar.Y sStar) := by
      simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    have hcast_eq : (m' (DiffVar.Y sStar) : F) + 1 = ((m (DiffVar.Y sStar) : Nat) : F) := by
      rw [← hm'_succ]
      push_cast
      rfl
    rw [hcast_eq] at hcoeff
    exact (mul_eq_zero.mp hcoeff).elim (MvPolynomial.mem_support_iff.mp hm_supp) he_cast_ne
  have hsep_vars : UsesVarsUpTo s (separant sStar Q) :=
    usesVarsUpTo_pderiv (DiffVar.Y sStar) hQ_vars
  have hsep_kt : weightedDeg (ktWeight n) (separant sStar Q) ≤ weightedDeg (ktWeight n) Q :=
    le_trans (weightedDeg_pderiv_le (ktWeight n) (DiffVar.Y sStar) Q) (Nat.sub_le _ _)
  have hsep_y : weightedDeg yTotalWeight (separant sStar Q) < weightedDeg yTotalWeight Q := by
    have hle : weightedDeg yTotalWeight (separant sStar Q) ≤ weightedDeg yTotalWeight Q - 1 := by
      simpa [yTotalWeight, separant] using weightedDeg_pderiv_le yTotalWeight (DiffVar.Y sStar) Q
    omega
  exact ⟨hsep_ne, hsep_vars, hsep_kt, hsep_y⟩

/-- Fuel-indexed recursive worker for **Repaired `Algorithm 1 Solve(Q, W)`**
(reconstructing from `s* = maxVarOrder Q` `[KT22-E1]` and enforcing `compJet Q (msgToPoly f) = 0`
in Line 7 `[P2-KT22-LEM19]`). -/
noncomputable def solveODEAux {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Nat → (n s : Nat) → MvPolynomial DiffVar F → Finset (MultRight F s) → Finset (MsgPoly F n)
  | 0, _, _, _, _ => ∅
  | fuel + 1, n, s, Q, W =>
      if weightedDeg yTotalWeight Q = 0 then
        ∅
      else
        let sStar := maxVarOrder Q
        let W1 := W.filter fun w => evalMultRight w (separant sStar Q) ≠ 0
        let cand := W1.image fun w => reconstructODEMsgPoly n sStar Q w.1 (rightToJet w)
        let L1 := cand.filter fun f =>
          (∀ y : F, multNeighbor s f y ∈ W) ∧ compJet Q (msgToPoly f) = 0
        let W0 := W.filter fun w => evalMultRight w (separant sStar Q) = 0
        let L0 := solveODEAux fuel n s (separant sStar Q) W0
        L0 ∪ L1

/-- Fuel invariance: any two fuel budgets `≥ weightedDeg yTotalWeight Q` produce identical lists. -/
theorem solveODEAux_eq_of_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {fuel₁ fuel₂ : Nat} (n s : Nat) (Q : MvPolynomial DiffVar F) (W : Finset (MultRight F s))
    (hf₁ : weightedDeg yTotalWeight Q ≤ fuel₁)
    (hf₂ : weightedDeg yTotalWeight Q ≤ fuel₂) :
    solveODEAux fuel₁ n s Q W = solveODEAux fuel₂ n s Q W := by
  induction fuel₁ generalizing fuel₂ Q W with
  | zero =>
    have hy0 : weightedDeg yTotalWeight Q = 0 := by omega
    cases fuel₂ with
    | zero => rfl
    | succ f₂ => simp [solveODEAux, hy0]
  | succ f₁ ih =>
    by_cases hy0 : weightedDeg yTotalWeight Q = 0
    · cases fuel₂ with
      | zero => simp [solveODEAux, hy0]
      | succ f₂ => simp [solveODEAux, hy0]
    · cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        simp only [solveODEAux, hy0, ↓reduceIte]
        have hdrop : weightedDeg yTotalWeight (separant (maxVarOrder Q) Q) ≤
            weightedDeg yTotalWeight Q - 1 := by
          simpa [yTotalWeight, separant] using
            weightedDeg_pderiv_le yTotalWeight (DiffVar.Y (maxVarOrder Q)) Q
        rw [ih (fuel₂ := f₂) _ _ (by omega) (by omega)]

/-- **Repaired `KT22 Algorithm 1 Solve(Q, W)` (`solveODE`):**
Outputs all `f : MsgPoly F n` with `Γ(f) ⊆ W` and `Q ∘ df = 0`, reconstructing from `s*` (`[KT22-E1]`)
and filtering by `compJet Q (msgToPoly f) = 0` (`[P2-KT22-LEM19]`). -/
noncomputable def solveODE {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n s : Nat) (Q : MvPolynomial DiffVar F) (W : Finset (MultRight F s)) :
    Finset (MsgPoly F n) :=
  solveODEAux (weightedDeg yTotalWeight Q) n s Q W

/-- Base-case unfolding of `solveODE` when `weightedDeg yTotalWeight Q = 0`. -/
theorem solveODE_eq_empty_of_yTotal_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n s : Nat) {Q : MvPolynomial DiffVar F} (hy0 : weightedDeg yTotalWeight Q = 0)
    (W : Finset (MultRight F s)) :
    solveODE n s Q W = ∅ := by
  simp [solveODE, hy0, solveODEAux]

/-- Positive-order unfolding of `solveODE` matching **Repaired `Algorithm 1` Lines 2–10**. -/
theorem solveODE_unfold_of_yTotal_pos {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n s : Nat) {Q : MvPolynomial DiffVar F} (hy : 1 ≤ weightedDeg yTotalWeight Q)
    (W : Finset (MultRight F s)) :
    let sStar := maxVarOrder Q
    let W1 := W.filter fun w => evalMultRight w (separant sStar Q) ≠ 0
    let cand := W1.image fun w => reconstructODEMsgPoly n sStar Q w.1 (rightToJet w)
    let L1 := cand.filter fun f =>
      (∀ y : F, multNeighbor s f y ∈ W) ∧ compJet Q (msgToPoly f) = 0
    let W0 := W.filter fun w => evalMultRight w (separant sStar Q) = 0
    solveODE n s Q W = solveODE n s (separant sStar Q) W0 ∪ L1 := by
  intro sStar W1 cand L1 W0
  unfold solveODE
  have hy_ne : weightedDeg yTotalWeight Q ≠ 0 := by omega
  obtain ⟨k, hk⟩ : ∃ k : Nat, weightedDeg yTotalWeight Q = k + 1 :=
    ⟨weightedDeg yTotalWeight Q - 1, by omega⟩
  conv_lhs => rw [hk]
  simp only [solveODEAux, hy_ne, ↓reduceIte]
  dsimp only [sStar, W1, cand, L1, W0]
  have hdrop : weightedDeg yTotalWeight (separant (maxVarOrder Q) Q) ≤ k := by
    have hle : weightedDeg yTotalWeight (separant (maxVarOrder Q) Q) ≤
        weightedDeg yTotalWeight Q - 1 := by
      simpa [yTotalWeight, separant] using
        weightedDeg_pderiv_le yTotalWeight (DiffVar.Y (maxVarOrder Q)) Q
    omega
  rw [solveODEAux_eq_of_le n s (separant (maxVarOrder Q) Q) _ hdrop (le_refl _)]

/-- **Repaired `KT22 Lemma 18` (Completeness of `solveODE` under `D < ringChar F`, `[KT22-E1]`):**
Over any finite field `F` with `s + 1 ≤ n`, `ringChar F = 0 ∨ n ≤ ringChar F`, and
**`D < ringChar F`** (automatic over prime `ZMod p` when `D < p`), for every non-zero
`Q : MvPolynomial DiffVar F` with `UsesVarsUpTo s Q` and `weightedDeg (ktWeight n) Q ≤ D`, and
every `W : Finset (MultRight F s)`, every `f : MsgPoly F n` satisfying `∀ y, multNeighbor s f y ∈ W`
and `compJet Q (msgToPoly f) = 0` belongs to `solveODE n s Q W`. -/
theorem kt22_lemma18_solveODE_complete {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n s D : Nat} (hsn : s + 1 ≤ n)
    (hchar_n : ringChar F = 0 ∨ n ≤ ringChar F)
    (hchar_D : D < ringChar F)
    {Q : MvPolynomial DiffVar F} (hQ_ne : Q ≠ 0) (hQ_vars : UsesVarsUpTo s Q)
    (hQ_deg : weightedDeg (ktWeight n) Q ≤ D)
    (W : Finset (MultRight F s))
    {f : MsgPoly F n} (hf_W : ∀ y : F, multNeighbor s f y ∈ W)
    (hf_ODE : compJet Q (msgToPoly f) = 0) :
    f ∈ solveODE n s Q W := by
  have hDq : D < Fintype.card F := lt_of_lt_of_le hchar_D (ringChar_le_card_of_finite_field F)
  suffices hstrong : ∀ (m : Nat) (Q' : MvPolynomial DiffVar F) (W' : Finset (MultRight F s)),
      weightedDeg yTotalWeight Q' ≤ m →
      Q' ≠ 0 →
      UsesVarsUpTo s Q' →
      weightedDeg (ktWeight n) Q' ≤ D →
      (∀ y : F, multNeighbor s f y ∈ W') →
      compJet Q' (msgToPoly f) = 0 →
      f ∈ solveODE n s Q' W' from
    hstrong (weightedDeg yTotalWeight Q) Q W (le_refl _) hQ_ne hQ_vars hQ_deg hf_W hf_ODE
  intro m
  induction m with
  | zero =>
    intro Q' W' hdeg_m hQ'_ne _ _ _ hf'_ODE
    have hy0 : weightedDeg yTotalWeight Q' = 0 := by omega
    exact absurd hf'_ODE (compJet_ne_zero_of_yTotal_eq_zero hQ'_ne hy0 (msgToPoly f))
  | succ m ih =>
    intro Q' W' hdeg_m hQ'_ne hQ'_vars hQ'_deg hf'_W hf'_ODE
    by_cases hy0 : weightedDeg yTotalWeight Q' = 0
    · exact absurd hf'_ODE (compJet_ne_zero_of_yTotal_eq_zero hQ'_ne hy0 (msgToPoly f))
    · have hy_pos : 1 ≤ weightedDeg yTotalWeight Q' := by omega
      let sStar := maxVarOrder Q'
      have hsStar_le : sStar ≤ s := maxVarOrder_le_of_usesVarsUpTo hQ'_vars
      have hsep := separant_top_ne_zero_of_lt_char hsn hQ'_vars hy_pos hQ'_deg (Or.inr hchar_D)
      rcases hsep with ⟨hsep_ne, hsep_vars, hsep_kt, hsep_y⟩
      rw [solveODE_unfold_of_yTotal_pos n s hy_pos W']
      rw [Finset.mem_union]
      by_cases hcomp_sep : compJet (separant sStar Q') (msgToPoly f) = 0
      · left
        have hf_W0 : ∀ y : F,
            multNeighbor s f y ∈
              W'.filter (fun w => evalMultRight w (separant sStar Q') = 0) := by
          intro y
          rw [Finset.mem_filter]
          refine ⟨hf'_W y, ?_⟩
          rw [← eval_compJet_eq_evalMultRight hsep_vars f y, hcomp_sep, Polynomial.eval_zero]
        have hlt_m : weightedDeg yTotalWeight (separant sStar Q') ≤ m := by
          change weightedDeg yTotalWeight (separant (maxVarOrder Q') Q') ≤ m
          omega
        exact ih (separant sStar Q') _ hlt_m hsep_ne hsep_vars
          (le_trans hsep_kt hQ'_deg) hf_W0 hcomp_sep
      · right
        have hdeg_sep : (compJet (separant sStar Q') (msgToPoly f)).natDegree ≤ D :=
          le_trans (natDegree_compJet_msgToPoly_le _ f) (le_trans hsep_kt hQ'_deg)
        have hcard_nz := card_eval_ne_zero_ge hcomp_sep hdeg_sep
        have hpos :
            1 ≤ (Finset.univ.filter fun α : F =>
              (compJet (separant sStar Q') (msgToPoly f)).eval α ≠ 0).card := by omega
        rcases Finset.card_pos.mp hpos with ⟨α, hα⟩
        have hα_ne : (compJet (separant sStar Q') (msgToPoly f)).eval α ≠ 0 :=
          (Finset.mem_filter.mp hα).2
        let wα : MultRight F s := multNeighbor s f α
        have hwα_sep : evalMultRight wα (separant sStar Q') ≠ 0 := by
          rwa [← eval_compJet_eq_evalMultRight hsep_vars f α]
        have hwα_W1 :
            wα ∈ W'.filter (fun w => evalMultRight w (separant sStar Q') ≠ 0) :=
          Finset.mem_filter.mpr ⟨hf'_W α, hwα_sep⟩
        have hf_rec : f = reconstructODEMsgPoly n sStar Q' wα.1 (rightToJet wα) := by
          refine ode_msgPoly_unique hchar_n (usesVarsUpTo_maxVarOrder Q') hwα_sep hf'_ODE ?_
          intro i hi
          have his : i ≤ s := le_trans hi hsStar_le
          simp [wα, multNeighbor, rightToJet, his]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨wα, hwα_W1, hf_rec.symm⟩, hf'_W, hf'_ODE⟩

/-- **Repaired `KT22 Lemma 19` (Unconditional List-Size Bound `|Solve(Q, W)| * (q - D) ≤ |W|`,
`[P2-KT22-LEM19]`):**
Over any finite field `F` with `s + 1 ≤ n`, `ringChar F = 0 ∨ n ≤ ringChar F`, and `D < Fintype.card F`,
for EVERY `Q : MvPolynomial DiffVar F` with `UsesVarsUpTo s Q` and `weightedDeg (ktWeight n) Q ≤ D`,
and EVERY `W : Finset (MultRight F s)` (even without assuming `Q|_W = 0`, thanks to the repaired
Line 7 check `compJet Q (msgToPoly f) = 0`),
`(solveODE n s Q W).card * (Fintype.card F - D) ≤ W.card`. -/
theorem kt22_lemma19_solveODE_card_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n s D : Nat} (hsn : s + 1 ≤ n)
    (hchar_n : ringChar F = 0 ∨ n ≤ ringChar F)
    {Q : MvPolynomial DiffVar F} (hQ_vars : UsesVarsUpTo s Q)
    (hQ_deg : weightedDeg (ktWeight n) Q ≤ D)
    (W : Finset (MultRight F s)) :
    (solveODE n s Q W).card * (Fintype.card F - D) ≤ W.card := by
  suffices hstrong : ∀ (m : Nat) (Q' : MvPolynomial DiffVar F) (W' : Finset (MultRight F s)),
      weightedDeg yTotalWeight Q' ≤ m →
      UsesVarsUpTo s Q' →
      weightedDeg (ktWeight n) Q' ≤ D →
      (solveODE n s Q' W').card * (Fintype.card F - D) ≤ W'.card from
    hstrong (weightedDeg yTotalWeight Q) Q W (le_refl _) hQ_vars hQ_deg
  intro m
  induction m with
  | zero =>
    intro Q' W' hdeg_m _ _
    have hy0 : weightedDeg yTotalWeight Q' = 0 := by omega
    rw [solveODE_eq_empty_of_yTotal_zero n s hy0 W']
    simp
  | succ m ih =>
    intro Q' W' hdeg_m hQ'_vars hQ'_deg
    by_cases hy0 : weightedDeg yTotalWeight Q' = 0
    · rw [solveODE_eq_empty_of_yTotal_zero n s hy0 W']
      simp
    · have hy_pos : 1 ≤ weightedDeg yTotalWeight Q' := by omega
      let sStar := maxVarOrder Q'
      have hsStar_le : sStar ≤ s := maxVarOrder_le_of_usesVarsUpTo hQ'_vars
      have hsStar_lt_n : sStar < n := by omega
      let W1 := W'.filter fun w => evalMultRight w (separant sStar Q') ≠ 0
      let W0 := W'.filter fun w => evalMultRight w (separant sStar Q') = 0
      let recFn : MultRight F s → MsgPoly F n :=
        fun w => reconstructODEMsgPoly n sStar Q' w.1 (rightToJet w)
      let cand := W1.image recFn
      let L1 := cand.filter fun f =>
        (∀ y : F, multNeighbor s f y ∈ W') ∧ compJet Q' (msgToPoly f) = 0
      have hpart_W : W0.card + W1.card = W'.card := by
        have hdisj : Disjoint W0 W1 := by
          rw [Finset.disjoint_left]
          intro w hw0 hw1
          exact (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw0).2
        have hunion : W0 ∪ W1 = W' := by
          ext w
          simp only [Finset.mem_union, Finset.mem_filter, W0, W1]
          constructor
          · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
          · intro hw
            by_cases hz : evalMultRight w (separant sStar Q') = 0
            · exact Or.inl ⟨hw, hz⟩
            · exact Or.inr ⟨hw, hz⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hdrop : weightedDeg yTotalWeight (separant sStar Q') ≤ m := by
        have hle : weightedDeg yTotalWeight (separant sStar Q') ≤
            weightedDeg yTotalWeight Q' - 1 := by
          simpa [yTotalWeight, separant] using
            weightedDeg_pderiv_le yTotalWeight (DiffVar.Y sStar) Q'
        omega
      have hsep_vars : UsesVarsUpTo s (separant sStar Q') :=
        usesVarsUpTo_pderiv (DiffVar.Y sStar) hQ'_vars
      have hsep_kt : weightedDeg (ktWeight n) (separant sStar Q') ≤ D :=
        le_trans (le_trans (weightedDeg_pderiv_le (ktWeight n) (DiffVar.Y sStar) Q')
          (Nat.sub_le _ _)) hQ'_deg
      have hL0_bound :
          (solveODE n s (separant sStar Q') W0).card * (Fintype.card F - D) ≤ W0.card :=
        ih (separant sStar Q') W0 hdrop hsep_vars hsep_kt
      have hL1_fiber : ∀ f ∈ L1,
          Fintype.card F - D ≤ (W1.filter fun w => recFn w = f).card := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hf_cand, hf_W', hf_ODE⟩
        rcases Finset.mem_image.mp hf_cand with ⟨w₀, hw₀_W1, hf_eq⟩
        have hw₀_sep : evalMultRight w₀ (separant sStar Q') ≠ 0 :=
          (Finset.mem_filter.mp hw₀_W1).2
        have heval_w₀ :
            (compJet (separant sStar Q') (msgToPoly f)).eval w₀.1 =
              evalMultRight w₀ (separant sStar Q') := by
          rw [eval_compJet]
          unfold evalMultRight
          refine evalJetPoint_congr_of_usesVarsUpTo
            (usesVarsUpTo_separant (usesVarsUpTo_maxVarOrder Q')) w₀.1 fun j hj => ?_
          rw [← hf_eq]
          exact eval_iterDeriv_reconstructODEMsgPoly_le hchar_n Q' w₀.1 (rightToJet w₀)
            hj (lt_of_le_of_lt hj hsStar_lt_n)
        have hP_ne : compJet (separant sStar Q') (msgToPoly f) ≠ 0 := by
          intro h0
          rw [h0, Polynomial.eval_zero] at heval_w₀
          exact hw₀_sep heval_w₀.symm
        have hP_deg : (compJet (separant sStar Q') (msgToPoly f)).natDegree ≤ D :=
          le_trans (natDegree_compJet_msgToPoly_le _ f) hsep_kt
        let NZ : Finset F :=
          Finset.univ.filter fun β : F => (compJet (separant sStar Q') (msgToPoly f)).eval β ≠ 0
        have hNZ_card : Fintype.card F - D ≤ NZ.card := card_eval_ne_zero_ge hP_ne hP_deg
        let emb : F ↪ MultRight F s :=
          ⟨multNeighbor s f, fun β₁ β₂ h => congrArg Prod.fst h⟩
        have himg_sub : NZ.map emb ⊆ W1.filter (fun w => recFn w = f) := by
          intro w hw
          rcases Finset.mem_map.mp hw with ⟨β, hβ_NZ, rfl⟩
          have hβ_ne : (compJet (separant sStar Q') (msgToPoly f)).eval β ≠ 0 :=
            (Finset.mem_filter.mp hβ_NZ).2
          have hw_sep : evalMultRight (multNeighbor s f β) (separant sStar Q') ≠ 0 := by
            rwa [← eval_compJet_eq_evalMultRight hsep_vars f β]
          have hw_W1 : multNeighbor s f β ∈ W1 :=
            Finset.mem_filter.mpr ⟨hf_W' β, hw_sep⟩
          have hrec_f : recFn (multNeighbor s f β) = f := by
            symm
            refine ode_msgPoly_unique hchar_n (usesVarsUpTo_maxVarOrder Q') hw_sep hf_ODE ?_
            intro i hi
            have his : i ≤ s := le_trans hi hsStar_le
            simp [multNeighbor, rightToJet, his]
          exact Finset.mem_filter.mpr ⟨hw_W1, hrec_f⟩
        calc
          Fintype.card F - D ≤ NZ.card := hNZ_card
          _ = (NZ.map emb).card := (Finset.card_map emb).symm
          _ ≤ (W1.filter fun w => recFn w = f).card := Finset.card_le_card himg_sub
      have hL1_bound : L1.card * (Fintype.card F - D) ≤ W1.card := by
        calc
          L1.card * (Fintype.card F - D)
              = ∑ _f ∈ L1, (Fintype.card F - D) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ f ∈ L1, (W1.filter fun w => recFn w = f).card :=
                Finset.sum_le_sum hL1_fiber
          _ = (L1.biUnion fun f => W1.filter fun w => recFn w = f).card := by
                symm
                refine Finset.card_biUnion fun f₁ _ f₂ _ hne => ?_
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro w hw₁ hw₂
                have h1 := (Finset.mem_filter.mp hw₁).2
                have h2 := (Finset.mem_filter.mp hw₂).2
                exact hne (h1.symm.trans h2)
          _ ≤ W1.card := by
                refine Finset.card_le_card fun w hw => ?_
                rcases Finset.mem_biUnion.mp hw with ⟨_, _, hwf⟩
                exact (Finset.mem_filter.mp hwf).1
      rw [solveODE_unfold_of_yTotal_pos n s hy_pos W']
      calc
        (solveODE n s (separant sStar Q') W0 ∪ L1).card * (Fintype.card F - D)
            ≤ ((solveODE n s (separant sStar Q') W0).card + L1.card) *
                (Fintype.card F - D) :=
              Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        _ = (solveODE n s (separant sStar Q') W0).card * (Fintype.card F - D) +
              L1.card * (Fintype.card F - D) := add_mul _ _ _
        _ ≤ W0.card + W1.card := Nat.add_le_add hL0_bound hL1_bound
        _ = W'.card := hpart_W

/-- **Combined `KT22 Algorithm 2` List-Recovery Size Bound (`kt22_alg2_listRecover_card_mul_le`):**
Over any finite field `F` with `s + 1 ≤ n`, `ringChar F = 0 ∨ n ≤ ringChar F`, and degree budget
`D < ringChar F` satisfying
`W.card * (s + 2).factorial * (∏ j : Fin (s + 1), (n - j.1)) ≤ D ^ (s + 2)`,
there exists a non-zero `Q` vanishing on `W` such that
`listRecover (multNeighbor s) W ⊆ solveODE n s Q W` and
`(listRecover (multNeighbor (F := F) (n := n) s) W).card * (Fintype.card F - D) ≤ W.card`. -/
theorem kt22_alg2_listRecover_card_mul_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n s D : Nat} (hsn : s + 1 ≤ n)
    (hchar_n : ringChar F = 0 ∨ n ≤ ringChar F)
    (hchar_D : D < ringChar F)
    (W : Finset (MultRight F s))
    (hD : W.card * (s + 2).factorial * (∏ j : Fin (s + 1), (n - j.1)) ≤ D ^ (s + 2)) :
    (∃ Q : MvPolynomial DiffVar F,
      Q ≠ 0 ∧ UsesVarsUpTo s Q ∧ weightedDeg (ktWeight n) Q ≤ D ∧
      (∀ w ∈ W, evalMultRight w Q = 0) ∧
      listRecover (multNeighbor (F := F) (n := n) s) W ⊆ solveODE n s Q W) ∧
    (listRecover (multNeighbor (F := F) (n := n) s) W).card * (Fintype.card F - D) ≤ W.card := by
  have hDq : D < Fintype.card F := lt_of_lt_of_le hchar_D (ringChar_le_card_of_finite_field F)
  obtain ⟨Q, hQ_ne, hQ_vars, hQ_deg, hQ_van⟩ := kt22_claim16_exists_vanishing_poly hsn W hD
  have hsub : listRecover (multNeighbor (F := F) (n := n) s) W ⊆ solveODE n s Q W := by
    intro f hf
    have hf_ODE := kt22_claim17_compJet_eq_zero hQ_vars hQ_deg hDq hQ_van hf
    exact kt22_lemma18_solveODE_complete hsn hchar_n hchar_D hQ_ne hQ_vars hQ_deg W
      ((mem_listRecover_iff _ _ _).mp hf) hf_ODE
  refine ⟨⟨Q, hQ_ne, hQ_vars, hQ_deg, hQ_van, hsub⟩, ?_⟩
  calc
    (listRecover (multNeighbor (F := F) (n := n) s) W).card * (Fintype.card F - D)
        ≤ (solveODE n s Q W).card * (Fintype.card F - D) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ W.card := kt22_lemma19_solveODE_card_bound hsn hchar_n hQ_vars hQ_deg W

end RepairedSolveAndAnalysis

/-! ## Section 4: Explicit Non-Prime Field Counterexample Witness (`[KT22-E1]`, `F_{17^2} = F_{289}`) -/

section NonPrimeFieldCounterexample

-- Prime witness `Fact (Nat.Prime 17)` for the `F_{289} = GaloisField 17 2` counterexample.
instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

-- Finite-type instance for `GaloisField 17 2` in the counterexample section.
noncomputable local instance instFintypeGF17Two : Fintype (GaloisField 17 2) :=
  Fintype.ofFinite (GaloisField 17 2)

-- Classical decidable equality for `GaloisField 17 2` in the counterexample section.
noncomputable local instance instDecEqGF17Two : DecidableEq (GaloisField 17 2) :=
  Classical.decEq (GaloisField 17 2)

/-- **`[KT22-E1]` Explicit Non-Prime Field Counterexample (`p = 17, q = 289, n = 17, s = 13`):**
Over the non-prime finite field `F = GaloisField 17 2` (`q = 289`, `ringChar F = 17`), the
parameters `n = 17, s = 13` satisfy EVERY published condition of `KT22 Theorem 3` and `Lemma 18`
(`15 ≤ s + 2 = 15 ≤ n = 17 ≤ ringChar F`), and for any `a : GaloisField 17 2`, the differential
polynomial `Q = Y_13 ^ 17 - C (a ^ 17)`:
1. is non-zero (`Q ≠ 0`) with `UsesVarsUpTo 13 Q` and top active variable `maxVarOrder Q = 13`,
2. has `(1, 17, 16, ..., 4)`-weighted degree `weightedDeg (ktWeight 17) Q = 68 < 289 = |F|`,
3. has **identically zero Separant** `separant 13 Q = ∂Q / ∂Y_13 = 0` in characteristic `17`,
4. forces `solveODE 17 13 Q W = ∅` for every target set `W` (since `W₁ = ∅` and `solveODE` recurses
   on `0`), while missing the explicit low-degree solution `f` (`f^{(13)} = a`, `compJet Q (msgToPoly f) = 0`,
   `f ∈ listRecover (multNeighbor 13) Finset.univ`). -/
theorem kt22_e1_nonprime_field_counterexample (a : GaloisField 17 2) :
    let F289 := GaloisField 17 2
    let Q : MvPolynomial DiffVar F289 :=
      (MvPolynomial.X (DiffVar.Y 13)) ^ 17 - MvPolynomial.C (a ^ 17)
    let f : MsgPoly F289 17 :=
      fun i => if i.1 = 13 then a * ((13 : Nat).factorial : F289)⁻¹ else 0
    (15 ≤ 13 + 2 ∧ 13 + 2 ≤ 17 ∧ 17 ≤ ringChar F289) ∧
    Fintype.card F289 = 289 ∧
    Q ≠ 0 ∧
    UsesVarsUpTo 13 Q ∧
    maxVarOrder Q = 13 ∧
    weightedDeg (ktWeight 17) Q = 68 ∧
    68 < Fintype.card F289 ∧
    separant 13 Q = 0 ∧
    (∀ W : Finset (MultRight F289 13), solveODE 17 13 Q W = ∅) ∧
    compJet Q (msgToPoly f) = 0 ∧
    f ∈ listRecover (multNeighbor (F := F289) (n := 17) 13) Finset.univ ∧
    f ∉ solveODE 17 13 Q Finset.univ := by
  intro F289 Q f
  have _hcharP : CharP F289 17 := charP_of_injective_algebraMap' (ZMod 17) 17
  have hchar17 : ringChar F289 = 17 := ringChar.eq F289 17
  have hcard289 : Fintype.card F289 = 289 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 17 2 (by decide)]
    norm_num
  let m13 : DiffVar →₀ Nat := Finsupp.single (DiffVar.Y 13) 17
  have hYpow : (MvPolynomial.X (DiffVar.Y 13) : MvPolynomial DiffVar F289) ^ 17 =
      MvPolynomial.monomial m13 (1 : F289) := by
    simp [m13, MvPolynomial.X_pow_eq_monomial]
  have hm13_ne_zero : m13 ≠ 0 := by
    intro h0
    have := congrArg (fun m : DiffVar →₀ Nat => m (DiffVar.Y 13)) h0
    simp [m13] at this
  have hQ_coeff_m13 : Q.coeff m13 = 1 := by
    dsimp only [Q]
    rw [hYpow, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C]
    simp [hm13_ne_zero.symm]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    simp [h0] at hQ_coeff_m13
  have hQ_uses : UsesVarsUpTo 13 Q :=
    usesVarsUpTo_sub
      (by
        rw [hYpow]
        intro m hm j hj
        have hm_eq : m = m13 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
        subst hm_eq
        have hne : DiffVar.Y 13 ≠ DiffVar.Y j := fun h => by cases h; omega
        simp [m13, Finsupp.single_apply, hne])
      (usesVarsUpTo_C 13 (a ^ 17))
  have hm13_supp : m13 ∈ Q.support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hQ_coeff_m13]; exact one_ne_zero)
  have hmax13 : maxVarOrder Q = 13 := by
    apply le_antisymm (maxVarOrder_le_of_usesVarsUpTo hQ_uses)
    have hmem_v : DiffVar.Y 13 ∈ Q.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      refine ⟨m13, hm13_supp, Finsupp.mem_support_iff.mpr ?_⟩
      simp [m13]
    exact Finset.le_sup (f := fun | DiffVar.X => 0 | DiffVar.Y k => k) hmem_v
  have hdeg68 : weightedDeg (ktWeight 17) Q = 68 := by
    apply le_antisymm
    · dsimp only [Q]
      rw [sub_eq_add_neg, hYpow]
      have hnegC : -(MvPolynomial.C (a ^ 17) : MvPolynomial DiffVar F289) =
          MvPolynomial.C (-(a ^ 17)) := (map_neg MvPolynomial.C (a ^ 17)).symm
      rw [hnegC]
      refine le_trans (weightedDeg_add_le (ktWeight 17) _ _) (max_le ?_ ?_)
      · refine le_trans (weightedDeg_monomial_le (ktWeight 17) m13 1) ?_
        simp [m13, ktWeight]
      · rw [weightedDeg_C]
        exact Nat.zero_le 68
    · have hle : monomialWeight (ktWeight 17) m13 ≤ weightedDeg (ktWeight 17) Q :=
        Finset.le_sup hm13_supp
      simpa [m13, ktWeight] using hle
  have hsep0 : separant 13 Q = 0 := by
    dsimp only [Q, separant]
    rw [map_sub, MvPolynomial.pderiv_C, sub_zero,
      (MvPolynomial.pderiv (DiffVar.Y 13)).leibniz_pow, MvPolynomial.pderiv_X_self]
    have h17_zero : ((17 : Nat) : F289) = 0 := CharP.cast_eq_zero F289 17
    have h17_poly : (17 : MvPolynomial DiffVar F289) = 0 := by
      have hmap : (17 : MvPolynomial DiffVar F289) = MvPolynomial.C ((17 : Nat) : F289) := by
        simpa using (map_natCast (MvPolynomial.C : F289 →+* MvPolynomial DiffVar F289) 17).symm
      rw [hmap, h17_zero, map_zero]
    simp [nsmul_eq_mul, h17_poly]
  have hsolve_empty : ∀ W : Finset (MultRight F289 13), solveODE 17 13 Q W = ∅ := by
    intro W
    by_cases hy0 : weightedDeg yTotalWeight Q = 0
    · exact solveODE_eq_empty_of_yTotal_zero 17 13 hy0 W
    · have hy_pos : 1 ≤ weightedDeg yTotalWeight Q := by omega
      rw [solveODE_unfold_of_yTotal_pos 17 13 hy_pos W]
      simp only [hmax13, hsep0, evalMultRight, evalJetPoint, map_zero, ne_eq, not_true_eq_false,
        Finset.filter_false, Finset.filter_true, Finset.image_empty, Finset.filter_empty,
        Finset.union_empty]
      exact solveODE_eq_empty_of_yTotal_zero 17 13 (weightedDeg_zero yTotalWeight) W
  have hmsg_f : msgToPoly f =
      Polynomial.C (a * ((13 : Nat).factorial : F289)⁻¹) * Polynomial.X ^ 13 := by
    unfold msgToPoly
    rw [Finset.sum_eq_single (⟨13, by decide⟩ : Fin 17)]
    · simp [f]
    · intro i _ hne
      have hi13 : i.1 ≠ 13 := fun h => hne (Fin.ext h)
      simp [f, hi13]
    · intro hnot
      exact absurd (Finset.mem_univ (⟨13, by decide⟩ : Fin 17)) hnot
  have h13_fact_ne : ((13 : Nat).factorial : F289) ≠ 0 := by
    refine factorial_cast_ne_zero_of_lt_char (n := 17) ?_ (by decide : 13 < 17)
    right; omega
  have hderiv13_f : iterDeriv 13 (msgToPoly f) = Polynomial.C a := by
    ext k
    rw [coeff_iterDeriv, hmsg_f, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    cases k with
    | zero =>
      simp only [zero_add, ↓reduceIte, fallingFact_self, Polynomial.coeff_C_zero]
      rw [mul_one, mul_assoc, inv_mul_cancel₀ h13_fact_ne, mul_one]
    | succ k =>
      have hne : k + 1 + 13 ≠ 13 := by omega
      simp [hne, Polynomial.coeff_C_succ]
  have hcomp_f : compJet Q (msgToPoly f) = 0 := by
    dsimp only [Q, compJet]
    rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    simp only [jetSubst, hderiv13_f, ← Polynomial.C_pow, sub_self]
  have hf_list : f ∈ listRecover (multNeighbor (F := F289) (n := 17) 13) Finset.univ := by
    simp [listRecover]
  refine ⟨⟨by omega, by omega, by omega⟩, hcard289, hQ_ne, hQ_uses, hmax13, hdeg68,
    by omega, hsep0, hsolve_empty, hcomp_f, hf_list, ?_⟩
  rw [hsolve_empty Finset.univ]
  exact Finset.notMem_empty f

end NonPrimeFieldCounterexample

end PNP.KT22MultiplicityDecondensingCore
