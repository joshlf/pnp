/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FourierBasisBOPCore
import PNP.FourierBasisQuadRepProofCore

/-!
# Sokolov `Split_x`, Variable Substitution, Weighted `Lemma 13`, & Deterministic `Lemma 7`

This module supplies the proof-transformation and deterministic counting engines for Mouli's `{±1}`
vs `{0, 1}` Polynomial Calculus separation (*FOCS* '24, `doi:10.1109/focs61266.2024.00055`,
*ECCC TR24-046*):

1. **Exact `FourierPCProof` → `FourierPCRMLProof` Compilation (`§1`):**
   - `fourierPC_to_fourierPCRML` projects arbitrary `FourierPCProof` derivations into
     `FourierPCRMLProof` over `FourierMLPoly F n` (`Y_i^2 = 1`) with non-increasing monomial `size`
     and `deg`. Defines `qSet π` with `(qSet π).card ≤ π.qSize ≤ 4 * π.size ^ 3`.

2. **`FourierSubstTarget` Restrictions/Clusterings & Sokolov `Split_x` (`§2`):**
   - `fourierSubstAlg` / `substProofML` uniformly execute `{±1}` variable restrictions (`Y_i ↦ ±1`),
     variable renamings, and gadget clusterings (`x_{ijl} ↦ z_{ijr}`), skipping `0`-lines so
     `π'.size ≤ π.size`, `π'.steps.length < π'.size`, and `qSet π' ⊆ (qSet π).image (oddVars f)`.
   - `splitProofML` / `splitProofListML` execute Sokolov `Split_x` with `0`-line skipping on
     `FourierPCRMLProof` (and via `fourierPC_splitML` on `FourierPCProof`), eliminating all
     `x`-containing monomials while maintaining `π'.size ≤ π.size`, `π'.steps.length < π'.size`,
     and `qSet π' ⊆ (qSet π).filter (x ∉ ·)`.

3. **Generalized Monotone Subadditive Weighted Appendix A `Lemma 13` (`§3`):**
   - `pcr_qWeight_le_implies_weight_le_two_mul` extends Sokolov Lemma 3.6 / Mouli Appendix A
     `Lemma 13` to any weight `w : Finset (Fin n) → Nat` satisfying `w ∅ = 0`, monotonicity, and
     `w (symmDiff A B) ≤ w A + w B` (covering both ordinary `card` and BOP `strongTouchWeight`),
     with explicit zero-line (`P_j = 0`) handling and polynomial size bound. Includes the explicit
     degree-`3`/`4` counterexample refuting `[Sok20]`'s naive `max(d, d₀)` claim.

4. **Deterministic Finite-Matching Clustering Counting `Lemma 7` (`§4`):**
   - Formalizes random pair clustering purely via finite counting over `Equiv.Perm (Fin (2 * m))`
     (zero `ProbabilityTheory` imports): injects surviving `m`-matchings into
     `(Fin m → Bool) × Equiv.Perm (Fin m) × Equiv.Perm (Fin m)` (`≤ 2^m * (m!)^2`), proving
     `4^m * badPerms.card ≤ 3^m * (2 * m)!` for all `3 ≤ m` (`ℓ = 2 * m ≥ 6`), exhibiting the
     concrete `m = 2` counterexample `256 > 216`, and extending via `Fintype.piFinset` to
     `K`-tuple multi-edge clustering.
-/

set_option autoImplicit false

namespace PNP.FourierSplitQuadDegreeCore

open Classical in
attribute [local instance] Classical.propDecidable

open Finset
open PNP.PigeonholeTreeResolution (CNF)
open PNP.AlgebraicProofCore (polySize polyDeg)
open PNP.PCXORSubstitutionCore (FourierPCStep fourierPcEvalStep fourierPcLinesAux
  fourierPcLines FourierPCProof fourierLitPoly fourierClausePoly)
open PNP.FourierBasisQuadRepProofCore
open FourierMLPoly

/-! ## Section 1: Exact `FourierPCProof → FourierPCRMLProof` Compilation & `qSet` -/

section FourierPCToML

/-- Translate a `FourierPCStep` into a `FourierMLPCStep` inside the `{±1}` quotient ring. -/
def fourierPcStepToML {F : Type} [Zero F] {n : Nat} : FourierPCStep F n → FourierMLPCStep F n
  | .axiomStep j => .axiomStep j
  | .fourierBoolStep _ => .lincomb 0 0 0 0
  | .lincomb α idx₁ β idx₂ => .lincomb α idx₁ β idx₂
  | .mulVar idx v => .mulVar idx v

private theorem sqd_getD_map_hom {α β : Type} [Zero α] [Zero β] (φ : α → β) (h0 : φ 0 = 0)
    (xs : List α) (j : Nat) : (xs.map φ).getD j 0 = φ (xs.getD j 0) := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]
  · have hge := Nat.le_of_not_lt hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hge,
      Option.map_none, Option.getD_none, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hge, Option.getD_none, h0]

private theorem sqd_mlLinesAux_map_eq {F : Type} [CommRing F] {n : Nat}
    (axioms pacc : List (MvPolynomial (Fin n) F)) (steps : List (FourierPCStep F n)) :
    fourierMLPcLinesAux (axioms.map (mvToFourierML F n)) (pacc.map (mvToFourierML F n))
        (steps.map fourierPcStepToML) =
      (fourierPcLinesAux axioms pacc steps).map (mvToFourierML F n) := by
  induction steps generalizing pacc with
  | nil => rfl
  | cons s rest ih =>
      rw [List.map_cons]
      dsimp only [fourierMLPcLinesAux, fourierPcLinesAux]
      have hev : fourierMLPcEvalStep (axioms.map (mvToFourierML F n))
            (pacc.map (mvToFourierML F n)) (fourierPcStepToML s) =
          mvToFourierML F n (fourierPcEvalStep axioms pacc s) := by
        cases s with
        | axiomStep j =>
            dsimp only [fourierPcStepToML, fourierMLPcEvalStep, fourierPcEvalStep]
            exact sqd_getD_map_hom (mvToFourierML F n) (map_zero _) axioms j
        | fourierBoolStep i =>
            dsimp only [fourierPcStepToML, fourierMLPcEvalStep, fourierPcEvalStep]
            simp only [zero_smul, add_zero, mvToFourierML_fourierBool]
        | lincomb α idx₁ β idx₂ =>
            dsimp only [fourierPcStepToML, fourierMLPcEvalStep, fourierPcEvalStep]
            rw [map_add, map_smul, map_smul,
              sqd_getD_map_hom (mvToFourierML F n) (map_zero _) pacc idx₁,
              sqd_getD_map_hom (mvToFourierML F n) (map_zero _) pacc idx₂]
        | mulVar idx v =>
            dsimp only [fourierPcStepToML, fourierMLPcEvalStep, fourierPcEvalStep]
            rw [map_mul, mvToFourierML_X,
              sqd_getD_map_hom (mvToFourierML F n) (map_zero _) pacc idx]
      rw [hev]
      simpa only [← List.map_singleton, ← List.map_append] using
        ih (pacc ++ [fourierPcEvalStep axioms pacc s])

private theorem sqd_foldl_max_mono {α : Type} (xs : List α) (f g : α → Nat)
    (hfg : ∀ x ∈ xs, f x ≤ g x) (a b : Nat) (hab : a ≤ b) :
    (xs.map f).foldl max a ≤ (xs.map g).foldl max b := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy)) _ _
        (max_le (le_trans hab (le_max_left _ _))
          (le_trans (hfg x List.mem_cons_self) (le_max_right _ _)))

/-- Exact compilation from `{±1}` polynomial calculus `FourierPCProof` to quotient multilinear
`FourierPCRMLProof` with non-increasing monomial `size` and `deg`. -/
theorem fourierPC_to_fourierPCRML {F : Type} [CommRing F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} (π : FourierPCProof F axioms) :
    ∃ π' : FourierPCRMLProof F (axioms.map (mvToFourierML F n)),
      π'.size ≤ π.size ∧ π'.deg ≤ π.deg := by
  have hlines : fourierMLPcLines (axioms.map (mvToFourierML F n))
      (π.steps.map fourierPcStepToML) =
      (fourierPcLines axioms π.steps).map (mvToFourierML F n) :=
    sqd_mlLinesAux_map_eq axioms [] π.steps
  have hlast : (fourierMLPcLines (axioms.map (mvToFourierML F n))
      (π.steps.map fourierPcStepToML)).getLast? = some 1 := by
    rw [hlines, List.getLast?_map, π.last_one]
    simp [map_one]
  refine ⟨⟨π.steps.map fourierPcStepToML, hlast⟩, ?_, ?_⟩
  · dsimp only [FourierPCRMLProof.size, FourierPCProof.size]
    rw [hlines, List.map_map]
    have hsum : ((fourierPcLines axioms π.steps).map fun p => (mvToFourierML F n p).msize).sum ≤
        ((fourierPcLines axioms π.steps).map polySize).sum := by
      clear hlines hlast
      induction (fourierPcLines axioms π.steps) with
      | nil => simp
      | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (msize_mvToFourierML_le p) ih
    dsimp only [Function.comp_def] at hsum ⊢
    exact Nat.add_le_add_right hsum 1
  · dsimp only [FourierPCRMLProof.deg, FourierPCProof.deg]
    rw [hlines, List.map_map]
    exact sqd_foldl_max_mono _ _ _ (fun p _ => deg_mvToFourierML_le p) 0 0 le_rfl

/-- CNF specialization of `fourierPC_to_fourierPCRML` bridging `fourierClausePoly F` and
`mlClause F`. -/
theorem fourierPC_cnf_to_fourierPCRML {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : FourierPCProof F (cnf.map (fourierClausePoly F))) :
    ∃ π' : FourierPCRMLProof F (cnf.map (mlClause F)),
      π'.size ≤ π.size ∧ π'.deg ≤ π.deg := by
  have hmap : (cnf.map (fourierClausePoly F)).map (mvToFourierML F n) = cnf.map (mlClause F) := by
    rw [List.map_map]; rfl
  rw [← hmap]
  exact fourierPC_to_fourierPCRML π

/-- Set of distinct quadratic-representation monomials appearing in `pcrQuadRepTerms π`. -/
noncomputable def qSet {F : Type} [CommRing F] {n : Nat} {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) : Finset (Finset (Fin n)) :=
  ((pcrQuadRepTerms π).map Prod.fst).toFinset

/-- Membership bridge from `pcrQuadRepTerms π` into `qSet π`. -/
theorem mem_qSet_of_mem_pcrQuadRep {F : Type} [CommRing F] {n : Nat}
    {axioms : List (FourierMLPoly F n)} {π : FourierPCRMLProof F axioms}
    {t : Finset (Fin n) × F} (ht : t ∈ pcrQuadRepTerms π) :
    t.1 ∈ qSet π := by
  dsimp only [qSet]; rw [List.mem_toFinset]; exact List.mem_map.mpr ⟨t, ht, rfl⟩

/-- Every monomial in `qSet π` comes from some term of `pcrQuadRepTerms π`. -/
theorem exists_mem_pcrQuadRep_of_mem_qSet {F : Type} [CommRing F] {n : Nat}
    {axioms : List (FourierMLPoly F n)} {π : FourierPCRMLProof F axioms}
    {S : Finset (Fin n)} (hS : S ∈ qSet π) :
    ∃ c : F, (S, c) ∈ pcrQuadRepTerms π := by
  dsimp only [qSet] at hS; rw [List.mem_toFinset] at hS
  obtain ⟨⟨S', c⟩, hmem, rfl⟩ := List.mem_map.mp hS
  exact ⟨c, hmem⟩

/-- Cardinality of `qSet π` is at most `π.qSize`. -/
theorem qSet_card_le_qSize {F : Type} [CommRing F] {n : Nat}
    {axioms : List (FourierMLPoly F n)} (π : FourierPCRMLProof F axioms) :
    (qSet π).card ≤ π.qSize := by
  dsimp only [qSet, FourierPCRMLProof.qSize]
  calc ((pcrQuadRepTerms π).map Prod.fst).toFinset.card
      ≤ ((pcrQuadRepTerms π).map Prod.fst).length := List.toFinset_card_le _
    _ = (pcrQuadRepTerms π).length := List.length_map _

/-- Cubic size bound `(qSet π).card ≤ 4 * π.size ^ 3` over any field `F`. -/
theorem qSet_card_le_size_cube {F : Type} [Field F] {n : Nat}
    {axioms : List (FourierMLPoly F n)} (π : FourierPCRMLProof F axioms) :
    (qSet π).card ≤ 4 * π.size ^ 3 :=
  le_trans (qSet_card_le_qSize π) π.qSize_le_size_cube

end FourierPCToML

/-! ## Section 2: `FourierSubstTarget` Restrictions/Clusterings & Sokolov `Split_x` -/

section SubstAndSplit

/-- Target of substituting a `{±1}` variable `Y_v`: either a `{±1}` scalar constant `c` or a
target variable `Y_w`. -/
inductive FourierSubstTarget (F : Type) (m : Nat) where
  | const (c : F)
  | var (w : Fin m)
  deriving DecidableEq

/-- Subset of output variables appearing with odd multiplicity inside `S` under `f`. -/
noncomputable def oddVars {F : Type} {n m : Nat} (f : Fin n → FourierSubstTarget F m)
    (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun w => (S.filter fun i => f i = .var w).card % 2 = 1

/-- Constant coefficient factor accumulated from `.const` entries in `S`. -/
noncomputable def constProd {F : Type} [CommRing F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m) (S : Finset (Fin n)) : F :=
  ∏ i ∈ S, match f i with | .const c => c | .var _ => 1

private theorem sqd_symmDiff_card_two_inter {α : Type} [DecidableEq α] (X Y : Finset α) :
    (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  rw [Finset.symmDiff_def]
  have hd : Disjoint (X \ Y) (Y \ X) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm Y X] at h2
  rw [Finset.card_union_of_disjoint hd]
  omega

/-- `oddVars f` preserves symmetric differences. -/
theorem oddVars_symmDiff {F : Type} {n m : Nat} (f : Fin n → FourierSubstTarget F m)
    (S₁ S₂ : Finset (Fin n)) :
    oddVars f (symmDiff S₁ S₂) = symmDiff (oddVars f S₁) (oddVars f S₂) := by
  ext w
  simp only [oddVars, Finset.mem_filter, Finset.mem_univ, true_and, mem_symmDiff]
  have hfilt : (symmDiff S₁ S₂).filter (fun i => f i = .var w) =
      symmDiff (S₁.filter fun i => f i = .var w) (S₂.filter fun i => f i = .var w) := by
    ext i; simp only [Finset.mem_filter, mem_symmDiff]; tauto
  rw [hfilt]
  have hc := sqd_symmDiff_card_two_inter
    (S₁.filter fun i => f i = .var w) (S₂.filter fun i => f i = .var w)
  omega

/-- `oddVars f ∅ = ∅`. -/
@[simp] theorem oddVars_empty {F : Type} {n m : Nat} (f : Fin n → FourierSubstTarget F m) :
    oddVars f ∅ = ∅ := by
  ext w; simp [oddVars]

/-- `oddVars f {v}` is `{w}` if `f v = .var w` and `∅` if `f v = .const c`. -/
@[simp] theorem oddVars_singleton {F : Type} {n m : Nat} (f : Fin n → FourierSubstTarget F m)
    (v : Fin n) :
    oddVars f {v} = match f v with | .const _ => ∅ | .var w => {w} := by
  cases hf : f v with
  | const c => ext w; simp [oddVars, Finset.filter_singleton, hf]
  | var u =>
      ext w
      simp only [oddVars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hwu : w = u
      · subst hwu; simp [Finset.filter_singleton, hf]
      · have hf' : ¬ f v = .var w := by rw [hf]; intro heq; cases heq; exact hwu rfl
        simp [Finset.filter_singleton, hf', hwu]

/-- `oddVars` never increases cardinality: `(oddVars f S).card ≤ S.card`. -/
theorem card_oddVars_le {F : Type} {n m : Nat} (f : Fin n → FourierSubstTarget F m)
    (S : Finset (Fin n)) :
    (oddVars f S).card ≤ S.card := by
  let t : Fin n → Finset (Fin m) := fun i => match f i with
    | .const _ => ∅
    | .var w => {w}
  have hsub : oddVars f S ⊆ S.biUnion t := by
    intro w hw
    simp only [oddVars, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun i => f i = .var w).card)
    rw [Finset.mem_filter] at hi
    exact Finset.mem_biUnion.mpr ⟨i, hi.1, by simp [t, hi.2]⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  calc ∑ i ∈ S, (t i).card
      ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ => by dsimp only [t]; cases f i <;> simp
    _ = S.card := by simp

private theorem sqd_constProd_symmDiff {F : Type} [CommRing F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    (hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True)
    (S₁ S₂ : Finset (Fin n)) :
    constProd f (symmDiff S₁ S₂) = constProd f S₁ * constProd f S₂ := by
  let g : Fin n → F := fun i => match f i with | .const c => c | .var _ => 1
  have hg2 : ∀ i, g i * g i = 1 := fun i => by
    have hi := hf i; dsimp only [g]
    cases h : f i with
    | const c => rw [h] at hi; simpa [sq] using hi
    | var _ => simp
  have hS1 : S₁ = (S₁ \ S₂) ∪ (S₁ ∩ S₂) := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hS2 : S₂ = (S₂ \ S₁) ∪ (S₁ ∩ S₂) := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hd1 : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (S₂ \ S₁) (S₁ ∩ S₂) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hd3 : Disjoint (S₁ \ S₂) (S₂ \ S₁) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hsq : (∏ i ∈ S₁ ∩ S₂, g i) * (∏ i ∈ S₁ ∩ S₂, g i) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => hg2 i
  dsimp only [constProd]
  change (∏ i ∈ symmDiff S₁ S₂, g i) = (∏ i ∈ S₁, g i) * (∏ i ∈ S₂, g i)
  conv_rhs => arg 1; rw [hS1]
  conv_rhs => arg 2; rw [hS2]
  rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.symmDiff_def, Finset.prod_union hd3]
  calc (∏ i ∈ S₁ \ S₂, g i) * (∏ i ∈ S₂ \ S₁, g i)
      = ((∏ i ∈ S₁ \ S₂, g i) * (∏ i ∈ S₂ \ S₁, g i)) *
          ((∏ i ∈ S₁ ∩ S₂, g i) * (∏ i ∈ S₁ ∩ S₂, g i)) := by rw [hsq, mul_one]
    _ = _ := by ring

/-- Variable-substitution / clustering algebra homomorphism `fourierSubstAlg f hf` on
`FourierMLPoly F n →ₐ[F] FourierMLPoly F m`, mapping each variable `Y_v` either to a `{±1}` scalar
constant `C c` (`c ^ 2 = 1`) or to a target variable `var w`. -/
noncomputable def fourierSubstAlg {F : Type} [CommRing F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    (hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True) :
    FourierMLPoly F n →ₐ[F] FourierMLPoly F m where
  toFun p := ∑ S : Finset (Fin n), (p.coeff S * constProd f S) • mono (oddVars f S)
  map_one' := by
    have heq : ∑ S : Finset (Fin n),
        ((if S = ∅ then (1 : F) else 0) * constProd f S) • mono (oddVars f S) =
        (mono (∅ : Finset (Fin m)) : FourierMLPoly F m) := by
      simp only [ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, oddVars_empty]
      have h1 : constProd f (∅ : Finset (Fin n)) = 1 := rfl
      rw [h1, one_smul]
    calc ∑ S : Finset (Fin n),
          ((1 : FourierMLPoly F n).coeff S * constProd f S) • mono (oddVars f S)
        = ∑ S : Finset (Fin n),
            ((if S = ∅ then (1 : F) else 0) * constProd f S) • mono (oddVars f S) := rfl
      _ = mono ∅ := heq
      _ = 1 := by ext U; rfl
  map_mul' p q := by
    have hmono : ∀ S T : Finset (Fin n),
        ((constProd f (symmDiff S T)) • (mono (oddVars f (symmDiff S T)) : FourierMLPoly F m)) =
          ((constProd f S) • (mono (oddVars f S) : FourierMLPoly F m)) *
            ((constProd f T) • (mono (oddVars f T) : FourierMLPoly F m)) := fun S T => by
      rw [sqd_constProd_symmDiff f hf S T, oddVars_symmDiff f S T,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mono_mul_mono]
    have hcoeff_smul : ∀ (S : Finset (Fin n)),
        (∑ U : Finset (Fin n), ((if U = S then (1 : F) else 0) * constProd f U) •
          (mono (oddVars f U) : FourierMLPoly F m)) =
          constProd f S • mono (oddVars f S) := fun S => by
      simp only [ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    let φ : FourierMLPoly F n →ₗ[F] FourierMLPoly F m :=
      { toFun := fun a => ∑ S : Finset (Fin n), (a.coeff S * constProd f S) • mono (oddVars f S)
        map_add' := fun a b => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => ?_; rw [add_coeff, add_mul, add_smul]
        map_smul' := fun r a => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_; rw [smul_coeff, RingHom.id_apply, mul_assoc, smul_smul] }
    change φ (p * q) = φ p * φ q
    have hp : p = ∑ S : Finset (Fin n), p.coeff S • mono S := as_sum p
    have hq : q = ∑ T : Finset (Fin n), q.coeff T • mono T := as_sum q
    nth_rw 1 [hp, hq]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mono_mul_mono]
    rw [map_sum]
    conv_rhs => rw [hp, hq, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [map_smul, map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    congr 1
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [mono_coeff]
    rw [hcoeff_smul (symmDiff S T), hcoeff_smul S, hcoeff_smul T]
    exact hmono S T
  map_zero' := by simp
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [add_coeff, add_mul, add_smul]
  commutes' r := by
    change ∑ S : Finset (Fin n),
        ((C r : FourierMLPoly F n).coeff S * constProd f S) • mono (oddVars f S) = C r
    simp only [C_coeff, ite_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, oddVars_empty]
    have h1 : constProd f (∅ : Finset (Fin n)) = 1 := rfl
    rw [h1, mul_one, ← C_mul_eq_smul, show (mono (∅ : Finset (Fin m)) : FourierMLPoly F m) = 1
      from by ext U; rfl, mul_one]

/-- Action of `fourierSubstAlg f hf` on basis monomial `mono S`. -/
@[simp] theorem fourierSubstAlg_mono {F : Type} [CommRing F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    (hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True)
    (S : Finset (Fin n)) :
    fourierSubstAlg f hf (mono S) = constProd f S • mono (oddVars f S) := by
  change ∑ T : Finset (Fin n),
      ((if T = S then (1 : F) else 0) * constProd f T) • mono (oddVars f T) = _
  simp only [ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Action of `fourierSubstAlg f hf` on single variable `var v`. -/
@[simp] theorem fourierSubstAlg_var {F : Type} [CommRing F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    (hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True)
    (v : Fin n) :
    fourierSubstAlg f hf (var v) = match f v with | .const c => C c | .var w => var w := by
  dsimp only [var]
  rw [fourierSubstAlg_mono, oddVars_singleton]
  have hcp : constProd f {v} = match f v with | .const c => c | .var _ => 1 := by
    simp [constProd]
  rw [hcp]
  cases f v with
  | const c =>
      rw [← C_mul_eq_smul, show (mono (∅ : Finset (Fin m)) : FourierMLPoly F m) = 1
        from by ext U; rfl, mul_one]
  | var w => simp

/-- Support inclusion `(fourierSubstAlg f hf p).supp ⊆ p.supp.image (oddVars f)`. -/
theorem supp_fourierSubstAlg_subset {F : Type} [CommRing F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    (hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True)
    (p : FourierMLPoly F n) :
    (fourierSubstAlg f hf p).supp ⊆ p.supp.image (oddVars f) := by
  intro U hU
  rw [mem_supp_iff] at hU
  change (∑ S : Finset (Fin n),
      (p.coeff S * constProd f S) • (mono (oddVars f S) : FourierMLPoly F m)).coeff U ≠ 0 at hU
  have hcoeff : ∀ (T : Finset (Finset (Fin n))) (g : Finset (Fin n) → FourierMLPoly F m),
      (∑ S ∈ T, g S).coeff U = ∑ S ∈ T, (g S).coeff U := fun T g => by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a rest ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_coeff, ih]
  rw [hcoeff] at hU
  have hex : ∃ S : Finset (Fin n),
      ((p.coeff S * constProd f S) • (mono (oddVars f S) : FourierMLPoly F m)).coeff U ≠ 0 := by
    by_contra hno; push Not at hno
    exact hU (Finset.sum_eq_zero fun S _ => hno S)
  obtain ⟨S, hS⟩ := hex
  simp only [smul_coeff, mono_coeff] at hS
  have hpS : p.coeff S ≠ 0 := fun h0 => hS (by rw [h0, zero_mul, zero_mul])
  have hUeq : U = oddVars f S := by by_contra hne; apply hS; simp [hne]
  exact Finset.mem_image.mpr ⟨S, mem_supp_iff.mpr hpS, hUeq.symm⟩

/-- Substitution does not increase monomial size: `(fourierSubstAlg f hf p).msize ≤ p.msize`. -/
theorem msize_fourierSubstAlg_le {F : Type} [CommRing F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    (hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True)
    (p : FourierMLPoly F n) :
    (fourierSubstAlg f hf p).msize ≤ p.msize :=
  le_trans (Finset.card_le_card (supp_fourierSubstAlg_subset f hf p)) Finset.card_image_le

/-- Substitution does not increase degree: `(fourierSubstAlg f hf p).deg ≤ p.deg`. -/
theorem deg_fourierSubstAlg_le {F : Type} [CommRing F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    (hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True)
    (p : FourierMLPoly F n) :
    (fourierSubstAlg f hf p).deg ≤ p.deg := by
  apply Finset.sup_le
  intro U hU
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (supp_fourierSubstAlg_subset f hf p hU)
  exact le_trans (card_oddVars_le f S) (Finset.le_sup hS)

private def sqdLincombArg {F : Type} [Zero F] (posOpt : Option Nat) (c : F) : F × Nat :=
  match posOpt with
  | none => (0, 0)
  | some pos => (c, pos)

private theorem sqd_mlLinesAux_append {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s₁ s₂ : List (FourierMLPCStep F n)) :
    fourierMLPcLinesAux axioms acc (s₁ ++ s₂) =
      fourierMLPcLinesAux axioms (fourierMLPcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with | nil => rfl | cons _ _ ih => exact ih _

private theorem sqd_mlLinesAux_length {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s : List (FourierMLPCStep F n)) :
    (fourierMLPcLinesAux axioms acc s).length = acc.length + s.length := by
  induction s generalizing acc with
  | nil => simp [fourierMLPcLinesAux]
  | cons _ _ ih =>
      dsimp only [fourierMLPcLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem sqd_mlLinesAux_getD_lt {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s : List (FourierMLPCStep F n)) (j : Nat)
    (hj : j < acc.length) :
    (fourierMLPcLinesAux axioms acc s).getD j 0 = acc.getD j 0 := by
  induction s generalizing acc with
  | nil => rfl
  | cons a _ ih =>
      dsimp only [fourierMLPcLinesAux]
      have hj' : j < (acc ++ [fourierMLPcEvalStep axioms acc a]).length := by simp; omega
      rw [ih _ hj', List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
        ← List.getD_eq_getElem?_getD]

private theorem sqd_mlLinesAux_prefix_mem {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s : List (FourierMLPCStep F n)) :
    ∀ q ∈ acc, q ∈ fourierMLPcLinesAux axioms acc s := by
  induction s generalizing acc with
  | nil => intro q hq; exact hq
  | cons a rest ih => intro q hq; exact ih _ q (List.mem_append_left _ hq)

private theorem sqd_mlLinesAux_length_ge {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s : List (FourierMLPCStep F n)) :
    acc.length ≤ (fourierMLPcLinesAux axioms acc s).length := by
  rw [sqd_mlLinesAux_length]; omega

private theorem sqd_pcrLazyLinesAux_append {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (pa : List (FourierMLPoly F n))
    (la : List (List (Finset (Fin n) × F))) (s₁ s₂ : List (FourierMLPCStep F n)) :
    pcrLazyLinesAux axioms pa (s₁ ++ s₂) la =
      pcrLazyLinesAux axioms (fourierMLPcLinesAux axioms pa s₁) s₂
        (pcrLazyLinesAux axioms pa s₁ la) := by
  induction s₁ generalizing pa la with | nil => rfl | cons _ _ ih => exact ih _ _

private theorem sqd_foldl_max_le_iff {α : Type} (xs : List α) (f : α → Nat) (B : Nat) :
    (xs.map f).foldl max 0 ≤ B ↔ ∀ x ∈ xs, f x ≤ B := by
  suffices h : ∀ init : Nat, (xs.map f).foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B by
    simpa [Nat.zero_le] using h 0
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih (max init (f x)), Nat.max_le]; tauto

private theorem sqd_msize_pos_of_ne_zero {F : Type} [CommRing F] {n : Nat}
    {p : FourierMLPoly F n} (hp : p ≠ 0) : 1 ≤ p.msize := by
  refine Finset.card_pos.mpr ?_
  rw [Finset.nonempty_iff_ne_empty]
  intro h0; apply hp; ext S
  by_contra hc
  have hmem : S ∈ p.supp := mem_supp_iff.mpr hc
  rw [h0] at hmem; cases hmem

private theorem sqd_length_le_sum_msize {F : Type} [CommRing F] {n : Nat}
    (xs : List (FourierMLPoly F n)) (hnz : ∀ p ∈ xs, p ≠ 0) :
    xs.length ≤ (xs.map msize).sum := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
      have h1 := sqd_msize_pos_of_ne_zero (hnz p List.mem_cons_self)
      have h2 := ih (fun q hq => hnz q (List.mem_cons_of_mem _ hq))
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem sqd_lazy_lines_mem_of_ne_zero {F : Type} [CommRing F] {n : Nat}
    {axioms : List (FourierMLPoly F n)} (pacc : List (FourierMLPoly F n))
    (s : FourierMLPCStep F n) (lacc : List (List (Finset (Fin n) × F)))
    (hle : pacc.length = lacc.length) :
    let pnew := fourierMLPcEvalStep axioms pacc s
    let lnew := (pcrLazyLinesAux axioms pacc [s] lacc).getD pacc.length []
    (pnew ≠ 0 →
      (match s with
      | .axiomStep _ => ∀ S ∈ pnew.supp, (S, pnew.coeff S) ∈ lnew
      | .mulVar _ _ => ∀ S ∈ pnew.supp, (S, pnew.coeff S) ∈ lnew
      | .lincomb α idx₁ β idx₂ =>
          (α ≠ 0 → ∀ S ∈ (pacc.getD idx₁ 0).supp,
            (S, α * (pacc.getD idx₁ 0).coeff S) ∈ lnew) ∧
          (β ≠ 0 → ∀ S ∈ (pacc.getD idx₂ 0).supp,
            (S, β * (pacc.getD idx₂ 0).coeff S) ∈ lnew))) := by
  intro pnew lnew hpne
  have hlnew : lnew = match s with
      | .axiomStep _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
      | .mulVar _ _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
      | .lincomb α idx₁ β idx₂ =>
          let l₁ := pacc.getD idx₁ 0
          let l₂ := pacc.getD idx₂ 0
          (if α = 0 then [] else l₁.supp.toList.map fun S => (S, α * l₁.coeff S)) ++
          (if β = 0 then [] else l₂.supp.toList.map fun S => (S, β * l₂.coeff S)) := by
    dsimp only [lnew, pcrLazyLinesAux]
    rw [List.getD_eq_getElem?_getD, hle, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    split_ifs with h0
    · exact absurd h0 hpne
    · rfl
  rw [hlnew]
  cases s with
  | axiomStep _ | mulVar _ _ =>
      intro S hS; exact List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS, rfl⟩
  | lincomb α idx₁ β idx₂ =>
      constructor
      · intro hα S hS
        exact List.mem_append_left _ (by
          simp only [hα, ↓reduceIte]; exact List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS, rfl⟩)
      · intro hβ S hS
        exact List.mem_append_right _ (by
          simp only [hβ, ↓reduceIte]; exact List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS, rfl⟩)

private theorem sqd_quadRepTerms_lazy_pairs {F : Type} [CommRing F] {n : Nat}
    {axioms : List (FourierMLPoly F n)} (π : FourierPCRMLProof F axioms)
    {t : Finset (Fin n) × F} (ht : t ∈ pcrQuadRepTerms π) :
    ∃ l ∈ pcrLazyLinesAux axioms [] π.steps [],
      ∃ t₁ ∈ l, ∃ t₂ ∈ l, t.1 = symmDiff t₁.1 t₂.1 := by
  dsimp only [pcrQuadRepTerms] at ht
  obtain ⟨l, hl, h1⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨S₁, c₁⟩, hS₁, h2⟩ := List.mem_flatMap.mp h1
  obtain ⟨⟨S₂, c₂⟩, hS₂, rfl⟩ := List.mem_map.mp h2
  exact ⟨l, hl, (S₁, c₁), hS₁, (S₂, c₂), hS₂, rfl⟩

/-- Execute a substitution / restriction / clustering map `f : Fin n → FourierSubstTarget F m`
on `π : FourierPCRMLProof F axioms` while skipping identically zero lines, preserving validity,
`π'.size ≤ π.size`, `π'.deg ≤ π.deg`, `π'.steps.length < π'.size`,
`∀ p ∈ π'.lines, ∃ r ∈ π.lines, p = φ r`, and `qSet π' ⊆ (qSet π).image (oddVars f)`. -/
theorem substProofML {F : Type} [Field F] {n m : Nat}
    (f : Fin n → FourierSubstTarget F m)
    (hf : ∀ i, match f i with | .const c => c ^ 2 = 1 | .var _ => True)
    {axioms : List (FourierMLPoly F n)} (π : FourierPCRMLProof F axioms) :
    ∃ π' : FourierPCRMLProof F (axioms.map (fourierSubstAlg f hf)),
      π'.size ≤ π.size ∧ π'.deg ≤ π.deg ∧ π'.steps.length < π'.size ∧
      (∀ q ∈ fourierMLPcLines (axioms.map (fourierSubstAlg f hf)) π'.steps,
        q ≠ 0 ∧ ∃ r ∈ fourierMLPcLines axioms π.steps, q = fourierSubstAlg f hf r) ∧
      qSet π' ⊆ (qSet π).image (oddVars f) := by
  let φ := fourierSubstAlg f hf
  let fAx := axioms.map φ
  have hstep_fn : ∀ (s : FourierMLPCStep F n) (pacc : List (FourierMLPoly F n))
      (laccOrig : List (List (Finset (Fin n) × F)))
      (acc : List (FourierMLPoly F m)) (laccNew : List (List (Finset (Fin m) × F)))
      (posMap : List (Option Nat)),
      laccOrig.length = pacc.length → laccNew.length = acc.length → posMap.length = pacc.length →
      (∀ k < pacc.length, match posMap.getD k none with
        | none => φ (pacc.getD k 0) = 0
        | some pos => pos < acc.length ∧ acc.getD pos 0 = φ (pacc.getD k 0)) →
      (∀ q ∈ acc, q ≠ 0) → (acc.map msize).sum ≤ (pacc.map msize).sum →
      (∀ l' ∈ laccNew, ∃ l ∈ laccOrig, ∀ t ∈ l', ∃ S c, (S, c) ∈ l ∧ t.1 = oddVars f S) →
      ∃ (chunk : List (FourierMLPCStep F m)) (newOpt : Option Nat),
        let pnew := fourierMLPcEvalStep axioms pacc s
        let pacc' := pacc ++ [pnew]
        let laccOrig' := pcrLazyLinesAux axioms pacc [s] laccOrig
        let acc1 := fourierMLPcLinesAux fAx acc chunk
        let lNew1 := pcrLazyLinesAux fAx acc chunk laccNew
        (match newOpt with
        | none => φ pnew = 0
        | some pos => pos < acc1.length ∧ acc1.getD pos 0 = φ pnew) ∧
        (∀ q ∈ acc1, q ≠ 0) ∧ (acc1.map msize).sum ≤ (pacc'.map msize).sum ∧
        (φ pnew = 0 → chunk = [] ∧ newOpt = none) ∧
        (φ pnew ≠ 0 → ∃ s', chunk = [s'] ∧ acc1 = acc ++ [φ pnew] ∧ newOpt = some acc.length) ∧
        (∀ p ∈ acc1, p ∈ acc ∨ p = φ pnew) ∧
        (∀ l' ∈ lNew1, ∃ l ∈ laccOrig', ∀ t ∈ l', ∃ S c, (S, c) ∈ l ∧ t.1 = oddVars f S) := by
    intro s pacc laccOrig acc laccNew posMap hlO hlN _ hpos hnz hms hlz
    let pnew := fourierMLPcEvalStep axioms pacc s
    let pacc' := pacc ++ [pnew]
    let laccOrig' := pcrLazyLinesAux axioms pacc [s] laccOrig
    let lnewO := laccOrig'.getD pacc.length []
    have hlnewO_mem_list : lnewO ∈ laccOrig' := by
      dsimp only [lnewO, laccOrig', pcrLazyLinesAux]
      rw [List.getD_eq_getElem?_getD, ← hlO, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      exact List.mem_append_right _ List.mem_cons_self
    by_cases hpz : φ pnew = 0
    · refine ⟨[], none, hpz, hnz, ?_, fun _ => ⟨rfl, rfl⟩, fun h => absurd hpz h,
        fun _ hp => Or.inl hp, fun l' hl' => ?_⟩
      · simp only [fourierMLPcLinesAux, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]; omega
      · obtain ⟨l, hl, ht⟩ := hlz l' hl'
        exact ⟨l, by dsimp only [laccOrig', pcrLazyLinesAux]; exact List.mem_append_left _ hl, ht⟩
    · have hpne : pnew ≠ 0 := fun h0 => hpz (by rw [h0, map_zero])
      have hmake : ∃ s' : FourierMLPCStep F m,
          fourierMLPcEvalStep fAx acc s' = φ pnew ∧
          ∀ t ∈ (pcrLazyLinesAux fAx acc [s'] laccNew).getD acc.length [],
            ∃ S c, (S, c) ∈ lnewO ∧ t.1 = oddVars f S := by
        have hax_mem := sqd_lazy_lines_mem_of_ne_zero pacc s laccOrig hlO.symm hpne
        cases s with
        | axiomStep j =>
            have hev : fourierMLPcEvalStep fAx acc (.axiomStep j) = φ pnew := by
              simpa [pnew, fourierMLPcEvalStep, fAx] using sqd_getD_map_hom φ (map_zero _) axioms j
            refine ⟨.axiomStep j, hev, fun t ht => ?_⟩
            simp only [pcrLazyLinesAux, hev, hpz, ↓reduceIte] at ht
            rw [List.getD_eq_getElem?_getD, ← hlN, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at ht
            obtain ⟨U, hU, rfl⟩ := List.mem_map.mp ht
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp
              (supp_fourierSubstAlg_subset f hf pnew (Finset.mem_toList.mp hU))
            exact ⟨S, pnew.coeff S, hax_mem S hS, rfl⟩
        | mulVar idx v =>
            have hidx : idx < pacc.length := by
              by_contra hge; apply hpne
              have h0 : pacc.getD idx 0 = 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
                  Option.getD_none]
              dsimp only [pnew, fourierMLPcEvalStep]
              rw [h0, mul_zero]
            have hpo := hpos idx hidx
            cases hfv : f v with
            | const c =>
                cases hopt : posMap.getD idx none with
                | none =>
                    rw [hopt] at hpo; exfalso; apply hpz
                    simp only [pnew, fourierMLPcEvalStep, map_mul, φ, hpo, mul_zero]
                | some pos =>
                    rw [hopt] at hpo
                    have hev : fourierMLPcEvalStep fAx acc (.lincomb c pos 0 pos) = φ pnew := by
                      simp only [fourierMLPcEvalStep, zero_smul, add_zero, hpo.2, pnew,
                        map_mul, φ, fourierSubstAlg_var, hfv, C_mul_eq_smul]
                    refine ⟨.lincomb c pos 0 pos, hev, fun t ht => ?_⟩
                    simp only [pcrLazyLinesAux, hev, hpz, ↓reduceIte] at ht
                    rw [List.getD_eq_getElem?_getD, ← hlN, List.getElem?_append_right le_rfl,
                      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at ht
                    have h0_eq : (0 : F) = 0 := rfl
                    have hc0 : c ≠ 0 := by
                      have hci := hf v; rw [hfv] at hci
                      intro hc0; rw [hc0] at hci; simp at hci
                    simp only [hc0, ↓reduceIte, List.append_nil] at ht
                    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp ht
                    rw [hpo.2] at hU
                    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp
                      (supp_fourierSubstAlg_subset f hf (pacc.getD idx 0) (Finset.mem_toList.mp hU))
                    have hsin : symmDiff {v} S ∈ pnew.supp := by
                      dsimp only [pnew, fourierMLPcEvalStep]
                      rw [var, supp_mono_mul]; exact Finset.mem_image.mpr ⟨S, hS, rfl⟩
                    refine ⟨symmDiff {v} S, pnew.coeff (symmDiff {v} S), hax_mem _ hsin, ?_⟩
                    rw [oddVars_symmDiff, oddVars_singleton, hfv]
                    ext x; simp [mem_symmDiff]
            | var w =>
                cases hopt : posMap.getD idx none with
                | none =>
                    rw [hopt] at hpo; exfalso; apply hpz
                    simp only [pnew, fourierMLPcEvalStep, map_mul, φ, hpo, mul_zero]
                | some pos =>
                    rw [hopt] at hpo
                    have hev : fourierMLPcEvalStep fAx acc (.mulVar pos w) = φ pnew := by
                      simp only [fourierMLPcEvalStep, hpo.2, pnew, map_mul, φ,
                        fourierSubstAlg_var, hfv]
                    refine ⟨.mulVar pos w, hev, fun t ht => ?_⟩
                    simp only [pcrLazyLinesAux, hev, hpz, ↓reduceIte] at ht
                    rw [List.getD_eq_getElem?_getD, ← hlN, List.getElem?_append_right le_rfl,
                      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at ht
                    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp ht
                    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp
                      (supp_fourierSubstAlg_subset f hf pnew (Finset.mem_toList.mp hU))
                    exact ⟨S, pnew.coeff S, hax_mem S hS, rfl⟩
        | lincomb α idx₁ β idx₂ =>
            let p1 := pacc.getD idx₁ 0
            let p2 := pacc.getD idx₂ 0
            let opt1 := if idx₁ < pacc.length then posMap.getD idx₁ none else none
            let opt2 := if idx₂ < pacc.length then posMap.getD idx₂ none else none
            let a1 := sqdLincombArg opt1 α
            let a2 := sqdLincombArg opt2 β
            have hside : ∀ (idx : Nat) (c : F) (opt : Option Nat),
                (if idx < pacc.length then posMap.getD idx none else none) = opt →
                (acc.getD (sqdLincombArg opt c).2 0 = φ (pacc.getD idx 0) ∨
                  (sqdLincombArg opt c).1 = 0) ∧
                (sqdLincombArg opt c).1 • acc.getD (sqdLincombArg opt c).2 0 =
                  c • φ (pacc.getD idx 0) := fun idx c opt hopt => by
              by_cases hlt : idx < pacc.length
              · have hpo := hpos idx hlt
                cases ho : posMap.getD idx none with
                | none =>
                    simp only [hlt, ↓reduceIte, ho] at hopt; subst hopt
                    rw [ho] at hpo; dsimp only at hpo
                    exact ⟨Or.inr rfl, by dsimp only [sqdLincombArg]; rw [hpo, smul_zero, zero_smul]⟩
                | some pos =>
                    simp only [hlt, ↓reduceIte, ho] at hopt; subst hopt
                    rw [ho] at hpo; exact ⟨Or.inl hpo.2, by dsimp only [sqdLincombArg]; rw [hpo.2]⟩
              · simp only [hlt, ↓reduceIte] at hopt; subst hopt
                have h0 : pacc.getD idx 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
                    Option.getD_none]
                exact ⟨Or.inr rfl, by dsimp only [sqdLincombArg]; rw [h0, map_zero, smul_zero, zero_smul]⟩
            have hs1 := hside idx₁ α opt1 rfl
            have hs2 := hside idx₂ β opt2 rfl
            have hev : fourierMLPcEvalStep fAx acc (.lincomb a1.1 a1.2 a2.1 a2.2) = φ pnew := by
              dsimp only [fourierMLPcEvalStep, pnew]
              rw [hs1.2, hs2.2, map_add, map_smul, map_smul]
            refine ⟨.lincomb a1.1 a1.2 a2.1 a2.2, hev, fun t ht => ?_⟩
            simp only [pcrLazyLinesAux, hev, hpz, ↓reduceIte] at ht
            rw [List.getD_eq_getElem?_getD, ← hlN, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at ht
            rcases List.mem_append.mp ht with hlt1 | hlt2
            · by_cases ha0 : a1.1 = 0
              · simp [ha0] at hlt1
              · simp only [ha0, ↓reduceIte] at hlt1
                obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hlt1
                have hacc_eq := hs1.1.resolve_right ha0
                have ha_orig : α ≠ 0 := fun h0 => ha0 (by
                  dsimp only [a1]; cases opt1 <;> simp [sqdLincombArg, h0])
                rw [hacc_eq] at hU
                obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp
                  (supp_fourierSubstAlg_subset f hf p1 (Finset.mem_toList.mp hU))
                exact ⟨S, α * p1.coeff S, hax_mem.1 ha_orig S hS, rfl⟩
            · by_cases hb0 : a2.1 = 0
              · simp [hb0] at hlt2
              · simp only [hb0, ↓reduceIte] at hlt2
                obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hlt2
                have hacc_eq := hs2.1.resolve_right hb0
                have hb_orig : β ≠ 0 := fun h0 => hb0 (by
                  dsimp only [a2]; cases opt2 <;> simp [sqdLincombArg, h0])
                rw [hacc_eq] at hU
                obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp
                  (supp_fourierSubstAlg_subset f hf p2 (Finset.mem_toList.mp hU))
                exact ⟨S, β * p2.coeff S, hax_mem.2 hb_orig S hS, rfl⟩
      obtain ⟨s', hs'_eq, hs'_lz⟩ := hmake
      have hacc1 : fourierMLPcLinesAux fAx acc [s'] = acc ++ [φ pnew] := by
        simp [fourierMLPcLinesAux, hs'_eq]
      refine ⟨[s'], some acc.length, ?_, ?_, ?_, fun h => absurd h hpz,
        fun _ => ⟨s', rfl, hacc1, rfl⟩, fun p hp => ?_, fun l' hl' => ?_⟩
      · rw [hacc1]; simp [pnew]
      · intro q hq; rw [hacc1, List.mem_append, List.mem_singleton] at hq
        rcases hq with h0 | rfl; exact hnz q h0; exact hpz
      · rw [hacc1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hms_le : (φ pnew).msize ≤ pnew.msize := msize_fourierSubstAlg_le f hf pnew
        dsimp only [pnew] at hms_le ⊢; omega
      · rw [hacc1, List.mem_append, List.mem_singleton] at hp; exact hp
      · dsimp only [pcrLazyLinesAux] at hl'
        rcases List.mem_append.mp hl' with hprev | hlast
        · obtain ⟨l, hl, ht⟩ := hlz l' hprev
          exact ⟨l, by dsimp only [laccOrig', pcrLazyLinesAux]; exact List.mem_append_left _ hl, ht⟩
        · rw [List.mem_singleton.mp hlast]
          refine ⟨lnewO, hlnewO_mem_list, ?_⟩
          dsimp only [pcrLazyLinesAux] at hs'_lz
          rw [List.getD_eq_getElem?_getD, ← hlN, List.getElem?_append_right le_rfl,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hs'_lz
          exact hs'_lz
  have hsim : ∀ (ss : List (FourierMLPCStep F n)) (pacc : List (FourierMLPoly F n))
      (laccOrig : List (List (Finset (Fin n) × F)))
      (acc : List (FourierMLPoly F m)) (laccNew : List (List (Finset (Fin m) × F)))
      (posMap : List (Option Nat)),
      laccOrig.length = pacc.length → laccNew.length = acc.length → posMap.length = pacc.length →
      (∀ k < pacc.length, match posMap.getD k none with
        | none => φ (pacc.getD k 0) = 0
        | some pos => pos < acc.length ∧ acc.getD pos 0 = φ (pacc.getD k 0)) →
      (∀ q ∈ acc, q ≠ 0) → (acc.map msize).sum ≤ (pacc.map msize).sum →
      (∀ l' ∈ laccNew, ∃ l ∈ laccOrig, ∀ t ∈ l', ∃ S c, (S, c) ∈ l ∧ t.1 = oddVars f S) →
      ∃ outSteps : List (FourierMLPCStep F m),
        let pOut := fourierMLPcLinesAux axioms pacc ss
        let lOrigOut := pcrLazyLinesAux axioms pacc ss laccOrig
        let accOut := fourierMLPcLinesAux fAx acc outSteps
        let lNewOut := pcrLazyLinesAux fAx acc outSteps laccNew
        ∃ outPos : List (Option Nat),
          lOrigOut.length = pOut.length ∧ lNewOut.length = accOut.length ∧
          outPos.length = pOut.length ∧
          (∀ k < pOut.length, match outPos.getD k none with
            | none => φ (pOut.getD k 0) = 0
            | some pos => pos < accOut.length ∧ accOut.getD pos 0 = φ (pOut.getD k 0)) ∧
          (∀ q ∈ accOut, q ≠ 0) ∧ (accOut.map msize).sum ≤ (pOut.map msize).sum ∧
          (∀ p ∈ accOut, p ∈ acc ∨ ∃ r ∈ pOut, p = φ r) ∧
          (∀ l' ∈ lNewOut, ∃ l ∈ lOrigOut, ∀ t ∈ l', ∃ S c, (S, c) ∈ l ∧ t.1 = oddVars f S) := by
    intro ss
    induction ss with
    | nil =>
        intro pacc laccOrig acc laccNew posMap hlO hlN hlen hpos hnz hms hlz
        exact ⟨[], posMap, hlO, hlN, hlen, hpos, hnz, hms, fun _ hp => Or.inl hp, hlz⟩
    | cons s rest ih =>
        intro pacc laccOrig acc laccNew posMap hlO hlN hlen hpos hnz hms hlz
        obtain ⟨chunk, newOpt, hopt_ok, hnz1, hms1, hzero1, hnz_app, hmem1, hlz1⟩ :=
          hstep_fn s pacc laccOrig acc laccNew posMap hlO hlN hlen hpos hnz hms hlz
        let pnew := fourierMLPcEvalStep axioms pacc s
        let pacc' := pacc ++ [pnew]
        let laccOrig' := pcrLazyLinesAux axioms pacc [s] laccOrig
        let acc1 := fourierMLPcLinesAux fAx acc chunk
        let lNew1 := pcrLazyLinesAux fAx acc chunk laccNew
        let posMap' := posMap ++ [newOpt]
        have hlO' : laccOrig'.length = pacc'.length := by
          dsimp only [laccOrig', pacc', pcrLazyLinesAux]; simp [hlO]
        have hlN1 : lNew1.length = acc1.length := by
          dsimp only [lNew1, acc1]
          by_cases hp0 : φ pnew = 0
          · rcases hzero1 hp0 with ⟨hc0, _⟩; simp [hc0, hlN, fourierMLPcLinesAux, pcrLazyLinesAux]
          · obtain ⟨s', rfl, _⟩ := hnz_app hp0; simp [pcrLazyLinesAux, fourierMLPcLinesAux, hlN]
        have hlen' : posMap'.length = pacc'.length := by simp [posMap', pacc', hlen]
        have hpos' : ∀ k < pacc'.length, match posMap'.getD k none with
            | none => φ (pacc'.getD k 0) = 0
            | some pos => pos < acc1.length ∧ acc1.getD pos 0 = φ (pacc'.getD k 0) := by
          intro k hk
          dsimp only [posMap', pacc'] at hk ⊢
          rw [List.length_append, List.length_singleton] at hk
          simp only [List.getD_eq_getElem?_getD]
          by_cases hk0 : k < pacc.length
          · have hpk := hpos k hk0
            rw [List.getElem?_append_left (hlen ▸ hk0), List.getElem?_append_left hk0]
            simp only [List.getD_eq_getElem?_getD] at hpk
            cases hm : (posMap[k]?).getD none with
            | none => rw [hm] at hpk; exact hpk
            | some pos =>
                rw [hm] at hpk
                have hle : acc.length ≤ acc1.length := by
                  dsimp only [acc1]; rw [sqd_mlLinesAux_length]; omega
                refine ⟨lt_of_lt_of_le hpk.1 hle, ?_⟩
                have hg := sqd_mlLinesAux_getD_lt fAx acc chunk pos hpk.1
                simp only [List.getD_eq_getElem?_getD] at hg; rw [hg, hpk.2]
          · have heq : k = pacc.length := by omega
            subst heq
            rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact hopt_ok
        obtain ⟨restSteps, outPos, hoO, hoN, hoLen, hoPos, hoNz, hoMs, hoMem, hoLz⟩ :=
          ih pacc' laccOrig' acc1 lNew1 posMap' hlO' hlN1 hlen' hpos' hnz1 hms1 hlz1
        refine ⟨chunk ++ restSteps, outPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change (pcrLazyLinesAux axioms pacc ([s] ++ rest) laccOrig).length =
            (fourierMLPcLinesAux axioms pacc' rest).length
          rw [sqd_pcrLazyLinesAux_append]; exact hoO
        · rw [sqd_pcrLazyLinesAux_append, sqd_mlLinesAux_append]; exact hoN
        · simpa [pacc', fourierMLPcLinesAux] using hoLen
        · rw [sqd_mlLinesAux_append]; simpa [pacc', fourierMLPcLinesAux, acc1] using hoPos
        · rw [sqd_mlLinesAux_append]; exact hoNz
        · rw [sqd_mlLinesAux_append]; simpa [pacc', fourierMLPcLinesAux] using hoMs
        · rw [sqd_mlLinesAux_append]
          intro p hp
          rcases hoMem p hp with h1 | ⟨r, hr, rfl⟩
          · rcases hmem1 p h1 with ha | rfl
            · exact Or.inl ha
            · exact Or.inr ⟨pnew, sqd_mlLinesAux_prefix_mem axioms pacc' rest pnew
                (List.mem_append_right _ List.mem_cons_self), rfl⟩
          · exact Or.inr ⟨r, hr, rfl⟩
        · rw [sqd_pcrLazyLinesAux_append]
          change ∀ l' ∈ pcrLazyLinesAux fAx acc1 restSteps lNew1,
            ∃ l ∈ pcrLazyLinesAux axioms pacc ([s] ++ rest) laccOrig, _
          rw [sqd_pcrLazyLinesAux_append]; exact hoLz
  rcases List.eq_nil_or_concat π.steps with hnil | ⟨initSteps, lastStep, hsteps⟩
  · exfalso; have h1 := π.last_one
    rw [hnil] at h1; simp [fourierMLPcLines, fourierMLPcLinesAux] at h1
  · rw [List.concat_eq_append] at hsteps
    obtain ⟨initOut, outPos0, hoO0, hoN0, hoLen0, hoPos0, hoNz0, hoMs0, hoMem0, hoLz0⟩ :=
      hsim initSteps [] [] [] [] [] rfl rfl rfl (fun _ h => by simp at h)
        (fun _ h => by cases h) (by simp) (fun _ h => by cases h)
    let pInit := fourierMLPcLinesAux axioms [] initSteps
    let lOrigInit := pcrLazyLinesAux axioms [] initSteps []
    let accInit := fourierMLPcLinesAux fAx [] initOut
    let lNewInit := pcrLazyLinesAux fAx [] initOut []
    obtain ⟨lastChunk, _, _, hnzF, hmsF, _, hnzAppF, hmemF, hlzF⟩ :=
      hstep_fn lastStep pInit lOrigInit accInit lNewInit outPos0 hoO0 hoN0 hoLen0 hoPos0
        hoNz0 hoMs0 hoLz0
    have hp_last_eq : fourierMLPcEvalStep axioms pInit lastStep = 1 := by
      have htot : fourierMLPcLines axioms π.steps =
          pInit ++ [fourierMLPcEvalStep axioms pInit lastStep] := by
        dsimp only [fourierMLPcLines, pInit]
        rw [hsteps, sqd_mlLinesAux_append]; rfl
      have hl1 := π.last_one; rw [htot, List.getLast?_concat] at hl1
      exact Option.some.inj hl1
    have hphi1 : φ (fourierMLPcEvalStep axioms pInit lastStep) = 1 := by rw [hp_last_eq, map_one]
    have h1ne : (1 : FourierMLPoly F m) ≠ 0 := fun h0 =>
      one_ne_zero (congrArg (fun q : FourierMLPoly F m => q.coeff ∅) h0)
    obtain ⟨sLast, _, haccFin, _⟩ := hnzAppF (hphi1 ▸ h1ne)
    let finSteps := initOut ++ lastChunk
    have hfinLines : fourierMLPcLines fAx finSteps = accInit ++ [1] := by
      dsimp only [fourierMLPcLines, finSteps, accInit]
      rw [sqd_mlLinesAux_append, haccFin, hphi1]
    have hlast_one : (fourierMLPcLines fAx finSteps).getLast? = some 1 := by
      rw [hfinLines, List.getLast?_concat]
    let π' : FourierPCRMLProof F fAx := ⟨finSteps, hlast_one⟩
    have htot_eq : fourierMLPcLines axioms π.steps =
        pInit ++ [fourierMLPcEvalStep axioms pInit lastStep] := by
      dsimp only [fourierMLPcLines, pInit]
      rw [hsteps, sqd_mlLinesAux_append]; rfl
    have hlines_prop : ∀ q ∈ fourierMLPcLines fAx π'.steps,
        q ≠ 0 ∧ ∃ r ∈ fourierMLPcLines axioms π.steps, q = φ r := by
      intro q hq
      have hq' : q ∈ fourierMLPcLinesAux fAx accInit lastChunk := by
        simpa [π', fourierMLPcLines, finSteps, accInit, sqd_mlLinesAux_append] using hq
      refine ⟨hnzF q hq', ?_⟩
      rcases hmemF q hq' with hinit | rfl
      · rcases hoMem0 q hinit with h0 | ⟨r, hr, rfl⟩
        · cases h0
        · exact ⟨r, htot_eq ▸ List.mem_append_left _ hr, rfl⟩
      · exact ⟨_, htot_eq ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩
    refine ⟨π', ?_, ?_, ?_, hlines_prop, ?_⟩
    · dsimp only [FourierPCRMLProof.size, π']
      have hms_fin : (fourierMLPcLines fAx finSteps).map msize =
          ((fourierMLPcLinesAux fAx accInit lastChunk).map msize) := by
        dsimp only [fourierMLPcLines, finSteps, accInit]; rw [sqd_mlLinesAux_append]
      rw [hms_fin, htot_eq]
      change ((fourierMLPcLinesAux fAx accInit lastChunk).map msize).sum + 1 ≤
        ((pInit ++ [fourierMLPcEvalStep axioms pInit lastStep]).map msize).sum + 1
      omega
    · dsimp only [FourierPCRMLProof.deg, π']
      rw [sqd_foldl_max_le_iff]
      intro p hp
      have horig_deg : ∀ r ∈ fourierMLPcLines axioms π.steps, r.deg ≤ π.deg := fun r hr =>
        (sqd_foldl_max_le_iff (fourierMLPcLines axioms π.steps) FourierMLPoly.deg π.deg).mp
          le_rfl r hr
      obtain ⟨_, r, hr, rfl⟩ := hlines_prop p hp
      exact le_trans (deg_fourierSubstAlg_le f hf r) (horig_deg r hr)
    · have hlen_steps : finSteps.length = (fourierMLPcLines fAx finSteps).length := by
        dsimp only [fourierMLPcLines]; rw [sqd_mlLinesAux_length, List.length_nil, Nat.zero_add]
      have hsum_ge : (fourierMLPcLines fAx finSteps).length ≤
          ((fourierMLPcLines fAx finSteps).map msize).sum :=
        sqd_length_le_sum_msize (fourierMLPcLines fAx finSteps) (fun q hq => (hlines_prop q hq).1)
      have hsz_eq : π'.size = ((fourierMLPcLines fAx finSteps).map msize).sum + 1 := rfl
      rw [hsz_eq]; change finSteps.length < _; rw [hlen_steps]; exact Nat.lt_succ_of_le hsum_ge
    · intro U hU
      obtain ⟨cU, hcU⟩ := exists_mem_pcrQuadRep_of_mem_qSet hU
      obtain ⟨l', hl', t₁, ht₁, t₂, ht₂, hUeq⟩ := sqd_quadRepTerms_lazy_pairs π' hcU
      dsimp only at hUeq
      have hl'_in : l' ∈ pcrLazyLinesAux fAx accInit lastChunk lNewInit := by
        dsimp only [π', finSteps, accInit, lNewInit] at hl'
        rwa [← sqd_pcrLazyLinesAux_append]
      obtain ⟨l, hl, htl⟩ := hlzF l' hl'_in
      have hl_orig : l ∈ pcrLazyLinesAux axioms [] π.steps [] := by
        dsimp only [lOrigInit, pInit] at hl; rwa [hsteps, sqd_pcrLazyLinesAux_append]
      obtain ⟨S₁, c₁, hS₁, h1eq⟩ := htl t₁ ht₁
      obtain ⟨S₂, c₂, hS₂, h2eq⟩ := htl t₂ ht₂
      rw [Finset.mem_image]
      refine ⟨symmDiff S₁ S₂, ?_, ?_⟩
      · exact mem_qSet_of_mem_pcrQuadRep (t := (symmDiff S₁ S₂, c₁ * c₂))
          (List.mem_flatMap.mpr ⟨l, hl_orig, List.mem_flatMap.mpr
            ⟨(S₁, c₁), hS₁, List.mem_map.mpr ⟨(S₂, c₂), hS₂, rfl⟩⟩⟩)
      · rw [oddVars_symmDiff, ← h1eq, ← h2eq, ← hUeq]

/-- Zero-branch component `P₀` of `p` with respect to `x : Fin n` (`x`-free terms). -/
def splitZero {F : Type} [Zero F] {n : Nat} (x : Fin n) (p : FourierMLPoly F n) :
    FourierMLPoly F n :=
  ⟨fun U => if x ∈ U then 0 else p.coeff U⟩

/-- `Y_x`-coefficient component `P₁` of `p` with respect to `x : Fin n` (`x`-terms with `x`
removed). -/
def splitOne {F : Type} [Zero F] {n : Nat} (x : Fin n) (p : FourierMLPoly F n) :
    FourierMLPoly F n :=
  ⟨fun U => if x ∈ U then 0 else p.coeff (insert x U)⟩

/-- Unified `b`-branch component (`false ↦ splitZero`, `true ↦ splitOne`). -/
def splitComp {F : Type} [Zero F] {n : Nat} (b : Bool) (x : Fin n) (p : FourierMLPoly F n) :
    FourierMLPoly F n :=
  if b then splitOne x p else splitZero x p

/-- Coefficient formula for `splitZero`. -/
@[simp] theorem splitZero_coeff {F : Type} [Zero F] {n : Nat} (x : Fin n)
    (p : FourierMLPoly F n) (U : Finset (Fin n)) :
    (splitZero x p).coeff U = if x ∈ U then 0 else p.coeff U := rfl

/-- Coefficient formula for `splitOne`. -/
@[simp] theorem splitOne_coeff {F : Type} [Zero F] {n : Nat} (x : Fin n)
    (p : FourierMLPoly F n) (U : Finset (Fin n)) :
    (splitOne x p).coeff U = if x ∈ U then 0 else p.coeff (insert x U) := rfl

/-- `splitZero x p` and `splitOne x p` contain no monomial mentioning `x`. -/
theorem splitComp_x_free {F : Type} [CommRing F] {n : Nat} (b : Bool) (x : Fin n)
    (p : FourierMLPoly F n) : ∀ U ∈ (splitComp b x p).supp, x ∉ U := by
  intro U hU hx
  cases b <;> simp only [splitComp, ↓reduceIte, Bool.false_eq_true, mem_supp_iff,
    splitZero_coeff, splitOne_coeff, hx] at hU <;> exact hU rfl

/-- Support characterization for `splitComp b x p`. -/
theorem mem_supp_splitComp_iff {F : Type} [CommRing F] {n : Nat} (b : Bool) (x : Fin n)
    (p : FourierMLPoly F n) (U : Finset (Fin n)) :
    U ∈ (splitComp b x p).supp ↔ x ∉ U ∧ (if b then insert x U else U) ∈ p.supp := by
  cases b
  · simp only [splitComp, Bool.false_eq_true, ↓reduceIte, mem_supp_iff, splitZero_coeff]
    by_cases hx : x ∈ U <;> simp [hx]
  · simp only [splitComp, ↓reduceIte, mem_supp_iff, splitOne_coeff]
    by_cases hx : x ∈ U <;> simp [hx]

/-- Monomial sizes of `splitZero x p` and `splitOne x p` sum exactly to `p.msize`. -/
theorem msize_splitZero_add_splitOne {F : Type} [CommRing F] {n : Nat} (x : Fin n)
    (p : FourierMLPoly F n) :
    (splitZero x p).msize + (splitOne x p).msize = p.msize := by
  have hz : (splitZero x p).supp = p.supp.filter (x ∉ ·) := by
    ext U
    simpa [splitComp, Finset.mem_filter] using (mem_supp_splitComp_iff false x p U).trans and_comm
  have ho : (splitOne x p).supp = (p.supp.filter (x ∈ ·)).image (Finset.erase · x) := by
    ext U; rw [Finset.mem_image]
    constructor
    · intro hU
      have h := (mem_supp_splitComp_iff true x p U).mp (by simpa [splitComp] using hU)
      exact ⟨insert x U, Finset.mem_filter.mpr ⟨h.2, Finset.mem_insert_self x U⟩,
        Finset.erase_insert h.1⟩
    · rintro ⟨S, hS, rfl⟩
      rw [Finset.mem_filter] at hS
      exact (mem_supp_splitComp_iff true x p (S.erase x)).mpr
        ⟨Finset.notMem_erase x S, by simpa [Finset.insert_erase hS.2] using hS.1⟩
  dsimp only [msize]
  rw [hz, ho, Finset.card_image_of_injOn]
  · have h := Finset.card_filter_add_card_filter_not (s := p.supp) (fun U => x ∈ U); omega
  · intro S₁ h₁ S₂ h₂ heq
    have h₁' := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
    have h₂' := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
    have hins : insert x (S₁.erase x) = insert x (S₂.erase x) := congrArg (insert x) heq
    rwa [Finset.insert_erase h₁'.2, Finset.insert_erase h₂'.2] at hins

/-- `splitComp b x p` has degree at most `p.deg`. -/
theorem deg_splitComp_le {F : Type} [CommRing F] {n : Nat} (b : Bool) (x : Fin n)
    (p : FourierMLPoly F n) : (splitComp b x p).deg ≤ p.deg := by
  apply Finset.sup_le
  intro U hU
  rw [mem_supp_splitComp_iff] at hU
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hU; exact Finset.le_sup hU.2
  · simp only [↓reduceIte] at hU
    exact le_trans (Finset.card_le_card (Finset.subset_insert x U)) (Finset.le_sup hU.2)

private theorem splitComp_one {F : Type} [CommRing F] {n : Nat} (b : Bool) (x : Fin n) :
    splitComp b x (1 : FourierMLPoly F n) = if b then 0 else 1 := by
  cases b <;> ext U <;> simp only [splitComp, ↓reduceIte, Bool.false_eq_true, splitZero_coeff,
    splitOne_coeff, one_coeff, zero_coeff]
  · by_cases h0 : U = ∅; subst h0; simp; by_cases hx : x ∈ U <;> simp [hx, h0]
  · split_ifs with hx hins
    · rfl
    · exact absurd hins (Finset.insert_ne_empty x U)
    · rfl

private theorem splitComp_zero {F : Type} [CommRing F] {n : Nat} (b : Bool) (x : Fin n) :
    splitComp b x (0 : FourierMLPoly F n) = 0 := by cases b <;> ext U <;> simp [splitComp]

private theorem splitComp_of_x_free {F : Type} [CommRing F] {n : Nat} (b : Bool) (x : Fin n)
    {p : FourierMLPoly F n} (h : ∀ U ∈ p.supp, x ∉ U) :
    splitComp b x p = if b then 0 else p := by
  cases b
  · ext U; simp only [splitComp, Bool.false_eq_true, ↓reduceIte, splitZero_coeff]
    by_cases hx : x ∈ U
    · have h0 : p.coeff U = 0 := by by_contra hc; exact h U (mem_supp_iff.mpr hc) hx
      simp [hx, h0]
    · simp [hx]
  · ext U; simp only [splitComp, ↓reduceIte, splitOne_coeff, zero_coeff]
    split_ifs with hx
    · rfl
    · by_contra hc; exact h (insert x U) (mem_supp_iff.mpr hc) (Finset.mem_insert_self x U)

private theorem splitComp_add {F : Type} [CommRing F] {n : Nat} (b : Bool) (x : Fin n)
    (p q : FourierMLPoly F n) :
    splitComp b x (p + q) = splitComp b x p + splitComp b x q := by
  cases b <;> ext U <;> simp only [splitComp, ↓reduceIte, Bool.false_eq_true, splitZero_coeff,
    splitOne_coeff, add_coeff] <;> split_ifs <;> simp

private theorem splitComp_smul {F : Type} [CommRing F] {n : Nat} (b : Bool) (x : Fin n) (r : F)
    (p : FourierMLPoly F n) :
    splitComp b x (r • p) = r • splitComp b x p := by
  cases b <;> ext U <;> simp only [splitComp, ↓reduceIte, Bool.false_eq_true, splitZero_coeff,
    splitOne_coeff, smul_coeff] <;> split_ifs <;> simp

private theorem splitComp_mul_var {F : Type} [CommRing F] {n : Nat} (b : Bool) (x v : Fin n)
    (p : FourierMLPoly F n) :
    splitComp b x (var v * p) =
      if v = x then splitComp (!b) x p else var v * splitComp b x p := by
  by_cases hvx : v = x
  · subst hvx; simp only [↓reduceIte]
    cases b <;> ext U <;> simp only [splitComp, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, splitZero_coeff, splitOne_coeff, var, mul_coeff, mono_coeff, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    · by_cases hx : v ∈ U
      · simp [hx]
      · have hsd : symmDiff {v} U = insert v U := by
          ext i; by_cases hix : i = v <;> simp [mem_symmDiff, hix, hx]
        simp [hx, hsd]
    · by_cases hx : v ∈ U
      · simp [hx]
      · have hsd : symmDiff {v} (insert v U) = U := by
          ext i; by_cases hix : i = v <;> simp [mem_symmDiff, hix, hx]
        simp [hx, hsd]
  · simp only [hvx, ↓reduceIte]
    cases b <;> ext U <;> simp only [splitComp, ↓reduceIte, Bool.false_eq_true,
      splitZero_coeff, splitOne_coeff, var, mul_coeff, mono_coeff, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
    · by_cases hx : x ∈ U
      · simp [hx, show x ∈ symmDiff {v} U from by simp [mem_symmDiff, hx, Ne.symm hvx]]
      · simp [hx, show x ∉ symmDiff {v} U from by simp [mem_symmDiff, hx, Ne.symm hvx]]
    · by_cases hx : x ∈ U
      · simp [hx, show x ∈ symmDiff {v} U from by simp [mem_symmDiff, hx, Ne.symm hvx]]
      · have hcomm : insert x (symmDiff {v} U) = symmDiff {v} (insert x U) := by
          ext i
          by_cases hiv : i = v
          · subst hiv; simp [mem_symmDiff, hvx]
          · by_cases hix : i = x
            · subst hix; simp [mem_symmDiff, Ne.symm hvx]
            · simp [mem_symmDiff, hiv, hix]
        simp [hx, show x ∉ symmDiff {v} U from by simp [mem_symmDiff, hx, Ne.symm hvx], hcomm]

/-- **Sokolov `Split_x` on `FourierPCRMLProof` (`splitProofML`):**
given any variable `x` absent from all `axioms`, constructs an `x`-free refutation `π'` of the same
`axioms` (with `0`-lines skipped) satisfying `π'.size ≤ π.size`, `π'.deg ≤ π.deg`,
`π'.steps.length < π'.size`, line support subset relation, and `qSet π' ⊆ (qSet π).filter (x ∉ ·)`. -/
theorem splitProofML {F : Type} [Field F] {n : Nat} (x : Fin n)
    {axioms : List (FourierMLPoly F n)}
    (hax : ∀ a ∈ axioms, ∀ U ∈ a.supp, x ∉ U) (π : FourierPCRMLProof F axioms) :
    ∃ π' : FourierPCRMLProof F axioms,
      π'.size ≤ π.size ∧ π'.deg ≤ π.deg ∧ π'.steps.length < π'.size ∧
      (∀ p ∈ fourierMLPcLines axioms π'.steps, p ≠ 0 ∧ (∀ U ∈ p.supp, x ∉ U) ∧
        ∃ r ∈ fourierMLPcLines axioms π.steps, ∀ U ∈ p.supp, ∃ S ∈ r.supp, U ⊆ S) ∧
      qSet π' ⊆ (qSet π).filter (x ∉ ·) := by
  have hcomp_build : ∀ (s : FourierMLPCStep F n) (pacc : List (FourierMLPoly F n))
      (laccOrig : List (List (Finset (Fin n) × F)))
      (accM : List (FourierMLPoly F n)) (lM : List (List (Finset (Fin n) × F)))
      (map0 map1 : List (Option Nat)) (b : Bool),
      laccOrig.length = pacc.length → lM.length = accM.length →
      map0.length = pacc.length → map1.length = pacc.length →
      (∀ c : Bool, ∀ k < pacc.length,
        match (if c then map1 else map0).getD k none with
        | none => splitComp c x (pacc.getD k 0) = 0
        | some pos => pos < accM.length ∧ accM.getD pos 0 = splitComp c x (pacc.getD k 0)) →
      splitComp b x (fourierMLPcEvalStep axioms pacc s) ≠ 0 →
      ∃ sb : FourierMLPCStep F n,
        fourierMLPcEvalStep axioms accM sb = splitComp b x (fourierMLPcEvalStep axioms pacc s) ∧
        ∀ t ∈ (pcrLazyLinesAux axioms accM [sb] lM).getD accM.length [],
          x ∉ t.1 ∧ ∃ c, ((if b then insert x t.1 else t.1), c) ∈
            (pcrLazyLinesAux axioms pacc [s] laccOrig).getD pacc.length [] := by
    intro s pacc laccOrig accM lM map0 map1 b hlO hlM _ _ hmaps hPbne
    let pnew := fourierMLPcEvalStep axioms pacc s
    let lnewO := (pcrLazyLinesAux axioms pacc [s] laccOrig).getD pacc.length []
    let Pb := splitComp b x pnew
    change Pb ≠ 0 at hPbne
    have hpne : pnew ≠ 0 := fun h0 => hPbne (by dsimp only [Pb]; rw [h0, splitComp_zero])
    have hax_mem := sqd_lazy_lines_mem_of_ne_zero pacc s laccOrig hlO.symm hpne
    cases s with
    | axiomStep j =>
        have hfx : pnew = splitComp false x pnew ∧ splitComp true x pnew = 0 := by
          by_cases hj : j < axioms.length
          · have hxfree : ∀ U ∈ pnew.supp, x ∉ U := by
              dsimp only [pnew, fourierMLPcEvalStep]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              exact hax _ (List.getElem_mem hj)
            exact ⟨(splitComp_of_x_free false x hxfree).symm,
              by simpa using splitComp_of_x_free true x hxfree⟩
          · have h0 : pnew = 0 := by
              dsimp only [pnew, fourierMLPcEvalStep]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                Option.getD_none]
            rw [h0, splitComp_zero, splitComp_zero]; exact ⟨rfl, rfl⟩
        cases b
        · have hev : fourierMLPcEvalStep axioms accM (.axiomStep j) = Pb := by
            dsimp only [Pb, fourierMLPcEvalStep]; rw [← hfx.1]; rfl
          refine ⟨.axiomStep j, hev, fun t ht => ?_⟩
          simp only [pcrLazyLinesAux, hev, hPbne, ↓reduceIte] at ht
          rw [List.getD_eq_getElem?_getD, ← hlM, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some] at ht
          obtain ⟨U, hU, rfl⟩ := List.mem_map.mp ht
          have hmem := (mem_supp_splitComp_iff false x pnew U).mp (Finset.mem_toList.mp hU)
          exact ⟨hmem.1, pnew.coeff U, hax_mem U hmem.2⟩
        · exact absurd hfx.2 hPbne
    | mulVar idx v =>
        have hidx : idx < pacc.length := by
          by_contra hge; apply hpne
          have h0 : pacc.getD idx 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
              Option.getD_none]
          dsimp only [pnew, fourierMLPcEvalStep]; rw [h0, mul_zero]
        by_cases hvx : v = x
        · subst hvx
          have hPeq : Pb = splitComp (!b) v (pacc.getD idx 0) := by
            dsimp only [Pb, pnew, fourierMLPcEvalStep]; simp [splitComp_mul_var]
          have hc := hmaps (!b) idx hidx
          cases ho : (if !b then map1 else map0).getD idx none with
          | none => rw [ho] at hc; exact absurd (hPeq.trans hc) hPbne
          | some pos =>
              rw [ho] at hc
              have hev : fourierMLPcEvalStep axioms accM (.lincomb 1 pos 0 pos) = Pb := by
                simp only [fourierMLPcEvalStep, one_smul, zero_smul, add_zero, hc.2, ← hPeq]
              refine ⟨.lincomb 1 pos 0 pos, hev, fun t ht => ?_⟩
              simp only [pcrLazyLinesAux, hev, hPbne, ↓reduceIte] at ht
              rw [List.getD_eq_getElem?_getD, ← hlM, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some] at ht
              have h1ne : (1 : F) ≠ 0 := one_ne_zero
              simp only [h1ne, ↓reduceIte, List.append_nil] at ht
              obtain ⟨U, hU, rfl⟩ := List.mem_map.mp ht
              rw [hc.2] at hU
              have hmem := (mem_supp_splitComp_iff (!b) v (pacc.getD idx 0) U).mp
                (Finset.mem_toList.mp hU)
              have hsd_eq : symmDiff {v} (if !b then insert v U else U) =
                  (if b then insert v U else U) := by
                cases b <;> ext i <;> by_cases hiv : i = v <;> simp [mem_symmDiff, hiv, hmem.1]
              have hin : (if b then insert v U else U) ∈ pnew.supp := by
                dsimp only [pnew, fourierMLPcEvalStep]
                rw [var, supp_mono_mul, ← hsd_eq]
                exact Finset.mem_image.mpr ⟨_, hmem.2, rfl⟩
              exact ⟨hmem.1, pnew.coeff _, hax_mem _ hin⟩
        · have hPeq : Pb = var v * splitComp b x (pacc.getD idx 0) := by
            dsimp only [Pb, pnew, fourierMLPcEvalStep]; simp [splitComp_mul_var, hvx]
          have hc := hmaps b idx hidx
          cases ho : (if b then map1 else map0).getD idx none with
          | none => rw [ho] at hc; exfalso; apply hPbne; rw [hPeq, hc, mul_zero]
          | some pos =>
              rw [ho] at hc
              have hev : fourierMLPcEvalStep axioms accM (.mulVar pos v) = Pb := by
                simp only [fourierMLPcEvalStep, hc.2, ← hPeq]
              refine ⟨.mulVar pos v, hev, fun t ht => ?_⟩
              simp only [pcrLazyLinesAux, hev, hPbne, ↓reduceIte] at ht
              rw [List.getD_eq_getElem?_getD, ← hlM, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some] at ht
              obtain ⟨U, hU, rfl⟩ := List.mem_map.mp ht
              have hmem := (mem_supp_splitComp_iff b x pnew U).mp (Finset.mem_toList.mp hU)
              exact ⟨hmem.1, pnew.coeff _, hax_mem _ hmem.2⟩
    | lincomb α idx₁ β idx₂ =>
        let p1 := pacc.getD idx₁ 0
        let p2 := pacc.getD idx₂ 0
        let mB := if b then map1 else map0
        let opt1 := if idx₁ < pacc.length then mB.getD idx₁ none else none
        let opt2 := if idx₂ < pacc.length then mB.getD idx₂ none else none
        let a1 := sqdLincombArg opt1 α
        let a2 := sqdLincombArg opt2 β
        have hside : ∀ (idx : Nat) (c : F) (opt : Option Nat),
            (if idx < pacc.length then mB.getD idx none else none) = opt →
            (accM.getD (sqdLincombArg opt c).2 0 = splitComp b x (pacc.getD idx 0) ∨
              (sqdLincombArg opt c).1 = 0) ∧
            (sqdLincombArg opt c).1 • accM.getD (sqdLincombArg opt c).2 0 =
              c • splitComp b x (pacc.getD idx 0) := fun idx c opt hopt => by
          by_cases hlt : idx < pacc.length
          · have hc := hmaps b idx hlt
            cases ho : mB.getD idx none with
            | none =>
                simp only [hlt, ↓reduceIte, ho] at hopt; subst hopt
                have hc' : splitComp b x (pacc.getD idx 0) = 0 := by
                  change match mB.getD idx none with | none => _ | some pos => _ at hc
                  rw [ho] at hc; exact hc
                exact ⟨Or.inr rfl, by dsimp only [sqdLincombArg]; rw [hc', smul_zero, zero_smul]⟩
            | some pos =>
                simp only [hlt, ↓reduceIte, ho] at hopt; subst hopt
                have hc' : pos < accM.length ∧ accM.getD pos 0 = splitComp b x (pacc.getD idx 0) := by
                  change match mB.getD idx none with | none => _ | some pos => _ at hc
                  rw [ho] at hc; exact hc
                exact ⟨Or.inl hc'.2, by dsimp only [sqdLincombArg]; rw [hc'.2]⟩
          · simp only [hlt, ↓reduceIte] at hopt; subst hopt
            have h0 : pacc.getD idx 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
                Option.getD_none]
            exact ⟨Or.inr rfl, by dsimp only [sqdLincombArg]; rw [h0, splitComp_zero, smul_zero, zero_smul]⟩
        have hs1 := hside idx₁ α opt1 rfl
        have hs2 := hside idx₂ β opt2 rfl
        have hev : fourierMLPcEvalStep axioms accM (.lincomb a1.1 a1.2 a2.1 a2.2) = Pb := by
          dsimp only [fourierMLPcEvalStep, Pb, pnew]
          rw [hs1.2, hs2.2, splitComp_add, splitComp_smul, splitComp_smul]
        refine ⟨.lincomb a1.1 a1.2 a2.1 a2.2, hev, fun t ht => ?_⟩
        simp only [pcrLazyLinesAux, hev, hPbne, ↓reduceIte] at ht
        rw [List.getD_eq_getElem?_getD, ← hlM, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some] at ht
        rcases List.mem_append.mp ht with hlt1 | hlt2
        · by_cases ha0 : a1.1 = 0
          · simp [ha0] at hlt1
          · simp only [ha0, ↓reduceIte] at hlt1
            obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hlt1
            have hacc_eq := hs1.1.resolve_right ha0
            have ha_orig : α ≠ 0 := fun h0 => ha0 (by
              dsimp only [a1]; cases opt1 <;> simp [sqdLincombArg, h0])
            rw [hacc_eq] at hU
            have hmem := (mem_supp_splitComp_iff b x p1 U).mp (Finset.mem_toList.mp hU)
            exact ⟨hmem.1, α * p1.coeff _, hax_mem.1 ha_orig _ hmem.2⟩
        · by_cases hb0 : a2.1 = 0
          · simp [hb0] at hlt2
          · simp only [hb0, ↓reduceIte] at hlt2
            obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hlt2
            have hacc_eq := hs2.1.resolve_right hb0
            have hb_orig : β ≠ 0 := fun h0 => hb0 (by
              dsimp only [a2]; cases opt2 <;> simp [sqdLincombArg, h0])
            rw [hacc_eq] at hU
            have hmem := (mem_supp_splitComp_iff b x p2 U).mp (Finset.mem_toList.mp hU)
            exact ⟨hmem.1, β * p2.coeff _, hax_mem.2 hb_orig _ hmem.2⟩
  have hstep_fn : ∀ (s : FourierMLPCStep F n) (pacc acc : List (FourierMLPoly F n))
      (laccOrig laccNew : List (List (Finset (Fin n) × F)))
      (map0 map1 : List (Option Nat)),
      laccOrig.length = pacc.length → laccNew.length = acc.length →
      map0.length = pacc.length → map1.length = pacc.length →
      (∀ c : Bool, ∀ k < pacc.length,
        match (if c then map1 else map0).getD k none with
        | none => splitComp c x (pacc.getD k 0) = 0
        | some pos => pos < acc.length ∧ acc.getD pos 0 = splitComp c x (pacc.getD k 0)) →
      (∀ q ∈ acc, q ≠ 0 ∧ ∀ U ∈ q.supp, x ∉ U) →
      (acc.map msize).sum ≤ (pacc.map msize).sum →
      (∀ l' ∈ laccNew, ∃ l ∈ laccOrig, ∃ b : Bool,
        ∀ t ∈ l', x ∉ t.1 ∧ ∃ c, ((if b then insert x t.1 else t.1), c) ∈ l) →
      ∃ (chunk : List (FourierMLPCStep F n)) (o0 o1 : Option Nat),
        let pnew := fourierMLPcEvalStep axioms pacc s
        let pacc' := pacc ++ [pnew]
        let laccOrig' := pcrLazyLinesAux axioms pacc [s] laccOrig
        let acc1 := fourierMLPcLinesAux axioms acc chunk
        let lNew1 := pcrLazyLinesAux axioms acc chunk laccNew
        (match o0 with
        | none => splitComp false x pnew = 0
        | some pos => pos < acc1.length ∧ acc1.getD pos 0 = splitComp false x pnew) ∧
        (match o1 with
        | none => splitComp true x pnew = 0
        | some pos => pos < acc1.length ∧ acc1.getD pos 0 = splitComp true x pnew) ∧
        lNew1.length = acc1.length ∧
        (∀ q ∈ acc1, q ≠ 0 ∧ ∀ U ∈ q.supp, x ∉ U) ∧
        (acc1.map msize).sum ≤ (pacc'.map msize).sum ∧
        (splitComp true x pnew = 0 → splitComp false x pnew ≠ 0 →
          ∃ s0, chunk = [s0] ∧ acc1 = acc ++ [splitComp false x pnew]) ∧
        (∀ p ∈ acc1, p ∈ acc ∨ p = splitComp false x pnew ∨ p = splitComp true x pnew) ∧
        (∀ l' ∈ lNew1, ∃ l ∈ laccOrig', ∃ b : Bool,
          ∀ t ∈ l', x ∉ t.1 ∧ ∃ c, ((if b then insert x t.1 else t.1), c) ∈ l) := by
    intro s pacc acc laccOrig laccNew map0 map1 hlO hlN hm0 hm1 hmaps hnz hms hlz
    let pnew := fourierMLPcEvalStep axioms pacc s
    let pacc' := pacc ++ [pnew]
    let laccOrig' := pcrLazyLinesAux axioms pacc [s] laccOrig
    let lnewO := laccOrig'.getD pacc.length []
    have hlnewO_mem : lnewO ∈ laccOrig' := by
      dsimp only [lnewO, laccOrig', pcrLazyLinesAux]
      rw [List.getD_eq_getElem?_getD, ← hlO, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      exact List.mem_append_right _ List.mem_cons_self
    have hstep1 : ∃ (c1 : List (FourierMLPCStep F n)) (o1 : Option Nat),
        let accM := fourierMLPcLinesAux axioms acc c1
        let lM := pcrLazyLinesAux axioms acc c1 laccNew
        (match o1 with
        | none => splitComp true x pnew = 0
        | some pos => pos < accM.length ∧ accM.getD pos 0 = splitComp true x pnew) ∧
        lM.length = accM.length ∧
        (∀ q ∈ accM, q ≠ 0 ∧ ∀ U ∈ q.supp, x ∉ U) ∧
        (accM.map msize).sum = (acc.map msize).sum + (splitComp true x pnew).msize ∧
        (splitComp true x pnew = 0 → c1 = []) ∧
        (∀ p ∈ accM, p ∈ acc ∨ p = splitComp true x pnew) ∧
        (∀ l' ∈ lM, ∃ l ∈ laccOrig', ∃ b : Bool,
          ∀ t ∈ l', x ∉ t.1 ∧ ∃ c, ((if b then insert x t.1 else t.1), c) ∈ l) := by
      by_cases h1z : splitComp true x pnew = 0
      · refine ⟨[], none, h1z, hlN, hnz, by simp [h1z, msize_zero, fourierMLPcLinesAux],
          fun _ => rfl, fun _ h => Or.inl h, fun l' hl' => ?_⟩
        obtain ⟨l, hl, b, ht⟩ := hlz l' hl'
        exact ⟨l, by dsimp only [laccOrig', pcrLazyLinesAux]; exact List.mem_append_left _ hl, b, ht⟩
      · obtain ⟨s1, hs1_eq, hs1_lz⟩ := hcomp_build s pacc laccOrig acc laccNew map0 map1 true
          hlO hlN hm0 hm1 hmaps h1z
        have haccM : fourierMLPcLinesAux axioms acc [s1] = acc ++ [splitComp true x pnew] := by
          simp [fourierMLPcLinesAux, hs1_eq, pnew]
        refine ⟨[s1], some acc.length, ?_, ?_, ?_, ?_, fun h => absurd h h1z, ?_, fun l' hl' => ?_⟩
        · rw [haccM]; simp
        · simp [haccM, pcrLazyLinesAux, hlN]
        · intro q hq; rw [haccM, List.mem_append, List.mem_singleton] at hq
          rcases hq with h0 | rfl; exact hnz q h0; exact ⟨h1z, splitComp_x_free true x pnew⟩
        · rw [haccM, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        · intro p hp; rw [haccM, List.mem_append, List.mem_singleton] at hp; exact hp
        · dsimp only [pcrLazyLinesAux] at hl'
          rcases List.mem_append.mp hl' with hprev | hlast
          · obtain ⟨l, hl, b, ht⟩ := hlz l' hprev
            exact ⟨l, by dsimp only [laccOrig', pcrLazyLinesAux]; exact List.mem_append_left _ hl,
              b, ht⟩
          · rw [List.mem_singleton.mp hlast]
            exact ⟨lnewO, hlnewO_mem, true, by
              dsimp only [pcrLazyLinesAux] at hs1_lz
              rw [List.getD_eq_getElem?_getD, ← hlN, List.getElem?_append_right le_rfl,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hs1_lz
              exact hs1_lz⟩
    obtain ⟨c1, o1, ho1, hlM, hnzM, hmsM, hc1z, hmemM, hlzM⟩ := hstep1
    let accM := fourierMLPcLinesAux axioms acc c1
    let lM := pcrLazyLinesAux axioms acc c1 laccNew
    have hmapsM : ∀ c : Bool, ∀ k < pacc.length,
        match (if c then map1 else map0).getD k none with
        | none => splitComp c x (pacc.getD k 0) = 0
        | some pos => pos < accM.length ∧ accM.getD pos 0 = splitComp c x (pacc.getD k 0) := by
      intro c k hk
      have hc := hmaps c k hk
      cases ho : (if c then map1 else map0).getD k none with
      | none => rw [ho] at hc; exact hc
      | some pos =>
          rw [ho] at hc
          refine ⟨lt_of_lt_of_le hc.1 (sqd_mlLinesAux_length_ge axioms acc c1), ?_⟩
          rw [sqd_mlLinesAux_getD_lt axioms acc c1 pos hc.1, hc.2]
    by_cases h0z : splitComp false x pnew = 0
    · refine ⟨c1, none, o1, h0z, ho1, hlM, hnzM, ?_, fun _ h0 => absurd h0z h0,
        fun p hp => (hmemM p hp).imp id Or.inr, hlzM⟩
      have hsum := msize_splitZero_add_splitOne x pnew
      have hms1_eq : (splitComp true x pnew).msize = pnew.msize := by
        change (splitOne x pnew).msize = pnew.msize
        have h0' : (splitZero x pnew).msize = 0 := by
          change (splitComp false x pnew).msize = 0; rw [h0z, msize_zero]
        omega
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      change (accM.map msize).sum ≤ (pacc.map msize).sum + pnew.msize
      dsimp only [pnew] at hsum hms1_eq ⊢
      rw [hmsM, hms1_eq]; omega
    · obtain ⟨s0, hs0_eq, hs0_lz⟩ := hcomp_build s pacc laccOrig accM lM map0 map1 false
        hlO hlM hm0 hm1 hmapsM h0z
      have hacc1 : fourierMLPcLinesAux axioms acc (c1 ++ [s0]) =
          accM ++ [splitComp false x pnew] := by
        rw [sqd_mlLinesAux_append]; simp [accM, fourierMLPcLinesAux, hs0_eq, pnew]
      have hlNew1 : pcrLazyLinesAux axioms acc (c1 ++ [s0]) laccNew =
          pcrLazyLinesAux axioms accM [s0] lM := by rw [sqd_pcrLazyLinesAux_append]
      refine ⟨c1 ++ [s0], some accM.length, o1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hacc1]; simp [pnew]
      · cases o1 with
        | none => exact ho1
        | some pos =>
            refine ⟨by rw [hacc1, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt ho1.1, ?_⟩
            rw [hacc1, List.getD_eq_getElem?_getD, List.getElem?_append_left ho1.1,
              ← List.getD_eq_getElem?_getD, ho1.2]
      · rw [hlNew1, hacc1]
        dsimp only [pcrLazyLinesAux]
        split_ifs with hz
        · exfalso; apply h0z; rw [← hz, hs0_eq]
        · rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton, hlM]
      · intro q hq; rw [hacc1, List.mem_append, List.mem_singleton] at hq
        rcases hq with h0 | rfl; exact hnzM q h0; exact ⟨h0z, splitComp_x_free false x pnew⟩
      · rw [hacc1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hmsM]
        have hsum := msize_splitZero_add_splitOne x pnew
        change (acc.map msize).sum + (splitOne x pnew).msize + (splitZero x pnew).msize ≤ _
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        dsimp only [pnew] at hsum ⊢; omega
      · intro h1z _; have h1 := hc1z h1z
        have hc1s : c1 ++ [s0] = [s0] := by rw [h1, List.nil_append]
        have haccM0 : accM = acc := by dsimp only [accM]; rw [h1]; rfl
        refine ⟨s0, hc1s, ?_⟩
        rw [hacc1, haccM0]
      · intro p hp; rw [hacc1, List.mem_append, List.mem_singleton] at hp
        rcases hp with hM | rfl
        · exact (hmemM p hM).imp id Or.inr
        · exact Or.inr (Or.inl rfl)
      · intro l' hl'; rw [hlNew1] at hl'
        dsimp only [pcrLazyLinesAux] at hl'
        rcases List.mem_append.mp hl' with hprev | hlast
        · exact hlzM l' hprev
        · rw [List.mem_singleton.mp hlast]
          exact ⟨lnewO, hlnewO_mem, false, by
            dsimp only [pcrLazyLinesAux] at hs0_lz
            rw [List.getD_eq_getElem?_getD, ← hlM, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hs0_lz
            exact hs0_lz⟩
  have hsim : ∀ (ss : List (FourierMLPCStep F n)) (pacc acc : List (FourierMLPoly F n))
      (laccOrig laccNew : List (List (Finset (Fin n) × F))) (map0 map1 : List (Option Nat)),
      laccOrig.length = pacc.length → laccNew.length = acc.length →
      map0.length = pacc.length → map1.length = pacc.length →
      (∀ c : Bool, ∀ k < pacc.length,
        match (if c then map1 else map0).getD k none with
        | none => splitComp c x (pacc.getD k 0) = 0
        | some pos => pos < acc.length ∧ acc.getD pos 0 = splitComp c x (pacc.getD k 0)) →
      (∀ q ∈ acc, q ≠ 0 ∧ ∀ U ∈ q.supp, x ∉ U) →
      (acc.map msize).sum ≤ (pacc.map msize).sum →
      (∀ l' ∈ laccNew, ∃ l ∈ laccOrig, ∃ b : Bool,
        ∀ t ∈ l', x ∉ t.1 ∧ ∃ c, ((if b then insert x t.1 else t.1), c) ∈ l) →
      ∃ outSteps : List (FourierMLPCStep F n),
        let pOut := fourierMLPcLinesAux axioms pacc ss
        let lOrigOut := pcrLazyLinesAux axioms pacc ss laccOrig
        let accOut := fourierMLPcLinesAux axioms acc outSteps
        let lNewOut := pcrLazyLinesAux axioms acc outSteps laccNew
        ∃ (out0 out1 : List (Option Nat)),
          lOrigOut.length = pOut.length ∧ lNewOut.length = accOut.length ∧
          out0.length = pOut.length ∧ out1.length = pOut.length ∧
          (∀ c : Bool, ∀ k < pOut.length,
            match (if c then out1 else out0).getD k none with
            | none => splitComp c x (pOut.getD k 0) = 0
            | some pos => pos < accOut.length ∧ accOut.getD pos 0 = splitComp c x (pOut.getD k 0)) ∧
          (∀ q ∈ accOut, q ≠ 0 ∧ ∀ U ∈ q.supp, x ∉ U) ∧
          (accOut.map msize).sum ≤ (pOut.map msize).sum ∧
          (∀ p ∈ accOut, p ∈ acc ∨ ∃ r ∈ pOut, p = splitComp false x r ∨ p = splitComp true x r) ∧
          (∀ l' ∈ lNewOut, ∃ l ∈ lOrigOut, ∃ b : Bool,
            ∀ t ∈ l', x ∉ t.1 ∧ ∃ c, ((if b then insert x t.1 else t.1), c) ∈ l) := by
    intro ss
    induction ss with
    | nil =>
        intro pacc acc laccOrig laccNew map0 map1 hlO hlN hm0 hm1 hmaps hnz hms hlz
        exact ⟨[], map0, map1, hlO, hlN, hm0, hm1, hmaps, hnz, hms, fun _ h => Or.inl h, hlz⟩
    | cons s rest ih =>
        intro pacc acc laccOrig laccNew map0 map1 hlO hlN hm0 hm1 hmaps hnz hms hlz
        obtain ⟨chunk, o0, o1, ho0, ho1, hlN1, hnz1, hms1, _, hmem1, hlz1⟩ :=
          hstep_fn s pacc acc laccOrig laccNew map0 map1 hlO hlN hm0 hm1 hmaps hnz hms hlz
        let pnew := fourierMLPcEvalStep axioms pacc s
        let pacc' := pacc ++ [pnew]
        let laccOrig' := pcrLazyLinesAux axioms pacc [s] laccOrig
        let acc1 := fourierMLPcLinesAux axioms acc chunk
        let lNew1 := pcrLazyLinesAux axioms acc chunk laccNew
        let map0' := map0 ++ [o0]
        let map1' := map1 ++ [o1]
        have hlO' : laccOrig'.length = pacc'.length := by
          dsimp only [laccOrig', pacc', pcrLazyLinesAux]; simp [hlO]
        have hm0' : map0'.length = pacc'.length := by simp [map0', pacc', hm0]
        have hm1' : map1'.length = pacc'.length := by simp [map1', pacc', hm1]
        have hlen_acc := sqd_mlLinesAux_length_ge axioms acc chunk
        have hmaps' : ∀ c : Bool, ∀ k < pacc'.length,
            match (if c then map1' else map0').getD k none with
            | none => splitComp c x (pacc'.getD k 0) = 0
            | some pos => pos < acc1.length ∧ acc1.getD pos 0 = splitComp c x (pacc'.getD k 0) := by
          intro c k hk
          dsimp only [map0', map1', pacc'] at hk ⊢
          rw [List.length_append, List.length_singleton] at hk
          by_cases hk0 : k < pacc.length
          · have hpk := hmaps c k hk0
            have hget_c : (if c then map1 ++ [o1] else map0 ++ [o0]).getD k none =
                (if c then map1 else map0).getD k none := by
              cases c
              · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (hm0 ▸ hk0)]
              · simp only [↓reduceIte, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (hm1 ▸ hk0)]
            have hp_get : (pacc ++ [pnew]).getD k 0 = pacc.getD k 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk0, ← List.getD_eq_getElem?_getD]
            rw [hget_c, hp_get]
            cases ho : (if c then map1 else map0).getD k none with
            | none => rw [ho] at hpk; exact hpk
            | some pos =>
                rw [ho] at hpk
                refine ⟨lt_of_lt_of_le hpk.1 hlen_acc, ?_⟩
                rw [sqd_mlLinesAux_getD_lt axioms acc chunk pos hpk.1, hpk.2]
          · have heq : k = pacc.length := by omega
            subst heq
            have hp_get : (pacc ++ [pnew]).getD pacc.length 0 = pnew := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hp_get]
            cases c
            · have hg0 : (if false then map1 ++ [o1] else map0 ++ [o0]).getD pacc.length none = o0 := by
                simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_of_eq hm0), hm0, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              rw [hg0]; exact ho0
            · have hg1 : (if true then map1 ++ [o1] else map0 ++ [o0]).getD pacc.length none = o1 := by
                simp only [↓reduceIte, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_of_eq hm1), hm1, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              rw [hg1]; exact ho1
        obtain ⟨restSteps, out0, out1, hoO, hoN, hm0o, hm1o, hmapO, hnzO, hmsO, hmemO, hlzO⟩ :=
          ih pacc' acc1 laccOrig' lNew1 map0' map1' hlO' hlN1 hm0' hm1' hmaps' hnz1 hms1 hlz1
        refine ⟨chunk ++ restSteps, out0, out1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change (pcrLazyLinesAux axioms pacc ([s] ++ rest) laccOrig).length =
            (fourierMLPcLinesAux axioms pacc' rest).length
          rw [sqd_pcrLazyLinesAux_append]; exact hoO
        · rw [sqd_pcrLazyLinesAux_append, sqd_mlLinesAux_append]; exact hoN
        · simpa [pacc', fourierMLPcLinesAux] using hm0o
        · simpa [pacc', fourierMLPcLinesAux] using hm1o
        · rw [sqd_mlLinesAux_append]; simpa [pacc', fourierMLPcLinesAux, acc1] using hmapO
        · rw [sqd_mlLinesAux_append]; exact hnzO
        · rw [sqd_mlLinesAux_append]; simpa [pacc', fourierMLPcLinesAux] using hmsO
        · rw [sqd_mlLinesAux_append]
          intro p hp
          rcases hmemO p hp with h1 | ⟨r, hr, hsp⟩
          · rcases hmem1 p h1 with ha | rfl | rfl
            · exact Or.inl ha
            · exact Or.inr ⟨pnew, sqd_mlLinesAux_prefix_mem axioms pacc' rest pnew
                (List.mem_append_right _ List.mem_cons_self), Or.inl rfl⟩
            · exact Or.inr ⟨pnew, sqd_mlLinesAux_prefix_mem axioms pacc' rest pnew
                (List.mem_append_right _ List.mem_cons_self), Or.inr rfl⟩
          · exact Or.inr ⟨r, hr, hsp⟩
        · rw [sqd_pcrLazyLinesAux_append]
          change ∀ l' ∈ pcrLazyLinesAux axioms acc1 restSteps lNew1,
            ∃ l ∈ pcrLazyLinesAux axioms pacc ([s] ++ rest) laccOrig, _
          rw [sqd_pcrLazyLinesAux_append]; exact hlzO
  rcases List.eq_nil_or_concat π.steps with hnil | ⟨initSteps, lastStep, hsteps⟩
  · exfalso; have h1 := π.last_one
    rw [hnil] at h1; simp [fourierMLPcLines, fourierMLPcLinesAux] at h1
  · rw [List.concat_eq_append] at hsteps
    obtain ⟨initOut, out0, out1, hoO0, hoN0, hm00, hm10, hmaps0, hnz0, hms0, hmem0, hlz0⟩ :=
      hsim initSteps [] [] [] [] [] [] rfl rfl rfl rfl (fun _ _ h => by simp at h)
        (fun _ h => by cases h) (by simp) (fun _ h => by cases h)
    let pInit := fourierMLPcLinesAux axioms [] initSteps
    let lOrigInit := pcrLazyLinesAux axioms [] initSteps []
    let accInit := fourierMLPcLinesAux axioms [] initOut
    let lNewInit := pcrLazyLinesAux axioms [] initOut []
    obtain ⟨lastChunk, _, _, _, _, _, hnzF, hmsF, hsp1F, hmemF, hlzF⟩ :=
      hstep_fn lastStep pInit accInit lOrigInit lNewInit out0 out1 hoO0 hoN0 hm00 hm10
        hmaps0 hnz0 hms0 hlz0
    have hp_last_eq : fourierMLPcEvalStep axioms pInit lastStep = 1 := by
      have htot : fourierMLPcLines axioms π.steps =
          pInit ++ [fourierMLPcEvalStep axioms pInit lastStep] := by
        dsimp only [fourierMLPcLines, pInit]
        rw [hsteps, sqd_mlLinesAux_append]; rfl
      have hl1 := π.last_one; rw [htot, List.getLast?_concat] at hl1
      exact Option.some.inj hl1
    have hs1_z : splitComp true x (fourierMLPcEvalStep axioms pInit lastStep) = 0 := by
      rw [hp_last_eq, splitComp_one]; simp
    have hs0_nz : splitComp false x (fourierMLPcEvalStep axioms pInit lastStep) ≠ 0 := by
      rw [hp_last_eq, splitComp_one]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact fun h => one_ne_zero (congrArg (fun q : FourierMLPoly F n => q.coeff ∅) h)
    obtain ⟨sLast, _, haccFin⟩ := hsp1F hs1_z hs0_nz
    let finSteps := initOut ++ lastChunk
    have hfinLines : fourierMLPcLines axioms finSteps = accInit ++ [1] := by
      dsimp only [fourierMLPcLines, finSteps, accInit]
      rw [sqd_mlLinesAux_append, haccFin, hp_last_eq, splitComp_one]
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    have hlast_one : (fourierMLPcLines axioms finSteps).getLast? = some 1 := by
      rw [hfinLines, List.getLast?_concat]
    let π' : FourierPCRMLProof F axioms := ⟨finSteps, hlast_one⟩
    have htot_eq : fourierMLPcLines axioms π.steps =
        pInit ++ [fourierMLPcEvalStep axioms pInit lastStep] := by
      dsimp only [fourierMLPcLines, pInit]
      rw [hsteps, sqd_mlLinesAux_append]; rfl
    have hcomp : ∀ p ∈ fourierMLPcLines axioms π'.steps,
        ∃ r ∈ fourierMLPcLines axioms π.steps,
          p = splitComp false x r ∨ p = splitComp true x r := by
      intro p hp
      have hp' : p ∈ fourierMLPcLinesAux axioms accInit lastChunk := by
        simpa [π', fourierMLPcLines, finSteps, accInit, sqd_mlLinesAux_append] using hp
      rcases hmemF p hp' with hinit | rfl | rfl
      · rcases hmem0 p hinit with h0 | ⟨r, hr, hsp⟩
        · cases h0
        · exact ⟨r, htot_eq ▸ List.mem_append_left _ hr, hsp⟩
      · exact ⟨_, htot_eq ▸ List.mem_append_right _ List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨_, htot_eq ▸ List.mem_append_right _ List.mem_cons_self, Or.inr rfl⟩
    refine ⟨π', ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [FourierPCRMLProof.size, π']
      have hms_fin : (fourierMLPcLines axioms finSteps).map msize =
          ((fourierMLPcLinesAux axioms accInit lastChunk).map msize) := by
        dsimp only [fourierMLPcLines, finSteps, accInit]; rw [sqd_mlLinesAux_append]
      rw [hms_fin, htot_eq]
      change ((fourierMLPcLinesAux axioms accInit lastChunk).map msize).sum + 1 ≤
        ((pInit ++ [fourierMLPcEvalStep axioms pInit lastStep]).map msize).sum + 1
      omega
    · dsimp only [FourierPCRMLProof.deg, π']
      rw [sqd_foldl_max_le_iff]
      intro p hp
      have horig_deg : ∀ r ∈ fourierMLPcLines axioms π.steps, r.deg ≤ π.deg := fun r hr =>
        (sqd_foldl_max_le_iff (fourierMLPcLines axioms π.steps) FourierMLPoly.deg π.deg).mp
          le_rfl r hr
      obtain ⟨r, hr, rfl | rfl⟩ := hcomp p hp <;>
        exact le_trans (deg_splitComp_le _ x r) (horig_deg r hr)
    · have hlen_steps : finSteps.length = (fourierMLPcLines axioms finSteps).length := by
        dsimp only [fourierMLPcLines]; rw [sqd_mlLinesAux_length, List.length_nil, Nat.zero_add]
      have hnz_fin : ∀ q ∈ fourierMLPcLines axioms finSteps, q ≠ 0 := by
        intro q hq
        have hq' : q ∈ fourierMLPcLinesAux axioms accInit lastChunk := by
          simpa [fourierMLPcLines, finSteps, accInit, sqd_mlLinesAux_append] using hq
        exact (hnzF q hq').1
      have hsum_ge := sqd_length_le_sum_msize (fourierMLPcLines axioms finSteps) hnz_fin
      dsimp only [FourierPCRMLProof.size, π']
      rw [← hlen_steps] at hsum_ge; omega
    · intro p hp
      have hp' : p ∈ fourierMLPcLinesAux axioms accInit lastChunk := by
        simpa [π', fourierMLPcLines, finSteps, accInit, sqd_mlLinesAux_append] using hp
      have h1 := hnzF p hp'
      refine ⟨h1.1, h1.2, ?_⟩
      obtain ⟨r, hr, rfl | rfl⟩ := hcomp p hp
      · exact ⟨r, hr, fun U hU =>
          ⟨U, ((mem_supp_splitComp_iff false x r U).mp hU).2, le_rfl⟩⟩
      · exact ⟨r, hr, fun U hU =>
          ⟨insert x U, ((mem_supp_splitComp_iff true x r U).mp hU).2, Finset.subset_insert x U⟩⟩
    · intro U hU
      rw [Finset.mem_filter]
      obtain ⟨cU, hcU⟩ := exists_mem_pcrQuadRep_of_mem_qSet hU
      obtain ⟨l', hl', t₁, ht₁, t₂, ht₂, hUeq⟩ := sqd_quadRepTerms_lazy_pairs π' hcU
      dsimp only at hUeq
      have hl'_in : l' ∈ pcrLazyLinesAux axioms accInit lastChunk lNewInit := by
        dsimp only [π', finSteps, accInit, lNewInit] at hl'
        rwa [← sqd_pcrLazyLinesAux_append]
      obtain ⟨l, hl, b, htl⟩ := hlzF l' hl'_in
      have hl_orig : l ∈ pcrLazyLinesAux axioms [] π.steps [] := by
        dsimp only [lOrigInit, pInit] at hl; rwa [hsteps, sqd_pcrLazyLinesAux_append]
      obtain ⟨hx1, c₁, hS₁⟩ := htl t₁ ht₁
      obtain ⟨hx2, c₂, hS₂⟩ := htl t₂ ht₂
      refine ⟨?_, ?_⟩
      · cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hS₁ hS₂
          have hmem_orig : (symmDiff t₁.1 t₂.1, c₁ * c₂) ∈ pcrQuadRepTerms π :=
            List.mem_flatMap.mpr ⟨l, hl_orig, List.mem_flatMap.mpr
              ⟨(t₁.1, c₁), hS₁, List.mem_map.mpr ⟨(t₂.1, c₂), hS₂, rfl⟩⟩⟩
          simpa [hUeq] using mem_qSet_of_mem_pcrQuadRep hmem_orig
        · simp only [↓reduceIte] at hS₁ hS₂
          have hsd_eq : symmDiff (insert x t₁.1) (insert x t₂.1) = symmDiff t₁.1 t₂.1 := by
            ext i; by_cases hix : i = x
            · subst hix; simp [mem_symmDiff, hx1, hx2]
            · simp [mem_symmDiff, hix]
          have hmem_orig : (symmDiff (insert x t₁.1) (insert x t₂.1), c₁ * c₂) ∈
              pcrQuadRepTerms π :=
            List.mem_flatMap.mpr ⟨l, hl_orig, List.mem_flatMap.mpr
              ⟨(insert x t₁.1, c₁), hS₁, List.mem_map.mpr ⟨(insert x t₂.1, c₂), hS₂, rfl⟩⟩⟩
          simpa [hUeq, ← hsd_eq] using mem_qSet_of_mem_pcrQuadRep hmem_orig
      · rw [hUeq]; intro hxU
        rcases mem_symmDiff.mp hxU with ⟨hx', _⟩ | ⟨hx', _⟩
        · exact hx1 hx'
        · exact hx2 hx'

/-- Iterated Sokolov `Split` over a list `xs : List (Fin n)` of variables absent from `axioms`,
eliminating all `xs`-variables from both proof lines and `qSet` while preserving `size`, `deg`,
and `steps.length < size`. -/
theorem splitProofListML {F : Type} [Field F] {n : Nat} (xs : List (Fin n))
    {axioms : List (FourierMLPoly F n)}
    (hax : ∀ a ∈ axioms, ∀ x ∈ xs, ∀ U ∈ a.supp, x ∉ U)
    (π : FourierPCRMLProof F axioms) :
    ∃ π' : FourierPCRMLProof F axioms,
      π'.size ≤ π.size ∧ π'.deg ≤ π.deg ∧ π'.steps.length < π'.size ∧
      (∀ p ∈ fourierMLPcLines axioms π'.steps, p ≠ 0 ∧ (∀ x ∈ xs, ∀ U ∈ p.supp, x ∉ U) ∧
        ∃ r ∈ fourierMLPcLines axioms π.steps, ∀ U ∈ p.supp, ∃ S ∈ r.supp, U ⊆ S) ∧
      qSet π' ⊆ (qSet π).filter (fun T => ∀ x ∈ xs, x ∉ T) := by
  induction xs generalizing π with
  | nil =>
      obtain ⟨π', hsz, hdeg, hlen, hlines, hq⟩ := substProofML (F := F) (n := n) (m := n)
        FourierSubstTarget.var (fun _ => trivial) π
      have hodd : ∀ S : Finset (Fin n), oddVars (FourierSubstTarget.var (F := F)) S = S := fun S => by
        ext w; simp only [oddVars, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfilt : S.filter (fun i =>
            (FourierSubstTarget.var i : FourierSubstTarget F n) = .var w) =
            if w ∈ S then {w} else ∅ := by
          ext i; by_cases hw : w ∈ S <;> by_cases hi : i = w <;> simp [hw, hi]
        rw [hfilt]; split_ifs with hw <;> simp [hw]
      have hid : fourierSubstAlg (FourierSubstTarget.var (F := F)) (fun _ => trivial) =
          AlgHom.id F (FourierMLPoly F n) := by
        ext p U
        change (∑ S : Finset (Fin n), (p.coeff S * constProd FourierSubstTarget.var S) •
          (mono (oddVars FourierSubstTarget.var S) : FourierMLPoly F n)).coeff U = p.coeff U
        have h1 : ∀ S : Finset (Fin n), constProd (FourierSubstTarget.var (F := F)) S = 1 :=
          fun S => by dsimp only [constProd]; simp
        have hsum_coeff : (∑ S : Finset (Fin n), (p.coeff S * 1) •
            (mono S : FourierMLPoly F n)).coeff U = p.coeff U := by
          have hp := congrArg (fun q : FourierMLPoly F n => q.coeff U) (as_sum p).symm
          simpa [mul_one] using hp
        simpa [hodd, h1] using hsum_coeff
      have hax_eq : axioms.map (fourierSubstAlg (FourierSubstTarget.var (F := F)) (fun _ => trivial)) =
          axioms := by rw [hid]; simp
      have hlast'' : (fourierMLPcLines axioms π'.steps).getLast? = some 1 := by
        have hL : fourierMLPcLines axioms π'.steps =
            fourierMLPcLines (axioms.map (fourierSubstAlg (FourierSubstTarget.var (F := F))
              (fun _ => trivial))) π'.steps := by
          simp [fourierMLPcLines, hax_eq]
        rw [hL]; exact π'.last_one
      let π'' : FourierPCRMLProof F axioms := ⟨π'.steps, hlast''⟩
      have hsz'' : π''.size = π'.size := by simp [π'', FourierPCRMLProof.size, hax_eq]
      have hdeg'' : π''.deg = π'.deg := by simp [π'', FourierPCRMLProof.deg, hax_eq]
      have hlines'' : fourierMLPcLines axioms π''.steps =
          fourierMLPcLines (axioms.map (fourierSubstAlg (FourierSubstTarget.var (F := F))
            (fun _ => trivial))) π'.steps := by
        simp [π'', fourierMLPcLines, hax_eq]
      have hq'' : qSet π'' = qSet π' := by
        simp only [qSet, pcrQuadRepTerms]
        congr 1; simp [π'', hax_eq]
      refine ⟨π'', hsz''.trans_le hsz, hdeg''.trans_le hdeg, hsz'' ▸ hlen,
        fun p hp => ?_, fun T hT => ?_⟩
      · rw [hlines''] at hp
        obtain ⟨hne, r, hr, heq⟩ := hlines p hp
        rw [hid, AlgHom.id_apply] at heq
        exact ⟨hne, fun _ hx => absurd hx (by simp), r, hr, fun U hU => ⟨U, heq ▸ hU, le_rfl⟩⟩
      · rw [hq''] at hT
        obtain ⟨S, hS, hSU⟩ := Finset.mem_image.mp (hq hT)
        rw [hodd] at hSU; subst hSU
        exact Finset.mem_filter.mpr ⟨hS, fun _ hx => absurd hx (by simp)⟩
  | cons x rest ih =>
      obtain ⟨pi1, hsz1, hdeg1, _, hlines1, hq1⟩ :=
        splitProofML x (fun a ha U hU => hax a ha x List.mem_cons_self U hU) π
      obtain ⟨pi2, hsz2, hdeg2, hlen2, hlines2, hq2⟩ :=
        ih (fun a ha y hy U hU => hax a ha y (List.mem_cons_of_mem _ hy) U hU) pi1
      refine ⟨pi2, le_trans hsz2 hsz1, le_trans hdeg2 hdeg1, hlen2, fun p hp => ?_, fun T hT => ?_⟩
      · obtain ⟨hne2, hfree2, r₁, hr₁, hsub2⟩ := hlines2 p hp
        obtain ⟨_, hfree1, r₀, hr₀, hsub1⟩ := hlines1 r₁ hr₁
        refine ⟨hne2, fun y hy U hU => ?_, r₀, hr₀, fun U hU => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hrest
          · obtain ⟨S₁, hS₁, hUS₁⟩ := hsub2 U hU
            intro hxU; exact hfree1 S₁ hS₁ (hUS₁ hxU)
          · exact hfree2 y hrest U hU
        · obtain ⟨S₁, hS₁, hUS₁⟩ := hsub2 U hU
          obtain ⟨S₀, hS₀, hS₁₀⟩ := hsub1 S₁ hS₁
          exact ⟨S₀, hS₀, le_trans hUS₁ hS₁₀⟩
      · have hT2 := Finset.mem_filter.mp (hq2 hT)
        have hT1 := Finset.mem_filter.mp (hq1 hT2.1)
        rw [Finset.mem_filter]
        refine ⟨hT1.1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hrest
        · exact hT1.2
        · exact hT2.2 y hrest

/-- Apply Sokolov `Split` across `xs : List (Fin n)` directly to a `FourierPCProof` over any CNF,
compiling once to `FourierPCRMLProof` and removing all `xs`-variables from `qSet` and lines. -/
theorem fourierPC_splitML {F : Type} [Field F] {n : Nat} {cnf : CNF n} (xs : List (Fin n))
    (hax : ∀ c ∈ cnf, ∀ x ∈ xs, ∀ U ∈ (mlClause F c).supp, x ∉ U)
    (π : FourierPCProof F (cnf.map (fourierClausePoly F))) :
    ∃ π' : FourierPCRMLProof F (cnf.map (mlClause F)),
      π'.size ≤ π.size ∧ π'.deg ≤ π.deg ∧ π'.steps.length < π'.size ∧
      (∀ p ∈ fourierMLPcLines (cnf.map (mlClause F)) π'.steps,
        p ≠ 0 ∧ ∀ x ∈ xs, ∀ U ∈ p.supp, x ∉ U) ∧
      ∀ T ∈ qSet π', ∀ x ∈ xs, x ∉ T := by
  obtain ⟨π₀, hsz0, hdeg0⟩ := fourierPC_cnf_to_fourierPCRML π
  have hax' : ∀ a ∈ cnf.map (mlClause F), ∀ x ∈ xs, ∀ U ∈ a.supp, x ∉ U := by
    intro a ha; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha; exact hax c hc
  obtain ⟨π', hsz', hdeg', hlen', hlines', hq'⟩ := splitProofListML xs hax' π₀
  exact ⟨π', le_trans hsz' hsz0, le_trans hdeg' hdeg0, hlen',
    fun p hp => ⟨(hlines' p hp).1, (hlines' p hp).2.1⟩,
    fun T hT => (Finset.mem_filter.mp (hq' hT)).2⟩

end SubstAndSplit

/-! ## Section 3: Generalized Monotone Subadditive Weighted Appendix A `Lemma 13` -/

section WeightedLemma13

/-- Generalized polynomial weight `polyWeight w p := sup_{S ∈ supp p} w S`. -/
noncomputable def polyWeight {F : Type} [CommRing F] {n : Nat}
    (w : Finset (Fin n) → Nat) (p : FourierMLPoly F n) : Nat :=
  p.supp.sup w

/-- Generalized quadratic weight `pcrQWeight w π := max_{t ∈ pcrQuadRepTerms π} w t.1`. -/
noncomputable def pcrQWeight {F : Type} [CommRing F] {n : Nat}
    (w : Finset (Fin n) → Nat) {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) : Nat :=
  (pcrQuadRepTerms π).foldl (fun acc t => max acc (w t.1)) 0

/-- Equivalence `pcrQWeight w π ≤ B ↔ ∀ S ∈ qSet π, w S ≤ B`. -/
theorem pcrQWeight_le_iff {F : Type} [CommRing F] {n : Nat}
    (w : Finset (Fin n) → Nat) {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) (B : Nat) :
    pcrQWeight w π ≤ B ↔ ∀ S ∈ qSet π, w S ≤ B := by
  dsimp only [pcrQWeight]
  suffices h : ∀ (xs : List (Finset (Fin n) × F)) (init : Nat),
      xs.foldl (fun acc t => max acc (w t.1)) init ≤ B ↔
        init ≤ B ∧ ∀ t ∈ xs, w t.1 ≤ B by
    have h0 := h (pcrQuadRepTerms π) 0
    simp only [Nat.zero_le, true_and] at h0
    rw [h0]
    constructor
    · intro hAll S hS; obtain ⟨c, hc⟩ := exists_mem_pcrQuadRep_of_mem_qSet hS; exact hAll (S, c) hc
    · intro hAll t ht; exact hAll t.1 (mem_qSet_of_mem_pcrQuadRep ht)
  intro xs
  induction xs with
  | nil => intro init; simp
  | cons y ys ih =>
      intro init; simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih (max init (w y.1)), Nat.max_le]; tauto

private theorem sqd_size_add_mul_le (n s : Nat) : s + n * s ≤ (2 * n + 3) * s := by nlinarith

private theorem sqd_size_mul_le (n s : Nat) : n * s ≤ (2 * n + 3) * s := by nlinarith

private theorem sqd_size_two_mul_add_le (n s : Nat) :
    n * s + s + n * s ≤ (2 * n + 3) * s := by nlinarith

private theorem sqd_symmDiff_cancel_right {α : Type} [DecidableEq α]
    (A B : Finset α) : symmDiff (symmDiff A B) B = A := by
  ext x; simp only [Finset.mem_symmDiff]; tauto

private noncomputable def sqdShiftHead {F : Type} [CommRing F] {n : Nat}
    (p : FourierMLPoly F n) : FourierMLPoly F n :=
  match p.supp.toList with
  | [] => 0
  | S₁ :: _ => mono S₁ * p

private theorem sqd_shiftHead_zero {F : Type} [CommRing F] {n : Nat} :
    sqdShiftHead (0 : FourierMLPoly F n) = 0 := by
  dsimp only [sqdShiftHead]; have h0 : (0 : FourierMLPoly F n).supp = ∅ := by ext S; simp
  rw [h0]; simp

private theorem sqd_shiftHead_one {F : Type} [CommRing F] {n : Nat} :
    sqdShiftHead (1 : FourierMLPoly F n) = 1 := by
  by_cases h10 : (1 : F) = 0
  · have h0 : (1 : FourierMLPoly F n) = 0 := by
      ext S; simp only [one_coeff, zero_coeff]; split_ifs <;> simp [h10]
    rw [h0, sqd_shiftHead_zero]
  · dsimp only [sqdShiftHead]
    have h1 : (1 : FourierMLPoly F n).supp = {∅} := by
      ext S; by_cases h : S = ∅ <;> simp [mem_supp_iff, one_coeff, h, h10]
    have hl : (1 : FourierMLPoly F n).supp.toList = [∅] := by rw [h1]; simp
    rw [hl]; calc (mono (∅ : Finset (Fin n)) : FourierMLPoly F n) * 1 = mono ∅ := mul_one _
      _ = 1 := by ext S; rfl

private theorem sqd_msize_shiftHead {F : Type} [CommRing F] {n : Nat}
    (p : FourierMLPoly F n) : (sqdShiftHead p).msize = p.msize := by
  dsimp only [sqdShiftHead]
  cases hl : p.supp.toList with
  | nil =>
      have hp0 : p = 0 := by
        ext S; by_contra hc
        have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc); rw [hl] at hm; cases hm
      rw [hp0, msize_zero]
  | cons S₁ _ => exact msize_mono_mul S₁ p

private noncomputable def sqdAppendMulVars {F : Type} {n : Nat}
    (b c : Nat) : List (Fin n) → List (FourierMLPCStep F n)
  | [] => []
  | v :: rest => .mulVar b v :: sqdAppendMulVars c (c + 1) rest

private theorem sqd_prod_map_var_of_nodup {F : Type} [CommRing F] {n : Nat} :
    ∀ (ws : List (Fin n)), ws.Nodup →
      (ws.map (var (R := F) : Fin n → FourierMLPoly F n)).prod = mono ws.toFinset
  | [], _ => by simp; rfl
  | v :: ws, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have ih := sqd_prod_map_var_of_nodup (F := F) ws hnd'.2
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      rw [ih]
      have hmem : v ∉ ws.toFinset := by simpa using hnd'.1
      have hsd : symmDiff {v} ws.toFinset = insert v ws.toFinset := by
        ext x; by_cases hx : x = v <;> simp [mem_symmDiff, hx, hmem]
      rw [← hsd]; exact mono_mul_mono {v} ws.toFinset

private theorem sqd_appendMulVars_spec {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (baseIdx : Nat) (acc : List (FourierMLPoly F n))
    (vs : List (Fin n)) (q : FourierMLPoly F n)
    (hbq : baseIdx < acc.length) (hbase : acc.getD baseIdx 0 = q) :
    let recSteps := sqdAppendMulVars (F := F) baseIdx acc.length vs
    let outAcc := fourierMLPcLinesAux axioms acc recSteps
    (∀ r ∈ outAcc, r ∈ acc ∨ ∃ (ws : List (Fin n)), ws <+: vs ∧ r = (ws.map var).prod * q) ∧
    (∃ resIdx < outAcc.length, outAcc.getD resIdx 0 = (vs.map var).prod * q) ∧
    (outAcc.map msize).sum ≤ (acc.map msize).sum + vs.length * q.msize := by
  have hgo : ∀ (vs : List (Fin n)) (b : Nat) (acc : List (FourierMLPoly F n)) (q : FourierMLPoly F n),
      b < acc.length → acc.getD b 0 = q →
      let outAcc := fourierMLPcLinesAux axioms acc (sqdAppendMulVars (F := F) b acc.length vs)
      (∀ r ∈ outAcc, r ∈ acc ∨ ∃ (ws : List (Fin n)), ws <+: vs ∧ r = (ws.map var).prod * q) ∧
      (∃ resIdx < outAcc.length, outAcc.getD resIdx 0 = (vs.map var).prod * q) ∧
      (outAcc.map msize).sum ≤ (acc.map msize).sum + vs.length * q.msize := by
    intro vs
    induction vs with
    | nil =>
        intro b acc q hlt hbq'
        refine ⟨fun r hr => Or.inl hr, ⟨b, hlt, ?_⟩, ?_⟩
        · simpa [sqdAppendMulVars, fourierMLPcLinesAux] using hbq'
        · simp [sqdAppendMulVars, fourierMLPcLinesAux]
    | cons v rest ih =>
        intro b acc q hlt hbq'
        let pnext := fourierMLPcEvalStep axioms acc (.mulVar b v)
        have hpnext : pnext = var v * q := by
          dsimp only [pnext, fourierMLPcEvalStep]; rw [hbq']
        have hpnext_ms : pnext.msize = q.msize := by
          rw [hpnext, var]; exact msize_mono_mul {v} q
        let acc1 := acc ++ [pnext]
        have hlen1 : acc.length < acc1.length := by simp [acc1]
        have hlen1_eq : acc1.length = acc.length + 1 := by simp [acc1]
        have hget1 : acc1.getD acc.length 0 = var v * q := by simp [acc1, hpnext]
        have hrec := ih acc.length acc1 (var v * q) hlen1 hget1
        rcases hrec with ⟨hmem, ⟨resIdx, hresLt, hresVal⟩, hms_rec⟩
        change ∀ r ∈ fourierMLPcLinesAux axioms acc1
          (sqdAppendMulVars acc.length acc1.length rest),
          r ∈ acc1 ∨ ∃ ws, ws <+: rest ∧ r = (ws.map var).prod * (var v * q) at hmem
        change resIdx < (fourierMLPcLinesAux axioms acc1
          (sqdAppendMulVars acc.length acc1.length rest)).length at hresLt
        change (fourierMLPcLinesAux axioms acc1
          (sqdAppendMulVars acc.length acc1.length rest)).getD resIdx 0 =
          (rest.map var).prod * (var v * q) at hresVal
        change ((fourierMLPcLinesAux axioms acc1
          (sqdAppendMulVars acc.length acc1.length rest)).map msize).sum ≤
          (acc1.map msize).sum + rest.length * (var v * q).msize at hms_rec
        rw [hlen1_eq] at hmem hresLt hresVal hms_rec
        refine ⟨fun r hr => ?_, ⟨resIdx, hresLt, ?_⟩, ?_⟩
        · rcases hmem r hr with hr1 | ⟨ws, hws, rfl⟩
          · rcases List.mem_append.mp hr1 with ha | hs
            · exact Or.inl ha
            · rw [List.mem_singleton.mp hs, hpnext]; exact Or.inr ⟨[v], by simp, by simp⟩
          · exact Or.inr ⟨v :: ws, List.cons_prefix_cons.mpr ⟨rfl, hws⟩, by
              calc (ws.map var).prod * (var v * q)
                  = ((ws.map var).prod * var v) * q := (mul_assoc _ _ _).symm
                _ = (var v * (ws.map var).prod) * q := by rw [mul_comm (ws.map var).prod (var v)]
                _ = ((v :: ws).map var).prod * q := by rw [List.map_cons, List.prod_cons]⟩
        · have hresVal' : (fourierMLPcLinesAux axioms (acc ++ [pnext])
              (sqdAppendMulVars acc.length (acc.length + 1) rest)).getD resIdx 0 =
              ((v :: rest).map var).prod * q := by
            rw [hresVal, List.map_cons, List.prod_cons]
            calc (rest.map var).prod * (var v * q)
                = ((rest.map var).prod * var v) * q := (mul_assoc _ _ _).symm
              _ = (var v * (rest.map var).prod) * q := by rw [mul_comm (rest.map var).prod (var v)]
          simpa [fourierMLPcLinesAux, sqdAppendMulVars] using hresVal'
        · have hacc1_ms : ((acc ++ [pnext]).map msize).sum = (acc.map msize).sum + q.msize := by
            simp [List.map_append, List.sum_append, hpnext_ms]
          dsimp only [acc1] at hms_rec
          rw [hacc1_ms, ← hpnext, hpnext_ms] at hms_rec
          dsimp only [fourierMLPcLinesAux, sqdAppendMulVars]
          have hmul_sz : (v :: rest).length * q.msize = q.msize + rest.length * q.msize := by
            rw [List.length_cons, Nat.succ_mul]; omega
          rw [hmul_sz]
          change (fourierMLPcLinesAux axioms (acc ++ [pnext])
            (sqdAppendMulVars acc.length (acc.length + 1) rest) |>.map msize).sum ≤ _
          omega
  exact hgo vs baseIdx acc q hbq hbase

private theorem sqd_mem_supp_list_sum_exists {F : Type} [CommRing F] {n : Nat}
    {l : List (Finset (Fin n) × F)} {U : Finset (Fin n)}
    (hU : U ∈ ((l.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum).supp) :
    ∃ c : F, (U, c) ∈ l := by
  rw [mem_supp_iff] at hU
  induction l with
  | nil => simp at hU
  | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, add_coeff, smul_coeff, mono_coeff] at hU
      by_cases heq : U = t.1
      · refine ⟨t.2, ?_⟩; subst heq; cases t; exact List.mem_cons_self
      · have h0 : t.2 * (if U = t.1 then (1 : F) else 0) = 0 := by simp [heq]
        rw [h0, zero_add] at hU; obtain ⟨c, hc⟩ := ih hU; exact ⟨c, List.mem_cons_of_mem _ hc⟩

private theorem sqd_supp_toList_sum_eq {F : Type} [CommRing F] {n : Nat}
    (q : FourierMLPoly F n) :
    ((q.supp.toList.map fun S => (S, q.coeff S)).map fun t => t.2 • mono t.1).sum = q := by
  rw [List.map_map]
  have heq : (q.supp.toList.map ((fun t : Finset (Fin n) × F =>
      (t.2 • mono t.1 : FourierMLPoly F n)) ∘ fun S => (S, q.coeff S))) =
      q.supp.toList.map fun S => q.coeff S • mono S := rfl
  rw [heq, ← List.sum_toFinset _ q.supp.nodup_toList]
  calc (q.supp.toList.toFinset).sum (fun S => q.coeff S • mono S)
      = ∑ S ∈ q.supp, q.coeff S • mono S := Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    _ = q := (as_sum_supp q).symm

private theorem sqd_pcrLazyLinesAux_spec {F : Type} [Field F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) :
    ∀ (pacc : List (FourierMLPoly F n)) (ss : List (FourierMLPCStep F n))
      (lacc : List (List (Finset (Fin n) × F))),
      lacc.length = pacc.length →
      (∀ k < lacc.length,
        ((lacc.getD k []).map fun t => t.2 • mono t.1).sum = pacc.getD k 0) →
      let pOut := fourierMLPcLinesAux axioms pacc ss
      let lOut := pcrLazyLinesAux axioms pacc ss lacc
      lOut.length = pOut.length ∧
      (∀ k < lOut.length,
        ((lOut.getD k []).map fun t => t.2 • mono t.1).sum = pOut.getD k 0) := by
  intro pacc ss
  induction ss generalizing pacc with
  | nil => intro lacc hl hk; exact ⟨hl, hk⟩
  | cons s rest ih =>
      intro lacc hl hk
      let pnew := fourierMLPcEvalStep axioms pacc s
      let lnew : List (Finset (Fin n) × F) :=
        if pnew = 0 then []
        else
          match s with
          | .axiomStep _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
          | .mulVar _ _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
          | .lincomb α idx₁ β idx₂ =>
              let l₁ := pacc.getD idx₁ 0
              let l₂ := pacc.getD idx₂ 0
              (if α = 0 then [] else l₁.supp.toList.map fun S => (S, α * l₁.coeff S)) ++
              (if β = 0 then [] else l₂.supp.toList.map fun S => (S, β * l₂.coeff S))
      have hlnew_sum : (lnew.map fun t => t.2 • mono t.1).sum = pnew := by
        dsimp only [lnew]
        split_ifs with hpz
        · simp [hpz]
        · cases s with
          | axiomStep _ => exact sqd_supp_toList_sum_eq pnew
          | mulVar _ _ => exact sqd_supp_toList_sum_eq pnew
          | lincomb α idx₁ β idx₂ =>
              dsimp only [pnew, fourierMLPcEvalStep]; rw [List.map_append, List.sum_append]
              have hscaled : ∀ (c : F) (q : FourierMLPoly F n),
                  ((if c = 0 then [] else q.supp.toList.map fun S => (S, c * q.coeff S)).map
                    fun t => t.2 • mono t.1).sum = c • q := fun c q => by
                by_cases hc : c = 0
                · subst hc; simp
                · simp only [hc, ↓reduceIte, List.map_map]
                  have hmul : (q.supp.toList.map fun S =>
                      (c * q.coeff S) • (mono S : FourierMLPoly F n)).sum =
                      c • (q.supp.toList.map fun S =>
                        q.coeff S • (mono S : FourierMLPoly F n)).sum := by
                    clear * -; induction q.supp.toList with
                    | nil => simp | cons _ _ ihx => simp [ihx, smul_smul, smul_add]
                  have hqs := sqd_supp_toList_sum_eq q; rw [List.map_map] at hqs
                  change (q.supp.toList.map fun S => (c * q.coeff S) • mono S).sum = c • q
                  rw [hmul]; exact congrArg (c • ·) hqs
              rw [hscaled, hscaled]
      have hstep_inv : ∀ k < (lacc ++ [lnew]).length,
          (((lacc ++ [lnew]).getD k []).map fun t => t.2 • mono t.1).sum =
            (pacc ++ [pnew]).getD k 0 := fun k hklt => by
        rw [List.length_append, List.length_singleton] at hklt
        simp only [List.getD_eq_getElem?_getD]
        by_cases hk0 : k < lacc.length
        · rw [List.getElem?_append_left hk0, List.getElem?_append_left (hl ▸ hk0)]
          simpa only [List.getD_eq_getElem?_getD] using hk k hk0
        · have heq : k = lacc.length := by omega
          subst heq
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some, hl, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact hlnew_sum
      exact ih (pacc ++ [pnew]) (lacc ++ [lnew]) (by simp [hl]) hstep_inv

private theorem sqd_pcrLazyLinesAux_getD_step {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (s : FourierMLPCStep F n)
    (ss₀ : List (FourierMLPCStep F n)) (pa : List (FourierMLPoly F n))
    (la : List (List (Finset (Fin n) × F))) (hla : la.length = pa.length) :
    (pcrLazyLinesAux axioms pa (s :: ss₀) la).getD pa.length [] =
      if fourierMLPcEvalStep axioms pa s = 0 then [] else
        match s with
        | .axiomStep _ => (fourierMLPcEvalStep axioms pa s).supp.toList.map
            fun S => (S, (fourierMLPcEvalStep axioms pa s).coeff S)
        | .mulVar _ _ => (fourierMLPcEvalStep axioms pa s).supp.toList.map
            fun S => (S, (fourierMLPcEvalStep axioms pa s).coeff S)
        | .lincomb α' i₁ β' i₂ =>
            let l₁ := pa.getD i₁ 0
            let l₂ := pa.getD i₂ 0
            (if α' = 0 then [] else l₁.supp.toList.map fun S => (S, α' * l₁.coeff S)) ++
            (if β' = 0 then [] else l₂.supp.toList.map fun S => (S, β' * l₂.coeff S)) := by
  dsimp only [pcrLazyLinesAux]
  have hget_lt : ∀ (pa' : List (FourierMLPoly F n)) (ss' : List (FourierMLPCStep F n))
      (la' : List (List (Finset (Fin n) × F))) (k : Nat),
      la'.length = pa'.length → k < la'.length →
      (pcrLazyLinesAux axioms pa' ss' la').getD k [] = la'.getD k [] := by
    intro pa' ss' la' k hla' hk'
    induction ss' generalizing pa' la' with
    | nil => rfl
    | cons _ _ ihr =>
        dsimp only [pcrLazyLinesAux]
        rw [ihr _ _ (by simp [hla']) (by simp; omega), List.getD_eq_getElem?_getD,
          List.getElem?_append_left hk', ← List.getD_eq_getElem?_getD]
  rw [hget_lt _ _ _ pa.length (by simp [hla]) (by rw [← hla]; simp)]
  rw [List.getD_eq_getElem?_getD, ← hla, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  cases s with
  | axiomStep _ => simp
  | mulVar _ _ => simp
  | lincomb _ _ _ _ => simp

private theorem sqd_pcrLazyLinesAux_getD_append {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (pf rt : List (FourierMLPCStep F n))
    (pa : List (FourierMLPoly F n)) (la : List (List (Finset (Fin n) × F)))
    (hla : la.length = pa.length) :
    (pcrLazyLinesAux axioms pa (pf ++ rt) la).getD (pa.length + pf.length) [] =
      (pcrLazyLinesAux axioms (fourierMLPcLinesAux axioms pa pf) rt
        (pcrLazyLinesAux axioms pa pf la)).getD (pa.length + pf.length) [] := by
  induction pf generalizing pa la with
  | nil => simp [fourierMLPcLinesAux, pcrLazyLinesAux]
  | cons a as iha =>
      dsimp only [List.cons_append, fourierMLPcLinesAux, pcrLazyLinesAux]
      have hlen_eq : (pa ++ [fourierMLPcEvalStep axioms pa a]).length + as.length =
          pa.length + (a :: as).length := by simp; omega
      rw [← hlen_eq]; exact iha _ _ (by simp [hla])

private theorem sqd_symmDiff_subset_left {α : Type} [DecidableEq α]
    {S₁ U S : Finset α} (hU : U ⊆ S₁) :
    symmDiff U S = symmDiff (symmDiff S₁ S) (S₁ \ U) := by
  ext x
  by_cases hx1 : x ∈ S₁ <;> by_cases hxU : x ∈ U <;> by_cases hxS : x ∈ S <;>
    simp_all [mem_symmDiff]
  all_goals exact absurd (hU hxU) hx1

/-- **Generalized Monotone Subadditive Weighted Appendix A `Lemma 13`
(`pcr_qWeight_le_implies_weight_le_two_mul`):**
over any field `F` and any weight function `w : Finset (Fin n) → Nat` satisfying `w ∅ = 0`,
monotonicity (`A ⊆ B → w A ≤ w B`), and `symmDiff`-subadditivity (`w (A ∆ B) ≤ w A + w B`),
if axioms have weight `≤ d₀` and `π` has `pcrQWeight w π ≤ d`, then multiplying each line by its
leading monomial yields a valid `FourierPCRMLProof F axioms` where every line has weight at most
`max (2 * d) (min (2 * d₀) (d + d₀))` (`≤ 2 * d` when `d₀ ≤ d`) and size at most
`π.steps.length * ((2 * n + 3) * π.size) + 2` (with explicit `P_j = 0` branch). -/
theorem pcr_qWeight_le_implies_weight_le_two_mul {F : Type} [Field F] {n : Nat}
    (w : Finset (Fin n) → Nat) (hw0 : w ∅ = 0)
    (hw_mono : ∀ ⦃A B : Finset (Fin n)⦄, A ⊆ B → w A ≤ w B)
    (hw_sd : ∀ A B : Finset (Fin n), w (symmDiff A B) ≤ w A + w B)
    {axioms : List (FourierMLPoly F n)} {d₀ d : Nat}
    (hax : ∀ f ∈ axioms, polyWeight w f ≤ d₀) (π : FourierPCRMLProof F axioms)
    (hq : pcrQWeight w π ≤ d) :
    ∃ π' : FourierPCRMLProof F axioms,
      (∀ p ∈ fourierMLPcLines axioms π'.steps,
        polyWeight w p ≤ max (2 * d) (min (2 * d₀) (d + d₀))) ∧
      (d₀ ≤ d → ∀ p ∈ fourierMLPcLines axioms π'.steps, polyWeight w p ≤ 2 * d) ∧
      π'.size ≤ π.steps.length * ((2 * n + 3) * π.size) + 2 := by
  let D := max (2 * d) (min (2 * d₀) (d + d₀))
  let allLines := fourierMLPcLines axioms π.steps
  let lazyLines := pcrLazyLinesAux axioms [] π.steps []
  have hlz := sqd_pcrLazyLinesAux_spec axioms [] π.steps [] rfl (fun _ h => by simp at h)
  rcases hlz with ⟨hlen_lz, hsum_lz⟩
  have hD_2d : 2 * d ≤ D := le_max_left _ _
  have hw_supp_mono : ∀ (T : Finset (Fin n)) (q : FourierMLPoly F n) (B₁ B₂ : Nat),
      w T ≤ B₁ → polyWeight w q ≤ B₂ → polyWeight w (mono T * q) ≤ B₁ + B₂ := by
    intro T q B₁ B₂ hT hqW; apply Finset.sup_le; intro U hU
    rw [supp_mono_mul] at hU; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
    exact le_trans (hw_sd T S) (Nat.add_le_add hT (le_trans (Finset.le_sup hS) hqW))
  have hpw0 : polyWeight w (0 : FourierMLPoly F n) = 0 := by dsimp only [polyWeight]; simp
  have hpw1 : polyWeight w (1 : FourierMLPoly F n) = 0 := by
    dsimp only [polyWeight]
    have hs1 : (1 : FourierMLPoly F n).supp = {∅} := by ext S; simp [mem_supp_iff]
    rw [hs1, Finset.sup_singleton, hw0]
  have hq_pair : ∀ {l : List (Finset (Fin n) × F)}, l ∈ lazyLines →
      ∀ {t₁ t₂ : Finset (Fin n) × F}, t₁ ∈ l → t₂ ∈ l → w (symmDiff t₁.1 t₂.1) ≤ d := by
    intro l hl t₁ t₂ h₁ h₂
    have hmem : (symmDiff t₁.1 t₂.1, t₁.2 * t₂.2) ∈ pcrQuadRepTerms π :=
      List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨t₁, h₁, List.mem_map.mpr ⟨t₂, h₂, rfl⟩⟩⟩
    exact le_trans ((pcrQWeight_le_iff w π (pcrQWeight w π)).mp le_rfl (symmDiff t₁.1 t₂.1)
      (mem_qSet_of_mem_pcrQuadRep hmem)) hq
  have hline_sz_le : ∀ r ∈ allLines, r.msize ≤ π.size := fun r hr => by
    have hsum := List.le_sum_of_mem (List.mem_map_of_mem hr (f := msize))
    dsimp only [FourierPCRMLProof.size, allLines] at *; omega
  have hshift_w : ∀ k < allLines.length, polyWeight w (sqdShiftHead (allLines.getD k 0)) ≤ d := by
    intro k hk; let p := allLines.getD k 0; dsimp only [sqdShiftHead]
    cases hpl : p.supp.toList with
    | nil => simp [hpw0]
    | cons S₁ _ =>
        have hS₁ : S₁ ∈ p.supp := Finset.mem_toList.mp (by rw [hpl]; exact List.mem_cons_self)
        have hklz : k < lazyLines.length := by
          dsimp only [allLines, lazyLines, fourierMLPcLines] at *; omega
        let lk := lazyLines.getD k []
        have hlk_mem : lk ∈ lazyLines := by
          dsimp only [lk]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklz, Option.getD_some]
          exact List.getElem_mem hklz
        have hlk_sum : (lk.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum = p :=
          hsum_lz k hklz
        have hS₁' : S₁ ∈ ((lk.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum).supp := by
          rwa [hlk_sum]
        obtain ⟨c₁, hc₁⟩ := sqd_mem_supp_list_sum_exists hS₁'
        apply Finset.sup_le; intro U hU; rw [supp_mono_mul] at hU
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
        have hT' : T ∈ ((lk.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum).supp := by
          rwa [hlk_sum]
        obtain ⟨c₂, hc₂⟩ := sqd_mem_supp_list_sum_exists hT'
        exact hq_pair hlk_mem hc₁ hc₂
  have happend_w_ok : ∀ (b : Nat) (acc : List (FourierMLPoly F n)) (diff : Finset (Fin n))
      (q : FourierMLPoly F n), b < acc.length → acc.getD b 0 = q →
      (∀ r ∈ acc, polyWeight w r ≤ D) → polyWeight w q ≤ d → w diff ≤ d →
      let recSteps := sqdAppendMulVars (F := F) b acc.length diff.toList
      let outAcc := fourierMLPcLinesAux axioms acc recSteps
      (∀ r ∈ outAcc, polyWeight w r ≤ D) ∧
      (∃ resIdx < outAcc.length, outAcc.getD resIdx 0 = mono diff * q) ∧
      (outAcc.map msize).sum ≤ (acc.map msize).sum + n * q.msize := by
    intro b acc diff q hbq hbase hacc hqW hdiff
    have hmul := sqd_appendMulVars_spec axioms b acc diff.toList q hbq hbase
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · rcases hmul.1 r hr with ha | ⟨ws, hws, rfl⟩
      · exact hacc r ha
      · have hsub : ws.toFinset ⊆ diff := fun x hx =>
          Finset.mem_toList.mp (hws.subset (List.mem_toFinset.mp hx))
        have hnd : ws.Nodup := diff.nodup_toList.sublist hws.sublist
        rw [sqd_prod_map_var_of_nodup ws hnd]
        exact le_trans (hw_supp_mono ws.toFinset q d d (le_trans (hw_mono hsub) hdiff) hqW)
          (by omega)
    · obtain ⟨resIdx, hlt, hval⟩ := hmul.2.1; refine ⟨resIdx, hlt, ?_⟩
      rwa [sqd_prod_map_var_of_nodup diff.toList diff.nodup_toList,
        show diff.toList.toFinset = diff from by ext x; simp] at hval
    · have hlen : diff.toList.length ≤ n := by
        rw [Finset.length_toList]; exact le_trans (Finset.card_le_univ diff) (by simp)
      exact le_trans hmul.2.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)
  have hsim : ∀ (ss : List (FourierMLPCStep F n)) (pacc acc : List (FourierMLPoly F n))
      (posMap : List Nat),
      (∃ pref, π.steps = pref ++ ss ∧ pacc = fourierMLPcLines axioms pref) →
      posMap.length = pacc.length →
      (∀ k < pacc.length, posMap.getD k 0 < acc.length ∧
        acc.getD (posMap.getD k 0) 0 = sqdShiftHead (pacc.getD k 0)) →
      (∀ r ∈ acc, polyWeight w r ≤ D) →
      ∃ outSteps : List (FourierMLPCStep F n),
        let accOut := fourierMLPcLinesAux axioms acc outSteps
        (∀ r ∈ accOut, polyWeight w r ≤ D) ∧
        (accOut.map msize).sum ≤ (acc.map msize).sum + ss.length * ((2 * n + 3) * π.size) ∧
        (∃ outPos : List Nat, outPos.length = (fourierMLPcLinesAux axioms pacc ss).length ∧
          ∀ k < (fourierMLPcLinesAux axioms pacc ss).length,
            outPos.getD k 0 < accOut.length ∧
            accOut.getD (outPos.getD k 0) 0 =
              sqdShiftHead ((fourierMLPcLinesAux axioms pacc ss).getD k 0)) := by
    intro ss
    induction ss with
    | nil =>
        intro pacc acc posMap _ hlen hpos hacc
        exact ⟨[], hacc, by simp [fourierMLPcLinesAux], posMap, hlen, hpos⟩
    | cons s rest ih =>
        intro pacc acc posMap ⟨pref, hpref, hpacc_eq⟩ hlen hpos hacc
        let pnew := fourierMLPcEvalStep axioms pacc s
        let pacc' := pacc ++ [pnew]
        have hpacc'_eq : pacc' = fourierMLPcLines axioms (pref ++ [s]) := by
          dsimp only [pacc', pnew]
          rw [fourierMLPcLines, sqd_mlLinesAux_append, fourierMLPcLinesAux,
            ← fourierMLPcLines, ← hpacc_eq]; rfl
        have hpref' : π.steps = (pref ++ [s]) ++ rest := by simpa [List.append_assoc] using hpref
        have hk_lt : pacc.length < allLines.length := by
          dsimp only [allLines, fourierMLPcLines]
          rw [hpref, sqd_mlLinesAux_append, ← fourierMLPcLines, ← hpacc_eq,
            sqd_mlLinesAux_length, List.length_cons]; omega
        have hpnew_eq_all : pnew = allLines.getD pacc.length 0 := by
          dsimp only [allLines, fourierMLPcLines]
          rw [hpref, sqd_mlLinesAux_append, ← fourierMLPcLines, ← hpacc_eq]
          dsimp only [fourierMLPcLinesAux]
          rw [sqd_mlLinesAux_getD_lt _ _ _ _ (by simp)]; simp [pnew]
        have hpnew_ms : pnew.msize ≤ π.size := by
          apply hline_sz_le; rw [hpnew_eq_all]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
          exact List.getElem_mem hk_lt
        have hp_prev_eq : ∀ j < pacc.length, pacc.getD j 0 = allLines.getD j 0 := fun j hj => by
          dsimp only [allLines, fourierMLPcLines]
          rw [hpref, sqd_mlLinesAux_append, ← fourierMLPcLines, ← hpacc_eq]
          exact (sqd_mlLinesAux_getD_lt axioms pacc (s :: rest) j hj).symm
        have hp_prev_ms : ∀ j < pacc.length, (pacc.getD j 0).msize ≤ π.size := fun j hj => by
          rw [hp_prev_eq j hj]; apply hline_sz_le
          have hj' := lt_trans hj hk_lt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          exact List.getElem_mem hj'
        have hdeg_sh_new : polyWeight w (sqdShiftHead pnew) ≤ d := by
          rw [hpnew_eq_all]; exact hshift_w pacc.length hk_lt
        have hk_lz : pacc.length < lazyLines.length := by
          dsimp only [allLines, lazyLines, fourierMLPcLines] at *; omega
        have hlk_sum : (lazyLines.getD pacc.length [] |>.map fun t =>
            (t.2 • mono t.1 : FourierMLPoly F n)).sum = pnew := by
          rw [hpnew_eq_all]; exact hsum_lz pacc.length hk_lz
        have hmem_lz : lazyLines.getD pacc.length [] ∈ lazyLines := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lz, Option.getD_some]
          exact List.getElem_mem hk_lz
        have hstep_chunk : ∃ chunk : List (FourierMLPCStep F n),
            let acc1 := fourierMLPcLinesAux axioms acc chunk
            (∀ r ∈ acc1, polyWeight w r ≤ D) ∧
            (acc1.map msize).sum ≤ (acc.map msize).sum + (2 * n + 3) * π.size ∧
            ∃ newPos < acc1.length, acc1.getD newPos 0 = sqdShiftHead pnew := by
          by_cases hp0 : pnew = 0
          · refine ⟨[.lincomb 0 0 0 0], fun r hr => ?_, ?_, acc.length,
                by simp [fourierMLPcLinesAux],
                by simp [fourierMLPcLinesAux, fourierMLPcEvalStep, hp0, sqd_shiftHead_zero]⟩
            · rcases List.mem_append.mp hr with ha | hs
              · exact hacc r ha
              · rw [List.mem_singleton.mp hs]; simp [fourierMLPcEvalStep, hpw0]
            · simp [fourierMLPcLinesAux, fourierMLPcEvalStep]
          · cases hst : s with
            | axiomStep j =>
                have hj : j < axioms.length := by
                  by_contra hjge; apply hp0; have hge := Nat.le_of_not_lt hjge
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none hge, Option.getD_none]
                have hpnew_w : polyWeight w pnew ≤ d₀ := by
                  apply hax; dsimp only [pnew]
                  rw [hst, fourierMLPcEvalStep, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem hj
                let accA := acc ++ [pnew]
                have hpnew_step : fourierMLPcEvalStep axioms acc (.axiomStep j) = pnew := by
                  simp [pnew, hst, fourierMLPcEvalStep]
                have haccA_w : ∀ r ∈ accA, polyWeight w r ≤ D := fun r hr => by
                  rcases List.mem_append.mp hr with ha | hs
                  · exact hacc r ha
                  · rw [List.mem_singleton.mp hs]; dsimp only [D]; omega
                cases hpl : pnew.supp.toList with
                | nil =>
                    exfalso; apply hp0; ext S; by_contra hc
                    have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                    rw [hpl] at hm; cases hm
                | cons S₁ _ =>
                    have hS₁ : S₁ ∈ pnew.supp :=
                      Finset.mem_toList.mp (by rw [hpl]; exact List.mem_cons_self)
                    have hmulSpec := sqd_appendMulVars_spec axioms acc.length accA S₁.toList pnew
                      (by simp [accA]) (by simp [accA])
                    let mulSteps := sqdAppendMulVars (F := F) acc.length accA.length S₁.toList
                    have hstep1 : fourierMLPcLinesAux axioms acc (.axiomStep j :: mulSteps) =
                        fourierMLPcLinesAux axioms accA mulSteps := by
                      dsimp only [fourierMLPcLinesAux]; rw [hpnew_step]
                    refine ⟨.axiomStep j :: mulSteps, ?_, ?_, ?_⟩
                    · rw [hstep1]; intro r hr
                      rcases hmulSpec.1 r hr with ha | ⟨ws, hws, rfl⟩
                      · exact haccA_w r ha
                      · have hsub : ws.toFinset ⊆ S₁ := fun x hx =>
                          Finset.mem_toList.mp (hws.subset (List.mem_toFinset.mp hx))
                        have hnd : ws.Nodup := S₁.nodup_toList.sublist hws.sublist
                        rw [sqd_prod_map_var_of_nodup ws hnd]
                        apply Finset.sup_le; intro V hV; rw [supp_mono_mul] at hV
                        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hV
                        have hb1 : w (symmDiff ws.toFinset T) ≤ 2 * d₀ := by
                          have h1 : w ws.toFinset ≤ d₀ :=
                            le_trans (hw_mono hsub) (le_trans (Finset.le_sup hS₁) hpnew_w)
                          have h2 : w T ≤ d₀ := le_trans (Finset.le_sup hT) hpnew_w
                          exact le_trans (hw_sd _ _) (by omega)
                        have hb2 : w (symmDiff ws.toFinset T) ≤ d + d₀ := by
                          rw [sqd_symmDiff_subset_left hsub]
                          obtain ⟨c1, hc1⟩ := sqd_mem_supp_list_sum_exists (hlk_sum ▸ hS₁)
                          obtain ⟨c2, hc2⟩ := sqd_mem_supp_list_sum_exists (hlk_sum ▸ hT)
                          have hS₁T : w (symmDiff S₁ T) ≤ d := hq_pair hmem_lz hc1 hc2
                          have hdiff : w (S₁ \ ws.toFinset) ≤ d₀ :=
                            le_trans (hw_mono Finset.sdiff_subset)
                              (le_trans (Finset.le_sup hS₁) hpnew_w)
                          exact le_trans (hw_sd _ _) (by omega)
                        dsimp only [D]; omega
                    · rw [hstep1]
                      have hlen_S1 : S₁.toList.length ≤ n := by
                        rw [Finset.length_toList]; exact le_trans (Finset.card_le_univ S₁) (by simp)
                      have haccA_ms : (accA.map msize).sum = (acc.map msize).sum + pnew.msize := by
                        simp [accA, List.map_append, List.sum_append]
                      have hmul_ms := hmulSpec.2.2
                      change (fourierMLPcLinesAux axioms accA mulSteps |>.map msize).sum ≤ _ at hmul_ms
                      rw [haccA_ms] at hmul_ms
                      calc (fourierMLPcLinesAux axioms accA mulSteps |>.map msize).sum
                          ≤ (acc.map msize).sum + pnew.msize + S₁.toList.length * pnew.msize := hmul_ms
                        _ ≤ (acc.map msize).sum + π.size + n * π.size := by gcongr
                        _ ≤ (acc.map msize).sum + (2 * n + 3) * π.size := by
                            rw [Nat.add_assoc]; exact Nat.add_le_add_left (sqd_size_add_mul_le n π.size) _
                    · rw [hstep1]; obtain ⟨resIdx, hresLt, hresVal⟩ := hmulSpec.2.1
                      refine ⟨resIdx, hresLt, ?_⟩
                      rw [hresVal, sqd_prod_map_var_of_nodup S₁.toList S₁.nodup_toList,
                        show S₁.toList.toFinset = S₁ from by ext x; simp]
                      dsimp only [sqdShiftHead]; rw [hpl]
            | mulVar idx v =>
                have hidx : idx < pacc.length := by
                  by_contra hge; apply hp0
                  have h0 : pacc.getD idx 0 = 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
                      Option.getD_none]
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, h0, mul_zero]
                have hpidx_nz : pacc.getD idx 0 ≠ 0 := fun h0 => hp0 <| by
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, h0, mul_zero]
                have hp_eq : pnew = var v * pacc.getD idx 0 := by
                  simp [pnew, hst, fourierMLPcEvalStep]
                cases hpl_new : pnew.supp.toList with
                | nil =>
                    exfalso; apply hp0; ext S; by_contra hc
                    have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                    rw [hpl_new] at hm; cases hm
                | cons S₁ _ =>
                    have hS₁ : S₁ ∈ pnew.supp :=
                      Finset.mem_toList.mp (by rw [hpl_new]; exact List.mem_cons_self)
                    rw [hp_eq, var, supp_mono_mul] at hS₁
                    obtain ⟨T, hT, hTS₁⟩ := Finset.mem_image.mp hS₁
                    cases hpl_idx : (pacc.getD idx 0).supp.toList with
                    | nil =>
                        exfalso; apply hpidx_nz; ext S; by_contra hc
                        have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                        rw [hpl_idx] at hm; cases hm
                    | cons S_idx _ =>
                        have hSidx : S_idx ∈ (pacc.getD idx 0).supp :=
                          Finset.mem_toList.mp (by rw [hpl_idx]; exact List.mem_cons_self)
                        have hidx_lz : idx < lazyLines.length := by
                          dsimp only [allLines, lazyLines, fourierMLPcLines] at *; omega
                        have hlk_idx : (lazyLines.getD idx [] |>.map fun t =>
                            (t.2 • mono t.1 : FourierMLPoly F n)).sum = pacc.getD idx 0 := by
                          rw [hp_prev_eq idx hidx]; exact hsum_lz idx hidx_lz
                        have hmem_idx : lazyLines.getD idx [] ∈ lazyLines := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lz,
                            Option.getD_some]; exact List.getElem_mem hidx_lz
                        obtain ⟨c1, hc1⟩ := sqd_mem_supp_list_sum_exists (hlk_idx ▸ hT)
                        obtain ⟨c2, hc2⟩ := sqd_mem_supp_list_sum_exists (hlk_idx ▸ hSidx)
                        have hcard_td : w (symmDiff T S_idx) ≤ d := hq_pair hmem_idx hc1 hc2
                        have hw_sh_idx : polyWeight w (sqdShiftHead (pacc.getD idx 0)) ≤ d := by
                          rw [hp_prev_eq idx hidx]; exact hshift_w idx (lt_trans hidx hk_lt)
                        have hpos_idx := hpos idx hidx
                        have hok := happend_w_ok (posMap.getD idx 0) acc (symmDiff T S_idx)
                          (sqdShiftHead (pacc.getD idx 0)) hpos_idx.1 hpos_idx.2 hacc hw_sh_idx
                          hcard_td
                        obtain ⟨resIdx, hresLt, hresVal⟩ := hok.2.1
                        have hms_idx : (sqdShiftHead (pacc.getD idx 0)).msize ≤ π.size := by
                          rw [sqd_msize_shiftHead]; exact hp_prev_ms idx hidx
                        refine ⟨_, hok.1, ?_, resIdx, hresLt, ?_⟩
                        · calc (fourierMLPcLinesAux axioms acc _ |>.map msize).sum
                              ≤ (acc.map msize).sum + n * (sqdShiftHead (pacc.getD idx 0)).msize :=
                                hok.2.2
                            _ ≤ (acc.map msize).sum + n * π.size := by gcongr
                            _ ≤ (acc.map msize).sum + (2 * n + 3) * π.size :=
                              Nat.add_le_add_left (sqd_size_mul_le n π.size) _
                        · rw [hresVal]
                          have hsh_idx : sqdShiftHead (pacc.getD idx 0) =
                              mono S_idx * pacc.getD idx 0 := by
                            dsimp only [sqdShiftHead]; rw [hpl_idx]
                          have hsh_new : sqdShiftHead pnew = mono S₁ * pnew := by
                            dsimp only [sqdShiftHead]; rw [hpl_new]
                          rw [hsh_idx, hsh_new, ← hTS₁, hp_eq, var]
                          calc mono (symmDiff T S_idx) * (mono S_idx * pacc.getD idx 0)
                              = (mono T * mono S_idx) * (mono S_idx * pacc.getD idx 0) := by
                                rw [mono_mul_mono]
                            _ = mono T * ((mono S_idx * mono S_idx) * pacc.getD idx 0) := by ring
                            _ = mono T * pacc.getD idx 0 := by rw [mono_mul_self, one_mul]
                            _ = (mono T * (mono {v} * mono {v})) * pacc.getD idx 0 := by
                                rw [mono_mul_self, mul_one]
                            _ = mono (symmDiff {v} T) * (mono {v} * pacc.getD idx 0) := by
                                rw [← mono_mul_mono]; ring
            | lincomb α idx₁ β idx₂ =>
                have hget_none : ∀ idx, ¬idx < pacc.length → pacc.getD idx 0 = 0 :=
                  fun idx hge => by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
                      Option.getD_none]
                have hpnew_eq : pnew = α • pacc.getD idx₁ 0 + β • pacc.getD idx₂ 0 := by
                  simp [pnew, hst, fourierMLPcEvalStep]
                have hOneSide : ∀ (c : F) (idx : Nat),
                    c ≠ 0 → idx < pacc.length → pacc.getD idx 0 ≠ 0 →
                    pnew = c • pacc.getD idx 0 →
                    ∃ chunk : List (FourierMLPCStep F n),
                      let acc1 := fourierMLPcLinesAux axioms acc chunk
                      (∀ r ∈ acc1, polyWeight w r ≤ D) ∧
                      (acc1.map msize).sum ≤ (acc.map msize).sum + (2 * n + 3) * π.size ∧
                      ∃ newPos < acc1.length, acc1.getD newPos 0 = sqdShiftHead pnew := by
                  intro c idx hc hidx hpnz hpeq
                  cases hpl_new : pnew.supp.toList with
                  | nil =>
                      exfalso; apply hp0; ext S; by_contra hc'
                      have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc')
                      rw [hpl_new] at hm; cases hm
                  | cons S₁ _ =>
                      have hS₁ : S₁ ∈ pnew.supp :=
                        Finset.mem_toList.mp (by rw [hpl_new]; exact List.mem_cons_self)
                      cases hpl_idx : (pacc.getD idx 0).supp.toList with
                      | nil =>
                          exfalso; apply hpnz; ext S; by_contra hc'
                          have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc')
                          rw [hpl_idx] at hm; cases hm
                      | cons S_idx _ =>
                          have hSidx : S_idx ∈ (pacc.getD idx 0).supp :=
                            Finset.mem_toList.mp (by rw [hpl_idx]; exact List.mem_cons_self)
                          have hSidx_new : S_idx ∈ pnew.supp := by
                            rw [hpeq, mem_supp_iff, smul_coeff]
                            exact mul_ne_zero hc (mem_supp_iff.mp hSidx)
                          obtain ⟨c1, hc1⟩ := sqd_mem_supp_list_sum_exists (hlk_sum ▸ hS₁)
                          obtain ⟨c2, hc2⟩ := sqd_mem_supp_list_sum_exists (hlk_sum ▸ hSidx_new)
                          have hcard_sd : w (symmDiff S₁ S_idx) ≤ d := hq_pair hmem_lz hc1 hc2
                          have hw_idx : polyWeight w (sqdShiftHead (pacc.getD idx 0)) ≤ d := by
                            rw [hp_prev_eq idx hidx]; exact hshift_w idx (lt_trans hidx hk_lt)
                          have hpos_idx := hpos idx hidx
                          let mulS := sqdAppendMulVars (F := F) (posMap.getD idx 0) acc.length
                            (symmDiff S₁ S_idx).toList
                          let accM := fourierMLPcLinesAux axioms acc mulS
                          have hok := happend_w_ok (posMap.getD idx 0) acc (symmDiff S₁ S_idx)
                            (sqdShiftHead (pacc.getD idx 0)) hpos_idx.1 hpos_idx.2 hacc hw_idx
                            hcard_sd
                          obtain ⟨resIdx, hresLt, hresVal⟩ := hok.2.1
                          have hscaled_val : accM.getD resIdx 0 = mono S₁ * pacc.getD idx 0 := by
                            change (fourierMLPcLinesAux axioms acc mulS).getD resIdx 0 = _
                            have hsh_idx : sqdShiftHead (pacc.getD idx 0) =
                                mono S_idx * pacc.getD idx 0 := by
                              dsimp only [sqdShiftHead]; rw [hpl_idx]
                            have hsd_r : symmDiff (symmDiff S₁ S_idx) S_idx = S₁ :=
                              sqd_symmDiff_cancel_right S₁ S_idx
                            rw [hresVal, hsh_idx, ← mul_assoc, mono_mul_mono, hsd_r]
                          have hsh_eq : c • (mono S₁ * pacc.getD idx 0) = sqdShiftHead pnew := by
                            dsimp only [sqdShiftHead]; rw [hpl_new]; dsimp only
                            rw [hpeq, Algebra.mul_smul_comm]
                          have hstepM : fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0] =
                              accM ++ [sqdShiftHead pnew] := by
                            simp only [fourierMLPcLinesAux, fourierMLPcEvalStep,
                              zero_smul, add_zero, hscaled_val, hsh_eq]
                          refine ⟨mulS ++ [.lincomb c resIdx 0 0], fun r hr => ?_, ?_,
                              accM.length, ?_, ?_⟩
                          · rw [sqd_mlLinesAux_append] at hr
                            change r ∈ fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0] at hr
                            rw [hstepM] at hr
                            rcases List.mem_append.mp hr with ha | hs
                            · exact hok.1 r ha
                            · rw [List.mem_singleton.mp hs]; omega
                          · rw [sqd_mlLinesAux_append]
                            have h2 : (sqdShiftHead (pacc.getD idx 0)).msize ≤ π.size := by
                              rw [sqd_msize_shiftHead]; exact hp_prev_ms idx hidx
                            calc (fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0] |>.map
                                  msize).sum
                                = (accM.map msize).sum + (sqdShiftHead pnew).msize := by
                                    rw [hstepM, List.map_append, List.sum_append, List.map_singleton,
                                      List.sum_singleton]
                              _ = (accM.map msize).sum + pnew.msize := by rw [sqd_msize_shiftHead]
                              _ ≤ ((acc.map msize).sum +
                                    n * (sqdShiftHead (pacc.getD idx 0)).msize) + pnew.msize :=
                                    Nat.add_le_add_right hok.2.2 _
                              _ ≤ ((acc.map msize).sum + n * π.size) + π.size :=
                                    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left n h2) _)
                                      hpnew_ms
                              _ ≤ (acc.map msize).sum + (2 * n + 3) * π.size := by
                                    rw [Nat.add_assoc]; exact Nat.add_le_add_left
                                      (by rw [Nat.add_comm]; exact sqd_size_add_mul_le n π.size) _
                          · rw [sqd_mlLinesAux_append]
                            change accM.length <
                              (fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0]).length
                            rw [hstepM]; simp
                          · rw [sqd_mlLinesAux_append]
                            change (fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0]).getD
                              accM.length 0 = _
                            rw [hstepM]; simp
                have hzl : α = 0 ∨ pacc.getD idx₁ 0 = 0 → α • pacc.getD idx₁ 0 = 0 := by
                  rintro (rfl | h); · simp
                  · rw [h, smul_zero]
                have hzr : β = 0 ∨ pacc.getD idx₂ 0 = 0 → β • pacc.getD idx₂ 0 = 0 := by
                  rintro (rfl | h); · simp
                  · rw [h, smul_zero]
                by_cases ha0 : α = 0 ∨ pacc.getD idx₁ 0 = 0
                · have hpeq : pnew = β • pacc.getD idx₂ 0 := by rw [hpnew_eq, hzl ha0, zero_add]
                  have hidx₂ : idx₂ < pacc.length := by
                    by_contra hge; exact hp0 (by rw [hpeq, hget_none idx₂ hge, smul_zero])
                  have hpb_nz : pacc.getD idx₂ 0 ≠ 0 := fun h0 => hp0 (by rw [hpeq, h0, smul_zero])
                  have hb_nz : β ≠ 0 := fun h0 => hp0 (by rw [hpeq, h0, zero_smul])
                  exact hOneSide β idx₂ hb_nz hidx₂ hpb_nz hpeq
                · by_cases hb0 : β = 0 ∨ pacc.getD idx₂ 0 = 0
                  · push Not at ha0
                    have hpeq : pnew = α • pacc.getD idx₁ 0 := by rw [hpnew_eq, hzr hb0, add_zero]
                    have hidx₁ : idx₁ < pacc.length := by_contra fun hge => ha0.2 (hget_none idx₁ hge)
                    exact hOneSide α idx₁ ha0.1 hidx₁ ha0.2 hpeq
                  · push Not at ha0 hb0
                    obtain ⟨⟨hanz, hpanz⟩, ⟨hbnz, hpbnz⟩⟩ := And.intro ha0 hb0
                    have hidx₁ : idx₁ < pacc.length := by_contra fun hge => hpanz (hget_none idx₁ hge)
                    have hidx₂ : idx₂ < pacc.length := by_contra fun hge => hpbnz (hget_none idx₂ hge)
                    cases hpl_a : (pacc.getD idx₁ 0).supp.toList with
                    | nil =>
                        exfalso; apply hpanz; ext S; by_contra hc
                        have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                        rw [hpl_a] at hm; cases hm
                    | cons S_a _ =>
                    cases hpl_b : (pacc.getD idx₂ 0).supp.toList with
                    | nil =>
                        exfalso; apply hpbnz; ext S; by_contra hc
                        have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                        rw [hpl_b] at hm; cases hm
                    | cons S_b _ =>
                    cases hpl_new : pnew.supp.toList with
                    | nil =>
                        exfalso; apply hp0; ext S; by_contra hc
                        have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hc)
                        rw [hpl_new] at hm; cases hm
                    | cons S₁ _ =>
                    have hSa : S_a ∈ (pacc.getD idx₁ 0).supp :=
                      Finset.mem_toList.mp (by rw [hpl_a]; exact List.mem_cons_self)
                    have hSb : S_b ∈ (pacc.getD idx₂ 0).supp :=
                      Finset.mem_toList.mp (by rw [hpl_b]; exact List.mem_cons_self)
                    have hS₁ : S₁ ∈ pnew.supp :=
                      Finset.mem_toList.mp (by rw [hpl_new]; exact List.mem_cons_self)
                    have hlk_eq : lazyLines.getD pacc.length [] =
                        ((pacc.getD idx₁ 0).supp.toList.map fun S =>
                          (S, α * (pacc.getD idx₁ 0).coeff S)) ++
                        ((pacc.getD idx₂ 0).supp.toList.map fun S =>
                          (S, β * (pacc.getD idx₂ 0).coeff S)) := by
                      have h1 := sqd_pcrLazyLinesAux_getD_append axioms pref (s :: rest) [] [] rfl
                      simp only [List.length_nil, Nat.zero_add] at h1
                      have hpacc_eq' : fourierMLPcLinesAux axioms [] pref = pacc := hpacc_eq.symm
                      have hlen_pf : (pcrLazyLinesAux axioms [] pref []).length = pacc.length := by
                        rw [hpacc_eq]
                        exact (sqd_pcrLazyLinesAux_spec axioms [] pref [] rfl
                          (fun _ h => by simp at h)).1
                      have hpref_len : pref.length = pacc.length := by
                        rw [hpacc_eq, fourierMLPcLines, sqd_mlLinesAux_length]; simp
                      dsimp only [lazyLines]
                      rw [hpref, ← hpref_len, h1, hpacc_eq', hpref_len,
                        sqd_pcrLazyLinesAux_getD_step axioms s rest pacc _ hlen_pf]
                      split_ifs
                      · exact absurd ‹_› hp0
                      · rw [hst]; dsimp only
                        split_ifs <;> first | exact absurd ‹_› hanz | exact absurd ‹_› hbnz | rfl
                    have hSa_lk : (S_a, α * (pacc.getD idx₁ 0).coeff S_a) ∈
                        lazyLines.getD pacc.length [] := by
                      rw [hlk_eq]; exact List.mem_append_left _
                        (List.mem_map.mpr ⟨S_a, Finset.mem_toList.mpr hSa, rfl⟩)
                    have hSb_lk : (S_b, β * (pacc.getD idx₂ 0).coeff S_b) ∈
                        lazyLines.getD pacc.length [] := by
                      rw [hlk_eq]; exact List.mem_append_right _
                        (List.mem_map.mpr ⟨S_b, Finset.mem_toList.mpr hSb, rfl⟩)
                    have hS₁_supp_ab : S₁ ∈ (pacc.getD idx₁ 0).supp ∨ S₁ ∈ (pacc.getD idx₂ 0).supp := by
                      rw [mem_supp_iff, hpnew_eq, add_coeff, smul_coeff, smul_coeff] at hS₁
                      by_contra hneither; push Not at hneither
                      have hc10 : (pacc.getD idx₁ 0).coeff S₁ = 0 := by
                        by_contra hnz; exact hneither.1 (mem_supp_iff.mpr hnz)
                      have hc20 : (pacc.getD idx₂ 0).coeff S₁ = 0 := by
                        by_contra hnz; exact hneither.2 (mem_supp_iff.mpr hnz)
                      rw [hc10, hc20, mul_zero, mul_zero, add_zero] at hS₁; exact hS₁ rfl
                    have hS₁_lk : ∃ c₁ : F, (S₁, c₁) ∈ lazyLines.getD pacc.length [] := by
                      rw [hlk_eq]
                      rcases hS₁_supp_ab with h1 | h2
                      · exact ⟨_, List.mem_append_left _
                          (List.mem_map.mpr ⟨S₁, Finset.mem_toList.mpr h1, rfl⟩)⟩
                      · exact ⟨_, List.mem_append_right _
                          (List.mem_map.mpr ⟨S₁, Finset.mem_toList.mpr h2, rfl⟩)⟩
                    obtain ⟨c₁, hS₁_mem⟩ := hS₁_lk
                    have hsd_ab : w (symmDiff S_a S_b) ≤ d := hq_pair hmem_lz hSa_lk hSb_lk
                    have hsd_1a : w (symmDiff S₁ S_a) ≤ d := hq_pair hmem_lz hS₁_mem hSa_lk
                    have hw_b : polyWeight w (sqdShiftHead (pacc.getD idx₂ 0)) ≤ d := by
                      rw [hp_prev_eq idx₂ hidx₂]; exact hshift_w idx₂ (lt_trans hidx₂ hk_lt)
                    have hpos_a := hpos idx₁ hidx₁
                    have hpos_b := hpos idx₂ hidx₂
                    let s1 := sqdAppendMulVars (F := F) (posMap.getD idx₂ 0) acc.length
                      (symmDiff S_a S_b).toList
                    let acc1 := fourierMLPcLinesAux axioms acc s1
                    have hok1 := happend_w_ok (posMap.getD idx₂ 0) acc (symmDiff S_a S_b)
                      (sqdShiftHead (pacc.getD idx₂ 0)) hpos_b.1 hpos_b.2 hacc hw_b hsd_ab
                    obtain ⟨idx_r, hidx_r_lt, hidx_r_val⟩ := hok1.2.1
                    have hr_val : acc1.getD idx_r 0 =
                        mono (symmDiff S_a S_b) * sqdShiftHead (pacc.getD idx₂ 0) := hidx_r_val
                    let pos_a := posMap.getD idx₁ 0
                    have hpos_a_lt1 : pos_a < acc1.length :=
                      lt_of_lt_of_le hpos_a.1 (sqd_mlLinesAux_length_ge axioms acc s1)
                    have hpos_a_val1 : acc1.getD pos_a 0 = sqdShiftHead (pacc.getD idx₁ 0) := by
                      rw [sqd_mlLinesAux_getD_lt axioms acc s1 pos_a hpos_a.1]; exact hpos_a.2
                    let qPoly := α • sqdShiftHead (pacc.getD idx₁ 0) +
                      β • (mono (symmDiff S_a S_b) * sqdShiftHead (pacc.getD idx₂ 0))
                    have hqPoly_eq : qPoly = mono S_a * pnew := by
                      have hsh_a : sqdShiftHead (pacc.getD idx₁ 0) =
                          mono S_a * pacc.getD idx₁ 0 := by
                        dsimp only [sqdShiftHead]; rw [hpl_a]
                      have hsh_b : sqdShiftHead (pacc.getD idx₂ 0) =
                          mono S_b * pacc.getD idx₂ 0 := by
                        dsimp only [sqdShiftHead]; rw [hpl_b]
                      dsimp only [qPoly]
                      rw [hsh_a, hsh_b, hpnew_eq, ← mono_mul_mono, mul_assoc (mono S_a) (mono S_b),
                        ← mul_assoc (mono S_b) (mono S_b), mono_mul_self, one_mul]
                      simp only [mul_add, Algebra.mul_smul_comm]
                    have hqPoly_ms : qPoly.msize ≤ π.size := by
                      rw [hqPoly_eq, msize_mono_mul]; exact hpnew_ms
                    have hqPoly_w : polyWeight w qPoly ≤ d := by
                      rw [hqPoly_eq]; apply Finset.sup_le; intro U hU; rw [supp_mono_mul] at hU
                      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
                      have hT_ab : T ∈ (pacc.getD idx₁ 0).supp ∨ T ∈ (pacc.getD idx₂ 0).supp := by
                        rw [mem_supp_iff, hpnew_eq, add_coeff, smul_coeff, smul_coeff] at hT
                        by_contra hnt; push Not at hnt
                        have hc10 : (pacc.getD idx₁ 0).coeff T = 0 := by
                          by_contra hnz; exact hnt.1 (mem_supp_iff.mpr hnz)
                        have hc20 : (pacc.getD idx₂ 0).coeff T = 0 := by
                          by_contra hnz; exact hnt.2 (mem_supp_iff.mpr hnz)
                        rw [hc10, hc20, mul_zero, mul_zero, add_zero] at hT; exact hT rfl
                      have hT_lk : ∃ cT : F, (T, cT) ∈ lazyLines.getD pacc.length [] := by
                        rw [hlk_eq]
                        rcases hT_ab with h1 | h2
                        · exact ⟨_, List.mem_append_left _
                            (List.mem_map.mpr ⟨T, Finset.mem_toList.mpr h1, rfl⟩)⟩
                        · exact ⟨_, List.mem_append_right _
                            (List.mem_map.mpr ⟨T, Finset.mem_toList.mpr h2, rfl⟩)⟩
                      obtain ⟨cT, hT_mem⟩ := hT_lk
                      exact hq_pair hmem_lz hSa_lk hT_mem
                    let s2 : FourierMLPCStep F n := .lincomb α pos_a β idx_r
                    let acc2 := acc1 ++ [qPoly]
                    have hacc2_eq : fourierMLPcLinesAux axioms acc1 [s2] = acc2 := by
                      dsimp only [acc2, s2, fourierMLPcLinesAux, fourierMLPcEvalStep]
                      rw [hpos_a_val1, hr_val]
                    have hacc2_w : ∀ r ∈ acc2, polyWeight w r ≤ D := fun r hr => by
                      rcases List.mem_append.mp hr with ha | hs
                      · exact hok1.1 r ha
                      · rw [List.mem_singleton.mp hs]; omega
                    let idx_q := acc1.length
                    let s3 := sqdAppendMulVars (F := F) idx_q acc2.length (symmDiff S₁ S_a).toList
                    have hok3 := happend_w_ok idx_q acc2 (symmDiff S₁ S_a) qPoly
                      (by simp [acc2, idx_q]) (by simp [acc2, idx_q]) hacc2_w hqPoly_w hsd_1a
                    refine ⟨s1 ++ [s2] ++ s3, ?_, ?_, ?_⟩
                    · rw [sqd_mlLinesAux_append, sqd_mlLinesAux_append]
                      change ∀ r ∈ fourierMLPcLinesAux axioms
                        (fourierMLPcLinesAux axioms acc1 [s2]) s3, polyWeight w r ≤ D
                      rw [hacc2_eq]; exact hok3.1
                    · rw [sqd_mlLinesAux_append, sqd_mlLinesAux_append]
                      have hms_b : (sqdShiftHead (pacc.getD idx₂ 0)).msize ≤ π.size := by
                        rw [sqd_msize_shiftHead]; exact hp_prev_ms idx₂ hidx₂
                      have hacc2_ms : (acc2.map msize).sum = (acc1.map msize).sum + qPoly.msize := by
                        simp [acc2, List.map_append, List.sum_append]
                      calc (fourierMLPcLinesAux axioms
                              (fourierMLPcLinesAux axioms acc1 [s2]) s3 |>.map msize).sum
                          = (fourierMLPcLinesAux axioms acc2 s3 |>.map msize).sum := by
                              rw [hacc2_eq]
                        _ ≤ (acc2.map msize).sum + n * qPoly.msize := hok3.2.2
                        _ = (acc1.map msize).sum + qPoly.msize + n * qPoly.msize := by
                              rw [hacc2_ms]
                        _ ≤ ((acc.map msize).sum + n * (sqdShiftHead (pacc.getD idx₂ 0)).msize) +
                              qPoly.msize + n * qPoly.msize :=
                              Nat.add_le_add_right (Nat.add_le_add_right hok1.2.2 _) _
                        _ ≤ ((acc.map msize).sum + n * π.size) + π.size + n * π.size :=
                              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
                                (Nat.mul_le_mul_left n hms_b) _) hqPoly_ms)
                                (Nat.mul_le_mul_left n hqPoly_ms)
                        _ ≤ (acc.map msize).sum + (2 * n + 3) * π.size := by
                              rw [Nat.add_assoc, Nat.add_assoc]
                              exact Nat.add_le_add_left
                                (by rw [← Nat.add_assoc]; exact sqd_size_two_mul_add_le n π.size) _
                    · obtain ⟨resIdx, hresLt, hresVal⟩ := hok3.2.1
                      rw [sqd_mlLinesAux_append, sqd_mlLinesAux_append]
                      change ∃ newPos < (fourierMLPcLinesAux axioms
                        (fourierMLPcLinesAux axioms acc1 [s2]) s3).length,
                        (fourierMLPcLinesAux axioms
                          (fourierMLPcLinesAux axioms acc1 [s2]) s3).getD newPos 0 =
                          sqdShiftHead pnew
                      rw [hacc2_eq]; refine ⟨resIdx, hresLt, ?_⟩
                      rw [hresVal, hqPoly_eq, ← mono_mul_mono, mul_assoc (mono S₁),
                        ← mul_assoc (mono S_a) (mono S_a), mono_mul_self, one_mul]
                      dsimp only [sqdShiftHead]; rw [hpl_new]
        obtain ⟨chunk, hchunk_w, hchunk_ms, newPos, hnewPos_lt, hnewPos_val⟩ := hstep_chunk
        let acc1 := fourierMLPcLinesAux axioms acc chunk
        let posMap' := posMap ++ [newPos]
        have hlen' : posMap'.length = pacc'.length := by simp [posMap', pacc', hlen]
        have hpos' : ∀ k < pacc'.length, posMap'.getD k 0 < acc1.length ∧
            acc1.getD (posMap'.getD k 0) 0 = sqdShiftHead (pacc'.getD k 0) := by
          intro k hk; dsimp only [posMap', pacc']
          rw [List.length_append, List.length_singleton] at hk
          simp only [List.getD_eq_getElem?_getD]
          by_cases hk0 : k < pacc.length
          · rw [List.getElem?_append_left (hlen ▸ hk0), List.getElem?_append_left hk0]
            have hp0' := hpos k hk0; simp only [List.getD_eq_getElem?_getD] at hp0'
            refine ⟨lt_of_lt_of_le hp0'.1 (sqd_mlLinesAux_length_ge axioms acc chunk), ?_⟩
            have hg := sqd_mlLinesAux_getD_lt axioms acc chunk (posMap[k]?.getD 0) hp0'.1
            simp only [List.getD_eq_getElem?_getD] at hg; rw [hg, hp0'.2]
          · have heq : k = pacc.length := by omega
            subst heq
            rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact ⟨hnewPos_lt, hnewPos_val⟩
        obtain ⟨restOut, hrest_w, hrest_ms, outPos, houtPos_len, houtPos_val⟩ :=
          ih pacc' acc1 posMap' ⟨pref ++ [s], hpref', hpacc'_eq⟩ hlen' hpos' hchunk_w
        refine ⟨chunk ++ restOut, ?_, ?_, outPos, ?_, ?_⟩
        · dsimp only [acc1] at hrest_w; rwa [sqd_mlLinesAux_append]
        · dsimp only [acc1] at hrest_ms
          rw [sqd_mlLinesAux_append, List.length_cons, Nat.succ_mul]; omega
        · simpa [pacc', fourierMLPcLinesAux] using houtPos_len
        · rw [sqd_mlLinesAux_append]; simpa [pacc', fourierMLPcLinesAux] using houtPos_val
  obtain ⟨outSteps, hout_w, hout_ms, outPos, _, houtPos_val⟩ :=
    hsim π.steps [] [] [] ⟨[], rfl, rfl⟩ rfl (fun _ h => by simp at h) (fun _ h => by cases h)
  have hall_ne : allLines ≠ [] := fun h0 => by
    have hl := π.last_one; dsimp only [allLines] at h0; rw [h0] at hl; simp at hl
  have hlast_idx : allLines.length - 1 < allLines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hall_ne) Nat.zero_lt_one
  have hlast_one : allLines.getD (allLines.length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_idx, Option.getD_some]
    have hgl : ∀ (xs : List (FourierMLPoly F n)) (h : xs.length - 1 < xs.length),
        xs.getLast? = some 1 → xs[xs.length - 1] = 1 := by
      intro xs
      induction xs with
      | nil => intro h; simp at h
      | cons hd tl ih =>
          cases tl with
          | nil => intro _ h1; simpa using h1
          | cons b ys => intro _ h1; exact ih (by simp) (by simpa using h1)
    exact hgl allLines hlast_idx π.last_one
  have hfinPos := houtPos_val (allLines.length - 1)
    (by simpa [allLines, fourierMLPcLines] using hlast_idx)
  let accOut := fourierMLPcLines axioms outSteps
  have hfin_val : accOut.getD (outPos.getD (allLines.length - 1) 0) 0 = 1 := by
    have h2 := hfinPos.2
    dsimp only [allLines, fourierMLPcLines] at hlast_one h2 ⊢
    rw [hlast_one, sqd_shiftHead_one] at h2; exact h2
  let finalSteps := outSteps ++ [.lincomb 1 (outPos.getD (allLines.length - 1) 0) 0 0]
  have hfinal_lines : fourierMLPcLines axioms finalSteps = accOut ++ [1] := by
    dsimp only [fourierMLPcLines, finalSteps, accOut]; rw [sqd_mlLinesAux_append]
    simp only [fourierMLPcLinesAux, fourierMLPcEvalStep, one_smul, zero_smul, add_zero]
    exact congrArg (accOut ++ [·]) (by simpa [accOut, fourierMLPcLines] using hfin_val)
  let π' : FourierPCRMLProof F axioms :=
    { steps := finalSteps, last_one := by rw [hfinal_lines, List.getLast?_concat] }
  have hw_fin : ∀ p ∈ fourierMLPcLines axioms π'.steps, polyWeight w p ≤ D := fun p hp => by
    dsimp only [π'] at hp; rw [hfinal_lines, List.mem_append, List.mem_singleton] at hp
    rcases hp with h0 | rfl
    · exact hout_w p h0
    · rw [hpw1]; exact Nat.zero_le _
  refine ⟨π', hw_fin, fun hd p hp => ?_, ?_⟩
  · have hD_eq : D = 2 * d := by dsimp only [D]; omega
    rw [← hD_eq]; exact hw_fin p hp
  · change (fourierMLPcLines axioms π'.steps |>.map msize).sum + 1 ≤
      π.steps.length * ((2 * n + 3) * π.size) + 2
    dsimp only [π']
    rw [hfinal_lines, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hm1 : (1 : FourierMLPoly F n).msize ≤ 1 := by
      have hs : (1 : FourierMLPoly F n).supp ⊆ {∅} := fun S hS => by
        rw [mem_supp_iff, one_coeff] at hS
        by_cases h0 : S = ∅; exact Finset.mem_singleton.mpr h0; simp [h0] at hS
      exact (Finset.card_le_card hs).trans (by simp)
    simp only [List.map_nil, List.sum_nil, Nat.zero_add] at hout_ms
    dsimp only [accOut, fourierMLPcLines]
    omega

/-- Concrete specialization of `pcr_qWeight_le_implies_weight_le_two_mul` to ordinary monomial
degree (`w := Finset.card`), additionally delivering the polynomial size bound. -/
theorem pcr_qDeg_with_size_bound {F : Type} [Field F] {n : Nat}
    {axioms : List (FourierMLPoly F n)} {d₀ d : Nat}
    (hax : ∀ f ∈ axioms, f.deg ≤ d₀) (π : FourierPCRMLProof F axioms) (hq : π.qDeg ≤ d) :
    ∃ π' : FourierPCRMLProof F axioms,
      π'.deg ≤ max (2 * d) (min (2 * d₀) (d + d₀)) ∧
      (d₀ ≤ d → π'.deg ≤ 2 * d) ∧
      π'.size ≤ π.steps.length * ((2 * n + 3) * π.size) + 2 := by
  have hqw : pcrQWeight Finset.card π ≤ d := by
    rw [pcrQWeight_le_iff]; intro S hS
    obtain ⟨c, hc⟩ := exists_mem_pcrQuadRep_of_mem_qSet hS
    exact le_trans (card_le_qDeg_of_mem_pcrQuadRep hc) hq
  obtain ⟨π', h1, h2, h3⟩ := pcr_qWeight_le_implies_weight_le_two_mul Finset.card
    Finset.card_empty (fun _ _ h => Finset.card_le_card h) (fun A B => by
      have h := sqd_symmDiff_card_two_inter A B; omega) hax π hqw
  refine ⟨π', ?_, fun hd => ?_, h3⟩
  · rw [FourierPCRMLProof.deg, sqd_foldl_max_le_iff]; exact h1
  · rw [FourierPCRMLProof.deg, sqd_foldl_max_le_iff]; exact h2 hd

/-- **Appendix A Naive-Max Counterexample (`sokolov_naive_max_deg_counterexample`):**
`p = Y_0 Y_1 Y_2 + Y_1 Y_2 Y_3 + Y_2 Y_3 Y_0 + Y_3 Y_0 Y_1 : FourierMLPoly ℚ 4` has degree `3`,
pairwise quadratic monomial symmetric differences of size at most `2`, and yet multiplying `p` by
any variable `var v` produces degree `4 > max 2 3` (refuting `[Sok20]`'s naive `max(d, d₀)` claim
and justifying `2 * max d d₀` in `Lemma 13`). -/
theorem sokolov_naive_max_deg_counterexample :
    let p : FourierMLPoly ℚ 4 :=
      mono {0, 1, 2} + mono {1, 2, 3} + mono {2, 3, 0} + mono {3, 0, 1}
    p.deg = 3 ∧
    (∀ S₁ ∈ p.supp, ∀ S₂ ∈ p.supp, (symmDiff S₁ S₂).card ≤ 2) ∧
    (∀ v : Fin 4, max 2 p.deg < (var v * p).deg) := by
  intro p
  have hp_coeff : ∀ S : Finset (Fin 4), p.coeff S =
      (if S = {0, 1, 2} then 1 else 0) + (if S = {1, 2, 3} then 1 else 0) +
      (if S = {2, 3, 0} then 1 else 0) + (if S = {3, 0, 1} then 1 else 0) := fun S => by
    simp [p]
  have hp_supp : p.supp = {{0, 1, 2}, {1, 2, 3}, {2, 3, 0}, {3, 0, 1}} := by
    have h01 : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
    have h02 : ({0, 1, 2} : Finset (Fin 4)) ≠ {2, 3, 0} := by decide
    have h03 : ({0, 1, 2} : Finset (Fin 4)) ≠ {3, 0, 1} := by decide
    have h12 : ({1, 2, 3} : Finset (Fin 4)) ≠ {2, 3, 0} := by decide
    have h13 : ({1, 2, 3} : Finset (Fin 4)) ≠ {3, 0, 1} := by decide
    have h23 : ({2, 3, 0} : Finset (Fin 4)) ≠ {3, 0, 1} := by decide
    ext S; rw [mem_supp_iff, hp_coeff]
    rcases eq_or_ne S {0, 1, 2} with rfl | h0
    · simp only [↓reduceIte, h01, h02, h03, add_zero]; norm_num
    rcases eq_or_ne S {1, 2, 3} with rfl | h1
    · simp only [h01.symm, ↓reduceIte, h12, h13, zero_add, add_zero]; norm_num
    rcases eq_or_ne S {2, 3, 0} with rfl | h2
    · simp only [h02.symm, h12.symm, ↓reduceIte, h23, zero_add, add_zero]; norm_num
    rcases eq_or_ne S {3, 0, 1} with rfl | h3
    · simp only [h03.symm, h13.symm, h23.symm, ↓reduceIte, zero_add]; norm_num
    simp [h0, h1, h2, h3]
  have hdeg : p.deg = 3 := by dsimp only [deg]; rw [hp_supp]; decide
  refine ⟨hdeg, fun S₁ h₁ S₂ h₂ => ?_, fun v => ?_⟩
  · rw [hp_supp] at h₁ h₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;> decide
  · rw [hdeg]
    have h4 : (Finset.univ : Finset (Fin 4)) ∈ (var v * p).supp := by
      rw [var, supp_mono_mul, Finset.mem_image]
      refine ⟨Finset.univ \ {v}, ?_, ?_⟩
      · rw [hp_supp]; revert v; decide
      · ext i; by_cases hiv : i = v <;> simp [hiv]
    have hle := Finset.le_sup (f := Finset.card) h4
    change (Finset.univ : Finset (Fin 4)).card ≤ (var v * p).deg at hle
    rw [Finset.card_fin] at hle; omega

end WeightedLemma13

/-! ## Section 4: Deterministic Finite-Matching Counting Proof of `Lemma 7` -/

section Lemma7Counting

/-- Pair index `(π⁻¹ l).val / 2 : Fin m` assigning `l : Fin (2 * m)` to its matched gadget slot
under matching permutation `π : Equiv.Perm (Fin (2 * m))`. -/
def pairIdx {m : Nat} (π : Equiv.Perm (Fin (2 * m))) (l : Fin (2 * m)) : Fin m :=
  ⟨(π.symm l).val / 2, by have := (π.symm l).isLt; omega⟩

/-- Clustered monomial image under `f : Fin (2 * m) → Fin m`: indices `r : Fin m` whose preimage
inside `T` has odd cardinality (`Y_r^2 = 1` cancels even buckets). -/
noncomputable def oddParityImage {m : Nat} (f : Fin (2 * m) → Fin m)
    (T : Finset (Fin (2 * m))) : Finset (Fin m) :=
  Finset.univ.filter fun r => (T.filter fun l => f l = r).card % 2 = 1

/-- Finite set of permutations `π : Equiv.Perm (Fin (2 * m))` under which `T` survives on every
clustered gadget index (`oddParityImage (pairIdx π) T = Finset.univ`). -/
noncomputable def badPerms {m : Nat} (T : Finset (Fin (2 * m))) :
    Finset (Equiv.Perm (Fin (2 * m))) :=
  Finset.univ.filter fun π => oddParityImage (pairIdx π) T = Finset.univ

private def sqdEvenIdx {m : Nat} (r : Fin m) : Fin (2 * m) := ⟨2 * r.val, by omega⟩
private def sqdOddIdx {m : Nat} (r : Fin m) : Fin (2 * m) := ⟨2 * r.val + 1, by omega⟩

private theorem sqd_pairIdx_even {m : Nat} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    pairIdx π (π (sqdEvenIdx r)) = r := by
  apply Fin.ext; simp only [pairIdx, sqdEvenIdx, Equiv.symm_apply_apply]; omega

private theorem sqd_pairIdx_odd {m : Nat} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    pairIdx π (π (sqdOddIdx r)) = r := by
  apply Fin.ext; simp only [pairIdx, sqdOddIdx, Equiv.symm_apply_apply]; omega

private theorem sqd_pairIdx_eq_iff {m : Nat} (π : Equiv.Perm (Fin (2 * m)))
    (l : Fin (2 * m)) (r : Fin m) :
    pairIdx π l = r ↔ l = π (sqdEvenIdx r) ∨ l = π (sqdOddIdx r) := by
  constructor
  · intro h; have hv := congrArg Fin.val h; dsimp only [pairIdx] at hv
    have htwo : (π.symm l).val = 2 * r.val ∨ (π.symm l).val = 2 * r.val + 1 := by omega
    rcases htwo with h0 | h1
    · left; have heq : π.symm l = sqdEvenIdx r := Fin.ext h0; rw [← heq, Equiv.apply_symm_apply]
    · right; have heq : π.symm l = sqdOddIdx r := Fin.ext h1; rw [← heq, Equiv.apply_symm_apply]
  · rintro (rfl | rfl)
    · exact sqd_pairIdx_even π r
    · exact sqd_pairIdx_odd π r

private theorem sqd_filter_pairIdx_card_one {m : Nat} (π : Equiv.Perm (Fin (2 * m)))
    (T : Finset (Fin (2 * m))) (hbad : π ∈ badPerms T) (r : Fin m) :
    (T.filter fun l => pairIdx π l = r).card = 1 ∧
      (π (sqdEvenIdx r) ∈ T ↔ π (sqdOddIdx r) ∉ T) := by
  rw [badPerms, Finset.mem_filter] at hbad
  have hodd : (T.filter fun l => pairIdx π l = r).card % 2 = 1 := by
    have hr := hbad.2 ▸ Finset.mem_univ r; rw [oddParityImage, Finset.mem_filter] at hr; exact hr.2
  have hsub : T.filter (fun l => pairIdx π l = r) ⊆ {π (sqdEvenIdx r), π (sqdOddIdx r)} := by
    intro l hl; rw [Finset.mem_filter] at hl
    rcases (sqd_pairIdx_eq_iff π l r).mp hl.2 with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hne : π (sqdEvenIdx r) ≠ π (sqdOddIdx r) := by
    intro h; have h1 := congrArg Fin.val (π.injective h)
    dsimp only [sqdEvenIdx, sqdOddIdx] at h1; omega
  have hle2 : (T.filter fun l => pairIdx π l = r).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hne])
  have hcard1 : (T.filter fun l => pairIdx π l = r).card = 1 := by omega
  refine ⟨hcard1, ?_⟩
  constructor
  · intro he ho
    have hboth : {π (sqdEvenIdx r), π (sqdOddIdx r)} ⊆ T.filter (fun l => pairIdx π l = r) := by
      intro l hl; rw [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he, sqd_pairIdx_even π r⟩
      · exact Finset.mem_filter.mpr ⟨ho, sqd_pairIdx_odd π r⟩
    have hc2 : 2 ≤ (T.filter fun l => pairIdx π l = r).card :=
      calc 2 = ({π (sqdEvenIdx r), π (sqdOddIdx r)} : Finset (Fin (2 * m))).card :=
          (Finset.card_pair hne).symm
        _ ≤ (T.filter fun l => pairIdx π l = r).card := Finset.card_le_card hboth
    omega
  · intro hno; by_contra he0
    have h0 : T.filter (fun l => pairIdx π l = r) = ∅ := by
      ext l; rw [Finset.mem_filter]; constructor
      · rintro ⟨hlT, hpr⟩
        rcases (sqd_pairIdx_eq_iff π l r).mp hpr with rfl | rfl
        · exact absurd hlT he0
        · exact absurd hlT hno
      · intro h; cases h
    rw [h0, Finset.card_empty] at hcard1; omega

/-- If `T.card ≠ m`, then no permutation preserves all `m` gadget pairs (`badPerms T = ∅`). -/
theorem badPerms_eq_empty_of_card_ne {m : Nat} {T : Finset (Fin (2 * m))} (hne : T.card ≠ m) :
    badPerms T = ∅ := by
  ext π; simp only [Finset.notMem_empty, iff_false]; intro hbad
  have hpart : T = (Finset.univ : Finset (Fin m)).biUnion fun r => T.filter (fun l => pairIdx π l = r) := by
    ext l; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hl; exact ⟨pairIdx π l, hl, rfl⟩
    · rintro ⟨_, hl, _⟩; exact hl
  have hcard : T.card = ∑ r : Fin m, (T.filter fun l => pairIdx π l = r).card := by
    nth_rw 1 [hpart]; rw [Finset.card_biUnion]
    intro r₁ _ r₂ _ h12; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro l hl1 hl2
    rw [Finset.mem_filter] at hl1 hl2; exact h12 (hl1.2.symm.trans hl2.2)
  have hsum : ∑ r : Fin m, (T.filter fun l => pairIdx π l = r).card = m := by
    calc ∑ r : Fin m, (T.filter fun l => pairIdx π l = r).card
        = ∑ _r : Fin m, 1 := Finset.sum_congr rfl fun r _ =>
          (sqd_filter_pairIdx_card_one π T hbad r).1
      _ = m := by simp
  exact hne (hcard.trans hsum)

/-- When `T.card = m`, every surviving matching injects into
`(Fin m → Bool) × Equiv.Perm (Fin m) × Equiv.Perm (Fin m)`, bounding
`(badPerms T).card ≤ 2 ^ m * (m.factorial * m.factorial)`. -/
theorem badPerms_card_le_of_card_eq {m : Nat} {T : Finset (Fin (2 * m))} (hT : T.card = m) :
    (badPerms T).card ≤ 2 ^ m * (m.factorial * m.factorial) := by
  let Tc := (Finset.univ : Finset (Fin (2 * m))) \ T
  have hTc : Tc.card = m := by
    dsimp only [Tc]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT]
    omega
  let eT : {x : Fin (2 * m) // x ∈ T} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])
  let eTc : {x : Fin (2 * m) // x ∈ Tc} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc])
  let pickIn : badPerms T → Fin m → {x : Fin (2 * m) // x ∈ T} := fun π r =>
    if h : π.1 (sqdEvenIdx r) ∈ T then ⟨π.1 (sqdEvenIdx r), h⟩
    else ⟨π.1 (sqdOddIdx r), by
      have hiff := (sqd_filter_pairIdx_card_one π.1 T π.2 r).2
      by_contra hno; exact h (hiff.mpr hno)⟩
  let pickOut : badPerms T → Fin m → {x : Fin (2 * m) // x ∈ Tc} := fun π r =>
    if h : π.1 (sqdEvenIdx r) ∈ T then ⟨π.1 (sqdOddIdx r), Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun ho => (sqd_filter_pairIdx_card_one π.1 T π.2 r).2.mp h ho⟩⟩
    else ⟨π.1 (sqdEvenIdx r), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hpickIn_pair : ∀ π r, pairIdx π.1 (pickIn π r).1 = r := fun π r => by
    dsimp only [pickIn]; split_ifs
    · exact sqd_pairIdx_even π.1 r
    · exact sqd_pairIdx_odd π.1 r
  have hpickOut_pair : ∀ π r, pairIdx π.1 (pickOut π r).1 = r := fun π r => by
    dsimp only [pickOut]; split_ifs
    · exact sqd_pairIdx_odd π.1 r
    · exact sqd_pairIdx_even π.1 r
  let encode : badPerms T → (Fin m → Bool) × Equiv.Perm (Fin m) × Equiv.Perm (Fin m) := fun π =>
    (fun r => decide (π.1 (sqdEvenIdx r) ∈ T),
     Equiv.ofBijective (fun r => eT (pickIn π r)) ((Fintype.bijective_iff_injective_and_card _).mpr
       ⟨fun r₁ r₂ heq => by
         have h1 := eT.injective heq
         have h2 := congrArg (fun z : {x : Fin (2 * m) // x ∈ T} => pairIdx π.1 z.1) h1
         simpa [hpickIn_pair] using h2, by simp⟩),
     Equiv.ofBijective (fun r => eTc (pickOut π r)) ((Fintype.bijective_iff_injective_and_card _).mpr
       ⟨fun r₁ r₂ heq => by
         have h1 := eTc.injective heq
         have h2 := congrArg (fun z : {x : Fin (2 * m) // x ∈ Tc} => pairIdx π.1 z.1) h1
         simpa [hpickOut_pair] using h2, by simp⟩))
  have hinj : Function.Injective encode := by
    intro p1 p2 heq
    have hbool : ∀ r, (p1.1 (sqdEvenIdx r) ∈ T) ↔ (p2.1 (sqdEvenIdx r) ∈ T) := fun r => by
      have h := congrFun (congrArg Prod.fst heq) r
      exact decide_eq_decide.mp h
    have hin : ∀ r, (pickIn p1 r).1 = (pickIn p2 r).1 := fun r => by
      have h := congrArg (fun z => (z.2.1 r)) heq
      change eT (pickIn p1 r) = eT (pickIn p2 r) at h
      exact congrArg Subtype.val (eT.injective h)
    have hout : ∀ r, (pickOut p1 r).1 = (pickOut p2 r).1 := fun r => by
      have h := congrArg (fun z => (z.2.2 r)) heq
      change eTc (pickOut p1 r) = eTc (pickOut p2 r) at h
      exact congrArg Subtype.val (eTc.injective h)
    apply Subtype.ext; ext k
    let r : Fin m := ⟨k.val / 2, by omega⟩
    have hkeo : k = sqdEvenIdx r ∨ k = sqdOddIdx r := by
      have h : k.val = 2 * r.val ∨ k.val = 2 * r.val + 1 := by dsimp only [r]; omega
      rcases h with h0 | h1; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext h1)
    by_cases he1 : p1.1 (sqdEvenIdx r) ∈ T
    · have he2 : p2.1 (sqdEvenIdx r) ∈ T := (hbool r).mp he1
      have hev_eq : p1.1 (sqdEvenIdx r) = p2.1 (sqdEvenIdx r) := by
        have h := hin r; dsimp only [pickIn] at h; simpa [he1, he2] using h
      have hodd_eq : p1.1 (sqdOddIdx r) = p2.1 (sqdOddIdx r) := by
        have h := hout r; dsimp only [pickOut] at h; simpa [he1, he2] using h
      rcases hkeo with hke | hke
      · rw [hke]; exact congrArg Fin.val hev_eq
      · rw [hke]; exact congrArg Fin.val hodd_eq
    · have he2 : p2.1 (sqdEvenIdx r) ∉ T := fun h => he1 ((hbool r).mpr h)
      have hev_eq : p1.1 (sqdEvenIdx r) = p2.1 (sqdEvenIdx r) := by
        have h := hout r; dsimp only [pickOut] at h; simpa [he1, he2] using h
      have hodd_eq : p1.1 (sqdOddIdx r) = p2.1 (sqdOddIdx r) := by
        have h := hin r; dsimp only [pickIn] at h; simpa [he1, he2] using h
      rcases hkeo with hke | hke
      · rw [hke]; exact congrArg Fin.val hev_eq
      · rw [hke]; exact congrArg Fin.val hodd_eq
  have hle := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_perm, Fintype.card_fin] using hle

private theorem sqd_lemma7_arith (m : Nat) (hm : 3 ≤ m) :
    4 ^ m * (2 ^ m * (m.factorial * m.factorial)) ≤ 3 ^ m * (2 * m).factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => decide
  | succ k ih =>
      have hk : 3 ≤ k + 3 := by omega
      have ih' := ih hk
      let m₀ := k + 3
      have hm₀ : 3 ≤ m₀ := hk
      change 4 ^ (m₀ + 1) * (2 ^ (m₀ + 1) * ((m₀ + 1).factorial * (m₀ + 1).factorial)) ≤
        3 ^ (m₀ + 1) * (2 * (m₀ + 1)).factorial
      have h1 : 4 ^ (m₀ + 1) * (2 ^ (m₀ + 1) * ((m₀ + 1).factorial * (m₀ + 1).factorial)) =
          (8 * (m₀ + 1) * (m₀ + 1)) * (4 ^ m₀ * (2 ^ m₀ * (m₀.factorial * m₀.factorial))) := by
        rw [Nat.pow_succ 4 m₀, Nat.pow_succ 2 m₀, Nat.factorial_succ m₀]; ring
      have h2 : 8 * (m₀ + 1) * (m₀ + 1) ≤ 3 * (2 * m₀ + 2) * (2 * m₀ + 1) := by nlinarith [hm₀]
      have h3 : (3 * (2 * m₀ + 2) * (2 * m₀ + 1)) * (3 ^ m₀ * (2 * m₀).factorial) =
          3 ^ (m₀ + 1) * (2 * (m₀ + 1)).factorial := by
        have hfac : (2 * (m₀ + 1)).factorial =
            (2 * m₀ + 2) * (2 * m₀ + 1) * (2 * m₀).factorial := by
          rw [show 2 * (m₀ + 1) = (2 * m₀ + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]; ring
        rw [hfac, Nat.pow_succ 3 m₀]; ring
      calc 4 ^ (m₀ + 1) * (2 ^ (m₀ + 1) * ((m₀ + 1).factorial * (m₀ + 1).factorial))
          = (8 * (m₀ + 1) * (m₀ + 1)) * (4 ^ m₀ * (2 ^ m₀ * (m₀.factorial * m₀.factorial))) := h1
        _ ≤ (8 * (m₀ + 1) * (m₀ + 1)) * (3 ^ m₀ * (2 * m₀).factorial) :=
            Nat.mul_le_mul_left _ ih'
        _ ≤ (3 * (2 * m₀ + 2) * (2 * m₀ + 1)) * (3 ^ m₀ * (2 * m₀).factorial) :=
            Nat.mul_le_mul_right _ h2
        _ = 3 ^ (m₀ + 1) * (2 * (m₀ + 1)).factorial := h3

/-- **Deterministic Single-Edge Clustering Counting (`Lemma 7`):**
for every `3 ≤ m` (`ℓ = 2 * m ≥ 6`) and every monomial subset `T : Finset (Fin (2 * m))`,
at most a `(3 / 4) ^ m` fraction of all `(2 * m)!` matchings keep all `m` clustered bits in `T`:
`4 ^ m * (badPerms T).card ≤ 3 ^ m * (2 * m).factorial`. -/
theorem lemma7_single_counting {m : Nat} (hm : 3 ≤ m) (T : Finset (Fin (2 * m))) :
    4 ^ m * (badPerms T).card ≤ 3 ^ m * (2 * m).factorial := by
  by_cases hT : T.card = m
  · exact le_trans (Nat.mul_le_mul_left _ (badPerms_card_le_of_card_eq hT)) (sqd_lemma7_arith m hm)
  · rw [badPerms_eq_empty_of_card_ne hT, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _

private def sqdF16 : ((Fin 2 → Bool) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) →
    Equiv.Perm (Fin 4)
  | (w, a, b) =>
      let mkPerm : Fin 4 → Fin 4 := fun k =>
        let r : Fin 2 := ⟨k.val / 2, by omega⟩
        let inBit : Fin 4 := ⟨(a r).val, by omega⟩
        let outBit : Fin 4 := ⟨(b r).val + 2, by omega⟩
        if k.val % 2 = 0 then (if w r then inBit else outBit) else (if w r then outBit else inBit)
      let invPerm : Fin 4 → Fin 4 := fun y =>
        if h : y.val < 2 then
          let r := a.symm ⟨y.val, h⟩
          if w r then ⟨2 * r.val, by omega⟩ else ⟨2 * r.val + 1, by omega⟩
        else
          let r := b.symm ⟨y.val - 2, by omega⟩
          if w r then ⟨2 * r.val + 1, by omega⟩ else ⟨2 * r.val, by omega⟩
      { toFun := mkPerm
        invFun := invPerm
        left_inv := fun k => by
          dsimp only [mkPerm, invPerm]
          fin_cases k <;> apply Fin.ext
          · cases hw : w 0 <;>
              simp [hw, (a 0).isLt, show ¬ (b 0).val + 2 < 2 by omega]
          · cases hw : w 0 <;>
              simp [hw, (a 0).isLt, show ¬ (b 0).val + 2 < 2 by omega]
          · cases hw : w 1 <;>
              simp [hw, (a 1).isLt, show ¬ (b 1).val + 2 < 2 by omega]
          · cases hw : w 1 <;>
              simp [hw, (a 1).isLt, show ¬ (b 1).val + 2 < 2 by omega]
        right_inv := fun y => by
          dsimp only [mkPerm, invPerm]
          fin_cases y <;> apply Fin.ext
          · cases hw : w (a.symm 0) <;>
              simp [hw, show (2 * (a.symm 0).val) / 2 = (a.symm 0).val by omega,
                show (2 * (a.symm 0).val + 1) / 2 = (a.symm 0).val by omega,
                show (2 * (a.symm 0).val) % 2 = 0 by omega,
                show (2 * (a.symm 0).val + 1) % 2 = 1 by omega]
          · cases hw : w (a.symm 1) <;>
              simp [hw, show (2 * (a.symm 1).val) / 2 = (a.symm 1).val by omega,
                show (2 * (a.symm 1).val + 1) / 2 = (a.symm 1).val by omega,
                show (2 * (a.symm 1).val) % 2 = 0 by omega,
                show (2 * (a.symm 1).val + 1) % 2 = 1 by omega]
          · cases hw : w (b.symm 0) <;>
              simp [hw, show (2 * (b.symm 0).val) / 2 = (b.symm 0).val by omega,
                show (2 * (b.symm 0).val + 1) / 2 = (b.symm 0).val by omega,
                show (2 * (b.symm 0).val) % 2 = 0 by omega,
                show (2 * (b.symm 0).val + 1) % 2 = 1 by omega]
          · cases hw : w (b.symm 1) <;>
              simp [hw, show (2 * (b.symm 1).val) / 2 = (b.symm 1).val by omega,
                show (2 * (b.symm 1).val + 1) / 2 = (b.symm 1).val by omega,
                show (2 * (b.symm 1).val) % 2 = 0 by omega,
                show (2 * (b.symm 1).val + 1) % 2 = 1 by omega] }

private theorem sqdF16_even (w : Fin 2 → Bool) (a b : Equiv.Perm (Fin 2)) (r : Fin 2) :
    sqdF16 (w, a, b) (sqdEvenIdx r) =
      if w r then ⟨(a r).val, by omega⟩ else ⟨(b r).val + 2, by omega⟩ := by
  fin_cases r <;> rfl

private theorem sqdF16_odd (w : Fin 2 → Bool) (a b : Equiv.Perm (Fin 2)) (r : Fin 2) :
    sqdF16 (w, a, b) (sqdOddIdx r) =
      if w r then ⟨(b r).val + 2, by omega⟩ else ⟨(a r).val, by omega⟩ := by
  fin_cases r <;> rfl

/-- **Concrete `m = 2` (`ℓ = 4`) Counterexample to `Lemma 7` Without `6 ≤ ℓ` Guard:**
at `m = 2` and `T = {0, 1} : Finset (Fin 4)`, `16` of the `24` matchings survive on both pairs,
so `4 ^ 2 * 16 = 256 > 216 = 3 ^ 2 * 4!` (justifying `3 ≤ m` / `6 ≤ ℓ`). -/
theorem lemma7_m2_counterexample :
    let T : Finset (Fin 4) := {0, 1}
    T.card = 2 ∧ 3 ^ 2 * (4).factorial < 4 ^ 2 * (badPerms (m := 2) T).card := by
  intro T
  have hcard : T.card = 2 := by decide
  have h16_mem : ∀ z, sqdF16 z ∈ badPerms (m := 2) T := by
    rintro ⟨w, a, b⟩
    rw [badPerms, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    ext r; simp only [oddParityImage, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hfilt : T.filter (fun l => pairIdx (sqdF16 (w, a, b)) l = r) =
        {⟨(a r).val, by omega⟩} := by
      ext l; rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hlT, hpr⟩
        rcases (sqd_pairIdx_eq_iff (sqdF16 (w, a, b)) l r).mp hpr with rfl | rfl
        · rw [sqdF16_even] at hlT ⊢
          by_cases hwr : w r
          · simp [hwr]
          · simp only [hwr, Bool.false_eq_true, ↓reduceIte] at hlT
            exfalso
            have hlt : (⟨(b r).val + 2, by omega⟩ : Fin 4).val < 2 := by
              rcases Finset.mem_insert.mp hlT with h | h
              · rw [h]; decide
              · rw [Finset.mem_singleton.mp h]; decide
            dsimp at hlt; omega
        · rw [sqdF16_odd] at hlT ⊢
          by_cases hwr : w r
          · simp only [hwr, ↓reduceIte] at hlT
            exfalso
            have hlt : (⟨(b r).val + 2, by omega⟩ : Fin 4).val < 2 := by
              rcases Finset.mem_insert.mp hlT with h | h
              · rw [h]; decide
              · rw [Finset.mem_singleton.mp h]; decide
            dsimp at hlt; omega
          · simp [hwr]
      · intro hl; subst hl
        refine ⟨?_, ?_⟩
        · have h01 : (⟨(a r).val, by omega⟩ : Fin 4) = 0 ∨
              (⟨(a r).val, by omega⟩ : Fin 4) = 1 := by
            have halt := (a r).isLt
            rcases Nat.lt_succ_iff_lt_or_eq.mp halt with h0 | h1
            · left; exact Fin.ext (by dsimp; omega)
            · right; exact Fin.ext (by dsimp; omega)
          rcases h01 with h | h <;> rw [h] <;> decide
        · cases hwr : w r
          · have h1 := sqdF16_odd w a b r; simp only [hwr, Bool.false_eq_true, ↓reduceIte] at h1
            rw [← h1]; exact sqd_pairIdx_odd (sqdF16 (w, a, b)) r
          · have h1 := sqdF16_even w a b r; simp only [hwr, ↓reduceIte] at h1
            rw [← h1]; exact sqd_pairIdx_even (sqdF16 (w, a, b)) r
    rw [hfilt, Finset.card_singleton]
  have hf16_inj : Function.Injective sqdF16 := by
    rintro ⟨w₁, a₁, b₁⟩ ⟨w₂, a₂, b₂⟩ heq
    have hev : ∀ r : Fin 2, sqdF16 (w₁, a₁, b₁) (sqdEvenIdx (m := 2) r) =
        sqdF16 (w₂, a₂, b₂) (sqdEvenIdx (m := 2) r) :=
      fun r => congrFun (congrArg DFunLike.coe heq) (sqdEvenIdx (m := 2) r)
    have hod : ∀ r : Fin 2, sqdF16 (w₁, a₁, b₁) (sqdOddIdx (m := 2) r) =
        sqdF16 (w₂, a₂, b₂) (sqdOddIdx (m := 2) r) :=
      fun r => congrFun (congrArg DFunLike.coe heq) (sqdOddIdx (m := 2) r)
    have hw_eq : w₁ = w₂ := by
      ext r; have hk := hev r; rw [sqdF16_even, sqdF16_even] at hk
      cases h1 : w₁ r <;> cases h2 : w₂ r <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      · exfalso; have hk' := congrArg Fin.val hk; dsimp at hk'; omega
      · exfalso; have hk' := congrArg Fin.val hk; dsimp at hk'; omega
    subst hw_eq
    have ha_eq : a₁ = a₂ := by
      ext r; cases h1 : w₁ r
      · have hk := hod r; rw [sqdF16_odd, sqdF16_odd] at hk
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hk
        exact (by have hk' := congrArg Fin.val hk; dsimp at hk'; exact hk')
      · have hk := hev r; rw [sqdF16_even, sqdF16_even] at hk
        simp only [h1, ↓reduceIte] at hk
        exact (by have hk' := congrArg Fin.val hk; dsimp at hk'; exact hk')
    have hb_eq : b₁ = b₂ := by
      ext r; cases h1 : w₁ r
      · have hk := hev r; rw [sqdF16_even, sqdF16_even] at hk
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hk
        have hk' := congrArg Fin.val hk; dsimp at hk'; omega
      · have hk := hod r; rw [sqdF16_odd, sqdF16_odd] at hk
        simp only [h1, ↓reduceIte] at hk
        have hk' := congrArg Fin.val hk; dsimp at hk'; omega
    rw [ha_eq, hb_eq]
  have h16_le : 16 ≤ (badPerms (m := 2) T).card := by
    have hcard_dom : Fintype.card ((Fin 2 → Bool) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) = 16 := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_perm, Fintype.card_fin]; decide
    have hle := Fintype.card_le_of_injective
      (fun z => (⟨sqdF16 z, h16_mem z⟩ : badPerms (m := 2) T))
      (fun _ _ h => hf16_inj (congrArg Subtype.val h))
    simpa [hcard_dom] using hle
  refine ⟨hcard, ?_⟩
  have hfac4 : (4).factorial = 24 := by decide
  rw [hfac4]; omega

/-- **Deterministic Multi-Edge Product Counting (`Lemma 7` across `K` distinct coordinates):**
for any finite edge index type `ι`, any injective coordinate selector `J : Fin K → ι`, any family
of monomial slices `T : Fin K → Finset (Fin (2 * m))`, and any `3 ≤ m`, the set of matching
families keeping all `m` clustered bits on every coordinate `J k` has cardinality bounded by:
`4 ^ (m * K) * badTuples.card ≤ 3 ^ (m * K) * ((2 * m).factorial) ^ Fintype.card ι`. -/
theorem lemma7_multi_edge_counting {ι : Type} [Fintype ι] [DecidableEq ι]
    {m K : Nat} (hm : 3 ≤ m) (J : Fin K → ι) (hJ : Function.Injective J)
    (T : Fin K → Finset (Fin (2 * m))) :
    4 ^ (m * K) * ((Finset.univ : Finset (ι → Equiv.Perm (Fin (2 * m)))).filter fun σ =>
      ∀ k : Fin K, oddParityImage (pairIdx (σ (J k))) (T k) = Finset.univ).card ≤
      3 ^ (m * K) * ((2 * m).factorial) ^ Fintype.card ι := by
  let badTuples := (Finset.univ : Finset (ι → Equiv.Perm (Fin (2 * m)))).filter fun σ =>
    ∀ k : Fin K, oddParityImage (pairIdx (σ (J k))) (T k) = Finset.univ
  let box : ι → Finset (Equiv.Perm (Fin (2 * m))) := fun i =>
    if h : ∃ k : Fin K, J k = i then badPerms (T (Classical.choose h)) else Finset.univ
  have hsub : badTuples ⊆ Fintype.piFinset box := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [Fintype.mem_piFinset]
    intro i; dsimp only [box]; split_ifs with h
    · have hk : J (Classical.choose h) = i := Classical.choose_spec h
      rw [badPerms, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [hk] using hσ.2 (Classical.choose h)⟩
    · exact Finset.mem_univ _
  let img := (Finset.univ : Finset (Fin K)).image J
  have himg_card : img.card = K := by
    dsimp only [img]; rw [Finset.card_image_of_injective _ hJ, Finset.card_fin]
  have hK_le : K ≤ Fintype.card ι := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective J hJ
  have hrest_card : (Finset.univ \ img).card = Fintype.card ι - K := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ img), Finset.card_univ, himg_card]
  have hcard_box : (Fintype.piFinset box).card =
      (∏ k : Fin K, (badPerms (T k)).card) *
        ((2 * m).factorial) ^ (Fintype.card ι - K) := by
    rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ img)]
    have hprod_img : ∏ i ∈ img, (box i).card = ∏ k : Fin K, (badPerms (T k)).card := by
      dsimp only [img]; rw [Finset.prod_image (fun a _ b _ hab => hJ hab)]
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [box]; split_ifs with h
      · have hk : Classical.choose h = k := hJ (Classical.choose_spec h)
        rw [hk]
      · exact absurd ⟨k, rfl⟩ h
    have hprod_rest : ∏ i ∈ Finset.univ \ img, (box i).card =
        ((2 * m).factorial) ^ (Fintype.card ι - K) := by
      calc ∏ i ∈ Finset.univ \ img, (box i).card
          = ∏ _i ∈ Finset.univ \ img, (2 * m).factorial := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hnin : ¬ ∃ k : Fin K, J k = i := by
              rintro ⟨k, rfl⟩
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
            dsimp only [box]
            by_cases h : ∃ k : Fin K, J k = i
            · exact absurd h hnin
            · simp [h, Fintype.card_perm]
        _ = ((2 * m).factorial) ^ (Finset.univ \ img).card := Finset.prod_const _
        _ = ((2 * m).factorial) ^ (Fintype.card ι - K) := by rw [hrest_card]
    rw [mul_comm, hprod_img, hprod_rest]
  have hpow4 : 4 ^ (m * K) = ∏ _k : Fin K, 4 ^ m := by
    rw [Finset.prod_const, Finset.card_fin, Nat.pow_mul]
  have hpow3 : 3 ^ (m * K) = ∏ _k : Fin K, 3 ^ m := by
    rw [Finset.prod_const, Finset.card_fin, Nat.pow_mul]
  have hfac_prod : ∏ _k : Fin K, (3 ^ m * (2 * m).factorial) =
      3 ^ (m * K) * ((2 * m).factorial) ^ K := by
    rw [Finset.prod_mul_distrib, hpow3]
    congr 1
    simp [Finset.prod_const]
  have hprod_le : ∏ k : Fin K, (4 ^ m * (badPerms (T k)).card) ≤
      ∏ _k : Fin K, (3 ^ m * (2 * m).factorial) :=
    Finset.prod_le_prod fun k _ => lemma7_single_counting hm (T k)
  calc 4 ^ (m * K) * badTuples.card
      ≤ 4 ^ (m * K) * (Fintype.piFinset box).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ = (4 ^ (m * K) * ∏ k : Fin K, (badPerms (T k)).card) *
          ((2 * m).factorial) ^ (Fintype.card ι - K) := by rw [hcard_box]; ring
    _ = (∏ k : Fin K, (4 ^ m * (badPerms (T k)).card)) *
          ((2 * m).factorial) ^ (Fintype.card ι - K) := by
        rw [hpow4, Finset.prod_mul_distrib]
    _ ≤ (∏ _k : Fin K, (3 ^ m * (2 * m).factorial)) *
          ((2 * m).factorial) ^ (Fintype.card ι - K) := Nat.mul_le_mul_right _ hprod_le
    _ = 3 ^ (m * K) * (((2 * m).factorial) ^ K * ((2 * m).factorial) ^ (Fintype.card ι - K)) := by
        rw [hfac_prod]; ring
    _ = 3 ^ (m * K) * ((2 * m).factorial) ^ Fintype.card ι := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hK_le]

end Lemma7Counting

end PNP.FourierSplitQuadDegreeCore
