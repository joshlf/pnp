/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SyntacticMultilinearCalculusCore
import PNP.RazTzameretMultilinearPHPProof
import PNP.AC0FregeTseitinSeparations
import PNP.ExpanderCNFProofComplexityAtlas
import PNP.RazPermanentDeterminantMultilinearLB
import PNP.BerkowitzNC2DeterminantCore

/-!
# Extension-Free Syntactic Multilinear Refutations of `Tseitin` / Expander CNFs & Separations

This module develops extension-free polynomial-size syntactic multilinear calculus (`fMC_F`)
refutations of Tseitin tautologies and boundary-expander linear-system CNFs, together with
unconditional proof-complexity separations and algebraic circuit barriers:

1. **Characteristic-Matched `AlgNS` Lifting (`Section 1`):**
   - Compiles explicit `ZMod 2` / `ZMod 3` algebraic Nullstellensatz refutations into any ring
     satisfying `(2 : F) = 0` or `(3 : F) = 0`, yielding polynomial-size `fMC_F` refutations of
     `benSassonTseitin n`, `expanderMod2CNF n`, and `expanderMod3CNF n`.
2. **Characteristic-Free `{±1}`-Product Cancellation (`Section 2`):**
   - Derives `∏_{v ∈ vs} (1 - 2 * X_v) = (-1)^{b}` directly from `parityClausesAux vs b` inside
     `fMC_F` without extension variables, and cancels bounded-size shared variable sets across
     rows via `mulVarMLLine` (`X_v^2 = X_v`) and `disjMulLine`, yielding polynomial-size
     extension-free `fMC_F` refutations of `benSassonTseitin n` and `expanderMod2CNF n` over every
     field `[Field F]`.
3. **Unconditional Proof-Complexity Separations (`Section 3`):**
   - `dagRes_strictly_below_fmc_all_fields`: `DAGRes ⊊_p fMC_F` over every field `F`.
   - `pcr_cannot_p_simulate_fmc_of_two_ne_zero`: `PCR_F` and `PC_F` require exponential size on
     `expanderMod2CNF n` whenever `(2 : F) ≠ 0`, while `fMC_F` is polynomial-size.
   - `ac0Frege_cannot_p_simulate_fmc_all_fields` and `ac0Frege_vs_fmc_php_separation`: depth-`d`
     `AC⁰`-Frege cannot `p`-simulate `fMC_F` on `benSassonTseitin` (and incurs `2^{n^{ε}}` vs.
     quasipolynomial / polynomial size on `phpCNF`).
4. **Raz Partial-Derivative Rank Barrier vs. Berkowitz `VNC² ⊆ VP` (`Section 4`):**
   - Connects Raz's unconditional `n^{⌊log₂ n⌋ / 256}` lower bound on syntactic multilinear
     formulas computing `detPoly F n` directly to `SynMultilinearForm`, contrasting against
     Berkowitz's division-free `O(n^5)`-size, `O(log² n)`-depth circuits in `InVNC2 ⊆ InVP`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MultilinearTseitinAndSeparations

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.AC02FregeWRPBarrier (AC0BoundedProof ac0FregeSystem rowSupport f2LinearSystemCNF)
open PNP.ABSRWGenerator (explicitExpanderMat explicitExpanderMat_rowWeight_le_8)
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates exp_dominates_poly)
open PNP.AC0FregeTseitinCore
open PNP.AC0FregePHPLowerBound (natRoot natRoot_pow_le natRoot_ge_of_pow_le ac0_frege_php_exponential_lower_bound
  ac0_frege_php_exp_lower_bound_of_pow ac0_frege_php_superpoly_lower_bound)
open PNP.AC0FregeTseitinSeparations (StrictPSimulates ac0Frege_tseitin_exponential_lower_bound
  ac0Frege_tseitin_hilbert_lower_bound ac0PKFrege_p_simulates_ac0Frege)
open PNP.BoundaryExpanderKCNFCore
open PNP.BSWWidthSizeAndExpanderRes (expanderMod2CNF_dagRes_lower_bound)
open PNP.AlgebraicProofCore (polySize clausePoly litPoly polySize_add_le polySize_mul_le
  AlgNSRefutation algNSCNFSystem pcCNFSystem pcrCNFSystem boolAssign)
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.AlekhnovichRazborovExpanderPC
open PNP.ExtendedFregeTFNPWitnessing (f2Dot)
open PNP.AlgebraicNaturalProofsCore (flatMatIdx)
open PNP.MultilinearFormulaAndLogProdCore (MultilinearFormula detPoly permPoly)
open PNP.RazPermanentDeterminantMultilinearLB (razThreshold qParam rParam
  raz_det_multilinear_formula_lb_explicit raz_det_multilinear_formula_n_pow_log_n
  raz_det_multilinear_formula_superpoly_lb)
open PNP.BerkowitzNC2Determinant (InVNC2 berkowitzDetCirc
  berkowitzDetCirc_computes_det det_in_log2_depth_vp)
open PNP.IdealProofSystem (InVP)
open PNP.MultilinearCircuitVsFormulaAtlas (detFamily)
open PNP.SyntacticMultilinearCalculusCore
open PNP.RazTzameretMultilinearPHPCore
  (disjMulList sumForms sumForms_vars_subset sumForms_size_le
   sumFormsDisjMulLeft sumFormsDisjMulLeft_size_le
   sumFormsCongr sumFormsCongr_size_le synML_size_refl synML_size_symm synML_size_trans
   synML_size_congrSmul synML_size_congrAdd synML_size_congrDisjMul
   synML_size_addAssoc synML_size_addNeg synML_size_oneSmul synML_size_mulComm
   synML_size_mulAssoc synML_size_oneMul synML_size_mulOne synML_size_addZero
   synML_size_zeroMul synML_size_smulMulRight synML_size_rightDistrib
   synML_size_leftDistrib synML_size_addFourSwap)
open PNP.RazTzameretMultilinearPHPProof (fmc_quasipoly_php_all_rings raz_tzameret_php_poly_of_infinite)

/-! ## Section 1: Characteristic-Matched `ZMod 2` / `ZMod 3` Lifting into `fMC_F` -/

-- Explicit ring homomorphism `ZMod 2 →+* F` whenever `(2 : F) = 0`.
private def zmod2ToRing {F : Type} [CommRing F] (h2 : (2 : F) = 0) : ZMod 2 →+* F where
  toFun x := if x = 0 then 0 else 1
  map_one' := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10]
  map_mul' x y := by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;>
      simp [h10]
  map_zero' := by simp
  map_add' x y := by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h2' : (1 : F) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
    rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl
    · simp
    · simp [h10]
    · simp [h10]
    · simp [h10, h11]; exact h2'.symm

-- Explicit ring homomorphism `ZMod 3 →+* F` whenever `(3 : F) = 0`.
private def zmod3ToRing {F : Type} [CommRing F] (h3 : (3 : F) = 0) : ZMod 3 →+* F where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else 2
  map_one' := by
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp [h10]
  map_mul' x y := by
    have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have h22m : (2 : ZMod 3) * 2 = 1 := by decide
    have h4eq : (2 : F) * 2 = 1 := by
      have hsub : (2 : F) * 2 - 1 = 3 := by ring
      rw [h3] at hsub
      exact sub_eq_zero.mp hsub
    rcases hz3 x with rfl | rfl | rfl <;> rcases hz3 y with rfl | rfl | rfl <;>
      simp [h10, h20, h21, h22m, h4eq]
  map_zero' := by simp
  map_add' x y := by
    have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have h11a : (1 : ZMod 3) + 1 = 2 := by decide
    have h12a : (1 : ZMod 3) + 2 = 0 := by decide
    have h21a : (2 : ZMod 3) + 1 = 0 := by decide
    have h22a : (2 : ZMod 3) + 2 = 1 := by decide
    have h12F : (1 : F) + 2 = 0 := by
      have h : (1 : F) + 2 = 3 := by ring
      rw [h, h3]
    have h21F : (2 : F) + 1 = 0 := by
      have h : (2 : F) + 1 = 3 := by ring
      rw [h, h3]
    have h22F : (2 : F) + 2 = 1 := by
      have h : (2 : F) + 2 - 1 = 3 := by ring
      rw [h3] at h
      exact sub_eq_zero.mp h
    rcases hz3 x with rfl | rfl | rfl <;> rcases hz3 y with rfl | rfl | rfl <;>
      simp [h10, h20, h21, h11a, h12a, h21a, h22a, h12F, h21F, h22F]
    · ring

-- Polynomial size only decreases when mapping coefficients along a ring homomorphism.
private theorem polySize_map_le {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (φ : R →+* S) (p : MvPolynomial (Fin n) R) : polySize (MvPolynomial.map φ p) ≤ polySize p :=
  Finset.card_le_card (MvPolynomial.support_map_subset φ p)

-- Mapping `clausePoly R c` along `φ : R →+* S` yields `clausePoly S c`.
private theorem map_clausePoly_eq {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (φ : R →+* S) (c : Clause n) : MvPolynomial.map φ (clausePoly R c) = clausePoly S c := by
  induction c with
  | nil => simp [clausePoly]
  | cons l ls ih =>
      simp only [clausePoly, List.map_cons, List.prod_cons] at ih ⊢
      rw [map_mul, ih]
      congr 1
      dsimp only [litPoly]
      cases l.sign <;> simp

-- Map an `AlgNSRefutation` along any ring homomorphism `φ : R →+* S` without increasing size.
private noncomputable def mapAlgNSRefutation {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
    (π : AlgNSRefutation R axioms) : AlgNSRefutation S (axioms.map (MvPolynomial.map φ)) where
  axPolys := π.axPolys.map (MvPolynomial.map φ)
  axLen := by simp [π.axLen]
  boolPolys := fun i => MvPolynomial.map φ (π.boolPolys i)
  sum_eq_one := by
    have hsum := congrArg (MvPolynomial.map φ) π.sum_eq_one
    rw [map_add, map_one, map_sum, map_sum] at hsum
    rw [← hsum]
    congr 1
    · rw [Fin.sum_univ_def, Fin.sum_univ_def]
      refine congrArg List.sum (List.ext_getElem (by simp) fun k hk1 hk2 => ?_)
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, map_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_sub, map_pow, MvPolynomial.map_X]

private theorem mapAlgNSRefutation_size_le {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
    (π : AlgNSRefutation R axioms) : (mapAlgNSRefutation φ π).size ≤ π.size := by
  dsimp only [AlgNSRefutation.size, mapAlgNSRefutation]
  refine Nat.succ_le_succ (Nat.add_le_add ?_ ?_)
  · let axS := π.axPolys.map (MvPolynomial.map φ)
    let axiomsS := axioms.map (MvPolynomial.map φ)
    have hlen1 : axS.length = axioms.length := by simp [axS, π.axLen]
    have hlen2 : axiomsS.length = axioms.length := by simp [axiomsS]
    have hsum_map : (∑ j : Fin axiomsS.length,
        polySize (axS[j.val]'(by omega)) * polySize axiomsS[j.val]) =
        ∑ k : Fin axioms.length,
          polySize (MvPolynomial.map φ (π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt))) *
            polySize (MvPolynomial.map φ axioms[k.val]) := by
      refine Fintype.sum_equiv (Fin.castOrderIso hlen2).toEquiv _ _ fun j => ?_
      dsimp only [axS, axiomsS]
      simp [List.getElem_map]
    change (∑ j : Fin axiomsS.length,
        polySize (axS[j.val]'(by omega)) * polySize axiomsS[j.val]) ≤
      ∑ k : Fin axioms.length,
        polySize (π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)) * polySize axioms[k.val]
    rw [hsum_map]
    exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul (polySize_map_le φ _) (polySize_map_le φ _)
  · refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.mul_le_mul_right 2 (polySize_map_le φ _)

-- Cast an `AlgNSRefutation` along an equality of axiom lists without changing `.size`.
private noncomputable def castAlgNSRefutation {F : Type} [CommRing F] {n : Nat}
    {ax₁ ax₂ : List (MvPolynomial (Fin n) F)} (h : ax₁ = ax₂) (π : AlgNSRefutation F ax₁) :
    AlgNSRefutation F ax₂ where
  axPolys := π.axPolys
  axLen := by rw [← h, π.axLen]
  boolPolys := π.boolPolys
  sum_eq_one := by subst h; exact π.sum_eq_one

private theorem castAlgNSRefutation_size_eq {F : Type} [CommRing F] {n : Nat}
    {ax₁ ax₂ : List (MvPolynomial (Fin n) F)} (h : ax₁ = ax₂) (π : AlgNSRefutation F ax₁) :
    (castAlgNSRefutation h π).size = π.size := by
  subst h; rfl

-- Map CNF polynomial axioms via `mapAlgNSRefutation` so types match `cnf.map (clausePoly F)`.
private noncomputable def algNS_lift_from_zmod {R F : Type} [CommRing R] [CommRing F]
    (φ : R →+* F) {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) :
    { π' : AlgNSRefutation F (cnf.map (clausePoly F)) // π'.size ≤ π.size } :=
  have heq : (cnf.map (clausePoly R)).map (MvPolynomial.map φ) = cnf.map (clausePoly F) := by
    rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    exact map_clausePoly_eq φ c
  ⟨castAlgNSRefutation heq (mapAlgNSRefutation φ π), by
    rw [castAlgNSRefutation_size_eq]; exact mapAlgNSRefutation_size_le φ π⟩

-- Sum of `clausePoly (ZMod 2)` over `parityClausesAux vs target`.
private theorem zmod2_parityClauses_sum {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool),
      ((parityClausesAux vs target).map (clausePoly (ZMod 2))).sum =
        (vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum +
          (if target then 1 else 0)
  | [], target => by cases target <;> simp [parityClausesAux, clausePoly]
  | v :: vs, target => by
      dsimp only [parityClausesAux]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have hmap_mul : ∀ (s : Bool) (cs : CNF n),
          (cs.map (clausePoly (ZMod 2) ∘ fun c => ⟨v, s⟩ :: c)).sum =
            litPoly (ZMod 2) ⟨v, s⟩ * (cs.map (clausePoly (ZMod 2))).sum := by
        intro s cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
            rw [List.map_cons, List.sum_cons, Function.comp_apply]
            have hc_eq : clausePoly (ZMod 2) (⟨v, s⟩ :: c) =
                litPoly (ZMod 2) ⟨v, s⟩ * clausePoly (ZMod 2) c := by
              simp [clausePoly]
            rw [hc_eq, List.map_cons, List.sum_cons, ih, mul_add]
      rw [hmap_mul false, hmap_mul true, zmod2_parityClauses_sum vs (!target),
        zmod2_parityClauses_sum vs target]
      dsimp only [litPoly]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have h2zero : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
        change ((2 : Nat) : MvPolynomial (Fin n) (ZMod 2)) = 0
        rw [← map_natCast MvPolynomial.C 2]
        have hz : ((2 : Nat) : ZMod 2) = 0 := by decide
        rw [hz, map_zero]
      cases target
      · change MvPolynomial.X v *
              ((vs.map MvPolynomial.X).sum + (1 : MvPolynomial (Fin n) (ZMod 2))) +
            (1 - MvPolynomial.X v) * ((vs.map MvPolynomial.X).sum + 0) =
          (MvPolynomial.X v + (vs.map MvPolynomial.X).sum) + 0
        ring
      · change MvPolynomial.X v * ((vs.map MvPolynomial.X).sum + 0) +
            (1 - MvPolynomial.X v) *
              ((vs.map MvPolynomial.X).sum + (1 : MvPolynomial (Fin n) (ZMod 2))) =
          (MvPolynomial.X v + (vs.map MvPolynomial.X).sum) + 1
        rw [← sub_eq_zero]
        calc (MvPolynomial.X v * ((vs.map MvPolynomial.X).sum + 0) +
                (1 - MvPolynomial.X v) *
                  ((vs.map MvPolynomial.X).sum + (1 : MvPolynomial (Fin n) (ZMod 2)))) -
              ((MvPolynomial.X v + (vs.map MvPolynomial.X).sum) + 1)
            = -(2 * MvPolynomial.X v) := by ring
          _ = 0 := by rw [h2zero]; ring

-- Every edge `e` contributes `2 * X_e = 0` to `∑_v (incEdges G v).map X |>.sum` over `ZMod 2`.
private theorem zmod2_sum_incEdges_X_eq_zero (G : TseitinGraph) :
    ((List.finRange G.numV).map fun v =>
      ((incEdges G v).map (MvPolynomial.X : Fin G.numE → MvPolynomial (Fin G.numE) (ZMod 2))).sum).sum = 0 := by
  have h1 : ∀ v : Fin G.numV,
      ((incEdges G v).map (MvPolynomial.X : Fin G.numE → MvPolynomial (Fin G.numE) (ZMod 2))).sum =
      ∑ e : Fin G.numE,
        if (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v then MvPolynomial.X e else 0 := by
    intro v
    dsimp only [incEdges]
    have hfilt : ∀ (p : Fin G.numE → Bool) (l : List (Fin G.numE)),
        ((l.filter p).map (MvPolynomial.X : Fin G.numE → MvPolynomial (Fin G.numE) (ZMod 2))).sum =
        (l.map fun e => if p e = true then MvPolynomial.X e
          else (0 : MvPolynomial (Fin G.numE) (ZMod 2))).sum := by
      intro p l
      induction l with
      | nil => rfl
      | cons e es ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          cases hpe : p e <;> simp [ih]
    rw [hfilt (fun e => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v)) (List.finRange G.numE)]
    let rhsFun : Fin G.numE → MvPolynomial (Fin G.numE) (ZMod 2) := fun e =>
      if (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v then MvPolynomial.X e else 0
    have hmap : ((List.finRange G.numE).map fun e =>
        if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = true then MvPolynomial.X e
        else (0 : MvPolynomial (Fin G.numE) (ZMod 2))) =
        (List.finRange G.numE).map rhsFun := by
      refine List.map_congr_left fun e _ => ?_
      simp only [rhsFun, decide_eq_true_eq, Bool.or_eq_true]
    rw [hmap]
    exact (Fin.sum_univ_def rhsFun).symm
  rw [← Fin.sum_univ_def]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hne := G.no_self_loop e
  have hsplit : (∑ v : Fin G.numV,
      if (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v
      then (MvPolynomial.X e : MvPolynomial (Fin G.numE) (ZMod 2)) else 0) =
      (∑ v : Fin G.numV,
        if v = (G.endpoints e).1 then (MvPolynomial.X e : MvPolynomial (Fin G.numE) (ZMod 2)) else 0) +
      (∑ v : Fin G.numV,
        if v = (G.endpoints e).2 then (MvPolynomial.X e : MvPolynomial (Fin G.numE) (ZMod 2)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1v : v = (G.endpoints e).1 <;> by_cases h2v : v = (G.endpoints e).2
    · exact False.elim (hne (h1v.symm.trans h2v))
    · have h2ne : (G.endpoints e).1 ≠ (G.endpoints e).2 := hne
      simp only [h1v, true_or, ↓reduceIte, h2ne, add_zero]
    · have h1ne : (G.endpoints e).2 ≠ (G.endpoints e).1 := hne.symm
      simp only [h2v, or_true, ↓reduceIte, h1ne, zero_add]
    · have h1ne : (G.endpoints e).1 ≠ v := Ne.symm h1v
      have h2ne : (G.endpoints e).2 ≠ v := Ne.symm h2v
      simp only [h1v, h2v, h1ne, h2ne, or_self, ↓reduceIte, add_zero]
  rw [hsplit]
  have hs1 : (∑ v : Fin G.numV,
      if v = (G.endpoints e).1 then (MvPolynomial.X e : MvPolynomial (Fin G.numE) (ZMod 2)) else 0) =
      MvPolynomial.X e := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hs2 : (∑ v : Fin G.numV,
      if v = (G.endpoints e).2 then (MvPolynomial.X e : MvPolynomial (Fin G.numE) (ZMod 2)) else 0) =
      MvPolynomial.X e := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hs1, hs2, ← two_mul]
  have h2z : (2 : MvPolynomial (Fin G.numE) (ZMod 2)) = 0 := by
    change ((2 : Nat) : MvPolynomial (Fin G.numE) (ZMod 2)) = 0
    rw [← map_natCast MvPolynomial.C 2]
    have hz : ((2 : Nat) : ZMod 2) = 0 := by decide
    rw [hz, map_zero]
  rw [h2z, zero_mul]

-- Sum of `(if f v then 1 else 0) : ZMod 2` equals `if xorList f ... then 1 else 0`.
private theorem zmod2_sum_bool_eq_xor {k m : Nat} (f : Fin m → Bool) :
    ((List.finRange m).map fun v => if f v then (1 : MvPolynomial (Fin k) (ZMod 2)) else 0).sum =
      if xorList f (List.finRange m) then 1 else 0 := by
  suffices hgen : ∀ l : List (Fin m),
      (l.map fun v => if f v then (1 : MvPolynomial (Fin k) (ZMod 2)) else 0).sum =
        if xorList f l then 1 else 0 from hgen (List.finRange m)
  intro l
  induction l with
  | nil => simp [xorList]
  | cons v vs ih =>
      rw [List.map_cons, List.sum_cons, ih]
      dsimp only [xorList]
      have h2z : (2 : MvPolynomial (Fin k) (ZMod 2)) = 0 := by
        change ((2 : Nat) : MvPolynomial (Fin k) (ZMod 2)) = 0
        rw [← map_natCast MvPolynomial.C 2]
        have hz : ((2 : Nat) : ZMod 2) = 0 := by decide
        rw [hz, map_zero]
      by_cases hfv : f v = true <;> by_cases hxv : xorList f vs = true <;> simp [hfv, hxv]
      calc (1 : MvPolynomial (Fin k) (ZMod 2)) + 1 = 2 := by ring
        _ = 0 := h2z

-- Zipping an all-ones multiplier list over mapped clauses equals the sum of clauses.
private theorem zipWith_ones_mul_eq_sum {R : Type} [CommRing R] {N : Nat} :
    ∀ (ps : List (MvPolynomial (Fin N) R)),
      (List.zipWith (· * ·) (ps.map fun _ => (1 : MvPolynomial (Fin N) R)) ps).sum = ps.sum
  | [] => rfl
  | p :: ps => by
      rw [List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.sum_cons,
        one_mul, zipWith_ones_mul_eq_sum ps]

-- Helper rewriting finite indexed sums into `List.zipWith`.
private theorem fin_sum_getElem_zip_aux {α β γ : Type} [AddCommMonoid γ] (f : α → β → γ) :
    ∀ (m : Nat) (l₁ : List α) (l₂ : List β) (hl₁ : l₁.length = m) (hl₂ : l₂.length = m),
      (∑ j : Fin m, f (l₁[j.val]'(hl₁ ▸ j.isLt)) (l₂[j.val]'(hl₂ ▸ j.isLt))) =
        (List.zipWith f l₁ l₂).sum
  | 0, [], [], _, _ => by simp
  | 0, _ :: _, _, h, _ => by simp at h
  | 0, _, _ :: _, _, h => by simp at h
  | _ + 1, [], _, h, _ => by simp at h
  | _ + 1, _, [], _, h => by simp at h
  | m + 1, a :: as, b :: bs, h1, h2 => by
      have h1' : as.length = m := by simpa using h1
      have h2' : bs.length = m := by simpa using h2
      rw [Fin.sum_univ_succ, List.zipWith_cons_cons, List.sum_cons]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      congr 1
      exact fin_sum_getElem_zip_aux f m as bs h1' h2'

private theorem fin_sum_getElem_zip {α β γ : Type} [AddCommMonoid γ] (f : α → β → γ)
    (l₁ : List α) (l₂ : List β) (hlen : l₁.length = l₂.length) :
    (∑ j : Fin l₂.length, f (l₁[j.val]'(by rw [hlen]; exact j.isLt)) (l₂[j.val]'j.isLt)) =
      (List.zipWith f l₁ l₂).sum :=
  fin_sum_getElem_zip_aux f l₂.length l₁ l₂ hlen rfl

-- Bound `polySize (clausePoly R c) ≤ 2 ^ c.length` for arbitrary `CommRing R`.
private theorem polySize_clausePoly_le_two_pow {R : Type} [CommRing R] {N : Nat} (c : Clause N) :
    polySize (clausePoly R c) ≤ 2 ^ c.length := by
  induction c with
  | nil =>
      have h1 : polySize (clausePoly R ([] : Clause N)) ≤ 1 := by
        simp only [clausePoly, List.map_nil, List.prod_nil, polySize]
        exact Finset.card_le_one.mpr fun a ha b hb => by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at ha hb
          split_ifs at ha with ha0 <;> [split_ifs at hb with hb0; exact absurd rfl ha] <;>
            [exact ha0.symm.trans hb0; exact absurd rfl hb]
      exact le_trans h1 (by simp)
  | cons l ls ih =>
      have hcons : clausePoly R (l :: ls) = litPoly R l * clausePoly R ls := by simp [clausePoly]
      rw [hcons, List.length_cons, Nat.pow_succ']
      have hl : polySize (litPoly R l) ≤ 2 := by
        have hX : polySize (MvPolynomial.X l.var : MvPolynomial (Fin N) R) ≤ 1 := by
          dsimp only [polySize]
          exact Finset.card_le_one.mpr fun a ha b hb => by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha hb
            split_ifs at ha with ha0 <;> [split_ifs at hb with hb0; exact absurd rfl ha] <;>
              [exact ha0.symm.trans hb0; exact absurd rfl hb]
        have h1 : polySize (1 : MvPolynomial (Fin N) R) ≤ 1 := by
          dsimp only [polySize]
          exact Finset.card_le_one.mpr fun a ha b hb => by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at ha hb
            split_ifs at ha with ha0 <;> [split_ifs at hb with hb0; exact absurd rfl ha] <;>
              [exact ha0.symm.trans hb0; exact absurd rfl hb]
        dsimp only [litPoly]
        split_ifs
        · rw [sub_eq_add_neg]
          refine le_trans (polySize_add_le _ _) ?_
          dsimp only [polySize]
          rw [MvPolynomial.support_neg]
          exact Nat.add_le_add h1 hX
        · exact le_trans hX (by omega)
      exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hl ih)

-- General `ZMod 2` sum over all parity clauses of any Tseitin graph `G` with `totalCharge G charge = true`.
private theorem zmod2_tseitin_sum_eq_one (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (htot : totalCharge G charge = true) :
    ((tseitinCNF G charge).map (clausePoly (ZMod 2))).sum = 1 := by
  dsimp only [tseitinCNF]
  have hfl : ((List.finRange G.numV).flatMap fun v : Fin G.numV =>
      parityClausesAux (incEdges G v) (charge v)).map (clausePoly (ZMod 2)) =
      (List.finRange G.numV).flatMap fun v : Fin G.numV =>
        (parityClausesAux (incEdges G v) (charge v)).map (clausePoly (ZMod 2)) := by
    simp only [List.map_flatMap]
  have hsum_flat : ∀ (g : Fin G.numV → List (MvPolynomial (Fin G.numE) (ZMod 2)))
      (l : List (Fin G.numV)),
      (l.flatMap g).sum = (l.map fun v => (g v).sum).sum := by
    intro g l
    induction l with
    | nil => rfl
    | cons v vs ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
  rw [hfl, hsum_flat]
  have hmap : ((List.finRange G.numV).map fun v : Fin G.numV =>
        ((parityClausesAux (incEdges G v) (charge v)).map (clausePoly (ZMod 2))).sum) =
      ((List.finRange G.numV).map fun v : Fin G.numV =>
        ((incEdges G v).map MvPolynomial.X).sum +
        (if charge v then (1 : MvPolynomial (Fin G.numE) (ZMod 2)) else 0)) :=
    List.map_congr_left fun v _ => zmod2_parityClauses_sum (incEdges G v) (charge v)
  rw [hmap]
  have hsplit : ∀ (l : List (Fin G.numV)),
      (l.map fun v => ((incEdges G v).map MvPolynomial.X).sum +
        (if charge v then (1 : MvPolynomial (Fin G.numE) (ZMod 2)) else 0)).sum =
      (l.map fun v => ((incEdges G v).map MvPolynomial.X).sum).sum +
      (l.map fun v => if charge v then (1 : MvPolynomial (Fin G.numE) (ZMod 2)) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons v vs ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, ih]
        abel
  rw [hsplit, zmod2_sum_incEdges_X_eq_zero G, zmod2_sum_bool_eq_xor]
  dsimp only [totalCharge] at htot
  rw [htot, zero_add]
  rfl

-- General clause-count bound for any degree-`≤ 3` Tseitin graph `G`.
private theorem tseitinCNF_length_le_eight (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hdeg : ∀ v : Fin G.numV, (incEdges G v).length ≤ 3) :
    (tseitinCNF G charge).length ≤ 8 * G.numV := by
  dsimp only [tseitinCNF]
  have hflat : ∀ l : List (Fin G.numV),
      (l.flatMap fun v => parityClausesAux (incEdges G v) (charge v)).length ≤ 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons v vs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := parityClausesAux_length_le_pow (incEdges G v) (charge v)
        have hpow8 : 2 ^ (incEdges G v).length ≤ 8 :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hdeg v)) (by decide)
        omega
  simpa [List.length_finRange] using hflat (List.finRange G.numV)

/-- **Explicit `O(n²)` `ZMod 2` `AlgNSRefutation` of `benSassonTseitin n` (`n ≥ 1`):**
All-ones clause multipliers sum every vertex parity block modulo `2`, canceling edge variables
across endpoints and leaving `totalCharge = 1`. -/
theorem benSassonTseitin_zmod2_algNS_poly (n : Nat) (hn : 1 ≤ n) :
    ∃ π : AlgNSRefutation (ZMod 2) ((benSassonTseitin n).map (clausePoly (ZMod 2))),
      π.size ≤ 1025 * (n + 2) ^ 2 := by
  let axioms := (benSassonTseitin n).map (clausePoly (ZMod 2))
  let π : AlgNSRefutation (ZMod 2) axioms :=
    { axPolys := axioms.map fun _ => 1
      axLen := by simp
      boolPolys := fun _ => 0
      sum_eq_one := by
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        rw [fin_sum_getElem_zip (· * ·) (axioms.map fun _ => 1) axioms (by simp),
          zipWith_ones_mul_eq_sum]
        exact zmod2_tseitin_sum_eq_one (benSassonGraph n) (benSassonCharge n)
          (benSassonCharge_total_true hn) }
  refine ⟨π, ?_⟩
  dsimp only [AlgNSRefutation.size, π]
  have h0_sz : polySize (0 : MvPolynomial (Fin (bsNumE n)) (ZMod 2)) = 0 := by simp [polySize]
  have h1_sz : polySize (1 : MvPolynomial (Fin (bsNumE n)) (ZMod 2)) ≤ 1 := by
    dsimp only [polySize]
    exact Finset.card_le_one.mpr fun a ha b hb => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at ha hb
      split_ifs at ha with ha0 <;> [split_ifs at hb with hb0; exact absurd rfl ha] <;>
        [exact ha0.symm.trans hb0; exact absurd rfl hb]
  simp only [h0_sz, Nat.zero_mul, Finset.sum_const_zero, add_zero]
  rw [fin_sum_getElem_zip (fun p f => polySize p * polySize f) (axioms.map fun _ => 1) axioms (by simp)]
  have hbd : ∀ cs : CNF (bsNumE n), (∀ c ∈ cs, c.length ≤ 3) →
      (List.zipWith (fun p f => polySize p * polySize f)
        ((cs.map (clausePoly (ZMod 2))).map fun _ => (1 : MvPolynomial (Fin (bsNumE n)) (ZMod 2)))
        (cs.map (clausePoly (ZMod 2)))).sum ≤ 8 * cs.length := by
    intro cs
    induction cs with
    | nil => intro _; simp
    | cons c cs ih =>
        intro hc
        rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons]
        have hcl : polySize (clausePoly (ZMod 2) c) ≤ 8 :=
          le_trans (polySize_clausePoly_le_two_pow c)
            (Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hc c List.mem_cons_self)) (by decide))
        have hhd : polySize (1 : MvPolynomial (Fin (bsNumE n)) (ZMod 2)) *
            polySize (clausePoly (ZMod 2) c) ≤ 8 :=
          le_trans (Nat.mul_le_mul h1_sz hcl) (by omega)
        have htl := ih fun d hd => hc d (List.mem_cons_of_mem c hd)
        omega
  have hsum_le := hbd (benSassonTseitin n) (benSassonTseitin_width_le n)
  have hlen : (benSassonTseitin n).length ≤ 8 * (bsNumV n) :=
    tseitinCNF_length_le_eight (benSassonGraph n) (benSassonCharge n) (benSassonGraph_degree_le_three n)
  have hV : bsNumV n ≤ 2 * (n + 2) ^ 2 := by
    dsimp only [bsNumV]
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  dsimp only [axioms] at hsum_le ⊢
  have h1f : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
  omega

/-- **Polynomial `fMC_F` Refutation of `expanderMod2CNF n` when `(2 : F) = 0`:**
Over every nontrivial commutative ring `F` of characteristic `2`, `expanderMod2CNF n` has an
extension-free `fMC_F` refutation of polynomial size in `n + 2`. -/
theorem fmc_expanderMod2_poly_char2 {F : Type} [CommRing F] [Nontrivial F] (h2 : (2 : F) = 0) :
    ∃ c k : Nat, ∀ n : Nat, ∃ π : fMCProof F (cnfToMLForms F (expanderMod2CNF n)),
      π.size ≤ c * (n + 2) ^ k := by
  obtain ⟨c0, k0, hsim⟩ := fmc_p_simulates_algNS F
  let C := c0 * (135700 ^ k0 + 1)
  refine ⟨C, k0, fun n => ?_⟩
  obtain ⟨π0, hπ0⟩ := expanderMod2CNF_zmod2_algNS_poly n
  obtain ⟨π1, hπ1⟩ := algNS_lift_from_zmod (zmod2ToRing h2) π0
  obtain ⟨π, hπ⟩ := hsim (n := n) (cnf := expanderMod2CNF n) π1
  refine ⟨π, le_trans hπ ?_⟩
  have hcs := cnfSize_expanderMod2CNF_le n
  have hsum : (algNSCNFSystem F).size π1 + cnfSize (expanderMod2CNF n) + n + 2 ≤
      135700 * (n + 2) := by
    dsimp only [algNSCNFSystem]
    omega
  have hpow : ((algNSCNFSystem F).size π1 + cnfSize (expanderMod2CNF n) + n + 2) ^ k0 ≤
      (135700 * (n + 2)) ^ k0 := Nat.pow_le_pow_left hsum k0
  rw [Nat.mul_pow] at hpow
  have hmul : c0 * (135700 ^ k0 * (n + 2) ^ k0) ≤ C * (n + 2) ^ k0 := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c0 (by omega))
  exact le_trans (Nat.mul_le_mul_left c0 hpow) hmul

/-- **Polynomial `fMC_F` Refutation of `expanderMod3CNF n` when `(3 : F) = 0`:**
Over every nontrivial commutative ring `F` of characteristic `3`, `expanderMod3CNF n` has an
extension-free `fMC_F` refutation of polynomial size in `n + 2`. -/
theorem fmc_expanderMod3_poly_char3 {F : Type} [CommRing F] [Nontrivial F] (h3 : (3 : F) = 0) :
    ∃ c k : Nat, ∀ n : Nat, ∃ π : fMCProof F (cnfToMLForms F (expanderMod3CNF n)),
      π.size ≤ c * (n + 2) ^ k := by
  obtain ⟨c0, k0, hsim⟩ := fmc_p_simulates_algNS F
  let C := c0 * (30000300000 ^ k0 + 1)
  refine ⟨C, 2 * k0, fun n => ?_⟩
  obtain ⟨π0, hπ0⟩ := expanderMod3CNF_zmod3_algNS_poly n
  obtain ⟨π1, hπ1⟩ := algNS_lift_from_zmod (zmod3ToRing h3) π0
  obtain ⟨π, hπ⟩ := hsim (n := 2 * n) (cnf := expanderMod3CNF n) π1
  refine ⟨π, le_trans hπ ?_⟩
  have hcs := cnfSize_expanderMod3CNF_le n
  have hn2 : 1 ≤ n + 2 := by omega
  have hle_sq : n + 2 ≤ (n + 2) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (n + 2) hn2
  have hsum : (algNSCNFSystem F).size π1 + cnfSize (expanderMod3CNF n) + 2 * n + 2 ≤
      30000300000 * (n + 2) ^ 2 := by
    dsimp only [algNSCNFSystem]
    omega
  have hpow : ((algNSCNFSystem F).size π1 + cnfSize (expanderMod3CNF n) + 2 * n + 2) ^ k0 ≤
      (30000300000 * (n + 2) ^ 2) ^ k0 := Nat.pow_le_pow_left hsum k0
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hmul : c0 * (30000300000 ^ k0 * (n + 2) ^ (2 * k0)) ≤ C * (n + 2) ^ (2 * k0) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c0 (by omega))
  exact le_trans (Nat.mul_le_mul_left c0 hpow) hmul

-- General CNF-size bound for any bounded-degree Tseitin graph instance.
private theorem tseitinCNF_cnfSize_le (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (D W : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D)
    (hw : ∀ c ∈ tseitinCNF G charge, c.length ≤ W) :
    cnfSize (tseitinCNF G charge) ≤ (W + 1) * 2 ^ D * G.numV := by
  have hlen : (tseitinCNF G charge).length ≤ 2 ^ D * G.numV := by
    dsimp only [tseitinCNF]
    have hflat : ∀ (l : List (Fin G.numV)),
        (l.flatMap fun v => parityClausesAux (incEdges G v) (charge v)).length ≤ 2 ^ D * l.length := by
      intro l
      induction l with
      | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero, le_refl]
      | cons v vs ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := parityClausesAux_length_le_pow (incEdges G v) (charge v)
          have hpow : 2 ^ (incEdges G v).length ≤ 2 ^ D :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hdeg v)
          have hmul : 2 ^ D * (vs.length + 1) = 2 ^ D * vs.length + 2 ^ D := by ring
          omega
    simpa [List.length_finRange] using hflat (List.finRange G.numV)
  have hcs := cnfSize_le (W + 1) (tseitinCNF G charge)
    (fun c hc => Nat.le_trans (Nat.succ_le_succ (hw c hc)) (le_refl (W + 1)))
  rw [Nat.mul_comm] at hcs
  calc cnfSize (tseitinCNF G charge)
      ≤ (W + 1) * (tseitinCNF G charge).length := hcs
    _ ≤ (W + 1) * (2 ^ D * G.numV) := Nat.mul_le_mul_left (W + 1) hlen
    _ = (W + 1) * 2 ^ D * G.numV := by ring

/-- **Polynomial `fMC_F` Refutation of `benSassonTseitin n` when `(2 : F) = 0`:**
Over every nontrivial commutative ring `F` of characteristic `2`, `benSassonTseitin n` (`n ≥ 1`)
has an extension-free `fMC_F` refutation of polynomial size in `n + 2`. -/
theorem fmc_tseitin_poly_char2 {F : Type} [CommRing F] [Nontrivial F] (h2 : (2 : F) = 0) :
    ∃ c k : Nat, ∀ n : Nat, 1 ≤ n → ∃ π : fMCProof F (cnfToMLForms F (benSassonTseitin n)),
      π.size ≤ c * (n + 2) ^ k := by
  obtain ⟨c0, k0, hsim⟩ := fmc_p_simulates_algNS F
  let C := c0 * (1200 ^ k0 + 1)
  refine ⟨C, 2 * k0, fun n hn => ?_⟩
  obtain ⟨π0, hπ0⟩ := benSassonTseitin_zmod2_algNS_poly n hn
  obtain ⟨π1, hπ1⟩ := algNS_lift_from_zmod (zmod2ToRing h2) π0
  obtain ⟨π, hπ⟩ := hsim (n := bsNumE n) (cnf := benSassonTseitin n) π1
  refine ⟨π, le_trans hπ ?_⟩
  have hcs0 := tseitinCNF_cnfSize_le (benSassonGraph n) (benSassonCharge n) 3 3
    (benSassonGraph_degree_le_three n) (benSassonTseitin_width_le n)
  have hV : bsNumV n ≤ 2 * (n + 2) ^ 2 := by
    dsimp only [bsNumV]; rw [Nat.pow_two]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  have hcs : cnfSize (benSassonTseitin n) ≤ 64 * (n + 2) ^ 2 := by
    dsimp only [benSassonTseitin] at *
    have hV' : (benSassonGraph n).numV ≤ 2 * (n + 2) ^ 2 := hV
    have hmul : (3 + 1) * 2 ^ 3 * (benSassonGraph n).numV ≤ 64 * (n + 2) ^ 2 := by
      have : (3 + 1) * 2 ^ 3 = 32 := by decide
      omega
    exact le_trans hcs0 hmul
  have hE : bsNumE n ≤ 3 * (n + 2) ^ 2 := by
    have hm1 : (n + 1) * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hm2 : (n + 1) * (n - 1) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hm3 : n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [bsNumE]; rw [Nat.pow_two]; omega
  have hsq : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
  have hsum : (algNSCNFSystem F).size π1 + cnfSize (benSassonTseitin n) + bsNumE n + 2 ≤
      1200 * (n + 2) ^ 2 := by
    dsimp only [algNSCNFSystem]
    omega
  have hpow : ((algNSCNFSystem F).size π1 + cnfSize (benSassonTseitin n) + bsNumE n + 2) ^ k0 ≤
      (1200 * (n + 2) ^ 2) ^ k0 := Nat.pow_le_pow_left hsum k0
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hmul : c0 * (1200 ^ k0 * (n + 2) ^ (2 * k0)) ≤ C * (n + 2) ^ (2 * k0) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c0 (by omega))
  exact le_trans (Nat.mul_le_mul_left c0 hpow) hmul

/-! ## Section 2: Characteristic-Free `{±1}`-Product Cancellation in `fMC_F` -/

-- Linear `{±1}` literal factor `1 - 2 * X_v` as a `SynMultilinearForm`.
private abbrev signLin (F : Type) [CommRing F] {N : Nat} (v : Fin N) : SynMultilinearForm F N :=
  .add .one (.smul (-2) (.var v))

private theorem signLin_vars {F : Type} [CommRing F] {N : Nat} (v : Fin N) :
    (signLin F v).vars ⊆ {v} := fun u hu => by
  simp [signLin] at hu; exact Finset.mem_singleton.mpr hu

private theorem signLin_size {F : Type} [CommRing F] {N : Nat} (v : Fin N) :
    (signLin F v).size = 4 := by
  simp [signLin, SynMultilinearForm.size_add, SynMultilinearForm.size_one,
    SynMultilinearForm.size_smul, SynMultilinearForm.size_var]

-- Helper returning `∏_{v ∈ vs} (1 - 2 * X_v)` along with variable support and linear size bound.
private def prodSignMLAux (F : Type) [CommRing F] {N : Nat} :
    ∀ (vs : List (Fin N)), vs.Nodup →
      { f : SynMultilinearForm F N // f.vars ⊆ vs.toFinset ∧ f.size ≤ 6 * vs.length + 1 }
  | [], _ => ⟨.one, by simp⟩
  | v :: vs, hnd =>
      let hcons := List.nodup_cons.mp hnd
      let rest := prodSignMLAux F vs hcons.2
      have hdisj : Disjoint (signLin F v).vars rest.1.vars := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have heq := Finset.mem_singleton.mp (signLin_vars v hu1); subst heq
        exact hcons.1 (List.mem_toFinset.mp (rest.2.1 hu2))
      ⟨.disjMul (signLin F v) rest.1 hdisj, by
        refine ⟨fun u hu => ?_, ?_⟩
        · rw [SynMultilinearForm.vars_disjMul] at hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · have heq := Finset.mem_singleton.mp (signLin_vars v h1); subst heq; simp
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (rest.2.1 h2)))
        · rw [SynMultilinearForm.size_disjMul, signLin_size, List.length_cons]
          have hr := rest.2.2; omega⟩

-- `{±1}` product `∏_{v ∈ vs} (1 - 2 * X_v)` over a duplicate-free variable list `vs`.
private def prodSignML (F : Type) [CommRing F] {N : Nat} (vs : List (Fin N)) (hnd : vs.Nodup) :
    SynMultilinearForm F N :=
  (prodSignMLAux F vs hnd).1

private theorem prodSignML_vars {F : Type} [CommRing F] {N : Nat} (vs : List (Fin N)) (hnd : vs.Nodup) :
    (prodSignML F vs hnd).vars ⊆ vs.toFinset :=
  (prodSignMLAux F vs hnd).2.1

private theorem prodSignML_size {F : Type} [CommRing F] {N : Nat} (vs : List (Fin N)) (hnd : vs.Nodup) :
    (prodSignML F vs hnd).size ≤ 6 * vs.length + 1 :=
  (prodSignMLAux F vs hnd).2.2

private theorem prodSignML_notMem_vars {F : Type} [CommRing F] {N : Nat}
    {v : Fin N} {vs : List (Fin N)} (hnd : vs.Nodup) (hnin : v ∉ vs) :
    v ∉ (prodSignML F vs hnd).vars :=
  fun hv => hnin (List.mem_toFinset.mp (prodSignML_vars vs hnd hv))

private theorem prodSignML_disjoint {F : Type} [CommRing F] {N : Nat}
    {xs ys : List (Fin N)} (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ v, v ∈ xs → v ∉ ys) :
    Disjoint (prodSignML F xs hx).vars (prodSignML F ys hy).vars :=
  Finset.disjoint_left.mpr fun v hvx hvy =>
    hdisj v (List.mem_toFinset.mp (prodSignML_vars xs hx hvx))
      (List.mem_toFinset.mp (prodSignML_vars ys hy hvy))

private theorem disjMul_congr_raw {F : Type} {N : Nat}
    {a a' b b' : SynMultilinearForm F N}
    {hab : Disjoint a.vars b.vars} {hab' : Disjoint a'.vars b'.vars}
    (ha : a = a') (hb : b = b') :
    SynMultilinearForm.disjMul a b hab = SynMultilinearForm.disjMul a' b' hab' := by
  subst ha; subst hb; rfl

private theorem prodSignML_congr {F : Type} [CommRing F] {N : Nat}
    {xs ys : List (Fin N)} {hx : xs.Nodup} {hy : ys.Nodup} (h : xs = ys) :
    prodSignML F xs hx = prodSignML F ys hy := by
  subst h; rfl

-- Target row polynomial `∏_{v ∈ vs} (1 - 2 * X_v) - (-1)^{b}` for `(vs, b)`.
private def sgnBool {F : Type} [CommRing F] (b : Bool) : F :=
  if b then -1 else 1

private def parityRowTarget (F : Type) [CommRing F] {N : Nat} (vs : List (Fin N)) (hnd : vs.Nodup)
    (b : Bool) : SynMultilinearForm F N :=
  .add (prodSignML F vs hnd) (.const (-sgnBool b))

-- Elementary constant-size `SynMLEqProof` building blocks.
private def smulAddNegZero {F : Type} [CommRing F] {N : Nat} (c : F) (a : SynMultilinearForm F N) :
    SynMLEqProof F (.add (.smul c a) (.smul (-c) a)) .zero :=
  ((SynMLEqProof.addSmul c (-c) a).symm).trans
    ((SynMLEqProof.zeroSmul a).castEq (by rw [add_neg_cancel]) rfl)

private theorem smulAddNegZero_size {F : Type} [CommRing F] {N : Nat} (c : F) (a : SynMultilinearForm F N) :
    (smulAddNegZero c a).size = 4 := by
  dsimp only [smulAddNegZero, SynMLEqProof.size]
  rw [SynMLEqProof.size_castEq]
  rfl

private def smulCombineEq {F : Type} [CommRing F] {N : Nat} (c₁ c₂ c₃ : F) (hc : c₁ + c₂ = c₃)
    (a : SynMultilinearForm F N) :
    SynMLEqProof F (.add (.smul c₁ a) (.smul c₂ a)) (.smul c₃ a) :=
  ((SynMLEqProof.addSmul c₁ c₂ a).symm).trans ((SynMLEqProof.refl (.smul c₃ a)).castEq (by rw [hc]) rfl)

private theorem smulCombineEq_size {F : Type} [CommRing F] {N : Nat} (c₁ c₂ c₃ : F) (hc : c₁ + c₂ = c₃)
    (a : SynMultilinearForm F N) : (smulCombineEq c₁ c₂ c₃ hc a).size = 4 := by
  dsimp only [smulCombineEq, SynMLEqProof.size]; rw [SynMLEqProof.size_castEq]; rfl

private def smulConstMulRight {F : Type} [CommRing F] {N : Nat} (a : SynMultilinearForm F N) (c : F) :
    SynMLEqProof F (.disjMul a (.const c) (by simp)) (.smul c a) :=
  (SynMLEqProof.mulComm a (.const c) (by simp)).trans (SynMLEqProof.constMulEqSmul c a)

private theorem smulConstMulRight_size {F : Type} [CommRing F] {N : Nat}
    (a : SynMultilinearForm F N) (c : F) : (smulConstMulRight a c).size = 3 := by
  dsimp only [smulConstMulRight, SynMLEqProof.size]

private theorem synML_size_addFourSwap_le {F : Type} [CommRing F] {N : Nat}
    (a b c d : SynMultilinearForm F N) : (SynMLEqProof.addFourSwap a b c d).size ≤ 20 := by
  have h := synML_size_addFourSwap a b c d; omega

-- Merge inductive opposite-parity branches on `v :: vs` into `parityRowTarget F (v :: vs) _ b`.
private def sgnNegFlipEq (F : Type) [CommRing F] {N : Nat} (v : Fin N) (b : Bool) :
    SynMLEqProof F (.smul ((-1 : F) * (-sgnBool (F := F) b)) (.var v))
      (.smul (sgnBool (F := F) b) (.var v)) :=
  (SynMLEqProof.refl (SynMultilinearForm.smul (sgnBool (F := F) b) (.var v))).castEq
    (by rw [mul_neg, neg_mul, neg_neg, one_mul]) rfl

private theorem sgnNegFlipEq_size (F : Type) [CommRing F] {N : Nat} (v : Fin N) (b : Bool) :
    (sgnNegFlipEq F v b).size = 1 :=
  SynMLEqProof.size_castEq (SynMLEqProof.refl (SynMultilinearForm.smul (sgnBool (F := F) b) (.var v)))
    (by rw [mul_neg, neg_mul, neg_neg, one_mul]) rfl

private def parityBranchMergeEqPack {F : Type} [CommRing F] {N : Nat} (v : Fin N)
    (U : SynMultilinearForm F N) (hv : v ∉ U.vars) (b : Bool)
    (_hdisj_vU : Disjoint ({v} : Finset (Fin N)) U.vars)
    (hdisj_l0 : Disjoint (litMLForm F ⟨v, false⟩).vars (SynMultilinearForm.add U (.const (-sgnBool (!b)))).vars)
    (hdisj_l1 : Disjoint (litMLForm F ⟨v, true⟩).vars (SynMultilinearForm.add U (.const (-sgnBool b))).vars)
    (hdisj_sU : Disjoint (signLin F v).vars U.vars) :
    { p : SynMLEqProof F
        (.add (.smul (-1) (.disjMul (litMLForm F ⟨v, false⟩) (.add U (.const (-sgnBool (!b)))) hdisj_l0))
          (.smul 1 (.disjMul (litMLForm F ⟨v, true⟩) (.add U (.const (-sgnBool b))) hdisj_l1)))
        (.add (.disjMul (signLin F v) U hdisj_sU) (.const (-sgnBool b))) //
      p.size ≤ 140 } := by
  have hvU : Disjoint (SynMultilinearForm.var (F := F) v).vars U.vars := by
    simpa using Finset.disjoint_singleton_left.mpr hv
  have hvC1 : Disjoint (SynMultilinearForm.var (F := F) v).vars
      (SynMultilinearForm.const (-sgnBool (!b)) : SynMultilinearForm F N).vars := by
    rw [SynMultilinearForm.vars_const]; exact Finset.disjoint_empty_right _
  have hvC2 : Disjoint (SynMultilinearForm.var (F := F) v).vars
      (SynMultilinearForm.const (-sgnBool b) : SynMultilinearForm F N).vars := by
    rw [SynMultilinearForm.vars_const]; exact Finset.disjoint_empty_right _
  have hv_add1 : Disjoint (SynMultilinearForm.var (F := F) v).vars
      (SynMultilinearForm.add U (.const (-sgnBool (!b)))).vars := by
    rw [SynMultilinearForm.vars_add]; exact Finset.disjoint_union_right.mpr ⟨hvU, hvC1⟩
  have hv_add2 : Disjoint (SynMultilinearForm.var (F := F) v).vars
      (SynMultilinearForm.add U (.const (-sgnBool b))).vars := by
    rw [SynMultilinearForm.vars_add]; exact Finset.disjoint_union_right.mpr ⟨hvU, hvC2⟩
  have h1U : Disjoint (SynMultilinearForm.one (F := F) (n := N)).vars U.vars := by simp
  have h1_add : Disjoint (SynMultilinearForm.one (F := F) (n := N)).vars
      (SynMultilinearForm.add U (.const (-sgnBool b))).vars := by simp
  have hm1vU : Disjoint (SynMultilinearForm.smul (-1 : F) (.var v)).vars U.vars := by
    simpa using hvU
  have hm1v_add : Disjoint (SynMultilinearForm.smul (-1 : F) (.var v)).vars
      (SynMultilinearForm.add U (.const (-sgnBool b))).vars := by
    simpa using hv_add2
  -- Branch 1: `(-1) • (x_v * (U - s(!b))) = (-1) • (x_v * U) + (s(!b)) • x_v`.
  let xU := SynMultilinearForm.disjMul (.var v) U hvU
  let br1 :=
    (SynMLEqProof.congrSmul (-1)
      ((SynMLEqProof.congrDisjMul hdisj_l0 hv_add1 (.refl _) (.refl _)).trans
        (SynMLEqProof.leftDistrib (.var v) U (.const (-sgnBool (!b))) hvU hvC1 hv_add1))).trans
      ((SynMLEqProof.smulAdd (-1) xU (.disjMul (.var v) (.const (-sgnBool (!b))) hvC1)).trans
        (SynMLEqProof.congrAdd (.refl _)
          ((SynMLEqProof.congrSmul (-1) (smulConstMulRight (.var v) (-sgnBool (!b)))).trans
            ((SynMLEqProof.smulSmul (-1) (-sgnBool (!b)) (.var v)).trans
              (sgnNegFlipEq F v (!b))))))
  have hbr1_sz : br1.size ≤ 20 := by
    have h1 := smulConstMulRight_size (SynMultilinearForm.var (F := F) v) (-sgnBool (!b))
    have h2 := sgnNegFlipEq_size F v (!b)
    have h3 : (SynMLEqProof.smulAdd (-1 : F) xU
        (.disjMul (.var v) (.const (-sgnBool (!b))) hvC1)).size = 1 := rfl
    dsimp only [br1, SynMLEqProof.size]
    omega
  -- Branch 2: `1 • ((1 - x_v) * (U - s(b))) = (U + const (-s(b))) + ((-1) • (x_v * U) + s(b) • x_v)`.
  let UC := SynMultilinearForm.add U (.const (-sgnBool b))
  let br2_r :=
    (SynMLEqProof.smulMulLeft (-1 : F) (.var v) UC hv_add2).trans
      ((SynMLEqProof.congrSmul (-1)
          (SynMLEqProof.leftDistrib (.var v) U (.const (-sgnBool b)) hvU hvC2 hv_add2)).trans
        ((SynMLEqProof.smulAdd (-1) xU (.disjMul (.var v) (.const (-sgnBool b)) hvC2)).trans
          (SynMLEqProof.congrAdd (.refl _)
            ((SynMLEqProof.congrSmul (-1) (smulConstMulRight (.var v) (-sgnBool b))).trans
              ((SynMLEqProof.smulSmul (-1) (-sgnBool b) (.var v)).trans
                (sgnNegFlipEq F v b))))))
  have hbr2r_sz : br2_r.size ≤ 18 := by
    have h1 := smulConstMulRight_size (SynMultilinearForm.var (F := F) v) (-sgnBool b)
    have h2 := sgnNegFlipEq_size F v b
    have h3 : (SynMLEqProof.smulAdd (-1 : F) xU
        (.disjMul (.var v) (.const (-sgnBool b)) hvC2)).size = 1 := rfl
    have h4 : (SynMLEqProof.congrSmul (-1 : F)
        (SynMLEqProof.leftDistrib (.var v) U (.const (-sgnBool b)) hvU hvC2 hv_add2)).size = 2 := rfl
    dsimp only [br2_r, SynMLEqProof.size]
    omega
  let br2_rd :=
    (SynMLEqProof.rightDistrib (.one : SynMultilinearForm F N) (.smul (-1) (.var v)) UC
      h1_add hm1v_add (by simp [UC, hv])).castEq rfl rfl
  have hbr2rd_sz : br2_rd.size = 7 :=
    (SynMLEqProof.size_castEq _ rfl rfl).trans (synML_size_rightDistrib _ _ _ _ _ _)
  let br2 :=
    (SynMLEqProof.oneSmul _).trans
      (br2_rd.trans (SynMLEqProof.congrAdd (SynMLEqProof.oneMul UC) br2_r))
  have hbr2_sz : br2.size ≤ 35 := by
    have hom := synML_size_oneMul UC
    dsimp only [br2, SynMLEqProof.size]
    omega
  -- Regroup `((-1)•xU + s(!b)•x_v) + ((U + c) + ((-1)•xU + s(b)•x_v))`.
  have hsb_zero : sgnBool (!b) + sgnBool b = (0 : F) := by
    cases b <;> simp [sgnBool]
  let vx1 := SynMultilinearForm.smul (sgnBool (F := F) (!b)) (.var v)
  let vx2 := SynMultilinearForm.smul (sgnBool (F := F) b) (.var v)
  let m1xU := SynMultilinearForm.smul (-1 : F) xU
  let cTerm : SynMultilinearForm F N := SynMultilinearForm.const (-sgnBool b)
  let regroup : SynMLEqProof F (.add (.add m1xU vx1) (.add m1xU vx2))
      (.add (.smul (-2 : F) xU) .zero) :=
    (SynMLEqProof.addFourSwap m1xU vx1 m1xU vx2).trans
      (SynMLEqProof.congrAdd (smulCombineEq (-1) (-1) (-2) (by ring) xU)
        ((smulCombineEq (sgnBool (!b)) (sgnBool b) 0 hsb_zero (.var v)).trans
          (SynMLEqProof.zeroSmul (.var v))))
  have hs := synML_size_addFourSwap_le m1xU vx1 m1xU vx2
  have hreg_sz : regroup.size ≤ 33 := by
    have h1 := smulCombineEq_size (-1 : F) (-1) (-2) (by ring) xU
    have h2 := smulCombineEq_size (sgnBool (F := F) (!b)) (sgnBool b) 0 hsb_zero (.var v)
    dsimp only [regroup, SynMLEqProof.size]
    omega
  -- Direct step-by-step combination cleanly cancelling `vx1 + vx2 = 0` and leaving `(1 - 2x_v)*U - s(b)`.
  let stepA :=
    (SynMLEqProof.congrAdd br1 br2).trans
      ((SynMLEqProof.congrAdd (.refl (.add m1xU vx1)) (SynMLEqProof.addComm UC (.add m1xU vx2))).trans
        ((SynMLEqProof.addAssoc (.add m1xU vx1) (.add m1xU vx2) UC).symm.trans
          (SynMLEqProof.congrAdd regroup (.refl UC))))
  have hstepA_sz : stepA.size ≤ 99 := by
    have hca : ((SynMLEqProof.refl (m1xU.add vx1)).congrAdd
        (SynMLEqProof.addComm UC (m1xU.add vx2))).size = 3 := rfl
    dsimp only [stepA, SynMLEqProof.size]
    omega
  let stepB_tail :=
    (SynMLEqProof.congrAdd (SynMLEqProof.oneMul U).symm
      (SynMLEqProof.smulMulLeft (-2) (.var v) U hvU).symm).trans
      (SynMLEqProof.rightDistrib (.one : SynMultilinearForm F N)
        (.smul (-2) (.var v)) U h1U hm1vU hdisj_sU).symm
  have hstepBt_sz : stepB_tail.size ≤ 17 := by
    have hom := synML_size_oneMul U
    have hrd := synML_size_rightDistrib (.one : SynMultilinearForm F N)
      (.smul (-2) (.var v)) U h1U hm1vU hdisj_sU
    dsimp only [stepB_tail, SynMLEqProof.size]
    omega
  let stepB :=
    stepA.trans
      ((SynMLEqProof.congrAdd (SynMLEqProof.addZero (.smul (-2) xU)) (.refl UC)).trans
        ((SynMLEqProof.addComm (.smul (-2) xU) (.add U cTerm)).trans
          ((SynMLEqProof.addAssoc U cTerm (.smul (-2) xU)).trans
            ((SynMLEqProof.congrAdd (.refl U) (SynMLEqProof.addComm cTerm (.smul (-2) xU))).trans
              ((SynMLEqProof.addAssoc U (.smul (-2) xU) cTerm).symm.trans
                (SynMLEqProof.congrAdd stepB_tail (.refl cTerm)))))))
  exact ⟨stepB.castEq rfl rfl, (SynMLEqProof.size_castEq stepB rfl rfl).trans_le (by
    have haz := synML_size_addZero (.smul (-2 : F) xU)
    have h1 : ((SynMLEqProof.refl U).congrAdd
        (SynMLEqProof.addComm cTerm (.smul (-2) xU))).size = 3 := rfl
    have h2 : (SynMLEqProof.addComm (.smul (-2 : F) xU) (U.add cTerm)).size = 1 := rfl
    have h3 : (SynMLEqProof.addAssoc U cTerm (.smul (-2 : F) xU)).size = 1 := rfl
    have h4 : (SynMLEqProof.addAssoc U (.smul (-2 : F) xU) cTerm).symm.size = 2 := rfl
    have h5 : ((SynMLEqProof.addZero (.smul (-2 : F) xU)).congrAdd (SynMLEqProof.refl UC)).size = 5 := by
      show 1 + _ + 1 = 5; rw [haz]
    have h6 : (stepB_tail.congrAdd (SynMLEqProof.refl cTerm)).size = stepB_tail.size + 2 := by
      show 1 + _ + 1 = _; omega
    dsimp only [stepB, SynMLEqProof.size]
    omega)⟩

private def parityBranchMergeEq {F : Type} [CommRing F] {N : Nat} (v : Fin N)
    (U : SynMultilinearForm F N) (hv : v ∉ U.vars) (b : Bool)
    (hdisj_vU : Disjoint ({v} : Finset (Fin N)) U.vars)
    (hdisj_l0 : Disjoint (litMLForm F ⟨v, false⟩).vars (SynMultilinearForm.add U (.const (-sgnBool (!b)))).vars)
    (hdisj_l1 : Disjoint (litMLForm F ⟨v, true⟩).vars (SynMultilinearForm.add U (.const (-sgnBool b))).vars)
    (hdisj_sU : Disjoint (signLin F v).vars U.vars) :
    SynMLEqProof F
      (.add (.smul (-1) (.disjMul (litMLForm F ⟨v, false⟩) (.add U (.const (-sgnBool (!b)))) hdisj_l0))
        (.smul 1 (.disjMul (litMLForm F ⟨v, true⟩) (.add U (.const (-sgnBool b))) hdisj_l1)))
      (.add (.disjMul (signLin F v) U hdisj_sU) (.const (-sgnBool b))) :=
  (parityBranchMergeEqPack v U hv b hdisj_vU hdisj_l0 hdisj_l1 hdisj_sU).1

private theorem parityBranchMergeEq_size {F : Type} [CommRing F] {N : Nat} (v : Fin N)
    (U : SynMultilinearForm F N) (hv : v ∉ U.vars) (b : Bool)
    (hdisj_vU : Disjoint ({v} : Finset (Fin N)) U.vars)
    (hdisj_l0 : Disjoint (litMLForm F ⟨v, false⟩).vars (SynMultilinearForm.add U (.const (-sgnBool (!b)))).vars)
    (hdisj_l1 : Disjoint (litMLForm F ⟨v, true⟩).vars (SynMultilinearForm.add U (.const (-sgnBool b))).vars)
    (hdisj_sU : Disjoint (signLin F v).vars U.vars) :
    (parityBranchMergeEq v U hv b hdisj_vU hdisj_l0 hdisj_l1 hdisj_sU).size ≤ 140 :=
  (parityBranchMergeEqPack v U hv b hdisj_vU hdisj_l0 hdisj_l1 hdisj_sU).2

-- Every clause of `parityClausesAux vs b` has literal variables equal to `vs` (and hence `Nodup`).
private theorem parityClausesAux_vars_eq {N : Nat} :
    ∀ (vs : List (Fin N)) (b : Bool) {c : Clause N},
      c ∈ parityClausesAux vs b → c.map Lit.var = vs
  | [], b, c, hc => by
      cases b <;> simp only [parityClausesAux] at hc
      · cases hc
      · rcases List.mem_singleton.mp hc with rfl; rfl
  | v :: vs, b, c, hc => by
      dsimp only [parityClausesAux] at hc
      rcases List.mem_append.mp hc with hm | hm <;>
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hm
      · rw [List.map_cons, parityClausesAux_vars_eq vs (!b) hc₀]
      · rw [List.map_cons, parityClausesAux_vars_eq vs b hc₀]

-- When `(c.map Lit.var).Nodup`, `clauseMLForm F c` matches `prodLitMLForms F c _`.
private theorem clauseMLForm_eq_prodLitMLForms {F : Type} [CommRing F] {N : Nat}
    {c : Clause N} (hnd : (c.map Lit.var).Nodup) :
    clauseMLForm F c = prodLitMLForms F c hnd := by
  have hnt := (clauseMLForm_toMvPoly_of_nodup F hnd).1
  dsimp only [clauseMLForm]
  rw [hnt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hded : dedupClauseVars c = c := dedupClauseVars_eq_self_of_nodup hnd
  congr 1

-- Stage 1 weighted sum of `clauseMLForm` over `parityClausesAux vs b` equals `parityRowTarget`.
private def parityWeightedList (F : Type) [CommRing F] {N : Nat} :
    List (Fin N) → Bool → List (F × Clause N)
  | [], b => if b then [(2, [])] else []
  | v :: vs, b =>
      (parityWeightedList F vs (!b)).map (fun (w, c) => (-w, ⟨v, false⟩ :: c)) ++
      (parityWeightedList F vs b).map (fun (w, c) => (w, ⟨v, true⟩ :: c))

private theorem parityWeightedList_length {F : Type} [CommRing F] {N : Nat} :
    ∀ (vs : List (Fin N)) (b : Bool), (parityWeightedList F vs b).length ≤ 2 ^ vs.length
  | [], b => by cases b <;> simp [parityWeightedList]
  | v :: vs, b => by
      dsimp only [parityWeightedList]
      rw [List.length_append, List.length_map, List.length_map, List.length_cons, Nat.pow_succ']
      have h1 := parityWeightedList_length (F := F) vs (!b)
      have h2 := parityWeightedList_length (F := F) vs b
      omega

private theorem parityWeightedList_mem {F : Type} [CommRing F] {N : Nat} :
    ∀ (vs : List (Fin N)) (b : Bool) {w : F} {c : Clause N},
      (w, c) ∈ parityWeightedList F vs b → c ∈ parityClausesAux vs b
  | [], b, w, c, hw => by
      cases b <;> simp only [parityWeightedList, Bool.false_eq_true, ↓reduceIte,
        List.not_mem_nil, List.mem_singleton, Prod.mk.injEq] at hw
      · rw [hw.2]; simp [parityClausesAux]
  | v :: vs, b, w, c, hw => by
      dsimp only [parityWeightedList, parityClausesAux] at hw ⊢
      rcases List.mem_append.mp hw with hm | hm <;>
        obtain ⟨⟨w', c'⟩, hmem, heq⟩ := List.mem_map.mp hm <;>
        injection heq with _ hc_eq <;> subst hc_eq
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨c', parityWeightedList_mem vs (!b) hmem, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨c', parityWeightedList_mem vs b hmem, rfl⟩)

-- Convert `parityWeightedList F vs b` into a syntactic weighted sum and equate it to `parityRowTarget`.
private def weightedClauseForms {F : Type} [CommRing F] {N : Nat} :
    List (F × Clause N) → List (SynMultilinearForm F N)
  | [] => []
  | (w, c) :: rest => (.smul w (clauseMLForm F c)) :: weightedClauseForms rest

private theorem weightedClauseForms_vars {F : Type} [CommRing F] {N : Nat}
    (vs : List (Fin N)) (b : Bool) :
    ∀ x ∈ weightedClauseForms (parityWeightedList F vs b), x.vars ⊆ vs.toFinset := by
  intro x hx
  suffices hgen : ∀ (ps : List (F × Clause N)), (∀ p ∈ ps, p.2 ∈ parityClausesAux vs b) →
      ∀ y ∈ weightedClauseForms ps, y.vars ⊆ vs.toFinset from
    hgen _ (fun _ hp => parityWeightedList_mem vs b hp) x hx
  intro ps hps y hy
  induction ps with
  | nil => cases hy
  | cons p ps ih =>
      rcases List.mem_cons.mp hy with rfl | hy'
      · have hc := hps p List.mem_cons_self
        have hvars : p.2.map Lit.var = vs := parityClausesAux_vars_eq vs b hc
        intro u hu
        simp only [SynMultilinearForm.vars_smul] at hu
        dsimp only [clauseMLForm] at hu
        split_ifs at hu
        · simp at hu
        · have hv := (prodLitMLForms_vars_and_size F (dedupClauseVars p.2) _).1 hu
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have hmem_c := mem_of_mem_dedupClauseVars hl
          rw [List.mem_toFinset, ← hvars]
          exact List.mem_map_of_mem hmem_c
      · exact ih (fun q hq => hps q (List.mem_cons_of_mem p hq)) hy'

-- Pull scalar `c` outside `sumForms F` over weighted terms.
private def sumFormsSmulLeft {F : Type} [CommRing F] {N : Nat} (c : F) :
    ∀ xs : List (SynMultilinearForm F N),
      SynMLEqProof F (sumForms F (xs.map (.smul c))) (.smul c (sumForms F xs))
  | [] => ((SynMLEqProof.constSmul c 0).trans ((SynMLEqProof.refl _).castEq rfl (by simp [sumForms]; rfl))).symm
  | x :: xs =>
      (SynMLEqProof.congrAdd (.refl (.smul c x)) (sumFormsSmulLeft c xs)).trans
        (SynMLEqProof.smulAdd c x (sumForms F xs)).symm

private theorem sumFormsSmulLeft_size_le {F : Type} [CommRing F] {N : Nat} (c : F) :
    ∀ xs : List (SynMultilinearForm F N),
      (sumFormsSmulLeft (F := F) (N := N) c xs).size ≤ 5 * xs.length + 5
  | [] => by
      dsimp only [sumFormsSmulLeft, SynMLEqProof.size]
      rw [SynMLEqProof.size_castEq]; dsimp only [SynMLEqProof.size]; omega
  | x :: xs => by
      have ih := sumFormsSmulLeft_size_le (F := F) (N := N) c xs
      dsimp only [sumFormsSmulLeft, SynMLEqProof.size]
      simp only [List.length_cons]; omega

-- Distribute multiplication by a prefix literal over `weightedClauseForms`.
private def sumFormsAppendEq {F : Type} [CommRing F] {N : Nat} :
    ∀ xs ys : List (SynMultilinearForm F N),
      SynMLEqProof F (sumForms F (xs ++ ys)) (.add (sumForms F xs) (sumForms F ys))
  | [], ys => (SynMLEqProof.zeroAdd (sumForms F ys)).symm
  | x :: xs, ys =>
      (SynMLEqProof.congrAdd (.refl x) (sumFormsAppendEq xs ys)).trans
        (SynMLEqProof.addAssoc x (sumForms F xs) (sumForms F ys)).symm

private theorem sumFormsAppendEq_size_le {F : Type} [CommRing F] {N : Nat} :
    ∀ xs ys : List (SynMultilinearForm F N),
      (sumFormsAppendEq (F := F) (N := N) xs ys).size ≤ 5 * xs.length + 5
  | [], _ => by dsimp only [sumFormsAppendEq, SynMLEqProof.size]; omega
  | x :: xs, ys => by
      have ih := sumFormsAppendEq_size_le (F := F) (N := N) xs ys
      dsimp only [sumFormsAppendEq, SynMLEqProof.size]
      simp only [List.length_cons]; omega

-- Weighted clause sum equivalence for one prefix branch `(w, c) ↦ (mulC * w, ⟨v, s⟩ :: c)`.
private def sumWeightedPrefixEq {F : Type} [CommRing F] {N : Nat}
    (v : Fin N) (vs : List (Fin N)) (hnd : vs.Nodup) (hnin : v ∉ vs)
    (b : Bool) (s : Bool) (mulC : F) :
    ∀ (ps : List (F × Clause N)), (∀ p ∈ ps, p.2 ∈ parityClausesAux vs b) →
      ∀ (hdisjSum : Disjoint (litMLForm F ⟨v, s⟩).vars (sumForms F (weightedClauseForms ps)).vars),
      { pf : SynMLEqProof F
          (sumForms F (weightedClauseForms (ps.map fun (w, c) => (mulC * w, ⟨v, s⟩ :: c))))
          (.smul mulC (.disjMul (litMLForm F ⟨v, s⟩) (sumForms F (weightedClauseForms ps)) hdisjSum)) //
        pf.size ≤ 35 * ps.length + 12 }
  | [], _, hdisjSum => by
      let pZero : SynMLEqProof F (.const (mulC * 0)) (.zero : SynMultilinearForm F N) :=
        (SynMLEqProof.refl (SynMultilinearForm.const (mulC * 0))).castEq rfl (by rw [mul_zero]; rfl)
      have hpZero : pZero.size = 1 :=
        SynMLEqProof.size_castEq (SynMLEqProof.refl (SynMultilinearForm.const (mulC * 0)))
          rfl (by rw [mul_zero]; rfl)
      have hm0 : (SynMLEqProof.mulZero (litMLForm F ⟨v, s⟩)).size = 5 := by
        dsimp only [SynMLEqProof.mulZero, SynMLEqProof.size]
        rw [synML_size_zeroMul]
      let pf : SynMLEqProof F .zero
          (.smul mulC (.disjMul (litMLForm F ⟨v, s⟩) (.zero : SynMultilinearForm F N) hdisjSum)) :=
        ((SynMLEqProof.constSmul mulC 0).trans pZero).symm.trans
          (SynMLEqProof.congrSmul mulC (SynMLEqProof.mulZero (litMLForm F ⟨v, s⟩)).symm)
      exact ⟨pf, by
        dsimp only [pf, SynMLEqProof.size]
        erw [hpZero, hm0]
        omega⟩
  | (w, c) :: ps, hps, hdisjSum => by
      have hc_mem : c ∈ parityClausesAux vs b := hps (w, c) List.mem_cons_self
      have hvars_c : c.map Lit.var = vs := parityClausesAux_vars_eq vs b hc_mem
      have hnd_c : (c.map Lit.var).Nodup := hvars_c ▸ hnd
      have hnd_vc : ((⟨v, s⟩ :: c).map Lit.var).Nodup := by
        rw [List.map_cons, hvars_c]; exact List.nodup_cons.mpr ⟨hnin, hnd⟩
      have hdisj_l_c : Disjoint (litMLForm F ⟨v, s⟩).vars (clauseMLForm F c).vars := by
        rw [clauseMLForm_eq_prodLitMLForms hnd_c]
        exact Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have hu_v := Finset.mem_singleton.mp ((litMLForm_vars_and_size F ⟨v, s⟩).1 hu1)
          subst hu_v
          have hmem := (prodLitMLForms_vars_and_size F c hnd_c).1 hu2
          rw [List.mem_toFinset, hvars_c] at hmem
          exact hnin hmem
      have hcl_eq : clauseMLForm F (⟨v, s⟩ :: c) =
          .disjMul (litMLForm F ⟨v, s⟩) (clauseMLForm F c) hdisj_l_c := by
        apply SynMultilinearForm.ext_raw
        rw [clauseMLForm_eq_prodLitMLForms hnd_vc]
        have hdisj' : Disjoint (litMLForm F ⟨v, s⟩).vars (prodLitMLForms F c hnd_c).vars := by
          rw [← clauseMLForm_eq_prodLitMLForms hnd_c]; exact hdisj_l_c
        have hcons_raw : (prodLitMLForms F (⟨v, s⟩ :: c) hnd_vc).form.raw =
            (SynMultilinearForm.disjMul (litMLForm F ⟨v, s⟩)
              (prodLitMLForms F c hnd_c) hdisj').form.raw := rfl
        have hsub : (prodLitMLForms F c hnd_c).form.raw = (clauseMLForm F c).form.raw :=
          congrArg (fun (x : SynMultilinearForm F N) => x.form.raw)
            (clauseMLForm_eq_prodLitMLForms (F := F) hnd_c).symm
        rw [hcons_raw]
        change ((litMLForm F ⟨v, s⟩).form.raw).mul (prodLitMLForms F c hnd_c).form.raw =
          ((litMLForm F ⟨v, s⟩).form.raw).mul (clauseMLForm F c).form.raw
        rw [hsub]
      have hdisj_sum_tail : Disjoint (litMLForm F ⟨v, s⟩).vars (sumForms F (weightedClauseForms ps)).vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 =>
          Finset.disjoint_left.mp hdisjSum hu1 (by
            change u ∈ (SynMultilinearForm.add (.smul w (clauseMLForm F c))
              (sumForms F (weightedClauseForms ps))).vars
            rw [SynMultilinearForm.vars_add]; exact Finset.mem_union_right _ hu2)
      have hdisj_l_wc : Disjoint (litMLForm F ⟨v, s⟩).vars (SynMultilinearForm.smul w (clauseMLForm F c)).vars := by
        simpa using hdisj_l_c
      let ih := sumWeightedPrefixEq v vs hnd hnin b s mulC ps
        (fun p hp => hps p (List.mem_cons_of_mem (w, c) hp)) hdisj_sum_tail
      have hhd_eq : SynMultilinearForm.smul (mulC * w) (clauseMLForm F (⟨v, s⟩ :: c)) =
          .smul (mulC * w) (.disjMul (litMLForm F ⟨v, s⟩) (clauseMLForm F c) hdisj_l_c) := by
        rw [hcl_eq]
      let pHd : SynMLEqProof F
          (.smul (mulC * w) (clauseMLForm F (⟨v, s⟩ :: c)))
          (.smul mulC (.disjMul (litMLForm F ⟨v, s⟩) (.smul w (clauseMLForm F c)) hdisj_l_wc)) :=
        ((SynMLEqProof.smulSmul mulC w _).symm.trans
          (SynMLEqProof.congrSmul mulC (SynMLEqProof.smulMulRight w (litMLForm F ⟨v, s⟩)
            (clauseMLForm F c) hdisj_l_c).symm)).castEq hhd_eq.symm rfl
      let pComb :=
        (SynMLEqProof.congrAdd pHd ih.1).trans
          ((SynMLEqProof.smulAdd mulC _ _).symm.trans
            (SynMLEqProof.congrSmul mulC
              (SynMLEqProof.leftDistrib (litMLForm F ⟨v, s⟩) (.smul w (clauseMLForm F c))
                (sumForms F (weightedClauseForms ps)) hdisj_l_wc hdisj_sum_tail hdisjSum).symm))
      exact ⟨pComb, by
        dsimp only [pComb, pHd, SynMLEqProof.size, List.length_cons]
        rw [SynMLEqProof.size_castEq]
        have hsmr := synML_size_smulMulRight w (litMLForm F ⟨v, s⟩) (clauseMLForm F c) hdisj_l_c
        dsimp only [SynMLEqProof.size] at hsmr ⊢
        have hih := ih.2
        generalize ih.1.size = si at hih ⊢
        omega⟩

-- Length of `weightedClauseForms ps` equals the length of `ps`.
private theorem wcf_length {F : Type} [CommRing F] {N : Nat} :
    ∀ ps : List (F × Clause N), (weightedClauseForms ps).length = ps.length
  | [] => rfl
  | (w, c) :: ps => by simp only [weightedClauseForms, List.length_cons, wcf_length ps]

-- Core equivalence: weighted clause sum equals `parityRowTarget F vs hnd b` in size `O(|vs| * 2^|vs|)`.
private def parityWeightedSumEq {F : Type} [CommRing F] {N : Nat} :
    ∀ (vs : List (Fin N)) (hnd : vs.Nodup) (b : Bool),
      { p : SynMLEqProof F (sumForms F (weightedClauseForms (parityWeightedList F vs b)))
          (parityRowTarget F vs hnd b) //
        p.size ≤ 140 * (vs.length + 1) * 2 ^ vs.length }
  | [], hnd, false => by
      let pS0 : SynMLEqProof F (n := N) (.const ((-1 : F) * 1)) (.const (-sgnBool (F := F) false)) :=
        (SynMLEqProof.refl (SynMultilinearForm.const ((-1 : F) * 1))).castEq rfl (by simp [sgnBool])
      have hpS0 : pS0.size = 1 :=
        SynMLEqProof.size_castEq (SynMLEqProof.refl (SynMultilinearForm.const ((-1 : F) * 1)))
          rfl (by simp [sgnBool])
      let p0 : SynMLEqProof F .zero (.add (.one : SynMultilinearForm F N) (.const (-sgnBool false))) :=
        ((SynMLEqProof.addNeg (.one : SynMultilinearForm F N)).symm).trans
          (SynMLEqProof.congrAdd (.refl .one)
            ((SynMLEqProof.constSmul (-1 : F) 1).trans pS0))
      exact ⟨p0.castEq rfl rfl, (SynMLEqProof.size_castEq p0 rfl rfl).trans_le (by
        dsimp only [p0, SynMLEqProof.size]
        rw [hpS0]
        simp only [List.length_nil, Nat.pow_zero]
        omega)⟩
  | [], hnd, true => by
      have hcl0 : clauseMLForm F ([] : Clause N) = .one := by
        rw [clauseMLForm_eq_prodLitMLForms (c := ([] : Clause N)) List.nodup_nil]; rfl
      have h2eq : (2 : F) = 1 + 1 := by ring
      have h11eq : (1 : F) * 1 = -sgnBool true := by simp [sgnBool]
      let p2 : SynMLEqProof F (.smul (2 : F) (.one : SynMultilinearForm F N))
          (.add (.smul (1 : F) .one) (.smul (1 : F) .one)) :=
        (SynMLEqProof.addSmul 1 1 (.one : SynMultilinearForm F N)).castEq (by rw [h2eq]) rfl
      have hp2 : p2.size = 1 :=
        SynMLEqProof.size_castEq (SynMLEqProof.addSmul 1 1 (.one : SynMultilinearForm F N))
          (by rw [h2eq]) rfl
      let pC1 : SynMLEqProof F (.const ((1 : F) * 1) : SynMultilinearForm F N) (.const (-sgnBool true)) :=
        (SynMLEqProof.refl _).castEq rfl (by rw [h11eq])
      have hpC1 : pC1.size = 1 :=
        SynMLEqProof.size_castEq (SynMLEqProof.refl _) rfl (by rw [h11eq])
      let p1 : SynMLEqProof F (.add (.smul (2 : F) .one) .zero) (.add .one (.const (-sgnBool true))) :=
        (SynMLEqProof.addZero (.smul (2 : F) .one)).trans
          (p2.trans (SynMLEqProof.congrAdd (SynMLEqProof.oneSmul .one)
            ((SynMLEqProof.constSmul 1 1).trans pC1)))
      have hlhs1 : (.add (.smul (2 : F) (.one : SynMultilinearForm F N)) .zero) =
          sumForms F (weightedClauseForms (parityWeightedList F [] true)) := by
        simp [parityWeightedList, weightedClauseForms, sumForms, hcl0]
      exact ⟨p1.castEq hlhs1 rfl, (SynMLEqProof.size_castEq p1 hlhs1 rfl).trans_le (by
        dsimp only [p1, SynMLEqProof.size]
        rw [hp2, hpC1, synML_size_addZero]
        simp only [List.length_nil, Nat.pow_zero]
        omega)⟩
  | v :: vs, hnd, b => by
      have hcons := List.nodup_cons.mp hnd
      let negL := parityWeightedList F vs (!b)
      let posL := parityWeightedList F vs b
      have hdisj_neg : Disjoint (litMLForm F ⟨v, false⟩).vars (sumForms F (weightedClauseForms negL)).vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have heq := Finset.mem_singleton.mp ((litMLForm_vars_and_size F ⟨v, false⟩).1 hu1); subst heq
          have hv := sumForms_vars_subset F (U := vs.toFinset) (weightedClauseForms_vars vs (!b)) hu2
          exact hcons.1 (List.mem_toFinset.mp hv)
      have hdisj_pos : Disjoint (litMLForm F ⟨v, true⟩).vars (sumForms F (weightedClauseForms posL)).vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have heq := Finset.mem_singleton.mp ((litMLForm_vars_and_size F ⟨v, true⟩).1 hu1); subst heq
          have hv := sumForms_vars_subset F (U := vs.toFinset) (weightedClauseForms_vars vs b) hu2
          exact hcons.1 (List.mem_toFinset.mp hv)
      have hdisj_vU : Disjoint ({v} : Finset (Fin N)) (prodSignML F vs hcons.2).vars :=
        Finset.disjoint_singleton_left.mpr (prodSignML_notMem_vars hcons.2 hcons.1)
      have hdisj_l0 : Disjoint (litMLForm F ⟨v, false⟩).vars
          (SynMultilinearForm.add (prodSignML F vs hcons.2) (.const (-sgnBool (!b)))).vars := by
        rw [SynMultilinearForm.vars_add]
        exact Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have heq := Finset.mem_singleton.mp ((litMLForm_vars_and_size F ⟨v, false⟩).1 hu1); subst heq
          simp only [Finset.mem_union, SynMultilinearForm.vars_const, Finset.notMem_empty, or_false] at hu2
          exact prodSignML_notMem_vars hcons.2 hcons.1 hu2
      have hdisj_l1 : Disjoint (litMLForm F ⟨v, true⟩).vars
          (SynMultilinearForm.add (prodSignML F vs hcons.2) (.const (-sgnBool b))).vars := by
        rw [SynMultilinearForm.vars_add]
        exact Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have heq := Finset.mem_singleton.mp ((litMLForm_vars_and_size F ⟨v, true⟩).1 hu1); subst heq
          simp only [Finset.mem_union, SynMultilinearForm.vars_const, Finset.notMem_empty, or_false] at hu2
          exact prodSignML_notMem_vars hcons.2 hcons.1 hu2
      have hdisj_sU : Disjoint (signLin F v).vars (prodSignML F vs hcons.2).vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have heq := Finset.mem_singleton.mp (signLin_vars v hu1); subst heq
          exact prodSignML_notMem_vars hcons.2 hcons.1 hu2
      let pPref0 := sumWeightedPrefixEq v vs hcons.2 hcons.1 (!b) false (-1) negL
        (fun _ hp => parityWeightedList_mem vs (!b) hp) hdisj_neg
      let pPref1 := sumWeightedPrefixEq v vs hcons.2 hcons.1 b true 1 posL
        (fun _ hp => parityWeightedList_mem vs b hp) hdisj_pos
      let ih0 := parityWeightedSumEq (F := F) vs hcons.2 (!b)
      let ih1 := parityWeightedSumEq (F := F) vs hcons.2 b
      let pMerge := parityBranchMergeEq v (prodSignML F vs hcons.2)
        (prodSignML_notMem_vars hcons.2 hcons.1) b hdisj_vU hdisj_l0 hdisj_l1 hdisj_sU
      have hmap_neg : (negL.map (fun (w, c) => (-1 * w, ⟨v, false⟩ :: c)) : List (F × Clause N)) =
          negL.map (fun (w, c) => (-w, ⟨v, false⟩ :: c)) := by
        congr 1; funext ⟨w, c⟩; simp
      have hmap_pos : (posL.map (fun (w, c) => (1 * w, ⟨v, true⟩ :: c)) : List (F × Clause N)) =
          posL.map (fun (w, c) => (w, ⟨v, true⟩ :: c)) := by
        congr 1; funext ⟨w, c⟩; simp
      have hwcf_app : ∀ xs ys : List (F × Clause N),
          weightedClauseForms (xs ++ ys) = weightedClauseForms xs ++ weightedClauseForms ys := by
        intro xs ys; induction xs with
        | nil => rfl
        | cons x xs ihx =>
            obtain ⟨w, c⟩ := x
            simp only [List.cons_append, weightedClauseForms, ihx]
      have hsplit : sumForms F (weightedClauseForms (parityWeightedList F (v :: vs) b)) =
          sumForms F (weightedClauseForms (negL.map fun (w, c) => (-1 * w, ⟨v, false⟩ :: c)) ++
            weightedClauseForms (posL.map fun (w, c) => (1 * w, ⟨v, true⟩ :: c))) := by
        dsimp only [parityWeightedList, negL, posL]
        rw [hmap_neg, hmap_pos, hwcf_app]
      let pApp := (sumFormsAppendEq
        (weightedClauseForms (negL.map fun (w, c) => (-1 * w, ⟨v, false⟩ :: c)))
        (weightedClauseForms (posL.map fun (w, c) => (1 * w, ⟨v, true⟩ :: c)))).castEq hsplit.symm rfl
      let pLeft := SynMLEqProof.congrSmul (-1 : F)
        (SynMLEqProof.congrDisjMul hdisj_neg hdisj_l0 (.refl _) ih0.1)
      let pRight := SynMLEqProof.congrSmul (1 : F)
        (SynMLEqProof.congrDisjMul hdisj_pos hdisj_l1 (.refl _) ih1.1)
      let pFull := pApp.trans
        ((SynMLEqProof.congrAdd pPref0.1 pPref1.1).trans
          ((SynMLEqProof.congrAdd pLeft pRight).trans pMerge))
      have htarget_eq :
          SynMultilinearForm.add (.disjMul (signLin F v) (prodSignML F vs hcons.2) hdisj_sU)
            (.const (-sgnBool b)) = parityRowTarget F (v :: vs) hnd b := by
        dsimp only [parityRowTarget, prodSignML, prodSignMLAux]
      exact ⟨pFull.castEq rfl htarget_eq, (SynMLEqProof.size_castEq pFull rfl htarget_eq).trans_le (by
        have ha_len :
            (weightedClauseForms (negL.map fun (w, c) => (-1 * w, ⟨v, false⟩ :: c))).length = negL.length := by
          rw [wcf_length, List.length_map]
        have ha : pApp.size ≤ 5 * negL.length + 5 :=
          (SynMLEqProof.size_castEq _ hsplit.symm rfl).trans_le (by
            have h0 := sumFormsAppendEq_size_le
              (weightedClauseForms (negL.map fun (w, c) => (-1 * w, ⟨v, false⟩ :: c)))
              (weightedClauseForms (posL.map fun (w, c) => (1 * w, ⟨v, true⟩ :: c)))
            rw [ha_len] at h0; exact h0)
        show 1 + pApp.size + (1 + (1 + pPref0.1.size + pPref1.1.size) +
          (1 + (1 + (1 + (1 + 1 + ih0.1.size)) + (1 + (1 + 1 + ih1.1.size))) + pMerge.size)) ≤
          140 * ((v :: vs).length + 1) * 2 ^ (v :: vs).length
        have hn_le : negL.length ≤ 2 ^ vs.length := parityWeightedList_length (F := F) vs (!b)
        have hp_le : posL.length ≤ 2 ^ vs.length := parityWeightedList_length (F := F) vs b
        have hP0 := pPref0.2
        have hP1 := pPref1.2
        have hI0 := ih0.2
        have hI1 := ih1.2
        have hM : pMerge.size ≤ 140 := parityBranchMergeEq_size v (prodSignML F vs hcons.2)
          (prodSignML_notMem_vars hcons.2 hcons.1) b hdisj_vU hdisj_l0 hdisj_l1 hdisj_sU
        have hpow_pos : 1 ≤ 2 ^ vs.length := Nat.pow_pos (by decide)
        rw [List.length_cons, Nat.pow_succ']
        have hk_mul : 140 * (vs.length + 2) * (2 * 2 ^ vs.length) =
            (140 * (vs.length + 1) * 2 ^ vs.length + 140 * (vs.length + 1) * 2 ^ vs.length) +
              280 * 2 ^ vs.length := by ring
        rw [hk_mul]
        generalize ih0.1.size = s0 at hI0 ⊢
        generalize ih1.1.size = s1 at hI1 ⊢
        generalize pPref0.1.size = q0 at hP0 ⊢
        generalize pPref1.1.size = q1 at hP1 ⊢
        generalize pApp.size = qa at ha ⊢
        generalize pMerge.size = qm at hM ⊢
        omega)⟩

private theorem sumForms_weightedClauseForms_size_le {F : Type} [CommRing F] {N D : Nat} :
    ∀ (ps : List (F × Clause N)), (∀ p ∈ ps, p.2.length ≤ D) →
      (sumForms F (weightedClauseForms ps)).size ≤ (5 * D + 3) * ps.length + 1
  | [], _ => by simp [weightedClauseForms, sumForms]
  | (w, c) :: ps, hlen => by
      have hc : c.length ≤ D := hlen (w, c) List.mem_cons_self
      have htl := sumForms_weightedClauseForms_size_le ps (fun p hp => hlen p (List.mem_cons_of_mem _ hp))
      have hcl := clauseMLForm_size_le F c
      dsimp only [weightedClauseForms, sumForms]
      rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

-- Emit a weighted clause linear combination inside `fMCState F axioms` matching `weightedClauseForms ps`.
private noncomputable def emitWeightedClauseSum {F : Type} [CommRing F] {N D : Nat}
    {axioms : List (SynMultilinearForm F N)} (st : fMCState F axioms) (zeroIdx : Fin st.lines.length)
    (hzero : st.lines[zeroIdx.val]'zeroIdx.isLt = .zero) :
    ∀ (ps : List (F × Clause N)), (∀ p ∈ ps, clauseMLForm F p.2 ∈ axioms) → (∀ p ∈ ps, p.2.length ≤ D) →
      { res : (st' : fMCState F axioms) ×
          { idx : Fin st'.lines.length //
            st'.lines[idx.val]'idx.isLt = sumForms F (weightedClauseForms ps) } //
        st.Extends res.1 ∧
        res.1.deriv.traceSize ≤ st.deriv.traceSize + 30 * (D + 2) * (ps.length + 1) ^ 2 }
  | [], _, _ => ⟨⟨st, zeroIdx, hzero⟩, fMCState.Extends.refl st, by dsimp only; exact Nat.le_add_right _ _⟩
  | (w, c) :: ps, hps, hlen => by
      have hc_le : c.length ≤ D := hlen (w, c) List.mem_cons_self
      have hps' : ∀ p ∈ ps, clauseMLForm F p.2 ∈ axioms := fun p hp => hps p (List.mem_cons_of_mem _ hp)
      have hlen' : ∀ p ∈ ps, p.2.length ≤ D := fun p hp => hlen p (List.mem_cons_of_mem _ hp)
      let recRes := emitWeightedClauseSum st zeroIdx hzero ps hps' hlen'
      let st1 := recRes.1.1
      let tailIdx := recRes.1.2.1
      have htail : st1.lines[tailIdx.val]'tailIdx.isLt = sumForms F (weightedClauseForms ps) :=
        recRes.1.2.2
      have hmem : clauseMLForm F c ∈ axioms := hps (w, c) List.mem_cons_self
      let hax_ex := List.mem_iff_getElem.mp hmem
      let axIdx := Classical.choose hax_ex
      have haxIdx := Classical.choose_spec hax_ex
      let axF : Fin axioms.length := ⟨axIdx, haxIdx.1⟩
      let st2 := st1.snoc (.axiomLine axF)
      let cIdx := st1.lastIdx (.axiomLine axF)
      have hcEq : st2.lines[cIdx.val]'cIdx.isLt = clauseMLForm F c := by
        simpa [st2, cIdx, fMCState.get_lastIdx, fMCStep.formula, axF] using haxIdx.2
      let tailIdx2 := fMCState.castIdx (fMCState.Extends.snoc st1 (.axiomLine axF)) tailIdx
      have htail2 : st2.lines[tailIdx2.val]'tailIdx2.isLt = sumForms F (weightedClauseForms ps) := by
        rw [fMCState.get_castIdx]; exact htail
      let stepLC : fMCStep F axioms st2.lines := .linComb w cIdx 1 tailIdx2
      let st3 := st2.snoc stepLC
      let lcIdx := st2.lastIdx stepLC
      have hlc : st3.lines[lcIdx.val]'lcIdx.isLt =
          .add (.smul w (clauseMLForm F c)) (.smul 1 (sumForms F (weightedClauseForms ps))) := by
        simp [st3, lcIdx, stepLC, fMCState.get_lastIdx, fMCStep.formula, hcEq, htail2]
      let target := sumForms F (weightedClauseForms ((w, c) :: ps))
      let eqv : SynMLEqProof F (st3.lines[lcIdx.val]'lcIdx.isLt) target :=
        (SynMLEqProof.congrAdd (.refl (.smul w (clauseMLForm F c)))
          (SynMLEqProof.oneSmul (sumForms F (weightedClauseForms ps)))).castEq hlc.symm rfl
      let st4 := st3.snoc (.eqRewrite lcIdx target eqv)
      let outIdx := st3.lastIdx (.eqRewrite lcIdx target eqv)
      have hout : st4.lines[outIdx.val]'outIdx.isLt = target := by
        simp [st4, outIdx, fMCState.get_lastIdx, fMCStep.formula]
      have hext : st.Extends st4 :=
        recRes.2.1.trans ((fMCState.Extends.snoc st1 _).trans
          ((fMCState.Extends.snoc st2 _).trans (fMCState.Extends.snoc st3 _)))
      refine ⟨⟨st4, outIdx, hout⟩, hext, ?_⟩
      change st4.deriv.traceSize ≤ _
      have htr4 : st4.deriv.traceSize = st1.deriv.traceSize + ((clauseMLForm F c).size + 1) +
          ((SynMultilinearForm.add (.smul w (clauseMLForm F c))
            (.smul 1 (sumForms F (weightedClauseForms ps)))).size + 1) +
          (target.size + eqv.size) := by
        dsimp only [st4, st3, st2]
        repeat rw [fMCState.traceSize_snoc]
        dsimp only [stepLC, fMCStep.stepSize, fMCStep.formula]
        have hax_eq : axioms[axF.val]'axF.isLt = clauseMLForm F c := haxIdx.2
        rw [hax_eq, hcEq, htail2]
      have heqv_sz : eqv.size ≤ 3 :=
        (SynMLEqProof.size_castEq _ hlc.symm rfl).trans_le (Nat.le_of_eq rfl)
      have hcl_sz : (clauseMLForm F c).size ≤ 5 * D + 1 :=
        le_trans (clauseMLForm_size_le F c) (by omega)
      have htail_sz : (sumForms F (weightedClauseForms ps)).size ≤ (5 * D + 3) * ps.length + 1 :=
        sumForms_weightedClauseForms_size_le ps hlen'
      have htarg_sz : target.size ≤ 5 * D + 3 + (sumForms F (weightedClauseForms ps)).size := by
        dsimp only [target, weightedClauseForms, sumForms]
        rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul]
        omega
      have hlc_sz : (SynMultilinearForm.add (.smul w (clauseMLForm F c))
          (.smul 1 (sumForms F (weightedClauseForms ps)))).size ≤
          5 * D + 4 + (sumForms F (weightedClauseForms ps)).size := by
        rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul, SynMultilinearForm.size_smul]
        omega
      have hstep_cost : ((clauseMLForm F c).size + 1) +
          ((SynMultilinearForm.add (.smul w (clauseMLForm F c))
            (.smul 1 (sumForms F (weightedClauseForms ps)))).size + 1) +
          (target.size + eqv.size) ≤ 30 * (D + 2) * (ps.length + 1) := by
        let X := (D + 2) * (ps.length + 1)
        have hmul1 : (5 * D + 3) * ps.length ≤ 5 * X := by
          have h := Nat.mul_le_mul (by omega : 5 * D + 3 ≤ 5 * (D + 2)) (by omega : ps.length ≤ ps.length + 1)
          rwa [Nat.mul_assoc] at h
        have hmul2 : D + 2 ≤ X := Nat.le_mul_of_pos_right (D + 2) (by omega)
        have h30 : 30 * (D + 2) * (ps.length + 1) = 30 * X := Nat.mul_assoc 30 (D + 2) (ps.length + 1)
        rw [h30]; omega
      have hih := recRes.2.2
      have hsq : ((w, c) :: ps).length + 1 = (ps.length + 1) + 1 := rfl
      have hsq_step : (ps.length + 1) ^ 2 + (ps.length + 1) ≤ ((ps.length + 1) + 1) ^ 2 := by
        ring_nf; omega
      have hmul_step : 30 * (D + 2) * (ps.length + 1) ^ 2 + 30 * (D + 2) * (ps.length + 1) ≤
          30 * (D + 2) * (((w, c) :: ps).length + 1) ^ 2 := by
        rw [hsq, ← Nat.mul_add]
        exact Nat.mul_le_mul_left (30 * (D + 2)) hsq_step
      dsimp only [st1] at htr4
      generalize recRes.1.1.deriv.traceSize = t1 at hih htr4
      omega

-- Stage 1 wrapper: derive `parityRowTarget F vs hnd b` from `parityClausesAux vs b ⊆ axioms`.
private noncomputable def deriveParityRowSign {F : Type} [CommRing F] {N D : Nat}
    {axioms : List (SynMultilinearForm F N)} (st : fMCState F axioms) (zeroIdx : Fin st.lines.length)
    (hzero : st.lines[zeroIdx.val]'zeroIdx.isLt = .zero)
    (vs : List (Fin N)) (hnd : vs.Nodup) (hlen : vs.length ≤ D) (b : Bool)
    (hax : ∀ c ∈ parityClausesAux vs b, clauseMLForm F c ∈ axioms) :
    { res : (st' : fMCState F axioms) ×
        { idx : Fin st'.lines.length //
          st'.lines[idx.val]'idx.isLt = parityRowTarget F vs hnd b } //
      st.Extends res.1 ∧
      res.1.deriv.traceSize ≤ st.deriv.traceSize + 300 * (D + 2) * 4 ^ D + 10 } := by
  let ps := parityWeightedList F vs b
  have hps_ax : ∀ p ∈ ps, clauseMLForm F p.2 ∈ axioms := fun p hp =>
    hax p.2 (parityWeightedList_mem vs b hp)
  have hps_len : ∀ p ∈ ps, p.2.length ≤ D := fun p hp => by
    have hv := parityClausesAux_vars_eq vs b (parityWeightedList_mem vs b hp)
    have hl : p.2.length = vs.length := by rw [← hv, List.length_map]
    omega
  let sumRes := emitWeightedClauseSum st zeroIdx hzero ps hps_ax hps_len
  let eqRes := parityWeightedSumEq (F := F) vs hnd b
  let st1 := sumRes.1.1
  let sIdx := sumRes.1.2.1
  have hsEq : st1.lines[sIdx.val]'sIdx.isLt = sumForms F (weightedClauseForms ps) := sumRes.1.2.2
  let eqv := eqRes.1.castEq hsEq.symm rfl
  let target := parityRowTarget F vs hnd b
  let st2 := st1.snoc (.eqRewrite sIdx target eqv)
  let outIdx := st1.lastIdx (.eqRewrite sIdx target eqv)
  have hout : st2.lines[outIdx.val]'outIdx.isLt = target := by
    simp [st2, outIdx, fMCState.get_lastIdx, fMCStep.formula]
  refine ⟨⟨st2, outIdx, hout⟩, sumRes.2.1.trans (fMCState.Extends.snoc st1 _), ?_⟩
  change st2.deriv.traceSize ≤ _
  have htr2 : st2.deriv.traceSize = st1.deriv.traceSize + (target.size + eqv.size) := by
    dsimp only [st2]; rw [fMCState.traceSize_snoc]; rfl
  have htarg_sz : target.size ≤ 6 * D + 3 := by
    dsimp only [target, parityRowTarget]
    rw [SynMultilinearForm.size_add, SynMultilinearForm.size_const]
    have hp := prodSignML_size (F := F) vs hnd
    omega
  have hps_pow : ps.length + 1 ≤ 2 * 2 ^ D := by
    have hp : ps.length ≤ 2 ^ vs.length := parityWeightedList_length (F := F) vs b
    have h2 : 2 ^ vs.length ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hlen
    have hpos : 1 ≤ 2 ^ D := Nat.pow_pos (by decide)
    omega
  have hsq4 : (ps.length + 1) ^ 2 ≤ 4 * 4 ^ D := by
    calc (ps.length + 1) ^ 2 ≤ (2 * 2 ^ D) ^ 2 := Nat.pow_le_pow_left hps_pow 2
      _ = 4 * (2 ^ D) ^ 2 := by ring
      _ = 4 * 4 ^ D := by rw [← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm D 2]
  have hvs_pow : 140 * (vs.length + 1) * 2 ^ vs.length ≤ 140 * (D + 2) * 4 ^ D := by
    have h1 : vs.length + 1 ≤ D + 2 := by omega
    have h2 : 2 ^ vs.length ≤ 4 ^ D := by
      calc 2 ^ vs.length ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hlen
        _ ≤ 4 ^ D := Nat.pow_le_pow_left (by decide : 2 ≤ 4) D
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 140 h1) h2
    simpa [Nat.mul_assoc] using hmul
  have heqv_sz : eqv.size ≤ 140 * (D + 2) * 4 ^ D :=
    (SynMLEqProof.size_castEq _ hsEq.symm rfl).trans_le (le_trans eqRes.2 hvs_pow)
  have hsum_tr := sumRes.2.2
  have hDle : 6 * D + 3 ≤ 6 * (D + 2) * 4 ^ D := by
    have h4 : 1 ≤ 4 ^ D := Nat.pow_pos (by decide)
    have hm : 6 * (D + 2) ≤ 6 * (D + 2) * 4 ^ D := Nat.le_mul_of_pos_right _ h4
    omega
  have hmul30 : 30 * (D + 2) * (ps.length + 1) ^ 2 ≤ 120 * (D + 2) * 4 ^ D := by
    calc 30 * (D + 2) * (ps.length + 1) ^ 2
        ≤ 30 * (D + 2) * (4 * 4 ^ D) := Nat.mul_le_mul_left _ hsq4
      _ = 120 * (D + 2) * 4 ^ D := by ring
  dsimp only [st1] at htr2
  have h300 : 300 * (D + 2) * 4 ^ D = 300 * ((D + 2) * 4 ^ D) := Nat.mul_assoc _ _ _
  have h140 : 140 * (D + 2) * 4 ^ D = 140 * ((D + 2) * 4 ^ D) := Nat.mul_assoc _ _ _
  have h120 : 120 * (D + 2) * 4 ^ D = 120 * ((D + 2) * 4 ^ D) := Nat.mul_assoc _ _ _
  have h6 : 6 * (D + 2) * 4 ^ D = 6 * ((D + 2) * 4 ^ D) := Nat.mul_assoc _ _ _
  omega

-- Partition / permutation equivalences for `prodSignML`.
private def prodSignML_append {F : Type} [CommRing F] {N : Nat} :
    ∀ (xs ys : List (Fin N)) (hxy : (xs ++ ys).Nodup) (hx : xs.Nodup) (hy : ys.Nodup)
      (hdisj : Disjoint (prodSignML F xs hx).vars (prodSignML F ys hy).vars),
      { p : SynMLEqProof F (prodSignML F (xs ++ ys) hxy)
          (.disjMul (prodSignML F xs hx) (prodSignML F ys hy) hdisj) //
        p.size ≤ 6 * xs.length + 4 }
  | [], ys, hxy, hx, hy, hdisj => by
      have h1 : prodSignML F ([] ++ ys) hxy = prodSignML F ys hy := rfl
      have h2 : prodSignML F ([] : List (Fin N)) hx = .one := rfl
      have hrhs : SynMultilinearForm.disjMul .one (prodSignML F ys hy) (by simp) =
          SynMultilinearForm.disjMul (prodSignML F ([] : List (Fin N)) hx)
            (prodSignML F ys hy) hdisj :=
        disjMul_congr_raw h2.symm rfl
      exact ⟨(SynMLEqProof.oneMul (prodSignML F ys hy)).symm.castEq h1.symm hrhs,
        (SynMLEqProof.size_castEq _ h1.symm hrhs).trans_le (by
          dsimp only [SynMLEqProof.size]
          rw [synML_size_oneMul]; simp)⟩
  | v :: xs, ys, hxy, hx, hy, hdisj => by
      have hcons_x := List.nodup_cons.mp hx
      have hcons_xy := List.nodup_cons.mp hxy
      have happ := List.nodup_append.mp hxy
      have hdisj_xy : Disjoint (prodSignML F xs hcons_x.2).vars (prodSignML F ys hy).vars :=
        prodSignML_disjoint hcons_x.2 hy fun w hwx hwy =>
          happ.2.2 w (List.mem_cons_of_mem v hwx) w hwy rfl
      let ih := prodSignML_append xs ys hcons_xy.2 hcons_x.2 hy hdisj_xy
      have hv_nin_xys : v ∉ (xs ++ ys) := hcons_xy.1
      have hdisj_vx : Disjoint (signLin F v).vars (prodSignML F xs hcons_x.2).vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have heq := Finset.mem_singleton.mp (signLin_vars v hu1); subst heq
          exact hcons_x.1 (List.mem_toFinset.mp (prodSignML_vars xs hcons_x.2 hu2))
      have hdisj_vx_y : Disjoint (SynMultilinearForm.disjMul (signLin F v) (prodSignML F xs hcons_x.2) hdisj_vx).vars
          (prodSignML F ys hy).vars := by
        simpa [prodSignML, prodSignMLAux] using hdisj
      have hdisj_v_xys : Disjoint (signLin F v).vars (prodSignML F (xs ++ ys) hcons_xy.2).vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have heq := Finset.mem_singleton.mp (signLin_vars v hu1); subst heq
          exact hv_nin_xys (List.mem_toFinset.mp (prodSignML_vars (xs ++ ys) hcons_xy.2 hu2))
      have hdisj_v_xy : Disjoint (signLin F v).vars
          (SynMultilinearForm.disjMul (prodSignML F xs hcons_x.2) (prodSignML F ys hy) hdisj_xy).vars := by
        rw [SynMultilinearForm.vars_disjMul]
        exact Finset.disjoint_union_right.mpr ⟨hdisj_vx, Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have heq := Finset.mem_singleton.mp (signLin_vars v hu1); subst heq
          exact hv_nin_xys (List.mem_append_right _ (List.mem_toFinset.mp (prodSignML_vars ys hy hu2)))⟩
      have hlhs : prodSignML F ((v :: xs) ++ ys) hxy =
          .disjMul (signLin F v) (prodSignML F (xs ++ ys) hcons_xy.2) hdisj_v_xys := rfl
      let pLeft : SynMLEqProof F
          (.disjMul (signLin F v) (prodSignML F (xs ++ ys) hcons_xy.2) hdisj_v_xys)
          (.disjMul (signLin F v) (.disjMul (prodSignML F xs hcons_x.2) (prodSignML F ys hy) hdisj_xy) hdisj_v_xy) :=
        SynMLEqProof.congrDisjMul hdisj_v_xys hdisj_v_xy (.refl _) ih.1
      let pAssoc := (SynMLEqProof.mulAssoc (signLin F v) (prodSignML F xs hcons_x.2)
        (prodSignML F ys hy) hdisj_vx hdisj_vx_y hdisj_xy hdisj_v_xy).symm
      exact ⟨(pLeft.trans pAssoc).castEq hlhs.symm rfl,
        (SynMLEqProof.size_castEq _ hlhs.symm rfl).trans_le (by
          dsimp only [pLeft, pAssoc, SynMLEqProof.size, List.length_cons]
          have ha := synML_size_mulAssoc (signLin F v) (prodSignML F xs hcons_x.2) (prodSignML F ys hy)
            hdisj_vx hdisj_vx_y hdisj_xy hdisj_v_xy
          dsimp only [SynMLEqProof.size] at ha ⊢
          have hih := ih.2
          omega)⟩

private theorem filter_ne_nodup {N : Nat} (v : Fin N) {xs : List (Fin N)} (hnd : xs.Nodup) :
    (xs.filter fun u => decide (u ≠ v)).Nodup :=
  hnd.sublist (List.filter_sublist)

private def prodSignML_pull {F : Type} [CommRing F] {N : Nat} (v : Fin N) :
    ∀ (xs : List (Fin N)) (hnd : xs.Nodup) (_hv : v ∈ xs)
      (hdisj : Disjoint (signLin F v).vars
        (prodSignML F (xs.filter fun u => decide (u ≠ v)) (filter_ne_nodup v hnd)).vars),
      { p : SynMLEqProof F (prodSignML F xs hnd)
          (.disjMul (signLin F v)
            (prodSignML F (xs.filter fun u => decide (u ≠ v)) (filter_ne_nodup v hnd)) hdisj) //
        p.size ≤ 12 * xs.length + 2 }
  | [], _, hv, _ => nomatch hv
  | w :: xs, hnd, hv, hdisj => by
      have hcons := List.nodup_cons.mp hnd
      by_cases hwv : w = v
      · subst hwv
        have hfilt : (w :: xs).filter (fun u => decide (u ≠ w)) = xs := by
          rw [List.filter_cons, decide_eq_false (not_not.mpr rfl)]
          simp only [Bool.false_eq_true, ite_false]
          exact List.filter_eq_self.mpr fun u hu => decide_eq_true fun heq => hcons.1 (heq ▸ hu)
        have hcongr : prodSignML F ((w :: xs).filter fun u => decide (u ≠ w)) (filter_ne_nodup w hnd) =
            prodSignML F xs hcons.2 :=
          prodSignML_congr hfilt
        have hrhs : SynMultilinearForm.disjMul (signLin F w) (prodSignML F xs hcons.2)
              (by rw [← hcongr]; exact hdisj) =
            SynMultilinearForm.disjMul (signLin F w)
              (prodSignML F ((w :: xs).filter fun u => decide (u ≠ w)) (filter_ne_nodup w hnd)) hdisj :=
          disjMul_congr_raw rfl hcongr.symm
        exact ⟨(SynMLEqProof.refl _).castEq rfl hrhs,
          (SynMLEqProof.size_castEq _ rfl hrhs).trans_le (by dsimp only [SynMLEqProof.size]; omega)⟩
      · have hv_xs : v ∈ xs := by
          rcases List.mem_cons.mp hv with rfl | hmem
          · exact absurd rfl hwv
          · exact hmem
        have hfilt_eq : (w :: xs).filter (fun u => decide (u ≠ v)) =
            w :: xs.filter (fun u => decide (u ≠ v)) := by
          rw [List.filter_cons, decide_eq_true hwv]; simp only [ite_true]
        let xs' := xs.filter (fun u => decide (u ≠ v))
        have hxs'_nd : xs'.Nodup := filter_ne_nodup v hcons.2
        have hw_nin' : w ∉ xs' := fun hm => hcons.1 (List.mem_of_mem_filter hm)
        have hv_nin' : v ∉ xs' := fun hm => by
          have := (List.mem_filter.mp hm).2; exact of_decide_eq_true this rfl
        have hdisj_vw : Disjoint (signLin F v).vars (signLin F w).vars :=
          Finset.disjoint_left.mpr fun u hu1 hu2 => by
            have e1 := Finset.mem_singleton.mp (signLin_vars v hu1)
            have e2 := Finset.mem_singleton.mp (signLin_vars w hu2)
            exact hwv (e2.symm.trans e1)
        have hdisj_vxs' : Disjoint (signLin F v).vars (prodSignML F xs' hxs'_nd).vars :=
          Finset.disjoint_left.mpr fun u hu1 hu2 => by
            have e1 := Finset.mem_singleton.mp (signLin_vars v hu1); subst e1
            exact hv_nin' (List.mem_toFinset.mp (prodSignML_vars xs' hxs'_nd hu2))
        have hdisj_wxs' : Disjoint (signLin F w).vars (prodSignML F xs' hxs'_nd).vars :=
          Finset.disjoint_left.mpr fun u hu1 hu2 => by
            have e1 := Finset.mem_singleton.mp (signLin_vars w hu1); subst e1
            exact hw_nin' (List.mem_toFinset.mp (prodSignML_vars xs' hxs'_nd hu2))
        have hdisj_vw_xs' : Disjoint (SynMultilinearForm.disjMul (signLin F v) (signLin F w) hdisj_vw).vars
            (prodSignML F xs' hxs'_nd).vars := by
          rw [SynMultilinearForm.vars_disjMul]
          exact Finset.disjoint_union_left.mpr ⟨hdisj_vxs', hdisj_wxs'⟩
        have hdisj_wv_xs' : Disjoint (SynMultilinearForm.disjMul (signLin F w) (signLin F v) hdisj_vw.symm).vars
            (prodSignML F xs' hxs'_nd).vars := by
          rw [SynMultilinearForm.vars_disjMul]
          exact Finset.disjoint_union_left.mpr ⟨hdisj_wxs', hdisj_vxs'⟩
        have hdisj_w_vxs' : Disjoint (signLin F w).vars
            (SynMultilinearForm.disjMul (signLin F v) (prodSignML F xs' hxs'_nd) hdisj_vxs').vars := by
          rw [SynMultilinearForm.vars_disjMul]
          exact Finset.disjoint_union_right.mpr ⟨hdisj_vw.symm, hdisj_wxs'⟩
        have hdisj_v_wxs' : Disjoint (signLin F v).vars
            (SynMultilinearForm.disjMul (signLin F w) (prodSignML F xs' hxs'_nd) hdisj_wxs').vars := by
          rw [SynMultilinearForm.vars_disjMul]
          exact Finset.disjoint_union_right.mpr ⟨hdisj_vw, hdisj_vxs'⟩
        let ih := prodSignML_pull v xs hcons.2 hv_xs hdisj_vxs'
        let pCong : SynMLEqProof F (prodSignML F (w :: xs) hnd)
            (.disjMul (signLin F w) (.disjMul (signLin F v) (prodSignML F xs' hxs'_nd) hdisj_vxs') hdisj_w_vxs') :=
          (SynMLEqProof.congrDisjMul (by
            exact Finset.disjoint_left.mpr fun u hu1 hu2 => by
              have e1 := Finset.mem_singleton.mp (signLin_vars w hu1); subst e1
              exact hcons.1 (List.mem_toFinset.mp (prodSignML_vars xs hcons.2 hu2)))
            hdisj_w_vxs' (.refl _) ih.1).castEq rfl rfl
        let pSwap :=
          ((SynMLEqProof.mulAssoc (signLin F w) (signLin F v) (prodSignML F xs' hxs'_nd)
              hdisj_vw.symm hdisj_wv_xs' hdisj_vxs' hdisj_w_vxs').symm.trans
            (SynMLEqProof.congrDisjMul hdisj_wv_xs' hdisj_vw_xs'
              (SynMLEqProof.mulComm (signLin F w) (signLin F v) hdisj_vw.symm) (.refl _))).trans
            (SynMLEqProof.mulAssoc (signLin F v) (signLin F w) (prodSignML F xs' hxs'_nd)
              hdisj_vw hdisj_vw_xs' hdisj_wxs' hdisj_v_wxs')
        have hcongr_w : prodSignML F (w :: xs') (List.nodup_cons.mpr ⟨hw_nin', hxs'_nd⟩) =
            prodSignML F ((w :: xs).filter fun u => decide (u ≠ v)) (filter_ne_nodup v hnd) :=
          prodSignML_congr hfilt_eq.symm
        have hrhs : SynMultilinearForm.disjMul (signLin F v)
              (.disjMul (signLin F w) (prodSignML F xs' hxs'_nd) hdisj_wxs') hdisj_v_wxs' =
            .disjMul (signLin F v) (prodSignML F ((w :: xs).filter fun u => decide (u ≠ v))
              (filter_ne_nodup v hnd)) hdisj :=
          disjMul_congr_raw rfl hcongr_w
        exact ⟨(pCong.trans pSwap).castEq rfl hrhs,
          (SynMLEqProof.size_castEq _ rfl hrhs).trans_le (by
            have hpCong_sz : pCong.size = 2 + ih.1.size :=
              (SynMLEqProof.size_castEq _ rfl rfl).trans (by dsimp only [SynMLEqProof.size])
            dsimp only [pSwap, SynMLEqProof.size, List.length_cons]
            have ha1 := synML_size_mulAssoc (signLin F w) (signLin F v) (prodSignML F xs' hxs'_nd)
              hdisj_vw.symm hdisj_wv_xs' hdisj_vxs' hdisj_w_vxs'
            have ha2 := synML_size_mulAssoc (signLin F v) (signLin F w) (prodSignML F xs' hxs'_nd)
              hdisj_vw hdisj_vw_xs' hdisj_wxs' hdisj_v_wxs'
            dsimp only [SynMLEqProof.size] at ha1 ha2 ⊢
            have hih := ih.2
            omega)⟩

private theorem list_toFinset_card_le {α : Type} [DecidableEq α] :
    ∀ xs : List α, xs.toFinset.card ≤ xs.length
  | [] => by simp
  | x :: xs => by
      simp only [List.toFinset_cons, List.length_cons]
      have h1 := Finset.card_insert_le x xs.toFinset
      have h2 := list_toFinset_card_le xs
      omega

private theorem nodup_length_le_sub {N : Nat} (a b : List (Fin N))
    (ha : a.Nodup) (hsub : ∀ x, x ∈ a → x ∈ b) : a.length ≤ b.length := by
  rw [← List.toFinset_card_of_nodup ha]
  exact le_trans (Finset.card_le_card fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))) (list_toFinset_card_le b)

private def prodSignML_perm {F : Type} [CommRing F] {N : Nat} :
    ∀ (xs ys : List (Fin N)) (hx : xs.Nodup) (hy : ys.Nodup)
      (_hmem : ∀ v, v ∈ xs ↔ v ∈ ys),
      { p : SynMLEqProof F (prodSignML F xs hx) (prodSignML F ys hy) //
        p.size ≤ 16 * (xs.length + 1) ^ 2 + 2 }
  | [], ys, _, _, hmem => by
      have hnil : ys = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
        have := (hmem v).mpr hv; cases this
      subst hnil; exact ⟨.refl .one, by simp [SynMLEqProof.size]⟩
  | v :: xs, ys, hx, hy, hmem => by
      have hcons := List.nodup_cons.mp hx
      have hv_ys : v ∈ ys := (hmem v).mp List.mem_cons_self
      let ys' := ys.filter (fun u => decide (u ≠ v))
      have hys'_nd : ys'.Nodup := filter_ne_nodup v hy
      have hdisj_vys' : Disjoint (signLin F v).vars (prodSignML F ys' hys'_nd).vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have e1 := Finset.mem_singleton.mp (signLin_vars v hu1); subst e1
          have := (List.mem_filter.mp (List.mem_toFinset.mp (prodSignML_vars ys' hys'_nd hu2))).2
          exact of_decide_eq_true this rfl
      have hmem' : ∀ w, w ∈ xs ↔ w ∈ ys' := fun w => by
        constructor
        · intro hw
          have hne : w ≠ v := fun heq => hcons.1 (heq ▸ hw)
          exact List.mem_filter.mpr ⟨(hmem w).mp (List.mem_cons_of_mem v hw), decide_eq_true hne⟩
        · intro hw
          obtain ⟨hw_y, hne⟩ := List.mem_filter.mp hw
          rcases List.mem_cons.mp ((hmem w).mpr hw_y) with hweq | hrest
          · exact False.elim (of_decide_eq_true hne hweq)
          · exact hrest
      let pPull := prodSignML_pull (F := F) v ys hy hv_ys hdisj_vys'
      let ih := prodSignML_perm (F := F) xs ys' hcons.2 hys'_nd hmem'
      have hdisj_vxs : Disjoint (signLin F v).vars (prodSignML F xs hcons.2).vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have e1 := Finset.mem_singleton.mp (signLin_vars v hu1); subst e1
          exact hcons.1 (List.mem_toFinset.mp (prodSignML_vars xs hcons.2 hu2))
      let pCong := SynMLEqProof.congrDisjMul hdisj_vxs hdisj_vys' (.refl _) ih.1
      have hlen_ys : ys.length ≤ xs.length + 1 := by
        have := nodup_length_le_sub ys (v :: xs) hy fun w hw => (hmem w).mpr hw
        simpa using this
      exact ⟨(pCong.trans pPull.1.symm).castEq rfl rfl,
        (SynMLEqProof.size_castEq _ rfl rfl).trans_le (by
          show 1 + (1 + 1 + ih.1.size) + (1 + pPull.1.size) ≤ 16 * ((v :: xs).length + 1) ^ 2 + 2
          have hp := pPull.2
          have hih := ih.2
          have hsq : ((v :: xs).length + 1) ^ 2 = (xs.length + 1) ^ 2 + 2 * (xs.length + 1) + 1 := by
            rw [List.length_cons]; ring
          generalize ih.1.size = a at hih ⊢
          generalize pPull.1.size = c at hp ⊢
          rw [hsq]
          omega)⟩

-- Constant-size `cancelVarStepEq` cancelling one shared variable `v` via `mulVarML`.
private def cancelVarStepEq {F : Type} [CommRing F] {N : Nat} (v : Fin N)
    (U W Z : SynMultilinearForm F N) (hvU : v ∉ U.vars) (hvW : v ∉ W.vars) (hvZ : v ∉ Z.vars)
    (ε : F)
    (h_sW : Disjoint (signLin F v).vars W.vars)
    (h_UsW : Disjoint U.vars (SynMultilinearForm.disjMul (signLin F v) W h_sW).vars)
    (h_UW : Disjoint U.vars W.vars)
    (h_sZ : Disjoint (signLin F v).vars Z.vars)
    (h_cW : Disjoint (SynMultilinearForm.add (.one : SynMultilinearForm F N) (.smul (-2 : F) (.const 1))).vars W.vars)
    (h_UcW : Disjoint U.vars (SynMultilinearForm.disjMul (.add .one (.smul (-2 : F) (.const 1))) W h_cW).vars)
    (h_vRest : Disjoint (SynMultilinearForm.var (F := F) v).vars
      (SynMultilinearForm.add
        (.disjMul U (.disjMul (.add .one (.smul (-2 : F) (.const 1))) W h_cW) h_UcW)
        (.smul (-ε) Z)).vars) :
    { pf : SynMLEqProof F
        (.add (.smul 1 (.add (.disjMul U (.disjMul (signLin F v) W h_sW) h_UsW) (.smul (-ε) Z)))
          (.smul (-2) (.disjMul (.var v)
            (.add (.disjMul U (.disjMul (.add .one (.smul (-2 : F) (.const 1))) W h_cW) h_UcW)
              (.smul (-ε) Z)) h_vRest)))
        (.add (.disjMul U W h_UW) (.smul (-ε) (.disjMul (signLin F v) Z h_sZ))) //
      pf.size ≤ 200 } := by
  have hv_UW : Disjoint (SynMultilinearForm.var (F := F) v).vars (SynMultilinearForm.disjMul U W h_UW).vars := by
    rw [SynMultilinearForm.vars_disjMul]
    exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_singleton_left.mpr hvU, Finset.disjoint_singleton_left.mpr hvW⟩
  have h1W : Disjoint (SynMultilinearForm.one : SynMultilinearForm F N).vars W.vars := by simp
  have hvW_disj : Disjoint (SynMultilinearForm.var (F := F) v).vars W.vars :=
    Finset.disjoint_singleton_left.mpr hvW
  have hm2v_W : Disjoint (SynMultilinearForm.smul (-2 : F) (.var v)).vars W.vars := by simpa using hvW_disj
  have hU_vW : Disjoint U.vars (SynMultilinearForm.disjMul (.var v) W hvW_disj).vars := by
    rw [SynMultilinearForm.vars_disjMul]
    exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton_right.mpr hvU, h_UW⟩
  have hU_m2vW : Disjoint U.vars (SynMultilinearForm.disjMul (.smul (-2 : F) (.var v)) W hm2v_W).vars := by
    simpa using hU_vW
  have hU_addW : Disjoint U.vars
      (SynMultilinearForm.add (.disjMul .one W h1W)
        (.disjMul (.smul (-2 : F) (.var v)) W hm2v_W)).vars := by
    rw [SynMultilinearForm.vars_add]
    exact Finset.disjoint_union_right.mpr ⟨by simpa using h_UW, hU_m2vW⟩
  have hvU_disj : Disjoint (SynMultilinearForm.var (F := F) v).vars U.vars :=
    Finset.disjoint_singleton_left.mpr hvU
  have hvZ_disj : Disjoint (SynMultilinearForm.var (F := F) v).vars Z.vars :=
    Finset.disjoint_singleton_left.mpr hvZ
  have h_vUZ : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F N).vars
      (SynMultilinearForm.smul (-ε) Z).vars := by
    simpa using hvZ_disj
  have h_vUW_alt : Disjoint (SynMultilinearForm.disjMul (.var v) U hvU_disj).vars W.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hvW_disj, h_UW⟩
  have h_Uv_W : Disjoint (SynMultilinearForm.disjMul U (.var v) hvU_disj.symm).vars W.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨h_UW, hvW_disj⟩
  -- Part A: `1 • ((U * (signLin v * W)) + (-ε) • Z) = ((U * W) + (-2) • (U * (v * W))) + (-ε) • Z`.
  let T := SynMultilinearForm.disjMul U (.disjMul (.var v) W hvW_disj) hU_vW
  have hU_m2vW_s : Disjoint U.vars (SynMultilinearForm.smul (-2 : F) (.disjMul (.var v) W hvW_disj)).vars := by
    simpa using hU_vW
  let pA_sub : SynMLEqProof F (.disjMul U (.disjMul (signLin F v) W h_sW) h_UsW)
      (.add (.disjMul U W h_UW) (.smul (-2 : F) T)) :=
    (SynMLEqProof.congrDisjMul h_UsW hU_addW (.refl U)
      (SynMLEqProof.rightDistrib (.one : SynMultilinearForm F N) (.smul (-2) (.var v)) W
        h1W hm2v_W h_sW)).trans
      ((SynMLEqProof.leftDistrib U (.disjMul .one W h1W)
          (.disjMul (.smul (-2) (.var v)) W hm2v_W) (by simp [h_UW]) hU_m2vW hU_addW).trans
        (SynMLEqProof.congrAdd
          (SynMLEqProof.congrDisjMul (by simp [h_UW]) h_UW (.refl U) (SynMLEqProof.oneMul W))
          ((SynMLEqProof.congrDisjMul hU_m2vW hU_m2vW_s (.refl U)
              (SynMLEqProof.smulMulLeft (-2) (.var v) W hvW_disj)).trans
            (SynMLEqProof.smulMulRight (-2) U (.disjMul (.var v) W hvW_disj) hU_vW))))
  let pA := (SynMLEqProof.oneSmul _).trans (SynMLEqProof.congrAdd pA_sub (.refl (.smul (-ε) Z)))
  -- Part B: collapse `1 + (-2) • 1` to `const (-1)` and rearrange `v * (U * (const (-1) * W))` to `(-1) • T`.
  have hc1_eq : (1 : F) + (-2) * 1 = -1 := by ring
  let cNeg1Expr : SynMultilinearForm F N := .add .one (.smul (-2 : F) (.const 1))
  let pNeg1_tail : SynMLEqProof F (.const ((1 : F) + (-2 : F) * 1) : SynMultilinearForm F N) (.const (-1 : F)) :=
    (SynMLEqProof.refl _).castEq rfl (by rw [hc1_eq])
  have hpNeg1_tail : pNeg1_tail.size = 1 := SynMLEqProof.size_castEq _ rfl (by rw [hc1_eq])
  let pNeg1 : SynMLEqProof F cNeg1Expr (.const (-1 : F)) :=
    (SynMLEqProof.congrAdd (.refl (.one : SynMultilinearForm F N)) (SynMLEqProof.constSmul (-2) 1)).trans
      ((SynMLEqProof.constAdd (1 : F) ((-2 : F) * 1)).trans pNeg1_tail)
  have hpNeg1_sz : pNeg1.size = 7 := by
    show 1 + (1 + 1 + 1) + (1 + 1 + pNeg1_tail.size) = 7
    rw [hpNeg1_tail]
  have h_c1W : Disjoint (SynMultilinearForm.const (-1 : F) : SynMultilinearForm F N).vars W.vars := by simp
  have h_U_m1W : Disjoint U.vars (SynMultilinearForm.smul (-1 : F) W).vars := by simpa using h_UW
  have h_v_m1UW : Disjoint (SynMultilinearForm.var (F := F) v).vars
      (SynMultilinearForm.smul (-1 : F) (.disjMul U W h_UW)).vars := by
    simpa using hv_UW
  let pVUW : SynMLEqProof F (.disjMul (.var v) (.disjMul U (.disjMul cNeg1Expr W h_cW) h_UcW) (by
        rw [SynMultilinearForm.vars_disjMul]
        exact Finset.disjoint_union_right.mpr ⟨hvU_disj, Finset.disjoint_left.mpr fun u hu1 hu2 => by
          rw [SynMultilinearForm.vars_disjMul] at hu2
          rcases Finset.mem_union.mp hu2 with h | h
          · simp [cNeg1Expr] at h
          · exact Finset.disjoint_left.mp hvW_disj hu1 h⟩))
      (.smul (-1 : F) T) :=
    (SynMLEqProof.congrDisjMul _ h_v_m1UW (.refl (.var v))
      ((SynMLEqProof.congrDisjMul h_UcW h_U_m1W (.refl U)
        ((SynMLEqProof.congrDisjMul h_cW h_c1W pNeg1 (.refl W)).trans
          (SynMLEqProof.constMulEqSmul (-1 : F) W))).trans
        (SynMLEqProof.smulMulRight (-1 : F) U W h_UW))).trans
      ((SynMLEqProof.smulMulRight (-1 : F) (.var v) (.disjMul U W h_UW) hv_UW).trans
        (SynMLEqProof.congrSmul (-1 : F)
          ((SynMLEqProof.mulAssoc (.var v) U W hvU_disj h_vUW_alt h_UW hv_UW).symm.trans
            ((SynMLEqProof.congrDisjMul h_vUW_alt h_Uv_W
              (SynMLEqProof.mulComm (.var v) U hvU_disj) (.refl W)).trans
              (SynMLEqProof.mulAssoc U (.var v) W hvU_disj.symm h_Uv_W hvW_disj hU_vW)))))
  have hm2m1 : (-2 : F) * (-1) = 2 := by ring
  let pBl_tail : SynMLEqProof F (.smul ((-2 : F) * (-1)) T) (.smul (2 : F) T) :=
    (SynMLEqProof.refl (.smul 2 T)).castEq (by rw [hm2m1]) rfl
  have hpBl_tail : pBl_tail.size = 1 :=
    SynMLEqProof.size_castEq _ (by rw [hm2m1]) rfl
  let pB_l : SynMLEqProof F
      (.smul (-2 : F) (.disjMul (.var v) (.disjMul U (.disjMul cNeg1Expr W h_cW) h_UcW) _))
      (.smul (2 : F) T) :=
    (SynMLEqProof.congrSmul (-2) pVUW).trans ((SynMLEqProof.smulSmul (-2) (-1) T).trans pBl_tail)
  have hm2e : (-2 : F) * (-ε) = (-ε) * (-2) := by ring
  let Z' := SynMultilinearForm.disjMul (.smul (-2 : F) (.var v)) Z (by simpa using hvZ_disj)
  let pBr_mid : SynMLEqProof F
      (.smul ((-2 : F) * (-ε)) (.disjMul (.var v) Z hvZ_disj))
      (.smul ((-ε) * (-2)) (.disjMul (.var v) Z hvZ_disj)) :=
    (SynMLEqProof.refl _).castEq (by rw [hm2e]) rfl
  have hpBr_mid : pBr_mid.size = 1 :=
    SynMLEqProof.size_castEq _ (by rw [hm2e]) rfl
  let pB_r : SynMLEqProof F (.smul (-2 : F) (.disjMul (.var v) (.smul (-ε) Z) h_vUZ)) (.smul (-ε) Z') :=
    (SynMLEqProof.congrSmul (-2) (SynMLEqProof.smulMulRight (-ε) (.var v) Z hvZ_disj)).trans
      ((SynMLEqProof.smulSmul (-2) (-ε) (.disjMul (.var v) Z hvZ_disj)).trans
        (pBr_mid.trans
          ((SynMLEqProof.smulSmul (-ε) (-2) (.disjMul (.var v) Z hvZ_disj)).symm.trans
            (SynMLEqProof.congrSmul (-ε) (SynMLEqProof.smulMulLeft (-2) (.var v) Z hvZ_disj).symm))))
  let pB :=
    (SynMLEqProof.congrSmul (-2)
      (SynMLEqProof.leftDistrib (.var v) (.disjMul U (.disjMul cNeg1Expr W h_cW) h_UcW)
        (.smul (-ε) Z) _ h_vUZ h_vRest)).trans
      ((SynMLEqProof.smulAdd (-2) _ _).trans (SynMLEqProof.congrAdd pB_l pB_r))
  -- Combine `((U * W + (-2) • T) + (-ε) • Z) + (2 • T + (-ε) • Z')`.
  let UW := SynMultilinearForm.disjMul U W h_UW
  let m2T := SynMultilinearForm.smul (-2 : F) T
  let p2T := SynMultilinearForm.smul (2 : F) T
  let eZ := SynMultilinearForm.smul (-ε) Z
  let eZ' := SynMultilinearForm.smul (-ε) Z'
  let pCancelT : SynMLEqProof F
      (.add (.add (.add UW m2T) eZ) (.add p2T eZ'))
      (.add UW (.add eZ eZ')) :=
    (SynMLEqProof.congrAdd (SynMLEqProof.addAssoc UW m2T eZ) (.refl (.add p2T eZ'))).trans
      ((SynMLEqProof.addAssoc UW (.add m2T eZ) (.add p2T eZ')).trans
        (SynMLEqProof.congrAdd (.refl UW)
          ((SynMLEqProof.addFourSwap m2T eZ p2T eZ').trans
            ((SynMLEqProof.congrAdd (smulCombineEq (-2) 2 0 (by ring) T) (.refl (.add eZ eZ'))).trans
              ((SynMLEqProof.congrAdd (SynMLEqProof.zeroSmul T) (.refl (.add eZ eZ'))).trans
                (SynMLEqProof.zeroAdd (.add eZ eZ')))))))
  have h1Z : Disjoint (SynMultilinearForm.one : SynMultilinearForm F N).vars Z.vars := by simp
  let pFactorZ : SynMLEqProof F (.add eZ eZ') (.smul (-ε) (.disjMul (signLin F v) Z h_sZ)) :=
    (SynMLEqProof.smulAdd (-ε) Z Z').symm.trans
      (SynMLEqProof.congrSmul (-ε)
        ((SynMLEqProof.congrAdd (SynMLEqProof.oneMul Z).symm (.refl Z')).trans
          (SynMLEqProof.rightDistrib (.one : SynMultilinearForm F N) (.smul (-2) (.var v)) Z
            h1Z (by simpa using hvZ_disj) h_sZ).symm))
  let pAll := (SynMLEqProof.congrAdd pA pB).trans
    (pCancelT.trans (SynMLEqProof.congrAdd (.refl UW) pFactorZ))
  exact ⟨pAll.castEq rfl rfl, (SynMLEqProof.size_castEq pAll rfl rfl).trans_le (by
    have hs2 := synML_size_rightDistrib (.one : SynMultilinearForm F N) (.smul (-2) (.var v)) W h1W hm2v_W h_sW
    have hs3 := synML_size_oneMul W
    have hs5 := synML_size_smulMulRight (-2 : F) U (.disjMul (.var v) W hvW_disj) hU_vW
    have hs6 := synML_size_oneMul Z
    have hs7 := synML_size_rightDistrib (.one : SynMultilinearForm F N) (.smul (-2) (.var v)) Z
      h1Z (by simpa using hvZ_disj) h_sZ
    have hs8 := synML_size_addFourSwap_le m2T eZ p2T eZ'
    have hs9 := smulCombineEq_size (-2 : F) 2 0 (by ring) T
    have hs10 := synML_size_smulMulRight (-1 : F) U W h_UW
    have hs11 := synML_size_smulMulRight (-1 : F) (.var v) (.disjMul U W h_UW) hv_UW
    have hs15 := synML_size_smulMulRight (-ε) (.var v) Z hvZ_disj
    have eA_sub : pA_sub.size = 1 + (1 + 1 +
        (SynMLEqProof.rightDistrib (.one : SynMultilinearForm F N) (.smul (-2) (.var v)) W
          h1W hm2v_W h_sW).size) +
        (1 + 1 + (1 + (1 + 1 + (SynMLEqProof.oneMul W).size) + (1 + (1 + 1 + 1) +
          (SynMLEqProof.smulMulRight (-2 : F) U (.disjMul (.var v) W hvW_disj) hU_vW).size))) := rfl
    have eA : pA.size = 1 + 1 + (1 + pA_sub.size + 1) := rfl
    have eVUW : pVUW.size = 1 + (1 + 1 + (1 + (1 + 1 + (1 + (1 + pNeg1.size + 1) + 1)) +
        (SynMLEqProof.smulMulRight (-1 : F) U W h_UW).size)) +
        (1 + (SynMLEqProof.smulMulRight (-1 : F) (.var v) (.disjMul U W h_UW) hv_UW).size +
          (1 + (1 + (1 + 1) + (1 + (1 + 1 + 1) + 1)))) := rfl
    have eB_l : pB_l.size = 1 + (1 + pVUW.size) + (1 + 1 + pBl_tail.size) := rfl
    have eB_r : pB_r.size = 1 + (1 + (SynMLEqProof.smulMulRight (-ε) (.var v) Z hvZ_disj).size) +
        (1 + 1 + (1 + pBr_mid.size + (1 + (1 + 1) + (1 + (1 + 1))))) := rfl
    have eB : pB.size = 1 + (1 + 1) + (1 + 1 + (1 + pB_l.size + pB_r.size)) := rfl
    have eC : pCancelT.size = 1 + (1 + 1 + 1) + (1 + 1 + (1 + 1 +
        (1 + (SynMLEqProof.addFourSwap m2T eZ p2T eZ').size +
          (1 + (1 + (smulCombineEq (-2 : F) 2 0 (by ring) T).size + 1) + (1 + (1 + 1 + 1) + 1))))) := rfl
    have eF : pFactorZ.size = 1 + (1 + 1) + (1 + (1 + (1 + (1 + (SynMLEqProof.oneMul Z).size) + 1) +
        (1 + (SynMLEqProof.rightDistrib (.one : SynMultilinearForm F N) (.smul (-2) (.var v)) Z
          h1Z (by simpa using hvZ_disj) h_sZ).size))) := rfl
    have eAll : pAll.size = 1 + (1 + pA.size + pB.size) + (1 + pCancelT.size + (1 + 1 + pFactorZ.size)) := rfl
    omega)⟩

-- Substitution of `1` for `v` inside `cur = U * (signLin v * W) + (-ε) • Z` when `v ∉ vars(U, W, Z)`.
private theorem substConst_cancelForm_eq {F : Type} [CommRing F] {N : Nat} (v : Fin N)
    (U W Z : SynMultilinearForm F N) (hvU : v ∉ U.vars) (hvW : v ∉ W.vars) (hvZ : v ∉ Z.vars)
    (ε : F)
    (h_sW : Disjoint (signLin F v).vars W.vars)
    (h_UsW : Disjoint U.vars (SynMultilinearForm.disjMul (signLin F v) W h_sW).vars)
    (h_cW : Disjoint (SynMultilinearForm.add (.one : SynMultilinearForm F N) (.smul (-2 : F) (.const 1))).vars W.vars)
    (h_UcW : Disjoint U.vars (SynMultilinearForm.disjMul (.add .one (.smul (-2 : F) (.const 1))) W h_cW).vars) :
    SynMultilinearForm.substConst v 1
        (.add (.disjMul U (.disjMul (signLin F v) W h_sW) h_UsW) (.smul (-ε) Z)) =
      .add (.disjMul U (.disjMul (.add .one (.smul (-2 : F) (.const 1))) W h_cW) h_UcW) (.smul (-ε) Z) := by
  apply SynMultilinearForm.ext_raw
  dsimp only [SynMultilinearForm.substConst, SynMultilinearForm.add, SynMultilinearForm.disjMul,
    SynMultilinearForm.smul, signLin, SynMultilinearForm.one, SynMultilinearForm.var,
    SynMultilinearForm.const, MultilinearFormulaAndLogProdCore.RawMLFormula.substConst]
  rw [MultilinearFormulaAndLogProdCore.RawMLFormula.substConst_eq_self_of_notMem 1 hvU,
    MultilinearFormulaAndLogProdCore.RawMLFormula.substConst_eq_self_of_notMem 1 hvW,
    MultilinearFormulaAndLogProdCore.RawMLFormula.substConst_eq_self_of_notMem 1 hvZ]
  simp [MultilinearFormulaAndLogProdCore.RawMLFormula.substConst]

-- Shifting the head `v` of `v :: rem` into the accumulated `done` list preserves the union.
private theorem mem_cons_shift {N : Nat} (v : Fin N) (rem done fd : List (Fin N))
    (hfd : ∀ u, u ∈ fd ↔ u ∈ rem ∨ u ∈ v :: done) : ∀ u, u ∈ fd ↔ u ∈ v :: rem ∨ u ∈ done := by
  intro u
  rw [hfd u, List.mem_cons, List.mem_cons]
  tauto

-- Cancel shared variables `rem` one by one via `mulVarMLLine` + `linComb` + `cancelVarStepEq`.
private def cancelSharedVarsAux {F : Type} [CommRing F] {N : Nat}
    {axioms : List (SynMultilinearForm F N)}
    (A : List (Fin N)) (hA : A.Nodup) (ε : F) :
    ∀ (rem done : List (Fin N)) (hrem : rem.Nodup) (hdone : done.Nodup)
      (_hdisj_Ar : ∀ v ∈ A, v ∉ rem) (_hdisj_Ad : ∀ v ∈ A, v ∉ done) (_hdisj_rd : ∀ v ∈ rem, v ∉ done)
      (st : fMCState F axioms) (idx : Fin st.lines.length)
      (hU_r : Disjoint (prodSignML F A hA).vars (prodSignML F rem hrem).vars)
      (_hcur : st.lines[idx.val]'idx.isLt =
        .add (.disjMul (prodSignML F A hA) (prodSignML F rem hrem) hU_r)
          (.smul (-ε) (prodSignML F done hdone))),
      { res : (st' : fMCState F axioms) ×
          (finalDone : List (Fin N)) ×
          { p : PProd (finalDone.Nodup ∧ (∀ v, v ∈ finalDone ↔ v ∈ rem ∨ v ∈ done) ∧
              ∀ v ∈ A, v ∉ finalDone) (Fin st'.lines.length) //
            ∃ _ : Disjoint (prodSignML F A hA).vars (prodSignML F finalDone p.1.1).vars,
              st'.lines[p.2.val]'p.2.isLt =
                .add (prodSignML F A hA) (.smul (-ε) (prodSignML F finalDone p.1.1)) } //
        st.Extends res.1 ∧
        res.1.deriv.traceSize ≤
          st.deriv.traceSize + 80 * (rem.length + 1) * (A.length + rem.length + done.length + 10) }
  | [], done, hrem, hdone, hAr, hAd, hrd, st, idx, hU_r, hcur => by
      let target := SynMultilinearForm.add (prodSignML F A hA) (.smul (-ε) (prodSignML F done hdone))
      have h1 : prodSignML F ([] : List (Fin N)) hrem = .one := rfl
      have hdisj_one : Disjoint (prodSignML F A hA).vars
          (SynMultilinearForm.one : SynMultilinearForm F N).vars := by simp
      have hdm : SynMultilinearForm.disjMul (prodSignML F A hA) .one hdisj_one =
          SynMultilinearForm.disjMul (prodSignML F A hA)
            (prodSignML F ([] : List (Fin N)) hrem) hU_r :=
        disjMul_congr_raw rfl h1.symm
      let pLeft : SynMLEqProof F (.disjMul (prodSignML F A hA) (prodSignML F ([] : List (Fin N)) hrem) hU_r)
          (prodSignML F A hA) :=
        (SynMLEqProof.mulOne (prodSignML F A hA)).castEq hdm rfl
      have hpLeft_sz : pLeft.size = 5 :=
        (SynMLEqProof.size_castEq _ hdm rfl).trans (synML_size_mulOne (prodSignML F A hA))
      let eqv : SynMLEqProof F (st.lines[idx.val]'idx.isLt) target :=
        (SynMLEqProof.congrAdd pLeft (.refl (.smul (-ε) (prodSignML F done hdone)))).castEq hcur.symm rfl
      let st1 := st.snoc (.eqRewrite idx target eqv)
      let outIdx := st.lastIdx (.eqRewrite idx target eqv)
      have hout : st1.lines[outIdx.val]'outIdx.isLt = target := by
        simp [st1, outIdx, fMCState.get_lastIdx, fMCStep.formula]
      refine ⟨⟨st1, done, ⟨⟨hdone, fun v => by simp, hAd⟩, outIdx⟩,
        prodSignML_disjoint hA hdone hAd, hout⟩, fMCState.Extends.snoc st _, ?_⟩
      change st1.deriv.traceSize ≤ _
      have htr : st1.deriv.traceSize = st.deriv.traceSize + (target.size + eqv.size) := by
        dsimp only [st1]; rw [fMCState.traceSize_snoc]; rfl
      have ht_sz : target.size ≤ 6 * A.length + 6 * done.length + 5 := by
        dsimp only [target]; rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul]
        have h1' := prodSignML_size (F := F) A hA
        have h2' := prodSignML_size (F := F) done hdone
        omega
      have he_sz : eqv.size ≤ 8 :=
        (SynMLEqProof.size_castEq _ hcur.symm rfl).trans_le
          (show 1 + pLeft.size + 1 ≤ 8 by omega)
      simp only [List.length_nil, Nat.zero_add, Nat.mul_one]
      omega
  | v :: rem, done, hrem, hdone, hAr, hAd, hrd, st, idx, hU_r, hcur => by
      have hcons := List.nodup_cons.mp hrem
      have hv_nin_A : v ∉ A := fun hm => hAr v hm List.mem_cons_self
      have hv_nin_done : v ∉ done := hrd v List.mem_cons_self
      let U := prodSignML F A hA
      let W := prodSignML F rem hcons.2
      let Z := prodSignML F done hdone
      have hvU : v ∉ U.vars := prodSignML_notMem_vars hA hv_nin_A
      have hvW : v ∉ W.vars := prodSignML_notMem_vars hcons.2 hcons.1
      have hvZ : v ∉ Z.vars := prodSignML_notMem_vars hdone hv_nin_done
      have h_sW : Disjoint (signLin F v).vars W.vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have e1 := Finset.mem_singleton.mp (signLin_vars v hu1); subst e1; exact hvW hu2
      have h_UW : Disjoint U.vars W.vars :=
        prodSignML_disjoint hA hcons.2 fun u huA hurem => hAr u huA (List.mem_cons_of_mem v hurem)
      have h_UsW : Disjoint U.vars (SynMultilinearForm.disjMul (signLin F v) W h_sW).vars := by
        rw [SynMultilinearForm.vars_disjMul]
        exact Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_left.mpr fun u hu1 hu2 => by
            have e1 := Finset.mem_singleton.mp (signLin_vars v hu2); subst e1; exact hvU hu1, h_UW⟩
      have h_sZ : Disjoint (signLin F v).vars Z.vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have e1 := Finset.mem_singleton.mp (signLin_vars v hu1); subst e1; exact hvZ hu2
      have h_cW : Disjoint
          (SynMultilinearForm.add (.one : SynMultilinearForm F N) (.smul (-2 : F) (.const 1))).vars
          W.vars := by
        simp
      have h_UcW : Disjoint U.vars
          (SynMultilinearForm.disjMul (.add .one (.smul (-2 : F) (.const 1))) W h_cW).vars := by
        simpa [SynMultilinearForm.vars_disjMul] using h_UW
      have h_vRest : Disjoint (SynMultilinearForm.var (F := F) v).vars
          (SynMultilinearForm.add
            (.disjMul U (.disjMul (.add .one (.smul (-2 : F) (.const 1))) W h_cW) h_UcW)
            (.smul (-ε) Z)).vars := by
        rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_disjMul]
        simp only [SynMultilinearForm.vars_var, SynMultilinearForm.vars_smul, SynMultilinearForm.vars_add,
          SynMultilinearForm.vars_one, SynMultilinearForm.vars_const, Finset.empty_union, Finset.union_empty,
          Finset.disjoint_singleton_left, Finset.mem_union]
        intro hmem
        rcases hmem with (h1 | h2) | h3
        · exact hvU h1
        · exact hvW h2
        · exact hvZ h3
      have hprod_eq : prodSignML F (v :: rem) hrem = .disjMul (signLin F v) W h_sW := by
        dsimp only [prodSignML, prodSignMLAux, W]
      let curForm := SynMultilinearForm.add (.disjMul U (.disjMul (signLin F v) W h_sW) h_UsW) (.smul (-ε) Z)
      have hcur' : st.lines[idx.val]'idx.isLt = curForm := by
        rw [hcur]
        exact congrArg (fun x => SynMultilinearForm.add x (.smul (-ε) Z))
          (disjMul_congr_raw rfl hprod_eq)
      let st1 := st.snoc (.mulVarMLLine v idx)
      let mulIdx := st.lastIdx (.mulVarMLLine v idx)
      let idx1 := fMCState.castIdx (fMCState.Extends.snoc st (.mulVarMLLine v idx)) idx
      have hidx1 : st1.lines[idx1.val]'idx1.isLt = curForm := by
        rw [fMCState.get_castIdx]; exact hcur'
      have hmul : st1.lines[mulIdx.val]'mulIdx.isLt = SynMultilinearForm.mulVarML v curForm := by
        have h := st.get_lastIdx (.mulVarMLLine v idx)
        dsimp only [fMCStep.formula] at h
        simpa [st1, mulIdx, hcur'] using h
      let st2 := st1.snoc (.linComb 1 idx1 (-2) mulIdx)
      let lcIdx := st1.lastIdx (.linComb 1 idx1 (-2) mulIdx)
      have hsubst : SynMultilinearForm.mulVarML v curForm =
          .disjMul (.var v) (.add (.disjMul U (.disjMul (.add .one (.smul (-2 : F) (.const 1))) W h_cW) h_UcW)
            (.smul (-ε) Z)) h_vRest := by
        dsimp only [SynMultilinearForm.mulVarML, curForm]
        exact disjMul_congr_raw rfl
          (substConst_cancelForm_eq v U W Z hvU hvW hvZ ε h_sW h_UsW h_cW h_UcW)
      have hlc : st2.lines[lcIdx.val]'lcIdx.isLt =
          .add (.smul 1 curForm)
            (.smul (-2) (.disjMul (.var v)
              (.add (.disjMul U (.disjMul (.add .one (.smul (-2 : F) (.const 1))) W h_cW) h_UcW)
                (.smul (-ε) Z)) h_vRest)) := by
        have h := st1.get_lastIdx (.linComb 1 idx1 (-2) mulIdx)
        dsimp only [fMCStep.formula] at h
        rw [hidx1, hmul, hsubst] at h
        exact h
      let nextDone := v :: done
      have hnextDone : nextDone.Nodup := List.nodup_cons.mpr ⟨hv_nin_done, hdone⟩
      have hprod_nd : prodSignML F nextDone hnextDone = .disjMul (signLin F v) Z h_sZ := by
        dsimp only [prodSignML, prodSignMLAux, Z]; rfl
      let stepTarget := SynMultilinearForm.add (.disjMul U W h_UW) (.smul (-ε) (prodSignML F nextDone hnextDone))
      let pStep := cancelVarStepEq v U W Z hvU hvW hvZ ε h_sW h_UsW h_UW h_sZ h_cW h_UcW h_vRest
      let eqv : SynMLEqProof F (st2.lines[lcIdx.val]'lcIdx.isLt) stepTarget :=
        pStep.1.castEq hlc.symm (by dsimp only [stepTarget, nextDone, prodSignML, prodSignMLAux, Z])
      let st3 := st2.snoc (.eqRewrite lcIdx stepTarget eqv)
      let nextIdx := st2.lastIdx (.eqRewrite lcIdx stepTarget eqv)
      have hnext : st3.lines[nextIdx.val]'nextIdx.isLt = stepTarget := by
        simp [st3, nextIdx, fMCState.get_lastIdx, fMCStep.formula]
      have hAr' : ∀ u ∈ A, u ∉ rem := fun u huA hurem => hAr u huA (List.mem_cons_of_mem v hurem)
      have hAd' : ∀ u ∈ A, u ∉ nextDone := fun u huA hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hv_nin_A huA
        · exact hAd u huA hu'
      have hrd' : ∀ u ∈ rem, u ∉ nextDone := fun u hurem hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hcons.1 hurem
        · exact hrd u (List.mem_cons_of_mem v hurem) hu'
      let recRes := cancelSharedVarsAux A hA ε rem nextDone hcons.2 hnextDone hAr' hAd' hrd' st3 nextIdx h_UW hnext
      have hext : st.Extends recRes.1.1 :=
        (fMCState.Extends.snoc st _).trans ((fMCState.Extends.snoc st1 _).trans
          ((fMCState.Extends.snoc st2 _).trans recRes.2.1))
      refine ⟨⟨recRes.1.1, recRes.1.2.1, ⟨⟨recRes.1.2.2.1.1.1,
        mem_cons_shift v rem done _ recRes.1.2.2.1.1.2.1, recRes.1.2.2.1.1.2.2⟩,
        recRes.1.2.2.1.2⟩, recRes.1.2.2.2⟩, hext, ?_⟩
      have hU_sz : U.size ≤ 6 * A.length + 1 := prodSignML_size (F := F) A hA
      have hW_sz : W.size ≤ 6 * rem.length + 1 := prodSignML_size (F := F) rem hcons.2
      have hZ_sz : Z.size ≤ 6 * done.length + 1 := prodSignML_size (F := F) done hdone
      have hcur_sz : curForm.size ≤ 6 * (A.length + rem.length + done.length) + 16 := by
        dsimp only [curForm]; rw [SynMultilinearForm.size_add, SynMultilinearForm.size_disjMul,
          SynMultilinearForm.size_disjMul, signLin_size, SynMultilinearForm.size_smul]; omega
      have hmul_sz : (SynMultilinearForm.mulVarML v curForm).size ≤ curForm.size + 4 := by
        dsimp only [SynMultilinearForm.mulVarML]
        rw [SynMultilinearForm.size_disjMul, SynMultilinearForm.size_var]
        have hs : (SynMultilinearForm.substConst v 1 curForm).size = curForm.size :=
          MultilinearFormulaAndLogProdCore.RawMLFormula.substConst_size v 1 curForm.form.raw
        omega
      have hst_sz : stepTarget.size ≤ 6 * (A.length + rem.length + done.length) + 18 := by
        dsimp only [stepTarget]; rw [SynMultilinearForm.size_add, SynMultilinearForm.size_disjMul,
          SynMultilinearForm.size_smul, hprod_nd, SynMultilinearForm.size_disjMul, signLin_size]; omega
      have heqv_sz : eqv.size ≤ 200 :=
        (SynMLEqProof.size_castEq _ hlc.symm _).trans_le pStep.2
      have htr3 : st3.deriv.traceSize = st.deriv.traceSize +
          ((SynMultilinearForm.mulVarML v curForm).size + 1) +
          ((SynMultilinearForm.add (.smul 1 curForm) (.smul (-2) (SynMultilinearForm.mulVarML v curForm))).size + 1) +
          (stepTarget.size + eqv.size) := by
        dsimp only [st3, st2, st1]
        repeat rw [fMCState.traceSize_snoc]
        dsimp only [fMCStep.stepSize]
        have hf1 : (fMCStep.mulVarMLLine (F := F) (axioms := axioms) v idx).formula =
            SynMultilinearForm.mulVarML v curForm := by
          dsimp only [fMCStep.formula]; rw [hcur']
        have hf2 : (fMCStep.linComb (F := F) (axioms := axioms) 1 idx1 (-2) mulIdx).formula =
            SynMultilinearForm.add (.smul 1 curForm) (.smul (-2) (SynMultilinearForm.mulVarML v curForm)) := by
          dsimp only [fMCStep.formula]; rw [hidx1, hmul]
        rw [hf1, hf2]
      have hlc_sz : (SynMultilinearForm.add (.smul 1 curForm)
          (.smul (-2) (SynMultilinearForm.mulVarML v curForm))).size ≤ 2 * curForm.size + 8 := by
        rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul, SynMultilinearForm.size_smul]; omega
      let M := A.length + (v :: rem).length + done.length + 10
      have hM_eq : A.length + rem.length + nextDone.length + 10 = M := by
        dsimp only [nextDone, M]; simp only [List.length_cons]; omega
      have hrec : recRes.1.1.deriv.traceSize ≤ st3.deriv.traceSize + 80 * (rem.length + 1) * M :=
        le_trans recRes.2.2 (by rw [hM_eq])
      have hstep80 : ((SynMultilinearForm.mulVarML v curForm).size + 1) +
          ((SynMultilinearForm.add (.smul 1 curForm)
            (.smul (-2) (SynMultilinearForm.mulVarML v curForm))).size + 1) +
          (stepTarget.size + eqv.size) ≤ 80 * M := by
        dsimp only [M]; simp only [List.length_cons]; omega
      have hmul_sum : 80 * M + 80 * (rem.length + 1) * M = 80 * ((v :: rem).length + 1) * M := by
        simp only [List.length_cons]; ring
      change recRes.1.1.deriv.traceSize ≤ st.deriv.traceSize + 80 * ((v :: rem).length + 1) * M
      generalize recRes.1.1.deriv.traceSize = tr at hrec ⊢
      omega

-- Combine `(U + (-ε₁) • I)` and `(B * I) + (-ε₂)` after multiplying the first by `B` on the right.
private def mergeDisjointStepEq {F : Type} [CommRing F] {N : Nat}
    (U B I : SynMultilinearForm F N) (ε₁ ε₂ : F)
    (_hUI : Disjoint U.vars I.vars) (hUB : Disjoint U.vars B.vars)
    (hBI : Disjoint B.vars I.vars)
    (h_UIB : Disjoint (SynMultilinearForm.add U (.smul (-ε₁) I)).vars B.vars) :
    { pf : SynMLEqProof F
        (.add (.smul 1 (.disjMul (.add U (.smul (-ε₁) I)) B h_UIB))
          (.smul ε₁ (.add (.disjMul B I hBI) (.const (-ε₂)))))
        (.add (.disjMul U B hUB) (.const (-(ε₁ * ε₂)))) //
      pf.size ≤ 60 } := by
  have hmI_B : Disjoint (SynMultilinearForm.smul (-ε₁) I).vars B.vars := by simpa using hBI.symm
  let UB := SynMultilinearForm.disjMul U B hUB
  let BI := SynMultilinearForm.disjMul B I hBI
  let pL : SynMLEqProof F (.smul 1 (.disjMul (.add U (.smul (-ε₁) I)) B h_UIB))
      (.add UB (.smul (-ε₁) BI)) :=
    (SynMLEqProof.oneSmul _).trans
      ((SynMLEqProof.rightDistrib U (.smul (-ε₁) I) B hUB hmI_B h_UIB).trans
        (SynMLEqProof.congrAdd (.refl UB)
          ((SynMLEqProof.smulMulLeft (-ε₁) I B hBI.symm).trans
            (SynMLEqProof.congrSmul (-ε₁) (SynMLEqProof.mulComm I B hBI.symm)))))
  let pConstMul_tail : SynMLEqProof F (n := N) (.const (ε₁ * (-ε₂))) (.const (-(ε₁ * ε₂))) :=
    (SynMLEqProof.refl (.const (-(ε₁ * ε₂)) : SynMultilinearForm F N)).castEq
      (by congr 1; ring) rfl
  have hpConstMul_tail : pConstMul_tail.size = 1 := SynMLEqProof.size_castEq _ _ _
  let pConstMul : SynMLEqProof F (n := N) (.smul ε₁ (.const (-ε₂))) (.const (-(ε₁ * ε₂))) :=
    (SynMLEqProof.constSmul ε₁ (-ε₂)).trans pConstMul_tail
  have hpConstMul : pConstMul.size = 3 := by
    dsimp only [pConstMul, SynMLEqProof.size]; omega
  let pR : SynMLEqProof F (.smul ε₁ (.add BI (.const (-ε₂))))
      (.add (.smul ε₁ BI) (.const (-(ε₁ * ε₂)))) :=
    (SynMLEqProof.smulAdd ε₁ BI (.const (-ε₂))).trans
      (SynMLEqProof.congrAdd (.refl (.smul ε₁ BI)) pConstMul)
  let mBI := SynMultilinearForm.smul (-ε₁) BI
  let pBI := SynMultilinearForm.smul ε₁ BI
  let cTerm : SynMultilinearForm F N := SynMultilinearForm.const (-(ε₁ * ε₂))
  let pCancel : SynMLEqProof F (.add (.add UB mBI) (.add pBI cTerm)) (.add UB cTerm) :=
    (SynMLEqProof.addAssoc UB mBI (.add pBI cTerm)).trans
      (SynMLEqProof.congrAdd (.refl UB)
        ((SynMLEqProof.addAssoc mBI pBI cTerm).symm.trans
          ((SynMLEqProof.congrAdd
            ((SynMLEqProof.addComm mBI pBI).trans (smulAddNegZero ε₁ BI))
            (.refl cTerm)).trans
            (SynMLEqProof.zeroAdd cTerm))))
  exact ⟨(SynMLEqProof.congrAdd pL pR).trans pCancel, by
    have h1 := synML_size_rightDistrib U (.smul (-ε₁) I) B hUB hmI_B h_UIB
    have h2 := smulAddNegZero_size ε₁ BI
    have eL : pL.size = 1 + 1 + (1 + (SynMLEqProof.rightDistrib U (.smul (-ε₁) I) B hUB hmI_B h_UIB).size +
        (1 + 1 + (1 + 1 + (1 + 1)))) := rfl
    have eR : pR.size = 1 + 1 + (1 + 1 + pConstMul.size) := rfl
    have eC : pCancel.size = 1 + 1 + (1 + 1 + (1 + (1 + 1) +
        (1 + (1 + (1 + 1 + (smulAddNegZero ε₁ BI).size) + 1) + 1))) := rfl
    show 1 + (1 + pL.size + pR.size) + pCancel.size ≤ 60
    omega⟩

private theorem nodup_length_le_fin {N : Nat} (xs : List (Fin N)) (hnd : xs.Nodup) :
    xs.length ≤ N := by
  have h1 : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hnd
  have h2 : xs.toFinset.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

-- Generic Stage 2 step folding one parity equation `(rowVars, rowSign)` into `(curVars, curSign)`.
private noncomputable def foldParityStep {F : Type} [CommRing F] {N D : Nat}
    {axioms : List (SynMultilinearForm F N)} (st : fMCState F axioms) (zeroIdx : Fin st.lines.length)
    (hzero : st.lines[zeroIdx.val]'zeroIdx.isLt = .zero)
    (curVars : List (Fin N)) (hcurNd : curVars.Nodup) (curSign : Bool)
    (curIdx : Fin st.lines.length)
    (hcur : st.lines[curIdx.val]'curIdx.isLt = parityRowTarget F curVars hcurNd curSign)
    (rowVars : List (Fin N)) (hrowNd : rowVars.Nodup) (hrowLen : rowVars.length ≤ D) (rowSign : Bool)
    (hax : ∀ c ∈ parityClausesAux rowVars rowSign, clauseMLForm F c ∈ axioms) :
    { res : (st' : fMCState F axioms) ×
        (nextVars : List (Fin N)) ×
        { p : PProd (nextVars.Nodup ∧
            (∀ v, v ∈ nextVars ↔ (v ∈ curVars ∧ v ∉ rowVars) ∨ (v ∈ rowVars ∧ v ∉ curVars)))
            (Fin st'.lines.length × Fin st'.lines.length) //
          st'.lines[p.2.1.val]'p.2.1.isLt = .zero ∧
          st'.lines[p.2.2.val]'p.2.2.isLt =
            parityRowTarget F nextVars p.1.1 (xor curSign rowSign) } //
      st.Extends res.1 ∧
      res.1.deriv.traceSize ≤
        st.deriv.traceSize + 500 * (D + 2) * 4 ^ D + 250 * (D + 2) * (N + D + 12) ^ 2 } := by
  -- Step 1: derive `parityRowTarget F rowVars hrowNd rowSign`.
  let rowRes := deriveParityRowSign st zeroIdx hzero rowVars hrowNd hrowLen rowSign hax
  let st1 := rowRes.1.1
  let rowIdx1 := rowRes.1.2.1
  have hrow1 : st1.lines[rowIdx1.val]'rowIdx1.isLt = parityRowTarget F rowVars hrowNd rowSign :=
    rowRes.1.2.2
  let zeroIdx1 := fMCState.castIdx rowRes.2.1 zeroIdx
  have hzero1 : st1.lines[zeroIdx1.val]'zeroIdx1.isLt = .zero := by rw [fMCState.get_castIdx]; exact hzero
  let curIdx1 := fMCState.castIdx rowRes.2.1 curIdx
  have hcur1 : st1.lines[curIdx1.val]'curIdx1.isLt = parityRowTarget F curVars hcurNd curSign := by
    rw [fMCState.get_castIdx]; exact hcur
  -- Step 2a: partition `curVars` into `A` and `I`, rewrite `curIdx1` to `(prodSignML A * prodSignML I) + (-ε₁) • 1`.
  let A := curVars.filter (fun v => decide (v ∉ rowVars))
  let I := curVars.filter (fun v => decide (v ∈ rowVars))
  let B := rowVars.filter (fun v => decide (v ∉ curVars))
  have hA : A.Nodup := hcurNd.sublist List.filter_sublist
  have hI : I.Nodup := hcurNd.sublist List.filter_sublist
  have hB : B.Nodup := hrowNd.sublist List.filter_sublist
  have hcur_len : curVars.length ≤ N := nodup_length_le_fin curVars hcurNd
  have hA_len : A.length ≤ N := nodup_length_le_fin A hA
  have hI_len : I.length ≤ D := by
    have hsub : I.toFinset ⊆ rowVars.toFinset := fun v hv =>
      List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2)
    have h1 : I.toFinset.card = I.length := List.toFinset_card_of_nodup hI
    have h2 : rowVars.toFinset.card = rowVars.length := List.toFinset_card_of_nodup hrowNd
    have h3 := Finset.card_le_card hsub
    omega
  have hB_len : B.length ≤ D :=
    le_trans (List.length_filter_le _ _) hrowLen
  have hAI_disj : ∀ v ∈ A, v ∉ I := fun v hvA hvI =>
    (of_decide_eq_true (List.mem_filter.mp hvA).2) (of_decide_eq_true (List.mem_filter.mp hvI).2)
  have hAB_disj : ∀ v ∈ A, v ∉ B := fun v hvA hvB =>
    (of_decide_eq_true (List.mem_filter.mp hvB).2) (List.mem_filter.mp hvA).1
  have hBI_disj : ∀ v ∈ B, v ∉ I := fun v hvB hvI =>
    (of_decide_eq_true (List.mem_filter.mp hvB).2) (List.mem_filter.mp hvI).1
  have hAI_nd : (A ++ I).Nodup := List.nodup_append.mpr ⟨hA, hI, fun a ha b hb h => hAI_disj a ha (h ▸ hb)⟩
  have hBI_nd : (B ++ I).Nodup := List.nodup_append.mpr ⟨hB, hI, fun a ha b hb h => hBI_disj a ha (h ▸ hb)⟩
  have hAB_nd : (A ++ B).Nodup := List.nodup_append.mpr ⟨hA, hB, fun a ha b hb h => hAB_disj a ha (h ▸ hb)⟩
  have hcur_mem : ∀ v, v ∈ curVars ↔ v ∈ A ++ I := fun v => by
    rw [List.mem_append]; constructor
    · intro hv
      by_cases hr : v ∈ rowVars
      · exact Or.inr (List.mem_filter.mpr ⟨hv, decide_eq_true hr⟩)
      · exact Or.inl (List.mem_filter.mpr ⟨hv, decide_eq_true hr⟩)
    · rintro (h | h) <;> exact (List.mem_filter.mp h).1
  have hrow_mem : ∀ v, v ∈ rowVars ↔ v ∈ B ++ I := fun v => by
    rw [List.mem_append]; constructor
    · intro hv
      by_cases hc : v ∈ curVars
      · exact Or.inr (List.mem_filter.mpr ⟨hc, decide_eq_true hv⟩)
      · exact Or.inl (List.mem_filter.mpr ⟨hv, decide_eq_true hc⟩)
    · rintro (h | h)
      · exact (List.mem_filter.mp h).1
      · exact of_decide_eq_true (List.mem_filter.mp h).2
  have hAI_vars : Disjoint (prodSignML F A hA).vars (prodSignML F I hI).vars :=
    prodSignML_disjoint hA hI hAI_disj
  let pPermCur := prodSignML_perm (F := F) curVars (A ++ I) hcurNd hAI_nd hcur_mem
  let pAppCur := prodSignML_append (F := F) A I hAI_nd hA hI hAI_vars
  let ε₁ : F := sgnBool curSign
  let ε₂ : F := sgnBool rowSign
  let curPartTarget := SynMultilinearForm.add (.disjMul (prodSignML F A hA) (prodSignML F I hI) hAI_vars)
    (.smul (-ε₁) (.one : SynMultilinearForm F N))
  let pSgn1_tail : SynMLEqProof F (n := N) (.const ((-ε₁) * 1)) (.const (-ε₁)) :=
    (SynMLEqProof.refl (.const (-ε₁) : SynMultilinearForm F N)).castEq (by simp) rfl
  have hpSgn1_tail : pSgn1_tail.size = 1 := SynMLEqProof.size_castEq _ _ _
  let pSgn1 : SynMLEqProof F (.smul (-ε₁) (.const (1 : F)) : SynMultilinearForm F N) (.const (-ε₁)) :=
    (SynMLEqProof.constSmul (-ε₁) 1).trans pSgn1_tail
  have hpSgn1 : pSgn1.size = 3 := by
    dsimp only [pSgn1, SynMLEqProof.size]; omega
  let pCurPart : SynMLEqProof F (st1.lines[curIdx1.val]'curIdx1.isLt) curPartTarget :=
    (SynMLEqProof.congrAdd (pPermCur.1.trans pAppCur.1) pSgn1.symm).castEq hcur1.symm rfl
  let st2 := st1.snoc (.eqRewrite curIdx1 curPartTarget pCurPart)
  let curIdx2 := st1.lastIdx (.eqRewrite curIdx1 curPartTarget pCurPart)
  have hcur2 : st2.lines[curIdx2.val]'curIdx2.isLt = curPartTarget := by
    simp [st2, curIdx2, fMCState.get_lastIdx, fMCStep.formula]
  let zeroIdx2 := fMCState.castIdx (fMCState.Extends.snoc st1 (.eqRewrite curIdx1 curPartTarget pCurPart)) zeroIdx1
  have hzero2 : st2.lines[zeroIdx2.val]'zeroIdx2.isLt = .zero := by rw [fMCState.get_castIdx]; exact hzero1
  let rowIdx2 := fMCState.castIdx (fMCState.Extends.snoc st1 (.eqRewrite curIdx1 curPartTarget pCurPart)) rowIdx1
  have hrow2 : st2.lines[rowIdx2.val]'rowIdx2.isLt = parityRowTarget F rowVars hrowNd rowSign := by
    rw [fMCState.get_castIdx]; exact hrow1
  -- Step 2b: cancel `I` from `curPartTarget` via `cancelSharedVarsAux`.
  let cancRes := cancelSharedVarsAux A hA ε₁ I [] hI List.nodup_nil
    hAI_disj (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) st2 curIdx2 hAI_vars hcur2
  let st3 := cancRes.1.1
  let I' := cancRes.1.2.1
  let hI'_nd := cancRes.1.2.2.1.1.1
  have hI'_iff : ∀ v, v ∈ I' ↔ v ∈ I := fun v => by
    rw [cancRes.1.2.2.1.1.2.1]; simp
  let hAI'_disj : ∀ v ∈ A, v ∉ I' := cancRes.1.2.2.1.1.2.2
  let cancIdx3 := cancRes.1.2.2.1.2
  have hcanc3 : st3.lines[cancIdx3.val]'cancIdx3.isLt =
      .add (prodSignML F A hA) (.smul (-ε₁) (prodSignML F I' hI'_nd)) :=
    cancRes.1.2.2.2.2
  let zeroIdx3 := fMCState.castIdx cancRes.2.1 zeroIdx2
  have hzero3 : st3.lines[zeroIdx3.val]'zeroIdx3.isLt = .zero := by rw [fMCState.get_castIdx]; exact hzero2
  let rowIdx3 := fMCState.castIdx cancRes.2.1 rowIdx2
  have hrow3 : st3.lines[rowIdx3.val]'rowIdx3.isLt = parityRowTarget F rowVars hrowNd rowSign := by
    rw [fMCState.get_castIdx]; exact hrow2
  -- Step 2c: rewrite `rowIdx3` to `(prodSignML B * prodSignML I') + (-ε₂)`.
  have hBI'_disj : ∀ v ∈ B, v ∉ I' := fun v hvB hvI' => hBI_disj v hvB ((hI'_iff v).mp hvI')
  have hBI'_nd : (B ++ I').Nodup :=
    List.nodup_append.mpr ⟨hB, hI'_nd, fun a ha b hb heq => hBI'_disj a ha (heq ▸ hb)⟩
  have hBI'_vars : Disjoint (prodSignML F B hB).vars (prodSignML F I' hI'_nd).vars :=
    prodSignML_disjoint hB hI'_nd hBI'_disj
  have hrow_mem' : ∀ v, v ∈ rowVars ↔ v ∈ B ++ I' := fun v => by
    rw [List.mem_append, hI'_iff]; simpa [List.mem_append] using hrow_mem v
  let pPermRow := prodSignML_perm (F := F) rowVars (B ++ I') hrowNd hBI'_nd hrow_mem'
  let pAppRow := prodSignML_append (F := F) B I' hBI'_nd hB hI'_nd hBI'_vars
  let rowPartTarget := SynMultilinearForm.add (.disjMul (prodSignML F B hB) (prodSignML F I' hI'_nd) hBI'_vars)
    (.const (-ε₂))
  let pRowPart : SynMLEqProof F (st3.lines[rowIdx3.val]'rowIdx3.isLt) rowPartTarget :=
    (SynMLEqProof.congrAdd (pPermRow.1.trans pAppRow.1) (.refl (.const (-ε₂)))).castEq hrow3.symm rfl
  let st4 := st3.snoc (.eqRewrite rowIdx3 rowPartTarget pRowPart)
  let rowIdx4 := st3.lastIdx (.eqRewrite rowIdx3 rowPartTarget pRowPart)
  have hrow4 : st4.lines[rowIdx4.val]'rowIdx4.isLt = rowPartTarget := by
    simp [st4, rowIdx4, fMCState.get_lastIdx, fMCStep.formula]
  let zeroIdx4 := fMCState.castIdx (fMCState.Extends.snoc st3 (.eqRewrite rowIdx3 rowPartTarget pRowPart)) zeroIdx3
  have hzero4 : st4.lines[zeroIdx4.val]'zeroIdx4.isLt = .zero := by rw [fMCState.get_castIdx]; exact hzero3
  let cancIdx4 := fMCState.castIdx (fMCState.Extends.snoc st3 (.eqRewrite rowIdx3 rowPartTarget pRowPart)) cancIdx3
  have hcanc4 : st4.lines[cancIdx4.val]'cancIdx4.isLt =
      .add (prodSignML F A hA) (.smul (-ε₁) (prodSignML F I' hI'_nd)) := by
    rw [fMCState.get_castIdx]; exact hcanc3
  -- Step 2d: multiply `cancIdx4` by `prodSignML F B hB`, combine via `linComb`, and collapse to `A ++ B`.
  have hAI'_vars : Disjoint (prodSignML F A hA).vars (prodSignML F I' hI'_nd).vars :=
    prodSignML_disjoint hA hI'_nd hAI'_disj
  have hAB_vars : Disjoint (prodSignML F A hA).vars (prodSignML F B hB).vars :=
    prodSignML_disjoint hA hB hAB_disj
  have hAIB_vars : Disjoint (SynMultilinearForm.add (prodSignML F A hA) (.smul (-ε₁) (prodSignML F I' hI'_nd))).vars
      (prodSignML F B hB).vars := by
    rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_smul]
    exact Finset.disjoint_union_left.mpr ⟨hAB_vars, hBI'_vars.symm⟩
  let mulStep : fMCStep F axioms st4.lines :=
    .disjMulLine cancIdx4 (prodSignML F B hB) (by rw [hcanc4]; exact hAIB_vars)
  let st5 := st4.snoc mulStep
  let mulIdx5 := st4.lastIdx mulStep
  have hmul5 : st5.lines[mulIdx5.val]'mulIdx5.isLt =
      .disjMul (.add (prodSignML F A hA) (.smul (-ε₁) (prodSignML F I' hI'_nd)))
        (prodSignML F B hB) hAIB_vars :=
    (st4.get_lastIdx mulStep).trans (disjMul_congr_raw (a := st4.lines[cancIdx4.val]'cancIdx4.isLt)
      (hab := by rw [hcanc4]; exact hAIB_vars) hcanc4 rfl)
  let rowIdx5 := fMCState.castIdx (fMCState.Extends.snoc st4 mulStep) rowIdx4
  have hrow5 : st5.lines[rowIdx5.val]'rowIdx5.isLt = rowPartTarget := by
    rw [fMCState.get_castIdx]; exact hrow4
  let zeroIdx5 := fMCState.castIdx (fMCState.Extends.snoc st4 mulStep) zeroIdx4
  have hzero5 : st5.lines[zeroIdx5.val]'zeroIdx5.isLt = .zero := by rw [fMCState.get_castIdx]; exact hzero4
  let lcStep : fMCStep F axioms st5.lines := .linComb 1 mulIdx5 ε₁ rowIdx5
  let st6 := st5.snoc lcStep
  let lcIdx6 := st5.lastIdx lcStep
  have hlc6 : st6.lines[lcIdx6.val]'lcIdx6.isLt =
      .add (.smul 1 (.disjMul (.add (prodSignML F A hA) (.smul (-ε₁) (prodSignML F I' hI'_nd)))
        (prodSignML F B hB) hAIB_vars))
        (.smul ε₁ (.add (.disjMul (prodSignML F B hB) (prodSignML F I' hI'_nd) hBI'_vars) (.const (-ε₂)))) := by
    have h := st5.get_lastIdx lcStep
    dsimp only [lcStep, fMCStep.formula] at h
    rw [hmul5, hrow5] at h
    exact h
  let zeroIdx6 := fMCState.castIdx (fMCState.Extends.snoc st5 lcStep) zeroIdx5
  have hzero6 : st6.lines[zeroIdx6.val]'zeroIdx6.isLt = .zero := by rw [fMCState.get_castIdx]; exact hzero5
  let pMerge := mergeDisjointStepEq (prodSignML F A hA) (prodSignML F B hB)
    (prodSignML F I' hI'_nd) ε₁ ε₂ hAI'_vars hAB_vars hBI'_vars hAIB_vars
  let pAppAB := prodSignML_append (F := F) A B hAB_nd hA hB hAB_vars
  have hsgn_mul : ε₁ * ε₂ = sgnBool (xor curSign rowSign) := by
    dsimp only [ε₁, ε₂, sgnBool]
    cases curSign <;> cases rowSign <;> simp
  let finalTarget := parityRowTarget F (A ++ B) hAB_nd (xor curSign rowSign)
  let pFinalEq : SynMLEqProof F (st6.lines[lcIdx6.val]'lcIdx6.isLt) finalTarget :=
    ((pMerge.1.trans (SynMLEqProof.congrAdd pAppAB.1.symm (.refl _))).castEq
      hlc6.symm (by dsimp only [finalTarget, parityRowTarget]; rw [hsgn_mul]))
  let st7 := st6.snoc (.eqRewrite lcIdx6 finalTarget pFinalEq)
  let outIdx := st6.lastIdx (.eqRewrite lcIdx6 finalTarget pFinalEq)
  have hout : st7.lines[outIdx.val]'outIdx.isLt = finalTarget := by
    simp [st7, outIdx, fMCState.get_lastIdx, fMCStep.formula]
  let zeroIdx7 := fMCState.castIdx (fMCState.Extends.snoc st6 (.eqRewrite lcIdx6 finalTarget pFinalEq)) zeroIdx6
  have hzero7 : st7.lines[zeroIdx7.val]'zeroIdx7.isLt = .zero := by rw [fMCState.get_castIdx]; exact hzero6
  have hext : st.Extends st7 :=
    rowRes.2.1.trans ((fMCState.Extends.snoc st1 _).trans (cancRes.2.1.trans
      ((fMCState.Extends.snoc st3 _).trans ((fMCState.Extends.snoc st4 _).trans
        ((fMCState.Extends.snoc st5 _).trans (fMCState.Extends.snoc st6 _))))))
  refine ⟨⟨st7, A ++ B, ⟨⟨hAB_nd, fun v => by
    rw [List.mem_append]; constructor
    · rintro (h | h)
      · exact Or.inl (List.mem_filter.mp h |> fun x => ⟨x.1, of_decide_eq_true x.2⟩)
      · exact Or.inr (List.mem_filter.mp h |> fun x => ⟨x.1, of_decide_eq_true x.2⟩)
    · rintro (h | h)
      · exact Or.inl (List.mem_filter.mpr ⟨h.1, decide_eq_true h.2⟩)
      · exact Or.inr (List.mem_filter.mpr ⟨h.1, decide_eq_true h.2⟩)⟩, zeroIdx7, outIdx⟩,
    hzero7, hout⟩, hext, ?_⟩
  -- Trace size bound.
  change st7.deriv.traceSize ≤ _
  have h1 := rowRes.2.2
  have hA_sz : (prodSignML F A hA).size ≤ 6 * N + 1 :=
    le_trans (prodSignML_size (F := F) A hA) (by omega)
  have hI_sz : (prodSignML F I hI).size ≤ 6 * D + 1 :=
    le_trans (prodSignML_size (F := F) I hI) (by omega)
  have hB_sz : (prodSignML F B hB).size ≤ 6 * D + 1 :=
    le_trans (prodSignML_size (F := F) B hB) (by omega)
  have hI'_len : I'.length ≤ D :=
    le_trans (nodup_length_le_sub I' I hI'_nd fun v hv => (hI'_iff v).mp hv) hI_len
  have hI'_sz : (prodSignML F I' hI'_nd).size ≤ 6 * D + 1 :=
    le_trans (prodSignML_size (F := F) I' hI'_nd) (by omega)
  have h2_sz : curPartTarget.size ≤ 6 * N + 6 * D + 10 := by
    dsimp only [curPartTarget]; rw [SynMultilinearForm.size_add, SynMultilinearForm.size_disjMul,
      SynMultilinearForm.size_smul, SynMultilinearForm.size_one]; omega
  have h2_eqv : pCurPart.size ≤ 16 * (N + 1) ^ 2 + 6 * N + 20 :=
    (SynMLEqProof.size_castEq _ hcur1.symm rfl).trans_le (by
      show 1 + (1 + pPermCur.1.size + pAppCur.1.size) + (1 + pSgn1.size) ≤ _
      have hpa := pPermCur.2; have hpb := pAppCur.2
      have hsq : (curVars.length + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega)
  have htr2 : st2.deriv.traceSize = st1.deriv.traceSize + (curPartTarget.size + pCurPart.size) := by
    dsimp only [st2]; rw [fMCState.traceSize_snoc]; rfl
  have hcanc_tr : st3.deriv.traceSize ≤ st2.deriv.traceSize + 80 * (D + 1) * (N + D + 10) := by
    have hc := cancRes.2.2
    have hmul : 80 * (I.length + 1) * (A.length + I.length + ([] : List (Fin N)).length + 10) ≤
        80 * (D + 1) * (N + D + 10) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 80 (by omega)) (by simp; omega)
    exact Nat.le_trans hc (Nat.add_le_add_left hmul _)
  have h4_sz : rowPartTarget.size ≤ 12 * D + 8 := by
    dsimp only [rowPartTarget]; rw [SynMultilinearForm.size_add, SynMultilinearForm.size_disjMul,
      SynMultilinearForm.size_const]; omega
  have h4_eqv : pRowPart.size ≤ 16 * (D + 1) ^ 2 + 6 * D + 15 :=
    (SynMLEqProof.size_castEq _ hrow3.symm rfl).trans_le (by
      show 1 + (1 + pPermRow.1.size + pAppRow.1.size) + 1 ≤ _
      have hpa := pPermRow.2; have hpb := pAppRow.2
      have hsq : (rowVars.length + 1) ^ 2 ≤ (D + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega)
  have htr4 : st4.deriv.traceSize = st3.deriv.traceSize + (rowPartTarget.size + pRowPart.size) := by
    dsimp only [st4]; rw [fMCState.traceSize_snoc]; rfl
  have h5_sz : (st5.lines[mulIdx5.val]'mulIdx5.isLt).size ≤ 6 * N + 12 * D + 15 := by
    rw [hmul5, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_add, SynMultilinearForm.size_smul]
    omega
  have h6_sz : (st6.lines[lcIdx6.val]'lcIdx6.isLt).size ≤ 6 * N + 24 * D + 30 := by
    rw [hlc6, SynMultilinearForm.size_add, SynMultilinearForm.size_smul, SynMultilinearForm.size_smul,
      SynMultilinearForm.size_disjMul, SynMultilinearForm.size_add, SynMultilinearForm.size_smul,
      SynMultilinearForm.size_add, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_const]
    omega
  have h7_sz : finalTarget.size ≤ 6 * N + 6 * D + 10 := by
    dsimp only [finalTarget, parityRowTarget]
    rw [SynMultilinearForm.size_add, SynMultilinearForm.size_const]
    have hp := prodSignML_size (F := F) (A ++ B) hAB_nd
    rw [List.length_append] at hp; omega
  have h7_eqv : pFinalEq.size ≤ 6 * N + 75 :=
    (SynMLEqProof.size_castEq _ hlc6.symm _).trans_le (by
      dsimp only [SynMLEqProof.size]
      have hm := pMerge.2; have ha := pAppAB.2
      omega)
  have htr7 : st7.deriv.traceSize = st4.deriv.traceSize +
      ((st5.lines[mulIdx5.val]'mulIdx5.isLt).size + 1) +
      ((st6.lines[lcIdx6.val]'lcIdx6.isLt).size + 1) + (finalTarget.size + pFinalEq.size) := by
    dsimp only [st7, st6, st5]
    repeat rw [fMCState.traceSize_snoc]
    have hm2 : mulStep.stepSize = (st5.lines[mulIdx5.val]'mulIdx5.isLt).size + 1 := by
      have h := st4.get_lastIdx mulStep
      dsimp only [mulStep, fMCStep.stepSize, fMCStep.formula] at h ⊢
      rw [← h]
    have hl2 : lcStep.stepSize = (st6.lines[lcIdx6.val]'lcIdx6.isLt).size + 1 := by
      have h := st5.get_lastIdx lcStep
      dsimp only [lcStep, fMCStep.stepSize, fMCStep.formula] at h ⊢
      rw [← h]
    rw [hm2, hl2]; rfl
  -- Sum all Stage 2 costs into `250 * (D + 2) * (N + D + 12) ^ 2`.
  let K := N + D + 12
  let M := (D + 2) * (N + D + 12) ^ 2
  have hK12 : 12 ≤ K := by dsimp only [K]; omega
  have hKsq144 : 144 ≤ (N + D + 12) ^ 2 := by
    have h : 12 ^ 2 ≤ (N + D + 12) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hM_288 : 288 ≤ M := by
    have h := Nat.mul_le_mul (by omega : 2 ≤ D + 2) hKsq144
    exact le_trans (by omega) h
  have hM_K : (N + D + 12) ^ 2 ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have hK_sq : K ≤ (N + D + 12) ^ 2 := by
    have h1 : 1 ≤ K := by omega
    calc K = K * 1 := (Nat.mul_one K).symm
      _ ≤ K * K := Nat.mul_le_mul_left K h1
      _ = (N + D + 12) ^ 2 := (Nat.pow_two K).symm
  have hN_M : N ≤ M := le_trans (by dsimp only [K]; omega) (le_trans hK_sq hM_K)
  have hD_M : D ≤ M := le_trans (by dsimp only [K]; omega) (le_trans hK_sq hM_K)
  have hNp1_M : (N + 1) ^ 2 ≤ M :=
    le_trans (Nat.pow_le_pow_left (by omega) 2) hM_K
  have hDp1_M : (D + 1) ^ 2 ≤ M :=
    le_trans (Nat.pow_le_pow_left (by omega) 2) hM_K
  have hNK_M : (D + 1) * (N + D + 10) ≤ M :=
    Nat.mul_le_mul (by omega) (le_trans (by dsimp only [K]; omega) hK_sq)
  have h80_M : 80 * (D + 1) * (N + D + 10) ≤ 80 * M := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 80 hNK_M
  have h300_500 : 300 * (D + 2) * 4 ^ D ≤ 500 * (D + 2) * 4 ^ D :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h250 : 250 * M = 250 * (D + 2) * (N + D + 12) ^ 2 :=
    (Nat.mul_assoc 250 (D + 2) ((N + D + 12) ^ 2)).symm
  dsimp only [st1] at htr2
  dsimp only [st3] at htr4 hcanc_tr
  dsimp only [M] at h250 hN_M hD_M hNp1_M hDp1_M h80_M hM_288
  omega

-- Fold a list of parity equations `(vs, b)` across `foldParityStep`.
private noncomputable def foldParityEqs {F : Type} [CommRing F] {N D : Nat}
    {axioms : List (SynMultilinearForm F N)} :
    ∀ (eqs : List (List (Fin N) × Bool)),
      (∀ p ∈ eqs, p.1.Nodup ∧ p.1.length ≤ D ∧
        ∀ c ∈ parityClausesAux p.1 p.2, clauseMLForm F c ∈ axioms) →
      ∀ (st : fMCState F axioms) (zeroIdx : Fin st.lines.length)
        (_hzero : st.lines[zeroIdx.val]'zeroIdx.isLt = .zero)
        (curVars : List (Fin N)) (hcurNd : curVars.Nodup) (curSign : Bool)
        (curIdx : Fin st.lines.length)
        (_hcur : st.lines[curIdx.val]'curIdx.isLt = parityRowTarget F curVars hcurNd curSign),
      { res : (st' : fMCState F axioms) ×
          (outVars : List (Fin N)) ×
          { p : PProd (outVars.Nodup ∧
              (∀ v, v ∈ outVars ↔ Xor (v ∈ curVars) ((eqs.countP (fun q => decide (v ∈ q.1))) % 2 = 1)))
              (Fin st'.lines.length) //
            st'.lines[p.2.val]'p.2.isLt =
              parityRowTarget F outVars p.1.1 (xor curSign (xorList (fun q => q.2) eqs)) } //
        res.1.deriv.traceSize ≤
          st.deriv.traceSize + eqs.length * (500 * (D + 2) * 4 ^ D + 250 * (D + 2) * (N + D + 12) ^ 2) }
  | [], _, st, _, _, curVars, hcurNd, curSign, curIdx, hcur =>
      ⟨⟨st, curVars, ⟨⟨hcurNd, fun v => by simp [Xor]⟩, curIdx⟩,
        by simpa [xorList] using hcur⟩, by simp⟩
  | p :: eqs, heqs, st, zeroIdx, hzero, curVars, hcurNd, curSign, curIdx, hcur => by
      have hp := heqs p List.mem_cons_self
      let stepRes := foldParityStep st zeroIdx hzero curVars hcurNd curSign curIdx hcur
        p.1 hp.1 hp.2.1 p.2 hp.2.2
      let recRes := foldParityEqs eqs (fun q hq => heqs q (List.mem_cons_of_mem p hq))
        stepRes.1.1 stepRes.1.2.2.1.2.1 stepRes.1.2.2.2.1
        stepRes.1.2.1 stepRes.1.2.2.1.1.1 (xor curSign p.2)
        stepRes.1.2.2.1.2.2 stepRes.1.2.2.2.2
      refine ⟨⟨recRes.1.1, recRes.1.2.1, ⟨⟨recRes.1.2.2.1.1.1, fun v => by
        rw [recRes.1.2.2.1.1.2, stepRes.1.2.2.1.1.2]
        have hcnt : ((p :: eqs).countP (fun q => decide (v ∈ q.1))) % 2 =
            ((if v ∈ p.1 then 1 else 0) + eqs.countP (fun q => decide (v ∈ q.1))) % 2 := by
          by_cases hv : v ∈ p.1 <;> simp [List.countP_cons, hv, Nat.add_comm]
        rw [hcnt]
        by_cases hvc : v ∈ curVars <;> by_cases hvp : v ∈ p.1 <;>
          by_cases hve : (eqs.countP (fun q => decide (v ∈ q.1))) % 2 = 1 <;>
          simp [Xor, hvc, hvp, hve] <;> omega⟩, recRes.1.2.2.1.2⟩, by
        simpa [xorList, Bool.xor_assoc] using recRes.1.2.2.2⟩, ?_⟩
      change recRes.1.1.deriv.traceSize ≤ _
      have h1 : stepRes.1.1.deriv.traceSize ≤
          st.deriv.traceSize + (500 * (D + 2) * 4 ^ D + 250 * (D + 2) * (N + D + 12) ^ 2) :=
        le_trans stepRes.2.2 (Nat.add_assoc st.deriv.traceSize _ _).le
      have hsum : st.deriv.traceSize + (500 * (D + 2) * 4 ^ D + 250 * (D + 2) * (N + D + 12) ^ 2) +
          eqs.length * (500 * (D + 2) * 4 ^ D + 250 * (D + 2) * (N + D + 12) ^ 2) =
          st.deriv.traceSize + (p :: eqs).length *
            (500 * (D + 2) * 4 ^ D + 250 * (D + 2) * (N + D + 12) ^ 2) := by
        rw [List.length_cons]; ring
      exact Nat.le_trans (Nat.le_trans recRes.2 (Nat.add_le_add_right h1 _)) hsum.le

-- Full generic `f2ParitySystem_to_fMC` refutation over any `[Field F]` with `(2 : F) ≠ 0`.
private noncomputable def f2ParitySystem_to_fMC {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {N D : Nat} (cnf : CNF N) (eqs : List (List (Fin N) × Bool))
    (heqs : ∀ p ∈ eqs, p.1.Nodup ∧ p.1.length ≤ D ∧
      ∀ c ∈ parityClausesAux p.1 p.2, c ∈ cnf)
    (heven : ∀ v : Fin N, (eqs.countP (fun p => decide (v ∈ p.1))) % 2 = 0)
    (hodd : xorList (fun p => p.2) eqs = true) :
    { π : fMCProof F (cnfToMLForms F cnf) //
      π.size ≤ (eqs.length + 1) * (500 * (D + 2) * 4 ^ D + 250 * (D + 2) * (N + D + 12) ^ 2) + 50 } := by
  let axioms := cnfToMLForms F cnf
  let st0 := (fMCState.empty axioms).snoc .zeroLine
  let zeroIdx := (fMCState.empty axioms).lastIdx .zeroLine
  have hzero : st0.lines[zeroIdx.val]'zeroIdx.isLt = .zero := fMCState.get_lastIdx _ _
  let baseTarget := parityRowTarget F ([] : List (Fin N)) List.nodup_nil false
  let pSgn : SynMLEqProof F (n := N) (.const ((-1 : F) * 1)) (.const (-sgnBool (F := F) false)) :=
    (SynMLEqProof.refl (SynMultilinearForm.const ((-1 : F) * 1))).castEq rfl (by simp [sgnBool])
  have hpSgn : pSgn.size = 1 :=
    SynMLEqProof.size_castEq (SynMLEqProof.refl (SynMultilinearForm.const ((-1 : F) * 1)))
      rfl (by simp [sgnBool])
  let pBaseEqCore : SynMLEqProof F .zero (.add (.one : SynMultilinearForm F N) (.const (-sgnBool false))) :=
    ((SynMLEqProof.addNeg (.one : SynMultilinearForm F N)).symm.trans
      (SynMLEqProof.congrAdd (.refl .one)
        ((SynMLEqProof.constSmul (-1 : F) 1).trans pSgn)))
  let pBaseEq : SynMLEqProof F (st0.lines[zeroIdx.val]'zeroIdx.isLt) baseTarget :=
    pBaseEqCore.castEq hzero.symm rfl
  let st1 := st0.snoc (.eqRewrite zeroIdx baseTarget pBaseEq)
  let initIdx := st0.lastIdx (.eqRewrite zeroIdx baseTarget pBaseEq)
  have hinit : st1.lines[initIdx.val]'initIdx.isLt = baseTarget := by
    simp [st1, initIdx, fMCState.get_lastIdx, fMCStep.formula]
  let zeroIdx1 := fMCState.castIdx (fMCState.Extends.snoc st0 (.eqRewrite zeroIdx baseTarget pBaseEq)) zeroIdx
  have hzero1 : st1.lines[zeroIdx1.val]'zeroIdx1.isLt = .zero := by
    rw [fMCState.get_castIdx]; exact hzero
  have heqs' : ∀ p ∈ eqs, p.1.Nodup ∧ p.1.length ≤ D ∧
      ∀ c ∈ parityClausesAux p.1 p.2, clauseMLForm F c ∈ axioms := fun p hp =>
    let h := heqs p hp
    ⟨h.1, h.2.1, fun c hc => List.mem_map.mpr ⟨c, h.2.2 c hc, rfl⟩⟩
  let foldRes := foldParityEqs eqs heqs' st1 zeroIdx1 hzero1 [] List.nodup_nil false initIdx hinit
  let stF := foldRes.1.1
  let outVars := foldRes.1.2.1
  have houtNil : outVars = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    have hiff := (foldRes.1.2.2.1.1.2 v).mp hv
    have hev := heven v
    simp [Xor, hev] at hiff
  let outIdx := foldRes.1.2.2.1.2
  have hout_target : stF.lines[outIdx.val]'outIdx.isLt = .add .one (.const 1) := by
    have h := foldRes.1.2.2.2
    have hnil_target : parityRowTarget F outVars foldRes.1.2.2.1.1.1
        (xor false (xorList (fun q => q.2) eqs)) = .add .one (.const 1) := by
      suffices hgen : ∀ (l : List (Fin N)) (hl : l.Nodup), l = [] →
          parityRowTarget F l hl (xor false (xorList (fun q => q.2) eqs)) = .add .one (.const 1) from
        hgen outVars foldRes.1.2.2.1.1.1 houtNil
      rintro l hl rfl
      rw [Bool.false_xor, hodd]
      dsimp only [parityRowTarget, prodSignML, prodSignMLAux, sgnBool]
      simp
    exact h.trans hnil_target
  -- Multiply `.add .one (.const 1)` (= `2`) by `(2 : F)⁻¹` to finish at `.one`.
  let stF2 := stF.snoc (.linComb (2⁻¹ : F) outIdx 0 outIdx)
  let lcIdx := stF.lastIdx (.linComb (2⁻¹ : F) outIdx 0 outIdx)
  have hlc : stF2.lines[lcIdx.val]'lcIdx.isLt =
      .add (.smul (2⁻¹ : F) (.add .one (.const 1))) (.smul 0 (.add .one (.const 1))) := by
    have h := stF.get_lastIdx (.linComb (2⁻¹ : F) outIdx 0 outIdx)
    dsimp only [fMCStep.formula] at h
    rw [hout_target] at h
    exact h
  have hinv2 : (2⁻¹ : F) * 1 + (2⁻¹ : F) * 1 = 1 := by
    calc (2⁻¹ : F) * 1 + (2⁻¹ : F) * 1 = (2⁻¹ : F) * 2 := by ring
      _ = 1 := inv_mul_cancel₀ h2
  let pHinv : SynMLEqProof F (n := N) (.const ((2⁻¹ : F) * 1 + (2⁻¹ : F) * 1))
      (.one : SynMultilinearForm F N) :=
    (SynMLEqProof.refl (SynMultilinearForm.const ((2⁻¹ : F) * 1 + (2⁻¹ : F) * 1))).castEq
      rfl (by rw [hinv2]; rfl)
  have hpHinv : pHinv.size = 1 :=
    SynMLEqProof.size_castEq
      (SynMLEqProof.refl (SynMultilinearForm.const ((2⁻¹ : F) * 1 + (2⁻¹ : F) * 1)))
      rfl (by rw [hinv2]; rfl)
  let eqOneCore : SynMLEqProof F
      (.add (.smul (2⁻¹ : F) (.add .one (.const 1))) (.smul 0 (.add .one (.const 1)))) .one :=
    ((SynMLEqProof.congrAdd
      ((SynMLEqProof.smulAdd (2⁻¹ : F) .one (.const 1)).trans
        ((SynMLEqProof.congrAdd (SynMLEqProof.constSmul (2⁻¹) 1) (SynMLEqProof.constSmul (2⁻¹) 1)).trans
          ((SynMLEqProof.constAdd ((2⁻¹ : F) * 1) ((2⁻¹ : F) * 1)).trans pHinv)))
      (SynMLEqProof.zeroSmul _)).trans
      (SynMLEqProof.addZero .one))
  let eqOne : SynMLEqProof F (stF2.lines[lcIdx.val]'lcIdx.isLt) .one :=
    eqOneCore.castEq hlc.symm rfl
  refine ⟨stF2.toProof lcIdx eqOne, ?_⟩
  rw [fMCState.size_toProof]
  have hst0 : st0.deriv.traceSize = 2 := by
    simp [st0, fMCState.empty, fMCDerivation.traceSize,
      fMCState.traceSize_snoc, fMCStep.stepSize, fMCStep.formula]
  have hpB : pBaseEq.size ≤ 9 := by
    dsimp only [pBaseEq]
    erw [SynMLEqProof.size_castEq]
    dsimp only [pBaseEqCore, SynMLEqProof.size]
    rw [hpSgn]
    omega
  have hst1 : st1.deriv.traceSize ≤ 14 := by
    have hst1_eq : st1.deriv.traceSize =
        st0.deriv.traceSize + (baseTarget.size + pBaseEq.size) := by
      dsimp only [st1]; rw [fMCState.traceSize_snoc]; rfl
    have hbase_sz : baseTarget.size = 3 := by
      dsimp only [baseTarget, parityRowTarget, prodSignML, prodSignMLAux]
      rw [SynMultilinearForm.size_add, SynMultilinearForm.size_one, SynMultilinearForm.size_const]
    rw [hst1_eq, hst0, hbase_sz]
    omega
  have heqOne_sz : eqOne.size ≤ 20 := by
    dsimp only [eqOne]
    rw [SynMLEqProof.size_castEq]
    dsimp only [eqOneCore, SynMLEqProof.size]
    rw [hpHinv, synML_size_addZero (.one : SynMultilinearForm F N)]
    omega
  have hstF2 : stF2.deriv.traceSize ≤ stF.deriv.traceSize + 20 := by
    dsimp only [stF2]; rw [fMCState.traceSize_snoc]; dsimp only [fMCStep.stepSize, fMCStep.formula]
    have hlc_sz : (SynMultilinearForm.add (.smul (2⁻¹ : F) (stF.lines[outIdx.val]'outIdx.isLt))
        (.smul (0 : F) (stF.lines[outIdx.val]'outIdx.isLt))).size ≤ 12 := by
      rw [hout_target, SynMultilinearForm.size_add, SynMultilinearForm.size_smul,
        SynMultilinearForm.size_smul, SynMultilinearForm.size_add, SynMultilinearForm.size_one,
        SynMultilinearForm.size_const]
      omega
    omega
  have hfold := foldRes.2
  let M := 500 * (D + 2) * 4 ^ D + 250 * (D + 2) * (N + D + 12) ^ 2
  have hM_ge : 10 ≤ M := by
    have h4 : 1 ≤ 4 ^ D := Nat.one_le_pow D 4 (by omega)
    have h2d : 2 ≤ D + 2 := by omega
    have h500 : 1000 ≤ 500 * (D + 2) * 4 ^ D := by
      calc 1000 = 500 * 2 * 1 := rfl
        _ ≤ 500 * (D + 2) * 4 ^ D := Nat.mul_le_mul (Nat.mul_le_mul_left 500 h2d) h4
    dsimp only [M]; omega
  have hmul : (eqs.length + 1) * M = eqs.length * M + M := Nat.succ_mul eqs.length M
  change stF2.deriv.traceSize + eqOne.size + 2 ≤ (eqs.length + 1) * M + 50
  change stF.deriv.traceSize ≤ st1.deriv.traceSize + eqs.length * M at hfold
  omega

/-- **Extension-Free Polynomial `fMC_F` Refutation of `benSassonTseitin n` (`(2 : F) ≠ 0`):**
For every field `F` with `(2 : F) ≠ 0` and every `n ≥ 1`, `benSassonTseitin n` admits an explicit
extension-free `fMC_F` refutation of size `≤ 600000 * (n + 2) ^ 6`. -/
theorem fmc_tseitin_poly_of_two_ne_zero {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (n : Nat) (hn : 1 ≤ n) :
    ∃ π : fMCProof F (cnfToMLForms F (benSassonTseitin n)),
      π.size ≤ 600000 * (n + 2) ^ 6 := by
  let G := benSassonGraph n
  let eqs : List (List (Fin (bsNumE n)) × Bool) :=
    (List.finRange G.numV).map fun v => (incEdges G v, benSassonCharge n v)
  have heqs : ∀ p ∈ eqs, p.1.Nodup ∧ p.1.length ≤ 3 ∧
      ∀ c ∈ parityClausesAux p.1 p.2, c ∈ benSassonTseitin n := by
    intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    refine ⟨(List.nodup_finRange G.numE).sublist List.filter_sublist,
      benSassonGraph_degree_le_three n v, fun c hc => ?_⟩
    dsimp only [benSassonTseitin, tseitinCNF]
    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩
  have heven : ∀ e : Fin (bsNumE n), (eqs.countP (fun p => decide (e ∈ p.1))) % 2 = 0 := by
    intro e
    let eG : Fin G.numE := e
    have hmap : eqs.countP (fun p => decide (e ∈ p.1)) =
        (List.finRange G.numV).countP (fun v => decide (eG ∈ incEdges G v)) := by
      dsimp only [eqs, eG]; rw [List.countP_map]; rfl
    rw [hmap]
    have hcount_single : ∀ (a : Fin G.numV) (l : List (Fin G.numV)), l.Nodup →
        l.countP (fun v => decide (v = a)) = if a ∈ l then 1 else 0 := by
      intro a l hnd
      induction l with
      | nil => simp
      | cons x xs ih =>
          obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
          rw [List.countP_cons, ih hxs_nd]
          by_cases hxa : x = a
          · subst hxa; simp [hx_nin]
          · simp [hxa, Ne.symm hxa]
    have hcount_or : ∀ (a b : Fin G.numV), a ≠ b → ∀ (l : List (Fin G.numV)),
        l.countP (fun v => decide (v = a || v = b)) =
          l.countP (fun v => decide (v = a)) + l.countP (fun v => decide (v = b)) := by
      intro a b hab l
      induction l with
      | nil => simp
      | cons x xs ih =>
          rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
          by_cases hxa : x = a <;> by_cases hxb : x = b
          · exact False.elim (hab (hxa.symm.trans hxb))
          · simp [hxa, hab]; omega
          · simp [hxb, hab.symm]; omega
          · simp [hxa, hxb]
    have hsub : (List.finRange G.numV).countP (fun v => decide (eG ∈ incEdges G v)) =
        (List.finRange G.numV).countP (fun v => decide (v = (G.endpoints eG).1 || v = (G.endpoints eG).2)) := by
      congr 1; funext v
      have hmem_iff : eG ∈ incEdges G v ↔ (G.endpoints eG).1 = v ∨ (G.endpoints eG).2 = v := by
        simp only [incEdges, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          Bool.or_eq_true]
      by_cases hv1 : v = (G.endpoints eG).1 <;> by_cases hv2 : v = (G.endpoints eG).2
      · exact False.elim (G.no_self_loop eG (hv1.symm.trans hv2))
      · have he : decide (eG ∈ incEdges G v) = true :=
          decide_eq_true (hmem_iff.mpr (Or.inl hv1.symm))
        rw [he]
        simp only [hv1, decide_true, Bool.true_or]
      · have he : decide (eG ∈ incEdges G v) = true :=
          decide_eq_true (hmem_iff.mpr (Or.inr hv2.symm))
        rw [he]
        simp only [hv2, decide_true, Bool.or_true]
      · have he_not : eG ∉ incEdges G v := fun hm => by
          rcases hmem_iff.mp hm with h | h <;> [exact hv1 h.symm; exact hv2 h.symm]
        have he : decide (eG ∈ incEdges G v) = false := decide_eq_false he_not
        rw [he]
        simp only [decide_eq_false hv1, decide_eq_false hv2, Bool.or_self, Bool.false_eq_true, decide_false]
    rw [hsub, hcount_or _ _ (G.no_self_loop eG),
      hcount_single _ _ (List.nodup_finRange G.numV),
      hcount_single _ _ (List.nodup_finRange G.numV)]
    simp [List.mem_finRange]
  have hodd : xorList (fun p => p.2) eqs = true := by
    have hmap : xorList (fun p => p.2) eqs = totalCharge G (benSassonCharge n) := by
      dsimp only [eqs, totalCharge]
      clear * -
      induction (List.finRange G.numV) with
      | nil => rfl
      | cons v vs ih => simp [xorList, ih]
    rw [hmap]
    exact benSassonCharge_total_true hn
  obtain ⟨π, hπ⟩ := f2ParitySystem_to_fMC h2 (benSassonTseitin n) eqs heqs heven hodd
  have heqs_len : eqs.length = bsNumV n := by simp [eqs, G, benSassonGraph]
  rw [heqs_len] at hπ
  refine ⟨π, le_trans hπ ?_⟩
  have hV : bsNumV n ≤ 2 * (n + 2) ^ 2 := by
    dsimp only [bsNumV]; rw [Nat.pow_two]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  have hE : G.numE ≤ 3 * (n + 2) ^ 2 := by
    dsimp only [G, benSassonGraph, bsNumE]
    have hm1 : (n + 1) * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hm2 : (n + 1) * (n - 1) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hm3 : n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.pow_two]; omega
  have h9 : 9 ≤ (n + 2) ^ 2 := by
    have : 3 ≤ n + 2 := by omega
    nlinarith
  have hsum : G.numE + 3 + 12 ≤ 5 * (n + 2) ^ 2 := by omega
  have hsq : (G.numE + 3 + 12) ^ 2 ≤ 25 * (n + 2) ^ 4 := by
    calc (G.numE + 3 + 12) ^ 2 ≤ (5 * (n + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left hsum 2
      _ = 25 * ((n + 2) ^ 2) ^ 2 := by ring
      _ = 25 * (n + 2) ^ 4 := by rw [← Nat.pow_mul]
  have hstep_le : 500 * (3 + 2) * 4 ^ 3 + 250 * (3 + 2) * (G.numE + 3 + 12) ^ 2 ≤
      31250 * (n + 2) ^ 4 + 160000 := by
    have h4pow : 4 ^ 3 = 64 := by decide
    have hmul : 250 * (3 + 2) * (G.numE + 3 + 12) ^ 2 ≤ 31250 * (n + 2) ^ 4 := by
      calc 250 * 5 * (G.numE + 3 + 12) ^ 2 ≤ 1250 * (25 * (n + 2) ^ 4) := Nat.mul_le_mul_left 1250 hsq
        _ = 31250 * (n + 2) ^ 4 := by ring
    omega
  have htot_eq : (bsNumV n + 1) * (500 * (3 + 2) * 4 ^ 3 + 250 * (3 + 2) * (G.numE + 3 + 12) ^ 2) + 50 ≤
      3 * (n + 2) ^ 2 * (31250 * (n + 2) ^ 4 + 160000) + 50 := by
    have hmul := Nat.mul_le_mul (by omega : bsNumV n + 1 ≤ 3 * (n + 2) ^ 2) hstep_le
    omega
  have h6 : (n + 2) ^ 6 = (n + 2) ^ 2 * (n + 2) ^ 4 := by rw [← Nat.pow_add]
  have hpow4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
  have hpow6 : 1 ≤ (n + 2) ^ 6 := Nat.pow_pos (by omega)
  have hclean : 3 * (n + 2) ^ 2 * (31250 * (n + 2) ^ 4 + 160000) + 50 ≤ 600000 * (n + 2) ^ 6 := by
    have hmul4 : (n + 2) ^ 2 ≤ (n + 2) ^ 6 := by
      calc (n + 2) ^ 2 = (n + 2) ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ (n + 2) ^ 2 * (n + 2) ^ 4 := Nat.mul_le_mul_left _ hpow4
        _ = (n + 2) ^ 6 := h6.symm
    have hdist : 3 * (n + 2) ^ 2 * (31250 * (n + 2) ^ 4 + 160000) + 50 =
        93750 * ((n + 2) ^ 2 * (n + 2) ^ 4) + 480000 * (n + 2) ^ 2 + 50 := by ring
    rw [hdist, ← h6]
    have h1 := Nat.mul_le_mul_left 480000 hmul4
    have h2' := Nat.mul_le_mul_left 50 hpow6
    have hlin : 93750 * (n + 2) ^ 6 + 480000 * (n + 2) ^ 6 + 50 * (n + 2) ^ 6 = 573800 * (n + 2) ^ 6 := by ring
    have hcmp : 573800 * (n + 2) ^ 6 ≤ 600000 * (n + 2) ^ 6 := Nat.mul_le_mul_right _ (by omega)
    omega
  exact le_trans htot_eq hclean

/-- **Extension-Free Polynomial `fMC_F` Refutation of `benSassonTseitin n` Over Every Field:**
Over every `[Field F]`, `benSassonTseitin n` (`n ≥ 1`) admits an extension-free `fMC_F` refutation
of polynomial size `≤ C * (n + 2) ^ K`. -/
theorem fmc_tseitin_poly_all_fields (F : Type) [Field F] :
    ∃ C K : Nat, 1 ≤ K ∧ ∀ n : Nat, 1 ≤ n →
      ∃ π : fMCProof F (cnfToMLForms F (benSassonTseitin n)), π.size ≤ C * (n + 2) ^ K := by
  by_cases h2 : (2 : F) = 0
  · obtain ⟨c, k, h⟩ := fmc_tseitin_poly_char2 (F := F) h2
    refine ⟨c, max 1 k, le_max_left 1 k, fun n hn => ?_⟩
    obtain ⟨π, hπ⟩ := h n hn
    exact ⟨π, le_trans hπ (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (le_max_right 1 k)))⟩
  · refine ⟨600000, 6, by omega, fun n hn => fmc_tseitin_poly_of_two_ne_zero h2 n hn⟩

-- Relate `List.foldl xor` to parity of `List.countP`.
private theorem foldl_xor_eq_decide_countP {α : Type} (p : α → Bool) :
    ∀ (l : List α) (b : Bool),
      l.foldl (fun acc x => xor acc (p x)) b = xor b (decide (l.countP p % 2 = 1))
  | [], b => by cases b <;> simp
  | x :: xs, b => by
      rw [List.foldl_cons, List.countP_cons, foldl_xor_eq_decide_countP p xs (xor b (p x))]
      rcases Nat.mod_two_eq_zero_or_one (xs.countP p) with hmod | hmod
      · cases b <;> cases hx : p x <;> simp [Nat.add_mod, hmod]
      · cases b <;> cases hx : p x <;> simp [Nat.add_mod, hmod]

-- `f2Dot u v` equals the parity of `(List.finRange k).countP (fun i => u i && v i)`.
private theorem f2Dot_eq_decide_countP {k : Nat} (u v : Fin k → Bool) :
    f2Dot u v = decide (((List.finRange k).countP fun i => u i && v i) % 2 = 1) := by
  dsimp only [f2Dot]
  rw [foldl_xor_eq_decide_countP]
  simp

-- `xorList f l` equals `foldl xor false` along `l`.
private theorem xorList_eq_foldl {α : Type} (f : α → Bool) :
    ∀ (l : List α) (b : Bool),
      xor b (xorList f l) = l.foldl (fun acc x => xor acc (f x)) b
  | [], b => by simp [xorList]
  | x :: xs, b => by
      simp only [xorList, List.foldl_cons, ← xorList_eq_foldl f xs, Bool.xor_assoc]

-- Count predicate over a mapped filtered list.
private theorem countP_map_filter {α β : Type} (p : α → Bool) (g : α → β) (q : β → Bool) :
    ∀ l : List α,
      ((l.filter p).map g).countP q = l.countP (fun a => p a && q (g a))
  | [] => by simp
  | a :: as => by
      rw [List.filter_cons]
      cases hp : p a <;> cases hq : q (g a) <;>
        simp [hp, hq, List.countP_cons, countP_map_filter p g q as]

-- `xorList` over a mapped filtered list reduces to `countP` parity.
private theorem xorList_map_filter_eq_decide {α β : Type} (p : α → Bool) (g : α → β) (q : β → Bool)
    (l : List α) :
    xorList q ((l.filter p).map g) =
      decide ((l.countP fun a => p a && q (g a)) % 2 = 1) := by
  have h1 : xor false (xorList q ((l.filter p).map g)) =
      ((l.filter p).map g).foldl (fun acc y => xor acc (q y)) false := xorList_eq_foldl q _ false
  rw [Bool.false_xor] at h1
  rw [h1, foldl_xor_eq_decide_countP, Bool.false_xor, countP_map_filter]

/-- **Extension-Free Cubic-Size `fMC_F` Refutation of `expanderMod2CNF n` (`(2 : F) ≠ 0`):**
For every field `F` with `(2 : F) ≠ 0` and every `n : Nat`, `expanderMod2CNF n` admits an
extension-free `fMC_F` refutation of size `≤ 200000000 * (n + 2) ^ 3`. -/
theorem fmc_expanderMod2_poly_of_two_ne_zero {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (n : Nat) :
    ∃ π : fMCProof F (cnfToMLForms F (expanderMod2CNF n)),
      π.size ≤ 200000000 * (n + 2) ^ 3 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hdef : expanderMod2CNF 0 = ([[]] : CNF 0) := rfl
    have hc_one : clauseMLForm F ([] : Clause 0) = .one := by
      have htaut : isTautClause ([] : Clause 0) = false := rfl
      apply SynMultilinearForm.ext_raw
      rw [clauseMLForm, htaut]
      rfl
    let ax : List (SynMultilinearForm F 0) := cnfToMLForms F (expanderMod2CNF 0)
    let st0 := fMCState.empty ax
    let axStep : fMCStep F ax st0.lines := .axiomLine ⟨0, by simp [ax, cnfToMLForms, hdef]⟩
    let st1 := st0.snoc axStep
    let idx := st0.lastIdx axStep
    have hidx : st1.lines[idx.val]'idx.isLt = .one := by
      have h := st0.get_lastIdx axStep
      dsimp only [st1, idx] at h ⊢
      rw [h]
      simp [axStep, fMCStep.formula, ax, cnfToMLForms, hdef, hc_one]
    let π : fMCProof F (cnfToMLForms F (expanderMod2CNF 0)) :=
      st1.toProof idx ((SynMLEqProof.refl (.one : SynMultilinearForm F 0)).castEq hidx.symm rfl)
    refine ⟨π, ?_⟩
    rw [show π = st1.toProof idx ((SynMLEqProof.refl (.one : SynMultilinearForm F 0)).castEq hidx.symm rfl) from rfl,
      fMCState.size_toProof]
    have hst1_sz : st1.deriv.traceSize ≤ 10 := by
      dsimp only [st1, st0]
      rw [fMCState.traceSize_snoc]
      have h0_tr : (fMCState.empty ax).deriv.traceSize = 0 := by simp [fMCState.empty, fMCDerivation.traceSize]
      dsimp only [fMCState.empty, axStep, fMCStep.stepSize, fMCStep.formula] at h0_tr ⊢
      rw [h0_tr]
      simp [ax, cnfToMLForms, hdef, hc_one, SynMultilinearForm.size_one]
    have hsz1 : ((SynMLEqProof.refl (.one : SynMultilinearForm F 0)).castEq hidx.symm rfl).size ≤ 2 := by
      rw [SynMLEqProof.size_castEq]; dsimp only [SynMLEqProof.size]; omega
    omega
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hdef : expanderMod2CNF n = f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
      simp [expanderMod2CNF, hn0]
    let eqs : List (List (Fin n) × Bool) :=
      ((List.finRange (2 * n)).filter (expanderMod2Dual n)).map fun i =>
        (rowSupport (explicitExpanderMat n) i, expanderMod2RHS n i)
    have hdual := expanderMod2Dual_spec hn1
    have heqs : ∀ p ∈ eqs, p.1.Nodup ∧ p.1.length ≤ 8 ∧
        ∀ c ∈ parityClausesAux p.1 p.2, c ∈ expanderMod2CNF n := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      refine ⟨?_, ?_, fun c hc => ?_⟩
      · exact List.Nodup.filter _ (List.nodup_finRange n)
      · change (rowSupport (explicitExpanderMat n) i).length ≤ 8
        by_cases hn8 : 8 ≤ n
        · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
        · have hle := List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
          have hfin : (rowSupport (explicitExpanderMat n) i).length ≤ n := by
            simpa [rowSupport] using hle
          omega
      · rw [hdef]
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩
    have heven : ∀ v : Fin n, (eqs.countP fun p => decide (v ∈ p.1)) % 2 = 0 := by
      intro v
      have hcnt : (eqs.countP fun p => decide (v ∈ p.1)) =
          (List.finRange (2 * n)).countP (fun i => expanderMod2Dual n i && explicitExpanderMat n i v) := by
        dsimp only [eqs]
        rw [countP_map_filter]
        refine List.countP_congr fun i _ => ?_
        have hmem : v ∈ rowSupport (explicitExpanderMat n) i ↔ explicitExpanderMat n i v = true := by
          simp [rowSupport, List.mem_filter, List.mem_finRange]
        cases hmat : explicitExpanderMat n i v <;> simp [hmem, hmat]
      have hd := hdual.1 v
      rw [f2Dot_eq_decide_countP] at hd
      rw [hcnt]
      have hne1 : ((List.finRange (2 * n)).countP
          fun i => expanderMod2Dual n i && explicitExpanderMat n i v) % 2 ≠ 1 := by
        intro heq1
        rw [heq1] at hd
        cases hd
      omega
    have hodd : xorList (fun p => p.2) eqs = true := by
      have hd := hdual.2
      rw [f2Dot_eq_decide_countP] at hd
      dsimp only [eqs]
      rw [xorList_map_filter_eq_decide]
      exact hd
    obtain ⟨π, hπ⟩ := f2ParitySystem_to_fMC h2 (expanderMod2CNF n) eqs heqs heven hodd
    refine ⟨π, le_trans hπ ?_⟩
    have heqs_len : eqs.length ≤ 2 * n := by
      dsimp only [eqs]
      rw [List.length_map]
      exact le_trans (List.length_filter_le _ _) (by simp)
    have hle1 : 1 ≤ (n + 2) ^ 3 := Nat.pow_pos (by omega)
    have hsq : (n + 8 + 12) ^ 2 ≤ 121 * (n + 2) ^ 2 := by
      have h1 : n + 8 + 12 ≤ 11 * (n + 2) := by omega
      calc (n + 8 + 12) ^ 2 ≤ (11 * (n + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 121 * (n + 2) ^ 2 := by ring
    have hstep : 500 * (8 + 2) * 4 ^ 8 + 250 * (8 + 2) * (n + 8 + 12) ^ 2 ≤
        327680000 + 302500 * (n + 2) ^ 2 := by
      have h4pow : 4 ^ 8 = 65536 := by decide
      have hm1 : 250 * (8 + 2) * (n + 8 + 12) ^ 2 ≤ 302500 * (n + 2) ^ 2 := by
        calc 250 * 10 * (n + 8 + 12) ^ 2 ≤ 2500 * (121 * (n + 2) ^ 2) := Nat.mul_le_mul_left 2500 hsq
          _ = 302500 * (n + 2) ^ 2 := by ring
      omega
    have heqs1 : eqs.length + 1 ≤ 2 * (n + 2) := by omega
    have hmul : (eqs.length + 1) * (500 * (8 + 2) * 4 ^ 8 + 250 * (8 + 2) * (n + 8 + 12) ^ 2) + 50 ≤
        2 * (n + 2) * (327680000 + 302500 * (n + 2) ^ 2) + 50 := by
      have := Nat.mul_le_mul heqs1 hstep
      omega
    have h3eq : (n + 2) ^ 3 = (n + 2) * (n + 2) ^ 2 := by ring
    have hpow2 : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
    have h2le3 : n + 2 ≤ (n + 2) ^ 3 := by
      calc n + 2 = (n + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + 2) * (n + 2) ^ 2 := Nat.mul_le_mul_left _ hpow2
        _ = (n + 2) ^ 3 := h3eq.symm
    have hdist : 2 * (n + 2) * (327680000 + 302500 * (n + 2) ^ 2) + 50 =
        655360000 * (n + 2) + 605000 * ((n + 2) * (n + 2) ^ 2) + 50 := by ring
    rw [hdist, ← h3eq] at hmul
    have hlin1 : 655360000 * (n + 2) ≤ 655360000 * (n + 2) ^ 3 := Nat.mul_le_mul_left _ h2le3
    have hlin2 : 50 ≤ 50 * (n + 2) ^ 3 := by omega
    -- Wait: `655360000 + 605000 + 50 ≤ 700000000`? Note `(n + 2) ^ 3 ≥ 8`, so `655360000*(n+2) + ...` wait!
    -- Let's check exact arithmetic cleanly! `655360000*(n+2) ≤ 655360000/4 * (n+2)^3` since `4 ≤ (n+2)^2`!!
    have h4sq : 4 ≤ (n + 2) ^ 2 := by
      have : 2 ≤ n + 2 := by omega
      nlinarith
    have hlin4 : 4 * (n + 2) ≤ (n + 2) ^ 3 := by nlinarith
    have h65 : 655360000 * (n + 2) ≤ 163840000 * (n + 2) ^ 3 := by
      calc 655360000 * (n + 2) = 163840000 * (4 * (n + 2)) := by ring
        _ ≤ 163840000 * (n + 2) ^ 3 := Nat.mul_le_mul_left _ hlin4
    omega

/-- **Extension-Free Polynomial `fMC_F` Refutation of `expanderMod2CNF` Over Every Field:**
Over every `[Field F]`, `expanderMod2CNF n` admits an extension-free `fMC_F` refutation of
uniform polynomial size `≤ C * (n + 2) ^ K`. -/
theorem fmc_expanderMod2_poly_all_fields (F : Type) [Field F] :
    ∃ C K : Nat, 1 ≤ K ∧ ∀ n : Nat,
      ∃ π : fMCProof F (cnfToMLForms F (expanderMod2CNF n)), π.size ≤ C * (n + 2) ^ K := by
  by_cases h2 : (2 : F) = 0
  · obtain ⟨c, k, h⟩ := fmc_expanderMod2_poly_char2 (F := F) h2
    refine ⟨c, max 1 k, le_max_left 1 k, fun n => ?_⟩
    obtain ⟨π, hπ⟩ := h n
    exact ⟨π, le_trans hπ (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (le_max_right 1 k)))⟩
  · refine ⟨200000000, 3, by omega, fun n => ?_⟩
    have := fmc_expanderMod2_poly_of_two_ne_zero h2 n
    exact this

/-! ## Section 3: Unconditional Separations `{DAGRes, NS_F, PC_F, AC⁰-Frege} ⊊_p fMC_F` -/

/-- **`DAGRes` Cannot `p`-Simulate `fMC_F` (`dagRes_cannot_p_simulate_fmc_all_fields`):**
Over every `[Field F]`, no polynomial-size `DAGRes` refutation simulates `fMC_F` on
`expanderMod2CNF n`. -/
theorem dagRes_cannot_p_simulate_fmc_all_fields (F : Type) [Field F] :
    ¬ PSimulates dagResSystem (fmcCNFSystem F) := by
  obtain ⟨C, K, hK, hfmc⟩ := fmc_expanderMod2_poly_all_fields F
  refine not_pSimulates_of_poly_and_exp (fun n => n) expanderMod2CNF (C_v := 1) (C_s := 4608)
    (C_T := C) (d := K) (C_lb := 240500000) hK (by decide)
    (fun n => by omega) cnfSize_expanderMod2CNF_le (fun n => hfmc n) (fun n hn π => ?_)
  have hlb := (expanderMod2CNF_dagRes_lower_bound (n := n) (by omega)).2 π
  have hdiv : n / 240500000 ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n) := by
    let q := n / 1900
    have hq_lb : 126578 ≤ q := by dsimp only [q]; omega
    have hw_sub : q ≤ 2 * ((n / 604) / 2 + 1) - 8 := by dsimp only [q]; omega
    have hn_ub : 8 * n ≤ 126578 * q := by
      have hdm := Nat.div_add_mod n 1900
      have hmod := Nat.mod_lt n (by decide : 0 < 1900)
      dsimp only [q] at hdm ⊢
      omega
    have hdiv' : n / 240500000 ≤ q / 126578 := by
      dsimp only [q]; rw [Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_left (by decide : 1900 * 126578 ≤ 240500000) (by decide)
    have hmul : (n / 240500000) * (8 * n) ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 := by
      calc (n / 240500000) * (8 * n)
          ≤ (q / 126578) * (126578 * q) := Nat.mul_le_mul hdiv' hn_ub
        _ = ((q / 126578) * 126578) * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 126578)
        _ ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul hw_sub hw_sub
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hdiv) hlb

/-- **Strict Separation `DAGRes ⊊_p fMC_F` (`dagRes_strictly_below_fmc_all_fields`):**
Over every `[Field F]`, syntactic multilinear calculus strictly `p`-simulates general DAG
Resolution. -/
theorem dagRes_strictly_below_fmc_all_fields (F : Type) [Field F] :
    StrictPSimulates (fmcCNFSystem F) dagResSystem :=
  ⟨fmc_p_simulates_dagRes F, dagRes_cannot_p_simulate_fmc_all_fields F⟩

/-- **Characteristic-`≠ 2` Separation of `PCR_F`, `PC_F`, and `AlgNS_F` from `fMC_F`:**
Over every field `F` with `(2 : F) ≠ 0`, `expanderMod2CNF` exponentially separates `fMC_F` from
`pcrCNFSystem F`, `AlgebraicProofCore.pcCNFSystem F`, and `algNSCNFSystem F`. -/
theorem pcr_cannot_p_simulate_fmc_of_two_ne_zero {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    ¬ PSimulates (pcrCNFSystem F) (fmcCNFSystem F) ∧
    ¬ PSimulates (pcCNFSystem F) (fmcCNFSystem F) ∧
    ¬ PSimulates (algNSCNFSystem F) (fmcCNFSystem F) := by
  have hpcr : ¬ PSimulates (pcrCNFSystem F) (fmcCNFSystem F) := by
    refine not_pSimulates_of_poly_and_exp (fun n => n) expanderMod2CNF (C_v := 1) (C_s := 4608)
      (C_T := 200000000) (d := 3) (C_lb := 240500000) (by decide) (by decide)
      (fun n => by omega) cnfSize_expanderMod2CNF_le
      (fun n => fmc_expanderMod2_poly_of_two_ne_zero h2 n)
      (fun n hn π => (expanderMod2_and_Mod3_uniform_pcr_exp_lb hn).1 F h2 π)
  refine ⟨hpcr, fun hpc => hpcr (psimulates_trans (pcr_p_simulates_pc F) hpc),
    fun hns => hpcr (psimulates_trans (pcr_p_simulates_algNS F) hns)⟩

/-- **Strict Algebraic Separation `{NS_F, PC_F} ⊊_p fMC_F` Across Every Field:**
Re-exports `PNP.RazTzameretMultilinearPHPProof.ns_pc_strictly_below_fmc_all_fields`: over every
field `[Field F]`, `fMC_F` strictly `p`-simulates `algNSCNFSystem F`, `AlgebraicProofCore.pcCNFSystem F`,
and `PolynomialCalculusPHP.pcCNFSystem F`. -/
theorem ns_pc_strictly_below_fmc_all_fields (F : Type) [Field F] :
    StrictPSimulates (fmcCNFSystem F) (algNSCNFSystem F) ∧
    StrictPSimulates (fmcCNFSystem F) (pcCNFSystem F) ∧
    StrictPSimulates (fmcCNFSystem F) (PolynomialCalculusPHP.pcCNFSystem F) :=
  PNP.RazTzameretMultilinearPHPProof.ns_pc_strictly_below_fmc_all_fields F

/-- **Constant-Depth `AC⁰`-Frege Cannot `p`-Simulate `fMC_F` (`ac0Frege_cannot_p_simulate_fmc_all_fields`):**
Over every field `F` and every formula depth `d`, neither Hilbert `AC⁰`-Frege (`ac0FregeSystem d`)
nor Gentzen-style `AC⁰`-Frege (`ac0PKFregeSystem d`) can `p`-simulate `fMC_F`, separated
exponentially by `benSassonTseitin n`. -/
theorem ac0Frege_cannot_p_simulate_fmc_all_fields (F : Type) [Field F] (d : Nat) :
    ¬ PSimulates (ac0FregeSystem d) (fmcCNFSystem F) ∧
    ¬ PSimulates (ac0PKFregeSystem d) (fmcCNFSystem F) := by
  have hpk : ¬ PSimulates (ac0PKFregeSystem d) (fmcCNFSystem F) := by
    rintro ⟨c, k, hsim⟩
    obtain ⟨C, K, hK, hfmc⟩ := fmc_tseitin_poly_all_fields F
    let E₀ := 5 ^ (d + 4)
    let E := 5 ^ (d + 5)
    let N₀ := (200 * E₀ ^ 2) ^ E
    let D := 2 * max 3 K * max 1 k
    let M := c * (C + 70) ^ k + 2
    obtain ⟨m, hm2, hm⟩ := exp_dominates_poly (E * D) (M + 2 ^ N₀)
    let n := m ^ E
    have hE_pos : 1 ≤ E := Nat.pow_pos (by omega)
    have hN₀_lt_m : N₀ < m := by
      by_contra hle
      have hge : m ≤ N₀ := Nat.le_of_not_gt hle
      have h2_le : 2 ^ m ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by omega) hge
      have h1_pow : 1 ≤ (m + 2) ^ (E * D) := Nat.pow_pos (by omega)
      have hlow : 2 ^ N₀ ≤ (M + 2 ^ N₀) * (m + 2) ^ (E * D) := by
        calc 2 ^ N₀ ≤ M + 2 ^ N₀ := Nat.le_add_left _ _
          _ = (M + 2 ^ N₀) * 1 := (Nat.mul_one _).symm
          _ ≤ (M + 2 ^ N₀) * (m + 2) ^ (E * D) := Nat.mul_le_mul_left _ h1_pow
      exact absurd (lt_of_le_of_lt hlow (lt_of_lt_of_le hm h2_le)) (lt_irrefl _)
    have hn_ge : N₀ ≤ n := le_trans (Nat.le_of_lt hN₀_lt_m) (Nat.le_self_pow (by omega : E ≠ 0) m)
    have hn1 : 1 ≤ n := by
      have h2e : 2 ≤ m ^ E := le_trans hm2 (Nat.le_self_pow (by omega : E ≠ 0) m)
      omega
    obtain ⟨πT, hπT⟩ := hfmc n hn1
    obtain ⟨πS, hπS⟩ := hsim πT
    have hlb := (ac0Frege_tseitin_exponential_lower_bound d n hn_ge πS).2
    have hroot : natRoot E n = m := by
      apply le_antisymm
      · by_contra hgt
        have hlt : m + 1 ≤ natRoot E n := Nat.lt_of_not_ge hgt
        have hpow : (m + 1) ^ E ≤ (natRoot E n) ^ E := Nat.pow_le_pow_left hlt E
        have hnat := natRoot_pow_le E n hE_pos
        have hgt_n : n < (m + 1) ^ E := Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
        omega
      · exact natRoot_ge_of_pow_le hE_pos (le_refl n)
    rw [hroot] at hlb
    have hcs0 := tseitinCNF_cnfSize_le (benSassonGraph n) (benSassonCharge n) 3 3
      (benSassonGraph_degree_le_three n) (benSassonTseitin_width_le n)
    have hV : bsNumV n ≤ 2 * (n + 2) ^ 2 := by
      dsimp only [bsNumV]; rw [Nat.pow_two]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
    have hcs : cnfSize (benSassonTseitin n) ≤ 64 * (n + 2) ^ 2 := by
      dsimp only [benSassonTseitin] at hcs0 ⊢
      have h32 : (3 + 1) * 2 ^ 3 = 32 := by decide
      have hV' : (benSassonGraph n).numV ≤ 2 * (n + 2) ^ 2 := hV
      calc cnfSize (tseitinCNF (benSassonGraph n) (benSassonCharge n))
          ≤ 32 * (benSassonGraph n).numV := by rw [← h32]; exact hcs0
        _ ≤ 32 * (2 * (n + 2) ^ 2) := Nat.mul_le_mul_left 32 hV'
        _ = 64 * (n + 2) ^ 2 := by ring
    have hE_var : bsNumE n ≤ 3 * (n + 2) ^ 2 := by
      dsimp only [bsNumE]; rw [Nat.pow_two]
      have hm1 : (n + 1) * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hm2' : (n + 1) * (n - 1) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hm3 : n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      omega
    let K' := max 3 K
    have hK3 : 3 ≤ K' := le_max_left 3 K
    have hKK' : K ≤ K' := le_max_right 3 K
    have hb : 1 ≤ n + 2 := by omega
    have hZ : (fmcCNFSystem F).size πT + cnfSize (benSassonTseitin n) + bsNumE n + 2 ≤
        (C + 70) * (n + 2) ^ K' := by
      dsimp only [fmcCNFSystem]
      have h1 := le_trans hπT (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hb hKK'))
      have h2 := le_trans hcs (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right hb (by omega : 2 ≤ K')))
      have h3 := le_trans hE_var (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hb (by omega : 2 ≤ K')))
      have h4 : 2 ≤ 3 * (n + 2) ^ K' := by
        have hp : 1 ≤ (n + 2) ^ K' := Nat.pow_pos hb
        omega
      calc πT.size + cnfSize (benSassonTseitin n) + bsNumE n + 2
          ≤ C * (n + 2) ^ K' + 64 * (n + 2) ^ K' + 3 * (n + 2) ^ K' + 3 * (n + 2) ^ K' := by
              exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
        _ = (C + 70) * (n + 2) ^ K' := by ring
    have hS_bd : πS.symbolSize ≤ c * (C + 70) ^ k * (n + 2) ^ (K' * k) := by
      have hmul := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hmul
      exact le_trans hπS hmul
    have hn_le_m : n + 2 ≤ (m + 2) ^ (2 * E) := by
      have h2m : 2 ≤ m ^ E := le_trans hm2 (Nat.le_self_pow (by omega : E ≠ 0) m)
      calc n + 2 ≤ m ^ E + m ^ E := by omega
        _ = 2 * m ^ E := by ring
        _ ≤ m * m ^ E := Nat.mul_le_mul_right _ hm2
        _ ≤ (m + 2) ^ E * (m + 2) ^ E := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega) E)
            exact Nat.le_trans (by omega : m ≤ m + 2) (Nat.le_self_pow (by omega : E ≠ 0) (m + 2))
        _ = (m + 2) ^ (2 * E) := by rw [← Nat.pow_add, Nat.two_mul]
    have hfin_ub : πS.symbolSize ≤ M * (m + 2) ^ (E * D) := by
      have hpow_m : (n + 2) ^ (K' * k) ≤ (m + 2) ^ (E * D) := by
        calc (n + 2) ^ (K' * k)
            ≤ ((m + 2) ^ (2 * E)) ^ (K' * k) := Nat.pow_le_pow_left hn_le_m _
          _ = (m + 2) ^ (E * (2 * K' * k)) := by rw [← Nat.pow_mul]; congr 1; ring
          _ ≤ (m + 2) ^ (E * D) := by
              refine Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left E ?_)
              dsimp only [D, K']
              exact Nat.mul_le_mul_left (2 * max 3 K) (le_max_right 1 k)
      have hM : c * (C + 70) ^ k ≤ M := by dsimp only [M]; omega
      calc πS.symbolSize ≤ c * (C + 70) ^ k * (n + 2) ^ (K' * k) := hS_bd
        _ ≤ M * (n + 2) ^ (K' * k) := Nat.mul_le_mul_right _ hM
        _ ≤ M * (m + 2) ^ (E * D) := Nat.mul_le_mul_left M hpow_m
    have hdom : M * (m + 2) ^ (E * D) < 2 ^ m :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right M (2 ^ N₀))) hm
    omega
  exact ⟨fun hf => hpk (psimulates_trans (ac0PKFrege_p_simulates_ac0Frege d) hf), hpk⟩

/-- **`AC⁰`-Frege vs. `fMC_F` on `phpCNF` (`ac0Frege_vs_fmc_php_separation`):**
Bundles the Raz–Tzameret `fMC_F` quasipolynomial/polynomial upper bounds on `phpCNF n` alongside
the `2^{Ω(n^{1/5^{d+2}})}` exponential `AC⁰`-Frege lower bound (`ac0_frege_php_exponential_lower_bound`
and `ac0_frege_php_superpoly_lower_bound`). -/
theorem ac0Frege_vs_fmc_php_separation :
    (∀ (F : Type) [Field F] (d : Nat),
      (∀ n : Nat, ∃ π : fMCProof F (cnfToMLForms F (phpCNF n)),
        π.size ≤ 2000 * (n + 4) ^ 4 * (RazTzameretMultilinearPHPProof.treeSymBound n + n + 4)) ∧
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        ∀ π : PNP.ParisWilkieAC0FregeIndependence.AC0FregeRefutation (phpCNF n) d,
          2 ^ (natRoot (5 ^ (d + 2)) n) ≤ π.symbolSize)) ∧
    (∀ (F : Type) [Field F] [Infinite F] (d : Nat),
      (∃ C K : Nat, ∀ n : Nat,
        ∃ π : fMCProof F (cnfToMLForms F (phpCNF n)), π.size ≤ C * (n + 2) ^ K) ∧
      (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
        ∀ π : PNP.ParisWilkieAC0FregeIndependence.AC0FregeRefutation (phpCNF n) d,
          c * (n + 2) ^ k < π.symbolSize)) := by
  refine ⟨fun F _ d => ?_, fun F _ _ d => ?_⟩
  · refine ⟨fmc_quasipoly_php_all_rings F, (5 ^ (d + 2) : Nat) ^ 0 + 4 ^ (5 ^ (d + 2)), fun n hn π => ?_⟩
    have hn' : 4 ^ (5 ^ (d + 2)) ≤ n := le_trans (Nat.le_add_left _ _) hn
    exact (ac0_frege_php_exponential_lower_bound d n hn' π).2
  · refine ⟨⟨802000 * 2 ^ 7, 7, fun n => ?_⟩, fun c k => ac0_frege_php_superpoly_lower_bound d k c⟩
    obtain ⟨π, hπ⟩ := raz_tzameret_php_poly_of_infinite F n
    refine ⟨π, le_trans hπ ?_⟩
    have hadd : n + 4 ≤ 2 * (n + 2) := by omega
    have hpow : (n + 4) ^ 7 ≤ 2 ^ 7 * (n + 2) ^ 7 := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hadd 7
    have hmul := Nat.mul_le_mul_left 802000 hpow
    omega

/-! ## Section 4: Raz Partial-Derivative Rank Barrier vs. Berkowitz `VNC² ⊆ VP` -/

/-- **Raz (STOC 2004 / JACM 2009) Barrier Directly on `SynMultilinearForm`:**
Over every field `F`, any syntactic multilinear formula `Φ : SynMultilinearForm F (n * n)` whose
formal polynomial equals `detPoly F n` requires `n ^ (Nat.log 2 n / 256) ≤ Φ.size` for every
`n ≥ razThreshold` (and beats every fixed polynomial `c * (n + 2) ^ k`). -/
theorem raz_det_synML_superpoly_lb (F : Type) [Field F] :
    (∀ {n : Nat}, razThreshold ≤ n →
      ∀ Φ : SynMultilinearForm F (n * n), Φ.toMvPoly = detPoly F n →
        n ^ (Nat.log 2 n / 256) ≤ Φ.size) ∧
    (∀ c k : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ∀ Φ : SynMultilinearForm F (n * n), Φ.toMvPoly = detPoly F n →
        c * (n + 2) ^ k < Φ.size) := by
  refine ⟨fun {n} hn Φ hΦ => ?_, fun c k => ?_⟩
  · exact raz_det_multilinear_formula_n_pow_log_n hn Φ.form hΦ
  · obtain ⟨n₀, hn₀⟩ := raz_det_multilinear_formula_superpoly_lb F c k
    exact ⟨n₀, fun n hn Φ hΦ => hn₀ n hn Φ.form hΦ⟩

/-- **Raz Partial-Derivative Rank Barrier vs. Berkowitz `VNC² ⊆ VP`:**
Contrasts the unconditional superpolynomial `n^{⌊log₂ n⌋ / 256}` barrier against computing
`detPoly F n` as a syntactic multilinear formula `SynMultilinearForm F (n * n)` (`fMC_F` formula
line representation) against Berkowitz's `O(n^5)`-size, `O(log² n)`-depth general algebraic circuits
in `InVNC2 F (detFamily F) ⊆ InVP F (detFamily F)`. -/
theorem raz_partial_deriv_barrier_vs_berkowitz_vp_vnc2 (F : Type) [Field F] :
    (InVNC2 F (detFamily F) ∧ InVP F (detFamily F)) ∧
    (∀ c k : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ∀ Φ : SynMultilinearForm F (n * n), Φ.toMvPoly = detPoly F n →
        c * (n + 2) ^ k < Φ.size) ∧
    (∀ {n : Nat}, razThreshold ≤ n →
      ∀ Φ : SynMultilinearForm F (n * n), Φ.toMvPoly = detPoly F n →
        n ^ (Nat.log 2 n / 256) ≤ Φ.size) :=
  ⟨det_in_log2_depth_vp F,
   (raz_det_synML_superpoly_lb F).2,
   (raz_det_synML_superpoly_lb F).1⟩

end PNP.MultilinearTseitinAndSeparations




