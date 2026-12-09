/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FLMNVPCRVsPCSeparation

/-!
# Fourier-Basis `BOP(⊕)` Tautology, Polynomial-Size `PCR`, and Linear `FourierPC` on `Mod_2`

This module formalizes the two opposing CNF families underlying the incomparability between
Boolean `{0, 1}` Polynomial Calculus with Resolution (`PCR_{0,1}`) and `{±1}` Fourier Polynomial
Calculus (`FourierPC`, Mouli, *FOCS* '24, `doi:10.1109/focs61266.2024.00055`, *ECCC TR24-046*):

1. **`FourierPC` Proof System & `O(n)` Refutation of `expanderMod2CNF n`:**
   - Packages `fourierPCSystem F` as a `CNFProofSystem` over any field `F` with `[NeZero (2 : F)]`
     via `fourierPC_cnf_sound`.
   - Proves the exact Fourier clause-sum identity `parityClausesAux_fourier_sum` relating the
     Fourier encoding of a parity constraint `parityClausesAux vs target` to
     `∏ v ∈ vs, Y_v - signBool F target`.
   - Uses `expanderMod2Dual_spec` (`uᵀ · M = 0 mod 2`, `uᵀ · b = 1`) and a telescoping
     `4`-step square-elimination chain over paired variables `(Y_v ^ 2 - 1)` to construct an
     explicit `O(n)`-monomial-size `FourierPCProof` of `expanderMod2CNF n`
     (`expanderMod2CNF_fourierPC_linear_ub`), starkly contrasting the `2 ^ Ω(n)` `PCR_{0,1}` lower
     bound `expanderMod2CNF_pcr_lower_bound`.

2. **Repaired Binary Ordering Principle with OR-Gadgets (`bopOrCNF b ℓ S`):**
   - Parameterizes Mouli's `BOP^∨_{ℓ, n}` (`n = 2 ^ b`) by an arbitrary active subset
     `S : Finset (Fin (2 ^ b))` over `bopNumVars b ℓ = n * b + n ^ 2 * ℓ` variables, enforcing:
     - distinct-index comparisons `i ≠ j` in vertex, transitivity, and asymmetry axioms, plus the
       self-loop forbidding pointer clause `(y_j ≠ j)` and inactive-target pointer clauses
       `(y_j ≠ m)` for every `m ∉ S.erase j` (keeping every `bopOrCNF b ℓ S` unsatisfiable once
       `S.Nonempty` without `m ∉ S` / self-loop SAT holes);
     - full De Morgan quantification `∀ l₁ l₂ : Fin ℓ` across all transitivity and asymmetry clauses.
   - Establishes `Nodup` clauses, width `≤ b + ℓ + 2`, polynomial CNF size, and absence of self-loop
     and inactive variables.

3. **Explicit Polynomial-Size Stålmarck `DAGResProof` & `PCR_{0,1}` Simulation of `bopOrCNF`:**
   - Constructs a `b`-level binary pointer-resolution tree eliminating `y_j` in `≤ 2 * n` steps per
     active vertex `j ∈ S` (`≤ 2 * n ^ 2` total), followed by Stålmarck downward elimination
     deriving `[]` in `≤ n ^ 3 * ℓ ^ 2` steps (`bopOrCNF_dagRes_ub`, unconditionally proving
     `bopOrCNF_unsat`).
   - Compiles the explicit `DAGResProof` into a polynomial-size `PCRProof F (bopOrCNF b ℓ S)` over
     **every** field `F` via `pcr_p_simulates_dagRes` (`bopOrCNF_pcr_poly_ub`).
-/

set_option autoImplicit false

namespace PNP.FourierBasisBOPCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF)
open PNP.AlgebraicProofCore
open PNP.PCXORSubstitutionCore
open PNP.ABSRWGenerator (explicitExpanderMat explicitExpanderMat_rowWeight_le_8)
open PNP.BoundaryExpanderKCNFCore
open PNP.AlekhnovichRazborovExpanderPC
open PNP.FLMNVPCRVsPCSeparation

/-! ## Section 1: `fourierPCSystem` & `O(n)` `FourierPC` Refutation of `expanderMod2CNF` -/

section FourierPCSystemAndExpanderUB

/-- Package `{±1}` Fourier Polynomial Calculus (`FourierPCProof`) as a `CNFProofSystem` over any
field `F` with `(2 : F) ≠ 0` (`[NeZero (2 : F)]`). -/
noncomputable def fourierPCSystem (F : Type) [Field F] [NeZero (2 : F)] : CNFProofSystem where
  Proof cnf := FourierPCProof F (cnf.map (fourierClausePoly F))
  size π := π.size
  sound π := fourierPC_cnf_sound (NeZero.ne (2 : F)) π

/-- Sign character mapping `false ↦ 1` and `true ↦ -1` in any commutative ring `R`. -/
def signBool (R : Type) [CommRing R] (b : Bool) : R :=
  if b then -1 else 1

/-- Multiplicative XOR identity for `signBool`:
`signBool R (xor a b) = signBool R a * signBool R b`. -/
@[simp] theorem signBool_xor (R : Type) [CommRing R] (a b : Bool) :
    signBool R (xor a b) = signBool R a * signBool R b := by
  cases a <;> cases b <;> simp [signBool]

/-- Negation identity for `signBool`: `signBool R (!b) = -signBool R b`. -/
@[simp] theorem signBool_not (R : Type) [CommRing R] (b : Bool) :
    signBool R (!b) = -signBool R b := by
  cases b <;> simp [signBool]

private theorem fourierPcLinesAux_append_local {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s₁ s₂ : List (FourierPCStep R m)) :
    fourierPcLinesAux axioms acc (s₁ ++ s₂) =
      fourierPcLinesAux axioms (fourierPcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem fourierPcLinesAux_length_local {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s : List (FourierPCStep R m)) :
    (fourierPcLinesAux axioms acc s).length = acc.length + s.length := by
  induction s generalizing acc with
  | nil => simp [fourierPcLinesAux]
  | cons _ _ ih =>
      dsimp only [fourierPcLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem fourierPcLinesAux_getD_lt_local {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s : List (FourierPCStep R m))
    (j : Nat) (hj : j < acc.length) :
    (fourierPcLinesAux axioms acc s).getD j 0 = acc.getD j 0 := by
  induction s generalizing acc with
  | nil => rfl
  | cons s _ ih =>
      dsimp only [fourierPcLinesAux]
      have hj' : j < (acc ++ [fourierPcEvalStep axioms acc s]).length := by simp; omega
      rw [ih _ hj', List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
        ← List.getD_eq_getElem?_getD]

private theorem list_getD_last {α : Type} (d : α) (xs : List α) (x : α) :
    (xs ++ [x]).getD xs.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem polySize_fourierLitPoly_le (F : Type) [Field F] {n : Nat} (l : Lit n) :
    polySize (fourierLitPoly F l) ≤ 2 := by
  dsimp only [fourierLitPoly]
  refine le_trans (polySize_smul_le _ _) ?_
  refine le_trans (polySize_add_le _ _) ?_
  have h1 : polySize (1 : MvPolynomial (Fin n) F) ≤ 1 := by
    simpa only [map_one] using polySize_C_le (R := F) (n := n) 1
  have h2 : polySize ((if l.sign then (1 : F) else -1) • MvPolynomial.X l.var) ≤ 1 :=
    le_trans (polySize_smul_le _ _) (polySize_X_le _)
  omega

/-- Monomial size of `fourierClausePoly F c` is at most `2 ^ c.length`. -/
theorem polySize_fourierClausePoly_le (F : Type) [Field F] {n : Nat} (c : Clause n) :
    polySize (fourierClausePoly F c) ≤ 2 ^ c.length := by
  induction c with
  | nil =>
      simp only [fourierClausePoly, List.map_nil, List.prod_nil, List.length_nil, Nat.pow_zero]
      simpa only [map_one] using polySize_C_le (R := F) (n := n) 1
  | cons l ls ih =>
      simp only [fourierClausePoly, List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ']
      refine le_trans (polySize_mul_le _ _) ?_
      exact Nat.mul_le_mul (polySize_fourierLitPoly_le F l) ih

private theorem polySize_prod_X_le {R : Type} [CommRing R] {n : Nat} (vs : List (Fin n)) :
    polySize (vs.map MvPolynomial.X : List (MvPolynomial (Fin n) R)).prod ≤ 1 := by
  induction vs with
  | nil =>
      simpa only [List.map_nil, List.prod_nil, map_one] using polySize_C_le (R := R) (n := n) 1
  | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons]
      refine le_trans (polySize_mul_le _ _) ?_
      have hx := polySize_X_le (R := R) v
      calc polySize (MvPolynomial.X v : MvPolynomial (Fin n) R) *
            polySize (vs.map MvPolynomial.X).prod
          ≤ 1 * 1 := Nat.mul_le_mul hx ih
        _ = 1 := Nat.one_mul 1

private theorem fourierPcLinesAux_sum_le {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) :
    ∀ (steps : List (FourierPCStep R m)) (acc : List (MvPolynomial (Fin m) R)) (B : Nat),
      (∀ i, acc.length ≤ i → i < (fourierPcLinesAux axioms acc steps).length →
        polySize ((fourierPcLinesAux axioms acc steps).getD i 0) ≤ B) →
      ((fourierPcLinesAux axioms acc steps).map polySize).sum ≤
        (acc.map polySize).sum + steps.length * B
  | [], acc, _, _ => by simp [fourierPcLinesAux]
  | s :: ss, acc, B, hB => by
      let p := fourierPcEvalStep axioms acc s
      let acc₁ := acc ++ [p]
      have hp_mem : (fourierPcLinesAux axioms acc₁ ss).getD acc.length 0 = p := by
        rw [fourierPcLinesAux_getD_lt_local axioms acc₁ ss acc.length (by simp [acc₁])]
        exact list_getD_last 0 acc p
      have hlt_len : acc.length < (fourierPcLinesAux axioms acc₁ ss).length := by
        rw [fourierPcLinesAux_length_local]; simp [acc₁]; omega
      have hp_le : polySize p ≤ B := by
        rw [← hp_mem]
        exact hB acc.length (Nat.le_refl _) hlt_len
      have hss_le : ∀ i, acc₁.length ≤ i → i < (fourierPcLinesAux axioms acc₁ ss).length →
          polySize ((fourierPcLinesAux axioms acc₁ ss).getD i 0) ≤ B := by
        intro i hi1 hi2
        exact hB i (by simp [acc₁] at hi1; omega) hi2
      have ih := fourierPcLinesAux_sum_le axioms ss acc₁ B hss_le
      have hacc1_sum : (acc₁.map polySize).sum = (acc.map polySize).sum + polySize p := by
        simp [acc₁, List.map_append, List.sum_append]
      rw [hacc1_sum] at ih
      change ((fourierPcLinesAux axioms acc₁ ss).map polySize).sum ≤
        (acc.map polySize).sum + (s :: ss).length * B
      rw [List.length_cons, Nat.succ_mul]
      omega

/-- Exact Fourier sum identity for `parityClausesAux vs target`: over any field `F` with
`(2 : F) ≠ 0`, summing `fourierClausePoly F c` over `c ∈ parityClausesAux vs target` equals
`(2⁻¹ : F) • (1 - signBool F target • (vs.map MvPolynomial.X).prod)`. -/
theorem parityClausesAux_fourier_sum (F : Type) [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (vs : List (Fin n)) (target : Bool) :
    ((parityClausesAux vs target).map (fourierClausePoly F)).sum =
      (2⁻¹ : F) • (1 - (signBool F target) • (vs.map MvPolynomial.X).prod) := by
  induction vs generalizing target with
  | nil =>
      cases target with
      | false =>
          simp only [parityClausesAux, List.map_nil, List.sum_nil, List.prod_nil, signBool,
            Bool.false_eq_true, ↓reduceIte, one_smul, sub_self, smul_zero]
      | true =>
          simp only [parityClausesAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, fourierClausePoly, List.prod_nil, signBool, ↓reduceIte, neg_smul, one_smul,
            sub_neg_eq_add, MvPolynomial.smul_eq_C_mul]
          have h11 : (1 : MvPolynomial (Fin n) F) + 1 = MvPolynomial.C (2 : F) := by
            have hc2 : (MvPolynomial.C (2 : F) : MvPolynomial (Fin n) F) = 2 :=
              map_ofNat MvPolynomial.C 2
            rw [hc2]; ring
          rw [h11, ← map_mul, inv_mul_cancel₀ h2, map_one]
  | cons v vs ih =>
      simp only [parityClausesAux, List.map_append, List.sum_append, List.map_cons, List.prod_cons]
      have hfactor : ∀ (l : Lit n) (cs : List (Clause n)),
          ((cs.map fun c => l :: c).map (fourierClausePoly F)).sum =
            fourierLitPoly F l * (cs.map (fourierClausePoly F)).sum := by
        intro l cs
        induction cs with
        | nil => simp
        | cons c cs ihc =>
            simp only [List.map_cons, List.sum_cons, ihc, mul_add]
            rfl
      rw [hfactor ⟨v, false⟩, hfactor ⟨v, true⟩, ih (!target), ih target]
      rw [signBool_not, neg_smul, sub_neg_eq_add]
      dsimp only [fourierLitPoly]
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, MvPolynomial.smul_eq_C_mul]
      have h2inv : (MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2⁻¹ : F) * (1 + 1) :
          MvPolynomial (Fin n) F) = MvPolynomial.C (2⁻¹ : F) := by
        have h11 : (1 : MvPolynomial (Fin n) F) + 1 = MvPolynomial.C (2 : F) := by
          have hc2 : (MvPolynomial.C (2 : F) : MvPolynomial (Fin n) F) = 2 :=
            map_ofNat MvPolynomial.C 2
          rw [hc2]; ring
        rw [h11, mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, mul_one]
      let Y := (MvPolynomial.X v : MvPolynomial (Fin n) F)
      let P := ((vs.map MvPolynomial.X).prod : MvPolynomial (Fin n) F)
      let s := (MvPolynomial.C (signBool F target) : MvPolynomial (Fin n) F)
      calc
        MvPolynomial.C (2⁻¹ : F) * (1 + -Y) * (MvPolynomial.C (2⁻¹ : F) * (1 + s * P)) +
          MvPolynomial.C (2⁻¹ : F) * (1 + Y) * (MvPolynomial.C (2⁻¹ : F) * (1 - s * P))
            = (MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2⁻¹ : F) * (1 + 1)) *
                (1 - s * (Y * P)) := by ring
        _ = MvPolynomial.C (2⁻¹ : F) * (1 - s * (Y * P)) := by rw [h2inv]

private noncomputable def emitAxiomSum {F : Type} [Field F] {n : Nat}
    (accLen : Nat) (idxs : List Nat) : List (FourierPCStep F n) × Nat :=
  match idxs with
  | [] => ([.lincomb 0 0 0 0], accLen)
  | j :: rest =>
      rest.foldl (fun (st : List (FourierPCStep F n) × Nat) idx =>
        let axIdx := accLen + st.1.length
        (st.1 ++ [.axiomStep idx, .lincomb 1 st.2 1 axIdx], axIdx + 1))
        ([.axiomStep j], accLen)

private theorem emitAxiomSum_spec {F : Type} [Field F] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) F)) (idxs : List Nat) (M : Nat)
    (hax : ∀ j ∈ idxs, polySize (axioms.getD j 0) ≤ M) :
    let res := emitAxiomSum acc.length idxs
    let outAcc := fourierPcLinesAux axioms acc res.1
    res.1.length ≤ 2 * idxs.length + 1 ∧
    acc.length ≤ res.2 ∧ res.2 < outAcc.length ∧
    (∀ k < acc.length, outAcc.getD k 0 = acc.getD k 0) ∧
    outAcc.getD res.2 0 = (idxs.map fun j => axioms.getD j 0).sum ∧
    (∀ i, acc.length ≤ i → i < outAcc.length →
      polySize (outAcc.getD i 0) ≤ (idxs.length + 1) * M) := by
  cases idxs with
  | nil =>
      refine ⟨by simp [emitAxiomSum], Nat.le_refl _, ?_, ?_, ?_, ?_⟩
      · simp [emitAxiomSum, fourierPcLinesAux]
      · intro k hk; exact fourierPcLinesAux_getD_lt_local axioms acc _ k hk
      · simp [emitAxiomSum, fourierPcLinesAux, fourierPcEvalStep]
      · intro i hi1 hi2
        simp only [emitAxiomSum, fourierPcLinesAux, List.length_append, List.length_singleton] at hi2
        have hieq : i = acc.length := by omega
        subst hieq
        simp [emitAxiomSum, fourierPcLinesAux, fourierPcEvalStep, polySize]
  | cons j rest =>
      dsimp only [emitAxiomSum]
      have hfold : ∀ (xs prefixIdxs : List Nat) (st : List (FourierPCStep F n) × Nat),
          st.1.length ≤ 2 * prefixIdxs.length + 1 →
          acc.length ≤ st.2 →
          st.2 < acc.length + st.1.length →
          (fourierPcLinesAux axioms acc st.1).getD st.2 0 =
            (prefixIdxs.map fun k => axioms.getD k 0).sum →
          (∀ k ∈ prefixIdxs ++ xs, polySize (axioms.getD k 0) ≤ M) →
          (∀ i, acc.length ≤ i → i < acc.length + st.1.length →
            polySize ((fourierPcLinesAux axioms acc st.1).getD i 0) ≤ prefixIdxs.length * M) →
          let res := xs.foldl (fun (s : List (FourierPCStep F n) × Nat) idx =>
            let axIdx := acc.length + s.1.length
            (s.1 ++ [.axiomStep idx, .lincomb 1 s.2 1 axIdx], axIdx + 1)) st
          res.1.length ≤ 2 * (prefixIdxs.length + xs.length) + 1 ∧
          acc.length ≤ res.2 ∧
          res.2 < (fourierPcLinesAux axioms acc res.1).length ∧
          (fourierPcLinesAux axioms acc res.1).getD res.2 0 =
            ((prefixIdxs ++ xs).map fun k => axioms.getD k 0).sum ∧
          (∀ i, acc.length ≤ i → i < (fourierPcLinesAux axioms acc res.1).length →
            polySize ((fourierPcLinesAux axioms acc res.1).getD i 0) ≤
              (prefixIdxs.length + xs.length) * M) := by
        intro xs
        induction xs with
        | nil =>
            intro prefixIdxs st hlen hlo hhi hval _ hsz
            have hl : (fourierPcLinesAux axioms acc st.1).length = acc.length + st.1.length :=
              fourierPcLinesAux_length_local axioms acc st.1
            simpa [hl] using ⟨hlen, hlo, hhi, hval, hsz⟩
        | cons k ks ih =>
            intro prefixIdxs st hlen hlo hhi hval hall hsz
            dsimp only [List.foldl_cons]
            let axIdx := acc.length + st.1.length
            let sumIdx := axIdx + 1
            let s1 := st.1 ++ [.axiomStep k, .lincomb 1 st.2 1 axIdx]
            let acc1 := fourierPcLinesAux axioms acc st.1
            have hacc1_len : acc1.length = axIdx :=
              fourierPcLinesAux_length_local axioms acc st.1
            have hk_M : polySize (axioms.getD k 0) ≤ M :=
              hall k (List.mem_append_right _ List.mem_cons_self)
            have hacc2_eq : fourierPcLinesAux axioms acc s1 =
                acc1 ++ [axioms.getD k 0, acc1.getD st.2 0 + axioms.getD k 0] := by
              dsimp only [s1, acc1]
              rw [fourierPcLinesAux_append_local]
              simp only [fourierPcLinesAux, fourierPcEvalStep, one_smul]
              have hax_get : (acc1 ++ [axioms.getD k 0]).getD axIdx 0 = axioms.getD k 0 := by
                rw [← hacc1_len]; exact list_getD_last 0 acc1 _
              have hst_get : (acc1 ++ [axioms.getD k 0]).getD st.2 0 = acc1.getD st.2 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                  ← List.getD_eq_getElem?_getD]
              rw [hst_get, hax_get]
              simp [List.append_assoc, acc1]
            have hnew_val : (fourierPcLinesAux axioms acc s1).getD sumIdx 0 =
                ((prefixIdxs ++ [k]).map fun t => axioms.getD t 0).sum := by
              rw [hacc2_eq, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
                ← hval]
              have heq1 : (acc1 ++ [axioms.getD k 0, acc1.getD st.2 0 + axioms.getD k 0]) =
                  (acc1 ++ [axioms.getD k 0]) ++ [acc1.getD st.2 0 + axioms.getD k 0] := by
                simp [List.append_assoc]
              rw [heq1]
              have hidx_eq : sumIdx = (acc1 ++ [axioms.getD k 0]).length := by
                simp [sumIdx, hacc1_len, axIdx]
              rw [hidx_eq, list_getD_last]
            have hsz1 : ∀ i, acc.length ≤ i → i < acc.length + s1.length →
                polySize ((fourierPcLinesAux axioms acc s1).getD i 0) ≤
                  (prefixIdxs ++ [k]).length * M := by
              intro i hi1 hi2
              have hlen_s1 : s1.length = st.1.length + 2 := by simp [s1]
              rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
              by_cases hlt1 : i < acc1.length
              · have hprev_sz : polySize (acc1.getD i 0) ≤ prefixIdxs.length * M := hsz i hi1 (by omega)
                have hget : (fourierPcLinesAux axioms acc s1).getD i 0 = acc1.getD i 0 := by
                  rw [hacc2_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
                    ← List.getD_eq_getElem?_getD]
                rw [hget]
                exact Nat.le_trans hprev_sz (Nat.le_add_right _ _)
              · by_cases heq1 : i = acc1.length
                · have hget : (fourierPcLinesAux axioms acc s1).getD i 0 = axioms.getD k 0 := by
                    rw [hacc2_eq]
                    have heqa : (acc1 ++ [axioms.getD k 0, acc1.getD st.2 0 + axioms.getD k 0]) =
                        (acc1 ++ [axioms.getD k 0]) ++ [acc1.getD st.2 0 + axioms.getD k 0] := by
                      simp [List.append_assoc]
                    rw [heqa, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
                      ← List.getD_eq_getElem?_getD, heq1, list_getD_last]
                  rw [hget]
                  calc polySize (axioms.getD k 0) ≤ M := hk_M
                    _ ≤ prefixIdxs.length * M + M := Nat.le_add_left _ _
                · have heq2 : i = (acc1 ++ [axioms.getD k 0]).length := by
                    simp [hacc1_len] at hlt1 hi2 ⊢; omega
                  have hget : (fourierPcLinesAux axioms acc s1).getD i 0 =
                      acc1.getD st.2 0 + axioms.getD k 0 := by
                    rw [hacc2_eq]
                    have heqa : (acc1 ++ [axioms.getD k 0, acc1.getD st.2 0 + axioms.getD k 0]) =
                        (acc1 ++ [axioms.getD k 0]) ++ [acc1.getD st.2 0 + axioms.getD k 0] := by
                      simp [List.append_assoc]
                    rw [heqa, heq2, list_getD_last]
                  rw [hget]
                  refine le_trans (polySize_add_le _ _) ?_
                  have hst_sz : polySize (acc1.getD st.2 0) ≤ prefixIdxs.length * M :=
                    hsz st.2 hlo (by omega)
                  omega
            have hsum_hi : sumIdx < acc.length + s1.length := by
              dsimp only [sumIdx, axIdx, s1]
              rw [List.length_append, List.length_cons, List.length_singleton]
              omega
            have hnext := ih (prefixIdxs ++ [k]) (s1, sumIdx)
              (by simp [s1]; omega) (by dsimp only [sumIdx, axIdx]; omega)
              hsum_hi hnew_val (by simpa [List.append_assoc] using hall)
              (by simpa using hsz1)
            have heq_len : (prefixIdxs ++ [k]).length + ks.length =
                prefixIdxs.length + (k :: ks).length := by
              simp; omega
            refine ⟨?_, hnext.2.1, hnext.2.2.1, ?_, ?_⟩
            · exact le_trans hnext.1 (by rw [heq_len])
            · have h4 := hnext.2.2.2.1
              simpa [List.append_assoc] using h4
            · intro i hi1 hi2
              have h5 := hnext.2.2.2.2 i hi1 hi2
              exact le_trans h5 (Nat.mul_le_mul_right M (by rw [heq_len]))
      have hj_M : polySize (axioms.getD j 0) ≤ M := hax j List.mem_cons_self
      have h0 : (fourierPcLinesAux axioms acc [.axiomStep j]).getD acc.length 0 =
          ([j].map fun k => axioms.getD k 0).sum := by
        simp [fourierPcLinesAux, fourierPcEvalStep]
      have hsz0 : ∀ i, acc.length ≤ i → i < acc.length + ([FourierPCStep.axiomStep j] :
          List (FourierPCStep F n)).length →
          polySize ((fourierPcLinesAux axioms acc [.axiomStep j]).getD i 0) ≤ [j].length * M := by
        intro i hi1 hi2
        have hieq : i = acc.length := by simp at hi2; omega
        subst hieq
        dsimp only [fourierPcLinesAux]
        rw [list_getD_last]
        simp only [fourierPcEvalStep, List.length_singleton, Nat.one_mul]
        exact hj_M
      have hres := hfold rest [j] ([.axiomStep j], acc.length)
        (by simp) (Nat.le_refl _) (by simp) h0 (by simpa using hax) hsz0
      refine ⟨?_, hres.2.1, hres.2.2.1, ?_, hres.2.2.2.1, ?_⟩
      · have h1 := hres.1
        simp only [List.length_cons, List.length_nil] at h1 ⊢
        omega
      · intro k hk
        exact fourierPcLinesAux_getD_lt_local axioms acc _ k hk
      · intro i hi1 hi2
        have h1 := hres.2.2.2.2 i hi1 hi2
        simp only [List.length_cons, List.length_nil] at h1 ⊢
        calc _ ≤ (1 + rest.length) * M := h1
          _ ≤ (rest.length + 1 + 1) * M := Nat.mul_le_mul_right M (by omega)

private def emitMulVarsFrom {F : Type} {n : Nat}
    (base idx : Nat) (vs : List (Fin n)) : List (FourierPCStep F n) × Nat :=
  vs.foldl (fun (st : List (FourierPCStep F n) × Nat) v =>
    let nextIdx := base + st.1.length
    (st.1 ++ [.mulVar st.2 v], nextIdx)) ([], idx)

private theorem emitMulVarsFrom_spec {F : Type} [Field F] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) F)) (idx : Nat) (hidx : idx < acc.length)
    (vs : List (Fin n)) :
    let res := emitMulVarsFrom acc.length idx vs
    let outAcc := fourierPcLinesAux axioms acc res.1
    res.1.length = vs.length ∧
    res.2 < outAcc.length ∧
    (∀ k < acc.length, outAcc.getD k 0 = acc.getD k 0) ∧
    outAcc.getD res.2 0 = (vs.map MvPolynomial.X).prod * acc.getD idx 0 ∧
    (∀ i, acc.length ≤ i → i < outAcc.length →
      polySize (outAcc.getD i 0) ≤ polySize (acc.getD idx 0)) := by
  dsimp only [emitMulVarsFrom]
  have hgen : ∀ (xs pref : List (Fin n)) (st : List (FourierPCStep F n) × Nat),
      st.1.length = pref.length →
      st.2 < acc.length + st.1.length →
      (fourierPcLinesAux axioms acc st.1).getD st.2 0 =
        (pref.map MvPolynomial.X).prod * acc.getD idx 0 →
      polySize ((fourierPcLinesAux axioms acc st.1).getD st.2 0) ≤ polySize (acc.getD idx 0) →
      (∀ i, acc.length ≤ i → i < acc.length + st.1.length →
        polySize ((fourierPcLinesAux axioms acc st.1).getD i 0) ≤ polySize (acc.getD idx 0)) →
      let res := xs.foldl (fun (s : List (FourierPCStep F n) × Nat) v =>
        (s.1 ++ [.mulVar s.2 v], acc.length + s.1.length)) st
      res.1.length = (pref ++ xs).length ∧
      res.2 < (fourierPcLinesAux axioms acc res.1).length ∧
      (∀ k < acc.length, (fourierPcLinesAux axioms acc res.1).getD k 0 = acc.getD k 0) ∧
      (fourierPcLinesAux axioms acc res.1).getD res.2 0 =
        ((pref ++ xs).map MvPolynomial.X).prod * acc.getD idx 0 ∧
      (∀ i, acc.length ≤ i → i < (fourierPcLinesAux axioms acc res.1).length →
        polySize ((fourierPcLinesAux axioms acc res.1).getD i 0) ≤ polySize (acc.getD idx 0)) := by
    intro xs
    induction xs with
    | nil =>
        intro pref st hlen hhi hval _ hsz
        have hl : (fourierPcLinesAux axioms acc st.1).length = acc.length + st.1.length :=
          fourierPcLinesAux_length_local axioms acc st.1
        refine ⟨by simpa using hlen, by dsimp only [List.foldl_nil]; rw [hl]; exact hhi,
          ?_, by simpa using hval, ?_⟩
        · intro k hk; exact fourierPcLinesAux_getD_lt_local axioms acc st.1 k hk
        · simpa [hl] using hsz
    | cons v vs' ih =>
        intro pref st hlen hhi hval hcur_sz hsz
        dsimp only [List.foldl_cons]
        let nextIdx := acc.length + st.1.length
        let s1 := st.1 ++ [.mulVar st.2 v]
        let acc1 := fourierPcLinesAux axioms acc st.1
        have hacc1_len : acc1.length = nextIdx :=
          fourierPcLinesAux_length_local axioms acc st.1
        have hacc2_eq : fourierPcLinesAux axioms acc s1 =
            acc1 ++ [MvPolynomial.X v * acc1.getD st.2 0] := by
          dsimp only [s1, acc1]
          rw [fourierPcLinesAux_append_local]
          rfl
        have hnew_val : (fourierPcLinesAux axioms acc s1).getD nextIdx 0 =
            ((pref ++ [v]).map MvPolynomial.X).prod * acc.getD idx 0 := by
          rw [hacc2_eq, ← hacc1_len, list_getD_last, hval, List.map_append, List.map_singleton,
            List.prod_append, List.prod_singleton]
          ring
        have hnew_sz : polySize ((fourierPcLinesAux axioms acc s1).getD nextIdx 0) ≤
            polySize (acc.getD idx 0) := by
          rw [hacc2_eq, ← hacc1_len, list_getD_last]
          refine le_trans (polySize_mul_le _ _) ?_
          have hxv : polySize (MvPolynomial.X v : MvPolynomial (Fin n) F) ≤ 1 := polySize_X_le v
          calc polySize (MvPolynomial.X v : MvPolynomial (Fin n) F) * polySize (acc1.getD st.2 0)
              ≤ 1 * polySize (acc.getD idx 0) := Nat.mul_le_mul hxv hcur_sz
            _ = polySize (acc.getD idx 0) := Nat.one_mul _
        have hsz1 : ∀ i, acc.length ≤ i → i < acc.length + s1.length →
            polySize ((fourierPcLinesAux axioms acc s1).getD i 0) ≤ polySize (acc.getD idx 0) := by
          intro i hi1 hi2
          have hs1_len : s1.length = st.1.length + 1 := by simp [s1]
          by_cases hlt : i < acc1.length
          · have hget : (fourierPcLinesAux axioms acc s1).getD i 0 = acc1.getD i 0 := by
              rw [hacc2_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                ← List.getD_eq_getElem?_getD]
            rw [hget]
            exact hsz i hi1 (by omega)
          · have hieq : i = nextIdx := by rw [hacc1_len] at hlt; omega
            rw [hieq]
            exact hnew_sz
        have hnext := ih (pref ++ [v]) (s1, nextIdx)
          (by simp [s1, hlen]) (by simp [s1, nextIdx]) hnew_val hnew_sz hsz1
        simpa [List.append_assoc] using hnext
  exact hgen vs [] ([], idx) rfl hidx (by simp [fourierPcLinesAux])
    (by dsimp only [fourierPcLinesAux]; exact Nat.le_refl _)
    (fun _ h1 h2 => False.elim (by simp at h2; omega))

private theorem prod_X_eq_prod_pow_countEq {R : Type} [CommRing R] {n : Nat} (xs : List (Fin n)) :
    (xs.map MvPolynomial.X : List (MvPolynomial (Fin n) R)).prod =
      ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ countEq xs j := by
  induction xs with
  | nil => simp [countEq]
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hfactor : (MvPolynomial.X x : MvPolynomial (Fin n) R) =
          ∏ j : Fin n, if x = j then MvPolynomial.X j else 1 := by
        rw [Finset.prod_eq_single x]
        · simp
        · intro b _ hbx; simp [Ne.symm hbx]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      nth_rw 1 [hfactor]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [countEq]
      by_cases hxj : x = j
      · subst hxj; simp [Nat.add_comm 1, pow_succ']
      · simp [hxj]

private theorem prod_sq_replicate_eq {R : Type} [CommRing R] {n : Nat} (k : Fin n → Nat) :
    (((List.finRange n).flatMap fun j => List.replicate (k j) j).map
        (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ 2)).prod =
      ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ (2 * k j) := by
  have hgen : ∀ (js : List (Fin n)), js.Nodup →
      ((js.flatMap fun j => List.replicate (k j) j).map
          (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ 2)).prod =
        ∏ j ∈ js.toFinset, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ (2 * k j) := by
    intro js hnd
    induction js with
    | nil => simp
    | cons j js ih =>
        obtain ⟨hj_nin, hjs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.map_append, List.prod_append, ih hjs_nd,
          List.toFinset_cons, Finset.prod_insert (by simpa using hj_nin)]
        congr 1
        have hrep : ∀ m : Nat,
            ((List.replicate m j).map
              (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ 2)).prod =
              (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ (2 * m) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
              rw [List.replicate_succ, List.map_cons, List.prod_cons, ihm, Nat.mul_succ, pow_add,
                mul_comm]
        exact hrep (k j)
  have h := hgen (List.finRange n) (List.nodup_finRange n)
  have hto : (List.finRange n).toFinset = Finset.univ := by ext j; simp
  rwa [hto] at h

private theorem countEq_flatMap_replicate_sum {n : Nat} (k : Fin n → Nat) :
    ((List.finRange n).flatMap fun j => List.replicate (k j) j).length =
      ((List.finRange n).map k).sum := by
  induction (List.finRange n) with
  | nil => simp
  | cons j js ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_replicate,
        List.map_cons, List.sum_cons, ih]

private theorem sum_div2_le_of_mul2 {n : Nat} (k : Fin n → Nat) (xs : List (Fin n))
    (hk : ∀ j, 2 * k j = countEq xs j) :
    ((List.finRange n).map k).sum ≤ xs.length := by
  have hlen : ∀ (js : List (Fin n)), js.Nodup → (js.map (fun j => 2 * k j)).sum ≤ xs.length := by
    intro js hnd
    have hsum_count : ∀ ys : List (Fin n), (js.map (countEq ys)).sum ≤ ys.length := by
      intro ys
      induction ys with
      | nil => simp [countEq]
      | cons y ys' ihy =>
          have hstep : (js.map (countEq (y :: ys'))).sum ≤
              (js.map fun j => if y = j then 1 else 0).sum + (js.map (countEq ys')).sum := by
            clear ihy
            have heq : ∀ l : List (Fin n),
                (l.map (countEq (y :: ys'))).sum =
                  (l.map fun j => if y = j then 1 else 0).sum + (l.map (countEq ys')).sum := by
              intro l
              induction l with
              | nil => simp
              | cons z zs ihl =>
                  rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                    List.map_cons, List.sum_cons, ihl]
                  dsimp only [countEq]
                  omega
            exact Nat.le_of_eq (heq js)
          have hones : (js.map fun j => if y = j then 1 else 0).sum ≤ 1 := by
            clear hstep ihy
            induction js with
            | nil => simp
            | cons z zs ihz =>
                obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hnd
                simp only [List.map_cons, List.sum_cons]
                by_cases hyz : y = z
                · subst hyz
                  have hz0 : (zs.map fun j => if y = j then 1 else 0).sum = 0 := by
                    rw [List.sum_eq_zero]
                    intro v hv
                    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
                    have hne : y ≠ w := fun h => hz_nin (h ▸ hw)
                    simp [hne]
                  simp [hz0]
                · have hih := ihz hzs_nd
                  simp [hyz, hih]
          simp only [List.length_cons]
          omega
    have hcongr : js.map (fun j => 2 * k j) = js.map (countEq xs) :=
      List.map_congr_left fun j _ => hk j
    rw [hcongr]
    exact hsum_count xs
  have h2le := hlen (List.finRange n) (List.nodup_finRange n)
  have hmul : (List.finRange n).map (fun j => 2 * k j) =
      ((List.finRange n).map k).map (2 * ·) := by rw [List.map_map]; rfl
  have hsum_mul : (((List.finRange n).map k).map (2 * ·)).sum =
      2 * ((List.finRange n).map k).sum := by
    induction ((List.finRange n).map k) with
    | nil => simp
    | cons a as ih => simp [Nat.mul_add, ih]
  rw [hmul, hsum_mul] at h2le
  omega

private theorem mod2_countEq_flatMap {m n : Nat} (M : F2Matrix m n) (u : Fin m → Bool)
    (j : Fin n) :
    ((countEq ((List.finRange m).flatMap fun i => if u i then rowSupport M i else []) j) % 2 == 1) =
      f2Dot u (fun i => M i j) := by
  have hgen : ∀ (is : List (Fin m)),
      ((countEq (is.flatMap fun i => if u i then rowSupport M i else []) j) % 2 == 1) =
        is.foldl (fun acc i => xor acc (u i && M i j)) false := by
    intro is
    have hfold_init : ∀ (l : List (Fin m)) (init : Bool),
        l.foldl (fun acc i => xor acc (u i && M i j)) init =
          xor init (l.foldl (fun acc i => xor acc (u i && M i j)) false) := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ih =>
          intro init
          simp only [List.foldl_cons, Bool.false_xor]
          rw [ih (xor init _), ih (u i && M i j), Bool.xor_assoc]
    induction is with
    | nil => rfl
    | cons i rest ih =>
        rw [List.flatMap_cons, List.foldl_cons, Bool.false_xor, hfold_init rest (u i && M i j),
          ← ih]
        have hcnt_app : ∀ xs ys : List (Fin n),
            countEq (xs ++ ys) j = countEq xs j + countEq ys j := by
          intro xs ys; induction xs with
          | nil => simp [countEq]
          | cons a as iha => simp [countEq, iha, Nat.add_assoc]
        rw [hcnt_app]
        have hrow : countEq (if u i then rowSupport M i else []) j =
            if u i && M i j then 1 else 0 := by
          cases hu : u i
          · simp [countEq]
          · simp only [rowSupport, ↓reduceIte]
            have hcnt_f : ∀ (ls : List (Fin n)), ls.Nodup →
                countEq (ls.filter fun c => M i c) j =
                  if j ∈ ls ∧ M i j = true then 1 else 0 := by
              intro ls hnd
              induction ls with
              | nil => simp [countEq]
              | cons c cs ihc =>
                  obtain ⟨hc_nin, hcs_nd⟩ := List.nodup_cons.mp hnd
                  rw [List.filter_cons]
                  by_cases hcj : c = j
                  · subst hcj
                    cases hMc : M i c with
                    | false => simp [ihc hcs_nd, hc_nin, hMc]
                    | true => simp [countEq, ihc hcs_nd, hc_nin, hMc]
                  · cases hMc : M i c with
                    | false => simp [ihc hcs_nd, Ne.symm hcj]
                    | true => simp [countEq, hcj, ihc hcs_nd, Ne.symm hcj]
            rw [hcnt_f (List.finRange n) (List.nodup_finRange n)]
            simp [List.mem_finRange]
        rw [hrow]
        rcases Nat.mod_two_eq_zero_or_one
            (countEq (rest.flatMap fun i => if u i then rowSupport M i else []) j) with h0 | h1
        · cases hm : (u i && M i j) <;> simp [Nat.add_mod, h0]
        · cases hm : (u i && M i j) <;> simp [Nat.add_mod, h1]
  exact hgen (List.finRange m)

private noncomputable def emitSquareChain {F : Type} [Field F] {n : Nat}
    (base zeroIdx : Nat) (sqList : List (Fin n)) : List (FourierPCStep F n) × Nat :=
  sqList.foldl (fun (st : List (FourierPCStep F n) × Nat) v =>
    let k := base + st.1.length
    let s1 := FourierPCStep.mulVar st.2 v
    let s2 := FourierPCStep.mulVar k v
    let s3 := FourierPCStep.fourierBoolStep v
    let s4 := FourierPCStep.lincomb (1 : F) (k + 1) (1 : F) (k + 2)
    (st.1 ++ [s1, s2, s3, s4], k + 3)) ([], zeroIdx)

private theorem emitSquareChain_spec {F : Type} [Field F] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) F)) (zeroIdx : Nat)
    (hz_lt : zeroIdx < acc.length) (hz_val : acc.getD zeroIdx 0 = 0)
    (sqList : List (Fin n)) :
    let res := emitSquareChain acc.length zeroIdx sqList
    let outAcc := fourierPcLinesAux axioms acc res.1
    res.1.length = 4 * sqList.length ∧
    res.2 < outAcc.length ∧
    (∀ k < acc.length, outAcc.getD k 0 = acc.getD k 0) ∧
    outAcc.getD res.2 0 =
      (sqList.map fun v => (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ 2).prod - 1 ∧
    (∀ i, acc.length ≤ i → i < outAcc.length → polySize (outAcc.getD i 0) ≤ 2) := by
  dsimp only [emitSquareChain]
  have hgen : ∀ (xs pref : List (Fin n)) (st : List (FourierPCStep F n) × Nat),
      st.1.length = 4 * pref.length →
      st.2 < acc.length + st.1.length →
      (fourierPcLinesAux axioms acc st.1).getD st.2 0 =
        (pref.map fun v => (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ 2).prod - 1 →
      polySize ((fourierPcLinesAux axioms acc st.1).getD st.2 0) ≤ 2 →
      (∀ i, acc.length ≤ i → i < acc.length + st.1.length →
        polySize ((fourierPcLinesAux axioms acc st.1).getD i 0) ≤ 2) →
      let res := xs.foldl (fun (s : List (FourierPCStep F n) × Nat) v =>
        let k := acc.length + s.1.length
        (s.1 ++ [.mulVar s.2 v, .mulVar k v, .fourierBoolStep v,
          .lincomb (1 : F) (k + 1) (1 : F) (k + 2)], k + 3)) st
      res.1.length = 4 * (pref ++ xs).length ∧
      res.2 < (fourierPcLinesAux axioms acc res.1).length ∧
      (∀ k < acc.length, (fourierPcLinesAux axioms acc res.1).getD k 0 = acc.getD k 0) ∧
      (fourierPcLinesAux axioms acc res.1).getD res.2 0 =
        ((pref ++ xs).map fun v => (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ 2).prod - 1 ∧
      (∀ i, acc.length ≤ i → i < (fourierPcLinesAux axioms acc res.1).length →
        polySize ((fourierPcLinesAux axioms acc res.1).getD i 0) ≤ 2) := by
    intro xs
    induction xs with
    | nil =>
        intro pref st hlen hhi hval _ hsz
        have hl : (fourierPcLinesAux axioms acc st.1).length = acc.length + st.1.length :=
          fourierPcLinesAux_length_local axioms acc st.1
        refine ⟨by simpa using hlen, by dsimp only [List.foldl_nil]; rw [hl]; exact hhi,
          ?_, by simpa using hval, ?_⟩
        · intro k hk; exact fourierPcLinesAux_getD_lt_local axioms acc st.1 k hk
        · simpa [hl] using hsz
    | cons v xs' ih =>
        intro pref st hlen hhi hval hcur_sz hsz
        dsimp only [List.foldl_cons]
        let k : Nat := acc.length + st.1.length
        let s1 : FourierPCStep F n := .mulVar st.2 v
        let s2 : FourierPCStep F n := .mulVar k v
        let s3 : FourierPCStep F n := .fourierBoolStep v
        let s4 : FourierPCStep F n := .lincomb (1 : F) (k + 1) (1 : F) (k + 2)
        let st1 := st.1 ++ [s1, s2, s3, s4]
        let acc1 := fourierPcLinesAux axioms acc st.1
        have hacc1_len : acc1.length = k := fourierPcLinesAux_length_local axioms acc st.1
        let P := (pref.map fun w => (MvPolynomial.X w : MvPolynomial (Fin n) F) ^ 2).prod
        let Y : MvPolynomial (Fin n) F := MvPolynomial.X v
        have hp1 : MvPolynomial.X v * acc1.getD st.2 0 = Y * (P - 1) := by rw [hval]
        have hacc_after : fourierPcLinesAux axioms acc st1 =
            acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1] := by
          dsimp only [st1, acc1]
          rw [fourierPcLinesAux_append_local]
          dsimp only [fourierPcLinesAux]
          have he1 : fourierPcEvalStep axioms acc1 s1 = Y * (P - 1) := by
            simp only [s1, fourierPcEvalStep, hp1]
          rw [he1]
          have he2 : fourierPcEvalStep axioms (acc1 ++ [Y * (P - 1)]) s2 = Y ^ 2 * (P - 1) := by
            dsimp only [s2, fourierPcEvalStep]
            have hget : (acc1 ++ [Y * (P - 1)]).getD k 0 = Y * (P - 1) := by
              rw [← hacc1_len]; exact list_getD_last 0 acc1 _
            rw [hget]; change Y * (Y * (P - 1)) = _; ring
          rw [he2]
          have he3 : fourierPcEvalStep axioms ((acc1 ++ [Y * (P - 1)]) ++ [Y ^ 2 * (P - 1)]) s3 =
              Y ^ 2 - 1 := rfl
          rw [he3]
          have he4 : fourierPcEvalStep axioms
              (((acc1 ++ [Y * (P - 1)]) ++ [Y ^ 2 * (P - 1)]) ++ [Y ^ 2 - 1]) s4 =
              Y ^ 2 * P - 1 := by
            dsimp only [s4, fourierPcEvalStep]
            have hk1 : (((acc1 ++ [Y * (P - 1)]) ++ [Y ^ 2 * (P - 1)]) ++ [Y ^ 2 - 1]).getD
                (k + 1) 0 = Y ^ 2 * (P - 1) := by
              have hlt1 : k + 1 < ((acc1 ++ [Y * (P - 1)]) ++ [Y ^ 2 * (P - 1)]).length := by
                simp [hacc1_len]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
                ← List.getD_eq_getElem?_getD]
              have heq1 : k + 1 = (acc1 ++ [Y * (P - 1)]).length := by simp [hacc1_len]
              rw [heq1, list_getD_last]
            have hk2 : (((acc1 ++ [Y * (P - 1)]) ++ [Y ^ 2 * (P - 1)]) ++ [Y ^ 2 - 1]).getD
                (k + 2) 0 = Y ^ 2 - 1 := by
              have heq2 : k + 2 = ((acc1 ++ [Y * (P - 1)]) ++ [Y ^ 2 * (P - 1)]).length := by
                simp [hacc1_len]
              rw [heq2, list_getD_last]
            rw [hk1, hk2, one_smul, one_smul]
            ring
          rw [he4]
          simp [List.append_assoc]
        have hnew_val : (fourierPcLinesAux axioms acc st1).getD (k + 3) 0 =
            ((pref ++ [v]).map fun w => (MvPolynomial.X w : MvPolynomial (Fin n) F) ^ 2).prod - 1 := by
          rw [hacc_after, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
          have heqa : acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1] =
              (acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1]) ++ [Y ^ 2 * P - 1] := by
            simp [List.append_assoc]
          have hlen3 : k + 3 = (acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1]).length := by
            simp [hacc1_len]
          rw [heqa, hlen3, list_getD_last]
          change Y ^ 2 * P - 1 = P * Y ^ 2 - 1
          ring
        have hsz4 : polySize (Y ^ 2 * P - 1) ≤ 2 := by
          rw [sub_eq_add_neg]
          refine le_trans (polySize_add_le _ _) ?_
          have hP : polySize (Y ^ 2 * P) ≤ 1 := by
            have hPprod : Y ^ 2 * P = ((v :: v :: pref.flatMap fun w => [w, w]).map
                MvPolynomial.X : List (MvPolynomial (Fin n) F)).prod := by
              simp only [List.map_cons, List.prod_cons]
              have hf : ((pref.flatMap fun w => [w, w]).map
                  (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod = P := by
                dsimp only [P]
                clear * -
                induction pref with
                | nil => simp
                | cons w ws ihw =>
                    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.map_append,
                      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ihw, pow_two]
              rw [hf]; ring
            rw [hPprod]; exact polySize_prod_X_le _
          have h1 : polySize (-1 : MvPolynomial (Fin n) F) ≤ 1 := by
            rw [polySize_neg]; simpa only [map_one] using polySize_C_le (R := F) (n := n) 1
          omega
        have hsz_all : ∀ i, acc.length ≤ i → i < acc.length + st1.length →
            polySize ((fourierPcLinesAux axioms acc st1).getD i 0) ≤ 2 := by
          intro i hi1 hi2
          have hst1_len : st1.length = st.1.length + 4 := by simp [st1]
          by_cases hlt : i < k
          · have hget : (fourierPcLinesAux axioms acc st1).getD i 0 = acc1.getD i 0 := by
              rw [hacc_after, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
            rw [hget]
            exact hsz i hi1 (by omega)
          · rw [hacc_after]
            have hieq : i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 := by omega
            have h1_le : polySize (1 : MvPolynomial (Fin n) F) ≤ 1 := by
              simpa only [map_one] using polySize_C_le (R := F) (n := n) 1
            rcases hieq with rfl | rfl | rfl | rfl
            · have hget : (acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1]).getD
                  k 0 = Y * (P - 1) := by
                have hlt0 : k < (acc1 ++ [Y * (P - 1)]).length := by simp [hacc1_len]
                have heqa : acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1] =
                    (acc1 ++ [Y * (P - 1)]) ++ [Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1] := by
                  simp [List.append_assoc]
                rw [heqa, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt0,
                  ← List.getD_eq_getElem?_getD, ← hacc1_len, list_getD_last]
              rw [hget, ← hp1]
              refine le_trans (polySize_mul_le _ _) ?_
              have hxv := polySize_X_le (R := F) v
              calc polySize (MvPolynomial.X v : MvPolynomial (Fin n) F) * polySize (acc1.getD st.2 0)
                  ≤ 1 * 2 := Nat.mul_le_mul hxv hcur_sz
                _ = 2 := Nat.one_mul 2
            · have hget : (acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1]).getD
                  (k + 1) 0 = Y ^ 2 * (P - 1) := by
                have heqa : acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1] =
                    ((acc1 ++ [Y * (P - 1)]) ++ [Y ^ 2 * (P - 1)]) ++ [Y ^ 2 - 1, Y ^ 2 * P - 1] := by
                  simp [List.append_assoc]
                rw [heqa, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by simp [hacc1_len]), ← List.getD_eq_getElem?_getD]
                have heq1 : k + 1 = (acc1 ++ [Y * (P - 1)]).length := by simp [hacc1_len]
                rw [heq1, list_getD_last]
              rw [hget]
              have hmul_eq : Y ^ 2 * (P - 1) = Y ^ 2 * P - Y ^ 2 := by ring
              rw [hmul_eq, sub_eq_add_neg]
              refine le_trans (polySize_add_le _ _) ?_
              have h1 : polySize (Y ^ 2 * P) ≤ 1 := by
                have hY2P : Y ^ 2 * P = ((v :: v :: pref.flatMap fun w => [w, w]).map
                    MvPolynomial.X : List (MvPolynomial (Fin n) F)).prod := by
                  simp only [List.map_cons, List.prod_cons]
                  have hf : ((pref.flatMap fun w => [w, w]).map
                      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)).prod = P := by
                    dsimp only [P]
                    clear * -
                    induction pref with
                    | nil => simp
                    | cons w ws ihw =>
                        simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.map_append,
                          List.prod_append, List.prod_cons, List.prod_nil, mul_one, ihw, pow_two]
                  rw [hf]; ring
                rw [hY2P]; exact polySize_prod_X_le _
              have h2 : polySize (-Y ^ 2) ≤ 1 := by
                rw [polySize_neg]
                simpa [pow_two] using polySize_prod_X_le (R := F) [v, v]
              omega
            · have hget : (acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1]).getD
                  (k + 2) 0 = Y ^ 2 - 1 := by
                have heqa : acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1] =
                    ((acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1)]) ++ [Y ^ 2 - 1]) ++ [Y ^ 2 * P - 1] := by
                  simp [List.append_assoc]
                rw [heqa, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by simp [hacc1_len]), ← List.getD_eq_getElem?_getD]
                have heq2 : k + 2 = (acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1)]).length := by
                  simp [hacc1_len]
                rw [heq2, list_getD_last]
              rw [hget, sub_eq_add_neg]
              refine le_trans (polySize_add_le _ _) ?_
              have hY2 : polySize (Y ^ 2) ≤ 1 := by
                simpa [pow_two] using polySize_prod_X_le (R := F) [v, v]
              have hm1 : polySize (-1 : MvPolynomial (Fin n) F) ≤ 1 := by
                rw [polySize_neg]; exact h1_le
              omega
            · have hget : (acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1]).getD
                  (k + 3) 0 = Y ^ 2 * P - 1 := by
                have heqa : acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1, Y ^ 2 * P - 1] =
                    (acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1]) ++ [Y ^ 2 * P - 1] := by
                  simp [List.append_assoc]
                rw [heqa]
                have heq3 : k + 3 = (acc1 ++ [Y * (P - 1), Y ^ 2 * (P - 1), Y ^ 2 - 1]).length := by
                  simp [hacc1_len]
                rw [heq3, list_getD_last]
              rw [hget]; exact hsz4
        have hcur1 : polySize ((fourierPcLinesAux axioms acc st1).getD (k + 3) 0) ≤ 2 :=
          hsz_all (k + 3) (by dsimp only [k]; omega) (by dsimp only [k, st1]; simp; omega)
        have hnext := ih (pref ++ [v]) (st1, k + 3)
          (by simp [st1, hlen, List.length_append, Nat.mul_add])
          (by dsimp only [k, st1]; simp; omega)
          hnew_val hcur1 hsz_all
        simpa [List.append_assoc] using hnext
  exact hgen sqList [] ([], zeroIdx) rfl hz_lt (by simpa [fourierPcLinesAux] using hz_val)
    (by dsimp only [fourierPcLinesAux]; rw [hz_val]; simp [polySize])
    (fun _ h1 h2 => False.elim (by simp at h2; omega))

/-- **Constructive `O(n)` `FourierPC` Refutation of `expanderMod2CNF n`
(`expanderMod2CNF_fourierPC_linear_ub`):**
Over every field `F` with `(2 : F) ≠ 0`, there is a constant `C ≥ 1` such that for every
`n : Nat`, `expanderMod2CNF n` admits a `FourierPCProof F` of total monomial size at most
`C * (n + 1)`. -/
theorem expanderMod2CNF_fourierPC_linear_ub (F : Type) [Field F] [NeZero (2 : F)] :
    ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat,
      ∃ π : FourierPCProof F ((expanderMod2CNF n).map (fourierClausePoly F)),
        π.size ≤ C * (n + 1) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  refine ⟨70000000, by decide, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hax0 : (expanderMod2CNF 0).map (fourierClausePoly F) = [1] := by
      simp [expanderMod2CNF, fourierClausePoly]
    refine ⟨⟨[.axiomStep 0], ?_⟩, ?_⟩
    · rw [hax0]; simp [fourierPcLines, fourierPcLinesAux, fourierPcEvalStep]
    · simp only [FourierPCProof.size, hax0, fourierPcLines, fourierPcLinesAux,
        fourierPcEvalStep, List.getD_cons_zero, List.nil_append, List.map_singleton,
        List.sum_singleton]
      have h1 : polySize (1 : MvPolynomial (Fin 0) F) ≤ 1 := by
        simpa only [map_one] using polySize_C_le (R := F) (n := 0) 1
      omega
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let M := explicitExpanderMat n
    let b := expanderMod2RHS n
    let u := expanderMod2Dual n
    have hcnf : expanderMod2CNF n = f2LinearSystemCNF M b := by
      simp [expanderMod2CNF, hn0, M, b]
    let cnf := f2LinearSystemCNF M b
    let ax := cnf.map (fourierClausePoly F)
    have hrowLen : ∀ i : Fin (2 * n), (rowSupport M i).length ≤ 8 := by
      intro i
      by_cases hn8 : 8 ≤ n
      · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
      · have hle : (rowSupport M i).length ≤ n := by
          dsimp only [rowSupport, M]
          exact Nat.le_trans (List.length_filter_le _ _) (by simp)
        omega
    have hax_bound : ∀ c ∈ cnf, polySize (fourierClausePoly F c) ≤ 256 := by
      intro c hc
      dsimp only [cnf, f2LinearSystemCNF] at hc
      obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
      have hnd : (rowSupport M i).Nodup := (List.nodup_finRange n).filter _
      have hlen := (parityClausesAux_nodup hnd (b i) hci).2.2
      refine le_trans (polySize_fourierClausePoly_le F c) ?_
      rw [hlen]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (hrowLen i)) (by decide)
    let step0 : List (FourierPCStep F n) := [.lincomb 0 0 0 0]
    let rowIdxs : Fin (2 * n) → List Nat := fun i =>
      (parityClausesAux (rowSupport M i) (b i)).map
        (fun c => cnf.findIdx (fun d => decide (d = c)))
    have hrowIdxs_len : ∀ i, (rowIdxs i).length ≤ 256 := fun i => by
      dsimp only [rowIdxs]
      rw [List.length_map]
      exact Nat.le_trans (parityClausesAux_length_le_pow (rowSupport M i) (b i))
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (hrowLen i)) (by decide))
    have hrowIdxs_map : ∀ i,
        ((rowIdxs i).map fun j => ax.getD j 0) =
          (parityClausesAux (rowSupport M i) (b i)).map (fourierClausePoly F) := by
      intro i
      dsimp only [rowIdxs]
      rw [List.map_map]
      apply List.map_congr_left
      intro c hc
      have hc_cnf : c ∈ cnf := by
        dsimp only [cnf, f2LinearSystemCNF]
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩
      have hex : ∃ d ∈ cnf, decide (d = c) = true := ⟨c, hc_cnf, decide_eq_true rfl⟩
      have hlt := List.findIdx_lt_length_of_exists hex
      have hget : cnf[cnf.findIdx (fun d => decide (d = c))] = c :=
        of_decide_eq_true (List.findIdx_getElem (xs := cnf) (p := fun d => decide (d = c)))
      dsimp only [Function.comp, ax]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
        Option.map_some, Option.getD_some, hget]
    have hrowIdxs_sz : ∀ i, ∀ j ∈ rowIdxs i, polySize (ax.getD j 0) ≤ 256 := by
      intro i j hj
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
      have hc_cnf : c ∈ cnf := by
        dsimp only [cnf, f2LinearSystemCNF]
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩
      have hex : ∃ d ∈ cnf, decide (d = c) = true := ⟨c, hc_cnf, decide_eq_true rfl⟩
      have hlt := List.findIdx_lt_length_of_exists hex
      have hget : cnf[cnf.findIdx (fun d => decide (d = c))] = c :=
        of_decide_eq_true (List.findIdx_getElem (xs := cnf) (p := fun d => decide (d = c)))
      have hax_eq : ax.getD (cnf.findIdx (fun d => decide (d = c))) 0 = fourierClausePoly F c := by
        dsimp only [ax]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
          Option.map_some, Option.getD_some, hget]
      rw [hax_eq]
      exact hax_bound c hc_cnf
    let rowStepFn (st : List (FourierPCStep F n) × Nat × List (Fin n) × Bool)
        (i : Fin (2 * n)) : List (FourierPCStep F n) × Nat × List (Fin n) × Bool :=
      if u i then
        let accCurLen := st.1.length
        let sumRes := emitAxiomSum (F := F) (n := n) accCurLen (rowIdxs i)
        let scaleStep := FourierPCStep.lincomb (-(2 : F) * signBool F (b i)) sumRes.2 0 0
        let scaleIdx := accCurLen + sumRes.1.length
        let withScaleLen := scaleIdx + 1
        let mulRes := emitMulVarsFrom (F := F) (n := n) withScaleLen st.2.1 (rowSupport M i)
        let combStep := FourierPCStep.lincomb (1 : F) mulRes.2 (signBool F st.2.2.2) scaleIdx
        let combIdx := withScaleLen + mulRes.1.length
        (st.1 ++ sumRes.1 ++ [scaleStep] ++ mulRes.1 ++ [combStep],
          combIdx, st.2.2.1 ++ rowSupport M i, xor st.2.2.2 (b i))
      else
        st
    have hrowFold : ∀ (is pref : List (Fin (2 * n)))
        (st : List (FourierPCStep F n) × Nat × List (Fin n) × Bool),
        (fourierPcLines ax st.1).length = st.1.length →
        st.2.1 < (fourierPcLines ax st.1).length →
        0 < (fourierPcLines ax st.1).length →
        (fourierPcLines ax st.1).getD 0 0 = 0 →
        st.2.2.1 = pref.flatMap (fun i => if u i then rowSupport M i else []) →
        st.2.2.2 = pref.foldl (fun a i => xor a (u i && b i)) false →
        (fourierPcLines ax st.1).getD st.2.1 0 =
          (st.2.2.1.map MvPolynomial.X).prod - MvPolynomial.C (signBool F st.2.2.2) →
        ((fourierPcLines ax st.1).map polySize).sum ≤ 34000000 * pref.length →
        (fourierPcLines ax (is.foldl rowStepFn st).1).length = (is.foldl rowStepFn st).1.length ∧
        (is.foldl rowStepFn st).2.1 < (fourierPcLines ax (is.foldl rowStepFn st).1).length ∧
        0 < (fourierPcLines ax (is.foldl rowStepFn st).1).length ∧
        (fourierPcLines ax (is.foldl rowStepFn st).1).getD 0 0 = 0 ∧
        (is.foldl rowStepFn st).2.2.1 =
          (pref ++ is).flatMap (fun i => if u i then rowSupport M i else []) ∧
        (is.foldl rowStepFn st).2.2.2 =
          (pref ++ is).foldl (fun a i => xor a (u i && b i)) false ∧
        (fourierPcLines ax (is.foldl rowStepFn st).1).getD (is.foldl rowStepFn st).2.1 0 =
          (((is.foldl rowStepFn st).2.2.1).map MvPolynomial.X).prod -
            MvPolynomial.C (signBool F (is.foldl rowStepFn st).2.2.2) ∧
        ((fourierPcLines ax (is.foldl rowStepFn st).1).map polySize).sum ≤
          34000000 * (pref ++ is).length := by
      intro is
      induction is with
      | nil =>
          intro pref st hlen hlt hpos hz0 hvars hrhs hval hsz
          simpa using ⟨hlen, hlt, hpos, hz0, hvars, hrhs, hval, hsz⟩
      | cons i rest ih =>
          intro pref st hlen hlt hpos hz0 hvars hrhs hval hsz
          dsimp only [List.foldl_cons]
          have hpref_len : (pref ++ [i]).length = pref.length + 1 := by simp
          cases hui : u i with
          | false =>
              have hstep_eq : rowStepFn st i = st := by simp [rowStepFn, hui]
              rw [hstep_eq]
              have hvars' : st.2.2.1 = (pref ++ [i]).flatMap (fun k => if u k then rowSupport M k else []) := by
                rw [hvars, List.flatMap_append, List.flatMap_singleton]; simp [hui]
              have hrhs' : st.2.2.2 = (pref ++ [i]).foldl (fun a k => xor a (u k && b k)) false := by
                rw [hrhs, List.foldl_append]; simp [hui]
              have hsz' : ((fourierPcLines ax st.1).map polySize).sum ≤ 34000000 * (pref ++ [i]).length := by
                rw [hpref_len, Nat.mul_add]; omega
              have hnext := ih (pref ++ [i]) st hlen hlt hpos hz0 hvars' hrhs' hval hsz'
              simpa [List.append_assoc] using hnext
          | true =>
              have hstep_eq : rowStepFn st i =
                  (let sumRes := emitAxiomSum (F := F) (n := n) st.1.length (rowIdxs i)
                   let scaleStep := FourierPCStep.lincomb (-(2 : F) * signBool F (b i)) sumRes.2 0 0
                   let scaleIdx := st.1.length + sumRes.1.length
                   let withScaleLen := scaleIdx + 1
                   let mulRes := emitMulVarsFrom (F := F) (n := n) withScaleLen st.2.1 (rowSupport M i)
                   let combStep := FourierPCStep.lincomb (1 : F) mulRes.2 (signBool F st.2.2.2) scaleIdx
                   let combIdx := withScaleLen + mulRes.1.length
                   (st.1 ++ sumRes.1 ++ [scaleStep] ++ mulRes.1 ++ [combStep],
                    combIdx, st.2.2.1 ++ rowSupport M i, xor st.2.2.2 (b i))) := by
                simp [rowStepFn, hui]
              rw [hstep_eq]
              let accS := fourierPcLines ax st.1
              have haccS_len : accS.length = st.1.length := hlen
              let sumRes := emitAxiomSum (F := F) (n := n) st.1.length (rowIdxs i)
              let hsum := emitAxiomSum_spec ax accS (rowIdxs i) 256 (hrowIdxs_sz i)
              rw [haccS_len] at hsum
              obtain ⟨hsum_len, hsum_idx_lo, hsum_idx_hi, hsum_pres, hsum_val, hsum_sz⟩ := hsum
              let accSum := fourierPcLinesAux ax accS sumRes.1
              have haccSum_len : accSum.length = st.1.length + sumRes.1.length := by
                dsimp only [accSum]; rw [fourierPcLinesAux_length_local, haccS_len]
              have hsum_val' : accSum.getD sumRes.2 0 =
                  (2⁻¹ : F) • (1 - signBool F (b i) • ((rowSupport M i).map MvPolynomial.X).prod) := by
                rw [hsum_val, hrowIdxs_map, parityClausesAux_fourier_sum F h2]
              let scaleStep : FourierPCStep F n :=
                .lincomb (-(2 : F) * signBool F (b i)) sumRes.2 0 0
              let scaleIdx := st.1.length + sumRes.1.length
              let accScale := fourierPcLinesAux ax accSum [scaleStep]
              let rowPoly : MvPolynomial (Fin n) F :=
                ((rowSupport M i).map MvPolynomial.X).prod - MvPolynomial.C (signBool F (b i))
              have hscale_val : fourierPcEvalStep ax accSum scaleStep = rowPoly := by
                dsimp only [scaleStep, fourierPcEvalStep]
                rw [zero_smul, add_zero, hsum_val']
                dsimp only [rowPoly]
                have hs2 : signBool F (b i) * signBool F (b i) = 1 := by
                  cases b i <;> simp [signBool]
                have h2mul : (2 : F) * (2⁻¹ : F) = 1 := mul_inv_cancel₀ h2
                rw [smul_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
                have hcoeff : (-(2 : F) * signBool F (b i) * (2⁻¹ : F) : F) = -signBool F (b i) := by
                  calc -(2 : F) * signBool F (b i) * 2⁻¹
                      = -(signBool F (b i) * (2 * 2⁻¹)) := by ring
                    _ = -signBool F (b i) := by rw [h2mul, mul_one]
                rw [hcoeff]
                have hc : MvPolynomial.C (-signBool F (b i)) *
                    (1 - MvPolynomial.C (signBool F (b i)) *
                      ((rowSupport M i).map MvPolynomial.X).prod) =
                    ((rowSupport M i).map MvPolynomial.X).prod -
                      MvPolynomial.C (signBool F (b i)) := by
                  have hcsq : MvPolynomial.C (signBool F (b i)) * MvPolynomial.C (signBool F (b i)) =
                      (1 : MvPolynomial (Fin n) F) := by
                    rw [← map_mul, hs2, map_one]
                  calc MvPolynomial.C (-signBool F (b i)) *
                        (1 - MvPolynomial.C (signBool F (b i)) *
                          ((rowSupport M i).map MvPolynomial.X).prod)
                      = (MvPolynomial.C (signBool F (b i)) * MvPolynomial.C (signBool F (b i))) *
                          ((rowSupport M i).map MvPolynomial.X).prod -
                          MvPolynomial.C (signBool F (b i)) := by rw [map_neg]; ring
                    _ = _ := by rw [hcsq, one_mul]
                exact hc
              have haccScale_eq : accScale = accSum ++ [rowPoly] := by
                dsimp only [accScale, fourierPcLinesAux]; rw [hscale_val]
              have haccScale_len : accScale.length = scaleIdx + 1 := by
                rw [haccScale_eq, List.length_append, List.length_singleton, haccSum_len]
              have hst_lt_scale : st.2.1 < accScale.length := by
                rw [haccScale_eq, List.length_append, List.length_singleton]
                rw [haccSum_len]; omega
              have hst_val_scale : accScale.getD st.2.1 0 = accS.getD st.2.1 0 := by
                rw [haccScale_eq, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [haccSum_len]; omega),
                  ← List.getD_eq_getElem?_getD, hsum_pres _ (by omega)]
              have hscale_get : accScale.getD scaleIdx 0 = rowPoly := by
                rw [haccScale_eq]
                dsimp only [scaleIdx]
                rw [← haccSum_len]
                exact list_getD_last 0 accSum rowPoly
              let mulRes := emitMulVarsFrom (F := F) (n := n) (scaleIdx + 1) st.2.1 (rowSupport M i)
              have hmul := emitMulVarsFrom_spec ax accScale st.2.1 hst_lt_scale (rowSupport M i)
              rw [haccScale_len] at hmul
              obtain ⟨hmul_len, hmul_lt, hmul_pres, hmul_val, hmul_sz⟩ := hmul
              let accMul := fourierPcLinesAux ax accScale mulRes.1
              have haccMul_len : accMul.length = scaleIdx + 1 + mulRes.1.length := by
                dsimp only [accMul]; rw [fourierPcLinesAux_length_local, haccScale_len]
              have hmul_val' : accMul.getD mulRes.2 0 =
                  ((rowSupport M i).map MvPolynomial.X).prod *
                    ((st.2.2.1.map MvPolynomial.X).prod - MvPolynomial.C (signBool F st.2.2.2)) := by
                rw [hmul_val, hst_val_scale, hval]
              have hscale_in_mul : accMul.getD scaleIdx 0 = rowPoly := by
                rw [hmul_pres scaleIdx (by dsimp only [scaleIdx]; omega), hscale_get]
              let combStep : FourierPCStep F n :=
                .lincomb (1 : F) mulRes.2 (signBool F st.2.2.2) scaleIdx
              let combIdx := scaleIdx + 1 + mulRes.1.length
              let accComb := fourierPcLinesAux ax accMul [combStep]
              have hcomb_val : fourierPcEvalStep ax accMul combStep =
                  ((st.2.2.1 ++ rowSupport M i).map MvPolynomial.X).prod -
                    MvPolynomial.C (signBool F (xor st.2.2.2 (b i))) := by
                dsimp only [combStep, fourierPcEvalStep]
                rw [hmul_val', hscale_in_mul]
                dsimp only [rowPoly]
                rw [one_smul, List.map_append, List.prod_append,
                  signBool_xor, map_mul, MvPolynomial.smul_eq_C_mul]
                ring
              have haccComb_eq : accComb = accMul ++ [((st.2.2.1 ++ rowSupport M i).map
                  MvPolynomial.X).prod - MvPolynomial.C (signBool F (xor st.2.2.2 (b i)))] := by
                dsimp only [accComb, fourierPcLinesAux]; rw [hcomb_val]
              let newSteps := st.1 ++ sumRes.1 ++ [scaleStep] ++ mulRes.1 ++ [combStep]
              have haccNew_eq : fourierPcLines ax newSteps = accComb := by
                dsimp only [newSteps, fourierPcLines, accComb, accMul, accScale, accSum, accS]
                simp only [List.append_assoc]
                rw [fourierPcLinesAux_append_local, fourierPcLinesAux_append_local,
                  fourierPcLinesAux_append_local, fourierPcLinesAux_append_local]
              have hcomb_sz_step :
                  polySize (((st.2.2.1 ++ rowSupport M i).map MvPolynomial.X).prod -
                    MvPolynomial.C (signBool F (xor st.2.2.2 (b i)))) ≤ 2 := by
                rw [sub_eq_add_neg]
                refine le_trans (polySize_add_le _ _) ?_
                have h1 := polySize_prod_X_le (R := F) (st.2.2.1 ++ rowSupport M i)
                have h2 : polySize (-(MvPolynomial.C (signBool F (xor st.2.2.2 (b i))) :
                    MvPolynomial (Fin n) F)) ≤ 1 := by
                  rw [polySize_neg]; exact polySize_C_le _
                omega
              have hrow_poly_sz : polySize rowPoly ≤ 2 := by
                dsimp only [rowPoly]; rw [sub_eq_add_neg]
                refine le_trans (polySize_add_le _ _) ?_
                have h1 := polySize_prod_X_le (R := F) (rowSupport M i)
                have h2 : polySize (-(MvPolynomial.C (signBool F (b i)) :
                    MvPolynomial (Fin n) F)) ≤ 1 := by
                  rw [polySize_neg]; exact polySize_C_le _
                omega
              have hsum_step_bound : (accSum.map polySize).sum ≤
                  (accS.map polySize).sum + 513 * 65792 := by
                have hsum_sz' : ∀ k, accS.length ≤ k →
                    k < (fourierPcLinesAux ax accS sumRes.1).length →
                    polySize ((fourierPcLinesAux ax accS sumRes.1).getD k 0) ≤
                      ((rowIdxs i).length + 1) * 256 := by
                  intro k hk1 hk2
                  exact hsum_sz k (by rw [← haccS_len]; exact hk1) hk2
                have hbd := fourierPcLinesAux_sum_le ax sumRes.1 accS (((rowIdxs i).length + 1) * 256)
                  hsum_sz'
                have hlen_le : sumRes.1.length ≤ 513 := by
                  have := hrowIdxs_len i
                  dsimp only [sumRes] at hsum_len ⊢
                  omega
                have hB_le : ((rowIdxs i).length + 1) * 256 ≤ 65792 := by
                  have := hrowIdxs_len i
                  calc ((rowIdxs i).length + 1) * 256 ≤ (256 + 1) * 256 :=
                        Nat.mul_le_mul_right 256 (by omega)
                    _ = 65792 := by decide
                have hprod_le : sumRes.1.length * (((rowIdxs i).length + 1) * 256) ≤ 513 * 65792 :=
                  Nat.mul_le_mul hlen_le hB_le
                exact le_trans hbd (Nat.add_le_add_left hprod_le _)
              have hscale_sum_bound : (accScale.map polySize).sum ≤
                  (accSum.map polySize).sum + 2 := by
                rw [haccScale_eq, List.map_append, List.sum_append]
                simp only [List.map_singleton, List.sum_singleton]
                exact Nat.add_le_add_left hrow_poly_sz _
              have haccS_cur_sz : polySize (accScale.getD st.2.1 0) ≤ 2 := by
                rw [hst_val_scale, hval, sub_eq_add_neg]
                refine le_trans (polySize_add_le _ _) ?_
                have h1 := polySize_prod_X_le (R := F) st.2.2.1
                have h2 : polySize (-(MvPolynomial.C (signBool F st.2.2.2) :
                    MvPolynomial (Fin n) F)) ≤ 1 := by
                  rw [polySize_neg]; exact polySize_C_le _
                omega
              have hmul_sum_bound : (accMul.map polySize).sum ≤
                  (accScale.map polySize).sum + 16 := by
                have hbd := fourierPcLinesAux_sum_le ax mulRes.1 accScale 2 (fun k hk1 hk2 =>
                  le_trans (hmul_sz k (by rw [← haccScale_len]; exact hk1) hk2) haccS_cur_sz)
                have hml : mulRes.1.length * 2 ≤ 16 := by
                  rw [hmul_len]
                  exact Nat.mul_le_mul_right 2 (hrowLen i)
                exact le_trans hbd (Nat.add_le_add_left hml _)
              have hcomb_sum_bound : (accComb.map polySize).sum ≤
                  (accMul.map polySize).sum + 2 := by
                rw [haccComb_eq, List.map_append, List.sum_append]
                simp only [List.map_singleton, List.sum_singleton]
                exact Nat.add_le_add_left hcomb_sz_step _
              have haccComb_len : accComb.length = newSteps.length := by
                rw [haccComb_eq, List.length_append, List.length_singleton, haccMul_len]
                dsimp only [newSteps, scaleIdx, combIdx]
                simp only [List.length_append, List.length_cons, List.length_nil]
              have haccComb_pos : 0 < accComb.length := by
                rw [haccComb_eq, List.length_append, List.length_singleton]; omega
              have hz0' : accComb.getD 0 0 = 0 := by
                rw [haccComb_eq, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [haccMul_len]; omega),
                  ← List.getD_eq_getElem?_getD]
                rw [hmul_pres 0 (by omega)]
                rw [haccScale_eq, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [haccSum_len]; omega),
                  ← List.getD_eq_getElem?_getD, hsum_pres 0 (by rw [← haccS_len]; exact hpos), hz0]
              have hcomb_idx_lt : combIdx < accComb.length := by
                rw [haccComb_eq, List.length_append, List.length_singleton, haccMul_len]
                dsimp only [combIdx]; omega
              have hcomb_get : accComb.getD combIdx 0 =
                  ((st.2.2.1 ++ rowSupport M i).map MvPolynomial.X).prod -
                    MvPolynomial.C (signBool F (xor st.2.2.2 (b i))) := by
                rw [haccComb_eq]
                have heq_len : combIdx = accMul.length := by rw [haccMul_len]
                rw [heq_len, list_getD_last]
              have hvars' : st.2.2.1 ++ rowSupport M i =
                  (pref ++ [i]).flatMap (fun k => if u k then rowSupport M k else []) := by
                rw [hvars, List.flatMap_append, List.flatMap_singleton]; simp [hui]
              have hrhs' : xor st.2.2.2 (b i) =
                  (pref ++ [i]).foldl (fun a k => xor a (u k && b k)) false := by
                rw [hrhs, List.foldl_append]; simp [hui]
              have hsz' : (accComb.map polySize).sum ≤ 34000000 * (pref ++ [i]).length := by
                change (accS.map polySize).sum ≤ 34000000 * pref.length at hsz
                rw [hpref_len, Nat.mul_add, Nat.mul_one]
                omega
              have hnext := ih (pref ++ [i])
                (newSteps, combIdx, st.2.2.1 ++ rowSupport M i, xor st.2.2.2 (b i))
                (by rw [haccNew_eq]; exact haccComb_len)
                (by rw [haccNew_eq]; exact hcomb_idx_lt)
                (by rw [haccNew_eq]; exact haccComb_pos)
                (by rw [haccNew_eq]; exact hz0')
                hvars' hrhs'
                (by rw [haccNew_eq]; exact hcomb_get)
                (by rw [haccNew_eq]; exact hsz')
              have happ : (pref ++ [i]) ++ rest = pref ++ i :: rest := by simp
              rw [happ] at hnext
              exact hnext
    let st0 : List (FourierPCStep F n) × Nat × List (Fin n) × Bool := (step0, 0, [], false)
    have hacc0_eq : fourierPcLines ax st0.1 = [0] := by
      simp [st0, step0, fourierPcLines, fourierPcLinesAux, fourierPcEvalStep]
    have hfold := hrowFold (List.finRange (2 * n)) [] st0
      (by simp [hacc0_eq, st0, step0])
      (by simp [hacc0_eq, st0])
      (by simp [hacc0_eq])
      (by simp [hacc0_eq])
      rfl rfl
      (by simp [st0, hacc0_eq, signBool])
      (by simp [st0, hacc0_eq, polySize])
    simp only [List.nil_append] at hfold
    let resR := (List.finRange (2 * n)).foldl rowStepFn st0
    let accR := fourierPcLines ax resR.1
    obtain ⟨haccR_len, hprod_lt, haccR_pos, hz0_R, hallVars_eq, htotRhs_eq, hprod_val, haccR_sum⟩ :=
      hfold
    have hspec := expanderMod2Dual_spec hn1
    have htotRhs_true : resR.2.2.2 = true := by
      rw [htotRhs_eq]; exact hspec.2
    have hprod_val' : accR.getD resR.2.1 0 = (resR.2.2.1.map MvPolynomial.X).prod + 1 := by
      change (fourierPcLines ax resR.1).getD resR.2.1 0 = _
      rw [hprod_val, htotRhs_true]
      simp [signBool, sub_neg_eq_add]
      rfl
    have hallVars_len : resR.2.2.1.length ≤ 16 * n := by
      rw [hallVars_eq]
      have hfm : ∀ (is : List (Fin (2 * n))),
          (is.flatMap fun i => if u i then rowSupport M i else []).length ≤ 8 * is.length := by
        intro is
        induction is with
        | nil => simp
        | cons i rest ihis =>
            rw [List.flatMap_cons, List.length_append, List.length_cons]
            have hcur_le : (if u i then rowSupport M i else []).length ≤ 8 := by
              split_ifs
              · exact hrowLen i
              · simp
            omega
      have htot := hfm (List.finRange (2 * n))
      rw [List.length_finRange] at htot
      omega
    have heven : ∀ j : Fin n, countEq resR.2.2.1 j % 2 = 0 := by
      intro j
      have hm := mod2_countEq_flatMap M u j
      change _ = _ at hm
      dsimp only [resR]
      rw [← hallVars_eq] at hm
      have hz := hspec.1 j
      dsimp only [u, M] at hm hz
      rw [hz] at hm
      rcases Nat.mod_two_eq_zero_or_one (countEq resR.2.2.1 j) with h0 | h1
      · exact h0
      · dsimp only [resR] at h1; rw [h1] at hm; simp at hm
    let k : Fin n → Nat := fun j => countEq resR.2.2.1 j / 2
    have hk2 : ∀ j, 2 * k j = countEq resR.2.2.1 j := fun j => by
      dsimp only [k]; have := heven j; omega
    let sqList : List (Fin n) := (List.finRange n).flatMap fun j => List.replicate (k j) j
    have hsqList_len : sqList.length ≤ 16 * n := by
      dsimp only [sqList]
      rw [countEq_flatMap_replicate_sum]
      exact le_trans (sum_div2_le_of_mul2 k resR.2.2.1 hk2) hallVars_len
    have hsq_eq_prod :
        (sqList.map fun v => (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ 2).prod =
          (resR.2.2.1.map MvPolynomial.X).prod := by
      dsimp only [sqList]
      rw [prod_sq_replicate_eq, prod_X_eq_prod_pow_countEq]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hk2 j]
    let sqRes := emitSquareChain (F := F) (n := n) accR.length 0 sqList
    have hsq := emitSquareChain_spec ax accR 0 haccR_pos hz0_R sqList
    obtain ⟨hsq_len, hsq_lt, hsq_pres, hsq_val, hsq_sz⟩ := hsq
    let accSq := fourierPcLinesAux ax accR sqRes.1
    have hsq_val' : accSq.getD sqRes.2 0 = (resR.2.2.1.map MvPolynomial.X).prod - 1 := by
      rw [hsq_val, hsq_eq_prod]
    have hprod_in_sq : accSq.getD resR.2.1 0 = (resR.2.2.1.map MvPolynomial.X).prod + 1 := by
      rw [hsq_pres resR.2.1 hprod_lt, hprod_val']
    let finStep : FourierPCStep F n := .lincomb (2⁻¹ : F) resR.2.1 (-(2⁻¹ : F)) sqRes.2
    let finalSteps := resR.1 ++ sqRes.1 ++ [finStep]
    have hfin_eval : fourierPcEvalStep ax accSq finStep = 1 := by
      dsimp only [finStep, fourierPcEvalStep]
      rw [hprod_in_sq, hsq_val']
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      have h11 : (MvPolynomial.C (2⁻¹ : F) * 2 : MvPolynomial (Fin n) F) = 1 := by
        have hc2 : (MvPolynomial.C (2 : F) : MvPolynomial (Fin n) F) = 2 :=
          map_ofNat MvPolynomial.C 2
        rw [← hc2, ← map_mul, inv_mul_cancel₀ h2, map_one]
      calc MvPolynomial.C (2⁻¹ : F) * ((resR.2.2.1.map MvPolynomial.X).prod + 1) +
            MvPolynomial.C (-(2⁻¹ : F)) * ((resR.2.2.1.map MvPolynomial.X).prod - 1)
          = MvPolynomial.C (2⁻¹ : F) * 2 := by rw [map_neg]; ring
        _ = 1 := h11
    have haccFin_eq : fourierPcLines ax finalSteps = accSq ++ [1] := by
      dsimp only [finalSteps, fourierPcLines, accR]
      rw [fourierPcLinesAux_append_local, fourierPcLinesAux_append_local]
      change fourierPcLinesAux ax accSq [finStep] = accSq ++ [1]
      dsimp only [fourierPcLinesAux]
      rw [hfin_eval]
    have hlast_one : (fourierPcLines ax finalSteps).getLast? = some 1 := by
      rw [haccFin_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    have hsq_sum_bound : (accSq.map polySize).sum ≤ (accR.map polySize).sum + 128 * n := by
      have hbd := fourierPcLinesAux_sum_le ax sqRes.1 accR 2 hsq_sz
      have hml : sqRes.1.length * 2 ≤ 128 * n := by
        rw [hsq_len]; omega
      exact le_trans hbd (Nat.add_le_add_left hml _)
    have haccR_sum' : (accR.map polySize).sum ≤ 68000000 * n := by
      have hl : (List.finRange (2 * n)).length = 2 * n := List.length_finRange
      rw [hl] at haccR_sum
      change (accR.map polySize).sum ≤ 34000000 * (2 * n) at haccR_sum
      omega
    have htot_sum : (accSq.map polySize).sum ≤ 68000000 * n + 128 * n :=
      Nat.le_trans hsq_sum_bound (Nat.add_le_add_right haccR_sum' _)
    have h1_sz : polySize (1 : MvPolynomial (Fin n) F) ≤ 1 := by
      simpa only [map_one] using polySize_C_le (R := F) (n := n) 1
    rw [hcnf]
    refine ⟨⟨finalSteps, hlast_one⟩, ?_⟩
    dsimp only [FourierPCProof.size]
    change ((fourierPcLines ax finalSteps).map polySize).sum + 1 ≤ 70000000 * (n + 1)
    rw [haccFin_eq, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    omega

end FourierPCSystemAndExpanderUB

/-! ## Section 2: Repaired `BOP^∨` Formula (`bopOrCNF b ℓ S`) Over Active Subset `S` -/

section BOPFormula

/-- Total number of variables in `bopOrCNF b ℓ S` (`n = 2 ^ b`): `n * b` pointer bits `y_{j, a}`
followed by `n * n * ℓ` comparison literals `x_{i, j, l}`. -/
def bopNumVars (b ℓ : Nat) : Nat :=
  (2 ^ b) * b + (2 ^ b) * (2 ^ b) * ℓ

/-- Pointer bit variable `y_{j, a}` for `j : Fin (2 ^ b)` and bit index `a : Fin b`. -/
def yVar (b ℓ : Nat) (j : Fin (2 ^ b)) (a : Fin b) : Fin (bopNumVars b ℓ) :=
  ⟨j.val * b + a.val, by
    have hj : j.val + 1 ≤ 2 ^ b := j.isLt
    have h1 : j.val * b + a.val < (j.val + 1) * b := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left a.isLt _
    have h2 : (j.val + 1) * b ≤ (2 ^ b) * b := Nat.mul_le_mul_right b hj
    dsimp only [bopNumVars]
    omega⟩

/-- Comparison variable `x_{i, j, l}` for `i, j : Fin (2 ^ b)` and `l : Fin ℓ`. -/
def xVar (b ℓ : Nat) (i j : Fin (2 ^ b)) (l : Fin ℓ) : Fin (bopNumVars b ℓ) :=
  ⟨(2 ^ b) * b + (i.val * (2 ^ b) + j.val) * ℓ + l.val, by
    have hij : i.val * (2 ^ b) + j.val < (2 ^ b) * (2 ^ b) := by
      have hi : i.val + 1 ≤ 2 ^ b := i.isLt
      have h1 : i.val * (2 ^ b) + j.val < (i.val + 1) * (2 ^ b) := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left j.isLt _
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)
    have h2 : (i.val * (2 ^ b) + j.val) * ℓ + l.val < (i.val * (2 ^ b) + j.val + 1) * ℓ := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left l.isLt _
    have h3 : (i.val * (2 ^ b) + j.val + 1) * ℓ ≤ (2 ^ b) * (2 ^ b) * ℓ :=
      Nat.mul_le_mul_right ℓ hij
    dsimp only [bopNumVars]
    omega⟩

/-- Pointer variables and comparison variables are always distinct. -/
@[simp] theorem yVar_ne_xVar (b ℓ : Nat) (j : Fin (2 ^ b)) (a : Fin b)
    (i k : Fin (2 ^ b)) (l : Fin ℓ) :
    yVar b ℓ j a ≠ xVar b ℓ i k l := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [yVar, xVar] at hv
  have hj : j.val + 1 ≤ 2 ^ b := j.isLt
  have h1 : j.val * b + a.val < (j.val + 1) * b := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left a.isLt _
  have h2 : (j.val + 1) * b ≤ (2 ^ b) * b := Nat.mul_le_mul_right b hj
  omega

/-- Injectivity of `yVar b ℓ`. -/
theorem yVar_inj {b ℓ : Nat} {j₁ j₂ : Fin (2 ^ b)} {a₁ a₂ : Fin b}
    (h : yVar b ℓ j₁ a₁ = yVar b ℓ j₂ a₂) : j₁ = j₂ ∧ a₁ = a₂ := by
  have hv := congrArg Fin.val h
  dsimp only [yVar] at hv
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) a₁.isLt
  have hd1 : (j₁.val * b + a₁.val) / b = j₁.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt a₁.isLt,
      Nat.zero_add]
  have hd2 : (j₂.val * b + a₂.val) / b = j₂.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt a₂.isLt,
      Nat.zero_add]
  have hm1 : (j₁.val * b + a₁.val) % b = a₁.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a₁.isLt]
  have hm2 : (j₂.val * b + a₂.val) % b = a₂.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a₂.isLt]
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · rw [← hd1, ← hd2, hv]
  · rw [← hm1, ← hm2, hv]

/-- Injectivity of `xVar b ℓ`. -/
theorem xVar_inj {b ℓ : Nat} {i₁ i₂ j₁ j₂ : Fin (2 ^ b)} {l₁ l₂ : Fin ℓ}
    (h : xVar b ℓ i₁ j₁ l₁ = xVar b ℓ i₂ j₂ l₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ l₁ = l₂ := by
  have hv := congrArg Fin.val h
  dsimp only [xVar] at hv
  have hv' : (i₁.val * (2 ^ b) + j₁.val) * ℓ + l₁.val =
      (i₂.val * (2 ^ b) + j₂.val) * ℓ + l₂.val := by omega
  have hl : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) l₁.isLt
  have hn : 0 < 2 ^ b := Nat.two_pow_pos b
  have hl1 : ((i₁.val * (2 ^ b) + j₁.val) * ℓ + l₁.val) % ℓ = l₁.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l₁.isLt]
  have hl2 : ((i₂.val * (2 ^ b) + j₂.val) * ℓ + l₂.val) % ℓ = l₂.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l₂.isLt]
  have hij1 : ((i₁.val * (2 ^ b) + j₁.val) * ℓ + l₁.val) / ℓ = i₁.val * (2 ^ b) + j₁.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt l₁.isLt,
      Nat.zero_add]
  have hij2 : ((i₂.val * (2 ^ b) + j₂.val) * ℓ + l₂.val) / ℓ = i₂.val * (2 ^ b) + j₂.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt l₂.isLt,
      Nat.zero_add]
  have hij : i₁.val * (2 ^ b) + j₁.val = i₂.val * (2 ^ b) + j₂.val := by
    rw [← hij1, ← hij2, hv']
  have hi1 : (i₁.val * (2 ^ b) + j₁.val) / (2 ^ b) = i₁.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j₁.isLt,
      Nat.zero_add]
  have hi2 : (i₂.val * (2 ^ b) + j₂.val) / (2 ^ b) = i₂.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j₂.isLt,
      Nat.zero_add]
  have hj1 : (i₁.val * (2 ^ b) + j₁.val) % (2 ^ b) = j₁.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₁.isLt]
  have hj2 : (i₂.val * (2 ^ b) + j₂.val) % (2 ^ b) = j₂.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₂.isLt]
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · rw [← hi1, ← hi2, hij]
  · rw [← hj1, ← hj2, hij]
  · rw [← hl1, ← hl2, hv']

/-- Syntactic variable classification of `Fin (bopNumVars b ℓ)` into pointer bits `y` and
comparison variables `x`. -/
inductive BOPVarKind (b ℓ : Nat) where
  | y (j : Fin (2 ^ b)) (a : Fin b)
  | x (i j : Fin (2 ^ b)) (l : Fin ℓ)
  deriving DecidableEq, Repr

/-- Convert a `BOPVarKind b ℓ` back to `Fin (bopNumVars b ℓ)`. -/
def bopVarOfKind (b ℓ : Nat) : BOPVarKind b ℓ → Fin (bopNumVars b ℓ)
  | .y j a => yVar b ℓ j a
  | .x i j l => xVar b ℓ i j l

/-- Classify any variable index `v : Fin (bopNumVars b ℓ)` into its canonical `BOPVarKind b ℓ`. -/
def bopVarClassify (b ℓ : Nat) (v : Fin (bopNumVars b ℓ)) : BOPVarKind b ℓ :=
  if hv : v.val < (2 ^ b) * b then
    have hb : 0 < b := by
      by_contra h; have hb0 : b = 0 := by omega
      have hlt0 : (2 ^ b) * b = 0 := by rw [hb0]; simp
      omega
    let j : Fin (2 ^ b) := ⟨v.val / b, by rw [Nat.div_lt_iff_lt_mul hb]; exact hv⟩
    let a : Fin b := ⟨v.val % b, Nat.mod_lt _ hb⟩
    .y j a
  else
    let q := v.val - (2 ^ b) * b
    have hq : q < (2 ^ b) * (2 ^ b) * ℓ := by
      have hlt := v.isLt; dsimp only [bopNumVars, q] at hlt ⊢; omega
    have hℓ : 0 < ℓ := by
      by_contra h; have hℓ0 : ℓ = 0 := by omega
      rw [hℓ0, Nat.mul_zero] at hq; exact Nat.not_lt_zero _ hq
    let idx := q / ℓ
    have hidx : idx < (2 ^ b) * (2 ^ b) := by
      dsimp only [idx]; rw [Nat.div_lt_iff_lt_mul hℓ]; exact hq
    have hn : 0 < 2 ^ b := Nat.two_pow_pos b
    let i : Fin (2 ^ b) := ⟨idx / (2 ^ b), by rw [Nat.div_lt_iff_lt_mul hn]; exact hidx⟩
    let j : Fin (2 ^ b) := ⟨idx % (2 ^ b), Nat.mod_lt _ hn⟩
    let l : Fin ℓ := ⟨q % ℓ, Nat.mod_lt _ hℓ⟩
    .x i j l

/-- `bopVarOfKind` is the right inverse of `bopVarClassify`. -/
@[simp] theorem bopVarOfKind_bopVarClassify (b ℓ : Nat) (v : Fin (bopNumVars b ℓ)) :
    bopVarOfKind b ℓ (bopVarClassify b ℓ v) = v := by
  dsimp only [bopVarClassify]
  split_ifs with hv
  · dsimp only [bopVarOfKind, yVar]
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm (v.val / b) b, Nat.div_add_mod]
  · simp only [bopVarOfKind, xVar]
    apply Fin.ext
    dsimp only
    have hmul : (v.val - (2 ^ b) * b) / ℓ / (2 ^ b) * (2 ^ b) +
        (v.val - (2 ^ b) * b) / ℓ % (2 ^ b) = (v.val - (2 ^ b) * b) / ℓ := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    rw [Nat.add_assoc, hmul, Nat.mul_comm ((v.val - (2 ^ b) * b) / ℓ) ℓ, Nat.div_add_mod]
    omega

/-- `bopVarClassify` is the left inverse of `bopVarOfKind`. -/
@[simp] theorem bopVarClassify_bopVarOfKind (b ℓ : Nat) (k : BOPVarKind b ℓ) :
    bopVarClassify b ℓ (bopVarOfKind b ℓ k) = k := by
  cases k with
  | y j a =>
      have hlt : (yVar b ℓ j a).val < (2 ^ b) * b := by
        dsimp only [yVar]
        have hj : j.val + 1 ≤ 2 ^ b := j.isLt
        have h1 : j.val * b + a.val < (j.val + 1) * b := by
          rw [Nat.succ_mul]; exact Nat.add_lt_add_left a.isLt _
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right b hj)
      dsimp only [bopVarOfKind, bopVarClassify]
      split_ifs
      have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
      have hd : (yVar b ℓ j a).val / b = j.val := by
        dsimp only [yVar]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt a.isLt,
          Nat.zero_add]
      have hm : (yVar b ℓ j a).val % b = a.val := by
        dsimp only [yVar]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
      congr 1
      · exact Fin.ext hd
      · exact Fin.ext hm
  | x i j l =>
      have hge : ¬ (xVar b ℓ i j l).val < (2 ^ b) * b := by
        dsimp only [xVar]; omega
      dsimp only [bopVarOfKind, bopVarClassify]
      split_ifs
      have hl : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
      have hn : 0 < 2 ^ b := Nat.two_pow_pos b
      have hsub : (xVar b ℓ i j l).val - (2 ^ b) * b = (i.val * (2 ^ b) + j.val) * ℓ + l.val := by
        dsimp only [xVar]; omega
      have hdq : ((xVar b ℓ i j l).val - (2 ^ b) * b) / ℓ = i.val * (2 ^ b) + j.val := by
        rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt l.isLt,
          Nat.zero_add]
      have hmq : ((xVar b ℓ i j l).val - (2 ^ b) * b) % ℓ = l.val := by
        rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.isLt]
      have hdi : (((xVar b ℓ i j l).val - (2 ^ b) * b) / ℓ) / (2 ^ b) = i.val := by
        rw [hdq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt,
          Nat.zero_add]
      have hmj : (((xVar b ℓ i j l).val - (2 ^ b) * b) / ℓ) % (2 ^ b) = j.val := by
        rw [hdq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      congr 1
      · exact Fin.ext hdi
      · exact Fin.ext hmj
      · exact Fin.ext hmq

/-- Prefix pointer-constraint clause matching the low `k` binary bits of `c` on `y_j`. -/
def yPrefixClause (b ℓ : Nat) (j : Fin (2 ^ b)) (k c : Nat) : Clause (bopNumVars b ℓ) :=
  ((List.finRange b).filter (fun a => decide (a.val < k))).map
    (fun a => ⟨yVar b ℓ j a, !(Nat.testBit c a.val)⟩)

/-- Full binary pointer inequality clause `(y_j ≠ m)`. -/
def yNeqClause (b ℓ : Nat) (j m : Fin (2 ^ b)) : Clause (bopNumVars b ℓ) :=
  yPrefixClause b ℓ j b m.val

/-- Evaluate `(yNeqClause b ℓ j m)` directly: it is false iff every bit `a < b` of `α (yVar j a)`
matches `Nat.testBit m.val a.val`. -/
theorem yNeqClause_eval_false_iff (b ℓ : Nat) (j m : Fin (2 ^ b))
    (α : Fin (bopNumVars b ℓ) → Bool) :
    (yNeqClause b ℓ j m).eval α = false ↔ ∀ a : Fin b, α (yVar b ℓ j a) = Nat.testBit m.val a.val := by
  dsimp only [yNeqClause, yPrefixClause, Clause.eval]
  rw [List.any_eq_false]
  have hfilt : (List.finRange b).filter (fun a => decide (a.val < b)) = List.finRange b := by
    rw [List.filter_eq_self]
    intro a _; exact decide_eq_true a.isLt
  rw [hfilt]
  constructor
  · intro h a
    have hm := h ⟨yVar b ℓ j a, !(Nat.testBit m.val a.val)⟩
      (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
    simp only [Lit.eval, Bool.not_eq_true] at hm
    cases hb1 : α (yVar b ℓ j a) <;> cases hb2 : Nat.testBit m.val a.val <;>
      simp_all
  · intro h lt hlt
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hlt
    cases hb : Nat.testBit m.val a.val <;> simp [Lit.eval, h a, hb]

/-- Disjunction of the `ℓ` gadget comparison literals `⋁_{l < ℓ} x_{i, j, l}`. -/
def xOrLits (b ℓ : Nat) (i j : Fin (2 ^ b)) : Clause (bopNumVars b ℓ) :=
  (List.finRange ℓ).map fun l => ⟨xVar b ℓ i j l, true⟩

/-- Vertex pointer clause `(y_j ≠ i) ∨ ⋁_{l < ℓ} x_{i, j, l}`. -/
def bopVertexClause (b ℓ : Nat) (i j : Fin (2 ^ b)) : Clause (bopNumVars b ℓ) :=
  yNeqClause b ℓ j i ++ xOrLits b ℓ i j

/-- Forbidden pointer clause `(y_j ≠ m)`. -/
def bopForbidPtrClause (b ℓ : Nat) (j m : Fin (2 ^ b)) : Clause (bopNumVars b ℓ) :=
  yNeqClause b ℓ j m

/-- Full De Morgan transitivity clause `¬x_{i, j, l₁} ∨ ¬x_{j, k, l₂} ∨ ⋁_{l < ℓ} x_{i, k, l}`. -/
def bopTransClause (b ℓ : Nat) (i j k : Fin (2 ^ b)) (l₁ l₂ : Fin ℓ) :
    Clause (bopNumVars b ℓ) :=
  [⟨xVar b ℓ i j l₁, false⟩, ⟨xVar b ℓ j k l₂, false⟩] ++ xOrLits b ℓ i k

/-- Full De Morgan asymmetry clause `¬x_{i, j, l₁} ∨ ¬x_{j, i, l₂}`. -/
def bopAsymClause (b ℓ : Nat) (i j : Fin (2 ^ b)) (l₁ l₂ : Fin ℓ) :
    Clause (bopNumVars b ℓ) :=
  [⟨xVar b ℓ i j l₁, false⟩, ⟨xVar b ℓ j i l₂, false⟩]

/-- Canonical duplicate-free sorted list of active vertices in `S : Finset (Fin (2 ^ b))`. -/
def activeVerts (b : Nat) (S : Finset (Fin (2 ^ b))) : List (Fin (2 ^ b)) :=
  (List.finRange (2 ^ b)).filter (fun j => decide (j ∈ S))

/-- `activeVerts b S` is duplicate-free and contains exact elements of `S`. -/
theorem activeVerts_spec (b : Nat) (S : Finset (Fin (2 ^ b))) :
    (activeVerts b S).Nodup ∧ ∀ j, j ∈ activeVerts b S ↔ j ∈ S := by
  dsimp only [activeVerts]
  refine ⟨(List.nodup_finRange (2 ^ b)).filter _, fun j => ?_⟩
  simp [List.mem_filter, List.mem_finRange]

/-- Active vertex-axiom CNF `BV^∨(S)` for `i, j ∈ S` with `i ≠ j`. -/
def bopVertexCNF (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) : CNF (bopNumVars b ℓ) :=
  (activeVerts b S).flatMap fun j =>
    (activeVerts b S).flatMap fun i =>
      if i ≠ j then [bopVertexClause b ℓ i j] else []

/-- Forbidden-pointer CNF excluding inactive targets and self-loops (`m ∉ S.erase j`) for `j ∈ S`. -/
def bopForbidPtrCNF (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) : CNF (bopNumVars b ℓ) :=
  (activeVerts b S).flatMap fun j =>
    (List.finRange (2 ^ b)).flatMap fun m =>
      if m ∉ S.erase j then [bopForbidPtrClause b ℓ j m] else []

/-- Full De Morgan transitivity CNF over distinct active vertices `i, j, k ∈ S` and all pairs
`(l₁, l₂) : Fin ℓ × Fin ℓ`. -/
def bopTransCNF (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) : CNF (bopNumVars b ℓ) :=
  (activeVerts b S).flatMap fun i =>
    (activeVerts b S).flatMap fun j =>
      (activeVerts b S).flatMap fun k =>
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          (List.finRange ℓ).flatMap fun l₁ =>
            (List.finRange ℓ).map fun l₂ =>
              bopTransClause b ℓ i j k l₁ l₂
        else []

/-- Full De Morgan asymmetry CNF over distinct active vertices `i, j ∈ S` and all pairs
`(l₁, l₂) : Fin ℓ × Fin ℓ`. -/
def bopAsymCNF (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) : CNF (bopNumVars b ℓ) :=
  (activeVerts b S).flatMap fun i =>
    (activeVerts b S).flatMap fun j =>
      if i ≠ j then
        (List.finRange ℓ).flatMap fun l₁ =>
          (List.finRange ℓ).map fun l₂ =>
            bopAsymClause b ℓ i j l₁ l₂
      else []

/-- Repaired OR-lifted Binary Ordering Principle `bopOrCNF b ℓ S` parameterized by active
vertex set `S : Finset (Fin (2 ^ b))`. -/
def bopOrCNF (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) : CNF (bopNumVars b ℓ) :=
  bopVertexCNF b ℓ S ++ bopForbidPtrCNF b ℓ S ++ bopTransCNF b ℓ S ++ bopAsymCNF b ℓ S

/-- Every vertex clause `(y_j ≠ i) ∨ ⋁_l x_{i, j, l}` (`i, j ∈ S`, `i ≠ j`) belongs to `bopOrCNF b ℓ S`. -/
theorem mem_bopOrCNF_vertex {b ℓ : Nat} {S : Finset (Fin (2 ^ b))} {i j : Fin (2 ^ b)}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    bopVertexClause b ℓ i j ∈ bopOrCNF b ℓ S := by
  have hmem := (activeVerts_spec b S).2
  dsimp only [bopOrCNF]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  refine List.mem_flatMap.mpr ⟨j, (hmem j).mpr hj, List.mem_flatMap.mpr ⟨i, (hmem i).mpr hi, ?_⟩⟩
  simp [hne]

/-- Every forbidden pointer clause `(y_j ≠ m)` (`j ∈ S`, `m ∉ S.erase j`) belongs to `bopOrCNF b ℓ S`. -/
theorem mem_bopOrCNF_forbidPtr {b ℓ : Nat} {S : Finset (Fin (2 ^ b))} {j m : Fin (2 ^ b)}
    (hj : j ∈ S) (hm : m ∉ S.erase j) :
    bopForbidPtrClause b ℓ j m ∈ bopOrCNF b ℓ S := by
  have hmem := (activeVerts_spec b S).2
  dsimp only [bopOrCNF]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  refine List.mem_flatMap.mpr ⟨j, (hmem j).mpr hj, List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩⟩
  simp [hm]

/-- Every full-De-Morgan transitivity clause (`i, j, k ∈ S` pairwise distinct, `l₁, l₂ : Fin ℓ`)
belongs to `bopOrCNF b ℓ S`. -/
theorem mem_bopOrCNF_trans {b ℓ : Nat} {S : Finset (Fin (2 ^ b))} {i j k : Fin (2 ^ b)}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (l₁ l₂ : Fin ℓ) :
    bopTransClause b ℓ i j k l₁ l₂ ∈ bopOrCNF b ℓ S := by
  have hmem := (activeVerts_spec b S).2
  dsimp only [bopOrCNF]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨i, (hmem i).mpr hi, List.mem_flatMap.mpr ⟨j, (hmem j).mpr hj,
    List.mem_flatMap.mpr ⟨k, (hmem k).mpr hk, ?_⟩⟩⟩
  split_ifs with hcond
  · exact List.mem_flatMap.mpr ⟨l₁, List.mem_finRange l₁, List.mem_map.mpr ⟨l₂, List.mem_finRange l₂, rfl⟩⟩
  · exact absurd ⟨hij, hjk, hik⟩ hcond

/-- Every full-De-Morgan asymmetry clause (`i, j ∈ S`, `i ≠ j`, `l₁, l₂ : Fin ℓ`) belongs to
`bopOrCNF b ℓ S`. -/
theorem mem_bopOrCNF_asym {b ℓ : Nat} {S : Finset (Fin (2 ^ b))} {i j : Fin (2 ^ b)}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (l₁ l₂ : Fin ℓ) :
    bopAsymClause b ℓ i j l₁ l₂ ∈ bopOrCNF b ℓ S := by
  have hmem := (activeVerts_spec b S).2
  dsimp only [bopOrCNF]
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨i, (hmem i).mpr hi, List.mem_flatMap.mpr ⟨j, (hmem j).mpr hj, ?_⟩⟩
  split_ifs
  exact List.mem_flatMap.mpr ⟨l₁, List.mem_finRange l₁, List.mem_map.mpr ⟨l₂, List.mem_finRange l₂, rfl⟩⟩

/-- Exhaustive clause classification for any `c ∈ bopOrCNF b ℓ S`. -/
theorem mem_bopOrCNF_iff {b ℓ : Nat} {S : Finset (Fin (2 ^ b))} {c : Clause (bopNumVars b ℓ)} :
    c ∈ bopOrCNF b ℓ S ↔
      (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ c = bopVertexClause b ℓ i j) ∨
      (∃ j ∈ S, ∃ m : Fin (2 ^ b), m ∉ S.erase j ∧ c = bopForbidPtrClause b ℓ j m) ∨
      (∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        ∃ l₁ l₂ : Fin ℓ, c = bopTransClause b ℓ i j k l₁ l₂) ∨
      (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∃ l₁ l₂ : Fin ℓ, c = bopAsymClause b ℓ i j l₁ l₂) := by
  have hmem := (activeVerts_spec b S).2
  constructor
  · intro hc
    dsimp only [bopOrCNF] at hc
    rcases List.mem_append.mp hc with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨j, hj, hij⟩ := List.mem_flatMap.mp h1
          obtain ⟨i, hi, hc'⟩ := List.mem_flatMap.mp hij
          by_cases hne : i ≠ j
          · simp [hne] at hc'
            exact Or.inl ⟨i, (hmem i).mp hi, j, (hmem j).mp hj, hne, hc'⟩
          · simp [hne] at hc'
        · obtain ⟨j, hj, hjm⟩ := List.mem_flatMap.mp h2
          obtain ⟨m, _, hc'⟩ := List.mem_flatMap.mp hjm
          by_cases hm : m ∈ S.erase j
          · have hnot : (if m ∉ S.erase j then [bopForbidPtrClause b ℓ j m] else []) = [] := by
              split_ifs; rfl
            rw [hnot] at hc'; cases hc'
          · simp [hm] at hc'
            exact Or.inr (Or.inl ⟨j, (hmem j).mp hj, m, hm, hc'⟩)
      · obtain ⟨i, hi, hc1⟩ := List.mem_flatMap.mp h3
        obtain ⟨j, hj, hc2⟩ := List.mem_flatMap.mp hc1
        obtain ⟨k, hk, hc3⟩ := List.mem_flatMap.mp hc2
        by_cases hcond : i ≠ j ∧ j ≠ k ∧ i ≠ k
        · simp only [hcond.1, hcond.2.1, hcond.2.2, ne_eq, not_false_eq_true, and_self,
            ↓reduceIte] at hc3
          obtain ⟨l₁, _, hc4⟩ := List.mem_flatMap.mp hc3
          obtain ⟨l₂, _, hc5⟩ := List.mem_map.mp hc4
          exact Or.inr (Or.inr (Or.inl ⟨i, (hmem i).mp hi, j, (hmem j).mp hj,
            k, (hmem k).mp hk, hcond.1, hcond.2.1, hcond.2.2, l₁, l₂, hc5.symm⟩))
        · have hnot : (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
              (List.finRange ℓ).flatMap fun l₁ =>
                (List.finRange ℓ).map fun l₂ => bopTransClause b ℓ i j k l₁ l₂
            else []) = [] := by split_ifs; rfl
          rw [hnot] at hc3; cases hc3
    · obtain ⟨i, hi, hc1⟩ := List.mem_flatMap.mp h4
      obtain ⟨j, hj, hc2⟩ := List.mem_flatMap.mp hc1
      by_cases hne : i ≠ j
      · have hyes : (if i ≠ j then
            (List.finRange ℓ).flatMap fun l₁ =>
              (List.finRange ℓ).map fun l₂ => bopAsymClause b ℓ i j l₁ l₂
          else []) = (List.finRange ℓ).flatMap fun l₁ =>
            (List.finRange ℓ).map fun l₂ => bopAsymClause b ℓ i j l₁ l₂ := by
          split_ifs; rfl
        rw [hyes] at hc2
        obtain ⟨l₁, _, hc3⟩ := List.mem_flatMap.mp hc2
        obtain ⟨l₂, _, hc4⟩ := List.mem_map.mp hc3
        exact Or.inr (Or.inr (Or.inr ⟨i, (hmem i).mp hi, j, (hmem j).mp hj, hne, l₁, l₂, hc4.symm⟩))
      · simp [hne] at hc2
  · rintro (⟨i, hi, j, hj, hne, rfl⟩ | ⟨j, hj, m, hm, rfl⟩ |
      ⟨i, hi, j, hj, k, hk, hij, hjk, hik, l₁, l₂, rfl⟩ |
      ⟨i, hi, j, hj, hne, l₁, l₂, rfl⟩)
    · exact mem_bopOrCNF_vertex hi hj hne
    · exact mem_bopOrCNF_forbidPtr hj hm
    · exact mem_bopOrCNF_trans hi hj hk hij hjk hik l₁ l₂
    · exact mem_bopOrCNF_asym hi hj hne l₁ l₂

/-- Every clause of `bopOrCNF b ℓ S` is duplicate-free (`Nodup`). -/
theorem bopOrCNF_nodup (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) :
    ∀ c ∈ bopOrCNF b ℓ S, c.Nodup := by
  intro c hc
  have hy_nd : ∀ j m, (yNeqClause b ℓ j m).Nodup := fun j m => by
    dsimp only [yNeqClause, yPrefixClause]
    refine List.Nodup.map ?_ ((List.nodup_finRange b).filter _)
    intro a₁ a₂ heq
    exact (yVar_inj (congrArg Lit.var heq)).2
  have hx_nd : ∀ i j, (xOrLits b ℓ i j).Nodup := fun i j => by
    dsimp only [xOrLits]
    refine List.Nodup.map ?_ (List.nodup_finRange ℓ)
    intro l₁ l₂ heq
    exact (xVar_inj (congrArg Lit.var heq)).2.2
  rcases mem_bopOrCNF_iff.mp hc with ⟨i, _, j, _, _, rfl⟩ | ⟨j, _, m, _, rfl⟩ |
      ⟨i, _, j, _, k, _, hij, hjk, hik, l₁, l₂, rfl⟩ | ⟨i, _, j, _, hne, l₁, l₂, rfl⟩
  · refine List.nodup_append.mpr ⟨hy_nd j i, hx_nd i j, fun l₁ hl₁ l₂ hl₂ => ?_⟩
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl₁
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl₂
    intro heq
    exact yVar_ne_xVar b ℓ j a i j l (congrArg Lit.var heq)
  · exact hy_nd j m
  · refine List.nodup_append.mpr ⟨?_, hx_nd i k, fun lt₁ hlt₁ lt₂ hlt₂ heq => ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      intro hmem; simp only [List.mem_singleton] at hmem
      have hvar := (xVar_inj (congrArg Lit.var hmem)).1
      exact hij hvar
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlt₂
      simp only [List.mem_cons] at hlt₁
      rcases hlt₁ with rfl | rfl | hnil
      · exact hjk (xVar_inj (congrArg Lit.var heq)).2.1
      · exact hij.symm (xVar_inj (congrArg Lit.var heq)).1
      · cases hnil
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    intro hmem; simp only [List.mem_singleton] at hmem
    exact hne (xVar_inj (congrArg Lit.var hmem)).1

/-- No self-loop variable `x_{i, i, l}` occurs in any clause of `bopOrCNF b ℓ S`, and every
variable occurring in `bopOrCNF b ℓ S` belongs to active vertex `S`. -/
theorem bopOrCNF_only_active_vars {b ℓ : Nat} {S : Finset (Fin (2 ^ b))} {c : Clause (bopNumVars b ℓ)}
    (hc : c ∈ bopOrCNF b ℓ S) {lt : Lit (bopNumVars b ℓ)} (hlt : lt ∈ c) :
    (∃ j ∈ S, ∃ a : Fin b, lt.var = yVar b ℓ j a) ∨
      (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∃ l : Fin ℓ, lt.var = xVar b ℓ i j l) := by
  rcases mem_bopOrCNF_iff.mp hc with ⟨i, hi, j, hj, hne, rfl⟩ | ⟨j, hj, m, _, rfl⟩ |
      ⟨i, hi, j, hj, k, hk, hij, hjk, hik, l₁, l₂, rfl⟩ | ⟨i, hi, j, hj, hne, l₁, l₂, rfl⟩
  · rcases List.mem_append.mp hlt with hy | hx
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
      exact Or.inl ⟨j, hj, a, rfl⟩
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
      exact Or.inr ⟨i, hi, j, hj, hne, l, rfl⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hlt
    exact Or.inl ⟨j, hj, a, rfl⟩
  · rcases List.mem_append.mp hlt with hx12 | hx
    · simp [List.mem_cons] at hx12
      rcases hx12 with rfl | rfl
      · exact Or.inr ⟨i, hi, j, hj, hij, l₁, rfl⟩
      · exact Or.inr ⟨j, hj, k, hk, hjk, l₂, rfl⟩
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
      exact Or.inr ⟨i, hi, k, hk, hik, l, rfl⟩
  · dsimp only [bopAsymClause] at hlt
    simp only [List.mem_cons] at hlt
    rcases hlt with rfl | rfl | hnil
    · exact Or.inr ⟨i, hi, j, hj, hne, l₁, rfl⟩
    · exact Or.inr ⟨j, hj, i, hi, hne.symm, l₂, rfl⟩
    · cases hnil

/-- Clause length and width bounds for `bopOrCNF b ℓ S`: every clause has length `≤ b + ℓ + 2`
and `cnfWidth (bopOrCNF b ℓ S) ≤ b + ℓ + 2` (and `≤ b + ℓ` when `2 ≤ b`). -/
theorem bopOrCNF_width_le (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) :
    (∀ c ∈ bopOrCNF b ℓ S, c.length ≤ max (b + ℓ) (2 + ℓ)) ∧
    cnfWidth (bopOrCNF b ℓ S) ≤ b + ℓ + 2 := by
  have hy_len : ∀ j m, (yNeqClause b ℓ j m).length ≤ b := fun j m => by
    dsimp only [yNeqClause, yPrefixClause]
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hx_len : ∀ i j, (xOrLits b ℓ i j).length = ℓ := fun i j => by
    simp [xOrLits]
  have hcl : ∀ c ∈ bopOrCNF b ℓ S, c.length ≤ max (b + ℓ) (2 + ℓ) := by
    intro c hc
    rcases mem_bopOrCNF_iff.mp hc with ⟨i, _, j, _, _, rfl⟩ | ⟨j, _, m, _, rfl⟩ |
        ⟨i, _, j, _, k, _, _, _, _, l₁, l₂, rfl⟩ | ⟨i, _, j, _, _, l₁, l₂, rfl⟩
    · dsimp only [bopVertexClause]; rw [List.length_append, hx_len]
      have := hy_len j i; omega
    · dsimp only [bopForbidPtrClause]
      have := hy_len j m; omega
    · dsimp only [bopTransClause]; rw [List.length_append, hx_len]
      simp only [List.length_cons, List.length_nil]; omega
    · dsimp only [bopAsymClause]
      simp only [List.length_cons, List.length_nil]; omega
  refine ⟨hcl, cnfWidth_le_of_all fun c hc => ?_⟩
  exact Nat.le_trans (length_dedupLits_le c) (Nat.le_trans (hcl c hc) (by omega))

/-- Polynomial CNF size bound for `bopOrCNF b ℓ S` in terms of `n = 2 ^ b` and `ℓ`. -/
theorem cnfSize_bopOrCNF_le (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) :
    cnfSize (bopOrCNF b ℓ S) ≤
      (2 * (2 ^ b) ^ 2 + (2 ^ b) ^ 3 * ℓ ^ 2 + (2 ^ b) ^ 2 * ℓ ^ 2) * (b + ℓ + 3) := by
  let n := 2 ^ b
  have hacts_len : (activeVerts b S).length ≤ n := by
    dsimp only [activeVerts, n]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hflat_le : ∀ {α β : Type} (xs : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
    intro α β xs f B hf
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := hf x List.mem_cons_self
        have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
        omega
  have hv_len : (bopVertexCNF b ℓ S).length ≤ n ^ 2 := by
    dsimp only [bopVertexCNF]
    refine le_trans (hflat_le _ _ n fun j _ => ?_) ?_
    · refine le_trans (hflat_le _ _ 1 fun i _ => ?_) ?_
      · split_ifs <;> simp
      · simpa [Nat.mul_one] using hacts_len
    · simpa [pow_two] using Nat.mul_le_mul_right n hacts_len
  have hf_len : (bopForbidPtrCNF b ℓ S).length ≤ n ^ 2 := by
    dsimp only [bopForbidPtrCNF]
    refine le_trans (hflat_le _ _ n fun j _ => ?_) ?_
    · refine le_trans (hflat_le _ _ 1 fun m _ => ?_) ?_
      · split_ifs <;> simp
      · simp [n]
    · simpa [pow_two] using Nat.mul_le_mul_right n hacts_len
  have ht_len : (bopTransCNF b ℓ S).length ≤ n ^ 3 * ℓ ^ 2 := by
    dsimp only [bopTransCNF]
    have hinner : ∀ i j k : Fin (2 ^ b),
        ((if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            (List.finRange ℓ).flatMap fun l₁ =>
              (List.finRange ℓ).map fun l₂ => bopTransClause b ℓ i j k l₁ l₂
          else []).length) ≤ ℓ ^ 2 := by
      intro i j k
      split_ifs
      · refine le_trans (hflat_le _ _ ℓ fun l₁ _ => by simp) ?_
        simp [pow_two]
      · simp
    refine le_trans (hflat_le _ _ (n ^ 2 * ℓ ^ 2) fun i _ => ?_) ?_
    · refine le_trans (hflat_le _ _ (n * ℓ ^ 2) fun j _ => ?_) ?_
      · refine le_trans (hflat_le _ _ (ℓ ^ 2) fun k _ => hinner i j k) ?_
        exact Nat.mul_le_mul_right _ hacts_len
      · calc (activeVerts b S).length * (n * ℓ ^ 2) ≤ n * (n * ℓ ^ 2) :=
              Nat.mul_le_mul_right _ hacts_len
          _ = n ^ 2 * ℓ ^ 2 := by ring
    · calc (activeVerts b S).length * (n ^ 2 * ℓ ^ 2) ≤ n * (n ^ 2 * ℓ ^ 2) :=
            Nat.mul_le_mul_right _ hacts_len
        _ = n ^ 3 * ℓ ^ 2 := by ring
  have ha_len : (bopAsymCNF b ℓ S).length ≤ n ^ 2 * ℓ ^ 2 := by
    dsimp only [bopAsymCNF]
    have hinner : ∀ i j : Fin (2 ^ b),
        ((if i ≠ j then
            (List.finRange ℓ).flatMap fun l₁ =>
              (List.finRange ℓ).map fun l₂ => bopAsymClause b ℓ i j l₁ l₂
          else []).length) ≤ ℓ ^ 2 := by
      intro i j
      split_ifs
      · refine le_trans (hflat_le _ _ ℓ fun l₁ _ => by simp) ?_
        simp [pow_two]
      · simp
    refine le_trans (hflat_le _ _ (n * ℓ ^ 2) fun i _ => ?_) ?_
    · refine le_trans (hflat_le _ _ (ℓ ^ 2) fun j _ => hinner i j) ?_
      exact Nat.mul_le_mul_right _ hacts_len
    · calc (activeVerts b S).length * (n * ℓ ^ 2) ≤ n * (n * ℓ ^ 2) :=
            Nat.mul_le_mul_right _ hacts_len
        _ = n ^ 2 * ℓ ^ 2 := by ring
  have htot_len : (bopOrCNF b ℓ S).length ≤ 2 * n ^ 2 + n ^ 3 * ℓ ^ 2 + n ^ 2 * ℓ ^ 2 := by
    dsimp only [bopOrCNF]
    simp only [List.length_append]
    omega
  have hcs_bound : ∀ (G : CNF (bopNumVars b ℓ)) (W : Nat), (∀ c ∈ G, c.length ≤ W) →
      cnfSize G ≤ G.length * (W + 1) := by
    intro G W hW
    induction G with
    | nil => simp [cnfSize]
    | cons c cs ih =>
        simp only [cnfSize, List.length_cons] at ih ⊢
        have h1 := hW c List.mem_cons_self
        have h2 := ih (fun d hd => hW d (List.mem_cons_of_mem _ hd))
        rw [Nat.add_mul, Nat.one_mul]; omega
  have hmax := (bopOrCNF_width_le b ℓ S).1
  have hcsize := hcs_bound (bopOrCNF b ℓ S) (b + ℓ + 2) fun c hc =>
    Nat.le_trans (hmax c hc) (by omega)
  exact le_trans hcsize (Nat.mul_le_mul_right _ htot_len)

end BOPFormula

/-! ## Section 3: Explicit Stålmarck `DAGResProof` & Polynomial `PCR_{0,1}` Refutation of `bopOrCNF` -/

section BOPStalmarckDAGResAndPCR

private theorem dagStepsValid_append_local {n : Nat} (cnf : CNF n)
    (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)) :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, ih, Bool.and_assoc, List.map_cons,
        List.append_assoc, List.nil_append]

private theorem testBit_add_pow_two_of_lt {c k a : Nat} (hc : c < 2 ^ k) (ha : a < k) :
    Nat.testBit (c + 2 ^ k) a = Nat.testBit c a := by
  have hmod1 : (c + 2 ^ k) % 2 ^ k = c := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have h1 := Nat.testBit_mod_two_pow (c + 2 ^ k) k a
  have h2 := Nat.testBit_mod_two_pow c k a
  rw [hmod1] at h1
  rw [Nat.mod_eq_of_lt hc] at h2
  rw [decide_eq_true ha, Bool.true_and] at h1 h2
  rw [← h1, h2]

private theorem testBit_lt_pow_two_self {c k : Nat} (hc : c < 2 ^ k) :
    Nat.testBit c k = false := by
  have h := Nat.testBit_mod_two_pow c k k
  rw [Nat.mod_eq_of_lt hc, decide_eq_false (Nat.lt_irrefl k), Bool.false_and] at h
  exact h

private theorem testBit_add_pow_two_self {c k : Nat} (hc : c < 2 ^ k) :
    Nat.testBit (c + 2 ^ k) k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (c + 2 ^ k) / 2 ^ k = 1 := by
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hc]
  rw [hdiv]
  rfl

private def subtreeXLits (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) (j : Fin (2 ^ b)) (k c : Nat) :
    Clause (bopNumVars b ℓ) :=
  (activeVerts b S).flatMap fun m =>
    if m ≠ j ∧ m.val % 2 ^ k = c then xOrLits b ℓ m j else []

private def ptrNodeClause (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) (j : Fin (2 ^ b)) (k c : Nat) :
    Clause (bopNumVars b ℓ) :=
  yPrefixClause b ℓ j k c ++ subtreeXLits b ℓ S j k c

private theorem flatMap_singleton_nodup_local {α β : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (a : α) (p : α → Bool) (f : α → List β)
    (hp : ∀ x ∈ l, p x = true ↔ x = a) :
    l.flatMap (fun x => if p x then f x else []) = if a ∈ l then f a else [] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, ih hxs_nd (fun y hy => hp y (List.mem_cons_of_mem _ hy))]
      by_cases hxa : x = a
      · subst hxa
        have hpx : p x = true := (hp x List.mem_cons_self).mpr rfl
        simp [hpx, hx_nin]
      · have hpx : p x = false := by
          cases hpx' : p x with
          | false => rfl
          | true => exact absurd ((hp x List.mem_cons_self).mp hpx') hxa
        simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons]
        have hax : ¬ (a = x) := fun h => hxa h.symm
        simp [hax]

private theorem ptrNodeClause_leaf_mem {b ℓ : Nat} {S : Finset (Fin (2 ^ b))} {j : Fin (2 ^ b)}
    (hj : j ∈ S) {c : Nat} (hc : c < 2 ^ b) :
    ptrNodeClause b ℓ S j b c ∈ bopOrCNF b ℓ S := by
  let m : Fin (2 ^ b) := ⟨c, hc⟩
  have hm_eq : m.val = c := rfl
  have hpref : yPrefixClause b ℓ j b c = yNeqClause b ℓ j m := rfl
  have hsub : subtreeXLits b ℓ S j b c =
      if m ∈ S ∧ m ≠ j then xOrLits b ℓ m j else [] := by
    dsimp only [subtreeXLits]
    have hnd := (activeVerts_spec b S).1
    have hmem := (activeVerts_spec b S).2
    by_cases hmj : m ≠ j
    · have hp : ∀ x ∈ activeVerts b S,
          decide (x ≠ j ∧ x.val % 2 ^ b = c) = true ↔ x = m := by
        intro x _
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨_, hmod⟩
          rw [Nat.mod_eq_of_lt x.isLt] at hmod
          exact Fin.ext hmod
        · rintro rfl
          exact ⟨hmj, Nat.mod_eq_of_lt hc⟩
      have hfm := flatMap_singleton_nodup_local (activeVerts b S) hnd m
        (fun x => decide (x ≠ j ∧ x.val % 2 ^ b = c)) (fun x => xOrLits b ℓ x j) hp
      have heq_fm : ((activeVerts b S).flatMap fun x =>
          if x ≠ j ∧ x.val % 2 ^ b = c then xOrLits b ℓ x j else []) =
          (activeVerts b S).flatMap fun x =>
            if decide (x ≠ j ∧ x.val % 2 ^ b = c) then xOrLits b ℓ x j else [] := by
        congr 1; funext x
        by_cases hcond : x ≠ j ∧ x.val % 2 ^ b = c <;> simp [hcond]
      rw [heq_fm, hfm]
      by_cases hmS : m ∈ S
      · have hm_acts : m ∈ activeVerts b S := (hmem m).mpr hmS
        simp [hmS, hm_acts, hmj]
      · have hm_acts : m ∉ activeVerts b S := fun h => hmS ((hmem m).mp h)
        simp [hmS, hm_acts]
    · have hm_eq_j : m = j := by_contra fun h => hmj h
      have hzero : ∀ x ∈ activeVerts b S, ¬ (x ≠ j ∧ x.val % 2 ^ b = c) := by
        intro x _ ⟨hxj, hmod⟩
        rw [Nat.mod_eq_of_lt x.isLt] at hmod
        exact hxj (Fin.ext (by rw [hmod, ← hm_eq, hm_eq_j]))
      have hnil : (activeVerts b S).flatMap
          (fun m => if m ≠ j ∧ m.val % 2 ^ b = c then xOrLits b ℓ m j else []) = [] := by
        suffices hs : ∀ xs : List (Fin (2 ^ b)),
            (∀ x ∈ xs, ¬ (x ≠ j ∧ x.val % 2 ^ b = c)) →
            xs.flatMap (fun m => if m ≠ j ∧ m.val % 2 ^ b = c then xOrLits b ℓ m j else []) = [] by
          exact hs (activeVerts b S) hzero
        intro xs hzs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
            have hx0 := hzs x List.mem_cons_self
            rw [List.flatMap_cons, ih (fun y hy => hzs y (List.mem_cons_of_mem _ hy))]
            simp [hx0]
      rw [hnil]
      simp [hmj]
  dsimp only [ptrNodeClause]
  rw [hpref, hsub]
  by_cases hm_ok : m ∈ S ∧ m ≠ j
  · simp [hm_ok]
    exact mem_bopOrCNF_vertex hm_ok.1 hj hm_ok.2
  · simp [hm_ok]
    have hnot_er : m ∉ S.erase j := by
      intro hmem
      rw [Finset.mem_erase] at hmem
      exact hm_ok ⟨hmem.2, hmem.1⟩
    exact mem_bopOrCNF_forbidPtr hj hnot_er

private def emitPtrTree (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) (j : Fin (2 ^ b)) :
    Nat → (d : Nat) → d ≤ b → Nat → List (DAGResStep (bopNumVars b ℓ)) × Nat
  | base, 0, _, c => ([.axiomClause (ptrNodeClause b ℓ S j b c)], base)
  | base, d + 1, hd, c =>
      let k := b - (d + 1)
      have hk : k < b := by omega
      let resL := emitPtrTree b ℓ S j base d (by omega) c
      let resR := emitPtrTree b ℓ S j (base + resL.1.length) d (by omega) (c + 2 ^ k)
      let outC := ptrNodeClause b ℓ S j k c
      (resL.1 ++ resR.1 ++ [.resolve (yVar b ℓ j ⟨k, hk⟩) resL.2 resR.2 outC],
        base + resL.1.length + resR.1.length)

private theorem emitPtrTree_spec (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) (j : Fin (2 ^ b))
    (hj : j ∈ S) :
    ∀ (d : Nat) (hd : d ≤ b) (c : Nat), c < 2 ^ (b - d) →
      ∀ (prev : List (Clause (bopNumVars b ℓ))),
      let res := emitPtrTree b ℓ S j prev.length d hd c
      res.1.length = 2 ^ (d + 1) - 1 ∧
      prev.length ≤ res.2 ∧
      res.2 = prev.length + res.1.length - 1 ∧
      res.2 < prev.length + res.1.length ∧
      dagStepsValid (bopOrCNF b ℓ S) prev res.1 = true ∧
      getElem? (prev ++ res.1.map DAGResStep.clause) res.2 =
        some (ptrNodeClause b ℓ S j (b - d) c) ∧
      (∃ hne : res.1 ≠ [], (res.1.getLast hne).clause = ptrNodeClause b ℓ S j (b - d) c) := by
  intro d
  induction d with
  | zero =>
      intro hd c hc prev
      dsimp only [emitPtrTree]
      have hc' : c < 2 ^ b := by simpa using hc
      have hmem := ptrNodeClause_leaf_mem (b := b) (ℓ := ℓ) hj hc'
      refine ⟨rfl, Nat.le_refl _, by simp, by simp, ?_, ?_,
        ⟨List.cons_ne_nil _ _, by rw [Nat.sub_zero]; rfl⟩⟩
      · simp [dagStepsValid, DAGResStep.isValid, hmem]
      · simp [DAGResStep.clause]
  | succ d ih =>
      intro hd c hc prev
      let k := b - (d + 1)
      have hk : k < b := by omega
      have hkd : b - d = k + 1 := by omega
      have hcL : c < 2 ^ (b - d) := by
        rw [hkd, Nat.pow_succ]; exact Nat.lt_of_lt_of_le hc (Nat.le_mul_of_pos_right _ (by decide))
      have hcR : c + 2 ^ k < 2 ^ (b - d) := by
        rw [hkd, Nat.pow_succ]; have hc' : c < 2 ^ k := by simpa [k] using hc
        omega
      let resL := emitPtrTree b ℓ S j prev.length d (by omega) c
      have ihL := ih (by omega) c hcL prev
      obtain ⟨hL_len, hL_lo, hL_eq, hL_hi, hL_val, hL_get, hL_ne, hL_last⟩ := ihL
      let prevL := prev ++ resL.1.map DAGResStep.clause
      have hprevL_len : prevL.length = prev.length + resL.1.length := by simp [prevL]
      let resR := emitPtrTree b ℓ S j (prev.length + resL.1.length) d (by omega) (c + 2 ^ k)
      have ihR := ih (by omega) (c + 2 ^ k) hcR prevL
      rw [hprevL_len] at ihR
      obtain ⟨hR_len, hR_lo, hR_eq, hR_hi, hR_val, hR_get, hR_ne, hR_last⟩ := ihR
      let a₀ : Fin b := ⟨k, hk⟩
      let v := yVar b ℓ j a₀
      let cL := ptrNodeClause b ℓ S j (k + 1) c
      let cR := ptrNodeClause b ℓ S j (k + 1) (c + 2 ^ k)
      let outC := ptrNodeClause b ℓ S j k c
      have hc_lt_2k : c < 2 ^ k := by simpa [k] using hc
      let prevLR := prevL ++ resR.1.map DAGResStep.clause
      have hgetL_LR : prevLR[resL.2]? = some cL := by
        dsimp only [prevLR, cL]
        rw [List.getElem?_append_left (by simp [prevL]; omega), ← hkd]
        exact hL_get
      have hgetR_LR : prevLR[resR.2]? = some cR := by
        dsimp only [prevLR, cR]
        rw [← hkd]
        exact hR_get
      have hl_pos : ⟨v, true⟩ ∈ cL := by
        dsimp only [cL, ptrNodeClause]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨a₀, ?_, ?_⟩)
        · exact List.mem_filter.mpr ⟨List.mem_finRange a₀, decide_eq_true (by simp [a₀])⟩
        · simp [v, a₀, testBit_lt_pow_two_self hc_lt_2k]
      have hl_neg : ⟨v, false⟩ ∈ cR := by
        dsimp only [cR, ptrNodeClause]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨a₀, ?_, ?_⟩)
        · exact List.mem_filter.mpr ⟨List.mem_finRange a₀, decide_eq_true (by simp [a₀])⟩
        · simp [v, a₀, testBit_add_pow_two_self hc_lt_2k]
      have hsub_mod : ∀ (m : Fin (2 ^ b)) (x : Nat), x < 2 ^ k →
          m.val % 2 ^ (k + 1) = x ∨ m.val % 2 ^ (k + 1) = x + 2 ^ k →
          m.val % 2 ^ k = x := by
        intro m x hx hcases
        have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, by rw [Nat.pow_succ]⟩
        rw [← Nat.mod_mod_of_dvd m.val hdvd]
        rcases hcases with h1 | h2
        · rw [h1, Nat.mod_eq_of_lt hx]
        · rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      have hcL_sub : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ outC := by
        intro lt hlt
        rcases List.mem_append.mp hlt with hy | hx
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
          have ha_lt : a.val < k + 1 := of_decide_eq_true (List.mem_filter.mp ha).2
          by_cases hak : a.val < k
          · right
            refine List.mem_append_left _ (List.mem_map.mpr ⟨a, ?_, rfl⟩)
            exact List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hak⟩
          · have ha_val : a.val = k := by omega
            have haeq : a = a₀ := Fin.ext ha_val
            subst haeq; left
            simp [v, a₀, testBit_lt_pow_two_self hc_lt_2k]
        · right
          dsimp only [outC, ptrNodeClause]
          refine List.mem_append_right _ ?_
          dsimp only [subtreeXLits] at hx ⊢
          obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.mp hx
          refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
          by_cases hm_cond : m ≠ j ∧ m.val % 2 ^ (k + 1) = c
          · have hx1 : (if m ≠ j ∧ m.val % 2 ^ (k + 1) = c then xOrLits b ℓ m j else []) =
                xOrLits b ℓ m j := by split_ifs; rfl
            have hm_out : m ≠ j ∧ m.val % 2 ^ k = c :=
              ⟨hm_cond.1, hsub_mod m c hc_lt_2k (Or.inl hm_cond.2)⟩
            have hx2 : (if m ≠ j ∧ m.val % 2 ^ k = c then xOrLits b ℓ m j else []) =
                xOrLits b ℓ m j := by split_ifs; rfl
            rw [hx1] at hxm; rw [hx2]; exact hxm
          · simp [hm_cond] at hxm
      have hcR_sub : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ outC := by
        intro lt hlt
        rcases List.mem_append.mp hlt with hy | hx
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
          have ha_lt : a.val < k + 1 := of_decide_eq_true (List.mem_filter.mp ha).2
          by_cases hak : a.val < k
          · right
            refine List.mem_append_left _ (List.mem_map.mpr ⟨a, ?_, ?_⟩)
            · exact List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hak⟩
            · simp [testBit_add_pow_two_of_lt hc_lt_2k hak]
          · have ha_val : a.val = k := by omega
            have haeq : a = a₀ := Fin.ext ha_val
            subst haeq; left
            simp [v, a₀, testBit_add_pow_two_self hc_lt_2k]
        · right
          dsimp only [outC, ptrNodeClause]
          refine List.mem_append_right _ ?_
          dsimp only [subtreeXLits] at hx ⊢
          obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.mp hx
          refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
          by_cases hm_cond : m ≠ j ∧ m.val % 2 ^ (k + 1) = c + 2 ^ k
          · have hx1 : (if m ≠ j ∧ m.val % 2 ^ (k + 1) = c + 2 ^ k then xOrLits b ℓ m j else []) =
                xOrLits b ℓ m j := by split_ifs; rfl
            have hm_out : m ≠ j ∧ m.val % 2 ^ k = c :=
              ⟨hm_cond.1, hsub_mod m c hc_lt_2k (Or.inr hm_cond.2)⟩
            have hx2 : (if m ≠ j ∧ m.val % 2 ^ k = c then xOrLits b ℓ m j else []) =
                xOrLits b ℓ m j := by split_ifs; rfl
            rw [hx1] at hxm; rw [hx2]; exact hxm
          · simp [hm_cond] at hxm
      let sFin : DAGResStep (bopNumVars b ℓ) := .resolve v resL.2 resR.2 outC
      have hsFin_val : sFin.isValid (bopOrCNF b ℓ S) prevLR = true := by
        dsimp only [sFin, DAGResStep.isValid]
        rw [hgetL_LR, hgetR_LR]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨hl_pos, hl_neg⟩, fun lt h => ?_⟩, fun lt h => ?_⟩
        · rcases hcL_sub lt h with heq | hin
          · left; exact heq
          · right; exact hin
        · rcases hcR_sub lt h with heq | hin
          · left; exact heq
          · right; exact hin
      dsimp only [emitPtrTree]
      have htot_len : (resL.1 ++ resR.1 ++ [sFin]).length = 2 ^ (d + 1 + 1) - 1 := by
        rw [List.length_append, List.length_append, List.length_singleton, hL_len, hR_len]
        have hp1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
        rw [Nat.pow_succ]; omega
      have htot_val : dagStepsValid (bopOrCNF b ℓ S) prev (resL.1 ++ resR.1 ++ [sFin]) = true := by
        rw [dagStepsValid_append_local, dagStepsValid_append_local]
        have h1 : dagStepsValid (bopOrCNF b ℓ S) (prev ++ resL.1.map DAGResStep.clause) resR.1 = true :=
          hR_val
        have h2 : dagStepsValid (bopOrCNF b ℓ S)
            ((prev ++ resL.1.map DAGResStep.clause) ++ resR.1.map DAGResStep.clause) [sFin] = true := by
          simp only [dagStepsValid, Bool.and_true]; exact hsFin_val
        simp only [Bool.and_eq_true, List.map_append, ← List.append_assoc]
        exact ⟨⟨hL_val, h1⟩, h2⟩
      have htot_get : getElem? (prev ++ (resL.1 ++ resR.1 ++ [sFin]).map DAGResStep.clause)
          (prev.length + resL.1.length + resR.1.length) = some outC := by
        have hlen_prevLR : prevLR.length = prev.length + resL.1.length + resR.1.length := by
          simp [prevLR, prevL, Nat.add_assoc]
        have happ : prev ++ (resL.1 ++ resR.1 ++ [sFin]).map DAGResStep.clause = prevLR ++ [sFin.clause] := by
          simp [prevLR, prevL, List.append_assoc]
        rw [happ, ← hlen_prevLR]
        simp [sFin, outC, DAGResStep.clause]
      refine ⟨htot_len, by omega, by simp; omega, by simp; omega, htot_val,
        htot_get, ⟨by simp, by rw [List.getLast_concat]; rfl⟩⟩

private def vertexClauseAt (b ℓ : Nat) (acts : List (Fin (2 ^ b))) (k j : Nat) :
    Clause (bopNumVars b ℓ) :=
  (List.range k).flatMap fun i =>
    if i = j then []
    else xOrLits b ℓ (acts.getD i ⟨0, Nat.two_pow_pos b⟩) (acts.getD j ⟨0, Nat.two_pow_pos b⟩)

private theorem vertexClauseAt_succ_eq (b ℓ : Nat) (acts : List (Fin (2 ^ b))) (k j : Nat)
    (hj : j < k) :
    vertexClauseAt b ℓ acts (k + 1) j =
      vertexClauseAt b ℓ acts k j ++
        xOrLits b ℓ (acts.getD k ⟨0, Nat.two_pow_pos b⟩) (acts.getD j ⟨0, Nat.two_pow_pos b⟩) := by
  dsimp only [vertexClauseAt]
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  split_ifs with h
  · omega
  · rfl

private theorem vertexClauseAt_self_eq (b ℓ : Nat) (acts : List (Fin (2 ^ b))) (k : Nat) :
    vertexClauseAt b ℓ acts (k + 1) k =
      ((List.range k).flatMap fun i =>
        (List.finRange ℓ).map fun l₂ => (i, l₂)).map
        fun p => ⟨xVar b ℓ (acts.getD p.1 ⟨0, Nat.two_pow_pos b⟩)
          (acts.getD k ⟨0, Nat.two_pow_pos b⟩) p.2, true⟩ := by
  dsimp only [vertexClauseAt]
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have heq : (if k = k then ([] : Clause (bopNumVars b ℓ)) else
      xOrLits b ℓ (acts.getD k ⟨0, Nat.two_pow_pos b⟩) (acts.getD k ⟨0, Nat.two_pow_pos b⟩)) = [] := by
    simp
  rw [heq, List.append_nil, List.map_flatMap]
  dsimp only [List.flatMap]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hik : i ≠ k := by have := List.mem_range.mp hi; omega
  split_ifs with h
  · exact absurd h hik
  · rw [List.map_map]; rfl

private theorem vertexClauseAt_eq_subtreeXLits {b ℓ : Nat} {S : Finset (Fin (2 ^ b))}
    (j : Nat) (hj : j < (activeVerts b S).length) :
    vertexClauseAt b ℓ (activeVerts b S) (activeVerts b S).length j =
      subtreeXLits b ℓ S ((activeVerts b S).getD j ⟨0, Nat.two_pow_pos b⟩) 0 0 := by
  set acts := activeVerts b S
  have hnd := (activeVerts_spec b S).1
  have hacts_eq : (List.range acts.length).map (fun i => acts.getD i ⟨0, Nat.two_pow_pos b⟩) = acts := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getD_eq_getElem?_getD, h2]
  dsimp only [vertexClauseAt, subtreeXLits]
  change (List.range acts.length).flatMap _ = acts.flatMap _
  conv_rhs => rw [← hacts_eq]
  rw [List.flatMap_map]
  dsimp only [List.flatMap]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < acts.length := List.mem_range.mp hi
  have hij : acts.getD i ⟨0, Nat.two_pow_pos b⟩ ≠ acts.getD j ⟨0, Nat.two_pow_pos b⟩ ↔ i ≠ j := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
      List.getElem?_eq_getElem hj, Option.getD_some, ne_eq]
    exact not_congr (List.Nodup.getElem_inj_iff hnd)
  by_cases h : i = j
  · have hn : ¬ (acts.getD i ⟨0, Nat.two_pow_pos b⟩ ≠ acts.getD j ⟨0, Nat.two_pow_pos b⟩ ∧
        (acts.getD i ⟨0, Nat.two_pow_pos b⟩).val % 2 ^ 0 = 0) := by
      intro h'; exact (hij.mp h'.1) h
    split_ifs <;> simp_all
  · have hy : acts.getD i ⟨0, Nat.two_pow_pos b⟩ ≠ acts.getD j ⟨0, Nat.two_pow_pos b⟩ ∧
        (acts.getD i ⟨0, Nat.two_pow_pos b⟩).val % 2 ^ 0 = 0 :=
      ⟨hij.mpr h, Nat.mod_one _⟩
    split_ifs <;> simp_all

private def allPairs (k ℓ : Nat) : List (Nat × Fin ℓ) :=
  (List.range k).flatMap fun i => (List.finRange ℓ).map fun l₂ => (i, l₂)

private theorem allPairs_length (k ℓ : Nat) : (allPairs k ℓ).length = k * ℓ := by
  dsimp only [allPairs]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.length_map, List.length_finRange, ih, Nat.succ_mul]

private def emitLitPeelAux (b ℓ : Nat) (acts : List (Fin (2 ^ b))) (k j : Nat) (l₁ : Fin ℓ)
    (C' : Clause (bopNumVars b ℓ)) (curIdx : Nat) :
    (pref rest : List (Nat × Fin ℓ)) → Nat → Nat → List (DAGResStep (bopNumVars b ℓ)) × Nat
  | _, [], _, curRIdx => ([], curRIdx)
  | pref, (i, l₂) :: rest, base, curRIdx =>
      let z : Fin (2 ^ b) := ⟨0, Nat.two_pow_pos b⟩
      let v_i := acts.getD i z
      let u := acts.getD j z
      let w := acts.getD k z
      let ax := if i = j then bopAsymClause b ℓ w u l₁ l₂ else bopTransClause b ℓ v_i w u l₂ l₁
      let negC := C' ++ [⟨xVar b ℓ v_i w l₂, false⟩]
      let outC := C' ++ rest.map (fun p => ⟨xVar b ℓ (acts.getD p.1 z) w p.2, true⟩)
      let s1 : DAGResStep (bopNumVars b ℓ) := .axiomClause ax
      let s2 : DAGResStep (bopNumVars b ℓ) := .resolve (xVar b ℓ w u l₁) curIdx base negC
      let s3 : DAGResStep (bopNumVars b ℓ) := .resolve (xVar b ℓ v_i w l₂) curRIdx (base + 1) outC
      let recRes := emitLitPeelAux b ℓ acts k j l₁ C' curIdx (pref ++ [(i, l₂)]) rest (base + 3) (base + 2)
      ([s1, s2, s3] ++ recRes.1, recRes.2)

private theorem emitLitPeelAux_spec {b ℓ : Nat} {S : Finset (Fin (2 ^ b))}
    (k j : Nat) (hk_lt : k < (activeVerts b S).length) (hj_lt : j < k) (l₁ : Fin ℓ)
    (C' : Clause (bopNumVars b ℓ)) (hC'_sub : ∀ i < k, i ≠ j → ∀ l : Fin ℓ,
      ⟨xVar b ℓ ((activeVerts b S).getD i ⟨0, Nat.two_pow_pos b⟩)
        ((activeVerts b S).getD j ⟨0, Nat.two_pow_pos b⟩) l, true⟩ ∈ C')
    (curIdx : Nat) :
    ∀ (rest pref : List (Nat × Fin ℓ)) (prev : List (Clause (bopNumVars b ℓ))) (curRIdx : Nat),
      (∀ p ∈ pref ++ rest, p.1 < k) →
      (∃ cCur, prev[curIdx]? = some cCur ∧
        ⟨xVar b ℓ ((activeVerts b S).getD k ⟨0, Nat.two_pow_pos b⟩)
          ((activeVerts b S).getD j ⟨0, Nat.two_pow_pos b⟩) l₁, true⟩ ∈ cCur ∧
        (∀ lt ∈ cCur, lt = ⟨xVar b ℓ ((activeVerts b S).getD k ⟨0, Nat.two_pow_pos b⟩)
          ((activeVerts b S).getD j ⟨0, Nat.two_pow_pos b⟩) l₁, true⟩ ∨ lt ∈ C')) →
      prev[curRIdx]? = some ((if pref = [] then [] else C') ++
        rest.map (fun p => ⟨xVar b ℓ ((activeVerts b S).getD p.1 ⟨0, Nat.two_pow_pos b⟩)
          ((activeVerts b S).getD k ⟨0, Nat.two_pow_pos b⟩) p.2, true⟩)) →
      let res := emitLitPeelAux b ℓ (activeVerts b S) k j l₁ C' curIdx pref rest prev.length curRIdx
      res.1.length = 3 * rest.length ∧
      (rest ≠ [] →
        dagStepsValid (bopOrCNF b ℓ S) prev res.1 = true ∧
        prev.length ≤ res.2 ∧ res.2 < prev.length + res.1.length ∧
        getElem? (prev ++ res.1.map DAGResStep.clause) res.2 = some C' ∧
        ∃ hne : res.1 ≠ [], (res.1.getLast hne).clause = C') := by
  set acts := activeVerts b S
  have hnd := (activeVerts_spec b S).1
  have hmem := (activeVerts_spec b S).2
  let z : Fin (2 ^ b) := ⟨0, Nat.two_pow_pos b⟩
  let u := acts.getD j z
  let w := acts.getD k z
  have huS : u ∈ S := (hmem u).mp (by
    dsimp only [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _)
  have hwS : w ∈ S := (hmem w).mp (by
    dsimp only [w]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
    exact List.getElem_mem _)
  have huw : w ≠ u := by
    intro heq
    have hinj : acts[k]'hk_lt = acts[j]'(by omega) := by
      simpa [u, w, List.getD_eq_getElem?_getD, hk_lt, (by omega : j < acts.length)] using heq
    have hkj := (List.Nodup.getElem_inj_iff hnd).mp hinj
    omega
  intro rest
  induction rest with
  | nil =>
      intro pref prev curRIdx _ _ _
      exact ⟨rfl, fun h => False.elim (h rfl)⟩
  | cons hd tl ih =>
      rcases hd with ⟨i, l₂⟩
      intro pref prev curRIdx hbounds hcur hcurR
      have hi_lt : i < k := hbounds (i, l₂) (List.mem_append_right _ List.mem_cons_self)
      let v_i := acts.getD i z
      have hviS : v_i ∈ S := (hmem v_i).mp (by
        dsimp only [v_i]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _)
      have hvi_w : v_i ≠ w := by
        intro heq
        have hinj : acts[i]'(by omega) = acts[k]'hk_lt := by
          simpa [v_i, w, List.getD_eq_getElem?_getD, hk_lt, (by omega : i < acts.length)] using heq
        have hik := (List.Nodup.getElem_inj_iff hnd).mp hinj
        omega
      let ax := if i = j then bopAsymClause b ℓ w u l₁ l₂ else bopTransClause b ℓ v_i w u l₂ l₁
      have hax_mem : ax ∈ bopOrCNF b ℓ S := by
        dsimp only [ax]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          exact mem_bopOrCNF_asym hwS huS huw l₁ l₂
        · simp only [hij, ↓reduceIte]
          have hvi_u : v_i ≠ u := by
            intro heq
            have hinj : acts[i]'(by omega) = acts[j]'(by omega) := by
              simpa [v_i, u, List.getD_eq_getElem?_getD, (by omega : i < acts.length),
                (by omega : j < acts.length)] using heq
            exact hij ((List.Nodup.getElem_inj_iff hnd).mp hinj)
          exact mem_bopOrCNF_trans hviS hwS huS hvi_w huw hvi_u l₂ l₁
      let negC := C' ++ [⟨xVar b ℓ v_i w l₂, false⟩]
      let outC := C' ++ tl.map (fun p => ⟨xVar b ℓ (acts.getD p.1 z) w p.2, true⟩)
      let s1 : DAGResStep (bopNumVars b ℓ) := .axiomClause ax
      let s2 : DAGResStep (bopNumVars b ℓ) := .resolve (xVar b ℓ w u l₁) curIdx prev.length negC
      let s3 : DAGResStep (bopNumVars b ℓ) :=
        .resolve (xVar b ℓ v_i w l₂) curRIdx (prev.length + 1) outC
      let prev1 := prev ++ [ax]
      let prev2 := prev1 ++ [negC]
      let prev3 := prev2 ++ [outC]
      have hs1_val : s1.isValid (bopOrCNF b ℓ S) prev = true := by
        simp [s1, DAGResStep.isValid, hax_mem]
      obtain ⟨cCur, hcCur_p, hcCur_pos, hcCur_sub⟩ := hcur
      have hcCur_lt : curIdx < prev.length := (List.getElem?_eq_some_iff.mp hcCur_p).1
      have hcCur_get : prev1[curIdx]? = some cCur := by
        dsimp only [prev1]; rw [List.getElem?_append_left hcCur_lt]; exact hcCur_p
      have hax_get1 : prev1[prev.length]? = some ax := by
        dsimp only [prev1]; rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have hs2_val : s2.isValid (bopOrCNF b ℓ S) prev1 = true := by
        dsimp only [s2, DAGResStep.isValid]
        rw [hcCur_get, hax_get1]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨hcCur_pos, ?_⟩, fun lt h => ?_⟩, fun lt h => ?_⟩
        · dsimp only [ax]; by_cases hij : i = j <;> simp [hij, bopAsymClause, bopTransClause]
        · rcases hcCur_sub lt h with heq | hin
          · left; exact heq
          · right; exact List.mem_append_left _ hin
        · dsimp only [ax] at h
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, bopAsymClause, List.mem_cons] at h
            rcases h with rfl | rfl | hnil
            · left; rfl
            · right; refine List.mem_append_right _ ?_; simp [v_i, u, hij]
            · cases hnil
          · simp only [hij, ↓reduceIte, bopTransClause, List.mem_append, List.mem_cons] at h
            rcases h with (rfl | rfl | hnil) | hOr
            · right; exact List.mem_append_right _ (by simp)
            · left; rfl
            · cases hnil
            · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hOr
              right; exact List.mem_append_left _ (hC'_sub i hi_lt hij l)
      let tailLits : List (Lit (bopNumVars b ℓ)) :=
        tl.map (fun p => ⟨xVar b ℓ (acts.getD p.1 z) w p.2, true⟩)
      have hcurR_lt : curRIdx < prev.length := (List.getElem?_eq_some_iff.mp hcurR).1
      have hcurR_get2 : prev2[curRIdx]? = some ((if pref = [] then [] else C') ++
          ⟨xVar b ℓ v_i w l₂, true⟩ :: tailLits) := by
        dsimp only [prev2, prev1]; rw [List.append_assoc, List.getElem?_append_left hcurR_lt]
        exact hcurR
      have hneg_get2 : prev2[prev.length + 1]? = some negC := by
        dsimp only [prev2, prev1]
        rw [List.getElem?_append_right (by simp), List.length_append, List.length_singleton]
        simp
      have hs3_val : s3.isValid (bopOrCNF b ℓ S) prev2 = true := by
        dsimp only [s3, DAGResStep.isValid]
        rw [hcurR_get2, hneg_get2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨by simp, by simp [negC]⟩, fun lt h => ?_⟩, fun lt h => ?_⟩
        · simp only [List.mem_append, List.mem_cons] at h
          rcases h with hpre | rfl | htl
          · right; refine List.mem_append_left _ ?_
            split_ifs at hpre <;> simp_all
          · left; rfl
          · right; exact List.mem_append_right _ htl
        · simp only [negC, List.mem_append, List.mem_singleton] at h
          rcases h with hC | rfl
          · right; exact List.mem_append_left _ hC
          · left; rfl
      have hstep3_val : dagStepsValid (bopOrCNF b ℓ S) prev [s1, s2, s3] = true := by
        dsimp only [dagStepsValid, List.map_cons]
        have hp1 : prev ++ [s1.clause] = prev1 := rfl
        have hp2 : prev1 ++ [s2.clause] = prev2 := rfl
        simp [hs1_val, hs2_val, hs3_val, hp1, hp2]
      have hprev3_eq : prev ++ ([s1, s2, s3] : List (DAGResStep (bopNumVars b ℓ))).map
          DAGResStep.clause = prev3 := by
        simp [prev3, prev2, prev1, s1, s2, s3, DAGResStep.clause, List.append_assoc]
      have hcur_in3 : ∃ cCur', prev3[curIdx]? = some cCur' ∧
          ⟨xVar b ℓ w u l₁, true⟩ ∈ cCur' ∧ (∀ lt ∈ cCur', lt = ⟨xVar b ℓ w u l₁, true⟩ ∨ lt ∈ C') := by
        refine ⟨cCur, ?_, hcCur_pos, hcCur_sub⟩
        dsimp only [prev3, prev2, prev1]
        simp only [List.append_assoc, List.getElem?_append_left hcCur_lt]
        exact hcCur_p
      have hcurR_in3 : prev3[prev.length + 2]? = some ((if pref ++ [(i, l₂)] = [] then [] else C') ++
          tl.map (fun p => ⟨xVar b ℓ (acts.getD p.1 z) w p.2, true⟩)) := by
        have hne : pref ++ [(i, l₂)] ≠ [] := by simp
        simp only [hne, ↓reduceIte]
        dsimp only [prev3, prev2, prev1]
        rw [List.getElem?_append_right (by simp), List.length_append, List.length_append,
          List.length_singleton, List.length_singleton]
        simp [outC]
      have hlen3 : prev3.length = prev.length + 3 := by simp [prev3, prev2, prev1]
      have ih_rec := ih (pref ++ [(i, l₂)]) prev3 (prev.length + 2)
        (by simpa [List.append_assoc] using hbounds) hcur_in3 hcurR_in3
      rw [hlen3] at ih_rec
      obtain ⟨hrec_len, hrec_go⟩ := ih_rec
      dsimp only [emitLitPeelAux]
      have htot_len : ([s1, s2, s3] ++ (emitLitPeelAux b ℓ acts k j l₁ C' curIdx (pref ++ [(i, l₂)])
          tl (prev.length + 3) (prev.length + 2)).1).length = 3 * ((i, l₂) :: tl).length := by
        rw [List.length_append]; simp only [List.length_cons, List.length_nil]
        change 3 + (emitLitPeelAux b ℓ (activeVerts b S) k j l₁ C' curIdx (pref ++ [(i, l₂)])
          tl (prev.length + 3) (prev.length + 2)).1.length = 3 * (tl.length + 1)
        rw [hrec_len]; ring
      refine ⟨htot_len, fun _ => ?_⟩
      by_cases htl_nil : tl = []
      · subst htl_nil
        simp only [emitLitPeelAux, List.append_nil]
        have hget_only : getElem? (prev ++ ([s1, s2, s3] : List (DAGResStep (bopNumVars b ℓ))).map
            DAGResStep.clause) (prev.length + 2) = some C' := by
          rw [hprev3_eq]
          dsimp only [prev3, prev2, prev1]
          rw [List.getElem?_append_right (by simp), List.length_append, List.length_append,
            List.length_singleton, List.length_singleton]
          simp [outC]
        exact ⟨hstep3_val, by omega, by simp, hget_only,
          ⟨List.cons_ne_nil _ _, by simp [DAGResStep.clause]⟩⟩
      · obtain ⟨hrec_val, hrec_lo, hrec_hi, hrec_get, hrec_ne, hrec_last⟩ := hrec_go htl_nil
        refine ⟨?_, by omega, by simp; omega, ?_, ⟨by simp, ?_⟩⟩
        · rw [dagStepsValid_append_local, hstep3_val, hprev3_eq, hrec_val]; rfl
        · rw [List.map_append, ← List.append_assoc, hprev3_eq]; exact hrec_get
        · rw [List.getLast_append_of_ne_nil _ hrec_ne]; exact hrec_last

private def emitClausePeel (b ℓ : Nat) (acts : List (Fin (2 ^ b))) (k j rkIdx : Nat) :
    (remLs : List (Fin ℓ)) → Nat → Nat → List (DAGResStep (bopNumVars b ℓ)) × Nat
  | [], _, curIdx => ([], curIdx)
  | l₁ :: restLs, base, curIdx =>
      let z : Fin (2 ^ b) := ⟨0, Nat.two_pow_pos b⟩
      let u := acts.getD j z
      let w := acts.getD k z
      let C' := vertexClauseAt b ℓ acts k j ++ restLs.map (fun l => ⟨xVar b ℓ w u l, true⟩)
      let oneRes := emitLitPeelAux b ℓ acts k j l₁ C' curIdx [] (allPairs k ℓ) base rkIdx
      let recRes := emitClausePeel b ℓ acts k j rkIdx restLs (base + oneRes.1.length) oneRes.2
      (oneRes.1 ++ recRes.1, recRes.2)

private theorem emitClausePeel_spec {b ℓ : Nat} {S : Finset (Fin (2 ^ b))}
    (hℓ : 1 ≤ ℓ) (k j : Nat) (hk_pos : 1 ≤ k) (hk_lt : k < (activeVerts b S).length) (hj_lt : j < k)
    (rkIdx : Nat) :
    ∀ (remLs : List (Fin ℓ)) (prev : List (Clause (bopNumVars b ℓ))) (curIdx : Nat),
      prev[rkIdx]? = some (vertexClauseAt b ℓ (activeVerts b S) (k + 1) k) →
      prev[curIdx]? = some (vertexClauseAt b ℓ (activeVerts b S) k j ++
        remLs.map (fun l => ⟨xVar b ℓ ((activeVerts b S).getD k ⟨0, Nat.two_pow_pos b⟩)
          ((activeVerts b S).getD j ⟨0, Nat.two_pow_pos b⟩) l, true⟩)) →
      let res := emitClausePeel b ℓ (activeVerts b S) k j rkIdx remLs prev.length curIdx
      res.1.length = remLs.length * (3 * (k * ℓ)) ∧
      (remLs ≠ [] →
        dagStepsValid (bopOrCNF b ℓ S) prev res.1 = true ∧
        prev.length ≤ res.2 ∧ res.2 < prev.length + res.1.length ∧
        getElem? (prev ++ res.1.map DAGResStep.clause) res.2 =
          some (vertexClauseAt b ℓ (activeVerts b S) k j) ∧
        ∃ hne : res.1 ≠ [], (res.1.getLast hne).clause = vertexClauseAt b ℓ (activeVerts b S) k j) := by
  intro remLs
  induction remLs with
  | nil =>
      intro prev curIdx _ _
      exact ⟨by simp [emitClausePeel], fun h => False.elim (h rfl)⟩
  | cons l₁ restLs ih =>
      intro prev curIdx hrk hcur
      let acts := activeVerts b S
      let z : Fin (2 ^ b) := ⟨0, Nat.two_pow_pos b⟩
      let u := acts.getD j z
      let w := acts.getD k z
      let C' := vertexClauseAt b ℓ acts k j ++ restLs.map (fun l => ⟨xVar b ℓ w u l, true⟩)
      have hC'_sub : ∀ i < k, i ≠ j → ∀ l : Fin ℓ,
          ⟨xVar b ℓ (acts.getD i z) (acts.getD j z) l, true⟩ ∈ C' := by
        intro i hik hij l
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hik, ?_⟩)
        split_ifs with h
        · exact absurd h hij
        · exact List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩
      let cCur := vertexClauseAt b ℓ acts k j ++
        (l₁ :: restLs).map (fun l => ⟨xVar b ℓ w u l, true⟩)
      have hcur_spec : ∃ c0, prev[curIdx]? = some c0 ∧ ⟨xVar b ℓ w u l₁, true⟩ ∈ c0 ∧
          (∀ lt ∈ c0, lt = ⟨xVar b ℓ w u l₁, true⟩ ∨ lt ∈ C') := by
        refine ⟨cCur, hcur, by simp [cCur], fun lt hlt => ?_⟩
        simp only [cCur, List.map_cons, List.mem_append, List.mem_cons] at hlt
        rcases hlt with h1 | rfl | h2
        · right; exact List.mem_append_left _ h1
        · left; rfl
        · right; exact List.mem_append_right _ h2
      have hbounds : ∀ p ∈ [] ++ allPairs k ℓ, p.1 < k := by
        intro p hp
        dsimp only [List.nil_append, allPairs] at hp
        obtain ⟨i, hi, hp2⟩ := List.mem_flatMap.mp hp
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp2
        exact List.mem_range.mp hi
      have hrk' : prev[rkIdx]? = some ((if ([] : List (Nat × Fin ℓ)) = [] then [] else C') ++
          (allPairs k ℓ).map (fun p => ⟨xVar b ℓ (acts.getD p.1 z) w p.2, true⟩)) := by
        simp only [↓reduceIte, List.nil_append]
        rw [hrk, vertexClauseAt_self_eq]
        rfl
      have hpeel := emitLitPeelAux_spec k j hk_lt hj_lt l₁ C' hC'_sub curIdx
        (allPairs k ℓ) [] prev rkIdx hbounds hcur_spec hrk'
      have hpairs_ne : allPairs k ℓ ≠ [] := by
        intro hnil
        have hl : (allPairs k ℓ).length = 0 := by rw [hnil]; rfl
        rw [allPairs_length] at hl
        have hpos : 0 < k * ℓ := Nat.mul_pos hk_pos hℓ
        omega
      obtain ⟨hone_len, hone_go⟩ := hpeel
      obtain ⟨hone_val, hone_lo, hone_hi, hone_get, hone_ne, hone_last⟩ := hone_go hpairs_ne
      rw [allPairs_length] at hone_len
      let oneRes := emitLitPeelAux b ℓ acts k j l₁ C' curIdx [] (allPairs k ℓ) prev.length rkIdx
      let prev1 := prev ++ oneRes.1.map DAGResStep.clause
      have hprev1_len : prev1.length = prev.length + oneRes.1.length := by simp [prev1]
      have hrk_lt : rkIdx < prev.length := (List.getElem?_eq_some_iff.mp hrk).1
      have hrk1 : prev1[rkIdx]? = some (vertexClauseAt b ℓ acts (k + 1) k) := by
        dsimp only [prev1]; rw [List.getElem?_append_left hrk_lt]; exact hrk
      have hcur1 : prev1[oneRes.2]? = some (vertexClauseAt b ℓ acts k j ++
          restLs.map (fun l => ⟨xVar b ℓ w u l, true⟩)) := hone_get
      have ih_rec := ih prev1 oneRes.2 hrk1 hcur1
      rw [hprev1_len] at ih_rec
      obtain ⟨hrec_len, hrec_go⟩ := ih_rec
      have htot_len : (oneRes.1 ++ (emitClausePeel b ℓ acts k j rkIdx restLs
          (prev.length + oneRes.1.length) oneRes.2).1).length =
          (l₁ :: restLs).length * (3 * (k * ℓ)) := by
        rw [List.length_append, hrec_len, hone_len, List.length_cons, Nat.succ_mul]
        ring
      change (oneRes.1 ++ (emitClausePeel b ℓ acts k j rkIdx restLs
          (prev.length + oneRes.1.length) oneRes.2).1).length = _ ∧ _
      refine ⟨htot_len, fun _ => ?_⟩
      by_cases hnil : restLs = []
      · subst hnil
        simp only [emitClausePeel, List.append_nil, List.map_nil]
        simp only [C', List.map_nil, List.append_nil] at hone_val hone_lo hone_hi hone_get hone_ne hone_last
        exact ⟨hone_val, hone_lo, by omega, hone_get, hone_ne, hone_last⟩
      · obtain ⟨hrec_val, hrec_lo, hrec_hi, hrec_get, hrec_ne, hrec_last⟩ := hrec_go hnil
        dsimp only [C'] at hprev1_len hone_len hone_lo hone_hi hrec_len hrec_lo hrec_hi
        dsimp only [emitClausePeel]
        refine ⟨?_, ?_, ?_, ?_, ⟨fun h => hrec_ne (List.append_eq_nil_iff.mp h).2, ?_⟩⟩
        · rw [dagStepsValid_append_local, hone_val]; exact hrec_val
        · exact Nat.le_trans (Nat.le_add_right _ _) hrec_lo
        · rw [List.length_append, ← Nat.add_assoc]; exact hrec_hi
        · rw [List.map_append, ← List.append_assoc]; exact hrec_get
        · rw [List.getLast_append_of_ne_nil _ hrec_ne]; exact hrec_last

private def emitStage (b ℓ : Nat) (acts : List (Fin (2 ^ b))) (k rkIdx : Nat)
    (prevIdxs : List Nat) : Nat → Nat → List (DAGResStep (bopNumVars b ℓ)) × List Nat
  | _, 0 => ([], [])
  | base, j + 1 =>
      let prevRes := emitStage b ℓ acts k rkIdx prevIdxs base j
      let oneRes := emitClausePeel b ℓ acts k j rkIdx (List.finRange ℓ)
        (base + prevRes.1.length) (prevIdxs.getD j 0)
      (prevRes.1 ++ oneRes.1, prevRes.2 ++ [oneRes.2])

private theorem emitStage_spec {b ℓ : Nat} {S : Finset (Fin (2 ^ b))}
    (hℓ : 1 ≤ ℓ) (k : Nat) (hk_pos : 1 ≤ k) (hk_lt : k < (activeVerts b S).length)
    (rkIdx : Nat) (prevIdxs : List Nat) :
    ∀ (m : Nat), m ≤ k →
      ∀ (prev : List (Clause (bopNumVars b ℓ))),
        prev[rkIdx]? = some (vertexClauseAt b ℓ (activeVerts b S) (k + 1) k) →
        (∀ j < m, prev[prevIdxs.getD j 0]? = some (vertexClauseAt b ℓ (activeVerts b S) (k + 1) j)) →
        let res := emitStage b ℓ (activeVerts b S) k rkIdx prevIdxs prev.length m
        res.1.length = m * (3 * k * ℓ ^ 2) ∧
        res.2.length = m ∧
        dagStepsValid (bopOrCNF b ℓ S) prev res.1 = true ∧
        (∀ j < m,
          getElem? (prev ++ res.1.map DAGResStep.clause) (res.2.getD j 0) =
            some (vertexClauseAt b ℓ (activeVerts b S) k j)) ∧
        (∀ i < prev.length,
          getElem? (prev ++ res.1.map DAGResStep.clause) i = prev[i]?) ∧
        (m = 1 → ∃ hne : res.1 ≠ [],
          (res.1.getLast hne).clause = vertexClauseAt b ℓ (activeVerts b S) k 0) := by
  intro m
  induction m with
  | zero =>
      intro _ prev _ _
      exact ⟨by simp [emitStage], rfl, by simp [emitStage, dagStepsValid],
        fun j hj => by omega, fun i _ => by simp [emitStage], fun h => by cases h⟩
  | succ m ih =>
      intro hm prev hrk hprev
      obtain ⟨hp_len, hp_idlen, hp_val, hp_gets, hp_pres, _⟩ :=
        ih (Nat.le_of_lt hm) prev hrk (fun j hj => hprev j (by omega))
      let resP := emitStage b ℓ (activeVerts b S) k rkIdx prevIdxs prev.length m
      let prev1 := prev ++ resP.1.map DAGResStep.clause
      have hprev1_len : prev1.length = prev.length + resP.1.length := by simp [prev1]
      have hrk_lt : rkIdx < prev.length := (List.getElem?_eq_some_iff.mp hrk).1
      have hrk1 : prev1[rkIdx]? = some (vertexClauseAt b ℓ (activeVerts b S) (k + 1) k) := by
        rw [hp_pres rkIdx hrk_lt]; exact hrk
      have hcur_lt : prevIdxs.getD m 0 < prev.length :=
        (List.getElem?_eq_some_iff.mp (hprev m (Nat.lt_succ_self m))).1
      have hcur1 : prev1[prevIdxs.getD m 0]? =
          some (vertexClauseAt b ℓ (activeVerts b S) k m ++
            (List.finRange ℓ).map (fun l =>
              ⟨xVar b ℓ ((activeVerts b S).getD k ⟨0, Nat.two_pow_pos b⟩)
                ((activeVerts b S).getD m ⟨0, Nat.two_pow_pos b⟩) l, true⟩)) := by
        rw [hp_pres _ hcur_lt, hprev m (Nat.lt_succ_self m),
          vertexClauseAt_succ_eq _ _ _ _ _ hm]
        rfl
      have hpeel := emitClausePeel_spec hℓ k m hk_pos hk_lt hm rkIdx (List.finRange ℓ) prev1
        (prevIdxs.getD m 0) hrk1 hcur1
      rw [hprev1_len] at hpeel
      have hfr_ne : List.finRange ℓ ≠ [] := by
        intro hnil; have hl : (List.finRange ℓ).length = 0 := by rw [hnil]; rfl
        rw [List.length_finRange] at hl; omega
      obtain ⟨ho_len, ho_go⟩ := hpeel
      obtain ⟨ho_val, ho_lo, ho_hi, ho_get, ho_ne, ho_last⟩ := ho_go hfr_ne
      rw [List.length_finRange] at ho_len
      let resO := emitClausePeel b ℓ (activeVerts b S) k m rkIdx (List.finRange ℓ)
        (prev.length + resP.1.length) (prevIdxs.getD m 0)
      dsimp only [emitStage]
      have htot_len : (resP.1 ++ resO.1).length = (m + 1) * (3 * k * ℓ ^ 2) := by
        rw [List.length_append, hp_len, ho_len, Nat.succ_mul]
        ring
      refine ⟨htot_len, by simp [hp_idlen], ?_, fun j hj => ?_, fun i hi => ?_, fun hm1 => ?_⟩
      · rw [dagStepsValid_append_local, hp_val]; exact ho_val
      · by_cases hjm : j < m
        · have hgetL := hp_gets j hjm
          have hltL : resP.2.getD j 0 < prev1.length := (List.getElem?_eq_some_iff.mp hgetL).1
          have hidx_eq : (resP.2 ++ [resO.2]).getD j 0 = resP.2.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hp_idlen]; exact hjm),
              ← List.getD_eq_getElem?_getD]
          rw [hidx_eq, List.map_append, ← List.append_assoc, List.getElem?_append_left hltL]
          exact hgetL
        · have hjeq : j = m := by omega
          subst hjeq
          have hidx_eq : (resP.2 ++ [resO.2]).getD j 0 = resO.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hp_idlen]),
              hp_idlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hidx_eq, List.map_append, ← List.append_assoc]
          exact ho_get
      · rw [List.map_append, ← List.append_assoc, List.getElem?_append_left (by simp; omega)]
        exact hp_pres i hi
      · have hm0 : m = 0 := by omega
        subst hm0
        have hp_nil : resP.1 = [] := by simp [resP, emitStage]
        refine ⟨by rw [hp_nil, List.nil_append]; exact ho_ne, ?_⟩
        rw [List.getLast_append_of_ne_nil _ ho_ne]
        exact ho_last

private def sum3Sq : Nat → Nat
  | 0 => 0
  | k + 1 => sum3Sq k + 3 * (k + 1) ^ 2

private theorem sum3Sq_le_cube (k : Nat) : sum3Sq k ≤ (k + 1) ^ 3 := by
  induction k with
  | zero => simp [sum3Sq]
  | succ k ih =>
      dsimp only [sum3Sq]
      have hid : (k + 1 + 1) ^ 3 = (k + 1) ^ 3 + 3 * (k + 1) ^ 2 + 3 * k + 4 := by ring
      omega

private def emitStalmarckDown (b ℓ : Nat) (acts : List (Fin (2 ^ b))) :
    (k : Nat) → Nat → List Nat → List (DAGResStep (bopNumVars b ℓ)) × Nat
  | 0, _, prevIdxs => ([], prevIdxs.getD 0 0)
  | 1, base, prevIdxs =>
      let res := emitStage b ℓ acts 1 (prevIdxs.getD 1 0) prevIdxs base 1
      (res.1, res.2.getD 0 0)
  | k' + 2, base, prevIdxs =>
      let k := k' + 2
      let s1 := emitStage b ℓ acts k (prevIdxs.getD k 0) prevIdxs base k
      let s2 := emitStalmarckDown b ℓ acts (k' + 1) (base + s1.1.length) s1.2
      (s1.1 ++ s2.1, s2.2)

private theorem emitStalmarckDown_spec {b ℓ : Nat} {S : Finset (Fin (2 ^ b))} (hℓ : 1 ≤ ℓ) :
    ∀ (k : Nat), 1 ≤ k → k < (activeVerts b S).length →
      ∀ (prev : List (Clause (bopNumVars b ℓ))) (prevIdxs : List Nat),
        (∀ j ≤ k, prev[prevIdxs.getD j 0]? = some (vertexClauseAt b ℓ (activeVerts b S) (k + 1) j)) →
        let res := emitStalmarckDown b ℓ (activeVerts b S) k prev.length prevIdxs
        res.1.length = sum3Sq k * ℓ ^ 2 ∧
        dagStepsValid (bopOrCNF b ℓ S) prev res.1 = true ∧
        ∃ hne : res.1 ≠ [], (res.1.getLast hne).clause = [] := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k' ih =>
      intro _ hk_lt prev prevIdxs hprev
      cases k' with
      | zero =>
          have hst := emitStage_spec hℓ 1 (Nat.le_refl 1) hk_lt (prevIdxs.getD 1 0) prevIdxs 1
            (Nat.le_refl 1) prev (hprev 1 (Nat.le_refl 1)) (fun j hj => hprev j (by omega))
          obtain ⟨hlen, _, hval, _, _, hlast1⟩ := hst
          obtain ⟨hne, hlast⟩ := hlast1 rfl
          have hnil : vertexClauseAt b ℓ (activeVerts b S) 1 0 = [] := by
            simp [vertexClauseAt]
          dsimp only [emitStalmarckDown]
          refine ⟨by rw [hlen]; simp [sum3Sq], hval, hne, ?_⟩
          rwa [hnil] at hlast
      | succ k'' =>
          let k := k'' + 2
          have hk_pos : 1 ≤ k := by omega
          have hst := emitStage_spec hℓ k hk_pos hk_lt (prevIdxs.getD k 0) prevIdxs k
            (Nat.le_refl k) prev (hprev k (Nat.le_refl k)) (fun j hj => hprev j (by omega))
          obtain ⟨hlen1, _, hval1, hgets1, _, _⟩ := hst
          let s1 := emitStage b ℓ (activeVerts b S) k (prevIdxs.getD k 0) prevIdxs prev.length k
          let prev1 := prev ++ s1.1.map DAGResStep.clause
          have hprev1_len : prev1.length = prev.length + s1.1.length := by simp [prev1]
          have hih := ih (by omega) (by omega) prev1 s1.2 (fun j hj => hgets1 j (by omega))
          rw [hprev1_len] at hih
          obtain ⟨hlen2, hval2, hne2, hlast2⟩ := hih
          dsimp only [emitStalmarckDown]
          refine ⟨?_, ?_, fun hnil => hne2 (List.append_eq_nil_iff.mp hnil).2, ?_⟩
          · rw [List.length_append, hlen2, hlen1]
            calc k * (3 * k * ℓ ^ 2) + sum3Sq (k'' + 1) * ℓ ^ 2
                = (sum3Sq (k'' + 1) + 3 * (k'' + 1 + 1) ^ 2) * ℓ ^ 2 := by
                  dsimp only [k]; ring
              _ = sum3Sq (k'' + 1 + 1) * ℓ ^ 2 := rfl
          · rw [dagStepsValid_append_local, hval1]; exact hval2
          · rw [List.getLast_append_of_ne_nil _ hne2]; exact hlast2

private def emitAllPtrTrees (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) :
    List (Fin (2 ^ b)) → Nat → List (DAGResStep (bopNumVars b ℓ)) × List Nat
  | [], _ => ([], [])
  | j :: js, base =>
      let tRes := emitPtrTree b ℓ S j base b (Nat.le_refl b) 0
      let restRes := emitAllPtrTrees b ℓ S js (base + tRes.1.length)
      (tRes.1 ++ restRes.1, tRes.2 :: restRes.2)

private theorem emitAllPtrTrees_spec (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) :
    ∀ (js : List (Fin (2 ^ b))), (∀ j ∈ js, j ∈ S) →
      ∀ (prev : List (Clause (bopNumVars b ℓ))),
      let res := emitAllPtrTrees b ℓ S js prev.length
      res.1.length = js.length * (2 ^ (b + 1) - 1) ∧
      res.2.length = js.length ∧
      dagStepsValid (bopOrCNF b ℓ S) prev res.1 = true ∧
      ∀ k < js.length,
        getElem? (prev ++ res.1.map DAGResStep.clause) (res.2.getD k 0) =
          some (subtreeXLits b ℓ S (js.getD k ⟨0, Nat.two_pow_pos b⟩) 0 0) := by
  intro js
  induction js with
  | nil =>
      intro _ prev
      exact ⟨by simp [emitAllPtrTrees], rfl, by simp [emitAllPtrTrees, dagStepsValid],
        fun k hk => by simp at hk⟩
  | cons j js ih =>
      intro hsub prev
      have hjS : j ∈ S := hsub j List.mem_cons_self
      have htree := emitPtrTree_spec b ℓ S j hjS b (Nat.le_refl b) 0
        (by simp) prev
      obtain ⟨ht_len, _, _, _, ht_val, ht_get, _, _⟩ := htree
      let tRes := emitPtrTree b ℓ S j prev.length b (Nat.le_refl b) 0
      let prev1 := prev ++ tRes.1.map DAGResStep.clause
      have hprev1_len : prev1.length = prev.length + tRes.1.length := by simp [prev1]
      have hrest := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) prev1
      rw [hprev1_len] at hrest
      obtain ⟨hr_len, hr_idlen, hr_val, hr_gets⟩ := hrest
      dsimp only [emitAllPtrTrees]
      refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
      · change (tRes.1 ++ (emitAllPtrTrees b ℓ S js (prev.length + tRes.1.length)).1).length = _
        rw [List.length_append, hr_len, ht_len, List.length_cons, Nat.succ_mul]
        omega
      · change (tRes.2 :: (emitAllPtrTrees b ℓ S js (prev.length + tRes.1.length)).2).length =
          (j :: js).length
        simp only [List.length_cons, hr_idlen]
      · rw [dagStepsValid_append_local, ht_val]; exact hr_val
      · cases k with
        | zero =>
            have ht_get' : prev1[tRes.2]? = some (subtreeXLits b ℓ S j 0 0) := by
              simpa [tRes, ptrNodeClause, yPrefixClause] using ht_get
            have hlt1 : tRes.2 < prev1.length := (List.getElem?_eq_some_iff.mp ht_get').1
            rw [List.getD_cons_zero, List.getD_cons_zero, List.map_append, ← List.append_assoc,
              List.getElem?_append_left hlt1]
            exact ht_get'
        | succ k' =>
            have hk' : k' < js.length := by simp at hk; omega
            simpa [List.map_append, ← List.append_assoc] using hr_gets k' hk'

/-- **Explicit Stålmarck `DAGResProof` Upper Bound for Repaired `bopOrCNF b ℓ S`
(`bopOrCNF_dagRes_ub`):**
For every `b ℓ : Nat` and nonempty active set `S : Finset (Fin (2 ^ b))`, `bopOrCNF b ℓ S` admits
a constructive general DAG Resolution refutation of size at most
`2 * (2 ^ b) ^ 2 + (2 ^ b) ^ 3 * ℓ ^ 2 + (2 ^ b) ^ 2 * ℓ`. -/
theorem bopOrCNF_dagRes_ub (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) (hS : S.Nonempty) :
    ∃ π : DAGResProof (bopOrCNF b ℓ S),
      π.size ≤ 2 * (2 ^ b) ^ 2 + (2 ^ b) ^ 3 * ℓ ^ 2 + (2 ^ b) ^ 2 * ℓ := by
  let acts := activeVerts b S
  have hmem := (activeVerts_spec b S).2
  have hnd := (activeVerts_spec b S).1
  have hacts_len_le : acts.length ≤ 2 ^ b := by
    dsimp only [acts, activeVerts]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hm_pos : 1 ≤ acts.length := by
    obtain ⟨j₀, hj₀⟩ := hS
    exact List.length_pos_of_mem ((hmem j₀).mpr hj₀)
  by_cases htriv : acts.length = 1 ∨ ℓ = 0
  · let j₀ := acts.getD 0 ⟨0, Nat.two_pow_pos b⟩
    have hj₀ : j₀ ∈ S := (hmem j₀).mp (by
      dsimp only [j₀]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_pos]
      exact List.getElem_mem _)
    have htree := emitPtrTree_spec b ℓ S j₀ hj₀ b (Nat.le_refl b) 0 (by simp) []
    obtain ⟨ht_len, _, _, _, ht_val, _, ht_ne, ht_last⟩ := htree
    have hnode_nil : ptrNodeClause b ℓ S j₀ (b - b) 0 = [] := by
      rw [Nat.sub_self]
      dsimp only [ptrNodeClause, yPrefixClause]
      have hpref0 : ((List.finRange b).filter (fun a => decide (a.val < 0))).map
          (fun a => (⟨yVar b ℓ j₀ a, !(Nat.testBit 0 a.val)⟩ : Lit (bopNumVars b ℓ))) = [] := by
        have hf0 : (List.finRange b).filter (fun a => decide (a.val < 0)) = [] := by
          rw [List.filter_eq_nil_iff]; intro a _; simp
        rw [hf0, List.map_nil]
      rw [hpref0, List.nil_append]
      rcases htriv with h1 | hℓ0
      · dsimp only [subtreeXLits]
        have hacts1 : acts = [j₀] := by
          cases h : acts with
          | nil => rw [h] at hm_pos; simp at hm_pos
          | cons x xs =>
              have hxs : xs = [] := by
                have hl : (x :: xs).length = 1 := h ▸ h1
                simp only [List.length_cons] at hl
                exact List.eq_nil_of_length_eq_zero (by omega)
              subst hxs; simp [j₀, h]
        change (acts.flatMap fun m => if m ≠ j₀ ∧ m.val % 2 ^ 0 = 0 then xOrLits b ℓ m j₀ else []) = []
        rw [hacts1]; simp
      · subst hℓ0
        dsimp only [subtreeXLits]
        induction (activeVerts b S) with
        | nil => rfl
        | cons x xs ih =>
            rw [List.flatMap_cons, ih]
            simp [xOrLits]
    rw [hnode_nil] at ht_last
    refine ⟨⟨(emitPtrTree b ℓ S j₀ 0 b (Nat.le_refl b) 0).1, ht_val, ht_ne, ht_last⟩, ?_⟩
    dsimp only [DAGResProof.size]
    change (emitPtrTree b ℓ S j₀ ([] : List (Clause (bopNumVars b ℓ))).length b (Nat.le_refl b) 0).1.length ≤ _
    rw [ht_len]
    have h2n : 2 ^ (b + 1) - 1 ≤ 2 * (2 ^ b) ^ 2 := by
      have hn1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
      calc 2 ^ (b + 1) - 1 ≤ 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
        _ = 2 * (2 ^ b * 1) := by ring
        _ ≤ 2 * (2 ^ b * 2 ^ b) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hn1)
        _ = 2 * (2 ^ b) ^ 2 := by rw [pow_two]
    exact le_trans h2n (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · have hm2 : 2 ≤ acts.length := by omega
    have hℓ1 : 1 ≤ ℓ := by omega
    have htrees := emitAllPtrTrees_spec b ℓ S acts (fun j hj => (hmem j).mp hj) []
    obtain ⟨hts_len, _, hts_val, hts_gets⟩ := htrees
    let sA := emitAllPtrTrees b ℓ S acts ([] : List (Clause (bopNumVars b ℓ))).length
    let prevA := [] ++ sA.1.map DAGResStep.clause
    let k := acts.length - 1
    have hk_pos : 1 ≤ k := by omega
    have hk_lt : k < acts.length := by omega
    have hk1 : k + 1 = acts.length := by omega
    have hst := emitStalmarckDown_spec hℓ1 k hk_pos hk_lt prevA sA.2 (fun j hj => by
      have hj' : j < acts.length := by omega
      rw [hk1, vertexClauseAt_eq_subtreeXLits j hj']
      exact hts_gets j hj')
    obtain ⟨hsB_len, hsB_val, hsB_ne, hsB_last⟩ := hst
    let sB := emitStalmarckDown b ℓ acts k prevA.length sA.2
    have htot_val : dagStepsValid (bopOrCNF b ℓ S) [] (sA.1 ++ sB.1) = true := by
      rw [dagStepsValid_append_local, hts_val]; exact hsB_val
    have htot_ne : sA.1 ++ sB.1 ≠ [] := by
      intro hnil; rw [List.append_eq_nil_iff] at hnil; exact hsB_ne hnil.2
    have htot_last : ((sA.1 ++ sB.1).getLast htot_ne).clause = [] := by
      rw [List.getLast_append_of_ne_nil _ hsB_ne]; exact hsB_last
    refine ⟨⟨sA.1 ++ sB.1, htot_val, htot_ne, htot_last⟩, ?_⟩
    dsimp only [DAGResProof.size]
    rw [List.length_append, hts_len]
    have hsB_len' : sB.1.length = sum3Sq k * ℓ ^ 2 := by simpa [sB, prevA] using hsB_len
    rw [hsB_len']
    have hA_le : acts.length * (2 ^ (b + 1) - 1) ≤ 2 * (2 ^ b) ^ 2 := by
      calc acts.length * (2 ^ (b + 1) - 1) ≤ (2 ^ b) * (2 ^ (b + 1)) :=
            Nat.mul_le_mul hacts_len_le (Nat.sub_le _ _)
        _ = 2 * (2 ^ b) ^ 2 := by rw [Nat.pow_succ]; ring
    have hB_le : sum3Sq k * ℓ ^ 2 ≤ (2 ^ b) ^ 3 * ℓ ^ 2 := by
      have hk3 : sum3Sq k ≤ (2 ^ b) ^ 3 :=
        le_trans (sum3Sq_le_cube k) (Nat.pow_le_pow_left (by omega) 3)
      exact Nat.mul_le_mul_right _ hk3
    omega

/-- Unconditional unsatisfiability of `bopOrCNF b ℓ S` for every `b ℓ : Nat` and nonempty
`S : Finset (Fin (2 ^ b))`. -/
theorem bopOrCNF_unsat (b ℓ : Nat) (S : Finset (Fin (2 ^ b))) (hS : S.Nonempty) :
    (bopOrCNF b ℓ S).Unsatisfiable := by
  obtain ⟨π, _⟩ := bopOrCNF_dagRes_ub b ℓ S hS
  exact dagRes_sound π

/-- **Polynomial-Size `PCR_{0,1}` Refutation of `bopOrCNF b ℓ S` Across Every Field `F`
(`bopOrCNF_pcr_poly_ub`):**
Via `pcr_p_simulates_dagRes`, every `bopOrCNF b ℓ S` (`S.Nonempty`) admits an explicit `PCRProof F`
of monomial size polynomial in `n = 2 ^ b` and `ℓ` over **every** `[Field F]`. -/
theorem bopOrCNF_pcr_poly_ub (F : Type) [Field F] :
    ∃ c k : Nat, 1 ≤ c ∧ ∀ (b ℓ : Nat) (S : Finset (Fin (2 ^ b))), S.Nonempty →
      ∃ π : PCRProof F (bopOrCNF b ℓ S),
        π.size ≤ c * ((2 * (2 ^ b) ^ 2 + (2 ^ b) ^ 3 * ℓ ^ 2 + (2 ^ b) ^ 2 * ℓ) +
          cnfSize (bopOrCNF b ℓ S) + bopNumVars b ℓ + 2) ^ k := by
  obtain ⟨c, k, hsim⟩ := pcr_p_simulates_dagRes F
  refine ⟨max c 1, k, le_max_right _ _, fun b ℓ S hS => ?_⟩
  obtain ⟨π_dag, hdag_sz⟩ := bopOrCNF_dagRes_ub b ℓ S hS
  obtain ⟨π', hsz⟩ := hsim π_dag
  refine ⟨π', le_trans hsz ?_⟩
  change c * (DAGResProof.size π_dag + cnfSize (bopOrCNF b ℓ S) + bopNumVars b ℓ + 2) ^ k ≤ _
  exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (by omega) _)

end BOPStalmarckDAGResAndPCR

end PNP.FourierBasisBOPCore
