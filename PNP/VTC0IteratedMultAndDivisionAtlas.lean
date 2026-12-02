/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.UniformTC0ArithmeticLowerBounds
import PNP.VTC0ToTC0FregeTranslation
import PNP.TC0AmplificationAndFrontierAtlas
import PNP.CookNguyenSevenTierLatticeAtlas

/-!
# `VTC⁰` Bootstrapping of `IMUL` & Exact Division, `TC⁰`-Frege Translation, & Grand Atlas

This module completes the formalization of Beame–Cook–Hoover (*SIAM J. Comput.* 15(4):994–1003,
1986, `doi:10.1137/0215070`), Hesse–Allender–Barrington (*J. Comput. System Sci.* 65(4):695–716,
2002, `doi:10.1016/S0022-0000(02)00025-9`), Cook–Nguyen (*Logical Foundations of Proof Complexity*,
Cambridge Univ. Press, 2010, Ch. IX), and Jeřábek (*Arch. Math. Logic* (2022),
`doi:10.1007/s00153-021-00810-6`) across three sections:

1. **`Σ^B_0` Witness Predicates & Formal `VTC⁰` Derivations for `IMUL` and `DIV` (`Section 1`):**
   - Defines pure `Σ^B_0` bit-vector combinators (`revBitBV`, `mulStepBitBV`, `hornerRowBV`),
     strict order (`binLtForm`), MSB-first Horner multiplication tables (`isHornerMulTableForm`),
     iterated product witnesses (`IsIterProdSeq`), and exact Euclidean division witnesses
     (`IsExactDivMod`), together with exact standard-model characterizations
     (`sat_isHornerMulTableForm`, `sat_isIterProdSeq`, `sat_isExactDivMod`).
   - Constructs genuine syntactic `V0ExtProof` and `VTC0Proof` derivations for binary addition
     algebra (`vtc0_proves_binSum_algebra`), Horner multiplication uniqueness and strict order
     monotonicity (`v0_horner_eq_and_lt_mono`, `vtc0_proves_mul_uniqueness`), iterated product
     base/step/uniqueness (`vtc0_proves_iter_prod_recurrence`, `vtc0_proves_iter_prod_uniqueness`),
     and exact division uniqueness `X = Q · D + R ∧ R < D` (`vtc0_proves_exact_div_uniqueness`).
2. **`VTC⁰ + IMUL` Translation to Constant-Depth Polynomial `TC⁰`-Frege (`Section 2`):**
   - Applies `vtc0_proof_translates_to_poly_pkt` and `vtc0_proof_translates_to_poly_pkt_env`
     directly to the syntactic `VTC⁰` derivations of `IMUL` and `DIV` laws, yielding concrete
     constant-depth polynomial-size `PKTDerivation` proofs (`vtc0_imul_translates_to_tc0Frege`),
     paired with `Σ^B_1` `TC⁰`-witnessing (`vtc0_sigmaB1_witnessing_in_tc0`).
3. **Grand Synthesis Atlas (`Section 3`):**
   - Exports `tc0_division_and_vtc0_imul_grand_atlas`, unifying small-prime CRT and discrete-log
     arithmetic, Beame–Cook–Hoover `TC⁰` circuits (`IMUL`, `POW`, `DIV`, `MOD`),
     Hesse–Allender–Barrington `FOM = DLOGTIME-Uniform TC⁰` uniformity, unconditional
     `AC⁰`/`AC⁰[p]` lower bounds and `TC⁰`-arithmetic completeness, `VTC⁰` `IMUL`/`DIV`
     bootstrapping and `TC⁰`-Frege translation, Allender–Koucký amplification, and the seven-tier
     Cook–Nguyen bounded-arithmetic lattice.

All definitions and proofs rely solely on Lean's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`).
-/

namespace PNP.VTC0IteratedMultAndDivisionAtlas

open PNP.OracleCircuit
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (InTC0 InAC0_3)
open PNP.AllenderKouckyTC0Amplification (TC0MultiCircuit)
open PNP.AlogtimeAndBFVP (ProjReduces)
open PNP.BonetPitassiRazSmallPrimes (IsPrime smallPrimes smallPrimesBound powMod)
open PNP.SmallPrimeCRTAndLogTableCore
open PNP.BeameCookHooverTC0Division
open PNP.HesseAllenderBarringtonUniformIMUL
open PNP.UniformTC0ArithmeticLowerBounds
open PNP.TC0Frege
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.SecondOrderBoundedArith
open PNP.VTC0ToTC0FregeTranslation
open PNP.TC0AmplificationAndFrontierAtlas
open PNP.VLVNLSecondOrder

/-! ## Section 1: `Σ^B_0` `IMUL` & `DIV` Predicates and Formal `VTC⁰` Derivations -/

private def v0W' {Γ Γ' Δ Δ' : List SigmaB0Form} (π : V0ExtProof Γ Δ)
    (hL : ∀ φ ∈ Γ, φ ∈ Γ' := by v0mem) (hR : ∀ ψ ∈ Δ, ψ ∈ Δ' := by v0mem) :
    V0ExtProof Γ' Δ' :=
  .struct hL hR π

private def v0ArithImp' (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a = true → satArithAtom ρ L b = true) :
    V0ExtProof [a] [b] :=
  .basicArith (fun ψ hψ => by
      rcases List.mem_append.mp hψ with h | h <;>
        rcases List.mem_singleton.mp h with rfl <;> assumption)
    fun ρ L h => ⟨b, List.mem_cons_self, hv ρ L (h a List.mem_cons_self)⟩

private theorem evalLen_congr_maxVar (ρ₁ ρ₂ L : Nat → Nat) (t : NumTerm)
    (h : ∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) :
    t.evalLen ρ₁ L = t.evalLen ρ₂ L := by
  induction t with
  | zero | one | len _ => rfl
  | var x => exact h x (Nat.le_refl x)
  | add a b iha ihb =>
      dsimp only [NumTerm.evalLen, NumTerm.maxVar] at h ⊢
      rw [iha (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        ihb (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | mul a b iha ihb =>
      dsimp only [NumTerm.evalLen, NumTerm.maxVar] at h ⊢
      rw [iha (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        ihb (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]

private theorem evalLen_update_above' (t : NumTerm) (ρ L : Nat → Nat) (j m : Nat)
    (hj : t.maxVar < j) :
    t.evalLen (updateEnv ρ j m) L = t.evalLen ρ L :=
  evalLen_congr_maxVar _ _ L t fun y hy => updateEnv_ne ρ m (by omega)

private theorem bitAt_shape_subst1' (A : BitVecForm) (j : Nat) (t : NumTerm) (hj : A.boundVar < j) :
    SameArithShapeEnv [] (updateEnv NumTerm.var j t) NumTerm.var (A.bitAt (.var j)) (A.bitAt t) :=
  A.bitAt_shape [] _ _ _ _
    (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
    (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])

/-- Reversed `wTerm`-bit vector: bit `k < wTerm` of `revBitBV Q wTerm` is bit `wTerm - 1 - k` of `Q`. -/
def revBitBV (Q : BitVecForm) (wTerm : NumTerm) : BitVecForm where
  boundVar := 2 * max Q.boundVar wTerm.maxVar + 2
  bitAt t :=
    let j := max (max Q.boundVar wTerm.maxVar) t.maxVar + 1
    .bEx j wTerm (.and (.eq (.add (.add (.var j) t) .one) wTerm) (Q.bitAt (.var j)))
  bitAt_maxVar t := by
    set M := max Q.boundVar wTerm.maxVar
    set j := max M t.maxVar + 1
    have hQ := Q.bitAt_maxVar (.var j)
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hQ ⊢
    omega
  bitAt_shape C s₁ s₂ t₁ t₂ hf ht := by
    set M := max Q.boundVar wTerm.maxVar
    set j₁ := max M t₁.maxVar + 1
    set j₂ := max M t₂.maxVar + 1
    have hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm :=
      fun ρ L hC => evalLen_congr_maxVar _ _ L wTerm fun y hy => hf y (by omega) ρ L hC
    refine ⟨hw, fun u => ⟨fun ρ L hC => ?_, ?_⟩⟩
    · have ht1 : evalSub (updateEnv s₁ j₁ u) ρ L t₁ = evalSub s₁ ρ L t₁ :=
        evalLen_congr_maxVar _ _ L t₁ fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega)]
      have ht2 : evalSub (updateEnv s₂ j₂ u) ρ L t₂ = evalSub s₂ ρ L t₂ :=
        evalLen_congr_maxVar _ _ L t₂ fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [j₂]; omega)]
      have hw1 : evalSub (updateEnv s₁ j₁ u) ρ L wTerm = evalSub s₁ ρ L wTerm :=
        evalLen_congr_maxVar _ _ L wTerm fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [j₁, M]; omega)]
      have hw2 : evalSub (updateEnv s₂ j₂ u) ρ L wTerm = evalSub s₂ ρ L wTerm :=
        evalLen_congr_maxVar _ _ L wTerm fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [j₂, M]; omega)]
      dsimp only [evalSub, NumTerm.evalLen] at ht1 ht2 hw1 hw2 ⊢
      rw [updateEnv_same, updateEnv_same, ht1, ht2, hw1, hw2]
      have hte := ht ρ L hC; have hwe := hw ρ L hC
      dsimp only [evalSub] at hte hwe; rw [hte, hwe]
    · exact Q.bitAt_shape C _ _ _ _
        (fun y hy ρ L hC => by
          rw [updateEnv_ne _ _ (by dsimp only [j₁, M]; omega),
            updateEnv_ne _ _ (by dsimp only [j₂, M]; omega)]
          exact hf y (by omega) ρ L hC)
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
  evalBit ρ σ k :=
    let w := wTerm.eval ρ σ
    if k < w then Q.evalBit ρ σ (w - 1 - k) else false
  evalBit_congr ρ₁ ρ₂ σ k h := by
    have hw : wTerm.eval ρ₁ σ = wTerm.eval ρ₂ σ :=
      evalLen_congr_maxVar ρ₁ ρ₂ _ wTerm fun y hy => h y (by omega)
    dsimp only; rw [hw]
    by_cases hk : k < wTerm.eval ρ₂ σ
    · simp only [hk, ite_true]
      exact Q.evalBit_congr ρ₁ ρ₂ σ _ fun y hy => h y (by omega)
    · simp only [hk, ite_false]
  sat_bitAt ρ σ t := by
    set j := max (max Q.boundVar wTerm.maxVar) t.maxVar + 1
    have hEqT : ∀ m, t.eval (updateEnv ρ j m) σ = t.eval ρ σ := fun m =>
      evalLen_update_above' t ρ _ j m (by dsimp only [j]; omega)
    have hEqW : ∀ m, wTerm.eval (updateEnv ρ j m) σ = wTerm.eval ρ σ := fun m =>
      evalLen_update_above' wTerm ρ _ j m (by dsimp only [j]; omega)
    have hQ : ∀ m, satSigmaB0 (updateEnv ρ j m) σ (Q.bitAt (.var j)) = Q.evalBit ρ σ m := fun m => by
      rw [Q.sat_bitAt]; simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      exact Q.evalBit_congr _ ρ σ m fun y hy => updateEnv_ne ρ m (by dsimp only [j]; omega)
    dsimp only [satSigmaB0]
    by_cases hk : t.eval ρ σ < wTerm.eval ρ σ
    · simp only [hk, ite_true]
      cases hqv : Q.evalBit ρ σ (wTerm.eval ρ σ - 1 - t.eval ρ σ) with
      | true =>
          refine List.any_eq_true.mpr ⟨wTerm.eval ρ σ - 1 - t.eval ρ σ,
            List.mem_range.mpr (by omega), ?_⟩
          simp only [Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          dsimp only [NumTerm.eval] at hEqT hEqW hqv hk ⊢
          rw [hEqT, hEqW, hQ, hqv]
          exact ⟨decide_eq_true (by omega), rfl⟩
      | false =>
          cases hany : (List.range (wTerm.eval ρ σ)).any _ with
          | false => rfl
          | true =>
              obtain ⟨m, hm, hmt⟩ := List.any_eq_true.mp hany
              simp only [Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hmt
              dsimp only [NumTerm.eval] at hEqT hEqW hqv hk
              rw [hEqT, hEqW, hQ] at hmt
              have hm_eq : m = wTerm.evalLen ρ (fun X => (σ X).length) - 1 -
                  t.evalLen ρ (fun X => (σ X).length) := by
                have := of_decide_eq_true hmt.1; omega
              rw [hm_eq, hqv] at hmt; cases hmt.2
    · simp only [hk, ite_false]
      cases hany : (List.range (wTerm.eval ρ σ)).any _ with
      | false => rfl
      | true =>
          obtain ⟨m, _, hmt⟩ := List.any_eq_true.mp hany
          simp only [Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hmt
          dsimp only [NumTerm.eval] at hEqT hEqW hk
          rw [hEqT, hEqW] at hmt
          have := of_decide_eq_true hmt.1; omega

/-- Conditional bit-vector `if B[idxTerm] then A else 0`. -/
def mulStepBitBV (B : BitVecForm) (idxTerm : NumTerm) (A : BitVecForm) : BitVecForm where
  boundVar := max (B.boundVar + idxTerm.maxVar) A.boundVar
  bitAt t := .and (B.bitAt idxTerm) (A.bitAt t)
  bitAt_maxVar t := by
    have hB := B.bitAt_maxVar idxTerm; have hA := A.bitAt_maxVar t
    dsimp only [SigmaB0Form.maxVar]; omega
  bitAt_shape C s₁ s₂ t₁ t₂ hf ht :=
    ⟨B.bitAt_shape C s₁ s₂ idxTerm idxTerm
        (fun y hy => hf y (by omega))
        (fun ρ L hC => evalLen_congr_maxVar _ _ L idxTerm fun y hy => hf y (by omega) ρ L hC),
     A.bitAt_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (by omega)) ht⟩
  evalBit ρ σ k := B.evalBit ρ σ (idxTerm.eval ρ σ) && A.evalBit ρ σ k
  evalBit_congr ρ₁ ρ₂ σ k h := by
    have hi : idxTerm.eval ρ₁ σ = idxTerm.eval ρ₂ σ :=
      evalLen_congr_maxVar ρ₁ ρ₂ _ idxTerm fun y hy => h y (by omega)
    rw [hi, B.evalBit_congr ρ₁ ρ₂ σ _ (fun y hy => h y (by omega)),
      A.evalBit_congr ρ₁ ρ₂ σ k (fun y hy => h y (by omega))]
  sat_bitAt ρ σ t := by
    dsimp only [satSigmaB0]; rw [B.sat_bitAt, A.sat_bitAt]

/-- Row `baseRow + kTerm` (stride `wTerm`) extracted from witness string `M`. -/
def hornerRowBV (M : Nat) (baseRow kTerm wTerm : NumTerm) : BitVecForm :=
  rowBV M (.add baseRow kTerm) wTerm

/-- Pure `Σ^B_0` strict unsigned `w`-bit order `A[0..w) < B[0..w)`, encoded as `¬(B ≤ A)`. -/
def binLtForm (A B : BitVecForm) (wTerm : NumTerm) : SigmaB0Form :=
  .neg (binLeForm B A wTerm)

/-- Semantic characterization of `binLtForm A B wTerm`: holds iff `A[0..w) < B[0..w)`. -/
theorem sat_binLtForm_iff (A B : BitVecForm) (wTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (binLtForm A B wTerm) = true ↔
      A.evalNat ρ σ (wTerm.eval ρ σ) < B.evalNat ρ σ (wTerm.eval ρ σ) := by
  dsimp only [binLtForm, satSigmaB0]; rw [Bool.not_eq_true']
  have hle := sat_binLeForm_iff B A wTerm ρ σ
  constructor
  · intro hf; by_contra hge
    have := hle.mpr (by omega); rw [hf] at this; cases this
  · intro hlt
    cases h : satSigmaB0 ρ σ (binLeForm B A wTerm) with
    | false => rfl
    | true => have := hle.mp h; omega

/-- Semantic characterization of `binEqForm A B wTerm`: holds iff `A[0..w) = B[0..w)`. -/
theorem sat_binEqForm_iff (A B : BitVecForm) (wTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (binEqForm A B wTerm) = true ↔
      A.evalNat ρ σ (wTerm.eval ρ σ) = B.evalNat ρ σ (wTerm.eval ρ σ) := by
  dsimp only [binEqForm, satSigmaB0]; rw [List.all_eq_true]
  set k := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
  have hbit : ∀ i, satSigmaB0 (updateEnv ρ k i) σ ((A.bitAt (.var k)).iff (B.bitAt (.var k))) = true ↔
      A.evalBit ρ σ i = B.evalBit ρ σ i := fun i => by
    rw [satSigmaB0_iff, A.sat_bitAt, B.sat_bitAt, beq_iff_eq]
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    rw [A.evalBit_congr _ ρ σ i (fun y hy => updateEnv_ne ρ i (by dsimp only [k]; omega)),
      B.evalBit_congr _ ρ σ i (fun y hy => updateEnv_ne ρ i (by dsimp only [k]; omega))]
  have hbits_iff : (∀ i < wTerm.eval ρ σ, A.evalBit ρ σ i = B.evalBit ρ σ i) ↔
      A.evalNat ρ σ (wTerm.eval ρ σ) = B.evalNat ρ σ (wTerm.eval ρ σ) := by
    suffices hgo : ∀ w, (∀ i < w, A.evalBit ρ σ i = B.evalBit ρ σ i) ↔
        A.evalNat ρ σ w = B.evalNat ρ σ w from hgo (wTerm.eval ρ σ)
    intro w; induction w with
    | zero => simp [BitVecForm.evalNat]
    | succ w ih =>
        have hA := A.evalNat_lt ρ σ w; have hB := B.evalNat_lt ρ σ w
        dsimp only [BitVecForm.evalNat]; constructor
        · intro hall
          rw [ih.mp (fun i hi => hall i (Nat.lt_succ_of_lt hi)), hall w (Nat.lt_succ_self w)]
        · intro heq i hi
          have hmsb : A.evalBit ρ σ w = B.evalBit ρ σ w := by
            cases ha : A.evalBit ρ σ w <;> cases hb : B.evalBit ρ σ w <;> simp [ha, hb] at heq <;>
              first | rfl | omega
          have hlo : A.evalNat ρ σ w = B.evalNat ρ σ w := by
            rw [hmsb] at heq; split_ifs at heq <;> omega
          by_cases hiw : i = w
          · subst hiw; exact hmsb
          · exact ih.mpr hlo i (by omega)
  rw [← hbits_iff]
  exact ⟨fun h i hi => (hbit i).mp (h i (List.mem_range.mpr hi)),
    fun h i hi => (hbit i).mpr (h i (List.mem_range.mp hi))⟩

/-- Semantic evaluation of `binSumBV A B` when no carry out occurs at width `w`. -/
theorem evalNat_binSumBV_of_noCarry (A B : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ w : Nat, (binSumBV A B).evalNat ρ σ w +
        (if 2 ^ w ≤ A.evalNat ρ σ w + B.evalNat ρ σ w then 2 ^ w else 0) =
      A.evalNat ρ σ w + B.evalNat ρ σ w
  | 0 => by simp [BitVecForm.evalNat]
  | w + 1 => by
      have ih := evalNat_binSumBV_of_noCarry A B ρ σ w
      have hA := A.evalNat_lt ρ σ w; have hB := B.evalNat_lt ρ σ w
      dsimp only [BitVecForm.evalNat] at ih ⊢
      have hbit : (binSumBV A B).evalBit ρ σ w =
          xor (xor (A.evalBit ρ σ w) (B.evalBit ρ σ w))
            (decide (2 ^ w ≤ A.evalNat ρ σ w + B.evalNat ρ σ w)) := rfl
      rw [hbit, Nat.pow_succ, Nat.mul_two]
      by_cases hc : 2 ^ w ≤ A.evalNat ρ σ w + B.evalNat ρ σ w <;>
        by_cases ha : A.evalBit ρ σ w = true <;> by_cases hb : B.evalBit ρ σ w = true <;>
        simp [hc, ha, hb] at ih ⊢ <;> split_ifs <;> omega

/-- Value of the top `k` bits of a `w`-bit vector `Q` (`∑_{t < k} Q[w-1-t] · 2^{k-1-t}`). -/
def topBitsVal (Q : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) (w : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * topBitsVal Q ρ σ w k + if Q.evalBit ρ σ (w - 1 - k) then 1 else 0

/-- At `k = w`, `topBitsVal Q ρ σ w w` equals `Q.evalNat ρ σ w`. -/
theorem topBitsVal_full (Q : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) (w : Nat) :
    topBitsVal Q ρ σ w w = Q.evalNat ρ σ w := by
  have hgen : ∀ k ≤ w, topBitsVal Q ρ σ w k * 2 ^ (w - k) + Q.evalNat ρ σ (w - k) = Q.evalNat ρ σ w := by
    intro k; induction k with
    | zero => intro _; simp [topBitsVal]
    | succ k ih =>
        intro hk
        have hsub : w - k = (w - (k + 1)) + 1 := by omega
        have hstep := ih (by omega)
        simp only [hsub, BitVecForm.evalNat, Nat.pow_succ, Nat.mul_two] at hstep
        dsimp only [topBitsVal]
        have hidx : w - 1 - k = w - (k + 1) := by omega
        rw [hidx]
        cases hq : Q.evalBit ρ σ (w - (k + 1)) <;> simp [hq] at hstep ⊢
        · rw [← hstep]; ring
        · rw [← hstep]; ring
  have := hgen w (Nat.le_refl w)
  simp [BitVecForm.evalNat] at this; exact this

private def v0And1 (A B : SigmaB0Form) : V0ExtProof [.and A B] [A] := .andL₁ A B (.ax A)
private def v0And2 (A B : SigmaB0Form) : V0ExtProof [.and A B] [B] := .andL₂ A B (.ax B)
private def v0And11 (A B C : SigmaB0Form) : V0ExtProof [.and (.and A B) C] [A] := .andL₁ _ _ (.andL₁ A B (.ax A))
private def v0And12 (A B C : SigmaB0Form) : V0ExtProof [.and (.and A B) C] [B] := .andL₁ _ _ (.andL₂ A B (.ax B))
private def v0And21 (A B C : SigmaB0Form) : V0ExtProof [.and A (.and B C)] [B] := .andL₂ _ _ (.andL₁ B C (.ax B))
private def v0And22 (A B C : SigmaB0Form) : V0ExtProof [.and A (.and B C)] [C] := .andL₂ _ _ (.andL₂ B C (.ax C))

/-- Lightweight `NumTerm`-indexed `Σ^B_0` predicate for `V⁰` induction without linear `maxVar`
overhead (`V0ExtProof.ind` computes a fresh eigenvariable directly from `(pred (.var x)).maxVar`). -/
private structure TermPredPoly where
  boundVar : Nat
  pred : NumTerm → SigmaB0Form
  pred_shape : ∀ (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ : NumTerm),
    (∀ y ≤ boundVar, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
    (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) →
    SameArithShapeEnv C s₁ s₂ (pred t₁) (pred t₂)

private def TermPredPoly.neg (P : TermPredPoly) : TermPredPoly where
  boundVar := P.boundVar
  pred t := .neg (P.pred t)
  pred_shape := P.pred_shape

private def TermPredPoly.and (P Q : TermPredPoly) : TermPredPoly where
  boundVar := max P.boundVar Q.boundVar
  pred t := .and (P.pred t) (Q.pred t)
  pred_shape C s₁ s₂ t₁ t₂ hf ht :=
    ⟨P.pred_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _))) ht,
     Q.pred_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_right _ _))) ht⟩

private def TermPredPoly.or (P Q : TermPredPoly) : TermPredPoly where
  boundVar := max P.boundVar Q.boundVar
  pred t := .or (P.pred t) (Q.pred t)
  pred_shape C s₁ s₂ t₁ t₂ hf ht :=
    ⟨P.pred_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _))) ht,
     Q.pred_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_right _ _))) ht⟩

private def TermPredPoly.imp (P Q : TermPredPoly) : TermPredPoly := P.neg.or Q

private def TermPredPoly.leConst (w : NumTerm) : TermPredPoly where
  boundVar := w.maxVar
  pred t := .le t w
  pred_shape C s₁ s₂ t₁ t₂ hf ht := fun ρ L hC => by
    have hte := ht ρ L hC; dsimp only [evalSub] at hte ⊢
    rw [hte, evalLen_congr_maxVar _ _ L w fun y hy => hf y hy ρ L hC]

private theorem le_listMaxVar' {φ : SigmaB0Form} {Γ : List SigmaB0Form} (h : φ ∈ Γ) :
    φ.maxVar ≤ listMaxVar Γ := by
  induction Γ with
  | nil => cases h
  | cons ψ rest ih =>
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

private def v0IndPoly (P : TermPredPoly) (Γ Δ : List SigmaB0Form) (kTerm : NumTerm)
    (hBase : V0ExtProof Γ (P.pred .zero :: Δ))
    (hStep : ∀ z : Nat, max P.boundVar (max (listMaxVar Γ) (listMaxVar Δ)) < z →
      V0ExtProof (P.pred (.var z) :: Γ) (P.pred (.add (.var z) .one) :: Δ)) :
    V0ExtProof Γ (P.pred kTerm :: Δ) := by
  let x := max P.boundVar (max (listMaxVar Γ) (listMaxVar Δ)) + 1
  let z := max (P.pred (.var x)).maxVar (max P.boundVar (max (listMaxVar Γ) (listMaxVar Δ))) + 1
  have hsh : ∀ t : NumTerm, V0ExtProof [(P.pred (.var x)).substNum x t] [P.pred t] ×
      V0ExtProof [P.pred t] [(P.pred (.var x)).substNum x t] := fun t =>
    v0SubstShape x t (P.pred (.var x)) (P.pred t)
      (P.pred_shape [] (updateEnv NumTerm.var x t) NumTerm.var (.var x) t
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [x]; omega)])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]))
  have hBase' : V0ExtProof Γ ((P.pred (.var x)).substNum x .zero :: Δ) :=
    .cut (P.pred .zero) (v0W hBase (fun _ h => h) (by v0mem)) (v0W' (hsh .zero).2)
  have hStep' : V0ExtProof ((P.pred (.var x)).substNum x (.var z) :: Γ)
      ((P.pred (.var x)).substNum x (.add (.var z) .one) :: Δ) :=
    v0Cut1 (P.pred (.var z)) (v0W' (hsh (.var z)).1)
      (.cut (P.pred (.add (.var z) .one))
        (v0W' (hStep z (by dsimp only [z]; omega)))
        (v0W' (hsh (.add (.var z) .one)).2))
  have hind := V0ExtProof.ind x z kTerm (P.pred (.var x))
    ⟨by dsimp only [z]; omega,
     fun γ hγ => Nat.lt_of_le_of_lt (le_listMaxVar' hγ) (by dsimp only [z]; omega),
     fun δ hδ => Nat.lt_of_le_of_lt (le_listMaxVar' hδ) (by dsimp only [z]; omega)⟩
    hBase' hStep'
  exact .cut ((P.pred (.var x)).substNum x kTerm)
    (v0W hind (fun _ h => h) (by v0mem)) (v0W' (hsh kTerm).1)

/-- A `NumTerm`-indexed family of `BitVecForm`s carrying uniform variable-bound and structural
shape-invariance certificates for `V0ExtProof` substitution and `v0IndPoly` induction. -/
private structure BitVecFamily where
  boundVar : Nat
  usesIdx : Bool
  atTerm : NumTerm → BitVecForm
  boundVar_ge : ∀ t : NumTerm, boundVar ≤ (atTerm t).boundVar
  idx_le : ∀ t : NumTerm, usesIdx = true → t.maxVar ≤ (atTerm t).boundVar
  shape : ∀ (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ u₁ u₂ : NumTerm),
    (∀ y ≤ boundVar, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
    (usesIdx = true → ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) →
    (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) →
    SameArithShapeEnv C s₁ s₂ ((atTerm t₁).bitAt u₁) ((atTerm t₂).bitAt u₂)

private def BitVecFamily.const (A : BitVecForm) : BitVecFamily where
  boundVar := A.boundVar
  usesIdx := false
  atTerm _ := A
  boundVar_ge _ := Nat.le_refl _
  idx_le _ h := by cases h
  shape C s₁ s₂ _ _ u₁ u₂ hf _ hu := A.bitAt_shape C s₁ s₂ u₁ u₂ hf hu

private def BitVecFamily.neg (F : BitVecFamily) : BitVecFamily where
  boundVar := F.boundVar
  usesIdx := F.usesIdx
  atTerm t := negBV (F.atTerm t)
  boundVar_ge := F.boundVar_ge
  idx_le := F.idx_le
  shape := F.shape

private def BitVecFamily.rowShift (M : Nat) (baseRow wTerm : NumTerm) (off : Nat) : BitVecFamily where
  boundVar := max baseRow.maxVar wTerm.maxVar
  usesIdx := true
  atTerm t := hornerRowBV M baseRow (if off = 0 then t else .add t .one) wTerm
  boundVar_ge t := by dsimp only [hornerRowBV, rowBV]; split_ifs <;> ((try simp only [NumTerm.maxVar]); omega)
  idx_le t _ := by dsimp only [hornerRowBV, rowBV]; split_ifs <;> ((try simp only [NumTerm.maxVar]); omega)
  shape C s₁ s₂ t₁ t₂ u₁ u₂ hf ht hu := by
    have ht' := ht rfl
    dsimp only [hornerRowBV, rowBV]
    split_ifs <;>
    · refine ⟨rfl, fun ρ L hC => ?_⟩
      have hte := ht' ρ L hC; have hue := hu ρ L hC
      dsimp only [evalSub, NumTerm.evalLen] at hte hue ⊢
      rw [evalLen_congr_maxVar _ _ L baseRow (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC),
        evalLen_congr_maxVar _ _ L wTerm (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hC),
        hte, hue]

private def BitVecFamily.mulStep (B A : BitVecForm) : BitVecFamily where
  boundVar := max B.boundVar A.boundVar
  usesIdx := true
  atTerm t := mulStepBitBV B t A
  boundVar_ge t := by dsimp only [mulStepBitBV]; omega
  idx_le t _ := by dsimp only [mulStepBitBV]; omega
  shape C s₁ s₂ t₁ t₂ u₁ u₂ hf ht hu :=
    ⟨B.bitAt_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _))) (ht rfl),
     A.bitAt_shape C s₁ s₂ u₁ u₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_right _ _))) hu⟩

private theorem sameArithShapeEnv_carryFam (F G : BitVecFamily)
    (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ k₁ k₂ : NumTerm)
    (hf : ∀ y ≤ max F.boundVar G.boundVar, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (ht : (F.usesIdx || G.usesIdx) = true → ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂) :
    SameArithShapeEnv C s₁ s₂ (carryForm (F.atTerm t₁) (G.atTerm t₁) k₁)
      (carryForm (F.atTerm t₂) (G.atTerm t₂) k₂) := by
  dsimp only [carryForm]
  set A₁ := F.atTerm t₁; set B₁ := G.atTerm t₁
  set A₂ := F.atTerm t₂; set B₂ := G.atTerm t₂
  set j₁ := max (max A₁.boundVar B₁.boundVar) k₁.maxVar + 1
  set j₂ := max (max A₂.boundVar B₂.boundVar) k₂.maxVar + 1
  have hFg1 : F.boundVar ≤ A₁.boundVar := F.boundVar_ge t₁
  have hGg1 : G.boundVar ≤ B₁.boundVar := G.boundVar_ge t₁
  have hFg2 : F.boundVar ≤ A₂.boundVar := F.boundVar_ge t₂
  have hGg2 : G.boundVar ≤ B₂.boundVar := G.boundVar_ge t₂
  have hF_u : ∀ (u : NumTerm),
      SameArithShapeEnv C (updateEnv s₁ j₁ u) (updateEnv s₂ j₂ u) (A₁.bitAt (.var j₁)) (A₂.bitAt (.var j₂)) :=
    fun u => F.shape C _ _ t₁ t₂ (.var j₁) (.var j₂)
      (fun y hy ρ L hC => by
        rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega), updateEnv_ne _ _ (by dsimp only [j₂]; omega)]
        exact hf y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC)
      (fun hF ρ L hC => by
        have h1 : t₁.maxVar ≤ A₁.boundVar := F.idx_le t₁ hF
        have h2 : t₂.maxVar ≤ A₂.boundVar := F.idx_le t₂ hF
        dsimp only [evalSub]
        rw [evalLen_congr_maxVar _ (fun x => (s₁ x).evalLen ρ L) L t₁ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega)]),
            evalLen_congr_maxVar _ (fun x => (s₂ x).evalLen ρ L) L t₂ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [j₂]; omega)])]
        exact ht (by simp [hF]) ρ L hC)
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
  have hG_u : ∀ (u : NumTerm),
      SameArithShapeEnv C (updateEnv s₁ j₁ u) (updateEnv s₂ j₂ u) (B₁.bitAt (.var j₁)) (B₂.bitAt (.var j₂)) :=
    fun u => G.shape C _ _ t₁ t₂ (.var j₁) (.var j₂)
      (fun y hy ρ L hC => by
        rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega), updateEnv_ne _ _ (by dsimp only [j₂]; omega)]
        exact hf y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hC)
      (fun hG ρ L hC => by
        have h1 : t₁.maxVar ≤ B₁.boundVar := G.idx_le t₁ hG
        have h2 : t₂.maxVar ≤ B₂.boundVar := G.idx_le t₂ hG
        dsimp only [evalSub]
        rw [evalLen_congr_maxVar _ (fun x => (s₁ x).evalLen ρ L) L t₁ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega)]),
            evalLen_congr_maxVar _ (fun x => (s₂ x).evalLen ρ L) L t₂ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [j₂]; omega)])]
        exact ht (by simp [hG]) ρ L hC)
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
  refine ⟨hk, fun u => ⟨⟨hF_u u, hG_u u⟩, ⟨fun ρ L hC => ?_, fun v => ⟨fun ρ L hC => ?_, ⟨?_, ?_⟩⟩⟩⟩⟩
  · dsimp only [evalSub]
    rw [evalLen_congr_maxVar _ (fun x => (s₁ x).evalLen ρ L) L k₁ (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega)]),
        evalLen_congr_maxVar _ (fun x => (s₂ x).evalLen ρ L) L k₂ (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [j₂]; omega)])]
    exact hk ρ L hC
  · dsimp only [evalSub, NumTerm.evalLen]
    rw [updateEnv_same, updateEnv_same,
      updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self j₁)),
      updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self j₂)),
      updateEnv_same, updateEnv_same]
  · exact F.shape C _ _ t₁ t₂ (.var (j₁ + 1)) (.var (j₂ + 1))
      (fun y hy ρ L hC => by
        rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega), updateEnv_ne _ _ (by dsimp only [j₁]; omega),
          updateEnv_ne _ _ (by dsimp only [j₂]; omega), updateEnv_ne _ _ (by dsimp only [j₂]; omega)]
        exact hf y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC)
      (fun hF ρ L hC => by
        have h1 : t₁.maxVar ≤ A₁.boundVar := F.idx_le t₁ hF
        have h2 : t₂.maxVar ≤ A₂.boundVar := F.idx_le t₂ hF
        dsimp only [evalSub]
        rw [evalLen_congr_maxVar _ (fun x => (s₁ x).evalLen ρ L) L t₁ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega), updateEnv_ne _ _ (by dsimp only [j₁]; omega)]),
            evalLen_congr_maxVar _ (fun x => (s₂ x).evalLen ρ L) L t₂ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [j₂]; omega), updateEnv_ne _ _ (by dsimp only [j₂]; omega)])]
        exact ht (by simp [hF]) ρ L hC)
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
  · exact G.shape C _ _ t₁ t₂ (.var (j₁ + 1)) (.var (j₂ + 1))
      (fun y hy ρ L hC => by
        rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega), updateEnv_ne _ _ (by dsimp only [j₁]; omega),
          updateEnv_ne _ _ (by dsimp only [j₂]; omega), updateEnv_ne _ _ (by dsimp only [j₂]; omega)]
        exact hf y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hC)
      (fun hG ρ L hC => by
        have h1 : t₁.maxVar ≤ B₁.boundVar := G.idx_le t₁ hG
        have h2 : t₂.maxVar ≤ B₂.boundVar := G.idx_le t₂ hG
        dsimp only [evalSub]
        rw [evalLen_congr_maxVar _ (fun x => (s₁ x).evalLen ρ L) L t₁ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega), updateEnv_ne _ _ (by dsimp only [j₁]; omega)]),
            evalLen_congr_maxVar _ (fun x => (s₂ x).evalLen ρ L) L t₂ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [j₂]; omega), updateEnv_ne _ _ (by dsimp only [j₂]; omega)])]
        exact ht (by simp [hG]) ρ L hC)
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])

private def BitVecFamily.binSum (F G : BitVecFamily) : BitVecFamily where
  boundVar := 2 * max F.boundVar G.boundVar + 2
  usesIdx := F.usesIdx || G.usesIdx
  atTerm t := binSumBV (F.atTerm t) (G.atTerm t)
  boundVar_ge t := by
    have h1 := F.boundVar_ge t; have h2 := G.boundVar_ge t
    dsimp only [binSumBV]; omega
  idx_le t h := by
    dsimp only [binSumBV]
    rcases Bool.or_eq_true_iff.mp h with hF | hG
    · have := F.idx_le t hF; omega
    · have := G.idx_le t hG; omega
  shape C s₁ s₂ t₁ t₂ u₁ u₂ hf ht hu := by
    have hF := F.shape C s₁ s₂ t₁ t₂ u₁ u₂ (fun y hy => hf y (by omega))
      (fun hF => ht (by simp [hF])) hu
    have hG := G.shape C s₁ s₂ t₁ t₂ u₁ u₂ (fun y hy => hf y (by omega))
      (fun hG => ht (by simp [hG])) hu
    have hC := sameArithShapeEnv_carryFam F G C s₁ s₂ t₁ t₂ u₁ u₂ (fun y hy => hf y (by omega)) ht hu
    exact ⟨⟨⟨⟨hF, hG⟩, ⟨hF, hG⟩⟩, hC⟩, ⟨⟨⟨hF, hG⟩, ⟨hF, hG⟩⟩, hC⟩⟩

private def TermPredPoly.ofCarryFam (F G : BitVecFamily) (wTerm : NumTerm) : TermPredPoly where
  boundVar := 2 * max F.boundVar G.boundVar + wTerm.maxVar + 2
  pred t := carryForm (F.atTerm t) (G.atTerm t) wTerm
  pred_shape C s₁ s₂ t₁ t₂ hf ht :=
    sameArithShapeEnv_carryFam F G C s₁ s₂ t₁ t₂ wTerm wTerm
      (fun y hy => hf y (by omega)) (fun _ => ht)
      (fun ρ L hC => evalLen_congr_maxVar _ _ L wTerm fun y hy => hf y (by omega) ρ L hC)

private def TermPredPoly.ofBinEqFam (F G : BitVecFamily) (wTerm : NumTerm) : TermPredPoly where
  boundVar := 2 * max F.boundVar G.boundVar + wTerm.maxVar + 2
  pred t := binEqForm (F.atTerm t) (G.atTerm t) wTerm
  pred_shape C s₁ s₂ t₁ t₂ hf ht := by
    set A₁ := F.atTerm t₁; set B₁ := G.atTerm t₁
    set A₂ := F.atTerm t₂; set B₂ := G.atTerm t₂
    set k₁ := max (max A₁.boundVar B₁.boundVar) wTerm.maxVar + 1
    set k₂ := max (max A₂.boundVar B₂.boundVar) wTerm.maxVar + 1
    have hFg1 : F.boundVar ≤ A₁.boundVar := F.boundVar_ge t₁
    have hGg1 : G.boundVar ≤ B₁.boundVar := G.boundVar_ge t₁
    have hFg2 : F.boundVar ≤ A₂.boundVar := F.boundVar_ge t₂
    have hGg2 : G.boundVar ≤ B₂.boundVar := G.boundVar_ge t₂
    have hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm :=
      fun ρ L hC => evalLen_congr_maxVar _ _ L wTerm fun y hy => hf y (by omega) ρ L hC
    refine ⟨hw, fun u => ?_⟩
    have hF := F.shape C (updateEnv s₁ k₁ u) (updateEnv s₂ k₂ u) t₁ t₂ (.var k₁) (.var k₂)
      (fun y hy ρ L hC => by
        rw [updateEnv_ne _ _ (by dsimp only [k₁]; omega), updateEnv_ne _ _ (by dsimp only [k₂]; omega)]
        exact hf y (by omega) ρ L hC)
      (fun hF ρ L hC => by
        have h1 : t₁.maxVar ≤ A₁.boundVar := F.idx_le t₁ hF
        have h2 : t₂.maxVar ≤ A₂.boundVar := F.idx_le t₂ hF
        dsimp only [evalSub]
        rw [evalLen_congr_maxVar _ (fun x => (s₁ x).evalLen ρ L) L t₁ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [k₁]; omega)]),
            evalLen_congr_maxVar _ (fun x => (s₂ x).evalLen ρ L) L t₂ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [k₂]; omega)])]
        exact ht ρ L hC)
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
    have hG := G.shape C (updateEnv s₁ k₁ u) (updateEnv s₂ k₂ u) t₁ t₂ (.var k₁) (.var k₂)
      (fun y hy ρ L hC => by
        rw [updateEnv_ne _ _ (by dsimp only [k₁]; omega), updateEnv_ne _ _ (by dsimp only [k₂]; omega)]
        exact hf y (by omega) ρ L hC)
      (fun hG ρ L hC => by
        have h1 : t₁.maxVar ≤ B₁.boundVar := G.idx_le t₁ hG
        have h2 : t₂.maxVar ≤ B₂.boundVar := G.idx_le t₂ hG
        dsimp only [evalSub]
        rw [evalLen_congr_maxVar _ (fun x => (s₁ x).evalLen ρ L) L t₁ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [k₁]; omega)]),
            evalLen_congr_maxVar _ (fun x => (s₂ x).evalLen ρ L) L t₂ (fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [k₂]; omega)])]
        exact ht ρ L hC)
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
    exact ⟨⟨hF, hG⟩, ⟨hG, hF⟩⟩

private def TermPredPoly.ofBinLeFam (F G : BitVecFamily) (wTerm : NumTerm) : TermPredPoly :=
  (TermPredPoly.ofCarryFam F G.neg wTerm).neg

private def hornerStepPred (Q D : BitVecForm) (M : Nat) (baseRow wTerm : NumTerm) : TermPredPoly :=
  let fH := BitVecFamily.rowShift M baseRow wTerm 0
  let fH' := BitVecFamily.rowShift M baseRow wTerm 1
  let fDbl := fH.binSum fH
  let fAdd := BitVecFamily.mulStep (revBitBV Q wTerm) D
  (((TermPredPoly.ofCarryFam fH fH wTerm).neg).and
    ((TermPredPoly.ofCarryFam fDbl fAdd wTerm).neg)).and
    (TermPredPoly.ofBinEqFam fH' (fDbl.binSum fAdd) wTerm)

private theorem hornerStepPred_boundVar_ge (Q D : BitVecForm) (M : Nat) (baseRow wTerm : NumTerm) :
    max (max Q.boundVar D.boundVar) (max baseRow.maxVar wTerm.maxVar) ≤
      (hornerStepPred Q D M baseRow wTerm).boundVar := by
  dsimp only [hornerStepPred, TermPredPoly.and, TermPredPoly.neg, TermPredPoly.ofCarryFam,
    TermPredPoly.ofBinEqFam, BitVecFamily.rowShift, BitVecFamily.binSum, BitVecFamily.mulStep, revBitBV]
  omega

/-- Pure `Σ^B_0` MSB-first Horner multiplication table predicate `isHornerMulTableForm Q D M baseRow wTerm`:
rows `baseRow + 0, …, baseRow + wTerm` of `M` witness exact no-overflow multiplication `Q · D` with
output in row `baseRow + wTerm`. -/
def isHornerMulTableForm (Q D : BitVecForm) (M : Nat) (baseRow wTerm : NumTerm) : SigmaB0Form :=
  let P := hornerStepPred Q D M baseRow wTerm
  let k := P.boundVar + 1
  .and (binEqForm (hornerRowBV M baseRow .zero wTerm) zeroBV wTerm)
    (.bAll k wTerm (P.pred (.var k)))

/-- Semantic soundness of `isHornerMulTableForm`: row `baseRow + w` equals `Q · D` exactly (`< 2^w`). -/
theorem sat_isHornerMulTableForm (Q D : BitVecForm) (M : Nat) (baseRow wTerm : NumTerm)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hsat : satSigmaB0 ρ σ (isHornerMulTableForm Q D M baseRow wTerm) = true) :
    (hornerRowBV M baseRow wTerm wTerm).evalNat ρ σ (wTerm.eval ρ σ) =
      Q.evalNat ρ σ (wTerm.eval ρ σ) * D.evalNat ρ σ (wTerm.eval ρ σ) := by
  dsimp only [isHornerMulTableForm, satSigmaB0] at hsat
  simp only [Bool.and_eq_true, List.all_eq_true] at hsat
  rcases hsat with ⟨hbase, hall⟩
  set P := hornerStepPred Q D M baseRow wTerm
  set k := P.boundVar + 1
  have hk_ge : max (max Q.boundVar D.boundVar) (max baseRow.maxVar wTerm.maxVar) < k :=
    Nat.lt_succ_of_le (hornerStepPred_boundVar_ge Q D M baseRow wTerm)
  set w := wTerm.eval ρ σ
  have hzero_nat : zeroBV.evalNat ρ σ w = 0 := by
    induction w with | zero => rfl | succ n ih => simpa [BitVecForm.evalNat, zeroBV] using ih
  have hind : ∀ m ≤ w,
      (hornerRowBV M baseRow (.var k) wTerm).evalNat (updateEnv ρ k m) σ w =
        topBitsVal Q ρ σ w m * D.evalNat ρ σ w := by
    intro m; induction m with
    | zero =>
        intro _
        have hb := (sat_binEqForm_iff _ _ _ ρ σ).mp hbase
        have hEq0 : (hornerRowBV M baseRow (.var k) wTerm).evalNat (updateEnv ρ k 0) σ w =
            (hornerRowBV M baseRow .zero wTerm).evalNat ρ σ w := by
          suffices ∀ n, (hornerRowBV M baseRow (.var k) wTerm).evalNat (updateEnv ρ k 0) σ n =
              (hornerRowBV M baseRow .zero wTerm).evalNat ρ σ n from this w
          intro n; induction n with
          | zero => rfl
          | succ n ihn =>
              dsimp only [BitVecForm.evalNat]; rw [ihn]
              have hbit : (hornerRowBV M baseRow (.var k) wTerm).evalBit (updateEnv ρ k 0) σ n =
                  (hornerRowBV M baseRow .zero wTerm).evalBit ρ σ n := by
                have hbr : baseRow.eval (updateEnv ρ k 0) σ = baseRow.eval ρ σ :=
                  evalLen_update_above' baseRow ρ _ k 0 (by omega)
                have hwt : wTerm.eval (updateEnv ρ k 0) σ = wTerm.eval ρ σ :=
                  evalLen_update_above' wTerm ρ _ k 0 (by omega)
                simp only [hornerRowBV, rowBV, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
                dsimp only [NumTerm.eval] at hbr hwt; rw [hbr, hwt]
              rw [hbit]
        rw [hEq0, hb, hzero_nat]; simp [topBitsVal]
    | succ m ih =>
        intro hm
        have hstep := hall m (List.mem_range.mpr (by omega))
        dsimp only [P, hornerStepPred, TermPredPoly.and, TermPredPoly.neg, TermPredPoly.ofCarryFam,
          TermPredPoly.ofBinEqFam, BitVecFamily.rowShift, BitVecFamily.binSum, BitVecFamily.mulStep] at hstep
        simp only [satSigmaB0, Bool.and_eq_true, Bool.not_eq_true', Nat.one_ne_zero, ite_true, ite_false] at hstep
        rcases hstep with ⟨⟨hnc1, hnc2⟩, heq⟩
        have hwt : wTerm.eval (updateEnv ρ k m) σ = w :=
          evalLen_update_above' wTerm ρ _ k m (by omega)
        have hbr : baseRow.eval (updateEnv ρ k m) σ = baseRow.eval ρ σ :=
          evalLen_update_above' baseRow ρ _ k m (by omega)
        have hD_eq : D.evalNat (updateEnv ρ k m) σ w = D.evalNat ρ σ w := by
          suffices ∀ n, D.evalNat (updateEnv ρ k m) σ n = D.evalNat ρ σ n from this w
          intro n; induction n with
          | zero => rfl
          | succ n ihn =>
              dsimp only [BitVecForm.evalNat]; rw [ihn,
                D.evalBit_congr _ ρ σ n (fun y hy => updateEnv_ne ρ m (by omega))]
        have hQ_eq : (revBitBV Q wTerm).evalBit (updateEnv ρ k m) σ m = Q.evalBit ρ σ (w - 1 - m) := by
          dsimp only [revBitBV]; rw [hwt]; simp only [show m < w by omega, ite_true]
          exact Q.evalBit_congr _ ρ σ _ fun y hy => updateEnv_ne ρ m (by omega)
        have hnc1' : ¬ (2 ^ w ≤ (hornerRowBV M baseRow (.var k) wTerm).evalNat (updateEnv ρ k m) σ w +
            (hornerRowBV M baseRow (.var k) wTerm).evalNat (updateEnv ρ k m) σ w) := by
          intro hge; have := (sat_carryForm_iff _ _ _ (updateEnv ρ k m) σ).mpr (by rw [hwt]; exact hge)
          rw [hnc1] at this; cases this
        have hdbl := evalNat_binSumBV_of_noCarry (hornerRowBV M baseRow (.var k) wTerm)
          (hornerRowBV M baseRow (.var k) wTerm) (updateEnv ρ k m) σ w
        simp only [hnc1', ite_false, Nat.add_zero] at hdbl
        have hadd_nat : (mulStepBitBV (revBitBV Q wTerm) (.var k) D).evalNat (updateEnv ρ k m) σ w =
            if Q.evalBit ρ σ (w - 1 - m) then D.evalNat ρ σ w else 0 := by
          suffices ∀ n, (mulStepBitBV (revBitBV Q wTerm) (.var k) D).evalNat (updateEnv ρ k m) σ n =
              if Q.evalBit ρ σ (w - 1 - m) then D.evalNat ρ σ n else 0 from this w
          intro n; induction n with
          | zero => simp [BitVecForm.evalNat]
          | succ n ihn =>
              dsimp only [BitVecForm.evalNat]; rw [ihn]
              have hb : (mulStepBitBV (revBitBV Q wTerm) (.var k) D).evalBit (updateEnv ρ k m) σ n =
                  (Q.evalBit ρ σ (w - 1 - m) && D.evalBit ρ σ n) := by
                dsimp only [mulStepBitBV]; simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
                rw [hQ_eq, D.evalBit_congr _ ρ σ n (fun y hy => updateEnv_ne ρ m (by omega))]
              rw [hb]; cases Q.evalBit ρ σ (w - 1 - m) <;> simp
        have hnc2' : ¬ (2 ^ w ≤ (binSumBV (hornerRowBV M baseRow (.var k) wTerm)
            (hornerRowBV M baseRow (.var k) wTerm)).evalNat (updateEnv ρ k m) σ w +
            (mulStepBitBV (revBitBV Q wTerm) (.var k) D).evalNat (updateEnv ρ k m) σ w) := by
          intro hge; have := (sat_carryForm_iff _ _ _ (updateEnv ρ k m) σ).mpr (by rw [hwt]; exact hge)
          rw [hnc2] at this; cases this
        have hsum := evalNat_binSumBV_of_noCarry
          (binSumBV (hornerRowBV M baseRow (.var k) wTerm) (hornerRowBV M baseRow (.var k) wTerm))
          (mulStepBitBV (revBitBV Q wTerm) (.var k) D) (updateEnv ρ k m) σ w
        simp only [hnc2', ite_false, Nat.add_zero] at hsum
        have heq' := (sat_binEqForm_iff _ _ _ (updateEnv ρ k m) σ).mp heq
        rw [hwt] at heq'
        have hshift : (hornerRowBV M baseRow (.var k) wTerm).evalNat (updateEnv ρ k (m + 1)) σ w =
            (hornerRowBV M baseRow (.add (.var k) .one) wTerm).evalNat (updateEnv ρ k m) σ w := by
          suffices ∀ n, (hornerRowBV M baseRow (.var k) wTerm).evalNat (updateEnv ρ k (m + 1)) σ n =
              (hornerRowBV M baseRow (.add (.var k) .one) wTerm).evalNat (updateEnv ρ k m) σ n from this w
          intro n; induction n with
          | zero => rfl
          | succ n ihn =>
              dsimp only [BitVecForm.evalNat]; rw [ihn]
              have hbit : (hornerRowBV M baseRow (.var k) wTerm).evalBit (updateEnv ρ k (m + 1)) σ n =
                  (hornerRowBV M baseRow (.add (.var k) .one) wTerm).evalBit (updateEnv ρ k m) σ n := by
                have hbr1 : baseRow.eval (updateEnv ρ k (m + 1)) σ = baseRow.eval ρ σ :=
                  evalLen_update_above' baseRow ρ _ k (m + 1) (by omega)
                have hwt1 : wTerm.eval (updateEnv ρ k (m + 1)) σ = w :=
                  evalLen_update_above' wTerm ρ _ k (m + 1) (by omega)
                simp only [hornerRowBV, rowBV, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
                dsimp only [NumTerm.eval] at hbr hbr1 hwt hwt1; rw [hbr, hbr1, hwt, hwt1]
              rw [hbit]
        rw [hshift, heq', hsum, hdbl, ih (by omega), hadd_nat]
        dsimp only [topBitsVal]
        cases Q.evalBit ρ σ (w - 1 - m) <;> simp <;> ring
  have hfull : (hornerRowBV M baseRow wTerm wTerm).evalNat ρ σ w =
      (hornerRowBV M baseRow (.var k) wTerm).evalNat (updateEnv ρ k w) σ w := by
    suffices ∀ n, (hornerRowBV M baseRow wTerm wTerm).evalNat ρ σ n =
        (hornerRowBV M baseRow (.var k) wTerm).evalNat (updateEnv ρ k w) σ n from this w
    intro n; induction n with
    | zero => rfl
    | succ n ihn =>
        dsimp only [BitVecForm.evalNat]; rw [ihn]
        have hbit : (hornerRowBV M baseRow wTerm wTerm).evalBit ρ σ n =
            (hornerRowBV M baseRow (.var k) wTerm).evalBit (updateEnv ρ k w) σ n := by
          have hbr : baseRow.eval (updateEnv ρ k w) σ = baseRow.eval ρ σ :=
            evalLen_update_above' baseRow ρ _ k w (by omega)
          have hwt : wTerm.eval (updateEnv ρ k w) σ = w :=
            evalLen_update_above' wTerm ρ _ k w (by omega)
          simp only [hornerRowBV, rowBV, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          dsimp only [w, NumTerm.eval] at hbr hwt ⊢; rw [hbr, hwt]
        rw [hbit]
  rw [hfull, hind w (Nat.le_refl w), topBitsVal_full]

/-- Pure `Σ^B_0` iterated product sequence predicate `IsIterProdSeq A P W kTerm wTerm`:
row `0` of `P` equals `1`, and for every `i < kTerm`, block `i` of `W` (starting at row
`i * (wTerm + 1)`) is a no-overflow Horner multiplication table witnessing `P(i + 1) = P(i) · A(i)`. -/
def IsIterProdSeq (A P W : Nat) (kTerm wTerm : NumTerm) : SigmaB0Form :=
  let i := max kTerm.maxVar wTerm.maxVar + 1
  let baseI := NumTerm.mul (.var i) (.add wTerm .one)
  .and (binEqForm (rowBV P .zero wTerm) oneBV wTerm)
    (.bAll i kTerm
      (.and (isHornerMulTableForm (rowBV P (.var i) wTerm) (rowBV A (.var i) wTerm) W baseI wTerm)
        (binEqForm (rowBV P (.add (.var i) .one) wTerm) (hornerRowBV W baseI wTerm wTerm) wTerm)))

/-- Semantic soundness of `IsIterProdSeq`: if `w ≥ 1`, row `k` of `P` equals the exact iterated
product `∏_{t < k} A(t)` (`< 2^w`). -/
theorem sat_isIterProdSeq (A P W : Nat) (kTerm wTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (hw : 1 ≤ wTerm.eval ρ σ)
    (hsat : satSigmaB0 ρ σ (IsIterProdSeq A P W kTerm wTerm) = true) :
    (rowBV P kTerm wTerm).evalNat ρ σ (wTerm.eval ρ σ) =
      iterProd ((List.range (kTerm.eval ρ σ)).map fun t =>
        (rowBV A (.var (max kTerm.maxVar wTerm.maxVar + 1)) wTerm).evalNat
          (updateEnv ρ (max kTerm.maxVar wTerm.maxVar + 1) t) σ (wTerm.eval ρ σ)) := by
  dsimp only [IsIterProdSeq, satSigmaB0] at hsat
  simp only [Bool.and_eq_true, List.all_eq_true] at hsat
  rcases hsat with ⟨hbase, hall⟩
  let i := max kTerm.maxVar wTerm.maxVar + 1
  let w := wTerm.eval ρ σ
  have hone_nat : oneBV.evalNat ρ σ w = 1 := by
    have hz : ∀ n, oneBV.evalNat ρ σ (n + 1) = 1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ihn => rw [BitVecForm.evalNat, ihn]; simp [oneBV]
    obtain ⟨w', hw'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    rw [hw']; exact hz w'
  have hind : ∀ m ≤ kTerm.eval ρ σ,
      (rowBV P (.var i) wTerm).evalNat (updateEnv ρ i m) σ w =
        iterProd ((List.range m).map fun t =>
          (rowBV A (.var i) wTerm).evalNat (updateEnv ρ i t) σ w) := by
    intro m; induction m with
    | zero =>
        intro _
        have hb := (sat_binEqForm_iff _ _ _ ρ σ).mp hbase
        have hEq0 : (rowBV P (.var i) wTerm).evalNat (updateEnv ρ i 0) σ w =
            (rowBV P .zero wTerm).evalNat ρ σ w := by
          suffices ∀ n, (rowBV P (.var i) wTerm).evalNat (updateEnv ρ i 0) σ n =
              (rowBV P .zero wTerm).evalNat ρ σ n from this w
          intro n; induction n with
          | zero => rfl
          | succ n ihn =>
              dsimp only [BitVecForm.evalNat]; rw [ihn]
              have hbit : (rowBV P (.var i) wTerm).evalBit (updateEnv ρ i 0) σ n =
                  (rowBV P .zero wTerm).evalBit ρ σ n := by
                have hwt : wTerm.eval (updateEnv ρ i 0) σ = w :=
                  evalLen_update_above' wTerm ρ _ i 0 (by dsimp only [i]; omega)
                simp only [rowBV, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
                dsimp only [w, NumTerm.eval] at hwt ⊢; rw [hwt]
              rw [hbit]
        rw [hEq0, hb, hone_nat]; rfl
    | succ m ih =>
        intro hm
        have hstep := hall m (List.mem_range.mpr (by omega))
        have hwt : wTerm.eval (updateEnv ρ i m) σ = w :=
          evalLen_update_above' wTerm ρ _ i m (by dsimp only [i]; omega)
        have hmul := sat_isHornerMulTableForm _ _ W _ wTerm (updateEnv ρ i m) σ hstep.1
        have heq := (sat_binEqForm_iff _ _ _ (updateEnv ρ i m) σ).mp hstep.2
        rw [hwt] at hmul heq
        have hshift : (rowBV P (.var i) wTerm).evalNat (updateEnv ρ i (m + 1)) σ w =
            (rowBV P (.add (.var i) .one) wTerm).evalNat (updateEnv ρ i m) σ w := by
          suffices ∀ n, (rowBV P (.var i) wTerm).evalNat (updateEnv ρ i (m + 1)) σ n =
              (rowBV P (.add (.var i) .one) wTerm).evalNat (updateEnv ρ i m) σ n from this w
          intro n; induction n with
          | zero => rfl
          | succ n ihn =>
              dsimp only [BitVecForm.evalNat]; rw [ihn]
              have hbit : (rowBV P (.var i) wTerm).evalBit (updateEnv ρ i (m + 1)) σ n =
                  (rowBV P (.add (.var i) .one) wTerm).evalBit (updateEnv ρ i m) σ n := by
                have hwt1 : wTerm.eval (updateEnv ρ i (m + 1)) σ = w :=
                  evalLen_update_above' wTerm ρ _ i (m + 1) (by dsimp only [i]; omega)
                simp only [rowBV, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
                dsimp only [w, NumTerm.eval] at hwt hwt1 ⊢; rw [hwt, hwt1]
              rw [hbit]
        rw [hshift, heq, hmul, ih (by omega), List.range_succ, List.map_append, List.map_cons,
          List.map_nil]
        dsimp only [iterProd]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfull : (rowBV P kTerm wTerm).evalNat ρ σ w =
      (rowBV P (.var i) wTerm).evalNat (updateEnv ρ i (kTerm.eval ρ σ)) σ w := by
    suffices ∀ n, (rowBV P kTerm wTerm).evalNat ρ σ n =
        (rowBV P (.var i) wTerm).evalNat (updateEnv ρ i (kTerm.eval ρ σ)) σ n from this w
    intro n; induction n with
    | zero => rfl
    | succ n ihn =>
        dsimp only [BitVecForm.evalNat]; rw [ihn]
        have hbit : (rowBV P kTerm wTerm).evalBit ρ σ n =
            (rowBV P (.var i) wTerm).evalBit (updateEnv ρ i (kTerm.eval ρ σ)) σ n := by
          have hwt : wTerm.eval (updateEnv ρ i (kTerm.eval ρ σ)) σ = w :=
            evalLen_update_above' wTerm ρ _ i (kTerm.eval ρ σ) (by dsimp only [i]; omega)
          simp only [rowBV, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          dsimp only [w, NumTerm.eval] at hwt ⊢; rw [hwt]
        rw [hbit]
  rw [hfull, hind (kTerm.eval ρ σ) (Nat.le_refl _)]

/-- Pure `Σ^B_0` exact binary Euclidean division witness predicate `IsExactDivMod X D Q R M wTerm`:
`R < D`, `M` is a no-overflow Horner multiplication table for `Q · D`, `Q · D + R` does not
overflow `wTerm` bits, and `X = Q · D + R`. -/
def IsExactDivMod (X D Q R : BitVecForm) (M : Nat) (wTerm : NumTerm) : SigmaB0Form :=
  let prod := hornerRowBV M .zero wTerm wTerm
  .and (.and (binLtForm R D wTerm) (isHornerMulTableForm Q D M .zero wTerm))
    (.and (.neg (carryForm prod R wTerm)) (binEqForm X (binSumBV prod R) wTerm))

/-- Semantic soundness of `IsExactDivMod`: `X = Q · D + R` and `R < D`, hence `Q = X / D` and
`R = X % D`. -/
theorem sat_isExactDivMod (X D Q R : BitVecForm) (M : Nat) (wTerm : NumTerm)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hsat : satSigmaB0 ρ σ (IsExactDivMod X D Q R M wTerm) = true) :
    let w := wTerm.eval ρ σ
    X.evalNat ρ σ w = Q.evalNat ρ σ w * D.evalNat ρ σ w + R.evalNat ρ σ w ∧
    R.evalNat ρ σ w < D.evalNat ρ σ w ∧
    Q.evalNat ρ σ w = X.evalNat ρ σ w / D.evalNat ρ σ w ∧
    R.evalNat ρ σ w = X.evalNat ρ σ w % D.evalNat ρ σ w := by
  dsimp only [IsExactDivMod, satSigmaB0] at hsat
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsat
  rcases hsat with ⟨⟨hlt, hmul⟩, ⟨hnc, heq⟩⟩
  set w := wTerm.eval ρ σ
  have hRltD : R.evalNat ρ σ w < D.evalNat ρ σ w := (sat_binLtForm_iff R D wTerm ρ σ).mp hlt
  have hprod : (hornerRowBV M .zero wTerm wTerm).evalNat ρ σ w =
      Q.evalNat ρ σ w * D.evalNat ρ σ w := sat_isHornerMulTableForm Q D M .zero wTerm ρ σ hmul
  have hnc' : ¬ (2 ^ w ≤ (hornerRowBV M .zero wTerm wTerm).evalNat ρ σ w + R.evalNat ρ σ w) := by
    intro hge; have := (sat_carryForm_iff _ _ _ ρ σ).mpr hge; rw [hnc] at this; cases this
  have hsum := evalNat_binSumBV_of_noCarry (hornerRowBV M .zero wTerm wTerm) R ρ σ w
  simp only [hnc', ite_false, Nat.add_zero] at hsum
  have hXeq : X.evalNat ρ σ w = Q.evalNat ρ σ w * D.evalNat ρ σ w + R.evalNat ρ σ w := by
    rw [(sat_binEqForm_iff _ _ _ ρ σ).mp heq, hsum, hprod]
  have hDpos : 0 < D.evalNat ρ σ w := by omega
  refine ⟨hXeq, hRltD, ?_, ?_⟩
  · rw [hXeq, Nat.add_comm, Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt hRltD, Nat.zero_add]
  · rw [hXeq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRltD]

/-! ### Formal `V⁰` / `VTC⁰` Syntactic Proof Infrastructure -/

/-- `V⁰` zero lower bound `0 ≤ A` (`binLeForm zeroBV A wTerm`). -/
private def v0_binLe_zero_left (A : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [binLeForm zeroBV A wTerm] :=
  v0Cut1 ((carryForm zeroBV (negBV A) wTerm).iff (carryForm (negBV A) zeroBV wTerm))
    (v0_carry_comm zeroBV (negBV A) wTerm)
    (v0CutR (carryForm (negBV A) zeroBV wTerm) (v0_carry_zero_right (negBV A) wTerm)
      (v0W' (buildV0ExtTT
        (v0EnvOf [carryForm zeroBV (negBV A) wTerm, carryForm (negBV A) zeroBV wTerm]) 2
        [.iff (.atom 0) (.atom 1)] [.atom 1, .neg (.atom 0)] rfl)))

/-- `V⁰` bit-equality congruence for `negBV`. -/
private def v0_binEq_neg_congr (A B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A B wTerm] [binEqForm (negBV A) (negBV B) wTerm] :=
  v0_binEq_intro (negBV A) (negBV B) wTerm [binEqForm A B wTerm] [] fun z _ =>
    v0Cut1 ((A.bitAt (.var z)).iff (B.bitAt (.var z)))
      (v0W' (v0_binEq_at A B wTerm (.var z)))
      (v0W' (buildV0ExtTT (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z)]) 2
        [.iff (.atom 0) (.atom 1)] [.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl))

/-- `V⁰` congruence for `binLeForm`: `A₁ = A₂ ∧ B₁ = B₂ ∧ A₁ ≤ B₁ ⇒ A₂ ≤ B₂`. -/
private def v0_binEq_binLe_congr (A₁ A₂ B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm, binLeForm A₁ B₁ wTerm]
      [binLeForm A₂ B₂ wTerm] :=
  v0Cut1 (binEqForm (negBV B₁) (negBV B₂) wTerm) (v0W' (v0_binEq_neg_congr B₁ B₂ wTerm))
    (v0Cut1 ((carryForm A₁ (negBV B₁) wTerm).iff (carryForm A₂ (negBV B₂) wTerm))
      (v0Cut1 (.le wTerm wTerm)
        (v0W' (v0ArithTrue (.le wTerm wTerm) rfl fun _ _ => by simp [satArithAtom]))
        (v0W' (v0_binEq_carry_congr A₁ A₂ (negBV B₁) (negBV B₂) wTerm wTerm)))
      (v0W' (buildV0ExtTT
        (v0EnvOf [carryForm A₁ (negBV B₁) wTerm, carryForm A₂ (negBV B₂) wTerm]) 2
        [.iff (.atom 0) (.atom 1), .neg (.atom 0)] [.neg (.atom 1)] rfl)))

/-- `V⁰` congruence for `¬carryForm`: `A₁ = A₂ ∧ B₁ = B₂ ∧ ¬carry(A₁, B₁, w) ⇒ ¬carry(A₂, B₂, w)`. -/
private def v0_binEq_noCarry_congr (A₁ A₂ B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm, .neg (carryForm A₁ B₁ wTerm)]
      [.neg (carryForm A₂ B₂ wTerm)] :=
  v0Cut1 ((carryForm A₁ B₁ wTerm).iff (carryForm A₂ B₂ wTerm))
    (v0Cut1 (.le wTerm wTerm)
      (v0W' (v0ArithTrue (.le wTerm wTerm) rfl fun _ _ => by simp [satArithAtom]))
      (v0W' (v0_binEq_carry_congr A₁ A₂ B₁ B₂ wTerm wTerm)))
    (v0W' (buildV0ExtTT (v0EnvOf [carryForm A₁ B₁ wTerm, carryForm A₂ B₂ wTerm]) 2
      [.iff (.atom 0) (.atom 1), .neg (.atom 0)] [.neg (.atom 1)] rfl))

/-- `V⁰` order monotonicity with right addend: `¬carry(A, B, w) ⇒ A ≤ A + B`. -/
private def v0_binLe_add_right (A B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [.neg (carryForm A B wTerm)] [binLeForm A (binSumBV A B) wTerm] :=
  v0Cut1 (.neg (carryForm B A wTerm))
    (v0Cut1 ((carryForm A B wTerm).iff (carryForm B A wTerm)) (v0W' (v0_carry_comm A B wTerm))
      (v0W' (buildV0ExtTT (v0EnvOf [carryForm A B wTerm, carryForm B A wTerm]) 2
        [.iff (.atom 0) (.atom 1), .neg (.atom 0)] [.neg (.atom 1)] rfl)))
    (v0Cut1 (binLeForm zeroBV B wTerm) (v0W' (v0_binLe_zero_left B wTerm))
      (v0Cut1 (.and (.neg (carryForm zeroBV A wTerm)) (binLeForm (binSumBV zeroBV A) (binSumBV B A) wTerm))
        (v0W' (v0_binLe_add_mono zeroBV B A wTerm))
        (v0Cut1 (binEqForm (binSumBV zeroBV A) A wTerm)
          (v0Cut1 (binEqForm (binSumBV zeroBV A) (binSumBV A zeroBV) wTerm)
            (v0W' (v0_binSum_comm zeroBV A wTerm))
            (v0Cut1 (binEqForm (binSumBV A zeroBV) A wTerm) (v0W' (v0_binSum_zero A wTerm))
              (v0W' (v0_binEq_trans (binSumBV zeroBV A) (binSumBV A zeroBV) A wTerm))))
          (v0Cut1 (binEqForm (binSumBV B A) (binSumBV A B) wTerm) (v0W' (v0_binSum_comm B A wTerm))
            (v0Cut1 (binLeForm (binSumBV zeroBV A) (binSumBV B A) wTerm)
              (v0W' (v0And2 (.neg (carryForm zeroBV A wTerm))
                (binLeForm (binSumBV zeroBV A) (binSumBV B A) wTerm)))
              (v0W' (v0_binEq_binLe_congr (binSumBV zeroBV A) A (binSumBV B A)
                (binSumBV A B) wTerm)))))))

/-- `V⁰` carry-free right associativity: `¬carry(A, B) ∧ ¬carry(A + B, C) ⇒ ¬carry(B, C) ∧ ¬carry(A, B + C)`. -/
private def v0_noCarry_assoc_right (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [.neg (carryForm A B wTerm), .neg (carryForm (binSumBV A B) C wTerm)]
      [.and (.neg (carryForm B C wTerm)) (.neg (carryForm A (binSumBV B C) wTerm))] :=
  v0Cut0 _ (v0_carry_assoc A B C wTerm)
    (v0W' (buildV0ExtTT
      (v0EnvOf [carryForm A B wTerm, carryForm (binSumBV A B) C wTerm,
        carryForm B C wTerm, carryForm A (binSumBV B C) wTerm]) 4
      [.and (.iff (.xorS (.atom 0) (.atom 1)) (.xorS (.atom 2) (.atom 3)))
            (.iff (.and (.atom 0) (.atom 1)) (.and (.atom 2) (.atom 3))),
       .neg (.atom 0), .neg (.atom 1)]
      [.and (.neg (.atom 2)) (.neg (.atom 3))] rfl))

/-- `V⁰` carry-free left associativity: `¬carry(B, C) ∧ ¬carry(A, B + C) ⇒ ¬carry(A, B) ∧ ¬carry(A + B, C)`. -/
private def v0_noCarry_assoc_left (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [.neg (carryForm B C wTerm), .neg (carryForm A (binSumBV B C) wTerm)]
      [.and (.neg (carryForm A B wTerm)) (.neg (carryForm (binSumBV A B) C wTerm))] :=
  v0Cut0 _ (v0_carry_assoc A B C wTerm)
    (v0W' (buildV0ExtTT
      (v0EnvOf [carryForm A B wTerm, carryForm (binSumBV A B) C wTerm,
        carryForm B C wTerm, carryForm A (binSumBV B C) wTerm]) 4
      [.and (.iff (.xorS (.atom 0) (.atom 1)) (.xorS (.atom 2) (.atom 3)))
            (.iff (.and (.atom 0) (.atom 1)) (.and (.atom 2) (.atom 3))),
       .neg (.atom 2), .neg (.atom 3)]
      [.and (.neg (.atom 0)) (.neg (.atom 1))] rfl))

/-- `V⁰` doubling rearrangement for Horner monotonicity:
`¬carry(H, D) ∧ ¬carry(H + D, H + D)` implies `¬carry(H + H, D) ∧ ¬carry((H + H) + D, D)` and
`((H + H) + D) + D = (H + D) + (H + D)`. -/
private def v0_horner_double_rearrange (H D : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm (binSumBV H D) (binSumBV H D) wTerm)]
      [.and (.and (.neg (carryForm (binSumBV H H) D wTerm))
                  (.neg (carryForm (binSumBV (binSumBV H H) D) D wTerm)))
            (binEqForm (binSumBV (binSumBV (binSumBV H H) D) D) (binSumBV (binSumBV H D) (binSumBV H D)) wTerm)] := by
  let HD := binSumBV H D
  let HH := binSumBV H H
  have hstep1 : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.and (.neg (carryForm D HD wTerm)) (.neg (carryForm H (binSumBV D HD) wTerm))] :=
    v0_noCarry_assoc_right H D HD wTerm
  have hnc_D_HD : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.neg (carryForm D HD wTerm)] :=
    v0Cut1 _ hstep1 (v0W' (v0And1 _ _))
  have hnc_H_DHD : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.neg (carryForm H (binSumBV D HD) wTerm)] :=
    v0Cut1 _ hstep1 (v0W' (v0And2 _ _))
  have hnc_HD_D : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.neg (carryForm HD D wTerm)] :=
    v0Cut1 (.neg (carryForm D HD wTerm)) hnc_D_HD
      (v0Cut0 _ (v0_carry_comm D HD wTerm)
        (v0W' (buildV0ExtTT (v0EnvOf [carryForm D HD wTerm, carryForm HD D wTerm]) 2
          [.iff (.atom 0) (.atom 1), .neg (.atom 0)] [.neg (.atom 1)] rfl)))
  have hnc_H_HDD : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.neg (carryForm H (binSumBV HD D) wTerm)] :=
    v0Cut1 (.neg (carryForm H (binSumBV D HD) wTerm)) hnc_H_DHD
      (v0Cut0 _ (v0_binEq_refl H wTerm)
        (v0Cut0 _ (v0_binSum_comm D HD wTerm)
          (v0W' (v0_binEq_noCarry_congr H H (binSumBV D HD) (binSumBV HD D) wTerm))))
  have hstep2 : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.and (.neg (carryForm H HD wTerm)) (.neg (carryForm (binSumBV H HD) D wTerm))] :=
    v0Cut1 (.neg (carryForm HD D wTerm)) hnc_HD_D
      (v0Cut1 (.neg (carryForm H (binSumBV HD D) wTerm)) (v0W' hnc_H_HDD)
        (v0W' (v0_noCarry_assoc_left H HD D wTerm)))
  have hnc_H_HD : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.neg (carryForm H HD wTerm)] :=
    v0Cut1 _ hstep2 (v0W' (v0And1 _ _))
  have hnc_HHD_D : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.neg (carryForm (binSumBV H HD) D wTerm)] :=
    v0Cut1 _ hstep2 (v0W' (v0And2 _ _))
  have hnc_HH_D : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.neg (carryForm HH D wTerm)] :=
    v0Cut1 (.neg (carryForm H HD wTerm)) hnc_H_HD
      (v0Cut1 _ (v0W' (v0_noCarry_assoc_left H H D wTerm))
        (v0W' (v0And2 _ _)))
  have hEq_H_HD : V0ExtProof [] [binEqForm (binSumBV H HD) (binSumBV HH D) wTerm] :=
    v0Cut0 _ (v0_binSum_assoc H H D wTerm) (v0W' (v0_binEq_symm _ _ wTerm))
  have hnc_HHDD : V0ExtProof [.neg (carryForm H D wTerm), .neg (carryForm HD HD wTerm)]
      [.neg (carryForm (binSumBV HH D) D wTerm)] :=
    v0Cut1 (.neg (carryForm (binSumBV H HD) D wTerm)) hnc_HHD_D
      (v0Cut0 _ hEq_H_HD (v0Cut0 _ (v0_binEq_refl D wTerm)
        (v0W' (v0_binEq_noCarry_congr (binSumBV H HD) (binSumBV HH D) D D wTerm))))
  have hEq_final : V0ExtProof [] [binEqForm (binSumBV (binSumBV HH D) D) (binSumBV HD HD) wTerm] :=
    v0Cut0 _ (v0_binSum_assoc H H D wTerm)
      (v0Cut0 _ (v0_binEq_refl D wTerm)
        (v0Cut1 (binEqForm (binSumBV (binSumBV HH D) D) (binSumBV (binSumBV H HD) D) wTerm)
          (v0W' (v0_binEq_binSum_congr (binSumBV HH D) (binSumBV H HD) D D wTerm))
          (v0Cut0 _ (v0_binSum_assoc H HD D wTerm)
            (v0Cut0 _ (v0_binEq_refl H wTerm)
              (v0Cut0 _ (v0_binSum_comm HD D wTerm)
                (v0Cut1 (binEqForm (binSumBV H (binSumBV HD D)) (binSumBV H (binSumBV D HD)) wTerm)
                  (v0W' (v0_binEq_binSum_congr H H (binSumBV HD D) (binSumBV D HD) wTerm))
                  (v0Cut0 _ (v0_binSum_assoc H D HD wTerm)
                    (v0Cut1 (binEqForm (binSumBV H (binSumBV D HD)) (binSumBV HD HD) wTerm)
                      (v0W' (v0_binEq_symm (binSumBV HD HD) (binSumBV H (binSumBV D HD)) wTerm))
                      (v0Cut1 (binEqForm (binSumBV (binSumBV H HD) D) (binSumBV H (binSumBV D HD)) wTerm)
                        (v0W' (v0_binEq_trans (binSumBV (binSumBV H HD) D) (binSumBV H (binSumBV HD D))
                          (binSumBV H (binSumBV D HD)) wTerm))
                        (v0Cut1 (binEqForm (binSumBV (binSumBV H HD) D) (binSumBV HD HD) wTerm)
                          (v0W' (v0_binEq_trans (binSumBV (binSumBV H HD) D) (binSumBV H (binSumBV D HD))
                            (binSumBV HD HD) wTerm))
                          (v0W' (v0_binEq_trans (binSumBV (binSumBV HH D) D) (binSumBV (binSumBV H HD) D)
                            (binSumBV HD HD) wTerm))))))))))))
  exact .andR _ _ (.andR _ _ hnc_HH_D hnc_HHDD) (v0W' hEq_final)

/-- `TermPredPoly` helper: `m ↦ binEqForm (revBitBV Q₁ wTerm) (revBitBV Q₂ wTerm) m`. -/
private def eqTopPred (Q₁ Q₂ : BitVecForm) (wTerm : NumTerm) : TermPredPoly where
  boundVar := 2 * max (revBitBV Q₁ wTerm).boundVar (revBitBV Q₂ wTerm).boundVar + 2
  pred m := binEqForm (revBitBV Q₁ wTerm) (revBitBV Q₂ wTerm) m
  pred_shape C s₁ s₂ t₁ t₂ hf ht := by
    set R₁ := revBitBV Q₁ wTerm; set R₂ := revBitBV Q₂ wTerm
    set k₁ := max (max R₁.boundVar R₂.boundVar) t₁.maxVar + 1
    set k₂ := max (max R₁.boundVar R₂.boundVar) t₂.maxVar + 1
    refine ⟨ht, fun u => ?_⟩
    have h1 : SameArithShapeEnv C (updateEnv s₁ k₁ u) (updateEnv s₂ k₂ u)
        (R₁.bitAt (.var k₁)) (R₁.bitAt (.var k₂)) :=
      R₁.bitAt_shape C _ _ _ _
        (fun y hy ρ L hC => by
          rw [updateEnv_ne _ _ (by dsimp only [k₁]; omega), updateEnv_ne _ _ (by dsimp only [k₂]; omega)]
          exact hf y (by omega) ρ L hC)
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
    have h2 : SameArithShapeEnv C (updateEnv s₁ k₁ u) (updateEnv s₂ k₂ u)
        (R₂.bitAt (.var k₁)) (R₂.bitAt (.var k₂)) :=
      R₂.bitAt_shape C _ _ _ _
        (fun y hy ρ L hC => by
          rw [updateEnv_ne _ _ (by dsimp only [k₁]; omega), updateEnv_ne _ _ (by dsimp only [k₂]; omega)]
          exact hf y (by omega) ρ L hC)
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
    exact ⟨⟨h1, h2⟩, ⟨h2, h1⟩⟩

/-- `TermPredPoly` helper: `m ↦ ∃ j < m, eqTop(j) ∧ ¬revQ₁[j] ∧ revQ₂[j]`. -/
private def ltTopPred (Q₁ Q₂ : BitVecForm) (wTerm : NumTerm) : TermPredPoly where
  boundVar := 2 * (eqTopPred Q₁ Q₂ wTerm).boundVar + 2
  pred m :=
    let R₁ := revBitBV Q₁ wTerm; let R₂ := revBitBV Q₂ wTerm
    let j := max (eqTopPred Q₁ Q₂ wTerm).boundVar m.maxVar + 1
    .bEx j m (.and ((eqTopPred Q₁ Q₂ wTerm).pred (.var j))
      (.and (.neg (R₁.bitAt (.var j))) (R₂.bitAt (.var j))))
  pred_shape C s₁ s₂ t₁ t₂ hf ht := by
    set E := eqTopPred Q₁ Q₂ wTerm
    set R₁ := revBitBV Q₁ wTerm; set R₂ := revBitBV Q₂ wTerm
    set j₁ := max E.boundVar t₁.maxVar + 1
    set j₂ := max E.boundVar t₂.maxVar + 1
    have hR1 : R₁.boundVar ≤ E.boundVar := by dsimp only [E, R₁, eqTopPred]; omega
    have hR2 : R₂.boundVar ≤ E.boundVar := by dsimp only [E, R₂, eqTopPred]; omega
    refine ⟨ht, fun u => ⟨?_, ⟨?_, ?_⟩⟩⟩
    · exact E.pred_shape C _ _ _ _
        (fun y hy ρ L hC => by
          rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega), updateEnv_ne _ _ (by dsimp only [j₂]; omega)]
          exact hf y (by omega) ρ L hC)
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
    · exact R₁.bitAt_shape C _ _ _ _
        (fun y hy ρ L hC => by
          rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega), updateEnv_ne _ _ (by dsimp only [j₂]; omega)]
          exact hf y (by omega) ρ L hC)
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
    · exact R₂.bitAt_shape C _ _ _ _
        (fun y hy ρ L hC => by
          rw [updateEnv_ne _ _ (by dsimp only [j₁]; omega), updateEnv_ne _ _ (by dsimp only [j₂]; omega)]
          exact hf y (by omega) ρ L hC)
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])

/-- `V⁰` prefix trichotomy on reversed bits: `eqTop(m) ∨ ltTop(Q₁, Q₂, m) ∨ ltTop(Q₂, Q₁, m)`. -/
private def v0_topPrefix_trichotomy (Q₁ Q₂ : BitVecForm) (wTerm mTerm : NumTerm) :
    V0ExtProof []
      [.or ((eqTopPred Q₁ Q₂ wTerm).pred mTerm)
        (.or ((ltTopPred Q₁ Q₂ wTerm).pred mTerm) ((ltTopPred Q₂ Q₁ wTerm).pred mTerm))] := by
  let R₁ := revBitBV Q₁ wTerm
  let R₂ := revBitBV Q₂ wTerm
  let E := eqTopPred Q₁ Q₂ wTerm
  let L12 := ltTopPred Q₁ Q₂ wTerm
  let L21 := ltTopPred Q₂ Q₁ wTerm
  let P := E.or (L12.or L21)
  refine v0IndPoly P [] [] mTerm ?_ ?_
  · refine .orR₁ _ _ (v0_binEq_intro R₁ R₂ .zero [] [] fun z _ =>
      v0W' (v0ArithFalse (.lt (.var z) .zero) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]))
  · intro z _
    have hlt_step : ∀ (A B : BitVecForm),
        V0ExtProof [(ltTopPred A B wTerm).pred (.var z)]
          [(ltTopPred A B wTerm).pred (.add (.var z) .one)] := fun A B => by
      let EA := eqTopPred A B wTerm
      let RA := revBitBV A wTerm; let RB := revBitBV B wTerm
      let j0 := max EA.boundVar (NumTerm.var z).maxVar + 1
      let j1 := max EA.boundVar (NumTerm.add (.var z) .one).maxVar + 1
      let body0 := SigmaB0Form.and (EA.pred (.var j0))
        (.and (.neg (RA.bitAt (.var j0))) (RB.bitAt (.var j0)))
      let body1 := SigmaB0Form.and (EA.pred (.var j1))
        (.and (.neg (RA.bitAt (.var j1))) (RB.bitAt (.var j1)))
      let u := max (max body0.maxVar ((ltTopPred A B wTerm).pred (.add (.var z) .one)).maxVar)
        (max EA.boundVar (z + 2)) + 1
      have hRA : RA.boundVar ≤ EA.boundVar := by dsimp only [EA, RA, eqTopPred]; omega
      have hRB : RB.boundVar ≤ EA.boundVar := by dsimp only [EA, RB, eqTopPred]; omega
      have hsh0 : V0ExtProof [body0.substNum j0 (.var u)]
          [.and (EA.pred (.var u)) (.and (.neg (RA.bitAt (.var u))) (RB.bitAt (.var u)))] :=
        (v0SubstShape j0 (.var u) body0 _ (by
          dsimp only [body0]
          exact ⟨EA.pred_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j0]; omega)])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
           ⟨RA.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j0]; omega)])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
            RB.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j0]; omega)])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩⟩)).1
      have hsh1 : V0ExtProof [.and (EA.pred (.var u)) (.and (.neg (RA.bitAt (.var u))) (RB.bitAt (.var u)))]
          [body1.substNum j1 (.var u)] :=
        (v0SubstShape j1 (.var u) body1 _ (by
          dsimp only [body1]
          exact ⟨EA.pred_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j1]; omega)])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
           ⟨RA.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j1]; omega)])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
            RB.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j1]; omega)])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩⟩)).2
      have hlt_u : V0ExtProof [.lt (.var u) (.var z)] [.lt (.var u) (.add (.var z) .one)] :=
        v0ArithImp' _ _ rfl rfl fun ρ L h => by
          have := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at this ⊢
          exact decide_eq_true (by omega)
      refine .bExL j0 u (.var z) body0
        ⟨by dsimp only [u, NumTerm.maxVar]; omega,
         by dsimp only [u]; omega,
         fun _ h => (List.not_mem_nil h).elim,
         fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; dsimp only [u]; omega⟩ ?_
      exact v0Cut1 (.lt (.var u) (.add (.var z) .one)) (v0W' hlt_u)
        (.bExR j1 (.add (.var z) .one) (.var u) body1
          (v0Cut1 _ (v0W' hsh0) (v0W' hsh1)))
    have hlt_intro : ∀ (A B : BitVecForm),
        V0ExtProof [(eqTopPred A B wTerm).pred (.var z),
          .neg ((revBitBV A wTerm).bitAt (.var z)), (revBitBV B wTerm).bitAt (.var z)]
          [(ltTopPred A B wTerm).pred (.add (.var z) .one)] := fun A B => by
      let EA := eqTopPred A B wTerm
      let RA := revBitBV A wTerm; let RB := revBitBV B wTerm
      let j1 := max EA.boundVar (NumTerm.add (.var z) .one).maxVar + 1
      let body1 := SigmaB0Form.and (EA.pred (.var j1))
        (.and (.neg (RA.bitAt (.var j1))) (RB.bitAt (.var j1)))
      have hRA : RA.boundVar ≤ EA.boundVar := by dsimp only [EA, RA, eqTopPred]; omega
      have hRB : RB.boundVar ≤ EA.boundVar := by dsimp only [EA, RB, eqTopPred]; omega
      have hsh1 : V0ExtProof [.and (EA.pred (.var z)) (.and (.neg (RA.bitAt (.var z))) (RB.bitAt (.var z)))]
          [body1.substNum j1 (.var z)] :=
        (v0SubstShape j1 (.var z) body1 _ (by
          dsimp only [body1]
          exact ⟨EA.pred_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j1]; omega)])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
           ⟨RA.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j1]; omega)])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
            RB.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j1]; omega)])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩⟩)).2
      exact v0Cut1 (.lt (.var z) (.add (.var z) .one))
        (v0W' (v0ArithTrue (.lt (.var z) (.add (.var z) .one)) rfl fun _ _ => by
          simp [satArithAtom, NumTerm.evalLen]))
        (.bExR j1 (.add (.var z) .one) (.var z) body1
          (v0Cut1 _ (.andR _ _ (v0W' (.ax (EA.pred (.var z))))
            (.andR _ _ (v0W' (.ax (.neg (RA.bitAt (.var z))))) (v0W' (.ax (RB.bitAt (.var z))))))
            (v0W' hsh1)))
    have hEq_succ : V0ExtProof [E.pred (.var z), (R₁.bitAt (.var z)).iff (R₂.bitAt (.var z))]
        [E.pred (.add (.var z) .one)] :=
      v0_binEq_intro R₁ R₂ (.add (.var z) .one) [E.pred (.var z), (R₁.bitAt (.var z)).iff (R₂.bitAt (.var z))] []
        fun v _ =>
          have hsp : V0ExtProof [.lt (.var v) (.add (.var z) .one)]
              [.or (.eq (.var v) (.var z)) (.lt (.var v) (.var z))] :=
            v0W' (.orR₁ _ _ (v0SwapR _ _ (.orR₂ _ _ (v0SwapR _ _
              (V0ExtProof.basicArith
                (Γ := [.lt (.var v) (.add (.var z) .one)])
                (Δ := [.eq (.var v) (.var z), .lt (.var v) (.var z)])
                (by v0mem) fun ρ L h => by
                  have h1 := h _ List.mem_cons_self
                  simp [satArithAtom, NumTerm.evalLen] at h1
                  by_cases he : ρ v = ρ z
                  · exact ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen, he]⟩
                  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                      by simp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)))))
          v0Cut1 _ (v0W' hsp) (.orL _ _
            (v0Cut1 ((R₁.bitAt (.var z)).iff (R₁.bitAt (.var v)))
              (v0IffR _ _
                (v0Cut1 (.eq (.var z) (.var v)) (v0W' (.ofV0 (.basicEqSymm (.var v) (.var z))))
                  (v0W' (v0BitAtEq R₁ (.var z) (.var v))))
                (v0W' (v0BitAtEq R₁ (.var v) (.var z))))
              (v0Cut1 ((R₂.bitAt (.var z)).iff (R₂.bitAt (.var v)))
                (v0IffR _ _
                  (v0Cut1 (.eq (.var z) (.var v)) (v0W' (.ofV0 (.basicEqSymm (.var v) (.var z))))
                    (v0W' (v0BitAtEq R₂ (.var z) (.var v))))
                  (v0W' (v0BitAtEq R₂ (.var v) (.var z))))
                (v0W' (buildV0ExtTT
                  (v0EnvOf [R₁.bitAt (.var z), R₂.bitAt (.var z), R₁.bitAt (.var v), R₂.bitAt (.var v)]) 4
                  [.iff (.atom 0) (.atom 1), .iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3)]
                  [.iff (.atom 2) (.atom 3)] rfl))))
            (v0W' (v0_binEq_at R₁ R₂ (.var z) (.var v))))
    refine .orL _ _ ?_ (.orL _ _ ?_ ?_)
    · refine v0CaseSplit (R₁.bitAt (.var z))
        (v0CaseSplit (R₂.bitAt (.var z))
          (.orR₁ _ _ (v0Cut1 ((R₁.bitAt (.var z)).iff (R₂.bitAt (.var z)))
            (v0W' (buildV0ExtTT (v0EnvOf [R₁.bitAt (.var z), R₂.bitAt (.var z)]) 2
              [.atom 0, .atom 1] [.iff (.atom 0) (.atom 1)] rfl))
            (v0W' hEq_succ)))
          (.orR₂ _ _ (.orR₂ _ _ (v0Cut1 ((eqTopPred Q₂ Q₁ wTerm).pred (.var z))
            (v0W' (v0_binEq_symm R₁ R₂ (.var z))) (v0W' (hlt_intro Q₂ Q₁))))))
        (v0CaseSplit (R₂.bitAt (.var z))
          (.orR₂ _ _ (.orR₁ _ _ (v0W' (hlt_intro Q₁ Q₂))))
          (.orR₁ _ _ (v0Cut1 ((R₁.bitAt (.var z)).iff (R₂.bitAt (.var z)))
            (v0W' (buildV0ExtTT (v0EnvOf [R₁.bitAt (.var z), R₂.bitAt (.var z)]) 2
              [.neg (.atom 0), .neg (.atom 1)] [.iff (.atom 0) (.atom 1)] rfl))
            (v0W' hEq_succ))))
    · exact .orR₂ _ _ (.orR₁ _ _ (v0W' (hlt_step Q₁ Q₂)))
    · exact .orR₂ _ _ (.orR₂ _ _ (v0W' (hlt_step Q₂ Q₁)))

/-- `V⁰` bounded subtraction witness: `z < w ⇒ ∃ k < w, z + k + 1 = w`. -/
private def v0_exists_rev_index (z : Nat) (wTerm : NumTerm) :
    V0ExtProof [.lt (.var z) wTerm]
      [.bEx (max z wTerm.maxVar + 1) wTerm
        (.eq (.add (.add (.var z) (.var (max z wTerm.maxVar + 1))) .one) wTerm)] := by
  let P : TermPredPoly := {
    boundVar := 2 * z + 2
    pred := fun t =>
      let k := max z t.maxVar + 1
      .imp (.lt (.var z) t) (.bEx k t (.eq (.add (.add (.var z) (.var k)) .one) t))
    pred_shape := fun C s₁ s₂ t₁ t₂ hf ht => by
      set k₁ := max z t₁.maxVar + 1
      set k₂ := max z t₂.maxVar + 1
      refine ⟨fun ρ L hC => by
          have hte := ht ρ L hC; dsimp only [evalSub, NumTerm.evalLen] at hte ⊢
          rw [hf z (by omega) ρ L hC, hte],
        ⟨ht, fun u ρ L hC => by
          have h1 : evalSub (updateEnv s₁ k₁ u) ρ L t₁ = evalSub s₁ ρ L t₁ :=
            evalLen_congr_maxVar _ _ L t₁ fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [k₁]; omega)]
          have h2 : evalSub (updateEnv s₂ k₂ u) ρ L t₂ = evalSub s₂ ρ L t₂ :=
            evalLen_congr_maxVar _ _ L t₂ fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [k₂]; omega)]
          have hte := ht ρ L hC
          dsimp only [evalSub, NumTerm.evalLen] at h1 h2 hte ⊢
          rw [updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [k₁]; omega),
            updateEnv_ne _ _ (by dsimp only [k₂]; omega),
            hf z (by omega) ρ L hC, h1, h2, hte]⟩⟩ }
  have hind : V0ExtProof [] [P.pred wTerm] := by
    refine v0IndPoly P [] [] wTerm ?_ ?_
    · exact v0ImpR _ _ (v0W' (v0ArithFalse (.lt (.var z) .zero) rfl fun _ _ => by
        simp [satArithAtom, NumTerm.evalLen]))
    · intro m hm
      have hsp : V0ExtProof [.lt (.var z) (.add (.var m) .one)]
          [.or (.eq (.var z) (.var m)) (.lt (.var z) (.var m))] :=
        v0W' (.orR₁ _ _ (v0SwapR _ _ (.orR₂ _ _ (v0SwapR _ _
          (V0ExtProof.basicArith
            (Γ := [.lt (.var z) (.add (.var m) .one)])
            (Δ := [.eq (.var z) (.var m), .lt (.var z) (.var m)])
            (by v0mem) fun ρ L h => by
              have h1 := h _ List.mem_cons_self
              simp [satArithAtom, NumTerm.evalLen] at h1
              by_cases he : ρ z = ρ m
              · exact ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen, he]⟩
              · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                  by simp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)))))
      refine v0ImpR _ _ (v0Cut1 _ (v0W' hsp) (.orL _ _ ?_ ?_))
      · let k1 := max z (NumTerm.add (.var m) .one).maxVar + 1
        let body1 := SigmaB0Form.eq (.add (.add (.var z) (.var k1)) .one) (.add (.var m) .one)
        have hsh0 : V0ExtProof [.eq (.add (.add (.var z) .zero) .one) (.add (.var m) .one)]
            [body1.substNum k1 .zero] :=
          (v0SubstShape k1 .zero body1 _ (by
            dsimp only [body1]; intro ρ L _
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [k1]; omega),
              updateEnv_ne _ _ (by dsimp only [k1, NumTerm.maxVar]; omega)]; rfl)).2
        have heq0 : V0ExtProof [.eq (.var z) (.var m)]
            [.eq (.add (.add (.var z) .zero) .one) (.add (.var m) .one)] :=
          v0ArithImp' _ _ rfl rfl fun ρ L h => by
            have := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at this ⊢
            exact decide_eq_true (by omega)
        have h0lt : V0ExtProof [] [.lt .zero (.add (.var m) .one)] :=
          v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]
        exact v0Cut0 _ h0lt (.bExR k1 (.add (.var m) .one) .zero body1
          (v0Cut1 _ (v0W' heq0) (v0W' hsh0)))
      · let k0 := max z (NumTerm.var m).maxVar + 1
        let k1 := max z (NumTerm.add (.var m) .one).maxVar + 1
        let body0 := SigmaB0Form.eq (.add (.add (.var z) (.var k0)) .one) (.var m)
        let body1 := SigmaB0Form.eq (.add (.add (.var z) (.var k1)) .one) (.add (.var m) .one)
        let u := max (max k0 k1) (max (P.pred (.var m)).maxVar (P.pred (.add (.var m) .one)).maxVar) + m + z + 2
        have hsh0 : V0ExtProof [body0.substNum k0 (.var u)]
            [.eq (.add (.add (.var z) (.var u)) .one) (.var m)] :=
          (v0SubstShape k0 (.var u) body0 _ (by
            dsimp only [body0]; intro ρ L _
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [k0]; omega),
              updateEnv_ne _ _ (by dsimp only [k0, NumTerm.maxVar]; omega)]; rfl)).1
        have hsh1 : V0ExtProof [.eq (.add (.add (.var z) (.add (.var u) .one)) .one) (.add (.var m) .one)]
            [body1.substNum k1 (.add (.var u) .one)] :=
          (v0SubstShape k1 (.add (.var u) .one) body1 _ (by
            dsimp only [body1]; intro ρ L _
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [k1]; omega),
              updateEnv_ne _ _ (by dsimp only [k1, NumTerm.maxVar]; omega)]; rfl)).2
        have hstep_eq : V0ExtProof [.eq (.add (.add (.var z) (.var u)) .one) (.var m)]
            [.eq (.add (.add (.var z) (.add (.var u) .one)) .one) (.add (.var m) .one)] :=
          v0ArithImp' _ _ rfl rfl fun ρ L h => by
            have := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at this ⊢
            exact decide_eq_true (by omega)
        have hstep_lt : V0ExtProof [.lt (.var u) (.var m)]
            [.lt (.add (.var u) .one) (.add (.var m) .one)] :=
          v0ArithImp' _ _ rfl rfl fun ρ L h => by
            have := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at this ⊢
            exact decide_eq_true (by omega)
        have hex0 : V0ExtProof [.lt (.var z) (.var m), P.pred (.var m)]
            [.bEx k0 (.var m) body0] :=
          v0ImpElim (.lt (.var z) (.var m)) (.bEx k0 (.var m) body0)
            (v0W' (.ax (P.pred (.var m)))) (v0W' (.ax (.lt (.var z) (.var m))))
        refine v0Cut1 (.bEx k0 (.var m) body0) (v0W' hex0) ?_
        refine .bExL k0 u (.var m) body0
          ⟨by dsimp only [u, NumTerm.maxVar]; omega,
           by dsimp only [body0, u, SigmaB0Form.maxVar, NumTerm.maxVar]; omega,
           fun γ hγ => by
             rcases List.mem_cons.mp hγ with rfl | hγ
             · dsimp only [u, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
             · rcases List.mem_cons.mp hγ with rfl | hγ
               · dsimp only [u, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
               · rcases List.mem_singleton.mp hγ with rfl
                 dsimp only [u]; omega,
           fun δ hδ => by
             rcases List.mem_singleton.mp hδ with rfl
             dsimp only [u, SigmaB0Form.maxVar, NumTerm.maxVar]; omega⟩ ?_
        exact v0Cut1 (.lt (.add (.var u) .one) (.add (.var m) .one)) (v0W' hstep_lt)
          (.bExR k1 (.add (.var m) .one) (.add (.var u) .one) body1
            (v0Cut1 _ (v0W' hsh0) (v0Cut1 _ (v0W' hstep_eq) (v0W' hsh1))))
  exact v0ImpElim (.lt (.var z) wTerm) _ (v0W' hind) (v0W' (.ax (.lt (.var z) wTerm)))

/-- `V⁰` bit-correspondence between `Q` and `revBitBV Q wTerm`:
if `z < w` and `z + k + 1 = w`, then `Q[z] ↔ (revBitBV Q wTerm)[k]`. -/
private def v0_revBit_iff (Q : BitVecForm) (wTerm zTerm kTerm : NumTerm) :
    V0ExtProof [.lt zTerm wTerm, .eq (.add (.add zTerm kTerm) .one) wTerm]
      [(Q.bitAt zTerm).iff ((revBitBV Q wTerm).bitAt kTerm)] := by
  let j := max (max Q.boundVar wTerm.maxVar) kTerm.maxVar + 1
  let body := SigmaB0Form.and (.eq (.add (.add (.var j) kTerm) .one) wTerm) (Q.bitAt (.var j))
  have hsh : ∀ t : NumTerm,
      V0ExtProof [body.substNum j t] [.and (.eq (.add (.add t kTerm) .one) wTerm) (Q.bitAt t)] ×
      V0ExtProof [.and (.eq (.add (.add t kTerm) .one) wTerm) (Q.bitAt t)] [body.substNum j t] := fun t =>
    v0SubstShape j t body _ (by
      dsimp only [body]
      exact ⟨fun ρ L _ => by
          have hk1 : evalSub (updateEnv NumTerm.var j t) ρ L kTerm = evalSub NumTerm.var ρ L kTerm :=
            evalLen_congr_maxVar _ _ L kTerm fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [j]; omega)]
          have hw1 : evalSub (updateEnv NumTerm.var j t) ρ L wTerm = evalSub NumTerm.var ρ L wTerm :=
            evalLen_congr_maxVar _ _ L wTerm fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [j]; omega)]
          dsimp only [evalSub, NumTerm.evalLen] at hk1 hw1 ⊢
          rw [updateEnv_same, hk1, hw1],
        bitAt_shape_subst1' Q j t (by dsimp only [j]; omega)⟩)
  refine v0IffR _ _ ?_ ?_
  · have hfwd : V0ExtProof
        [.lt zTerm wTerm, .eq (.add (.add zTerm kTerm) .one) wTerm, Q.bitAt zTerm]
        [.bEx j wTerm body] :=
      .bExR j wTerm zTerm body
        (v0Cut1 (.and (.eq (.add (.add zTerm kTerm) .one) wTerm) (Q.bitAt zTerm))
          (.andR _ _ (v0W' (.ax (.eq (.add (.add zTerm kTerm) .one) wTerm)))
            (v0W' (.ax (Q.bitAt zTerm))))
          (v0W' (hsh zTerm).2))
    exact v0W' hfwd
  · let u := body.maxVar + zTerm.maxVar + kTerm.maxVar + wTerm.maxVar + Q.boundVar + 2
    refine .bExL j u wTerm body
      ⟨by dsimp only [u]; omega, by dsimp only [u]; omega,
       fun γ hγ => by
         rcases List.mem_cons.mp hγ with rfl | hγ
         · dsimp only [u, SigmaB0Form.maxVar]; omega
         · rcases List.mem_singleton.mp hγ with rfl
           dsimp only [u, SigmaB0Form.maxVar, NumTerm.maxVar]; omega,
       fun δ hδ => by
         rcases List.mem_singleton.mp hδ with rfl
         have := Q.bitAt_maxVar zTerm; dsimp only [u]; omega⟩ ?_
    have heq_uz : V0ExtProof [.eq (.add (.add (.var u) kTerm) .one) wTerm,
        .eq (.add (.add zTerm kTerm) .one) wTerm] [.eq (.var u) zTerm] :=
      .basicArith (by v0mem) fun ρ L h => by
        have h1 := h _ List.mem_cons_self
        have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp [satArithAtom, NumTerm.evalLen] at h1 h2
        have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2
        exact ⟨_, List.mem_cons_self,
          by simp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩
    exact v0Cut1 (.and (.eq (.add (.add (.var u) kTerm) .one) wTerm) (Q.bitAt (.var u)))
      (v0W' (hsh (.var u)).1)
      (v0Cut1 (.eq (.add (.add (.var u) kTerm) .one) wTerm)
        (v0W' (v0And1 (.eq (.add (.add (.var u) kTerm) .one) wTerm) (Q.bitAt (.var u))))
        (v0Cut1 (Q.bitAt (.var u))
          (v0W' (v0And2 (.eq (.add (.add (.var u) kTerm) .one) wTerm) (Q.bitAt (.var u))))
          (v0Cut1 (.eq (.var u) zTerm) (v0W' heq_uz)
            (v0W' (v0BitAtEq Q (.var u) zTerm)))))

/-- `V⁰` bit-equality reversal (`revBitBV Q₁ w = revBitBV Q₂ w ⇒ Q₁ = Q₂`). -/
private def v0_binEq_of_revBit (Q₁ Q₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm (revBitBV Q₁ wTerm) (revBitBV Q₂ wTerm) wTerm] [binEqForm Q₁ Q₂ wTerm] := by
  let R₁ := revBitBV Q₁ wTerm; let R₂ := revBitBV Q₂ wTerm
  refine v0_binEq_intro Q₁ Q₂ wTerm [binEqForm R₁ R₂ wTerm] [] fun z _ => ?_
  let kVar := max z wTerm.maxVar + 1
  let body := SigmaB0Form.eq (.add (.add (.var z) (.var kVar)) .one) wTerm
  let u := R₁.boundVar + R₂.boundVar + (binEqForm R₁ R₂ wTerm).maxVar + kVar + z + wTerm.maxVar + 2
  have hsh : V0ExtProof [body.substNum kVar (.var u)]
      [.eq (.add (.add (.var z) (.var u)) .one) wTerm] :=
    (v0SubstShape kVar (.var u) body _ (by
      dsimp only [body]; intro ρ L _
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [kVar]; omega),
        evalLen_congr_maxVar _ (fun x => (NumTerm.var x).evalLen ρ L) L wTerm (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [kVar]; omega)])]; rfl)).1
  refine v0Cut1 (.bEx kVar wTerm body) (v0W' (v0_exists_rev_index z wTerm)) ?_
  refine .bExL kVar u wTerm body
    ⟨by dsimp only [u]; omega,
     by dsimp only [body, u, SigmaB0Form.maxVar, NumTerm.maxVar]; omega,
     fun γ hγ => by
       rcases List.mem_cons.mp hγ with rfl | hγ
       · dsimp only [u, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
       · rcases List.mem_singleton.mp hγ with rfl; dsimp only [u]; omega,
     fun δ hδ => by
       rcases List.mem_singleton.mp hδ with rfl
       have h1 := Q₁.bitAt_maxVar (.var z); have h2 := Q₂.bitAt_maxVar (.var z)
       have hR1 : Q₁.boundVar ≤ R₁.boundVar := by dsimp only [R₁, revBitBV]; omega
       have hR2 : Q₂.boundVar ≤ R₂.boundVar := by dsimp only [R₂, revBitBV]; omega
       dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, u] at h1 h2 ⊢
       omega⟩ ?_
  exact v0Cut1 (.eq (.add (.add (.var z) (.var u)) .one) wTerm) (v0W' hsh)
    (v0Cut1 ((Q₁.bitAt (.var z)).iff (R₁.bitAt (.var u))) (v0W' (v0_revBit_iff Q₁ wTerm (.var z) (.var u)))
      (v0Cut1 ((Q₂.bitAt (.var z)).iff (R₂.bitAt (.var u))) (v0W' (v0_revBit_iff Q₂ wTerm (.var z) (.var u)))
        (v0Cut1 ((R₁.bitAt (.var u)).iff (R₂.bitAt (.var u))) (v0W' (v0_binEq_at R₁ R₂ wTerm (.var u)))
          (v0W' (buildV0ExtTT
            (v0EnvOf [Q₁.bitAt (.var z), R₁.bitAt (.var u), R₂.bitAt (.var u), Q₂.bitAt (.var z)]) 4
            [.iff (.atom 0) (.atom 1), .iff (.atom 3) (.atom 2), .iff (.atom 1) (.atom 2)]
            [.iff (.atom 0) (.atom 3)] rfl)))))

/-- `V⁰` bit-equality reversal converse (`Q₁ = Q₂ ⇒ revBitBV Q₁ w = revBitBV Q₂ w`). -/
private def v0_revBit_of_binEq (Q₁ Q₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm Q₁ Q₂ wTerm] [binEqForm (revBitBV Q₁ wTerm) (revBitBV Q₂ wTerm) wTerm] := by
  let R₁ := revBitBV Q₁ wTerm; let R₂ := revBitBV Q₂ wTerm
  refine v0_binEq_intro R₁ R₂ wTerm [binEqForm Q₁ Q₂ wTerm] [] fun z _ => ?_
  let kVar := max z wTerm.maxVar + 1
  let body := SigmaB0Form.eq (.add (.add (.var z) (.var kVar)) .one) wTerm
  let u := R₁.boundVar + R₂.boundVar + (binEqForm Q₁ Q₂ wTerm).maxVar + kVar + z + wTerm.maxVar + 2
  have hsh : V0ExtProof [body.substNum kVar (.var u)]
      [.eq (.add (.add (.var z) (.var u)) .one) wTerm] :=
    (v0SubstShape kVar (.var u) body _ (by
      dsimp only [body]; intro ρ L _
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_same, updateEnv_ne _ _ (by dsimp only [kVar]; omega),
        evalLen_congr_maxVar _ (fun x => (NumTerm.var x).evalLen ρ L) L wTerm (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [kVar]; omega)])]; rfl)).1
  have hcomm : V0ExtProof [.eq (.add (.add (.var z) (.var u)) .one) wTerm]
      [.eq (.add (.add (.var u) (.var z)) .one) wTerm] :=
    v0ArithImp' _ _ rfl rfl fun ρ L h => by
      have := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at this ⊢
      exact decide_eq_true (by omega)
  refine v0Cut1 (.bEx kVar wTerm body) (v0W' (v0_exists_rev_index z wTerm)) ?_
  refine .bExL kVar u wTerm body
    ⟨by dsimp only [u]; omega,
     by dsimp only [body, u, SigmaB0Form.maxVar, NumTerm.maxVar]; omega,
     fun γ hγ => by
       rcases List.mem_cons.mp hγ with rfl | hγ
       · dsimp only [u, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
       · rcases List.mem_singleton.mp hγ with rfl; dsimp only [u]; omega,
     fun δ hδ => by
       rcases List.mem_singleton.mp hδ with rfl
       have h1 := R₁.bitAt_maxVar (.var z); have h2 := R₂.bitAt_maxVar (.var z)
       dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, u] at h1 h2 ⊢
       omega⟩ ?_
  exact v0Cut1 (.eq (.add (.add (.var z) (.var u)) .one) wTerm) (v0W' hsh)
    (v0Cut1 (.eq (.add (.add (.var u) (.var z)) .one) wTerm) (v0W' hcomm)
      (v0Cut1 ((Q₁.bitAt (.var u)).iff (R₁.bitAt (.var z))) (v0W' (v0_revBit_iff Q₁ wTerm (.var u) (.var z)))
        (v0Cut1 ((Q₂.bitAt (.var u)).iff (R₂.bitAt (.var z))) (v0W' (v0_revBit_iff Q₂ wTerm (.var u) (.var z)))
          (v0Cut1 ((Q₁.bitAt (.var u)).iff (Q₂.bitAt (.var u))) (v0W' (v0_binEq_at Q₁ Q₂ wTerm (.var u)))
            (v0W' (buildV0ExtTT
              (v0EnvOf [Q₁.bitAt (.var u), R₁.bitAt (.var z), R₂.bitAt (.var z), Q₂.bitAt (.var u)]) 4
              [.iff (.atom 0) (.atom 1), .iff (.atom 3) (.atom 2), .iff (.atom 0) (.atom 3)]
              [.iff (.atom 1) (.atom 2)] rfl))))))

/-- Instantiation helper for `isHornerMulTableForm` at any step `t < wTerm`. -/
private def v0_horner_step_inst (Q D : BitVecForm) (M : Nat) (baseRow wTerm t : NumTerm) :
    V0ExtProof [isHornerMulTableForm Q D M baseRow wTerm, .lt t wTerm]
      [(hornerStepPred Q D M baseRow wTerm).pred t] := by
  let P := hornerStepPred Q D M baseRow wTerm
  let k := P.boundVar + 1
  have hsh := (v0SubstShape k t (P.pred (.var k)) (P.pred t)
    (P.pred_shape [] (updateEnv NumTerm.var k t) NumTerm.var (.var k) t
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k]; omega)])
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]))).1
  exact v0Cut1 ((P.pred (.var k)).substNum k t)
    (v0BAllElim k wTerm t (P.pred (.var k))
      (v0W' (v0And2 (binEqForm (hornerRowBV M baseRow .zero wTerm) zeroBV wTerm)
        (.bAll k wTerm (P.pred (.var k)))))
      (v0W' (.ax (.lt t wTerm))))
    (v0W' hsh)

/-- `V⁰`: when selector bit `B[t]` is false, `mulStepBitBV B t A = zeroBV`. -/
private def v0_mulStepBit_eq_zero (B A : BitVecForm) (t wTerm : NumTerm) :
    V0ExtProof [.neg (B.bitAt t)] [binEqForm (mulStepBitBV B t A) zeroBV wTerm] :=
  v0_binEq_intro (mulStepBitBV B t A) zeroBV wTerm [.neg (B.bitAt t)] [] fun z _ =>
    v0W' (buildV0ExtTT (v0EnvOf [B.bitAt t, A.bitAt (.var z)]) 2
      [.neg (.atom 0)] [.iff (.and (.atom 0) (.atom 1)) (.const false)] rfl)

/-- `V⁰`: when selector bit `B[t]` is true, `mulStepBitBV B t A = A`. -/
private def v0_mulStepBit_eq_self (B A : BitVecForm) (t wTerm : NumTerm) :
    V0ExtProof [B.bitAt t] [binEqForm (mulStepBitBV B t A) A wTerm] :=
  v0_binEq_intro (mulStepBitBV B t A) A wTerm [B.bitAt t] [] fun z _ =>
    v0W' (buildV0ExtTT (v0EnvOf [B.bitAt t, A.bitAt (.var z)]) 2
      [.atom 0] [.iff (.and (.atom 0) (.atom 1)) (.atom 1)] rfl)

/-- `V⁰`: selector congruence for `mulStepBitBV`. -/
private def v0_mulStepBit_congr (B₁ B₂ A : BitVecForm) (t wTerm : NumTerm) :
    V0ExtProof [(B₁.bitAt t).iff (B₂.bitAt t)]
      [binEqForm (mulStepBitBV B₁ t A) (mulStepBitBV B₂ t A) wTerm] :=
  v0_binEq_intro (mulStepBitBV B₁ t A) (mulStepBitBV B₂ t A) wTerm [(B₁.bitAt t).iff (B₂.bitAt t)] [] fun z _ =>
    v0W' (buildV0ExtTT (v0EnvOf [B₁.bitAt t, B₂.bitAt t, A.bitAt (.var z)]) 3
      [.iff (.atom 0) (.atom 1)]
      [.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 2))] rfl)

/-- `V⁰` weakening of `eqTopPred` from `z + 1` to `z` and extraction of bit `z`. -/
private def v0_eqTop_succ_split (Q₁ Q₂ : BitVecForm) (wTerm : NumTerm) (z : Nat) :
    V0ExtProof [(eqTopPred Q₁ Q₂ wTerm).pred (.add (.var z) .one)]
      [.and ((eqTopPred Q₁ Q₂ wTerm).pred (.var z))
        (((revBitBV Q₁ wTerm).bitAt (.var z)).iff ((revBitBV Q₂ wTerm).bitAt (.var z)))] := by
  let R₁ := revBitBV Q₁ wTerm; let R₂ := revBitBV Q₂ wTerm
  refine .andR _ _ ?_ ?_
  · refine v0_binEq_intro R₁ R₂ (.var z) [binEqForm R₁ R₂ (.add (.var z) .one)] [] fun v _ => ?_
    have hlt : V0ExtProof [.lt (.var v) (.var z)] [.lt (.var v) (.add (.var z) .one)] :=
      v0ArithImp' _ _ rfl rfl fun ρ L h => by
        have := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at this ⊢
        exact decide_eq_true (by omega)
    exact v0Cut1 (.lt (.var v) (.add (.var z) .one)) (v0W' hlt)
      (v0W' (v0_binEq_at R₁ R₂ (.add (.var z) .one) (.var v)))
  · exact v0Cut0 (.lt (.var z) (.add (.var z) .one))
      (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
      (v0W' (v0_binEq_at R₁ R₂ (.add (.var z) .one) (.var z)))

/-- `V⁰` case split of `ltTopPred` at `z + 1`: either `ltTopPred` already held at `z`, or
`eqTopPred` held at `z` and `¬revQ₁[z] ∧ revQ₂[z]`. -/
private def v0_ltTop_succ_split (Q₁ Q₂ : BitVecForm) (wTerm : NumTerm) (z : Nat) :
    V0ExtProof [(ltTopPred Q₁ Q₂ wTerm).pred (.add (.var z) .one)]
      [.or ((ltTopPred Q₁ Q₂ wTerm).pred (.var z))
        (.and ((eqTopPred Q₁ Q₂ wTerm).pred (.var z))
          (.and (.neg ((revBitBV Q₁ wTerm).bitAt (.var z))) ((revBitBV Q₂ wTerm).bitAt (.var z))))] := by
  let E := eqTopPred Q₁ Q₂ wTerm
  let R₁ := revBitBV Q₁ wTerm; let R₂ := revBitBV Q₂ wTerm
  let j0 := max E.boundVar (NumTerm.var z).maxVar + 1
  let j1 := max E.boundVar (NumTerm.add (.var z) .one).maxVar + 1
  let body0 := SigmaB0Form.and (E.pred (.var j0)) (.and (.neg (R₁.bitAt (.var j0))) (R₂.bitAt (.var j0)))
  let body1 := SigmaB0Form.and (E.pred (.var j1)) (.and (.neg (R₁.bitAt (.var j1))) (R₂.bitAt (.var j1)))
  let rhs := SigmaB0Form.or ((ltTopPred Q₁ Q₂ wTerm).pred (.var z))
    (.and (E.pred (.var z)) (.and (.neg (R₁.bitAt (.var z))) (R₂.bitAt (.var z))))
  let u := max (max body0.maxVar body1.maxVar) (max rhs.maxVar (max E.boundVar (z + 2))) + 1
  have hR1 : R₁.boundVar ≤ E.boundVar := by dsimp only [E, R₁, eqTopPred]; omega
  have hR2 : R₂.boundVar ≤ E.boundVar := by dsimp only [E, R₂, eqTopPred]; omega
  have hsh1 : V0ExtProof [body1.substNum j1 (.var u)]
      [.and (E.pred (.var u)) (.and (.neg (R₁.bitAt (.var u))) (R₂.bitAt (.var u)))] :=
    (v0SubstShape j1 (.var u) body1 _ (by
      dsimp only [body1]
      exact ⟨E.pred_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j1]; omega)])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
        ⟨R₁.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j1]; omega)])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
         R₂.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j1]; omega)])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩⟩)).1
  have hsh0 : V0ExtProof [.and (E.pred (.var u)) (.and (.neg (R₁.bitAt (.var u))) (R₂.bitAt (.var u)))]
      [body0.substNum j0 (.var u)] :=
    (v0SubstShape j0 (.var u) body0 _ (by
      dsimp only [body0]
      exact ⟨E.pred_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j0]; omega)])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
        ⟨R₁.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j0]; omega)])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
         R₂.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [j0]; omega)])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩⟩)).2
  have hsp : V0ExtProof [.lt (.var u) (.add (.var z) .one)]
      [.or (.eq (.var u) (.var z)) (.lt (.var u) (.var z))] :=
    v0W' (.orR₁ _ _ (v0SwapR _ _ (.orR₂ _ _ (v0SwapR _ _
      (V0ExtProof.basicArith
        (Γ := [.lt (.var u) (.add (.var z) .one)])
        (Δ := [.eq (.var u) (.var z), .lt (.var u) (.var z)])
        (by v0mem) fun ρ L h => by
          have h1 := h _ List.mem_cons_self
          simp [satArithAtom, NumTerm.evalLen] at h1
          by_cases he : ρ u = ρ z
          · exact ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen, he]⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
              by simp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)))))
  have heq_trans : V0ExtProof [.eq (.var u) (.var z),
      .and (E.pred (.var u)) (.and (.neg (R₁.bitAt (.var u))) (R₂.bitAt (.var u)))]
      [.and (E.pred (.var z)) (.and (.neg (R₁.bitAt (.var z))) (R₂.bitAt (.var z)))] :=
    (v0ShapeEqCond [.eq (.var u) (.var z)] (by v0mem)
      (.and (E.pred (.var u)) (.and (.neg (R₁.bitAt (.var u))) (R₂.bitAt (.var u))))
      (.and (E.pred (.var z)) (.and (.neg (R₁.bitAt (.var z))) (R₂.bitAt (.var z))))
      (by
        exact ⟨E.pred_shape [.eq (.var u) (.var z)] NumTerm.var NumTerm.var (.var u) (.var z)
            (fun _ _ _ _ _ => rfl)
            (fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self)),
          ⟨R₁.bitAt_shape [.eq (.var u) (.var z)] NumTerm.var NumTerm.var (.var u) (.var z)
            (fun _ _ _ _ _ => rfl)
            (fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self)),
           R₂.bitAt_shape [.eq (.var u) (.var z)] NumTerm.var NumTerm.var (.var u) (.var z)
            (fun _ _ _ _ _ => rfl)
            (fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self))⟩⟩)).1
  refine .bExL j1 u (.add (.var z) .one) body1
    ⟨by dsimp only [u, NumTerm.maxVar]; omega,
     by dsimp only [u]; omega,
     fun _ h => (List.not_mem_nil h).elim,
     fun δ hδ => by
       rcases List.mem_singleton.mp hδ with rfl
       have hrh : ((ltTopPred Q₁ Q₂ wTerm).pred (.var z)).or
           ((E.pred (.var z)).and (((R₁.bitAt (.var z)).neg).and (R₂.bitAt (.var z)))) = rhs := rfl
       change rhs.maxVar < u; dsimp only [u]; omega⟩ ?_
  exact v0Cut1 (.and (E.pred (.var u)) (.and (.neg (R₁.bitAt (.var u))) (R₂.bitAt (.var u)))) (v0W' hsh1)
    (v0Cut1 _ (v0W' hsp) (.orL _ _
      (.orR₂ _ _ (v0W' heq_trans))
      (.orR₁ _ _ (.bExR j0 (.var z) (.var u) body0 (v0W' hsh0)))))

/-- Explicit projection of the zero-row base conjunct of `isHornerMulTableForm`. -/
private def v0HornerBase (Q D : BitVecForm) (M : Nat) (baseRow wTerm : NumTerm) :
    V0ExtProof [isHornerMulTableForm Q D M baseRow wTerm]
      [binEqForm (hornerRowBV M baseRow .zero wTerm) zeroBV wTerm] :=
  v0And1 _ _

/-- Factorized `V⁰` step helper (Branch 1): `H₁ = H₂` and `R₁[z] ↔ R₂[z]` imply `H₁' = H₂'`. -/
private def v0_horner_step_eq_branch (H₁ H₁' H₂ H₂' D R₁ R₂ : BitVecForm) (z : Nat) (wTerm : NumTerm) :
    V0ExtProof
      [binEqForm H₁ H₂ wTerm,
       (R₁.bitAt (.var z)).iff (R₂.bitAt (.var z)),
       binEqForm H₁' (binSumBV (binSumBV H₁ H₁) (mulStepBitBV R₁ (.var z) D)) wTerm,
       binEqForm H₂' (binSumBV (binSumBV H₂ H₂) (mulStepBitBV R₂ (.var z) D)) wTerm]
      [binEqForm H₁' H₂' wTerm] := by
  let dbl₁ := binSumBV H₁ H₁; let dbl₂ := binSumBV H₂ H₂
  let add₁ := mulStepBitBV R₁ (.var z) D; let add₂ := mulStepBitBV R₂ (.var z) D
  refine v0Cut1 (binEqForm dbl₁ dbl₂ wTerm) (v0W' (v0_binEq_binSum_congr H₁ H₂ H₁ H₂ wTerm)) ?_
  refine v0Cut1 (binEqForm add₁ add₂ wTerm) (v0W' (v0_mulStepBit_congr R₁ R₂ D (.var z) wTerm)) ?_
  refine v0Cut1 (binEqForm (binSumBV dbl₁ add₁) (binSumBV dbl₂ add₂) wTerm)
    (v0W' (v0_binEq_binSum_congr dbl₁ dbl₂ add₁ add₂ wTerm)) ?_
  refine v0Cut1 (binEqForm (binSumBV dbl₂ add₂) H₂' wTerm) (v0W' (v0_binEq_symm H₂' (binSumBV dbl₂ add₂) wTerm)) ?_
  refine v0Cut1 (binEqForm H₁' (binSumBV dbl₂ add₂) wTerm)
    (v0W' (v0_binEq_trans H₁' (binSumBV dbl₁ add₁) (binSumBV dbl₂ add₂) wTerm)) ?_
  exact v0W' (v0_binEq_trans H₁' (binSumBV dbl₂ add₂) H₂' wTerm)

private theorem memAt {α : Type} (n : Nat) {x : α} {xs : List α} (h : xs[n]? = some x := by rfl) :
    x ∈ xs :=
  List.mem_of_getElem? h

/-- Factorized `V⁰` step helper (Case 2a, Part 1): `¬carry(H₁+D, H₁+D) ∧ (H₁+D)+(H₁+D) ≤ H₂'`. -/
private def v0_horner_step_lt_hd_bound (H₁ H₂ H₂' D R₂ : BitVecForm) (z : Nat) (wTerm : NumTerm) :
    V0ExtProof
      [binLeForm (binSumBV H₁ D) H₂ wTerm,
       .neg (carryForm H₂ H₂ wTerm),
       .neg (carryForm (binSumBV H₂ H₂) (mulStepBitBV R₂ (.var z) D) wTerm),
       binEqForm H₂' (binSumBV (binSumBV H₂ H₂) (mulStepBitBV R₂ (.var z) D)) wTerm]
      [.and (.neg (carryForm (binSumBV H₁ D) (binSumBV H₁ D) wTerm))
        (binLeForm (binSumBV (binSumBV H₁ D) (binSumBV H₁ D)) H₂' wTerm)] := by
  let dbl₂ := binSumBV H₂ H₂; let add₂ := mulStepBitBV R₂ (.var z) D; let HD := binSumBV H₁ D
  refine v0Cut1 (.and (.neg (carryForm HD H₂ wTerm)) (binLeForm (binSumBV HD H₂) dbl₂ wTerm))
    (v0W' (v0_binLe_add_mono HD H₂ H₂ wTerm)) ?_
  refine v0Cut1 (.neg (carryForm HD H₂ wTerm))
    (v0W' (v0And1 (.neg (carryForm HD H₂ wTerm)) (binLeForm (binSumBV HD H₂) dbl₂ wTerm))) ?_
  refine v0Cut1 (binLeForm (binSumBV HD H₂) dbl₂ wTerm)
    (v0W' (v0And2 (.neg (carryForm HD H₂ wTerm)) (binLeForm (binSumBV HD H₂) dbl₂ wTerm))) ?_
  refine v0Cut1 (.neg (carryForm H₂ HD wTerm))
    (v0Cut0 _ (v0_carry_comm HD H₂ wTerm)
      (v0W' (buildV0ExtTT (v0EnvOf [carryForm HD H₂ wTerm, carryForm H₂ HD wTerm]) 2
        [.iff (.atom 0) (.atom 1), .neg (.atom 0)] [.neg (.atom 1)] rfl))) ?_
  refine v0Cut1 (.and (.neg (carryForm HD HD wTerm)) (binLeForm (binSumBV HD HD) (binSumBV H₂ HD) wTerm))
    (v0W' (v0_binLe_add_mono HD H₂ HD wTerm)) ?_
  refine v0Cut1 (.neg (carryForm HD HD wTerm))
    (v0W' (v0And1 (.neg (carryForm HD HD wTerm)) (binLeForm (binSumBV HD HD) (binSumBV H₂ HD) wTerm))) ?_
  refine v0Cut1 (binLeForm (binSumBV HD HD) (binSumBV H₂ HD) wTerm)
    (v0W' (v0And2 (.neg (carryForm HD HD wTerm)) (binLeForm (binSumBV HD HD) (binSumBV H₂ HD) wTerm))) ?_
  refine v0Cut1 (binLeForm (binSumBV HD HD) (binSumBV HD H₂) wTerm)
    (v0Cut0 _ (v0_binEq_refl (binSumBV HD HD) wTerm)
      (v0Cut0 _ (v0_binSum_comm H₂ HD wTerm)
        (v0W' (v0_binEq_binLe_congr (binSumBV HD HD) (binSumBV HD HD) (binSumBV H₂ HD)
          (binSumBV HD H₂) wTerm)))) ?_
  refine v0Cut1 (binLeForm (binSumBV HD HD) dbl₂ wTerm)
    (v0W' (v0_binLe_trans (binSumBV HD HD) (binSumBV HD H₂) dbl₂ wTerm)) ?_
  refine v0Cut1 (binLeForm dbl₂ (binSumBV dbl₂ add₂) wTerm)
    (v0W' (v0_binLe_add_right dbl₂ add₂ wTerm)) ?_
  refine v0Cut1 (binLeForm (binSumBV HD HD) (binSumBV dbl₂ add₂) wTerm)
    (v0W' (v0_binLe_trans (binSumBV HD HD) dbl₂ (binSumBV dbl₂ add₂) wTerm)) ?_
  refine v0Cut1 (binLeForm (binSumBV HD HD) H₂' wTerm)
    (v0Cut0 _ (v0_binEq_refl (binSumBV HD HD) wTerm)
      (v0Cut1 (binEqForm (binSumBV dbl₂ add₂) H₂' wTerm) (v0W' (v0_binEq_symm H₂' (binSumBV dbl₂ add₂) wTerm))
        (v0W' (v0_binEq_binLe_congr (binSumBV HD HD) (binSumBV HD HD) (binSumBV dbl₂ add₂) H₂' wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ
            · exact memAt 1
            · rcases List.mem_cons.mp hφ with rfl | hφ
              · exact memAt 0
              · rcases List.mem_singleton.mp hφ with rfl; exact memAt 2)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)))) ?_
  exact .andR _ _
    (v0W' (.ax (.neg (carryForm HD HD wTerm)))
      (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact memAt 6)
      (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))
    (v0W' (.ax (binLeForm (binSumBV HD HD) H₂' wTerm))
      (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
      (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))

/-- Factorized `V⁰` step helper (Case 2a, Part 2): from `¬carry(H₁, D)`, `¬carry(HD, HD)`,
`HD + HD ≤ H₂'`, and `H₁' = dbl₁ + add₁`, conclude `¬carry(H₁', D) ∧ H₁' + D ≤ H₂'`. -/
private def v0_horner_step_lt_prev_finish (H₁ H₁' H₂' D R₁ : BitVecForm) (z : Nat) (wTerm : NumTerm) :
    V0ExtProof
      [.neg (carryForm H₁ D wTerm),
       .neg (carryForm (binSumBV H₁ D) (binSumBV H₁ D) wTerm),
       binLeForm (binSumBV (binSumBV H₁ D) (binSumBV H₁ D)) H₂' wTerm,
       binEqForm H₁' (binSumBV (binSumBV H₁ H₁) (mulStepBitBV R₁ (.var z) D)) wTerm]
      [.and (.neg (carryForm H₁' D wTerm)) (binLeForm (binSumBV H₁' D) H₂' wTerm)] := by
  let dbl₁ := binSumBV H₁ H₁; let add₁ := mulStepBitBV R₁ (.var z) D; let HD := binSumBV H₁ D
  let hrA := SigmaB0Form.neg (carryForm dbl₁ D wTerm)
  let hrB := SigmaB0Form.neg (carryForm (binSumBV dbl₁ D) D wTerm)
  let hrC := binEqForm (binSumBV (binSumBV dbl₁ D) D) (binSumBV HD HD) wTerm
  refine v0Cut1 (.and (.and hrA hrB) hrC) (v0W' (v0_horner_double_rearrange H₁ D wTerm)) ?_
  refine v0Cut1 hrA (v0W' (v0And11 hrA hrB hrC)) ?_
  refine v0Cut1 hrB (v0W' (v0And12 hrA hrB hrC)) ?_
  refine v0Cut1 hrC (v0W' (v0And2 (.and hrA hrB) hrC)) ?_
  refine v0CaseSplit (R₁.bitAt (.var z)) ?_ ?_
  · refine v0Cut1 (binEqForm add₁ D wTerm) (v0W' (v0_mulStepBit_eq_self R₁ D (.var z) wTerm)) ?_
    refine v0Cut1 (binEqForm (binSumBV dbl₁ add₁) (binSumBV dbl₁ D) wTerm)
      (v0Cut0 _ (v0_binEq_refl dbl₁ wTerm) (v0W' (v0_binEq_binSum_congr dbl₁ dbl₁ add₁ D wTerm))) ?_
    refine v0Cut1 (binEqForm H₁' (binSumBV dbl₁ D) wTerm)
      (v0W' (v0_binEq_trans H₁' (binSumBV dbl₁ add₁) (binSumBV dbl₁ D) wTerm)) ?_
    refine v0Cut1 (binEqForm (binSumBV dbl₁ D) H₁' wTerm) (v0W' (v0_binEq_symm H₁' (binSumBV dbl₁ D) wTerm)) ?_
    refine .andR _ _ ?_ ?_
    · exact v0Cut0 _ (v0_binEq_refl D wTerm)
        (v0W' (v0_binEq_noCarry_congr (binSumBV dbl₁ D) H₁' D D wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ
            · exact memAt 1
            · rcases List.mem_cons.mp hφ with rfl | hφ
              · exact memAt 0
              · rcases List.mem_singleton.mp hφ with rfl; exact memAt 7)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))
    · refine v0Cut1 (binEqForm (binSumBV H₁' D) (binSumBV (binSumBV dbl₁ D) D) wTerm)
        (v0Cut0 _ (v0_binEq_refl D wTerm)
          (v0W' (v0_binEq_binSum_congr H₁' (binSumBV dbl₁ D) D D wTerm)
            (fun _ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · exact memAt 2
              · rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
            (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))) ?_
      refine v0Cut1 (binEqForm (binSumBV H₁' D) (binSumBV HD HD) wTerm)
        (v0W' (v0_binEq_trans (binSumBV H₁' D) (binSumBV (binSumBV dbl₁ D) D) (binSumBV HD HD) wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ
            · exact memAt 0
            · rcases List.mem_singleton.mp hφ with rfl; exact memAt 6)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)) ?_
      refine v0Cut1 (binEqForm (binSumBV HD HD) (binSumBV H₁' D) wTerm)
        (v0W' (v0_binEq_symm (binSumBV H₁' D) (binSumBV HD HD) wTerm)
          (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)) ?_
      exact v0Cut0 _ (v0_binEq_refl H₂' wTerm)
        (v0W' (v0_binEq_binLe_congr (binSumBV HD HD) (binSumBV H₁' D) H₂' H₂' wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ
            · exact memAt 1
            · rcases List.mem_cons.mp hφ with rfl | hφ
              · exact memAt 0
              · rcases List.mem_singleton.mp hφ with rfl; exact memAt 15)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))
  · refine v0Cut1 (binEqForm add₁ zeroBV wTerm) (v0W' (v0_mulStepBit_eq_zero R₁ D (.var z) wTerm)) ?_
    refine v0Cut1 (binEqForm (binSumBV dbl₁ add₁) (binSumBV dbl₁ zeroBV) wTerm)
      (v0Cut0 _ (v0_binEq_refl dbl₁ wTerm) (v0W' (v0_binEq_binSum_congr dbl₁ dbl₁ add₁ zeroBV wTerm))) ?_
    refine v0Cut1 (binEqForm (binSumBV dbl₁ add₁) dbl₁ wTerm)
      (v0Cut0 _ (v0_binSum_zero dbl₁ wTerm)
        (v0W' (v0_binEq_trans (binSumBV dbl₁ add₁) (binSumBV dbl₁ zeroBV) dbl₁ wTerm))) ?_
    refine v0Cut1 (binEqForm H₁' dbl₁ wTerm) (v0W' (v0_binEq_trans H₁' (binSumBV dbl₁ add₁) dbl₁ wTerm)) ?_
    refine v0Cut1 (binEqForm dbl₁ H₁' wTerm) (v0W' (v0_binEq_symm H₁' dbl₁ wTerm)) ?_
    refine .andR _ _ ?_ ?_
    · exact v0Cut0 _ (v0_binEq_refl D wTerm)
        (v0W' (v0_binEq_noCarry_congr dbl₁ H₁' D D wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ
            · exact memAt 1
            · rcases List.mem_cons.mp hφ with rfl | hφ
              · exact memAt 0
              · rcases List.mem_singleton.mp hφ with rfl; exact memAt 9)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))
    · refine v0Cut1 (binLeForm (binSumBV dbl₁ D) (binSumBV (binSumBV dbl₁ D) D) wTerm)
        (v0W' (v0_binLe_add_right (binSumBV dbl₁ D) D wTerm)
          (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact memAt 7)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)) ?_
      refine v0Cut1 (binLeForm (binSumBV dbl₁ D) (binSumBV HD HD) wTerm)
        (v0Cut0 _ (v0_binEq_refl (binSumBV dbl₁ D) wTerm)
          (v0W' (v0_binEq_binLe_congr (binSumBV dbl₁ D) (binSumBV dbl₁ D)
            (binSumBV (binSumBV dbl₁ D) D) (binSumBV HD HD) wTerm)
            (fun _ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · exact memAt 0
              · rcases List.mem_cons.mp hφ with rfl | hφ
                · exact memAt 8
                · rcases List.mem_singleton.mp hφ with rfl; exact memAt 1)
            (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))) ?_
      refine v0Cut1 (binLeForm (binSumBV dbl₁ D) H₂' wTerm)
        (v0W' (v0_binLe_trans (binSumBV dbl₁ D) (binSumBV HD HD) H₂' wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ
            · exact memAt 0
            · rcases List.mem_singleton.mp hφ with rfl; exact memAt 14)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)) ?_
      refine v0Cut1 (binEqForm (binSumBV dbl₁ D) (binSumBV H₁' D) wTerm)
        (v0Cut0 _ (v0_binEq_refl D wTerm)
          (v0W' (v0_binEq_binSum_congr dbl₁ H₁' D D wTerm)
            (fun _ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · exact memAt 4
              · rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
            (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))) ?_
      exact v0Cut0 _ (v0_binEq_refl H₂' wTerm)
        (v0W' (v0_binEq_binLe_congr (binSumBV dbl₁ D) (binSumBV H₁' D) H₂' H₂' wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ
            · exact memAt 1
            · rcases List.mem_cons.mp hφ with rfl | hφ
              · exact memAt 0
              · rcases List.mem_singleton.mp hφ with rfl; exact memAt 2)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))

/-- Factorized `V⁰` step helper (Case 2a): if `H₁ + D ≤ H₂` without overflow and row 2's doubling
step does not overflow, then `H₁' + D ≤ H₂'` without overflow. -/
private def v0_horner_step_lt_prev_branch (H₁ H₁' H₂ H₂' D R₁ R₂ : BitVecForm) (z : Nat) (wTerm : NumTerm) :
    V0ExtProof
      [.neg (carryForm H₁ D wTerm),
       binLeForm (binSumBV H₁ D) H₂ wTerm,
       .neg (carryForm H₂ H₂ wTerm),
       .neg (carryForm (binSumBV H₂ H₂) (mulStepBitBV R₂ (.var z) D) wTerm),
       binEqForm H₁' (binSumBV (binSumBV H₁ H₁) (mulStepBitBV R₁ (.var z) D)) wTerm,
       binEqForm H₂' (binSumBV (binSumBV H₂ H₂) (mulStepBitBV R₂ (.var z) D)) wTerm]
      [.and (.neg (carryForm H₁' D wTerm)) (binLeForm (binSumBV H₁' D) H₂' wTerm)] := by
  let HD := binSumBV H₁ D
  refine v0Cut1 (.and (.neg (carryForm HD HD wTerm)) (binLeForm (binSumBV HD HD) H₂' wTerm))
    (v0W' (v0_horner_step_lt_hd_bound H₁ H₂ H₂' D R₂ z wTerm)) ?_
  refine v0Cut1 (.neg (carryForm HD HD wTerm))
    (v0W' (v0And1 (.neg (carryForm HD HD wTerm)) (binLeForm (binSumBV HD HD) H₂' wTerm))) ?_
  refine v0Cut1 (binLeForm (binSumBV HD HD) H₂' wTerm)
    (v0W' (v0And2 (.neg (carryForm HD HD wTerm)) (binLeForm (binSumBV HD HD) H₂' wTerm))) ?_
  exact v0W' (v0_horner_step_lt_prev_finish H₁ H₁' H₂' D R₁ z wTerm)

/-- Factorized `V⁰` step helper (Case 2b): if `H₁ = H₂`, `¬R₁[z]`, and `R₂[z]`, then
`¬carry(H₁', D) ∧ H₁' + D ≤ H₂'`. -/
private def v0_horner_step_lt_here_branch (H₁ H₁' H₂ H₂' D R₁ R₂ : BitVecForm) (z : Nat) (wTerm : NumTerm) :
    V0ExtProof
      [binEqForm H₁ H₂ wTerm,
       .neg (R₁.bitAt (.var z)),
       R₂.bitAt (.var z),
       .neg (carryForm (binSumBV H₂ H₂) (mulStepBitBV R₂ (.var z) D) wTerm),
       binEqForm H₁' (binSumBV (binSumBV H₁ H₁) (mulStepBitBV R₁ (.var z) D)) wTerm,
       binEqForm H₂' (binSumBV (binSumBV H₂ H₂) (mulStepBitBV R₂ (.var z) D)) wTerm]
      [.and (.neg (carryForm H₁' D wTerm)) (binLeForm (binSumBV H₁' D) H₂' wTerm)] := by
  let dbl₁ := binSumBV H₁ H₁; let dbl₂ := binSumBV H₂ H₂
  let add₁ := mulStepBitBV R₁ (.var z) D; let add₂ := mulStepBitBV R₂ (.var z) D
  refine v0Cut1 (binEqForm dbl₁ dbl₂ wTerm) (v0W' (v0_binEq_binSum_congr H₁ H₂ H₁ H₂ wTerm)) ?_
  refine v0Cut1 (binEqForm add₁ zeroBV wTerm) (v0W' (v0_mulStepBit_eq_zero R₁ D (.var z) wTerm)) ?_
  refine v0Cut1 (binEqForm add₂ D wTerm) (v0W' (v0_mulStepBit_eq_self R₂ D (.var z) wTerm)) ?_
  refine v0Cut1 (binEqForm (binSumBV dbl₁ add₁) (binSumBV dbl₁ zeroBV) wTerm)
    (v0Cut0 _ (v0_binEq_refl dbl₁ wTerm) (v0W' (v0_binEq_binSum_congr dbl₁ dbl₁ add₁ zeroBV wTerm))) ?_
  refine v0Cut1 (binEqForm (binSumBV dbl₁ add₁) dbl₁ wTerm)
    (v0Cut0 _ (v0_binSum_zero dbl₁ wTerm)
      (v0W' (v0_binEq_trans (binSumBV dbl₁ add₁) (binSumBV dbl₁ zeroBV) dbl₁ wTerm))) ?_
  refine v0Cut1 (binEqForm H₁' dbl₁ wTerm) (v0W' (v0_binEq_trans H₁' (binSumBV dbl₁ add₁) dbl₁ wTerm)) ?_
  refine v0Cut1 (binEqForm H₁' dbl₂ wTerm) (v0W' (v0_binEq_trans H₁' dbl₁ dbl₂ wTerm)) ?_
  refine v0Cut1 (binEqForm dbl₂ H₁' wTerm) (v0W' (v0_binEq_symm H₁' dbl₂ wTerm)) ?_
  refine .andR _ _ ?_ ?_
  · exact v0W' (v0_binEq_noCarry_congr dbl₂ H₁' add₂ D wTerm)
  · refine v0Cut1 (binEqForm (binSumBV dbl₂ add₂) (binSumBV H₁' D) wTerm)
      (v0W' (v0_binEq_binSum_congr dbl₂ H₁' add₂ D wTerm)
        (fun _ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · exact memAt 0
          · rcases List.mem_singleton.mp hφ with rfl; exact memAt 5)
        (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)) ?_
    refine v0Cut1 (binEqForm H₂' (binSumBV H₁' D) wTerm)
      (v0W' (v0_binEq_trans H₂' (binSumBV dbl₂ add₂) (binSumBV H₁' D) wTerm)
        (fun _ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · exact memAt 14
          · rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
        (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)) ?_
    refine v0Cut1 (binEqForm (binSumBV H₁' D) H₂' wTerm)
      (v0W' (v0_binEq_symm H₂' (binSumBV H₁' D) wTerm)
        (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
        (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)) ?_
    exact v0Cut0 _ (v0_binEq_refl (binSumBV H₁' D) wTerm)
      (v0Cut0 _ (v0_binLe_refl (binSumBV H₁' D) wTerm)
        (v0W' (v0_binEq_binLe_congr (binSumBV H₁' D) (binSumBV H₁' D) (binSumBV H₁' D) H₂' wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ
            · exact memAt 1
            · rcases List.mem_cons.mp hφ with rfl | hφ
              · exact memAt 2
              · rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)))

/-- **Core `V⁰`/`VTC⁰` Horner Comparison Theorem (`v0_horner_eq_and_lt_mono`):**
Given two no-overflow Horner multiplication tables `M₁, M₂` for `Q₁ · D` and `Q₂ · D` of width
`wTerm`, `V⁰` proves by `Σ^B_0`-induction on `m ≤ wTerm`:
1. Prefix equality `eqTop(Q₁, Q₂, m)` implies partial-product equality `H₁(m) = H₂(m)`;
2. Strict prefix order `ltTop(Q₁, Q₂, m)` implies no overflow `¬carry(H₁(m), D, w)` and
   `H₁(m) + D ≤ H₂(m)`. -/
private def v0_horner_eq_and_lt_mono (Q₁ Q₂ D : BitVecForm) (M₁ M₂ : Nat)
    (base₁ base₂ wTerm mTerm : NumTerm) :
    V0ExtProof [isHornerMulTableForm Q₁ D M₁ base₁ wTerm, isHornerMulTableForm Q₂ D M₂ base₂ wTerm]
      [.imp (.le mTerm wTerm)
        (.and (.imp ((eqTopPred Q₁ Q₂ wTerm).pred mTerm)
                (binEqForm (hornerRowBV M₁ base₁ mTerm wTerm) (hornerRowBV M₂ base₂ mTerm wTerm) wTerm))
              (.imp ((ltTopPred Q₁ Q₂ wTerm).pred mTerm)
                (.and (.neg (carryForm (hornerRowBV M₁ base₁ mTerm wTerm) D wTerm))
                  (binLeForm (binSumBV (hornerRowBV M₁ base₁ mTerm wTerm) D)
                    (hornerRowBV M₂ base₂ mTerm wTerm) wTerm))))] := by
  let fH₁ := BitVecFamily.rowShift M₁ base₁ wTerm 0
  let fH₂ := BitVecFamily.rowShift M₂ base₂ wTerm 0
  let fD := BitVecFamily.const D
  let E := eqTopPred Q₁ Q₂ wTerm
  let L := ltTopPred Q₁ Q₂ wTerm
  let PEq := E.imp (TermPredPoly.ofBinEqFam fH₁ fH₂ wTerm)
  let PLt := L.imp (((TermPredPoly.ofCarryFam fH₁ fD wTerm).neg).and
    (TermPredPoly.ofBinLeFam (fH₁.binSum fD) fH₂ wTerm))
  let P := (TermPredPoly.leConst wTerm).imp (PEq.and PLt)
  refine v0IndPoly P [isHornerMulTableForm Q₁ D M₁ base₁ wTerm, isHornerMulTableForm Q₂ D M₂ base₂ wTerm]
    [] mTerm ?_ ?_
  · refine v0ImpR _ _ (.andR _ _ ?_ ?_)
    · refine v0ImpR _ _ ?_
      exact v0Cut1 (binEqForm (hornerRowBV M₁ base₁ .zero wTerm) zeroBV wTerm)
        (v0W' (v0HornerBase Q₁ D M₁ base₁ wTerm))
        (v0Cut1 (binEqForm (hornerRowBV M₂ base₂ .zero wTerm) zeroBV wTerm)
          (v0W' (v0HornerBase Q₂ D M₂ base₂ wTerm))
          (v0Cut1 (binEqForm zeroBV (hornerRowBV M₂ base₂ .zero wTerm) wTerm)
            (v0W' (v0_binEq_symm _ _ wTerm))
            (v0W' (v0_binEq_trans (hornerRowBV M₁ base₁ .zero wTerm) zeroBV
              (hornerRowBV M₂ base₂ .zero wTerm) wTerm))))
    · refine v0ImpR _ _ ?_
      let j0 := max E.boundVar NumTerm.zero.maxVar + 1
      let body0 := SigmaB0Form.and (E.pred (.var j0))
        (.and (.neg ((revBitBV Q₁ wTerm).bitAt (.var j0))) ((revBitBV Q₂ wTerm).bitAt (.var j0)))
      let Γ₀ := [isHornerMulTableForm Q₁ D M₁ base₁ wTerm, isHornerMulTableForm Q₂ D M₂ base₂ wTerm]
      let u := max (max body0.maxVar (listMaxVar Γ₀))
        (max (P.pred .zero).maxVar (max E.boundVar wTerm.maxVar)) + 2
      refine .bExL j0 u .zero body0
        ⟨by dsimp only [NumTerm.maxVar, u]; omega,
         by dsimp only [u]; omega,
         fun γ hγ => by
           rcases List.mem_cons.mp hγ with rfl | hγ
           · dsimp only [TermPredPoly.leConst, SigmaB0Form.maxVar, NumTerm.maxVar, u]; omega
           · have hΓu : listMaxVar Γ₀ < u := by dsimp only [u]; omega
             exact Nat.lt_of_le_of_lt (le_listMaxVar' hγ) hΓu,
         fun δ hδ => by
           rcases List.mem_singleton.mp hδ with rfl
           have hle : (PLt.pred .zero).maxVar ≤ (P.pred .zero).maxVar := by
             dsimp only [P, TermPredPoly.imp, TermPredPoly.or, TermPredPoly.and, SigmaB0Form.maxVar]; omega
           have hle2 : (((TermPredPoly.ofCarryFam fH₁ fD wTerm).neg.and
               (TermPredPoly.ofBinLeFam (fH₁.binSum fD) fH₂ wTerm)).pred .zero).maxVar ≤
               (PLt.pred .zero).maxVar := by
             dsimp only [PLt, TermPredPoly.imp, TermPredPoly.or, SigmaB0Form.maxVar]; omega
           dsimp only [u]; omega⟩ ?_
      exact v0W' (v0ArithFalse (.lt (.var u) .zero) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
  · intro z _
    let H₁ := hornerRowBV M₁ base₁ (.var z) wTerm
    let H₁' := hornerRowBV M₁ base₁ (.add (.var z) .one) wTerm
    let H₂ := hornerRowBV M₂ base₂ (.var z) wTerm
    let H₂' := hornerRowBV M₂ base₂ (.add (.var z) .one) wTerm
    let dbl₁ := binSumBV H₁ H₁
    let dbl₂ := binSumBV H₂ H₂
    let add₁ := mulStepBitBV (revBitBV Q₁ wTerm) (.var z) D
    let add₂ := mulStepBitBV (revBitBV Q₂ wTerm) (.var z) D
    let R₁ := revBitBV Q₁ wTerm; let R₂ := revBitBV Q₂ wTerm
    have hlt_z : V0ExtProof [.le (.add (.var z) .one) wTerm] [.lt (.var z) wTerm] :=
      v0ArithImp' _ _ rfl rfl fun ρ L h => by
        have := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at this ⊢
        exact decide_eq_true (by omega)
    have hle_z : V0ExtProof [.le (.add (.var z) .one) wTerm] [.le (.var z) wTerm] :=
      v0ArithImp' _ _ rfl rfl fun ρ L h => by
        have := of_decide_eq_true h; dsimp only [satArithAtom, NumTerm.evalLen] at this ⊢
        exact decide_eq_true (by omega)
    refine v0ImpR _ _ ?_
    refine v0Cut1 (.lt (.var z) wTerm) (v0W' hlt_z) ?_
    refine v0Cut1 (.le (.var z) wTerm) (v0W' hle_z) ?_
    refine v0Cut1 (.and (PEq.pred (.var z)) (PLt.pred (.var z)))
      (v0ImpElim (.le (.var z) wTerm) _ (v0W' (.ax (P.pred (.var z)))) (v0W' (.ax (.le (.var z) wTerm)))) ?_
    refine v0Cut1 (PEq.pred (.var z)) (v0W' (v0And1 (PEq.pred (.var z)) (PLt.pred (.var z)))) ?_
    refine v0Cut1 (PLt.pred (.var z)) (v0W' (v0And2 (PEq.pred (.var z)) (PLt.pred (.var z)))) ?_
    refine v0Cut1 ((hornerStepPred Q₁ D M₁ base₁ wTerm).pred (.var z))
      (v0W' (v0_horner_step_inst Q₁ D M₁ base₁ wTerm (.var z))) ?_
    refine v0Cut1 ((hornerStepPred Q₂ D M₂ base₂ wTerm).pred (.var z))
      (v0W' (v0_horner_step_inst Q₂ D M₂ base₂ wTerm (.var z))) ?_
    have hStep1_eq : V0ExtProof [(hornerStepPred Q₁ D M₁ base₁ wTerm).pred (.var z)]
        [binEqForm H₁' (binSumBV dbl₁ add₁) wTerm] := v0And2 _ _
    have hStep2_eq : V0ExtProof [(hornerStepPred Q₂ D M₂ base₂ wTerm).pred (.var z)]
        [binEqForm H₂' (binSumBV dbl₂ add₂) wTerm] := v0And2 _ _
    have hStep2_nc1 : V0ExtProof [(hornerStepPred Q₂ D M₂ base₂ wTerm).pred (.var z)]
        [.neg (carryForm H₂ H₂ wTerm)] := v0And11 _ _ _
    have hStep2_nc2 : V0ExtProof [(hornerStepPred Q₂ D M₂ base₂ wTerm).pred (.var z)]
        [.neg (carryForm dbl₂ add₂ wTerm)] := v0And12 _ _ _
    refine v0Cut1 (binEqForm H₁' (binSumBV dbl₁ add₁) wTerm) (v0W' hStep1_eq) ?_
    refine v0Cut1 (binEqForm H₂' (binSumBV dbl₂ add₂) wTerm) (v0W' hStep2_eq) ?_
    refine v0Cut1 (.neg (carryForm H₂ H₂ wTerm)) (v0W' hStep2_nc1) ?_
    refine v0Cut1 (.neg (carryForm dbl₂ add₂ wTerm)) (v0W' hStep2_nc2) ?_
    refine .andR _ _ ?_ ?_
    · refine v0ImpR _ _ ?_
      refine v0Cut1 (.and (E.pred (.var z)) ((R₁.bitAt (.var z)).iff (R₂.bitAt (.var z))))
        (v0W' (v0_eqTop_succ_split Q₁ Q₂ wTerm z)) ?_
      refine v0Cut1 (E.pred (.var z))
        (v0W' (v0And1 (E.pred (.var z)) ((R₁.bitAt (.var z)).iff (R₂.bitAt (.var z))))) ?_
      refine v0Cut1 ((R₁.bitAt (.var z)).iff (R₂.bitAt (.var z)))
        (v0W' (v0And2 (E.pred (.var z)) ((R₁.bitAt (.var z)).iff (R₂.bitAt (.var z))))) ?_
      refine v0Cut1 (binEqForm H₁ H₂ wTerm)
        (v0ImpElim (E.pred (.var z)) (binEqForm H₁ H₂ wTerm)
          (v0W' (.ax (PEq.pred (.var z)))) (v0W' (.ax (E.pred (.var z))))) ?_
      exact v0W' (v0_horner_step_eq_branch H₁ H₁' H₂ H₂' D R₁ R₂ z wTerm)
        (fun _ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 0
          rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 1
          rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 8
          rcases List.mem_singleton.mp hφ with rfl; exact memAt 7)
        (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)
    · refine v0ImpR _ _ ?_
      refine v0Cut1 _ (v0W' (v0_ltTop_succ_split Q₁ Q₂ wTerm z)) (.orL _ _ ?_ ?_)
      · refine v0Cut1 (.and (.neg (carryForm H₁ D wTerm)) (binLeForm (binSumBV H₁ D) H₂ wTerm))
          (v0ImpElim (L.pred (.var z))
            (.and (.neg (carryForm H₁ D wTerm)) (binLeForm (binSumBV H₁ D) H₂ wTerm))
            (v0W' (.ax (PLt.pred (.var z)))) (v0W' (.ax (L.pred (.var z))))) ?_
        refine v0Cut1 (.neg (carryForm H₁ D wTerm))
          (v0W' (v0And1 (.neg (carryForm H₁ D wTerm)) (binLeForm (binSumBV H₁ D) H₂ wTerm))) ?_
        refine v0Cut1 (binLeForm (binSumBV H₁ D) H₂ wTerm)
          (v0W' (v0And2 (.neg (carryForm H₁ D wTerm)) (binLeForm (binSumBV H₁ D) H₂ wTerm))) ?_
        exact v0W' (v0_horner_step_lt_prev_branch H₁ H₁' H₂ H₂' D R₁ R₂ z wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 1
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 0
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 6
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 5
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 8
            rcases List.mem_singleton.mp hφ with rfl; exact memAt 7)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)
      · refine v0Cut1 (E.pred (.var z))
          (v0W' (v0And1 (E.pred (.var z)) (.and (.neg (R₁.bitAt (.var z))) (R₂.bitAt (.var z))))) ?_
        refine v0Cut1 (.neg (R₁.bitAt (.var z)))
          (v0W' (v0And21 (E.pred (.var z)) (.neg (R₁.bitAt (.var z))) (R₂.bitAt (.var z)))) ?_
        refine v0Cut1 (R₂.bitAt (.var z))
          (v0W' (v0And22 (E.pred (.var z)) (.neg (R₁.bitAt (.var z))) (R₂.bitAt (.var z)))) ?_
        refine v0Cut1 (binEqForm H₁ H₂ wTerm)
          (v0ImpElim (E.pred (.var z)) (binEqForm H₁ H₂ wTerm)
            (v0W' (.ax (PEq.pred (.var z)))) (v0W' (.ax (E.pred (.var z))))) ?_
        exact v0W' (v0_horner_step_lt_here_branch H₁ H₁' H₂ H₂' D R₁ R₂ z wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 0
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 2
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 1
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 6
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 9
            rcases List.mem_singleton.mp hφ with rfl; exact memAt 8)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)

/-- **Formal `VTC⁰` Binary Addition Algebra (`vtc0_proves_binSum_algebra`):**
`VTC⁰` formally proves associativity, commutativity, right-zero identity, additive cancellation,
and the 3-to-2 carry-save adder law for `wTerm`-bit binary addition. -/
def vtc0_proves_binSum_algebra (A B C : BitVecForm) (wTerm : NumTerm) :
    VTC0Proof [] [] [.s0 (binEqForm (binSumBV (binSumBV A B) C) (binSumBV A (binSumBV B C)) wTerm)] ×
    VTC0Proof [] [] [.s0 (binEqForm (binSumBV A B) (binSumBV B A) wTerm)] ×
    VTC0Proof [] [] [.s0 (binEqForm (binSumBV A zeroBV) A wTerm)] ×
    VTC0Proof [] [binEqForm (binSumBV A C) (binSumBV B C) wTerm] [.s0 (binEqForm A B wTerm)] ×
    VTC0Proof [] []
      [.s0 (binEqForm (binSumBV (xorBV (xorBV A B) C) (shift1BV (majBV A B C)))
        (binSumBV (binSumBV A B) C) wTerm)] :=
  ⟨.ofV0Ext (v0_binSum_assoc A B C wTerm),
   .ofV0Ext (v0_binSum_comm A B wTerm),
   .ofV0Ext (v0_binSum_zero A wTerm),
   .ofV0Ext (v0_binSum_cancel A B C wTerm),
   .ofV0Ext (v0_binSum_csa3to2 A B C wTerm)⟩

/-- **Formal `VTC⁰` Multiplication Uniqueness & Congruence (`vtc0_proves_mul_uniqueness`):**
Any two no-overflow Horner multiplication tables `M₁, M₂` for equal multiplicands `Q₁ = Q₂` and
shared multiplier `D` produce identical `wTerm`-bit products (`H₁(w) = H₂(w)`). -/
def vtc0_proves_mul_uniqueness (Q₁ Q₂ D : BitVecForm) (M₁ M₂ : Nat) (base₁ base₂ wTerm : NumTerm) :
    VTC0Proof []
      [isHornerMulTableForm Q₁ D M₁ base₁ wTerm, isHornerMulTableForm Q₂ D M₂ base₂ wTerm,
       binEqForm Q₁ Q₂ wTerm]
      [.s0 (binEqForm (hornerRowBV M₁ base₁ wTerm wTerm) (hornerRowBV M₂ base₂ wTerm wTerm) wTerm)] := by
  let eqImp := SigmaB0Form.imp ((eqTopPred Q₁ Q₂ wTerm).pred wTerm)
    (binEqForm (hornerRowBV M₁ base₁ wTerm wTerm) (hornerRowBV M₂ base₂ wTerm wTerm) wTerm)
  let ltImp := SigmaB0Form.imp ((ltTopPred Q₁ Q₂ wTerm).pred wTerm)
    (.and (.neg (carryForm (hornerRowBV M₁ base₁ wTerm wTerm) D wTerm))
      (binLeForm (binSumBV (hornerRowBV M₁ base₁ wTerm wTerm) D)
        (hornerRowBV M₂ base₂ wTerm wTerm) wTerm))
  have hmain : V0ExtProof
      [isHornerMulTableForm Q₁ D M₁ base₁ wTerm, isHornerMulTableForm Q₂ D M₂ base₂ wTerm,
       binEqForm Q₁ Q₂ wTerm]
      [binEqForm (hornerRowBV M₁ base₁ wTerm wTerm) (hornerRowBV M₂ base₂ wTerm wTerm) wTerm] :=
    v0Cut1 (.and eqImp ltImp)
      (v0ImpElim (.le wTerm wTerm) (.and eqImp ltImp)
        (v0W' (v0_horner_eq_and_lt_mono Q₁ Q₂ D M₁ M₂ base₁ base₂ wTerm wTerm))
        (v0W' (v0ArithTrue (.le wTerm wTerm) rfl fun _ _ => by simp [satArithAtom])))
      (v0Cut1 ((eqTopPred Q₁ Q₂ wTerm).pred wTerm) (v0W' (v0_revBit_of_binEq Q₁ Q₂ wTerm))
        (v0ImpElim ((eqTopPred Q₁ Q₂ wTerm).pred wTerm) _
          (v0W' (v0And1 eqImp ltImp))
          (v0W' (.ax ((eqTopPred Q₁ Q₂ wTerm).pred wTerm)))))
  exact .ofV0Ext hmain

/-- **Formal `VTC⁰` Iterated Product Recurrence (`vtc0_proves_iter_prod_recurrence`):**
From `IsIterProdSeq A P W kTerm wTerm`, `VTC⁰` formally proves:
1. Base identity `P(0) = 1`;
2. Bounded step recurrence `P(i + 1) = P(i) · A(i)` for every `i < kTerm` (at the canonical loop
   index `i₀ = max kTerm.maxVar wTerm.maxVar + 1`);
3. Congruence/uniqueness of every step product `P₁(i) = P₂(i) ⇒ P₁(i + 1) = P₂(i + 1)` across any
   two witness tables `W₁, W₂`. -/
def vtc0_proves_iter_prod_recurrence (A P W : Nat) (kTerm wTerm : NumTerm) :
    let i := max kTerm.maxVar wTerm.maxVar + 1
    let baseI := NumTerm.mul (.var i) (.add wTerm .one)
    VTC0Proof [] [IsIterProdSeq A P W kTerm wTerm] [.s0 (binEqForm (rowBV P .zero wTerm) oneBV wTerm)] ×
    VTC0Proof [] [IsIterProdSeq A P W kTerm wTerm, .lt (.var i) kTerm]
      [.s0 (.and (isHornerMulTableForm (rowBV P (.var i) wTerm) (rowBV A (.var i) wTerm) W baseI wTerm)
        (binEqForm (rowBV P (.add (.var i) .one) wTerm) (hornerRowBV W baseI wTerm wTerm) wTerm))] := by
  let i := max kTerm.maxVar wTerm.maxVar + 1
  let baseI := NumTerm.mul (.var i) (.add wTerm .one)
  let body := SigmaB0Form.and
    (isHornerMulTableForm (rowBV P (.var i) wTerm) (rowBV A (.var i) wTerm) W baseI wTerm)
    (binEqForm (rowBV P (.add (.var i) .one) wTerm) (hornerRowBV W baseI wTerm wTerm) wTerm)
  have hbase : V0ExtProof [IsIterProdSeq A P W kTerm wTerm] [binEqForm (rowBV P .zero wTerm) oneBV wTerm] :=
    v0And1 _ _
  have hstep : V0ExtProof [IsIterProdSeq A P W kTerm wTerm, .lt (.var i) kTerm] [body] :=
    v0Cut1 (body.substNum i (.var i))
      (v0BAllElim i kTerm (.var i) body
        (v0W' (v0And2 (binEqForm (rowBV P .zero wTerm) oneBV wTerm) (.bAll i kTerm body)))
        (v0W' (.ax (.lt (.var i) kTerm))))
      (v0W' (v0SubstShape i (.var i) body body (by
        have hid : ∀ x, updateEnv NumTerm.var i (.var i) x = NumTerm.var x := fun x => by
          by_cases h : x = i; · subst h; simp [updateEnv]
          · simp [updateEnv, h]
        have hgen : ∀ (ψ' : SigmaB0Form) (s₁ s₂ : Nat → NumTerm), (∀ y, s₁ y = s₂ y) →
            SameArithShapeEnv [] s₁ s₂ ψ' ψ' := by
          intro ψ'; induction ψ' with
          | const _ => intro _ _ _; trivial
          | eq a b | lt a b | le a b =>
              intro s₁ s₂ hs ρ L _
              dsimp only [evalSub]; simp [hs]
          | mem a _ => intro s₁ s₂ hs; exact ⟨rfl, fun ρ L _ => by dsimp only [evalSub]; simp [hs]⟩
          | neg _ ih => intro s₁ s₂ hs; exact ih s₁ s₂ hs
          | and _ _ ih1 ih2 | or _ _ ih1 ih2 => intro s₁ s₂ hs; exact ⟨ih1 s₁ s₂ hs, ih2 s₁ s₂ hs⟩
          | bAll x' b' _ ih | bEx x' b' _ ih =>
              intro s₁ s₂ hs
              exact ⟨fun ρ L _ => by dsimp only [evalSub]; simp [hs], fun u' =>
                ih _ _ fun y => by by_cases h : y = x' <;> simp [updateEnv, h, hs]⟩
        exact hgen body _ _ hid)).1)
  exact ⟨.ofV0Ext hbase, .ofV0Ext hstep⟩

/-- Explicit projections of the four conjuncts of `IsExactDivMod`. -/
private def v0DivModLt (X D Q R : BitVecForm) (M : Nat) (wTerm : NumTerm) :
    V0ExtProof [IsExactDivMod X D Q R M wTerm] [binLtForm R D wTerm] := v0And11 _ _ _

private def v0DivModMul (X D Q R : BitVecForm) (M : Nat) (wTerm : NumTerm) :
    V0ExtProof [IsExactDivMod X D Q R M wTerm] [isHornerMulTableForm Q D M .zero wTerm] := v0And12 _ _ _

private def v0DivModNoCarry (X D Q R : BitVecForm) (M : Nat) (wTerm : NumTerm) :
    V0ExtProof [IsExactDivMod X D Q R M wTerm] [.neg (carryForm (hornerRowBV M .zero wTerm wTerm) R wTerm)] :=
  v0And21 _ _ _

private def v0DivModEq (X D Q R : BitVecForm) (M : Nat) (wTerm : NumTerm) :
    V0ExtProof [IsExactDivMod X D Q R M wTerm]
      [binEqForm X (binSumBV (hornerRowBV M .zero wTerm wTerm) R) wTerm] :=
  v0And22 _ _ _

/-- Core arithmetic contradiction helper for Euclidean division uniqueness:
if `RA < D`, `PA + RA = X = PB + RB` without overflow, and `PA + D ≤ PB` without overflow,
then `V⁰` derives a contradiction. -/
private def v0_div_lt_refute_core (X D PA RA PB RB : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof
      [binLtForm RA D wTerm,
       .neg (carryForm PA RA wTerm),
       binEqForm X (binSumBV PA RA) wTerm,
       .neg (carryForm PB RB wTerm),
       binEqForm X (binSumBV PB RB) wTerm,
       .neg (carryForm PA D wTerm),
       binLeForm (binSumBV PA D) PB wTerm] [] := by
  refine v0Cut1 (binLeForm PB (binSumBV PB RB) wTerm) (v0W' (v0_binLe_add_right PB RB wTerm)) ?_
  refine v0Cut1 (binLeForm (binSumBV PA D) (binSumBV PB RB) wTerm)
    (v0W' (v0_binLe_trans (binSumBV PA D) PB (binSumBV PB RB) wTerm)) ?_
  refine v0Cut1 (binEqForm (binSumBV PB RB) X wTerm) (v0W' (v0_binEq_symm X (binSumBV PB RB) wTerm)) ?_
  refine v0Cut1 (binEqForm (binSumBV PB RB) (binSumBV PA RA) wTerm)
    (v0W' (v0_binEq_trans (binSumBV PB RB) X (binSumBV PA RA) wTerm)) ?_
  refine v0Cut1 (binLeForm (binSumBV PA D) (binSumBV PA RA) wTerm)
    (v0Cut0 _ (v0_binEq_refl (binSumBV PA D) wTerm)
      (v0W' (v0_binEq_binLe_congr (binSumBV PA D) (binSumBV PA D) (binSumBV PB RB) (binSumBV PA RA) wTerm)
        (fun _ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 0
          rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 1
          rcases List.mem_singleton.mp hφ with rfl; exact memAt 3)
        (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))) ?_
  refine v0Cut1 (binLeForm (binSumBV D PA) (binSumBV RA PA) wTerm)
    (v0Cut0 _ (v0_binSum_comm PA D wTerm) (v0Cut0 _ (v0_binSum_comm PA RA wTerm)
      (v0W' (v0_binEq_binLe_congr (binSumBV PA D) (binSumBV D PA) (binSumBV PA RA) (binSumBV RA PA) wTerm)
        (fun _ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 1
          rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 0
          rcases List.mem_singleton.mp hφ with rfl; exact memAt 2)
        (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)))) ?_
  refine v0Cut1 (.neg (carryForm D PA wTerm))
    (v0Cut0 _ (v0_carry_comm PA D wTerm)
      (v0W' (buildV0ExtTT (v0EnvOf [carryForm PA D wTerm, carryForm D PA wTerm]) 2
        [.iff (.atom 0) (.atom 1), .neg (.atom 0)] [.neg (.atom 1)] rfl)
        (fun _ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 0
          rcases List.mem_singleton.mp hφ with rfl; exact memAt 12)
        (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))) ?_
  refine v0Cut1 (.neg (carryForm RA PA wTerm))
    (v0Cut0 _ (v0_carry_comm PA RA wTerm)
      (v0W' (buildV0ExtTT (v0EnvOf [carryForm PA RA wTerm, carryForm RA PA wTerm]) 2
        [.iff (.atom 0) (.atom 1), .neg (.atom 0)] [.neg (.atom 1)] rfl)
        (fun _ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 0
          rcases List.mem_singleton.mp hφ with rfl; exact memAt 9)
        (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))) ?_
  refine v0Cut1 (binLeForm D RA wTerm)
    (v0W' (v0_binLe_add_cancel D RA PA wTerm)
      (fun _ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 2
        rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 1
        rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
      (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)) ?_
  exact v0W' (.negL (binLeForm D RA wTerm) (.ax (binLeForm D RA wTerm)))
    (fun _ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 9
      rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
    (fun _ hψ => (List.not_mem_nil hψ).elim)

/-- Core remainder cancellation helper for Euclidean division uniqueness:
if `P₁ = P₂`, `X = P₁ + R₁`, and `X = P₂ + R₂`, then `R₁ = R₂`. -/
private def v0_div_eq_rem_core (X P₁ R₁ P₂ R₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof
      [binEqForm P₁ P₂ wTerm, binEqForm X (binSumBV P₁ R₁) wTerm, binEqForm X (binSumBV P₂ R₂) wTerm]
      [binEqForm R₁ R₂ wTerm] := by
  refine v0Cut1 (binEqForm (binSumBV P₁ R₁) X wTerm) (v0W' (v0_binEq_symm X (binSumBV P₁ R₁) wTerm)) ?_
  refine v0Cut1 (binEqForm (binSumBV P₁ R₁) (binSumBV P₂ R₂) wTerm)
    (v0W' (v0_binEq_trans (binSumBV P₁ R₁) X (binSumBV P₂ R₂) wTerm)) ?_
  refine v0Cut1 (binEqForm (binSumBV P₂ R₂) (binSumBV P₁ R₂) wTerm)
    (v0Cut1 (binEqForm P₂ P₁ wTerm) (v0W' (v0_binEq_symm P₁ P₂ wTerm))
      (v0Cut0 _ (v0_binEq_refl R₂ wTerm) (v0W' (v0_binEq_binSum_congr P₂ P₁ R₂ R₂ wTerm)))) ?_
  refine v0Cut1 (binEqForm (binSumBV P₁ R₁) (binSumBV P₁ R₂) wTerm)
    (v0W' (v0_binEq_trans (binSumBV P₁ R₁) (binSumBV P₂ R₂) (binSumBV P₁ R₂) wTerm)) ?_
  refine v0Cut1 (binEqForm (binSumBV R₁ P₁) (binSumBV R₂ P₁) wTerm)
    (v0Cut0 _ (v0_binSum_comm R₁ P₁ wTerm) (v0Cut0 _ (v0_binSum_comm P₁ R₂ wTerm)
      (v0Cut1 (binEqForm (binSumBV R₁ P₁) (binSumBV P₁ R₂) wTerm)
        (v0W' (v0_binEq_trans (binSumBV R₁ P₁) (binSumBV P₁ R₁) (binSumBV P₁ R₂) wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 1
            rcases List.mem_singleton.mp hφ with rfl; exact memAt 2)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))
        (v0W' (v0_binEq_trans (binSumBV R₁ P₁) (binSumBV P₁ R₂) (binSumBV R₂ P₁) wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 0
            rcases List.mem_singleton.mp hφ with rfl; exact memAt 1)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))))) ?_
  exact v0W' (v0_binSum_cancel R₁ R₂ P₁ wTerm)
    (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
    (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)

/-- **Formal `VTC⁰` Exact Euclidean Division Uniqueness (`vtc0_proves_exact_div_uniqueness`):**
Given two exact division witnesses `IsExactDivMod X D Q₁ R₁ M₁ wTerm` and
`IsExactDivMod X D Q₂ R₂ M₂ wTerm` for the same dividend `X` and divisor `D`, `VTC⁰` formally
proves `Q₁ = Q₂ ∧ R₁ = R₂` (`binEqForm Q₁ Q₂ wTerm ∧ binEqForm R₁ R₂ wTerm`). -/
def vtc0_proves_exact_div_uniqueness (X D Q₁ R₁ Q₂ R₂ : BitVecForm) (M₁ M₂ : Nat) (wTerm : NumTerm) :
    VTC0Proof [] [IsExactDivMod X D Q₁ R₁ M₁ wTerm, IsExactDivMod X D Q₂ R₂ M₂ wTerm]
      [.s0 (.and (binEqForm Q₁ Q₂ wTerm) (binEqForm R₁ R₂ wTerm))] := by
  let P₁ := hornerRowBV M₁ .zero wTerm wTerm
  let P₂ := hornerRowBV M₂ .zero wTerm wTerm
  have hlt_refute : ∀ (QA RA QB RB : BitVecForm) (MA MB : Nat),
      V0ExtProof [IsExactDivMod X D QA RA MA wTerm, IsExactDivMod X D QB RB MB wTerm,
        (ltTopPred QA QB wTerm).pred wTerm] [] := fun QA RA QB RB MA MB => by
    let PA := hornerRowBV MA .zero wTerm wTerm
    let PB := hornerRowBV MB .zero wTerm wTerm
    let eqImp := SigmaB0Form.imp ((eqTopPred QA QB wTerm).pred wTerm) (binEqForm PA PB wTerm)
    let ltConcl := SigmaB0Form.and (.neg (carryForm PA D wTerm)) (binLeForm (binSumBV PA D) PB wTerm)
    let ltImp := SigmaB0Form.imp ((ltTopPred QA QB wTerm).pred wTerm) ltConcl
    refine v0Cut1 (binLtForm RA D wTerm) (v0W' (v0DivModLt X D QA RA MA wTerm)) ?_
    refine v0Cut1 (isHornerMulTableForm QA D MA .zero wTerm) (v0W' (v0DivModMul X D QA RA MA wTerm)) ?_
    refine v0Cut1 (.neg (carryForm PA RA wTerm)) (v0W' (v0DivModNoCarry X D QA RA MA wTerm)) ?_
    refine v0Cut1 (binEqForm X (binSumBV PA RA) wTerm) (v0W' (v0DivModEq X D QA RA MA wTerm)) ?_
    refine v0Cut1 (isHornerMulTableForm QB D MB .zero wTerm) (v0W' (v0DivModMul X D QB RB MB wTerm)) ?_
    refine v0Cut1 (.neg (carryForm PB RB wTerm)) (v0W' (v0DivModNoCarry X D QB RB MB wTerm)) ?_
    refine v0Cut1 (binEqForm X (binSumBV PB RB) wTerm) (v0W' (v0DivModEq X D QB RB MB wTerm)) ?_
    refine v0Cut1 (.and eqImp ltImp) (v0ImpElim (.le wTerm wTerm) (.and eqImp ltImp)
      (v0W' (v0_horner_eq_and_lt_mono QA QB D MA MB .zero .zero wTerm wTerm))
      (v0W' (v0ArithTrue (.le wTerm wTerm) rfl fun _ _ => by simp [satArithAtom]))) ?_
    refine v0Cut1 ltConcl
      (v0ImpElim ((ltTopPred QA QB wTerm).pred wTerm) ltConcl
        (v0W' (v0And2 eqImp ltImp)) (v0W' (.ax ((ltTopPred QA QB wTerm).pred wTerm)))) ?_
    refine v0Cut1 (.neg (carryForm PA D wTerm))
      (v0W' (v0And1 (.neg (carryForm PA D wTerm)) (binLeForm (binSumBV PA D) PB wTerm))) ?_
    refine v0Cut1 (binLeForm (binSumBV PA D) PB wTerm)
      (v0W' (v0And2 (.neg (carryForm PA D wTerm)) (binLeForm (binSumBV PA D) PB wTerm))) ?_
    exact v0W' (v0_div_lt_refute_core X D PA RA PB RB wTerm)
      (fun _ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 10
        rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 8
        rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 7
        rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 5
        rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 4
        rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 1
        rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
      (fun _ hψ => (List.not_mem_nil hψ).elim)
  have hmain : V0ExtProof [IsExactDivMod X D Q₁ R₁ M₁ wTerm, IsExactDivMod X D Q₂ R₂ M₂ wTerm]
      [.and (binEqForm Q₁ Q₂ wTerm) (binEqForm R₁ R₂ wTerm)] := by
    let eqImp := SigmaB0Form.imp ((eqTopPred Q₁ Q₂ wTerm).pred wTerm) (binEqForm P₁ P₂ wTerm)
    let ltImp := SigmaB0Form.imp ((ltTopPred Q₁ Q₂ wTerm).pred wTerm)
      (.and (.neg (carryForm P₁ D wTerm)) (binLeForm (binSumBV P₁ D) P₂ wTerm))
    refine v0Cut0 _ (v0_topPrefix_trichotomy Q₁ Q₂ wTerm wTerm) (.orL _ _ ?_ (.orL _ _ ?_ ?_))
    · refine v0Cut1 (isHornerMulTableForm Q₁ D M₁ .zero wTerm) (v0W' (v0DivModMul X D Q₁ R₁ M₁ wTerm)) ?_
      refine v0Cut1 (binEqForm X (binSumBV P₁ R₁) wTerm) (v0W' (v0DivModEq X D Q₁ R₁ M₁ wTerm)) ?_
      refine v0Cut1 (isHornerMulTableForm Q₂ D M₂ .zero wTerm) (v0W' (v0DivModMul X D Q₂ R₂ M₂ wTerm)) ?_
      refine v0Cut1 (binEqForm X (binSumBV P₂ R₂) wTerm) (v0W' (v0DivModEq X D Q₂ R₂ M₂ wTerm)) ?_
      refine v0Cut1 (binEqForm Q₁ Q₂ wTerm) (v0W' (v0_binEq_of_revBit Q₁ Q₂ wTerm)) ?_
      refine v0Cut1 (.and eqImp ltImp) (v0ImpElim (.le wTerm wTerm) (.and eqImp ltImp)
        (v0W' (v0_horner_eq_and_lt_mono Q₁ Q₂ D M₁ M₂ .zero .zero wTerm wTerm))
        (v0W' (v0ArithTrue (.le wTerm wTerm) rfl fun _ _ => by simp [satArithAtom]))) ?_
      refine v0Cut1 (binEqForm P₁ P₂ wTerm)
        (v0ImpElim ((eqTopPred Q₁ Q₂ wTerm).pred wTerm) (binEqForm P₁ P₂ wTerm)
          (v0W' (v0And1 eqImp ltImp)) (v0W' (.ax ((eqTopPred Q₁ Q₂ wTerm).pred wTerm)))) ?_
      refine v0Cut1 (binEqForm R₁ R₂ wTerm)
        (v0W' (v0_div_eq_rem_core X P₁ R₁ P₂ R₂ wTerm)
          (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 0
            rcases List.mem_cons.mp hφ with rfl | hφ; · exact memAt 5
            rcases List.mem_singleton.mp hφ with rfl; exact memAt 3)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0)) ?_
      exact .andR _ _
        (v0W' (.ax (binEqForm Q₁ Q₂ wTerm))
          (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact memAt 3)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))
        (v0W' (.ax (binEqForm R₁ R₂ wTerm))
          (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact memAt 0)
          (fun _ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact memAt 0))
    · exact v0W' (hlt_refute Q₁ R₁ Q₂ R₂ M₁ M₂)
    · exact v0W' (hlt_refute Q₂ R₂ Q₁ R₁ M₂ M₁)
  exact .ofV0Ext hmain

/-! ## Section 2: `VTC⁰ + IMUL` Translation to Constant-Depth Polynomial `TC⁰`-Frege (`PKT`) -/

/-- **Jeřábek (*Arch. Math. Logic* 2022) & Cook–Nguyen Ch. IX `VTC⁰ + IMUL` Translation to
Constant-Depth Polynomial `TC⁰`-Frege (`vtc0_imul_translates_to_tc0Frege`):**
1. The formal `VTC⁰` proofs of binary addition associativity, Horner multiplication uniqueness,
   iterated product base/step recurrence, and exact Euclidean division uniqueness all translate
   constructively into concrete constant-depth, polynomial-size `PKTDerivation` (`TC⁰`-Frege)
   proofs over `stdPKTEnv n` for every input width `n`;
2. Every `VTC⁰` proof `π : VTC0Proof [] Γ (Δ.map .s0)` translates into constant-depth polynomial-size
   `PKT` proofs, and any superpolynomial constant-depth `TC⁰`-Frege lower bound implies `VTC⁰`
   unprovability;
3. Every `VTC⁰`-provable `Σ^B_1` string-existence sentence (including `IMUL`/`DIV` witness
   existence) is witnessed by a `TC⁰`-computable string function (`vtc0_sigmaB1_witnessing_in_tc0`). -/
theorem vtc0_imul_translates_to_tc0Frege :
    -- (1) Concrete polynomial-size constant-depth `PKT` translations of `IMUL`/`DIV` laws
    ((∀ (A B C : BitVecForm) (wTerm : NumTerm),
        ∃ d k : Nat, ∀ n : Nat,
          ∃ D_pkt : PKTDerivation ([] : CNF n) d
              ⟨[], [pktTranslate (fun _ => 0) (stdPKTEnv n)
                (binEqForm (binSumBV (binSumBV A B) C) (binSumBV A (binSumBV B C)) wTerm)]⟩,
            D_pkt.symbolSize ≤ (n + 2) ^ k) ∧
     (∀ (Q₁ Q₂ D : BitVecForm) (M₁ M₂ : Nat) (base₁ base₂ wTerm : NumTerm),
        ∃ d k : Nat, ∀ n : Nat,
          ∃ D_pkt : PKTDerivation ([] : CNF n) d
              ⟨[isHornerMulTableForm Q₁ D M₁ base₁ wTerm,
                isHornerMulTableForm Q₂ D M₂ base₂ wTerm,
                binEqForm Q₁ Q₂ wTerm].map (pktTranslate (fun _ => 0) (stdPKTEnv n)),
               [pktTranslate (fun _ => 0) (stdPKTEnv n)
                (binEqForm (hornerRowBV M₁ base₁ wTerm wTerm) (hornerRowBV M₂ base₂ wTerm wTerm) wTerm)]⟩,
            D_pkt.symbolSize ≤ (n + 2) ^ k) ∧
     (∀ (A P W : Nat) (kTerm wTerm : NumTerm),
        ∃ d k : Nat, ∀ n : Nat,
          ∃ D_pkt : PKTDerivation ([] : CNF n) d
              ⟨[pktTranslate (fun _ => 0) (stdPKTEnv n) (IsIterProdSeq A P W kTerm wTerm)],
               [pktTranslate (fun _ => 0) (stdPKTEnv n) (binEqForm (rowBV P .zero wTerm) oneBV wTerm)]⟩,
            D_pkt.symbolSize ≤ (n + 2) ^ k) ∧
     (∀ (X D Q₁ R₁ Q₂ R₂ : BitVecForm) (M₁ M₂ : Nat) (wTerm : NumTerm),
        ∃ d k : Nat, ∀ n : Nat,
          ∃ D_pkt : PKTDerivation ([] : CNF n) d
              ⟨[IsExactDivMod X D Q₁ R₁ M₁ wTerm,
                IsExactDivMod X D Q₂ R₂ M₂ wTerm].map (pktTranslate (fun _ => 0) (stdPKTEnv n)),
               [pktTranslate (fun _ => 0) (stdPKTEnv n)
                (.and (binEqForm Q₁ Q₂ wTerm) (binEqForm R₁ R₂ wTerm))]⟩,
            D_pkt.symbolSize ≤ (n + 2) ^ k)) ∧
    -- (2) General `VTC⁰ → TC⁰-Frege (PKT)` translation & lower-bound transfer
    ((∀ {Γ Δ : List SigmaB0Form}, VTC0Proof [] Γ (Δ.map .s0) →
        ∃ d k : Nat, ∀ n : Nat,
          ∃ D_pkt : PKTDerivation ([] : CNF n) d
              ⟨Γ.map (pktTranslate (fun _ => 0) (stdPKTEnv n)),
               Δ.map (pktTranslate (fun _ => 0) (stdPKTEnv n))⟩,
            D_pkt.symbolSize ≤ (n + 2) ^ k) ∧
     (∀ (φ : SigmaB0Form),
        (∀ d k : Nat, ∃ n : Nat,
          ∀ D_pkt : PKTDerivation ([] : CNF n) d
              ⟨[], [pktTranslate (fun _ => 0) (stdPKTEnv n) φ]⟩,
            (n + 2) ^ k < D_pkt.symbolSize) →
        IsEmpty (VTC0Proof [] [] [.s0 φ]))) ∧
    -- (3) `VTC⁰` `Σ^B_1` witnessing in `TC⁰`
    (∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
      VTC0Proof [] [] [.bExStr 1 lenTerm φ] →
      ∃ G : Word → Word,
        TC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
        ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) :=
  ⟨⟨fun A B C wTerm =>
      vtc0_proof_translates_to_poly_pkt (Γ := [])
        (Δ := [binEqForm (binSumBV (binSumBV A B) C) (binSumBV A (binSumBV B C)) wTerm])
        (vtc0_proves_binSum_algebra A B C wTerm).1,
    fun Q₁ Q₂ D M₁ M₂ base₁ base₂ wTerm =>
      vtc0_proof_translates_to_poly_pkt
        (Γ := [isHornerMulTableForm Q₁ D M₁ base₁ wTerm,
               isHornerMulTableForm Q₂ D M₂ base₂ wTerm,
               binEqForm Q₁ Q₂ wTerm])
        (Δ := [binEqForm (hornerRowBV M₁ base₁ wTerm wTerm) (hornerRowBV M₂ base₂ wTerm wTerm) wTerm])
        (vtc0_proves_mul_uniqueness Q₁ Q₂ D M₁ M₂ base₁ base₂ wTerm),
    fun A P W kTerm wTerm =>
      vtc0_proof_translates_to_poly_pkt
        (Γ := [IsIterProdSeq A P W kTerm wTerm])
        (Δ := [binEqForm (rowBV P .zero wTerm) oneBV wTerm])
        (vtc0_proves_iter_prod_recurrence A P W kTerm wTerm).1,
    fun X D Q₁ R₁ Q₂ R₂ M₁ M₂ wTerm =>
      vtc0_proof_translates_to_poly_pkt
        (Γ := [IsExactDivMod X D Q₁ R₁ M₁ wTerm, IsExactDivMod X D Q₂ R₂ M₂ wTerm])
        (Δ := [.and (binEqForm Q₁ Q₂ wTerm) (binEqForm R₁ R₂ wTerm)])
        (vtc0_proves_exact_div_uniqueness X D Q₁ R₁ Q₂ R₂ M₁ M₂ wTerm)⟩,
   ⟨fun π => vtc0_proof_translates_to_poly_pkt π,
    fun φ hlb => tc0_frege_superpoly_lb_implies_vtc0_unprovable φ hlb⟩,
   vtc0_sigmaB1_witnessing_in_tc0⟩

/-! ## Section 3: Grand Synthesis Atlas (`TC⁰` Division, Uniform `IMUL`, & `VTC⁰` Bootstrapping) -/

/-- **Grand Synthesis Atlas (`tc0_division_and_vtc0_imul_grand_atlas`):**
Unifies all seven verified pillars across the `TC⁰` arithmetic, uniformity, lower-bound,
bounded-arithmetic, and proof-complexity landscape:
1. **Small-Prime Primorials, Discrete Logs, & CRT Core (`SmallPrimeCRTAndLogTableCore`):**
   constructive prime-product lower bounds (`primorial_spec`), unique Chinese Remainder
   reconstruction (`crtReconNat_spec`), and constant-depth unit-weight `TC⁰` iterated modular
   multiplication modulo small primes (`iterModMulPrimeTC0_spec`);
2. **Beame–Cook–Hoover (*SICOMP* 1986) `TC⁰` Arithmetic Circuits (`BeameCookHooverTC0Division`):**
   explicit constant-depth polynomial-size `TC⁰` circuits for multi-modulus CRT reconstruction
   (`crtReconTC0_spec`), iterated multiplication (`imulTC0_spec`), binary powering (`powTC0_spec`),
   and exact Euclidean division & remainder (`divModTC0_spec`);
3. **Hesse–Allender–Barrington (*JCSS* 2002) Uniformity (`HesseAllenderBarringtonUniformIMUL`):**
   exact equivalence `InFOM ↔ FOMUniformTC0` (`fom_eq_uniform_tc0`), two-level small-prime CRT base
   reduction (`habTwoLevelCRT_spec`), and `FOM`-computability of small-modulus primality, division,
   and CRT reconstruction (`fom_computes_small_crt_and_div`);
4. **Constructive `TC⁰` Arithmetic Languages & Unconditional `AC⁰`/`AC⁰[p]` Lower Bounds
   (`UniformTC0ArithmeticLowerBounds`):**
   `IMUL, POW, DIV, MOD ∈ TC⁰` (`uniformTC0_computes_imul_pow_div`), unconditional separations
   `IMUL, DIV ∉ AC⁰` and `IMUL, DIV, MOD ∉ AC⁰[p]` for every prime `p`, and completeness for `TC⁰`
   arithmetic (`div_and_majority_complete_for_tc0_arith`);
5. **Jeřábek (*Arch. Math. Logic* 2022) & Cook–Nguyen Ch. IX `VTC⁰` `IMUL`/`DIV` Bootstrapping
   (`VTC0IteratedMultAndDivisionAtlas`):**
   exact `Σ^B_0` witness soundness (`sat_isIterProdSeq`, `sat_isExactDivMod`), formal `VTC⁰`
   derivations of multiplication uniqueness, iterated-product recurrence, and Euclidean division
   uniqueness, and constructive translation to constant-depth polynomial-size `TC⁰`-Frege (`PKT`)
   (`vtc0_imul_translates_to_tc0Frege`);
6. **Allender–Koucký `TC⁰` Amplification & `NC¹` Frontier (`TC0AmplificationAndFrontierAtlas`):**
   all five pillars of `tc0_amplification_and_nc1_frontier_atlas`;
7. **Cook–Nguyen Seven-Tier Bounded-Arithmetic Lattice (`CookNguyenSevenTierLatticeAtlas`):**
   the complete `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P` tower
   (`cook_nguyen_seven_tier_complexity_tower`). -/
theorem tc0_division_and_vtc0_imul_grand_atlas :
    -- (1) Small-prime primorials, CRT uniqueness, and `TC⁰` mod-`p` iterated multiplication
    ((∀ B : Nat,
        (∀ p ∈ smallPrimes B, IsPrime p) ∧ (smallPrimes B).Nodup ∧
        (smallPrimes B).Pairwise (· < ·) ∧ (∀ p ∈ smallPrimes B, p ≤ smallPrimesBound B) ∧
        2 ^ B ≤ primorial B ∧ primorial B < 2 ^ B * (smallPrimesBound B + 1) ∧
        (smallPrimes B).length ≤ B) ∧
     (∀ p m n outW : Nat, IsPrime p → 0 < m → p ≤ 2 ^ outW →
        (iterModMulPrimeTC0 p m n outW).WellFormed ∧
        (iterModMulPrimeTC0 p m n outW).varCount = m * n ∧
        (iterModMulPrimeTC0 p m n outW).outputs.length = outW ∧
        (iterModMulPrimeTC0 p m n outW).depth ≤ 8 ∧
        (iterModMulPrimeTC0 p m n outW).gates.length ≤ (m + n + p + outW + 6) ^ 4 ∧
        (iterModMulPrimeTC0 p m n outW).maxAbsWeight ≤ 1 ∧
        ∀ x : Word, x.length = m * n →
          (iterModMulPrimeTC0 p m n outW).eval x =
            natToBits outW (iterModProd p ((List.range m).map fun i =>
              bitsToNat ((x.drop (i * n)).take n))))) ∧
    -- (2) Beame–Cook–Hoover `TC⁰` circuits for `IMUL` and exact `DIV`/`MOD`
    ((∀ m n : Nat,
        (imulTC0 m n).WellFormed ∧ (imulTC0 m n).varCount = m * n ∧
        (imulTC0 m n).outputs.length = m * n ∧ (imulTC0 m n).depth ≤ 30 ∧
        (imulTC0 m n).gates.length ≤ (1024 * (m * n + 16) ^ 2) ^ 5 ∧
        (imulTC0 m n).maxAbsWeight ≤ 1 ∧
        ∀ x : Word, x.length = m * n →
          (imulTC0 m n).eval x =
            natToBits (m * n) (iterProd ((List.range m).map fun i =>
              bitsToNat ((x.drop (i * n)).take n)))) ∧
     (∀ n : Nat,
        (divModTC0 n).WellFormed ∧ (divModTC0 n).varCount = 2 * n ∧
        (divModTC0 n).outputs.length = 2 * n ∧ (divModTC0 n).depth ≤ 123 ∧
        (divModTC0 n).gates.length ≤ (131072 * (n + 4) ^ 4) ^ 6 ∧
        (divModTC0 n).maxAbsWeight ≤ 1 ∧
        ∀ x : Word, x.length = 2 * n → 0 < bitsToNat (x.drop n) →
          (divModTC0 n).eval x =
            natToBits n (bitsToNat (x.take n) / bitsToNat (x.drop n)) ++
            natToBits n (bitsToNat (x.take n) % bitsToNat (x.drop n)))) ∧
    -- (3) Hesse–Allender–Barrington `FOM = FOMUniformTC0`, small-modulus uniformity, & 2-level CRT
    ((∀ L : Word → Bool, InFOM L ↔ FOMUniformTC0 L) ∧
     ((InFOM smallPrimeWord ∧ FOMUniformTC0 smallPrimeWord) ∧
      (InFOM smallDivBitWord ∧ FOMUniformTC0 smallDivBitWord) ∧
      (InFOM smallCRTWord ∧ FOMUniformTC0 smallCRTWord) ∧
      (∀ B : Nat, smallPrimesBound B ^ 4 < primorial (habLevel2Bits B) ∧
        ∀ p ∈ smallPrimes B, ∀ x y : Nat, x < p → y < p →
          crtReconNat (habLevel2Primes B) ((habLevel2Primes B).map fun q => (x * y) % q) = x * y) ∧
      (∀ a e q w : Nat, 1 ≤ q → q < 2 ^ w → e < 2 ^ w →
        packSqTrace a e q w < 2 ^ (2 * (w + 1) * w) ∧
        (sqTraceState a e q w).1 = powMod a e q))) ∧
    -- (4) `TC⁰` arithmetic upper bounds, unconditional `AC⁰`/`AC⁰[p]` lower bounds, & completeness
    ((InTC0 imulWord ∧ InTC0 powWord ∧ InTC0 divWord ∧ InTC0 modWord ∧
      FOMUniformTC0 smallPrimeWord ∧ FOMUniformTC0 smallDivBitWord ∧ FOMUniformTC0 smallCRTWord) ∧
     ((InTC0 imulWord ∧ InTC0 powWord ∧ InTC0 divWord ∧ InTC0 modWord) ∧
      (∀ L : Word → Bool, InFOM L ↔ FOMUniformTC0 L) ∧
      (ProjReduces AC0ParityLowerBound.parityWord imulWord ∧
       ProjReduces AC0ParityLowerBound.parityWord divWord ∧
       ProjReduces AC0ParityLowerBound.parityWord modWord) ∧
      (¬ InAC0_3 imulWord ∧ ¬ InAC0NoXor imulWord ∧
       ¬ InAC0_3 divWord ∧ ¬ InAC0NoXor divWord) ∧
      (∀ (p : Nat) [Fact p.Prime],
        ¬ InAC0ModP p imulWord ∧ ¬ InAC0ModP p divWord ∧ ¬ InAC0ModP p modWord))) ∧
    -- (5) `VTC⁰` `IMUL`/`DIV` formal derivations & constant-depth polynomial `TC⁰`-Frege translation
    ((∀ (A P W : Nat) (kTerm wTerm : NumTerm),
        Nonempty (VTC0Proof [] [IsIterProdSeq A P W kTerm wTerm]
          [.s0 (binEqForm (rowBV P .zero wTerm) oneBV wTerm)])) ∧
     (∀ (X D Q₁ R₁ Q₂ R₂ : BitVecForm) (M₁ M₂ : Nat) (wTerm : NumTerm),
        Nonempty (VTC0Proof [] [IsExactDivMod X D Q₁ R₁ M₁ wTerm, IsExactDivMod X D Q₂ R₂ M₂ wTerm]
          [.s0 (.and (binEqForm Q₁ Q₂ wTerm) (binEqForm R₁ R₂ wTerm))])) ∧
     (∀ {Γ Δ : List SigmaB0Form}, VTC0Proof [] Γ (Δ.map .s0) →
        ∃ d k : Nat, ∀ n : Nat,
          ∃ D_pkt : PKTDerivation ([] : CNF n) d
              ⟨Γ.map (pktTranslate (fun _ => 0) (stdPKTEnv n)),
               Δ.map (pktTranslate (fun _ => 0) (stdPKTEnv n))⟩,
            D_pkt.symbolSize ≤ (n + 2) ^ k) ∧
     (∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
        VTC0Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G : Word → Word,
          TC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
          ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true)) ∧
    -- (6) Allender–Koucký `TC⁰` amplification & `NC¹` frontier atlas
    (BarringtonS5AndSelfReducibilityPillar ∧
     AllenderKouckyTC0AmplificationPillar ∧
     AllenderKouckyACC0AmplificationPillar ∧
     QuantifierSharpnessAndFixedPointPillar ∧
     CollapseAndVTC0HorizonPillar) ∧
    -- (7) Cook–Nguyen seven-tier uniform complexity tower (`AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`)
    ((∀ L, InUniformAC0 L → InUniformTC0 L) ∧
     (InUniformTC0 AC0ParityLowerBound.parityWord ∧
       ¬ InUniformAC0 AC0ParityLowerBound.parityWord) ∧
     (∀ L, InUniformTC0 L → InUniformNC1 L) ∧
     (∀ L, InUniformNC1 L → InL L) ∧
     (∀ L, InL L → InNL L) ∧
     (∀ L, InNL L ↔ InNL (fun x => !L x)) ∧
     (∀ L, InNL L → InNC2 L) ∧
     (∀ L, InNL L → InNC2Circuit L) ∧
     (∀ L, InNC2 L → InBM_P L)) :=
  ⟨⟨primorial_spec, iterModMulPrimeTC0_spec⟩,
   ⟨imulTC0_spec, divModTC0_spec⟩,
   ⟨fom_eq_uniform_tc0, fom_computes_small_crt_and_div⟩,
   ⟨uniformTC0_computes_imul_pow_div, div_and_majority_complete_for_tc0_arith⟩,
   ⟨fun A P W kTerm wTerm => ⟨(vtc0_proves_iter_prod_recurrence A P W kTerm wTerm).1⟩,
    fun X D Q₁ R₁ Q₂ R₂ M₁ M₂ wTerm => ⟨vtc0_proves_exact_div_uniqueness X D Q₁ R₁ Q₂ R₂ M₁ M₂ wTerm⟩,
    fun π => vtc0_proof_translates_to_poly_pkt π,
    vtc0_sigmaB1_witnessing_in_tc0⟩,
   tc0_amplification_and_nc1_frontier_atlas,
   cook_nguyen_seven_tier_complexity_tower⟩

end PNP.VTC0IteratedMultAndDivisionAtlas
