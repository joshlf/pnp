/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.T12ToG1BitNot

/-!
# Pure `G_0^*` Fixed-Bit-Length `LRN` Evaluator for `onesLenFunc` & `shrPV1`

Under a fixed highest-bit branch `K ≤ W₀` produced by `gStarB_highestBit_cases`, every Cobham
`LRN` loop in `onesLenFunc` and `shrPV1` runs for `W₀ - K` inactive zero-prefix
steps followed by `K` active non-zero steps with deterministically known shift offsets.

This module factors out a single rank-`0` (`G_0^*`) loop evaluator `g0StarB_compileLRNLoop_target`
for arbitrary bit-target specifications `targetSpec target t v j := qIff (bitAt v j) (target t j)`,
and instantiates it on `onesLenFunc` and `shrPV1` with zero existential cuts.

## Contents

1. **Section 1 — Generic Fixed-Bit-Length `compileLRNLoop` Target Evaluator in `G_0^*`:**
   `targetSpec`, `g0StarB_transfer_targetSpec`, `g0StarB_transfer_targetSpec_rev`, and
   `g0StarB_compileLRNLoop_target`.
2. **Section 2 — Fixed-Length Bitwise Evaluators for `onesLenFunc` & `shrPV1`:**
   `onesWordTarget`, `onesWordSpec`, `g0StarB_onesLen_fixedL`, `shrWordSpec`, and
   `g0StarB_shrPV1_fixedK`.
3. **Section 3 — Fixed-Length Bitwise Evaluator for `bitNotLenPV1`:**
   `bitNotWordSpec` and `g0StarB_bitNotLen_fixedL`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure bitLenTerm bitLen_le_self

/-! ## Section 1: Generic Fixed-Bit-Length `compileLRNLoop` Target Evaluator in `G_0^*` -/

/-- Replace the head succedent formula along a propositional equality. -/
def GStarBounded.castHeadR {r : Nat} {Γ Δ : List QForm} {A₁ A₂ : QForm} {B : Nat}
    (h : A₁ = A₂) (d : GStarBounded r Γ (A₁ :: Δ) B) : GStarBounded r Γ (A₂ :: Δ) B :=
  d.castR (congrArg (· :: Δ) h)

/-- Step-`t`, bit-`j` specification `bitAt v j ↔ target t j` for fixed-length `LRN` evaluation. -/
def targetSpec (target : Nat → Nat → QForm) (t : Nat) {W : Nat} (v : BitVecQ W) (j : Nat) : QForm :=
  qIff (bitAt v j) (target t j)

/-- `targetSpec` is quantifier-free for atomic `v` and quantifier-free `target`. -/
theorem isQFree_targetSpec {target : Nat → Nat → QForm}
    (hTQF : ∀ t j, IsQFree (target t j) = true) (t : Nat) {W : Nat} {v : BitVecQ W}
    (hv : BitVecAtom v) (j : Nat) :
    IsQFree (targetSpec target t v j) = true :=
  isQFree_qIff (isQFree_bitAt hv j) (hTQF t j)

/-- `targetSpec` has `qSize ≤ 9` whenever `BitVecAtom v` and `qSize (target t j) ≤ 2`. -/
theorem qSize_targetSpec_le {target : Nat → Nat → QForm}
    (hTSz : ∀ t j, qSize (target t j) ≤ 2) (t : Nat) {W : Nat} {v : BitVecQ W}
    (hv : BitVecAtom v) (j : Nat) :
    qSize (targetSpec target t v j) ≤ 9 := by
  have ht := hTSz t j
  dsimp only [targetSpec, qIff]
  simp only [qSize, qSize_bitAt hv j]
  omega

/-- Single-formula continuation cut `Γ ⇝ φ :: Γ` in `G_0^*`. -/
def g0StarB_cut1_ctx {Γ Δ : List QForm} {Pstep S BCont : Nat} (φ : QForm)
    (hQF : IsQFree φ = true) (hSz : qSize φ ≤ S)
    (d₁ : GStarBounded 0 Γ (φ :: Δ) (polyCost Pstep Γ Δ))
    (dCont : GStarBounded 0 (φ :: Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (2 * Pstep + S + 3) Γ Δ) :=
  (g0StarBAccumCuts (fun _ => φ) (fun _ => hQF) Pstep S BCont 1 (fun _ _ => hSz)
    (fun k hk => by
      match k with
      | 0 => exact d₁
      | _ + 1 => omega)
    dCont).mono
    (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Truth-table transitivity `(v ↔ u), (u ↔ T) ⊢ (v ↔ T)`. -/
private theorem iff_trans_fwd_valid :
    boolSeqValidAll (k := 3)
      [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) (.var 2)]
      [BoolForm.iff (.var 0) (.var 2)] = true := by
  decide

/-- Truth-table symmetric transitivity `(u ↔ v), (u ↔ T) ⊢ (v ↔ T)`. -/
private theorem iff_trans_rev_valid :
    boolSeqValidAll (k := 3)
      [BoolForm.iff (.var 1) (.var 0), BoolForm.iff (.var 1) (.var 2)]
      [BoolForm.iff (.var 0) (.var 2)] = true := by
  decide

/-- Truth-table branch collapse `(r ↔ ite c s₁ s₀), (s₁ ↔ T), (s₀ ↔ T) ⊢ (r ↔ T)`. -/
theorem ite_same_target_valid :
    boolSeqValidAll (k := 5)
      [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 2) (.var 4),
       BoolForm.iff (.var 3) (.var 4)]
      [BoolForm.iff (.var 0) (.var 4)] = true := by
  decide

/-- Transfer `targetSpec target t` from `u` to `v` across `bvBitEq v u` (`j < max Wv Wu`). -/
def g0StarB_transfer_targetSpec {Wu Wv : Nat} {u : BitVecQ Wu} {v : BitVecQ Wv}
    (hu : BitVecAtom u) (hv : BitVecAtom v)
    {target : Nat → Nat → QForm} (hTQF : ∀ t j, IsQFree (target t j) = true)
    (hTSz : ∀ t j, qSize (target t j) ≤ 2)
    (t N BCont : Nat) {Γ Δ : List QForm}
    (hEq : ∀ j < Nat.max Wv Wu, bvBitEq v u j ∈ Γ)
    (hU : ∀ j < N, targetSpec target t u j ∈ Γ)
    (dCont : GStarBounded 0 (accumList (targetSpec target t v) N ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((N + 1) * 2000) Γ Δ) := by
  refine (g0StarBAccumCuts (targetSpec target t v) (isQFree_targetSpec hTQF t hv) 1850 9 BCont N
    (fun j _ => qSize_targetSpec_le hTSz t hv j)
    (fun j hj => by
      let Γj := accumList (targetSpec target t v) j ++ Γ
      if hjM : j < Nat.max Wv Wu then
        exact ((g0StarBRule (k := 3) ![bitAt v j, bitAt u j, target t j]
          (fun r => by
            match r with
            | ⟨0, _⟩ => exact isQFree_bitAt hv j
            | ⟨1, _⟩ => exact isQFree_bitAt hu j
            | ⟨2, _⟩ => exact hTQF t j
            | ⟨_ + 3, h⟩ => nomatch h)
          [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) (.var 2)]
          (BoolForm.iff (.var 0) (.var 2)) Γj Δ iff_trans_fwd_valid
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_append_right _ (hEq j hjM)
            · exact List.mem_append_right _ (hU j hj))
          2 (by decide)
          (fun r => by
            match r with
            | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hv j)) (by decide)
            | ⟨1, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu j)) (by decide)
            | ⟨2, _⟩ => exact hTSz t j
            | ⟨_ + 3, h⟩ => nomatch h)
          (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
           Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono
          (polyCost_mono (by decide) Γj Δ)
      else
        have hnotV : ¬(j < Wv) := fun h => hjM (Nat.lt_of_lt_of_le h (Nat.le_max_left Wv Wu))
        have hnotU : ¬(j < Wu) := fun h => hjM (Nat.lt_of_lt_of_le h (Nat.le_max_right Wv Wu))
        have hSame : targetSpec target t v j = targetSpec target t u j := by
          dsimp only [targetSpec]
          simp only [bitAt, hnotV, hnotU, ↓reduceDIte]
        exact (((GStarBounded.ax (targetSpec target t v j)
          (List.mem_append_right _ (hSame ▸ hU j hj)) List.mem_cons_self).mono
          (seqSize_le_polyCost _ _)).dropRPoly
          (R := targetSpec target t v j) (Rsz := 9)
          (qSize_targetSpec_le hTSz t hv j)).mono
          (polyCost_mono (by decide) Γj Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by
      have hSplit : (N + 1) * 2000 = N * 2000 + 2000 := by rw [Nat.add_mul N 1, Nat.one_mul]
      rw [hSplit, Nat.add_assoc (N * _)]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left N (by decide))
        (by decide)) Γ Δ) BCont)

/-- Symmetric variant of `g0StarB_transfer_targetSpec` across `bvBitEq u v` (`j < max Wu Wv`). -/
def g0StarB_transfer_targetSpec_rev {Wu Wv : Nat} {u : BitVecQ Wu} {v : BitVecQ Wv}
    (hu : BitVecAtom u) (hv : BitVecAtom v)
    {target : Nat → Nat → QForm} (hTQF : ∀ t j, IsQFree (target t j) = true)
    (hTSz : ∀ t j, qSize (target t j) ≤ 2)
    (t N BCont : Nat) {Γ Δ : List QForm}
    (hEq : ∀ j < Nat.max Wu Wv, bvBitEq u v j ∈ Γ)
    (hU : ∀ j < N, targetSpec target t u j ∈ Γ)
    (dCont : GStarBounded 0 (accumList (targetSpec target t v) N ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((N + 1) * 2000) Γ Δ) := by
  refine (g0StarBAccumCuts (targetSpec target t v) (isQFree_targetSpec hTQF t hv) 1850 9 BCont N
    (fun j _ => qSize_targetSpec_le hTSz t hv j)
    (fun j hj => by
      let Γj := accumList (targetSpec target t v) j ++ Γ
      if hjM : j < Nat.max Wu Wv then
        exact ((g0StarBRule (k := 3) ![bitAt v j, bitAt u j, target t j]
          (fun r => by
            match r with
            | ⟨0, _⟩ => exact isQFree_bitAt hv j
            | ⟨1, _⟩ => exact isQFree_bitAt hu j
            | ⟨2, _⟩ => exact hTQF t j
            | ⟨_ + 3, h⟩ => nomatch h)
          [BoolForm.iff (.var 1) (.var 0), BoolForm.iff (.var 1) (.var 2)]
          (BoolForm.iff (.var 0) (.var 2)) Γj Δ iff_trans_rev_valid
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_append_right _ (hEq j hjM)
            · exact List.mem_append_right _ (hU j hj))
          2 (by decide)
          (fun r => by
            match r with
            | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hv j)) (by decide)
            | ⟨1, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu j)) (by decide)
            | ⟨2, _⟩ => exact hTSz t j
            | ⟨_ + 3, h⟩ => nomatch h)
          (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
           Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono
          (polyCost_mono (by decide) Γj Δ)
      else
        have hnotU : ¬(j < Wu) := fun h => hjM (Nat.lt_of_lt_of_le h (Nat.le_max_left Wu Wv))
        have hnotV : ¬(j < Wv) := fun h => hjM (Nat.lt_of_lt_of_le h (Nat.le_max_right Wu Wv))
        have hSame : targetSpec target t v j = targetSpec target t u j := by
          dsimp only [targetSpec]
          simp only [bitAt, hnotV, hnotU, ↓reduceDIte]
        exact (((GStarBounded.ax (targetSpec target t v j)
          (List.mem_append_right _ (hSame ▸ hU j hj)) List.mem_cons_self).mono
          (seqSize_le_polyCost _ _)).dropRPoly
          (R := targetSpec target t v j) (Rsz := 9)
          (qSize_targetSpec_le hTSz t hv j)).mono
          (polyCost_mono (by decide) Γj Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by
      have hSplit : (N + 1) * 2000 = N * 2000 + 2000 := by rw [Nat.add_mul N 1, Nat.one_mul]
      rw [hSplit, Nat.add_assoc (N * _)]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left N (by decide))
        (by decide)) Γ Δ) BCont)

/-- Derive `accumList (targetSpec target t rawV) Ninv` on `rRaw = addBvIte ... s1 s0` when both
branches `s1` and `s0` satisfy the same `targetSpec target t`. -/
private def g0StarB_raw_targetSpec {Ws0 Ws1 : Nat} {c cTot : QCircuit}
    {cond : Nat} {s1 : Fin Ws1 → Nat} {s0 : Fin Ws0 → Nat}
    {hc : cond < c.size} {hs1 : ∀ j, s1 j < c.size} {hs0 : ∀ j, s0 j < c.size}
    (hExt : (addBvIte c (Nat.max Ws0 Ws1) cond s1 s0 hc hs1 hs0).circuit.Extends cTot)
    {target : Nat → Nat → QForm} (hTQF : ∀ t j, IsQFree (target t j) = true)
    (hTSz : ∀ t j, qSize (target t j) ≤ 2)
    (t Ninv PStep BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hS0 : ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (targetSpec target t (circuitBitVec b s0) j :: Δ') (polyCost PStep Γ' Δ'))
    (hS1 : ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (targetSpec target t (circuitBitVec b s1) j :: Δ') (polyCost PStep Γ' Δ'))
    (dCont : GStarBounded 0
      (accumList (targetSpec target t
        (circuitBitVec b (addBvIte c (Nat.max Ws0 Ws1) cond s1 s0 hc hs1 hs0).wires)) Ninv ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((Ninv + 1) * (2 * PStep + 12000)) Γ Δ) := by
  let rawV := circuitBitVec b (addBvIte c (Nat.max Ws0 Ws1) cond s1 s0 hc hs1 hs0).wires
  let s1V := circuitBitVec b s1
  let s0V := circuitBitVec b s0
  have hRaw := bitVecAtom_circuitBitVec b (addBvIte c (Nat.max Ws0 Ws1) cond s1 s0 hc hs1 hs0).wires
  have h1A := bitVecAtom_circuitBitVec b s1
  have h0A := bitVecAtom_circuitBitVec b s0
  refine (g0StarBAccumCuts (targetSpec target t rawV) (isQFree_targetSpec hTQF t hRaw)
    (2 * PStep + 11000) 9 BCont Ninv (fun j _ => qSize_targetSpec_le hTSz t hRaw j)
    (fun j hj => by
      let Γj := accumList (targetSpec target t rawV) j ++ Γ
      let goal := targetSpec target t rawV j
      let iteF := qIte (.fvar (b + cond)) (bitAt s1V j) (bitAt s0V j)
      let qI := qIff (bitAt rawV j) iteF
      let q1 := targetSpec target t s1V j
      let q0 := targetSpec target t s0V j
      have hIteQF : IsQFree iteF = true := isQFree_qIte rfl (isQFree_bitAt h1A j) (isQFree_bitAt h0A j)
      have hqISz : qSize qI ≤ 25 := by
        dsimp only [qI, iteF, rawV, s1V, s0V]
        simp only [qIff, qIte, qSize, qSize_bitAt hRaw j, qSize_bitAt h1A j, qSize_bitAt h0A j]
        decide
      let dI := g0StarB_addBvIte_bit (Nat.le_max_right Ws0 Ws1) (Nat.le_max_left Ws0 Ws1) hExt
        (Γ := Γj) (Δ := goal :: Δ) (fun φ hφ => List.mem_append_right _ (hDef φ hφ)) j
      let d1 := hS1 j hj (Γ' := qI :: Γj) (Δ' := goal :: Δ)
        (fun a ha => List.mem_cons_of_mem _ (List.mem_append_right _ ha))
      let d0 := hS0 j hj (Γ' := q1 :: qI :: Γj) (Δ' := goal :: Δ)
        (fun a ha => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ha)))
      let dComb : GStarBounded 0 (q0 :: q1 :: qI :: Γj) (goal :: Δ)
          (polyCost (400 * 2 + 1000) (q0 :: q1 :: qI :: Γj) (goal :: Δ)) :=
        ((g0StarBRule (k := 5) ![bitAt rawV j, .fvar (b + cond), bitAt s1V j, bitAt s0V j, target t j]
          (fun r => by
            match r with
            | ⟨0, _⟩ => exact isQFree_bitAt hRaw j
            | ⟨1, _⟩ => rfl
            | ⟨2, _⟩ => exact isQFree_bitAt h1A j
            | ⟨3, _⟩ => exact isQFree_bitAt h0A j
            | ⟨4, _⟩ => exact hTQF t j
            | ⟨_ + 5, h⟩ => nomatch h)
          [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)),
           BoolForm.iff (.var 2) (.var 4),
           BoolForm.iff (.var 3) (.var 4)]
          (BoolForm.iff (.var 0) (.var 4))
          (q0 :: q1 :: qI :: Γj) Δ ite_same_target_valid
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self)
          2 (by decide)
          (fun r => by
            match r with
            | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hRaw j)) (by decide)
            | ⟨1, _⟩ => exact Nat.le_succ 1
            | ⟨2, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt h1A j)) (by decide)
            | ⟨3, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt h0A j)) (by decide)
            | ⟨4, _⟩ => exact hTSz t j
            | ⟨_ + 5, h⟩ => nomatch h)
          (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
           Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono_consR _ _ Δ goal)
      let dC0 := g0StarBCutPolyGen (Q := q0) 9 (isQFree_targetSpec hTQF t h0A j)
        (qSize_targetSpec_le hTSz t h0A j) d0 dComb
      let dC1 := g0StarBCutPolyGen (Q := q1) 9 (isQFree_targetSpec hTQF t h1A j)
        (qSize_targetSpec_le hTSz t h1A j) d1 dC0
      let dCI := (g0StarBCutPolyGen (Q := qI) 25 (isQFree_qIff (isQFree_bitAt hRaw j) hIteQF)
        hqISz dI dC1).dropRPoly (R := goal) (Rsz := 9) (qSize_targetSpec_le hTSz t hRaw j)
      have hStepArith : (8500 + (PStep + (PStep + (400 * 2 + 1000) + 9 + 5) + 9 + 5) + 25 + 5) +
          9 + 2 ≤ 2 * PStep + 11000 := by
        have hRe : ∀ k1 p k2 : Nat,
            (k1 + (p + (p + k2 + 9 + 5) + 9 + 5) + 25 + 5) + 9 + 2 =
            (p + p) + (k1 + k2 + 9 + 5 + 9 + 5 + 25 + 5 + 9 + 2) := by
          intro k1 p k2; omega
        rw [hRe 8500 PStep (400 * 2 + 1000), Nat.two_mul]
        exact Nat.add_le_add_left (by decide) (PStep + PStep)
      exact dCI.mono (polyCost_mono hStepArith Γj Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by
      have hSplit : (Ninv + 1) * (2 * PStep + 12000) =
          Ninv * (2 * PStep + 12000) + (2 * PStep + 12000) := by
        rw [Nat.add_mul Ninv 1, Nat.one_mul]
      rw [hSplit, Nat.add_assoc (Ninv * _)]
      have h1 : 2 * PStep + 11000 + 9 + 2 ≤ 2 * PStep + 12000 := by
        rw [Nat.add_assoc (2 * PStep), Nat.add_assoc (2 * PStep)]
        exact Nat.add_le_add_left (by decide) (2 * PStep)
      have h2 : 2 * PStep + 11000 + 1 ≤ 2 * PStep + 12000 := by
        rw [Nat.add_assoc (2 * PStep)]
        exact Nat.add_le_add_left (by decide) (2 * PStep)
      exact Nat.add_le_add (Nat.mul_le_mul_left Ninv h1) h2) Γ Δ) BCont)

/-- Bound `Nat.max a b ≤ a + b` directly on `Nat.max`. -/
theorem nat_max_le_add (a b : Nat) : Nat.max a b ≤ a + b := by
  simp only [Nat.max_def]
  split <;> omega

/-- Abstract 9-term right-parenthesizing helper (zero numeral reduction). -/
private theorem pipe_reassoc9 (x y1 y2 y3 y4 y5 y6 y7 y8 y9 : Nat) :
    (x + y1 + y2 + y3 + y4 + y5 + y6) + y7 + y8 + y9 =
    x + (y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9) := by
  omega

/-- Abstract 11-term flat right-parenthesizing helper (zero numeral reduction). -/
private theorem flat_reassoc10 (x y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : Nat) :
    x + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 =
    x + (y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10) := by
  omega

/-- Abstract 5-term right-parenthesizing helper (zero numeral reduction). -/
private theorem pipe_reassoc5 (x y1 y2 y3 y4 y5 : Nat) :
    x + y1 + y2 + y3 + y4 + y5 = x + (y1 + y2 + y3 + y4 + y5) := by
  omega

/-- Abstract 6-term factor helper `(a + 1) * k + c1 + c2 = (a + 2) * (c1 + c2)`. -/
private theorem factor_succ_two (a c1 c2 : Nat) :
    (a + 1) * (c1 + c2) + c1 + c2 = (a + 2) * (c1 + c2) := by
  have h1 : a + 2 = (a + 1) + 1 := rfl
  rw [h1, Nat.add_mul (a + 1) 1, Nat.one_mul, Nat.add_assoc]

/-- Normalize a linear cost `(A + 1) * C₁ + (B + 1) * C₂ + D` under `A + 1 ≤ M`, `B + 1 ≤ M`, `1 ≤ M`. -/
private theorem linear_cost_le_mul (A B C₁ C₂ D M : Nat)
    (hA : A + 1 ≤ M) (hB : B + 1 ≤ M) (h1 : 1 ≤ M) :
    (A + 1) * C₁ + (B + 1) * C₂ + D ≤ M * (C₁ + C₂ + D) := by
  have m1 := Nat.mul_le_mul_right C₁ hA
  have m2 := Nat.mul_le_mul_right C₂ hB
  have m3 : D ≤ M * D := by
    have hm := Nat.mul_le_mul_right D h1
    rw [Nat.one_mul] at hm; exact hm
  have hs := Nat.add_le_add (Nat.add_le_add m1 m2) m3
  rw [Nat.mul_add M (C₁ + C₂) D, Nat.mul_add M C₁ C₂]
  exact hs

/-- Bound `g0StarB_addBvMin_true` cost under `max Wout Ws01 + 2 ≤ M` and `Ws01 + Wbd + 2 ≤ M`. -/
private theorem addBvMin_true_le_sq (Wout Ws01 Wbd M : Nat)
    (h1 : Nat.max Wout Ws01 + 2 ≤ M) (h2 : Ws01 + Wbd + 2 ≤ M) :
    (Nat.max Wout Ws01 + 1) * ((Ws01 + Wbd + 1) * 24500 + 26500) +
      (Ws01 + Wbd + 1) * 24500 + 26500 ≤ M * M * 30000 := by
  rw [factor_succ_two (Nat.max Wout Ws01) ((Ws01 + Wbd + 1) * 24500) 26500]
  have hInner : (Ws01 + Wbd + 1) * 24500 + 26500 ≤ M * 30000 := by
    have ha : (Ws01 + Wbd + 1) * 24500 ≤ (Ws01 + Wbd + 1) * 30000 :=
      Nat.mul_le_mul_left _ (by decide : 24500 ≤ 30000)
    have hb : 26500 ≤ 1 * 30000 := by
      rw [Nat.one_mul]
      decide
    have hs := Nat.add_le_add ha hb
    rw [← Nat.add_mul] at hs
    exact Nat.le_trans hs (Nat.mul_le_mul_right 30000 h2)
  have hm := Nat.mul_le_mul h1 hInner
  rw [← Nat.mul_assoc M M 30000] at hm
  exact hm

/-- Pure `Nat` budget helper for `stepZNext` in `g0StarB_compileLRNStep_target_active`. -/
private theorem stepZNext_arith (W0 Wout M : Nat)
    (hW0 : W0 + 1 ≤ M) (hWout : Wout + 1 ≤ M) (hM1 : 1 ≤ M) :
    (2 * (W0 * 1500 + 3000) + 2 + 3) + ((Wout + 1) * 10500 + 10500) + 1 + 2 ≤ M * 31000 := by
  have hLin := linear_cost_le_mul W0 Wout 3000 10500 16510 M hW0 hWout hM1
  have hL : (2 * (W0 * 1500 + 3000) + 2 + 3) + ((Wout + 1) * 10500 + 10500) + 1 + 2 ≤
      (W0 + 1) * 3000 + (Wout + 1) * 10500 + 16510 := by
    have h1 : 2 * (W0 * 1500 + 3000) = W0 * 3000 + 6000 := by
      rw [Nat.mul_add, ← Nat.mul_assoc 2 W0, Nat.mul_comm 2 W0, Nat.mul_assoc W0 2]
    have h2 : (W0 + 1) * 3000 = W0 * 3000 + 3000 := by
      rw [Nat.add_mul W0 1, Nat.one_mul]
    have hReL : ∀ a k1 b k2 : Nat,
        (a + k1 + 2 + 3) + (b + k2) + 1 + 2 = a + b + (k1 + k2 + 8) := by
      intro a k1 b k2; omega
    have hReR : ∀ a k3 b k4 : Nat,
        (a + k3) + b + k4 = a + b + (k3 + k4) := by
      intro a k3 b k4; omega
    rw [h1, h2, hReL (W0 * 3000) 6000 ((Wout + 1) * 10500) 10500,
      hReR (W0 * 3000) 3000 ((Wout + 1) * 10500) 16510]
    exact Nat.add_le_add_left (by decide) _
  have hR : M * (3000 + 10500 + 16510) ≤ M * 31000 :=
    Nat.mul_le_mul_left M (by decide)
  exact Nat.le_trans hL (Nat.le_trans hLin hR)

/-- Pure `Nat` budget helper for `dMinSpec` in `g0StarB_compileLRNStep_target_active`. -/
private theorem dMinSpec_arith (Wout Ninv M : Nat)
    (hN : Ninv + 1 ≤ M) (hSmall : (32 + Ninv + Ninv * 9) +
      ((Wout + 1) + (Wout * 7 + 2) + Ninv + Ninv * 9 + 32) ≤ M * 25) :
    (32 + Ninv + Ninv * 9) +
      (M * 31000 + (Ninv + 1) * 2000 + (Wout + 1) + (Wout * 7 + 2) + Ninv + Ninv * 9 + 32) ≤
      M * 36000 := by
  have hRest : (32 + Ninv + Ninv * 9) + ((Ninv + 1) * 2000 + (Wout + 1) + (Wout * 7 + 2) +
      Ninv + Ninv * 9 + 32) ≤ M * 5000 := by
    have ha : (Ninv + 1) * 2000 ≤ (Ninv + 1) * 4000 := Nat.mul_le_mul_left _ (by decide)
    have hb : (32 + Ninv + Ninv * 9) + ((Wout + 1) + (Wout * 7 + 2) + Ninv + Ninv * 9 + 32) ≤
        M * 1000 :=
      Nat.le_trans hSmall (Nat.mul_le_mul_left M (by decide))
    have hm1 : (Ninv + 1) * 4000 ≤ M * 4000 := Nat.mul_le_mul_right 4000 hN
    have hRe6 : ∀ a y b1 b2 b3 b4 : Nat,
        a + (y + b1 + b2 + b3 + b4 + 32) = y + (a + (b1 + b2 + b3 + b4 + 32)) := by
      intro a y b1 b2 b3 b4; omega
    rw [hRe6 (32 + Ninv + Ninv * 9) ((Ninv + 1) * 2000) (Wout + 1)
      (Wout * 7 + 2) Ninv (Ninv * 9)]
    have hs := Nat.add_le_add (Nat.le_trans ha hm1) hb
    rw [← Nat.mul_add] at hs
    exact hs
  have hAdd : M * 5000 + M * 31000 ≤ M * 36000 := by rw [← Nat.mul_add]
  have hAssoc : ∀ a z y b1 b2 b3 b4 : Nat,
      a + (z + y + b1 + b2 + b3 + b4 + 32) = (a + (y + b1 + b2 + b3 + b4 + 32)) + z := by
    intro a z y b1 b2 b3 b4; omega
  rw [hAssoc (32 + Ninv + Ninv * 9) (M * 31000) ((Ninv + 1) * 2000) (Wout + 1)
    (Wout * 7 + 2) Ninv (Ninv * 9)]
  exact Nat.le_trans (Nat.add_le_add_right hRest _) hAdd

/-- Pure `Nat` budget helper for `stepRawMin` in `g0StarB_compileLRNStep_target_active`. -/
private theorem stepRawMin_arith (Wout Ws01 Wbd Ninv PStep M : Nat)
    (h1 : Nat.max Wout Ws01 + 2 ≤ M) (h2 : Ws01 + Wbd + 2 ≤ M)
    (hN : Ninv + 1 ≤ M) (hb : Ninv + Ninv * 9 ≤ M * 10) (hM1 : 1 ≤ M) :
    (Ninv + 1) * (2 * PStep + 12000) +
      ((2 * PStep + 1 + 3) +
        ((Nat.max Wout Ws01 + 1) * ((Ws01 + Wbd + 1) * 24500 + 26500) +
          (Ws01 + Wbd + 1) * 24500 + 26500) + 1 + 1) + Ninv + Ninv * 9 ≤
      M * M * (4 * PStep + 50000) := by
  have hMinSq := addBvMin_true_le_sq Wout Ws01 Wbd M h1 h2
  have hRawSq : (Ninv + 1) * (2 * PStep + 12000) ≤ M * M * (2 * PStep + 12000) := by
    have hNM : Ninv + 1 ≤ M * M := by
      have hm := Nat.mul_le_mul_left M hM1
      rw [Nat.mul_one] at hm
      exact Nat.le_trans hN hm
    exact Nat.mul_le_mul_right _ hNM
  have hLeSq : (2 * PStep + 1 + 3) + 1 + 1 + Ninv + Ninv * 9 ≤
      M * M * (2 * PStep + 8000) := by
    have hMM : 1 ≤ M * M := Nat.mul_pos hM1 hM1
    have ha' : 2 * PStep + 6 ≤ M * M * (2 * PStep + 6) := by
      have hm := Nat.mul_le_mul_right (2 * PStep + 6) hMM
      rw [Nat.one_mul] at hm; exact hm
    have hb' : M * 10 ≤ M * M * 10 :=
      Nat.mul_le_mul_right 10 (by
        have hm := Nat.mul_le_mul_left M hM1
        rw [Nat.mul_one] at hm; exact hm)
    have hs := Nat.add_le_add
      (Nat.le_trans (by omega : (2 * PStep + 1 + 3) + 1 + 1 ≤ 2 * PStep + 6) ha')
      (Nat.le_trans hb hb')
    rw [← Nat.mul_add (M * M)] at hs
    have hSub : (2 * PStep + 6) + 10 ≤ 2 * PStep + 8000 := by
      rw [Nat.add_assoc (2 * PStep)]
      exact Nat.add_le_add_left (by decide) (2 * PStep)
    rw [Nat.add_assoc ((2 * PStep + 1 + 3) + 1 + 1)]
    exact Nat.le_trans hs (Nat.mul_le_mul_left (M * M) hSub)
  have hRe : ∀ a b c d e : Nat,
      a + (b + c + 1 + 1) + d + e = a + c + (b + 1 + 1 + d + e) := by
    intro a b c d e; omega
  rw [hRe ((Ninv + 1) * (2 * PStep + 12000)) (2 * PStep + 1 + 3)
    ((Nat.max Wout Ws01 + 1) * ((Ws01 + Wbd + 1) * 24500 + 26500) +
      (Ws01 + Wbd + 1) * 24500 + 26500) Ninv (Ninv * 9)]
  have hAll := Nat.add_le_add (Nat.add_le_add hRawSq hMinSq) hLeSq
  rw [← Nat.mul_add (M * M), ← Nat.mul_add (M * M)] at hAll
  refine Nat.le_trans hAll (Nat.mul_le_mul_left (M * M) ?_)
  have hEqP : ∀ p k1 k2 k3 : Nat,
      ((2 * p + k1) + k2) + (2 * p + k3) = 4 * p + (k1 + k2 + k3) := by
    intro p k1 k2 k3; omega
  rw [hEqP PStep 12000 30000 8000]

/-- Pure `Nat` final-budget helper for `g0StarB_compileLRNStep_target_active`. -/
private theorem stepActive_end_arith (Mx Ninv PStep M : Nat)
    (hN : Ninv + 1 ≤ M) (hM1 : 1 ≤ M)
    (hSmall : (Mx + Ninv + 1) + (Mx * 7 + Ninv * 9 + 1) + Ninv + Ninv * 9 + 32 +
      Ninv + Ninv * 9 ≤ M * 40) :
    (M * M * (4 * PStep + 50000) + (Ninv + 1) * 2000 + (Mx + Ninv + 1) +
      (Mx * 7 + Ninv * 9 + 1) + Ninv + Ninv * 9 + 32) + M * 36000 + Ninv + Ninv * 9 ≤
      M * M * (4 * PStep + 100000) := by
  have hTail : (Ninv + 1) * 2000 + (Mx + Ninv + 1) +
      (Mx * 7 + Ninv * 9 + 1) + Ninv + Ninv * 9 + 32 +
      M * 36000 + Ninv + Ninv * 9 ≤ M * M * 50000 := by
    have h1 : (Ninv + 1) * 2000 ≤ M * 2000 := Nat.mul_le_mul_right 2000 hN
    have h2 : (Mx + Ninv + 1) + (Mx * 7 + Ninv * 9 + 1) +
        Ninv + Ninv * 9 + 32 + Ninv + Ninv * 9 ≤ M * 1000 :=
      Nat.le_trans hSmall (Nat.mul_le_mul_left M (by decide))
    have hReTail : ∀ x a b c d e f g h : Nat,
        x + a + b + c + d + e + f + g + h = x + f + (a + b + c + d + e + g + h) := by
      intro x a b c d e f g h; omega
    rw [hReTail ((Ninv + 1) * 2000) (Mx + Ninv + 1)
      (Mx * 7 + Ninv * 9 + 1) Ninv (Ninv * 9) 32 (M * 36000) Ninv (Ninv * 9)]
    have hSumM : M * 2000 + M * 36000 + M * 1000 ≤ M * 50000 := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left M (by decide)
    have hM_le_MM : M ≤ M * M := by
      have hm := Nat.mul_le_mul_left M hM1
      rw [Nat.mul_one] at hm; exact hm
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 (Nat.le_refl _)) h2)
      (Nat.le_trans hSumM (Nat.mul_le_mul_right 50000 hM_le_MM))
  rw [pipe_reassoc9 (M * M * (4 * PStep + 50000)) ((Ninv + 1) * 2000)
    (Mx + Ninv + 1) (Mx * 7 + Ninv * 9 + 1) Ninv (Ninv * 9) 32 (M * 36000) Ninv (Ninv * 9)]
  have hComb := Nat.add_le_add_left hTail (M * M * (4 * PStep + 50000))
  rw [← Nat.mul_add (M * M)] at hComb
  refine Nat.le_trans hComb (Nat.mul_le_mul_left _ ?_)
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc (4 * PStep) 50000 50000))
    (Nat.add_le_add_left (by decide) (4 * PStep))

/-- Extract `rPrev.circuit.Extends cTot` from `(compileLRNStep ... rPrev s hs).circuit.Extends cTot`. -/
private theorem compileLRNStep_prev_extends {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c cTot : QCircuit} {x : Fin W0 → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    (rPrev : CWireVec c Wout) (s : Nat) (hs : s < W0)
    (hExt : (compileLRNStep c x z hx hz step0Fn step1Fn boundFn rPrev s hs).circuit.Extends cTot) :
    rPrev.circuit.Extends cTot := by
  dsimp only [compileLRNStep] at hExt
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
  let curW : Fin W0 → Nat := shiftRightWires s x z
  let hcur1 : ∀ j, curW j < rPrev.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (shiftRightWires_lt s hx hz j) h1
  let rZero := addIsZero rPrev.circuit curW hcur1
  let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext)
  let eZ := c.logicExtends_trans rPrev.ext rZero.ext
  let rS0 := step0Fn rZero.circuit curW rPrev.wires eZ
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
  let h3 := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
  let eS0 := c.logicExtends_trans eZ rS0.ext
  let rS1 := step1Fn rS0.circuit curW rPrev.wires eS0
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 h3))
    (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
  let h4 := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
  let eS1 := c.logicExtends_trans eS0 rS1.ext
  let hBit0 : x ⟨s, hs⟩ < rS1.circuit.size :=
    Nat.lt_of_lt_of_le (hx ⟨s, hs⟩)
      (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))
  let rRaw := addBvIte rS1.circuit (Nat.max Ws0 Ws1) (x ⟨s, hs⟩) rS1.wires rS0.wires hBit0
    rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4)
  let h5 := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
  let eRaw := c.logicExtends_trans eS1 rRaw.ext
  let rBd := boundFn rRaw.circuit curW eRaw
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
  let h6 := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
  let hRawBd : ∀ j, rRaw.wires j < rBd.circuit.size := fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6
  let rMin := addBvMin rBd.circuit Wout rRaw.wires rBd.wires hRawBd rBd.lt
  let h7 := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
  let hZMin : rZero.wire < rMin.circuit.size :=
    Nat.lt_of_lt_of_le rZero.lt
      (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7))))
  let hPrevMin : ∀ j, rPrev.wires j < rMin.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (rPrev.lt j)
      (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7)))))
  let rNext := addBvIte rMin.circuit Wout rZero.wire rPrev.wires rMin.wires hZMin hPrevMin rMin.lt
  exact rPrev.circuit.extends_trans
    (rPrev.circuit.extends_of_logicExtends
      (rPrev.circuit.logicExtends_trans rZero.ext
        (rZero.circuit.logicExtends_trans rS0.ext
          (rS0.circuit.logicExtends_trans rS1.ext
            (rS1.circuit.logicExtends_trans rRaw.ext
              (rRaw.circuit.logicExtends_trans rBd.ext
                (rBd.circuit.logicExtends_trans rMin.ext rNext.ext)))))))
    hExt

/-- Non-recursive active step of `compileLRNStep` under `x[t' + s] ↔ ⊤`: advances `targetSpec` from
`t'` on `rPrev.wires` to `t' + 1` on `(compileLRNStep ...).wires` in `G_0^*`. -/
def g0StarB_compileLRNStep_target_active {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c cTot : QCircuit} {x : Fin W0 → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    (hWbd : Wbd ≤ Wout)
    (rPrev : CWireVec c Wout) (s : Nat) (hs : s < W0)
    (t' : Nat) (ht' : t' < W0) (hts : t' + s < W0)
    (hExt : (compileLRNStep c x z hx hz step0Fn step1Fn boundFn rPrev s hs).circuit.Extends cTot)
    {target : Nat → Nat → QForm} (hTQF : ∀ t j, IsQFree (target t j) = true)
    (hTSz : ∀ t j, qSize (target t j) ≤ 2)
    (Ninv PStep BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hTop : qIff (.fvar (b + x ⟨t' + s, hts⟩)) .top ∈ Γ)
    (_hPrev : ∀ j < Ninv, targetSpec target t' (circuitBitVec b rPrev.wires) j ∈ Γ)
    (hS0 : ∀ {c' : QCircuit} {curW : Fin W0 → Nat} {prevW : Fin Wout → Nat}
      (he : c.LogicExtends c') (hc : ∀ j, curW j < c'.size) (hp : ∀ j, prevW j < c'.size),
      curW = shiftRightWires s x z → prevW = rPrev.wires →
      (step0Fn c' curW prevW he hc hp).circuit.Extends cTot →
      ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
        GStarBounded 0 Γ'
          (targetSpec target (t' + 1) (circuitBitVec b (step0Fn c' curW prevW he hc hp).wires) j :: Δ')
          (polyCost PStep Γ' Δ'))
    (hS1 : ∀ {c' : QCircuit} {curW : Fin W0 → Nat} {prevW : Fin Wout → Nat}
      (he : c.LogicExtends c') (hc : ∀ j, curW j < c'.size) (hp : ∀ j, prevW j < c'.size),
      curW = shiftRightWires s x z → prevW = rPrev.wires →
      (step1Fn c' curW prevW he hc hp).circuit.Extends cTot →
      ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
        GStarBounded 0 Γ'
          (targetSpec target (t' + 1) (circuitBitVec b (step1Fn c' curW prevW he hc hp).wires) j :: Δ')
          (polyCost PStep Γ' Δ'))
    (hLe : ∀ {c' : QCircuit} {curW : Fin W0 → Nat} {rawW : Fin (Nat.max Ws0 Ws1) → Nat}
      (he : c.LogicExtends c') (hc : ∀ j, curW j < c'.size)
      (hrawB : ∀ j, rawW j < (boundFn c' curW he hc).circuit.size)
      (hbdB : ∀ j, (boundFn c' curW he hc).wires j < (boundFn c' curW he hc).circuit.size),
      curW = shiftRightWires s x z →
      (addBvLeFlex (boundFn c' curW he hc).circuit rawW (boundFn c' curW he hc).wires
        hrawB hbdB).circuit.Extends cTot →
      ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
        (∀ j < Ninv, targetSpec target (t' + 1) (circuitBitVec b rawW) j ∈ Γ') →
        GStarBounded 0 Γ'
          (.fvar (b + (addBvLeFlex (boundFn c' curW he hc).circuit rawW
            (boundFn c' curW he hc).wires hrawB hbdB).wire) :: Δ')
          (polyCost PStep Γ' Δ'))
    (dCont : GStarBounded 0
      (accumList (targetSpec target (t' + 1)
        (circuitBitVec b (compileLRNStep c x z hx hz step0Fn step1Fn boundFn rPrev s hs).wires))
        Ninv ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost
        ((W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
          (W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) * (4 * PStep + 100000)) Γ Δ) := by
  dsimp only [compileLRNStep] at hExt dCont
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
  let curW : Fin W0 → Nat := shiftRightWires s x z
  let hcur1 : ∀ j, curW j < rPrev.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (shiftRightWires_lt s hx hz j) h1
  let rZero := addIsZero rPrev.circuit curW hcur1
  let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext)
  let eZ := c.logicExtends_trans rPrev.ext rZero.ext
  let rS0 := step0Fn rZero.circuit curW rPrev.wires eZ
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
  let h3 := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
  let eS0 := c.logicExtends_trans eZ rS0.ext
  let rS1 := step1Fn rS0.circuit curW rPrev.wires eS0
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 h3))
    (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
  let h4 := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
  let eS1 := c.logicExtends_trans eS0 rS1.ext
  let curBit0 : Nat := x ⟨s, hs⟩
  let hBit0 : curBit0 < rS1.circuit.size :=
    Nat.lt_of_lt_of_le (hx ⟨s, hs⟩)
      (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))
  let rRaw := addBvIte rS1.circuit (Nat.max Ws0 Ws1) curBit0 rS1.wires rS0.wires hBit0
    rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4)
  let h5 := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
  let eRaw := c.logicExtends_trans eS1 rRaw.ext
  let rBd := boundFn rRaw.circuit curW eRaw
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
  let h6 := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
  let hRawBd : ∀ j, rRaw.wires j < rBd.circuit.size := fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6
  let rMin := addBvMin rBd.circuit Wout rRaw.wires rBd.wires hRawBd rBd.lt
  let h7 := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
  let hZMin : rZero.wire < rMin.circuit.size :=
    Nat.lt_of_lt_of_le rZero.lt
      (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7))))
  let hPrevMin : ∀ j, rPrev.wires j < rMin.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (rPrev.lt j)
      (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7)))))
  let rNext := addBvIte rMin.circuit Wout rZero.wire rPrev.wires rMin.wires hZMin hPrevMin rMin.lt
  have eNext : rNext.circuit.Extends cTot := hExt
  have eMin : rMin.circuit.Extends cTot :=
    rMin.circuit.extends_trans (rMin.circuit.extends_of_logicExtends rNext.ext) eNext
  have eLe : (addBvLeFlex rBd.circuit rRaw.wires rBd.wires hRawBd rBd.lt).circuit.Extends cTot := by
    dsimp only [rMin, addBvMin] at eMin
    exact (addBvLeFlex rBd.circuit rRaw.wires rBd.wires hRawBd rBd.lt).circuit.extends_trans
      ((addBvLeFlex rBd.circuit rRaw.wires rBd.wires hRawBd rBd.lt).circuit.extends_of_logicExtends
        (addBvIte _ Wout _ rRaw.wires rBd.wires _ _ _).ext) eMin
  have eBd : rBd.circuit.Extends cTot :=
    rBd.circuit.extends_trans (rBd.circuit.extends_of_logicExtends rMin.ext) eMin
  have eRawC : rRaw.circuit.Extends cTot :=
    rRaw.circuit.extends_trans (rRaw.circuit.extends_of_logicExtends rBd.ext) eBd
  have eS1C : rS1.circuit.Extends cTot :=
    rS1.circuit.extends_trans (rS1.circuit.extends_of_logicExtends rRaw.ext) eRawC
  have eS0C : rS0.circuit.Extends cTot :=
    rS0.circuit.extends_trans (rS0.circuit.extends_of_logicExtends rS1.ext) eS1C
  have eZero : rZero.circuit.Extends cTot :=
    rZero.circuit.extends_trans (rZero.circuit.extends_of_logicExtends rS0.ext) eS0C
  let M := W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4
  have hM1 : 1 ≤ M := by omega
  have hCurTop : qIff (.fvar (b + curW ⟨t', ht'⟩)) .top ∈ Γ := by
    have hEqW : curW ⟨t', ht'⟩ = x ⟨t' + s, hts⟩ := by
      dsimp only [curW, shiftRightWires]; simp only [hts, ↓reduceDIte]
    rw [hEqW]; exact hTop
  let rawV := circuitBitVec b rRaw.wires
  let minV := circuitBitVec b rMin.wires
  let nextV := circuitBitVec b rNext.wires
  have hRawA := bitVecAtom_circuitBitVec b rRaw.wires
  have hMinA := bitVecAtom_circuitBitVec b rMin.wires
  have hNextA := bitVecAtom_circuitBitVec b rNext.wires
  let E_raw := accumList (targetSpec target (t' + 1) rawV) Ninv
  let rLeW := (addBvLeFlex rBd.circuit rRaw.wires rBd.wires hRawBd rBd.lt).wire
  let E_rawLe := QForm.fvar (b + rLeW) :: E_raw
  let E_min := bvEqList minV rawV
  let E_minSpec := accumList (targetSpec target (t' + 1) minV) Ninv
  let zNegF := QForm.neg (.fvar (b + rZero.wire))
  let E_next := bvEqList nextV minV
  let E_out := accumList (targetSpec target (t' + 1) nextV) Ninv
  have hERawLen : E_raw.length ≤ Ninv := Nat.le_of_eq (accumList_length _ Ninv)
  have hERawSz : qListSize E_raw ≤ Ninv * 9 :=
    qListSize_accumList_le _ 9 Ninv (fun j _ => qSize_targetSpec_le hTSz (t' + 1) hRawA j)
  have hEMinSpecLen : E_minSpec.length ≤ Ninv := Nat.le_of_eq (accumList_length _ Ninv)
  have hEMinSpecSz : qListSize E_minSpec ≤ Ninv * 9 :=
    qListSize_accumList_le _ 9 Ninv (fun j _ => qSize_targetSpec_le hTSz (t' + 1) hMinA j)
  have hEOutLen : E_out.length ≤ Ninv := Nat.le_of_eq (accumList_length _ Ninv)
  have hEOutSz : qListSize E_out ≤ Ninv * 9 :=
    qListSize_accumList_le _ 9 Ninv (fun j _ => qSize_targetSpec_le hTSz (t' + 1) hNextA j)
  -- Phase B (`E_minSpec ++ Γ ⊢ Δ` from `dCont : E_out ++ Γ ⊢ Δ` via `zNeg` + `addBvIte_false` + transfer):
  let stepZNext : ∀ {Γ₀ : List QForm} (B : Nat),
      (∀ a ∈ Γ, a ∈ Γ₀) →
      GStarBounded 0 ((E_next ++ [zNegF]) ++ Γ₀) Δ B →
      GStarBounded 0 Γ₀ Δ (B + polyCost (M * 31000) Γ₀ Δ) :=
    fun {Γ₀} B hSub0 dB => by
      have dB' : GStarBounded 0 (E_next ++ (zNegF :: Γ₀)) Δ B :=
        dB.castL (by simp only [List.append_assoc, List.singleton_append])
      let dIte := g0StarB_addBvIte_false (Nat.le_refl Wout) eNext B
        (fun φ hφ => List.mem_cons_of_mem _ (hSub0 _ (hDef φ hφ))) List.mem_cons_self dB'
      let dZ := g0StarB_seq_ctx (E₁ := [zNegF]) (K₁ := 1) (Q₁ := 2)
        (by simp) (by dsimp only [zNegF]; simp only [qListSize, qSize]; decide)
        (fun B1 d1 => g0StarB_cut1_ctx zNegF rfl (S := 2)
          (by dsimp only [zNegF, qSize]; decide)
          (g0StarB_notIsZero_of_bitTop curW hcur1 eZero
            (fun φ hφ => hSub0 _ (hDef φ hφ)) ⟨t', ht'⟩ (hSub0 _ hCurTop)) d1)
        dIte
      exact dZ.mono (Nat.add_le_add_left
        (polyCost_mono (stepZNext_arith W0 Wout M
          (by dsimp only [M]; omega) (by dsimp only [M]; omega) hM1) Γ₀ Δ) B)
  have hENextZLen : (E_next ++ [zNegF]).length ≤ Wout + 1 := by
    simp only [E_next, bvEqList, bvEqListN, List.length_append, accumList_length,
      Nat.max_self, List.length_singleton]
    exact Nat.le_refl _
  have hENextZSz : qListSize (E_next ++ [zNegF]) ≤ Wout * 7 + 2 := by
    simp only [E_next, bvEqList, bvEqListN, qListSize_append, Nat.max_self]
    have hq := qListSize_accumList_le (bvBitEq nextV minV) 7 Wout
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq hNextA hMinA k))
    have hz : qListSize [zNegF] = 2 := by dsimp only [zNegF]; simp only [qListSize, qSize]
    rw [hz]; exact Nat.add_le_add_right hq 2
  have dCont' : GStarBounded 0 (E_out ++ Γ) Δ BCont := dCont
  let dContW := dCont'.subsetPoly (Γ₂ := E_out ++ (E_minSpec ++ Γ)) (Δ₂ := Δ) (K := 0) (Q := 0)
    (fun a ha => by
      rcases List.mem_append.mp ha with hO | hG
      · exact List.mem_append_left _ hO
      · exact List.mem_append_right _ (List.mem_append_right _ hG))
    (fun _ h => h)
    (by simp only [List.length_append]; omega)
    (by simp only [seqSize, qListSize_append]; omega)
  let dPipeB := g0StarB_pipe_ctx (Γ := E_minSpec ++ Γ) (E₁ := E_next ++ [zNegF]) (E₂ := E_out)
    hENextZLen hENextZSz hEOutLen hEOutSz
    (fun B dB => stepZNext B (fun a ha => List.mem_append_right _ ha) dB)
    (fun B dB => g0StarB_transfer_targetSpec hMinA hNextA hTQF hTSz (t' + 1) Ninv B
      (fun j hj => List.mem_append_left _ (List.mem_append_left _ (mem_accumList_of_lt _ hj)))
      (fun j hj => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hj)))
      dB)
    dContW
  let dMinSpec : GStarBounded 0 (E_minSpec ++ Γ) Δ
      (BCont + polyCost (M * 36000) (E_minSpec ++ Γ) Δ) := by
    refine dPipeB.mono ?_
    rw [Nat.add_assoc BCont]
    refine Nat.add_le_add_left ?_ BCont
    have hSub32 : polyCost (32 + 0 + 0) (E_out ++ (E_minSpec ++ Γ)) Δ ≤
        polyCost (32 + Ninv + Ninv * 9) (E_minSpec ++ Γ) Δ := by
      have h0 := polyCost_ext (P₁ := 32) (P₂ := 32 + Ninv + Ninv * 9)
        (K := Ninv) (Q := Ninv * 9) (E_minSpec ++ Γ) Δ E_out []
        (by simp only [List.length_nil]; exact hEOutLen)
        (by simp only [qListSize]; exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) hEOutSz)
        (by omega) (by omega)
      simp only [List.nil_append] at h0
      exact Nat.le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    exact Nat.le_trans (Nat.add_le_add_right hSub32 _)
      (polyCost_add (E_minSpec ++ Γ) Δ
        (dMinSpec_arith Wout Ninv M (by dsimp only [M]; omega) (by dsimp only [M]; omega)))
  -- Phase A (`Γ ⊢ Δ` producing `E_minSpec ++ Γ` via `E_raw` -> `rLeW` -> `E_min` -> transfer):
  let Ws01 := Nat.max Ws0 Ws1
  have hEMinAllLen : (E_min ++ E_rawLe).length ≤ Nat.max Wout Ws01 + Ninv + 1 := by
    simp only [E_min, E_rawLe, bvEqList, bvEqListN, List.length_append, List.length_cons,
      accumList_length]
    dsimp only [Ws01]
    omega
  have hEMinAllSz : qListSize (E_min ++ E_rawLe) ≤ Nat.max Wout Ws01 * 7 + Ninv * 9 + 1 := by
    simp only [E_min, E_rawLe, bvEqList, bvEqListN, qListSize_append, qListSize]
    have hqM := qListSize_accumList_le (bvBitEq minV rawV) 7 (Nat.max Wout Ws01)
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq hMinA hRawA k))
    have hLeSz : qSize (.fvar (b + rLeW)) = 1 := rfl
    rw [hLeSz]
    dsimp only [Ws01] at hqM ⊢
    have hs := Nat.add_le_add hqM (Nat.add_le_add_left hERawSz 1)
    omega
  let stepRawMin : ∀ B : Nat,
      GStarBounded 0 ((E_min ++ E_rawLe) ++ Γ) Δ B →
      GStarBounded 0 Γ Δ (B + polyCost (M * M * (4 * PStep + 50000)) Γ Δ) :=
    fun B dB => by
      have dB1 : GStarBounded 0 (E_min ++ (.fvar (b + rLeW) :: (E_raw ++ Γ))) Δ B :=
        dB.castL (by simp only [E_rawLe, List.append_assoc, List.cons_append])
      let dMin := g0StarB_addBvMin_true hWbd eMin B
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ (hDef φ hφ)))
        List.mem_cons_self dB1
      let dLe := g0StarB_seq_ctx (E₁ := [.fvar (b + rLeW)]) (K₁ := 1) (Q₁ := 1)
        (by simp) (by simp only [qListSize, qSize]; decide)
        (fun B1 d1 => g0StarB_cut1_ctx (.fvar (b + rLeW)) rfl (S := 1) (Nat.le_refl 1)
          (hLe eRaw
            (fun j => Nat.lt_of_lt_of_le (hcur1 j)
              (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
            hRawBd rBd.lt rfl eLe
            (fun a ha => List.mem_append_right _ ha)
            (fun j hj => List.mem_append_left _ (mem_accumList_of_lt _ hj))) d1)
        dMin
      let dRaw := g0StarB_seq_ctx hERawLen hERawSz
        (fun B1 d1 => g0StarB_raw_targetSpec eRawC hTQF hTSz (t' + 1) Ninv PStep B1 hDef
          (fun j hj {Γ' Δ'} hSub => hS0 eZ
            (fun i => Nat.lt_of_lt_of_le (hcur1 i) h2)
            (fun i => Nat.lt_of_lt_of_le (rPrev.lt i) h2) rfl rfl eS0C j hj hSub)
          (fun j hj {Γ' Δ'} hSub => hS1 eS0
            (fun i => Nat.lt_of_lt_of_le (hcur1 i) (Nat.le_trans h2 h3))
            (fun i => Nat.lt_of_lt_of_le (rPrev.lt i) (Nat.le_trans h2 h3))
            rfl rfl eS1C j hj hSub) d1)
        dLe
      exact dRaw.mono (Nat.add_le_add_left
        (polyCost_mono (stepRawMin_arith Wout Ws01 Wbd Ninv PStep M
          (by have := nat_max_le_add Wout (Nat.max Ws0 Ws1); dsimp only [M, Ws01] at *; omega)
          (by dsimp only [M, Ws01]; omega)
          (by dsimp only [M]; omega)
          (by dsimp only [M]; omega)
          hM1) Γ Δ) B)
  let stepMinSpec : ∀ B : Nat,
      GStarBounded 0 (E_minSpec ++ Γ) Δ B →
      GStarBounded 0 Γ Δ
        (B + polyCost (M * M * (4 * PStep + 50000) + (Ninv + 1) * 2000 +
          (Nat.max Wout Ws01 + Ninv + 1) + (Nat.max Wout Ws01 * 7 + Ninv * 9 + 1) +
          Ninv + Ninv * 9 + 32) Γ Δ) :=
    fun B d1 =>
      g0StarB_pipe_ctx hEMinAllLen hEMinAllSz hEMinSpecLen hEMinSpecSz
        stepRawMin
        (fun B2 d2 => g0StarB_transfer_targetSpec hRawA hMinA hTQF hTSz (t' + 1) Ninv B2
          (fun j hj => List.mem_append_left _ (List.mem_append_left _ (mem_accumList_of_lt _ hj)))
          (fun j hj => List.mem_append_left _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (mem_accumList_of_lt _ hj))))
          d2)
        d1
  let dAll := g0StarB_seq_ctx hEMinSpecLen hEMinSpecSz stepMinSpec dMinSpec
  exact dAll.mono (Nat.add_le_add_left
    (polyCost_mono (stepActive_end_arith (Nat.max Wout Ws01) Ninv PStep M
      (by dsimp only [M]; omega) hM1
      (by have := nat_max_le_add Wout (Nat.max Ws0 Ws1); dsimp only [M, Ws01] at *; omega)) Γ Δ)
    BCont)

/-- Top-bit lookup for `curW = shiftRightWires s x z` when `t' + s = K - 1`. -/
theorem shiftRightWires_top_at {W0 : Nat} {x : Fin W0 → Nat} {z b s t' K : Nat} {Γ : List QForm}
    (ht' : t' < W0) (hPos : 0 < K) (hK : K ≤ W0) (hts : t' + s = K - 1)
    {curW : Fin W0 → Nat} (hCur : curW = shiftRightWires s x z)
    (hTop : qIff (.fvar (b + x ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hK⟩))
      .top ∈ Γ) :
    qIff (.fvar (b + curW ⟨t', ht'⟩)) .top ∈ Γ := by
  subst hCur
  have hlt : t' + s < W0 := by omega
  dsimp only [shiftRightWires]
  simp only [hlt, ↓reduceDIte]
  have hFin : (⟨t' + s, hlt⟩ : Fin W0) =
      ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hK⟩ :=
    Fin.ext hts
  rw [hFin]
  exact hTop

/-- High-bit zero tail for `curW = shiftRightWires s x z` when `K ≤ t1 + s`. -/
theorem shiftRightWires_bot_above {W0 : Nat} {x : Fin W0 → Nat} {z b s t1 K : Nat} {Γ : List QForm}
    (hK : K ≤ t1 + s) {curW : Fin W0 → Nat} (hCur : curW = shiftRightWires s x z)
    (hZ : qIff (.fvar (b + z)) .bot ∈ Γ)
    (hHiBot : ∀ k (hk : k < W0), K ≤ k → qIff (.fvar (b + x ⟨k, hk⟩)) .bot ∈ Γ)
    (k : Nat) (hk : k < W0) (ht1 : t1 ≤ k) :
    qIff (.fvar (b + curW ⟨k, hk⟩)) .bot ∈ Γ := by
  subst hCur
  dsimp only [shiftRightWires]
  if hks : k + s < W0 then
    simp only [hks, ↓reduceDIte]
    exact hHiBot (k + s) hks (by omega)
  else
    simp only [hks, ↓reduceDIte]
    exact hZ

/-- Accumulate `targetSpec target 0 (circuitBitVec b base)` up to `Ninv` from bitwise proofs. -/
private def g0StarB_base_targetSpec {Wout : Nat} (base : Fin Wout → Nat)
    {target : Nat → Nat → QForm} (hTQF : ∀ t j, IsQFree (target t j) = true)
    (hTSz : ∀ t j, qSize (target t j) ≤ 2)
    (Ninv PBase BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hBase : ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (targetSpec target 0 (circuitBitVec b base) j :: Δ') (polyCost PBase Γ' Δ'))
    (dCont : GStarBounded 0
      (accumList (targetSpec target 0 (circuitBitVec b base)) Ninv ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((Ninv + 1) * (PBase + 25)) Γ Δ) := by
  have hbA := bitVecAtom_circuitBitVec b base
  refine (g0StarBAccumCuts (targetSpec target 0 (circuitBitVec b base))
    (isQFree_targetSpec hTQF 0 hbA) PBase 9 BCont Ninv
    (fun j _ => qSize_targetSpec_le hTSz 0 hbA j)
    (fun j hj => hBase j hj (fun a ha => List.mem_append_right _ ha))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by
      have hSplit : (Ninv + 1) * (PBase + 25) = Ninv * (PBase + 25) + (PBase + 25) := by
        rw [Nat.add_mul Ninv 1, Nat.one_mul]
      rw [hSplit, Nat.add_assoc (Ninv * _)]
      exact Nat.add_le_add (Nat.mul_le_mul_left Ninv (by omega)) (by omega)) Γ Δ) BCont)

/-- Propositional step-count congruence for `compileLRNLoop`. -/
private theorem compileLRNLoop_congr_d {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c : QCircuit} {x : Fin W0 → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {hWbd : Wbd ≤ Wout} {base : Fin Wout → Nat} {hbase : ∀ j, base j < c.size}
    {d₁ d₂ : Nat} {hd₁ : d₁ ≤ W0} {hd₂ : d₂ ≤ W0} (h : d₁ = d₂) :
    compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d₁ hd₁ =
      compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d₂ hd₂ := by
  subst h
  rfl

/-- Tail-recursive continuation induction for `g0StarB_compileLRNLoop_target` over `t ≤ K`. -/
private def g0StarB_compileLRNLoop_target_aux {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c cTot : QCircuit} {x : Fin W0 → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    (hWbd : Wbd ≤ Wout) {base : Fin Wout → Nat} {hbase : ∀ j, base j < c.size}
    (K : Nat) (hK : K ≤ W0)
    {target : Nat → Nat → QForm} (hTQF : ∀ t j, IsQFree (target t j) = true)
    (hTSz : ∀ t j, qSize (target t j) ≤ 2)
    (Ninv PBase PStep : Nat) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hZ : qIff (.fvar (b + z)) .bot ∈ Γ)
    (hHiBot : ∀ k (hk : k < W0), K ≤ k → qIff (.fvar (b + x ⟨k, hk⟩)) .bot ∈ Γ)
    (hTopK : ∀ (hPos : 0 < K),
      qIff (.fvar (b + x ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hK⟩)) .top ∈ Γ)
    (hBase : ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (targetSpec target 0 (circuitBitVec b base) j :: Δ') (polyCost PBase Γ' Δ'))
    (hS0 : ∀ (t' : Nat), t' + 1 ≤ K →
      ∀ {c' : QCircuit} {curW : Fin W0 → Nat} {prevW : Fin Wout → Nat}
        (he : c.LogicExtends c') (hc : ∀ j, curW j < c'.size) (hp : ∀ j, prevW j < c'.size),
        curW = shiftRightWires (K - (t' + 1)) x z →
        (step0Fn c' curW prevW he hc hp).circuit.Extends cTot →
        ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
          (∀ i < Ninv, targetSpec target t' (circuitBitVec b prevW) i ∈ Γ') →
          GStarBounded 0 Γ'
            (targetSpec target (t' + 1)
              (circuitBitVec b (step0Fn c' curW prevW he hc hp).wires) j :: Δ')
            (polyCost PStep Γ' Δ'))
    (hS1 : ∀ (t' : Nat), t' + 1 ≤ K →
      ∀ {c' : QCircuit} {curW : Fin W0 → Nat} {prevW : Fin Wout → Nat}
        (he : c.LogicExtends c') (hc : ∀ j, curW j < c'.size) (hp : ∀ j, prevW j < c'.size),
        curW = shiftRightWires (K - (t' + 1)) x z →
        (step1Fn c' curW prevW he hc hp).circuit.Extends cTot →
        ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
          (∀ i < Ninv, targetSpec target t' (circuitBitVec b prevW) i ∈ Γ') →
          GStarBounded 0 Γ'
            (targetSpec target (t' + 1)
              (circuitBitVec b (step1Fn c' curW prevW he hc hp).wires) j :: Δ')
            (polyCost PStep Γ' Δ'))
    (hLe : ∀ (t' : Nat), t' + 1 ≤ K →
      ∀ {c' : QCircuit} {curW : Fin W0 → Nat} {rawW : Fin (Nat.max Ws0 Ws1) → Nat}
        (he : c.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hrawB : ∀ j, rawW j < (boundFn c' curW he hc).circuit.size)
        (hbdB : ∀ j, (boundFn c' curW he hc).wires j < (boundFn c' curW he hc).circuit.size),
        curW = shiftRightWires (K - (t' + 1)) x z →
        (addBvLeFlex (boundFn c' curW he hc).circuit rawW (boundFn c' curW he hc).wires
          hrawB hbdB).circuit.Extends cTot →
        ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
          (∀ j < Ninv, targetSpec target (t' + 1) (circuitBitVec b rawW) j ∈ Γ') →
          GStarBounded 0 Γ'
            (.fvar (b + (addBvLeFlex (boundFn c' curW he hc).circuit rawW
              (boundFn c' curW he hc).wires hrawB hbdB).wire) :: Δ')
            (polyCost PStep Γ' Δ')) :
    ∀ (t : Nat) (_htK : t ≤ K) (BCont : Nat)
      (hd : (W0 - K) + t ≤ W0)
      (_hExt : (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
        ((W0 - K) + t) hd).circuit.Extends cTot),
      GStarBounded 0
        (accumList (targetSpec target t
          (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
            ((W0 - K) + t) hd).wires)) Ninv ++ Γ) Δ BCont →
      GStarBounded 0 Γ Δ
        (BCont + polyCost
          ((t + 1) * ((W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
            (W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
            (PBase + 4 * PStep + 120000))) Γ Δ)
  | 0, _, BCont, hd, hExt, dCont => by
      let M := W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4
      have hM1 : 1 ≤ M := by omega
      let rInit := compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
        ((W0 - K) + 0) hd
      let baseV := circuitBitVec b base
      let initV := circuitBitVec b rInit.wires
      have hBaseA := bitVecAtom_circuitBitVec b base
      have hInitA := bitVecAtom_circuitBitVec b rInit.wires
      let E_eq := bvEqList baseV initV
      let E_base := accumList (targetSpec target 0 baseV) Ninv
      let E_init := accumList (targetSpec target 0 initV) Ninv
      have hEEqLen : E_eq.length ≤ Wout := by
        simp only [E_eq, bvEqList, bvEqListN, accumList_length, Nat.max_self]
        exact Nat.le_refl _
      have hEEqSz : qListSize E_eq ≤ Wout * 7 := by
        simp only [E_eq, bvEqList, bvEqListN, Nat.max_self]
        exact qListSize_accumList_le _ 7 Wout
          (fun k _ => Nat.le_of_eq (qSize_bvBitEq hBaseA hInitA k))
      have hEBaseLen : E_base.length ≤ Ninv := Nat.le_of_eq (accumList_length _ Ninv)
      have hEBaseSz : qListSize E_base ≤ Ninv * 9 :=
        qListSize_accumList_le _ 9 Ninv (fun j _ => qSize_targetSpec_le hTSz 0 hBaseA j)
      have hEInitLen : E_init.length ≤ Ninv := Nat.le_of_eq (accumList_length _ Ninv)
      have hEInitSz : qListSize E_init ≤ Ninv * 9 :=
        qListSize_accumList_le _ 9 Ninv (fun j _ => qSize_targetSpec_le hTSz 0 hInitA j)
      let dPipe := g0StarB_pipe_ctx (E₁ := E_base) (E₂ := E_init)
        hEBaseLen hEBaseSz hEInitLen hEInitSz
        (fun B1 d1 => g0StarB_base_targetSpec base hTQF hTSz Ninv PBase B1 hBase d1)
        (fun B2 d2 => g0StarB_pipe_ctx (Γ := E_base ++ Γ) (E₁ := E_eq) (E₂ := E_init)
          hEEqLen hEEqSz hEInitLen hEInitSz
          (fun B3 d3 => g0StarB_compileLRNLoop_zero_prefix K ((W0 - K) + 0) hd (by omega) hExt B3
            (fun φ hφ => List.mem_append_right _ (hDef φ hφ))
            (List.mem_append_right _ hZ)
            (fun k hk hKk => List.mem_append_right _ (hHiBot k hk hKk)) d3)
          (fun B4 d4 => g0StarB_transfer_targetSpec_rev hBaseA hInitA hTQF hTSz 0 Ninv B4
            (fun j hj => List.mem_append_left _ (mem_accumList_of_lt _ hj))
            (fun j hj => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hj)))
            d4)
          d2)
        dCont
      refine dPipe.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
      simp only [Nat.zero_add, Nat.one_mul]
      have hZeroPfx : ((W0 - K + 0 + 1) * ((W0 + Wout + 1) * 20000) + 20000) ≤ M * M * 40000 := by
        have h1 : W0 - K + 0 + 1 ≤ M := by dsimp only [M]; omega
        have h2 : (W0 + Wout + 1) * 20000 ≤ M * 20000 :=
          Nat.mul_le_mul_right 20000 (by dsimp only [M]; omega)
        have hm := Nat.mul_le_mul h1 h2
        rw [← Nat.mul_assoc M M 20000] at hm
        have hc : 20000 ≤ M * M * 20000 := by
          have hMM := Nat.mul_pos hM1 hM1
          have h0 := Nat.mul_le_mul_right 20000 hMM
          rw [Nat.one_mul] at h0; exact h0
        have hs := Nat.add_le_add hm hc
        rw [← Nat.mul_add (M * M)] at hs
        exact Nat.le_trans hs (Nat.mul_le_mul_left (M * M) (by decide))
      have hBaseSq : (Ninv + 1) * (PBase + 25) ≤ M * M * (PBase + 25) := by
        have hN : Ninv + 1 ≤ M * M :=
          Nat.le_trans (by dsimp only [M]; omega : Ninv + 1 ≤ M * 1) (Nat.mul_le_mul_left M hM1)
        exact Nat.mul_le_mul_right _ hN
      have hRestSq : (Ninv + 1) * 2000 + Wout + Wout * 7 + Ninv + Ninv * 9 + 32 +
          Ninv + Ninv * 9 + Ninv + Ninv * 9 + 32 ≤ M * M * 10000 := by
        have h1 : (Ninv + 1) * 2000 ≤ M * 2000 :=
          Nat.mul_le_mul_right 2000 (by dsimp only [M]; omega)
        have h2 : Wout + Wout * 7 + Ninv + Ninv * 9 + 32 +
            Ninv + Ninv * 9 + Ninv + Ninv * 9 + 32 ≤ M * 1000 := by
          have hSmall : Wout + Wout * 7 + Ninv + Ninv * 9 + 32 +
              Ninv + Ninv * 9 + Ninv + Ninv * 9 + 32 ≤ M * 40 := by
            dsimp only [M]; omega
          exact Nat.le_trans hSmall (Nat.mul_le_mul_left M (by decide))
        rw [flat_reassoc10 ((Ninv + 1) * 2000) Wout (Wout * 7) Ninv (Ninv * 9) 32
          Ninv (Ninv * 9) Ninv (Ninv * 9) 32]
        have hs := Nat.add_le_add h1 h2
        rw [← Nat.mul_add M] at hs
        have hM_le_MM : M ≤ M * M := by
          have hm := Nat.mul_le_mul_left M hM1
          rw [Nat.mul_one] at hm; exact hm
        exact Nat.le_trans hs
          (Nat.le_trans (Nat.mul_le_mul_left M (by decide : 2000 + 1000 ≤ 10000))
            (Nat.mul_le_mul_right 10000 hM_le_MM))
      have hReZero : ∀ b0 zp tr a1 a2 a3 a4 a5 a6 a7 a8 : Nat,
          b0 + (zp + tr + a1 + a2 + a3 + a4 + 32) + a5 + a6 + a7 + a8 + 32 =
          (b0 + zp) + (tr + a1 + a2 + a3 + a4 + 32 + a5 + a6 + a7 + a8 + 32) := by
        intro b0 zp tr a1 a2 a3 a4 a5 a6 a7 a8; omega
      rw [hReZero ((Ninv + 1) * (PBase + 25))
        ((W0 - K + 0 + 1) * ((W0 + Wout + 1) * 20000) + 20000)
        ((Ninv + 1) * 2000) Wout (Wout * 7) Ninv (Ninv * 9)
        Ninv (Ninv * 9) Ninv (Ninv * 9)]
      have hComb := Nat.add_le_add (Nat.add_le_add hBaseSq hZeroPfx) hRestSq
      rw [← Nat.mul_add (M * M), ← Nat.mul_add (M * M)] at hComb
      refine Nat.le_trans hComb (Nat.mul_le_mul_left (M * M) ?_)
      have hSubC : ∀ pb ps c1 c2 c3 : Nat, c1 ≤ c3 →
          (pb + 25) + c1 + c2 ≤ pb + 4 * ps + (c3 + c2 + 25) := by
        intro pb ps c1 c2 c3 hc; omega
      exact Nat.le_trans (hSubC PBase PStep 40000 10000 40000 (Nat.le_refl _))
        (Nat.add_le_add_left (by decide) (PBase + 4 * PStep))
  | t' + 1, ht1K, BCont, hd1, hExt, dCont => by
      let M := W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4
      have hM1 : 1 ≤ M := by omega
      have hPosK : 0 < K := by omega
      have ht' : t' < W0 := by omega
      have hd0 : (W0 - K) + t' ≤ W0 := by omega
      have hdEq : (W0 - K) + (t' + 1) = ((W0 - K) + t') + 1 := by omega
      let rPrev := compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
        ((W0 - K) + t') hd0
      let s := W0 - (((W0 - K) + t') + 1)
      have hs : s < W0 := by omega
      have hsEq : s = K - (t' + 1) := by omega
      have hts : t' + s < W0 := by omega
      have hStepEq : (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
          ((W0 - K) + (t' + 1)) hd1) =
          compileLRNStep c x z hx hz step0Fn step1Fn boundFn rPrev s hs :=
        compileLRNLoop_congr_d (hd₂ := Nat.le_trans (Nat.le_of_eq hdEq.symm) hd1) hdEq
      have hExtStep :
          (compileLRNStep c x z hx hz step0Fn step1Fn boundFn rPrev s hs).circuit.Extends cTot := by
        rw [← hStepEq]; exact hExt
      have hExtPrev : rPrev.circuit.Extends cTot :=
        compileLRNStep_prev_extends rPrev s hs hExtStep
      let E_prev := accumList (targetSpec target t' (circuitBitVec b rPrev.wires)) Ninv
      let E_next := accumList (targetSpec target (t' + 1)
        (circuitBitVec b (compileLRNStep c x z hx hz step0Fn step1Fn boundFn rPrev s hs).wires)) Ninv
      have hPrevA := bitVecAtom_circuitBitVec b rPrev.wires
      have hNextA := bitVecAtom_circuitBitVec b
        (compileLRNStep c x z hx hz step0Fn step1Fn boundFn rPrev s hs).wires
      have hEPrevLen : E_prev.length ≤ Ninv := Nat.le_of_eq (accumList_length _ Ninv)
      have hEPrevSz : qListSize E_prev ≤ Ninv * 9 :=
        qListSize_accumList_le _ 9 Ninv (fun j _ => qSize_targetSpec_le hTSz t' hPrevA j)
      have hENextLen : E_next.length ≤ Ninv := Nat.le_of_eq (accumList_length _ Ninv)
      have hENextSz : qListSize E_next ≤ Ninv * 9 :=
        qListSize_accumList_le _ 9 Ninv (fun j _ => qSize_targetSpec_le hTSz (t' + 1) hNextA j)
      have dContStep : GStarBounded 0 (E_next ++ Γ) Δ BCont :=
        dCont.castL (by rw [hStepEq])
      have hTopAt : qIff (.fvar (b + x ⟨t' + s, hts⟩)) .top ∈ Γ := by
        have hFin : (⟨t' + s, hts⟩ : Fin W0) =
            ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPosK Nat.one_pos) hK⟩ :=
          Fin.ext (by dsimp only [s]; omega)
        rw [hFin]
        exact hTopK hPosK
      let dOne := g0StarB_pipe_ctx (E₁ := E_prev) (E₂ := E_next)
        hEPrevLen hEPrevSz hENextLen hENextSz
        (fun B1 d1 => g0StarB_compileLRNLoop_target_aux hWbd K hK hTQF hTSz Ninv PBase PStep
          hDef hZ hHiBot hTopK hBase hS0 hS1 hLe t' (by omega) B1 hd0 hExtPrev d1)
        (fun B2 d2 => g0StarB_compileLRNStep_target_active hWbd rPrev s hs t' ht' hts hExtStep
          hTQF hTSz Ninv PStep B2
          (fun φ hφ => List.mem_append_right _ (hDef φ hφ))
          (List.mem_append_right _ hTopAt)
          (fun j hj => List.mem_append_left _ (mem_accumList_of_lt _ hj))
          (fun {c' curW prevW} he hc hp hcur hprev heS0 j hj {Γ' Δ'} hSub =>
            hS0 t' ht1K he hc hp (hsEq ▸ hcur) heS0 j hj
              (fun a ha => hSub a (List.mem_append_right _ ha))
              (fun i hi => hSub _ (hprev ▸ List.mem_append_left _ (mem_accumList_of_lt _ hi))))
          (fun {c' curW prevW} he hc hp hcur hprev heS1 j hj {Γ' Δ'} hSub =>
            hS1 t' ht1K he hc hp (hsEq ▸ hcur) heS1 j hj
              (fun a ha => hSub a (List.mem_append_right _ ha))
              (fun i hi => hSub _ (hprev ▸ List.mem_append_left _ (mem_accumList_of_lt _ hi))))
          (fun {c' curW rawW} he hc hrawB hbdB hcur heLe {Γ' Δ'} hSub hRaw =>
            hLe t' ht1K he hc hrawB hbdB (hsEq ▸ hcur) heLe
              (fun a ha => hSub a (List.mem_append_right _ ha)) hRaw)
          d2)
        dContStep
      refine dOne.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
      let PIter := M * M * (PBase + 4 * PStep + 120000)
      have hStepBd : M * M * (4 * PStep + 100000) + Ninv + Ninv * 9 + Ninv + Ninv * 9 + 32 ≤
          PIter := by
        have hSmall : Ninv + Ninv * 9 + Ninv + Ninv * 9 + 32 ≤ M * M * 20000 := by
          have h1 : Ninv + Ninv * 9 + Ninv + Ninv * 9 + 32 ≤ M * 40 := by
            dsimp only [M]; omega
          have hM_le_MM : M ≤ M * M := by
            have hm := Nat.mul_le_mul_left M hM1
            rw [Nat.mul_one] at hm; exact hm
          exact Nat.le_trans h1
            (Nat.le_trans (Nat.mul_le_mul_left M (by decide))
              (Nat.mul_le_mul_right 20000 hM_le_MM))
        rw [pipe_reassoc5 (M * M * (4 * PStep + 100000)) Ninv (Ninv * 9) Ninv (Ninv * 9) 32]
        have hs2 := Nat.add_le_add_left hSmall (M * M * (4 * PStep + 100000))
        rw [← Nat.mul_add (M * M)] at hs2
        refine Nat.le_trans hs2 (Nat.mul_le_mul_left (M * M) ?_)
        have hEqC : ∀ pb ps c1 c2 : Nat,
            (4 * ps + c1) + c2 ≤ pb + 4 * ps + (c1 + c2) := by
          intro pb ps c1 c2; omega
        exact hEqC PBase PStep 100000 20000
      dsimp only [M, PIter] at hStepBd ⊢
      have hPipe6 : ∀ x y1 y2 y3 y4 y5 y6 : Nat,
          x + y1 + y2 + y3 + y4 + y5 + y6 = x + (y1 + y2 + y3 + y4 + y5 + y6) := by
        intro x y1 y2 y3 y4 y5 y6; omega
      rw [hPipe6 ((t' + 1) *
          ((W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
            (W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
            (PBase + 4 * PStep + 120000)))
        ((W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
          (W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) * (4 * PStep + 100000))
        Ninv (Ninv * 9) Ninv (Ninv * 9) 32]
      have hAdd := Nat.add_le_add_left hStepBd ((t' + 1) *
        ((W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
          (W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
          (PBase + 4 * PStep + 120000)))
      have hMulSucc : ∀ k p : Nat, (k + 1) * p + p = (k + 1 + 1) * p := by
        intro k p; rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
      rw [hMulSucc] at hAdd
      exact hAdd

/-- Full `G_0^*` target evaluator for `compileLRNLoop ... W0` under fixed highest-bit length `K ≤ W0`. -/
def g0StarB_compileLRNLoop_target {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c cTot : QCircuit} {x : Fin W0 → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    (hWbd : Wbd ≤ Wout) {base : Fin Wout → Nat} {hbase : ∀ j, base j < c.size}
    (K : Nat) (hK : K ≤ W0)
    (hExt : (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
      W0 (Nat.le_refl W0)).circuit.Extends cTot)
    {target : Nat → Nat → QForm} (hTQF : ∀ t j, IsQFree (target t j) = true)
    (hTSz : ∀ t j, qSize (target t j) ≤ 2)
    (Ninv PBase PStep BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hZ : qIff (.fvar (b + z)) .bot ∈ Γ)
    (hHiBot : ∀ k (hk : k < W0), K ≤ k → qIff (.fvar (b + x ⟨k, hk⟩)) .bot ∈ Γ)
    (hTopK : ∀ (hPos : 0 < K),
      qIff (.fvar (b + x ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hK⟩)) .top ∈ Γ)
    (hBase : ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (targetSpec target 0 (circuitBitVec b base) j :: Δ') (polyCost PBase Γ' Δ'))
    (hS0 : ∀ (t' : Nat), t' + 1 ≤ K →
      ∀ {c' : QCircuit} {curW : Fin W0 → Nat} {prevW : Fin Wout → Nat}
        (he : c.LogicExtends c') (hc : ∀ j, curW j < c'.size) (hp : ∀ j, prevW j < c'.size),
        curW = shiftRightWires (K - (t' + 1)) x z →
        (step0Fn c' curW prevW he hc hp).circuit.Extends cTot →
        ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
          (∀ i < Ninv, targetSpec target t' (circuitBitVec b prevW) i ∈ Γ') →
          GStarBounded 0 Γ'
            (targetSpec target (t' + 1)
              (circuitBitVec b (step0Fn c' curW prevW he hc hp).wires) j :: Δ')
            (polyCost PStep Γ' Δ'))
    (hS1 : ∀ (t' : Nat), t' + 1 ≤ K →
      ∀ {c' : QCircuit} {curW : Fin W0 → Nat} {prevW : Fin Wout → Nat}
        (he : c.LogicExtends c') (hc : ∀ j, curW j < c'.size) (hp : ∀ j, prevW j < c'.size),
        curW = shiftRightWires (K - (t' + 1)) x z →
        (step1Fn c' curW prevW he hc hp).circuit.Extends cTot →
        ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
          (∀ i < Ninv, targetSpec target t' (circuitBitVec b prevW) i ∈ Γ') →
          GStarBounded 0 Γ'
            (targetSpec target (t' + 1)
              (circuitBitVec b (step1Fn c' curW prevW he hc hp).wires) j :: Δ')
            (polyCost PStep Γ' Δ'))
    (hLe : ∀ (t' : Nat), t' + 1 ≤ K →
      ∀ {c' : QCircuit} {curW : Fin W0 → Nat} {rawW : Fin (Nat.max Ws0 Ws1) → Nat}
        (he : c.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hrawB : ∀ j, rawW j < (boundFn c' curW he hc).circuit.size)
        (hbdB : ∀ j, (boundFn c' curW he hc).wires j < (boundFn c' curW he hc).circuit.size),
        curW = shiftRightWires (K - (t' + 1)) x z →
        (addBvLeFlex (boundFn c' curW he hc).circuit rawW (boundFn c' curW he hc).wires
          hrawB hbdB).circuit.Extends cTot →
        ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
          (∀ j < Ninv, targetSpec target (t' + 1) (circuitBitVec b rawW) j ∈ Γ') →
          GStarBounded 0 Γ'
            (.fvar (b + (addBvLeFlex (boundFn c' curW he hc).circuit rawW
              (boundFn c' curW he hc).wires hrawB hbdB).wire) :: Δ')
            (polyCost PStep Γ' Δ'))
    (dCont : GStarBounded 0
      (accumList (targetSpec target K
        (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
          W0 (Nat.le_refl W0)).wires)) Ninv ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost
        ((K + 1) * ((W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
          (W0 + Wout + Nat.max Ws0 Ws1 + Wbd + Ninv + 4) *
          (PBase + 4 * PStep + 120000))) Γ Δ) := by
  have hdEq : (W0 - K) + K = W0 := Nat.sub_add_cancel hK
  have hd : (W0 - K) + K ≤ W0 := Nat.le_of_eq hdEq
  have hLoopEq : compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
      ((W0 - K) + K) hd =
      compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase
      W0 (Nat.le_refl W0) :=
    compileLRNLoop_congr_d hdEq
  exact g0StarB_compileLRNLoop_target_aux hWbd K hK hTQF hTSz Ninv PBase PStep
    hDef hZ hHiBot hTopK hBase hS0 hS1 hLe K (Nat.le_refl K) BCont hd
    (hLoopEq.symm ▸ hExt)
    (dCont.castL (by rw [hLoopEq]))

/-! ## Section 2: Fixed-Length Bitwise Evaluators for `onesLenFunc` & `shrPV1` -/

/-- Truth-table identity `A ⊢ A`. -/
private theorem id_bool_valid :
    boolSeqValidAll (k := 1) [.var 0] [.var 0] = true := by
  decide

/-- Truth-table reflexivity `⊢ A ↔ A`. -/
private theorem iff_refl_valid :
    boolSeqValidAll (k := 1) [] [BoolForm.iff (.var 0) (.var 0)] = true := by
  decide

/-- Derive `Γ ⊢ A :: Δ` at `polyCost 5000 Γ Δ` from `A ∈ Γ` (`IsQFree A`, `qSize A ≤ 9`). -/
def g0StarB_mem_qFree {Γ Δ : List QForm} {A : QForm}
    (hQF : IsQFree A = true) (hSz : qSize A ≤ 9) (hMem : A ∈ Γ) :
    GStarBounded 0 Γ (A :: Δ) (polyCost 5000 Γ Δ) :=
  ((g0StarBRule (k := 1) ![A]
    (fun r => by
      match r with
      | ⟨0, _⟩ => exact hQF
      | ⟨_ + 1, h⟩ => nomatch h)
    [.var 0] (.var 0) Γ Δ id_bool_valid
    (fun g hg => by
      rcases List.mem_singleton.mp hg with rfl
      exact hMem)
    9 (by decide)
    (fun r => by
      match r with
      | ⟨0, _⟩ => exact hSz
      | ⟨_ + 1, h⟩ => nomatch h)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact Nat.le_of_ble_eq_true rfl),
     Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono
    (polyCost_mono (by decide : 400 * 9 + 1000 ≤ 5000) Γ Δ)

/-- Derive `Γ ⊢ qIff A A :: Δ` at `polyCost 2000 Γ Δ` (`IsQFree A`, `qSize A ≤ 2`). -/
def g0StarB_qIff_refl {Γ Δ : List QForm} (A : QForm)
    (hQF : IsQFree A = true) (hSz : qSize A ≤ 2) :
    GStarBounded 0 Γ (qIff A A :: Δ) (polyCost 2000 Γ Δ) :=
  ((g0StarBRule (k := 1) ![A]
    (fun r => by
      match r with
      | ⟨0, _⟩ => exact hQF
      | ⟨_ + 1, h⟩ => nomatch h)
    [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ iff_refl_valid
    (fun _ hg => nomatch hg)
    2 (by decide)
    (fun r => by
      match r with
      | ⟨0, _⟩ => exact hSz
      | ⟨_ + 1, h⟩ => nomatch h)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ⟨(fun _ hg => nomatch hg), Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono
    (polyCost_mono (by decide : 400 * 2 + 1000 ≤ 2000) Γ Δ)

/-- Extract `c.Extends cTot` from `(compileLRNLoop c ... d hd).circuit.Extends cTot`. -/
private theorem compileLRNLoop_init_extends {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c cTot : QCircuit} {x : Fin W0 → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {hWbd : Wbd ≤ Wout} {base : Fin Wout → Nat} {hbase : ∀ j, base j < c.size} :
    ∀ (d : Nat) (hd : d ≤ W0),
      (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d hd).circuit.Extends
        cTot →
      c.Extends cTot
  | 0, _, hExt => hExt
  | d + 1, hd, hExt =>
      compileLRNLoop_init_extends d (by omega)
        (compileLRNStep_prev_extends _ (W0 - (d + 1)) (by omega) hExt)

/-- Generic `compileFunc (.lrn base step0 step1 bound)` wrapper around `g0StarB_compileLRNLoop_target`. -/
def g0StarB_compileFunc_lrn_target {k : Nat}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1))
    {c cTot : QCircuit} {ws : Fin (k + 1) → Nat}
    (inWires : ∀ i : Fin (k + 1), Fin (ws i) → Nat) (hin : ∀ i j, inWires i j < c.size)
    (K : Nat) (hK : K ≤ ws 0)
    (hExt : (compileFunc c (.lrn base step0 step1 bound) inWires hin).circuit.Extends cTot)
    {target : Nat → Nat → QForm} (hTQF : ∀ t j, IsQFree (target t j) = true)
    (hTSz : ∀ t j, qSize (target t j) ≤ 2)
    (Ninv PBase PStep BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hHiBot : ∀ m (hm : m < ws 0), K ≤ m → qIff (.fvar (b + inWires 0 ⟨m, hm⟩)) .bot ∈ Γ)
    (hTopK : ∀ (hPos : 0 < K),
      qIff (.fvar (b + inWires 0 ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hK⟩))
        .top ∈ Γ)
    (hBase : ∀ {rBase : CWireVec c (funcOutWidth base (fun i => ws i.succ))} {zW : Nat},
      rBase = compileFuncCore base c (fun i => inWires i.succ) (fun i => hin i.succ) →
      rBase.circuit.Extends cTot →
      qIff (.fvar (b + zW)) .bot ∈ Γ →
      ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
        GStarBounded 0 Γ'
          (targetSpec target 0
            (circuitBitVec b (padWireVec
              (Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws))
              rBase.wires zW)) j :: Δ')
          (polyCost PBase Γ' Δ'))
    (hS0 : ∀ (t' : Nat), t' + 1 ≤ K →
      ∀ {zW : Nat} {c' : QCircuit} {curW : Fin (ws 0) → Nat}
        {prevW : Fin (Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws)) → Nat}
        {hiw : ∀ i j, consWires curW (consWires prevW (fun i => inWires i.succ)) i j < c'.size},
        qIff (.fvar (b + zW)) .bot ∈ Γ →
        curW = shiftRightWires (K - (t' + 1)) (inWires 0) zW →
        (compileFuncCore step0 c'
          (consWires curW (consWires prevW (fun i => inWires i.succ))) hiw).circuit.Extends cTot →
        ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
          (∀ i < Ninv, targetSpec target t' (circuitBitVec b prevW) i ∈ Γ') →
          GStarBounded 0 Γ'
            (targetSpec target (t' + 1)
              (circuitBitVec b (compileFuncCore step0 c'
                (consWires curW (consWires prevW (fun i => inWires i.succ))) hiw).wires) j :: Δ')
            (polyCost PStep Γ' Δ'))
    (hS1 : ∀ (t' : Nat), t' + 1 ≤ K →
      ∀ {zW : Nat} {c' : QCircuit} {curW : Fin (ws 0) → Nat}
        {prevW : Fin (Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws)) → Nat}
        {hiw : ∀ i j, consWires curW (consWires prevW (fun i => inWires i.succ)) i j < c'.size},
        qIff (.fvar (b + zW)) .bot ∈ Γ →
        curW = shiftRightWires (K - (t' + 1)) (inWires 0) zW →
        (compileFuncCore step1 c'
          (consWires curW (consWires prevW (fun i => inWires i.succ))) hiw).circuit.Extends cTot →
        ∀ j < Ninv, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
          (∀ i < Ninv, targetSpec target t' (circuitBitVec b prevW) i ∈ Γ') →
          GStarBounded 0 Γ'
            (targetSpec target (t' + 1)
              (circuitBitVec b (compileFuncCore step1 c'
                (consWires curW (consWires prevW (fun i => inWires i.succ))) hiw).wires) j :: Δ')
            (polyCost PStep Γ' Δ'))
    (hLe : ∀ (t' : Nat), t' + 1 ≤ K →
      ∀ {zW : Nat} {c' : QCircuit} {curW : Fin (ws 0) → Nat}
        {hiw : ∀ i j, consWires curW (fun i => inWires i.succ) i j < c'.size}
        {rawW : Fin (Nat.max
          (funcOutWidth step0 (consBounds (ws 0)
            (consBounds (Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws))
              (fun r => ws r.succ))))
          (funcOutWidth step1 (consBounds (ws 0)
            (consBounds (Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws))
              (fun r => ws r.succ))))) → Nat}
        (WbdEq : funcOutWidth bound (consBounds (ws 0) (fun i => ws i.succ)) =
          funcOutWidth bound ws)
        (hrawB : ∀ j, rawW j <
          (compileFuncCore bound c' (consWires curW (fun i => inWires i.succ)) hiw).circuit.size)
        (hbdB : ∀ j : Fin (funcOutWidth bound ws),
          (compileFuncCore bound c' (consWires curW (fun i => inWires i.succ)) hiw).wires
            ⟨j.val, by rw [WbdEq]; exact j.isLt⟩ <
          (compileFuncCore bound c' (consWires curW (fun i => inWires i.succ)) hiw).circuit.size),
        qIff (.fvar (b + zW)) .bot ∈ Γ →
        curW = shiftRightWires (K - (t' + 1)) (inWires 0) zW →
        (addBvLeFlex
          (compileFuncCore bound c' (consWires curW (fun i => inWires i.succ)) hiw).circuit
          rawW
          (fun j => (compileFuncCore bound c' (consWires curW (fun i => inWires i.succ)) hiw).wires
            ⟨j.val, by rw [WbdEq]; exact j.isLt⟩)
          hrawB hbdB).circuit.Extends cTot →
        ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
          (∀ j < Ninv, targetSpec target (t' + 1) (circuitBitVec b rawW) j ∈ Γ') →
          GStarBounded 0 Γ'
            (.fvar (b + (addBvLeFlex
              (compileFuncCore bound c' (consWires curW (fun i => inWires i.succ)) hiw).circuit
              rawW
              (fun j => (compileFuncCore bound c'
                (consWires curW (fun i => inWires i.succ)) hiw).wires
                ⟨j.val, by rw [WbdEq]; exact j.isLt⟩)
              hrawB hbdB).wire) :: Δ')
            (polyCost PStep Γ' Δ'))
    (dCont : GStarBounded 0
      (accumList (targetSpec target K
        (circuitBitVec b (compileFunc c (.lrn base step0 step1 bound) inWires hin).wires))
        Ninv ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost
        ((K + 1) * ((ws 0 +
          Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws) +
          Nat.max
            (funcOutWidth step0 (consBounds (ws 0)
              (consBounds (Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws))
                (fun r => ws r.succ))))
            (funcOutWidth step1 (consBounds (ws 0)
              (consBounds (Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws))
                (fun r => ws r.succ)))) +
          funcOutWidth bound ws + Ninv + 4) *
          (ws 0 +
            Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws) +
            Nat.max
              (funcOutWidth step0 (consBounds (ws 0)
                (consBounds
                  (Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws))
                  (fun r => ws r.succ))))
              (funcOutWidth step1 (consBounds (ws 0)
                (consBounds
                  (Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws))
                  (fun r => ws r.succ)))) +
            funcOutWidth bound ws + Ninv + 4) *
          (PBase + 4 * PStep + 120000))) Γ Δ) := by
  have hWsEq : consBounds (ws 0) (fun i => ws i.succ) = ws := by
    funext i; cases i using Fin.cases <;> rfl
  have WbdEq : funcOutWidth bound (consBounds (ws 0) (fun i => ws i.succ)) = funcOutWidth bound ws := by
    rw [hWsEq]
  let W0 := ws 0
  let Wb := funcOutWidth base (fun i => ws i.succ)
  let Wbd := funcOutWidth bound ws
  let Wout := Nat.max Wb Wbd
  let rBase := compileFuncCore base c (fun i => inWires i.succ) (fun i => hin i.succ)
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rBase.ext)
  let rZ := addConstFalse rBase.circuit
  let h2 := rBase.circuit.size_le_of_extends (rBase.circuit.extends_of_logicExtends rZ.ext)
  let eZ := c.logicExtends_trans rBase.ext rZ.ext
  let basePad := padWireVec Wout rBase.wires rZ.wire
  let hBasePad : ∀ j, basePad j < rZ.circuit.size :=
    padWireVec_lt Wout (fun j => Nat.lt_of_lt_of_le (rBase.lt j) h2) rZ.lt
  let hxZ : ∀ j, inWires 0 j < rZ.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (hin 0 j) (Nat.le_trans h1 h2)
  let step0Fn := fun (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat)
      (he : rZ.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
      (hp : ∀ j, prevW j < c'.size) =>
    let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZ he))
    compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => inWires i.succ)))
      (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz)))
  let step1Fn := fun (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat)
      (he : rZ.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
      (hp : ∀ j, prevW j < c'.size) =>
    let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZ he))
    compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => inWires i.succ)))
      (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz)))
  let boundFn := fun (c' : QCircuit) (curW : Fin W0 → Nat)
      (he : rZ.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
    let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZ he))
    let rB := compileFuncCore bound c' (consWires curW (fun i => inWires i.succ))
      (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))
    (⟨rB.circuit, fun j => rB.wires ⟨j.val, by rw [WbdEq]; exact j.isLt⟩,
      rB.ext, fun j => rB.lt _⟩ : CWireVec c' Wbd)
  let rEnd := compileLRNLoop rZ.circuit (inWires 0) rZ.wire hxZ rZ.lt
    step0Fn step1Fn boundFn (Nat.le_max_right Wb Wbd) basePad hBasePad W0 (Nat.le_refl W0)
  have eEnd : rEnd.circuit.Extends cTot := hExt
  have eZC : rZ.circuit.Extends cTot := compileLRNLoop_init_extends W0 (Nat.le_refl W0) eEnd
  have eBaseC : rBase.circuit.Extends cTot :=
    rBase.circuit.extends_trans (rBase.circuit.extends_of_logicExtends rZ.ext) eZC
  have hZMem : qIff (.fvar (b + rZ.wire)) .bot ∈ Γ := mem_addConstFalse eZC hDef
  exact g0StarB_compileLRNLoop_target (Nat.le_max_right Wb Wbd) K hK eEnd hTQF hTSz
    Ninv PBase PStep BCont hDef hZMem hHiBot hTopK
    (fun j hj {Γ' Δ'} hSub => hBase rfl eBaseC hZMem j hj hSub)
    (fun t' ht' {c' curW prevW} he hc hp hcur heS0 j hj {Γ' Δ'} hSub hP =>
      hS0 t' ht' hZMem hcur heS0 j hj hSub hP)
    (fun t' ht' {c' curW prevW} he hc hp hcur heS1 j hj {Γ' Δ'} hSub hP =>
      hS1 t' ht' hZMem hcur heS1 j hj hSub hP)
    (fun t' ht' {c' curW rawW} he hc hrawB hbdB hcur heLe {Γ' Δ'} hSub hRaw =>
      hLe t' ht' WbdEq hrawB hbdB hZMem hcur heLe hSub hRaw)
    dCont

/-- Target bit specification `if j < t then ⊤ else ⊥` for `onesWord t = 2^t - 1`. -/
def onesWordTarget (t j : Nat) : QForm :=
  if j < t then .top else .bot

/-- `onesWordTarget t j` is quantifier-free. -/
theorem isQFree_onesWordTarget (t j : Nat) : IsQFree (onesWordTarget t j) = true := by
  dsimp only [onesWordTarget]
  split <;> rfl

/-- `onesWordTarget t j` has `qSize ≤ 2`. -/
theorem qSize_onesWordTarget_le (t j : Nat) : qSize (onesWordTarget t j) ≤ 2 := by
  dsimp only [onesWordTarget]
  split <;> decide

/-- Active `.s1` step helper for `onesLenFunc` (`step0` and `step1` are identical). -/
private def g0StarB_onesLen_s1_step {W0 : Nat} {c' cTot : QCircuit}
    {prevW : Fin (W0 + 1) → Nat} (_hp : ∀ j, prevW j < c'.size)
    (hExt : (addConstTrue c').circuit.Extends cTot)
    (t' j : Nat) (hj : j < W0 + 2) {b : Nat} {Γ' Δ' : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ')
    (hPrev : ∀ i < W0 + 2, targetSpec onesWordTarget t' (circuitBitVec b prevW) i ∈ Γ') :
    GStarBounded 0 Γ'
      (targetSpec onesWordTarget (t' + 1)
        (circuitBitVec b (Fin.cases (addConstTrue c').wire prevW)) j :: Δ')
      (polyCost 5000 Γ' Δ') := by
  cases j with
  | zero =>
      have hT : qIff (.fvar (b + (addConstTrue c').wire)) .top ∈ Γ' :=
        mem_addConstTrue hExt hDef
      have hGoalEq : targetSpec onesWordTarget (t' + 1)
          (circuitBitVec b (Fin.cases (addConstTrue c').wire prevW)) 0 =
          qIff (.fvar (b + (addConstTrue c').wire)) .top := rfl
      rw [hGoalEq]
      exact g0StarB_mem_qFree rfl (by simp only [qIff, qSize]; decide) hT
  | succ i =>
      have hi1 : i < W0 + 1 := by omega
      have hi2 : i < W0 + 2 := by omega
      have hGoalEq : targetSpec onesWordTarget (t' + 1)
          (circuitBitVec b (Fin.cases (addConstTrue c').wire prevW)) (i + 1) =
          targetSpec onesWordTarget t' (circuitBitVec b prevW) i := by
        dsimp only [targetSpec, onesWordTarget, bitAt, circuitBitVec]
        have hi1S : i + 1 < W0 + 1 + 1 := Nat.succ_lt_succ hi1
        have hFinEq : (⟨i + 1, hi1S⟩ : Fin (W0 + 1 + 1)) = Fin.succ ⟨i, hi1⟩ := rfl
        have hLtEq : (i + 1 < t' + 1) ↔ (i < t') := Nat.succ_lt_succ_iff
        simp only [hi1S, hi1, ↓reduceDIte, hFinEq, Fin.cases_succ, hLtEq]
      rw [hGoalEq]
      exact g0StarB_mem_qFree
        (isQFree_targetSpec isQFree_onesWordTarget t' (bitVecAtom_circuitBitVec b prevW) i)
        (qSize_targetSpec_le qSize_onesWordTarget_le t' (bitVecAtom_circuitBitVec b prevW) i)
        (hPrev i hi2)

/-- Left-zero identity `Nat.max 0 a = a` directly on `Nat.max`. -/
theorem nat_zero_max (a : Nat) : Nat.max 0 a = a := by
  simp only [Nat.max_def, Nat.zero_le, ↓reduceIte]

/-- Idempotence `Nat.max a a = a` directly on `Nat.max`. -/
theorem nat_max_self (a : Nat) : Nat.max a a = a := by
  simp only [Nat.max_def, Nat.le_refl, ↓reduceIte]

/-- Abstract 4-power monomial identity `s * ((c1 * s * (c1 * s)) * (s * c2)) = (s*s*s*s) * (c1*c1*c2)`. -/
private theorem mul_pow4_reassoc (s c1 c2 : Nat) :
    s * ((c1 * s * (c1 * s)) * (s * c2)) = (s * s * s * s) * (c1 * c1 * c2) := by
  rw [Nat.mul_mul_mul_comm c1 s c1 s,
    Nat.mul_comm (c1 * c1) (s * s),
    Nat.mul_assoc (s * s) (c1 * c1) (s * c2),
    ← Nat.mul_assoc (c1 * c1) s c2,
    Nat.mul_comm (c1 * c1) s,
    Nat.mul_assoc s (c1 * c1) c2,
    ← Nat.mul_assoc (s * s) s (c1 * c1 * c2),
    ← Nat.mul_assoc s (s * s * s) (c1 * c1 * c2)]
  have hS4 : s * (s * s * s) = s * s * s * s := by simp only [Nat.mul_assoc]
  rw [hS4]

/-- Pure `Nat` polynomial envelope for `g0StarB_onesLen_fixedL`. -/
private theorem onesLen_fixedL_arith (W0 L : Nat) (hL : L ≤ W0) :
    (L + 1) * ((W0 + (W0 + 1) + (W0 + 2) + (W0 + 1) + (W0 + 2) + 4) *
      (W0 + (W0 + 1) + (W0 + 2) + (W0 + 1) + (W0 + 2) + 4) *
      (5000 + 4 * ((W0 + 3) * 10500) + 120000)) ≤
    (W0 + 4) * (W0 + 4) * (W0 + 4) * (W0 + 4) * 5000000 := by
  let S := W0 + 4
  have hS1 : 1 ≤ S := by omega
  have hL1 : L + 1 ≤ S := by omega
  have hM : W0 + (W0 + 1) + (W0 + 2) + (W0 + 1) + (W0 + 2) + 4 ≤ 5 * S := by
    dsimp only [S]; omega
  have hP : 5000 + 4 * ((W0 + 3) * 10500) + 120000 ≤ S * 180000 := by
    have ha : 4 * ((W0 + 3) * 10500) ≤ S * 42000 := by
      have h0 : W0 + 3 ≤ S := by omega
      have hm := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right 10500 h0)
      have hEq : 4 * (S * 10500) = S * (4 * 10500) := by
        rw [← Nat.mul_assoc 4 S, Nat.mul_comm 4 S, Nat.mul_assoc S 4]
      rw [hEq] at hm
      exact hm
    have hb : 5000 + 120000 ≤ S * 130000 := by
      have hm := Nat.mul_le_mul_right 130000 hS1
      rw [Nat.one_mul] at hm
      exact Nat.le_trans (by decide : 5000 + 120000 ≤ 130000) hm
    have hRe : ∀ c1 x c2 : Nat, c1 + x + c2 = x + (c1 + c2) := by intro c1 x c2; omega
    rw [hRe 5000 (4 * ((W0 + 3) * 10500)) 120000]
    have hs := Nat.add_le_add ha hb
    rw [← Nat.mul_add S] at hs
    exact Nat.le_trans hs (Nat.mul_le_mul_left S (by decide))
  have hProd := Nat.mul_le_mul hL1 (Nat.mul_le_mul (Nat.mul_le_mul hM hM) hP)
  rw [mul_pow4_reassoc S 5 180000] at hProd
  exact Nat.le_trans hProd (Nat.mul_le_mul_left _ (by decide))

/-- Fixed-length `G_0^*` evaluator for `onesLenFunc`: under fixed highest-bit length `L ≤ ws 0` of
`inWires 0`, derives `targetSpec onesWordTarget L outV j` for all `j < ws 0 + 2` in pure `G_0^*`. -/
def g0StarB_onesLen_fixedL {c cTot : QCircuit} {ws : Fin 1 → Nat}
    (inWires : ∀ i : Fin 1, Fin (ws i) → Nat) (hin : ∀ i j, inWires i j < c.size)
    (L : Nat) (hL : L ≤ ws 0)
    (hExt : (compileFunc c (onesLenFunc (b := false)) inWires hin).circuit.Extends cTot)
    (BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hHiBot : ∀ m (hm : m < ws 0), L ≤ m → qIff (.fvar (b + inWires 0 ⟨m, hm⟩)) .bot ∈ Γ)
    (hTopL : ∀ (hPos : 0 < L),
      qIff (.fvar (b + inWires 0 ⟨L - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hL⟩))
        .top ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (targetSpec onesWordTarget L
        (circuitBitVec b (compileFunc c (onesLenFunc (b := false)) inWires hin).wires))
        (ws 0 + 2) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost
        ((ws 0 + 4) * (ws 0 + 4) * (ws 0 + 4) * (ws 0 + 4) * 5000000) Γ Δ) := by
  let W0 := ws 0
  let PStep := (W0 + 3) * 10500
  have hPStep5 : 5000 ≤ PStep := by
    have hm := Nat.mul_le_mul_right 10500 (by omega : 1 ≤ W0 + 3)
    rw [Nat.one_mul] at hm
    exact Nat.le_trans (by decide : 5000 ≤ 10500) hm
  let dLoop := g0StarB_compileFunc_lrn_target (.zero 0)
    (.comp .s1 (fun _ => .proj 1)) (.comp .s1 (fun _ => .proj 1)) .s1
    inWires hin L hL hExt isQFree_onesWordTarget qSize_onesWordTarget_le
    (W0 + 2) 5000 PStep BCont hDef hHiBot hTopL
    (fun {rBase zW} hrBase _ hZ j _ {Γ' Δ'} hSub => by
      subst hrBase
      dsimp only [funcOutWidth, compileFuncCore, W0] at *
      if hjOut : j < ws 0 + 1 then
        have hGoal : targetSpec onesWordTarget 0
            (circuitBitVec b (padWireVec (Nat.max 0 (ws 0 + 1)) Fin.elim0 zW)) j =
            qIff (.fvar (b + zW)) .bot := by
          dsimp only [targetSpec, onesWordTarget, bitAt, circuitBitVec, padWireVec]
          have hjMax : j < Nat.max 0 (ws 0 + 1) := by rw [nat_zero_max]; exact hjOut
          simp only [hjMax, Nat.not_lt_zero, ↓reduceDIte, ↓reduceIte]
        rw [hGoal]
        exact g0StarB_mem_qFree rfl (by simp only [qIff, qSize]; decide) (hSub _ hZ)
      else
        have hGoal : targetSpec onesWordTarget 0
            (circuitBitVec b (padWireVec (Nat.max 0 (ws 0 + 1)) Fin.elim0 zW)) j =
            qIff .bot .bot := by
          dsimp only [targetSpec, onesWordTarget, bitAt, circuitBitVec]
          have hjNot : ¬(j < Nat.max 0 (ws 0 + 1)) := by rw [nat_zero_max]; exact hjOut
          simp only [hjNot, Nat.not_lt_zero, ↓reduceDIte, ↓reduceIte]
        rw [hGoal]
        exact (g0StarB_qIff_refl .bot rfl (by decide)).mono
          (polyCost_mono (by decide) Γ' Δ'))
    (fun t' _ {zW c' curW prevW hiw} _ _ heS0 j hj {Γ' Δ'} hSub hP =>
      (g0StarB_onesLen_s1_step
        (prevW := fun r => prevW ⟨r.val, by dsimp only [funcOutWidth]; rw [nat_zero_max]; exact r.isLt⟩)
        (fun r => hiw 1 ⟨r.val, by
          dsimp only [consBounds, funcOutWidth]
          change r.val < Fin.cases (ws 0) _ (Fin.succ 0)
          rw [Fin.cases_succ]
          dsimp only [consBounds]
          rw [Fin.cases_zero, nat_zero_max]
          exact r.isLt⟩)
        heS0 t' j hj (fun φ hφ => hSub φ (hDef φ hφ))
        (fun i hi => by
          have hEqV : circuitBitVec b (fun r : Fin (ws 0 + 1) =>
              prevW ⟨r.val, by dsimp only [funcOutWidth]; rw [nat_zero_max]; exact r.isLt⟩) =
              circuitBitVec b prevW := by
            funext r
            rfl
          rw [hEqV]; exact hP i hi)).mono (polyCost_mono hPStep5 Γ' Δ'))
    (fun t' _ {zW c' curW prevW hiw} _ _ heS1 j hj {Γ' Δ'} hSub hP =>
      (g0StarB_onesLen_s1_step
        (prevW := fun r => prevW ⟨r.val, by dsimp only [funcOutWidth]; rw [nat_zero_max]; exact r.isLt⟩)
        (fun r => hiw 1 ⟨r.val, by
          dsimp only [consBounds, funcOutWidth]
          change r.val < Fin.cases (ws 0) _ (Fin.succ 0)
          rw [Fin.cases_succ]
          dsimp only [consBounds]
          rw [Fin.cases_zero, nat_zero_max]
          exact r.isLt⟩)
        heS1 t' j hj (fun φ hφ => hSub φ (hDef φ hφ))
        (fun i hi => by
          have hEqV : circuitBitVec b (fun r : Fin (ws 0 + 1) =>
              prevW ⟨r.val, by dsimp only [funcOutWidth]; rw [nat_zero_max]; exact r.isLt⟩) =
              circuitBitVec b prevW := by
            funext r
            rfl
          rw [hEqV]; exact hP i hi)).mono (polyCost_mono hPStep5 Γ' Δ'))
    (fun t' ht'L {zW c' curW hiw rawW} WbdEq hrawB hbdB _ hcur heLe {Γ' Δ'} hSub hRaw => by
      let rBdC := compileFuncCore .s1 c' (consWires curW (fun i => inWires i.succ)) hiw
      let bdW : Fin (ws 0 + 1) → Nat := fun j => rBdC.wires ⟨j.val, by rw [WbdEq]; exact j.isLt⟩
      let ch := leChain_addBvLeFlex rawW bdW hrawB hbdB heLe b Γ'
        (fun φ hφ => hSub φ (hDef φ hφ))
      have hPosL : 0 < L := by omega
      have ht'W0 : t' < ws 0 := by omega
      have hTopCur : qIff (.fvar (b + curW ⟨t', ht'W0⟩)) .top ∈ Γ' :=
        hSub _ (shiftRightWires_top_at ht'W0 hPosL hL (by omega) hcur (hTopL hPosL))
      have hStepW : funcOutWidth (.comp .s1 (fun _ => .proj 1))
          (consBounds (ws 0)
            (consBounds (Nat.max (funcOutWidth (.zero 0) (fun i => ws i.succ)) (funcOutWidth .s1 ws))
              (fun r => ws r.succ))) = ws 0 + 2 := by
        dsimp only [funcOutWidth]
        change Fin.cases (ws 0) _ (Fin.succ 0) + 1 = ws 0 + 2
        rw [Fin.cases_succ]
        dsimp only [consBounds]
        rw [Fin.cases_zero, nat_zero_max]
      have ht1N : t' + 1 < Nat.max
          (Nat.max
            (funcOutWidth (.comp .s1 (fun _ => .proj 1))
              (consBounds (ws 0)
                (consBounds
                  (Nat.max (funcOutWidth (.zero 0) (fun i => ws i.succ)) (funcOutWidth .s1 ws))
                  (fun r => ws r.succ))))
            (funcOutWidth (.comp .s1 (fun _ => .proj 1))
              (consBounds (ws 0)
                (consBounds
                  (Nat.max (funcOutWidth (.zero 0) (fun i => ws i.succ)) (funcOutWidth .s1 ws))
                  (fun r => ws r.succ)))))
          (ws 0 + 1) := by
        rw [hStepW, nat_max_self]
        have : Nat.max (ws 0 + 2) (ws 0 + 1) = ws 0 + 2 := by
          simp only [Nat.max_def]; split <;> omega
        rw [this]; omega
      have hTopBd : qIff (bitAt (circuitBitVec b bdW) (t' + 1)) .top ∈ Γ' := by
        have ht1 : t' + 1 < ws 0 + 1 := Nat.succ_lt_succ ht'W0
        dsimp only [bitAt, circuitBitVec, bdW, rBdC, compileFuncCore]
        simp only [ht1, ↓reduceDIte]
        have hFin : (⟨t' + 1, ht1⟩ : Fin (ws 0 + 1)) =
            Fin.succ ⟨t', ht'W0⟩ := rfl
        change qIff (.fvar (b + Fin.cases (addConstTrue c').wire curW ⟨t' + 1, ht1⟩)) .top ∈ Γ'
        rw [hFin, Fin.cases_succ]
        exact hTopCur
      let dLe := g0StarB_le_of_bitTop_and_tailBot
        (bitVecAtom_circuitBitVec b rawW) (bitVecAtom_circuitBitVec b bdW) ch
        (t' + 1) ht1N hTopBd
        (fun k hkt1 hkN => by
          have hkNinv : k < W0 + 2 := by
            rw [hStepW, nat_max_self] at hkN
            have : Nat.max (ws 0 + 2) (ws 0 + 1) = ws 0 + 2 := by
              simp only [Nat.max_def]; split <;> omega
            rw [this] at hkN
            exact hkN
          have hSpec := hRaw k hkNinv
          have hNotLt : ¬(k < t' + 1) := by omega
          simpa only [targetSpec, onesWordTarget, hNotLt, ↓reduceIte] using hSpec)
        (Δ := Δ')
      refine dLe.mono (polyCost_mono ?_ Γ' Δ')
      have hNLe : Nat.max
          (Nat.max
            (funcOutWidth (.comp .s1 (fun _ => .proj 1))
              (consBounds (ws 0)
                (consBounds
                  (Nat.max (funcOutWidth (.zero 0) (fun i => ws i.succ)) (funcOutWidth .s1 ws))
                  (fun r => ws r.succ))))
            (funcOutWidth (.comp .s1 (fun _ => .proj 1))
              (consBounds (ws 0)
                (consBounds
                  (Nat.max (funcOutWidth (.zero 0) (fun i => ws i.succ)) (funcOutWidth .s1 ws))
                  (fun r => ws r.succ)))))
          (ws 0 + 1) + 1 ≤ W0 + 3 := by
        rw [hStepW, nat_max_self]
        have : Nat.max (ws 0 + 2) (ws 0 + 1) = ws 0 + 2 := by
          simp only [Nat.max_def]; split <;> omega
        rw [this]
      exact Nat.mul_le_mul hNLe (by decide : 9000 + 1500 ≤ 10500))
    dCont
  refine dLoop.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  have hStepW : funcOutWidth (.comp .s1 (fun _ => .proj 1))
      (consBounds (ws 0)
        (consBounds (Nat.max (funcOutWidth (.zero 0) (fun i => ws i.succ)) (funcOutWidth .s1 ws))
          (fun r => ws r.succ))) = ws 0 + 2 := by
    dsimp only [funcOutWidth]
    change Fin.cases (ws 0) _ (Fin.succ 0) + 1 = ws 0 + 2
    rw [Fin.cases_succ]
    dsimp only [consBounds]
    rw [Fin.cases_zero, nat_zero_max]
  rw [hStepW, nat_max_self]
  dsimp only [funcOutWidth, W0] at *
  rw [nat_zero_max (ws 0 + 1)]
  exact onesLen_fixedL_arith (ws 0) L hL

/-- Target bit specification `bitAt y (j + t)` for right-shift `y / 2^t`. -/
def shrWordTarget {Wy : Nat} (y : BitVecQ Wy) (t j : Nat) : QForm :=
  bitAt y (j + t)

/-- `shrWordTarget y t j` is quantifier-free for atomic `y`. -/
theorem isQFree_shrWordTarget {Wy : Nat} {y : BitVecQ Wy} (hy : BitVecAtom y) (t j : Nat) :
    IsQFree (shrWordTarget y t j) = true :=
  isQFree_bitAt hy (j + t)

/-- `shrWordTarget y t j` has `qSize ≤ 2` for atomic `y`. -/
theorem qSize_shrWordTarget_le {Wy : Nat} {y : BitVecQ Wy} (hy : BitVecAtom y) (t j : Nat) :
    qSize (shrWordTarget y t j) ≤ 2 :=
  Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy (j + t))) (by decide)

/-- Active `.half` step helper for `shrPV1` (`step0` and `step1` are identical). -/
private def g0StarB_shrPV1_half_step {W0 W1 : Nat} {c' cTot : QCircuit}
    {prevW : Fin (Nat.max W1 W1) → Nat}
    (yW : Fin W1 → Nat)
    (hExt : (addConstFalse c').circuit.Extends cTot)
    (t' j : Nat) (hj : j < W1 + W0 + 2) {b : Nat} {Γ' Δ' : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ')
    (hPrev : ∀ i < W1 + W0 + 2,
      targetSpec (shrWordTarget (circuitBitVec b yW)) t' (circuitBitVec b prevW) i ∈ Γ') :
    GStarBounded 0 Γ'
      (targetSpec (shrWordTarget (circuitBitVec b yW)) (t' + 1)
        (circuitBitVec b (shiftRightWires 1 prevW (addConstFalse c').wire)) j :: Δ')
      (polyCost 5000 Γ' Δ') := by
  have hWout : Nat.max W1 W1 = W1 := nat_max_self W1
  if hj1 : j + 1 < Nat.max W1 W1 then
    have hjOut : j < Nat.max W1 W1 := by omega
    have hj1N : j + 1 < W1 + W0 + 2 := by omega
    have hGoalEq : targetSpec (shrWordTarget (circuitBitVec b yW)) (t' + 1)
        (circuitBitVec b (shiftRightWires 1 prevW (addConstFalse c').wire)) j =
        targetSpec (shrWordTarget (circuitBitVec b yW)) t' (circuitBitVec b prevW) (j + 1) := by
      dsimp only [targetSpec, shrWordTarget, bitAt, circuitBitVec, shiftRightWires]
      have hAdd : (j + 1) + t' = j + (t' + 1) := by omega
      simp only [hjOut, hj1, ↓reduceDIte, hAdd]
    rw [hGoalEq]
    exact g0StarB_mem_qFree
      (isQFree_targetSpec (isQFree_shrWordTarget (bitVecAtom_circuitBitVec b yW)) t'
        (bitVecAtom_circuitBitVec b prevW) (j + 1))
      (qSize_targetSpec_le (qSize_shrWordTarget_le (bitVecAtom_circuitBitVec b yW)) t'
        (bitVecAtom_circuitBitVec b prevW) (j + 1))
      (hPrev (j + 1) hj1N)
  else
    have hNotY : ¬(j + (t' + 1) < W1) := by omega
    if hjOut : j < Nat.max W1 W1 then
      have hZ0 : qIff (.fvar (b + (addConstFalse c').wire)) .bot ∈ Γ' :=
        mem_addConstFalse hExt hDef
      have hGoalEq : targetSpec (shrWordTarget (circuitBitVec b yW)) (t' + 1)
          (circuitBitVec b (shiftRightWires 1 prevW (addConstFalse c').wire)) j =
          qIff (.fvar (b + (addConstFalse c').wire)) .bot := by
        dsimp only [targetSpec, shrWordTarget, bitAt, circuitBitVec, shiftRightWires]
        simp only [hjOut, hj1, hNotY, ↓reduceDIte]
      rw [hGoalEq]
      exact g0StarB_mem_qFree rfl (by simp only [qIff, qSize]; decide) hZ0
    else
      have hGoalEq : targetSpec (shrWordTarget (circuitBitVec b yW)) (t' + 1)
          (circuitBitVec b (shiftRightWires 1 prevW (addConstFalse c').wire)) j =
          qIff .bot .bot := by
        dsimp only [targetSpec, shrWordTarget, bitAt, circuitBitVec]
        simp only [hjOut, hNotY, ↓reduceDIte]
      rw [hGoalEq]
      exact (g0StarB_qIff_refl .bot rfl (by decide)).mono
        (polyCost_mono (by decide) Γ' Δ')

/-- Pure `Nat` polynomial envelope for `g0StarB_shrPV1_fixedK`. -/
private theorem shrPV1_fixedK_arith (W0 W1 K : Nat) (hK : K ≤ W0) :
    (K + 1) * ((W0 + W1 + W1 + W1 + (W1 + W0 + 2) + 4) *
      (W0 + W1 + W1 + W1 + (W1 + W0 + 2) + 4) *
      (5000 + 4 * ((W1 + 2) * (9000 + 12000 * (W0 + 3) * (W0 + 3))) + 120000)) ≤
    (W0 + W1 + 4) * (W0 + W1 + 4) * (W0 + W1 + 4) *
      (W0 + W1 + 4) * (W0 + W1 + 4) * (W0 + W1 + 4) * 5000000 := by
  let S := W0 + W1 + 4
  have hS1 : 1 ≤ S := by omega
  have hK1 : K + 1 ≤ S := by omega
  have hM : W0 + W1 + W1 + W1 + (W1 + W0 + 2) + 4 ≤ 4 * S := by
    dsimp only [S]; omega
  have hInner : (W1 + 2) * (9000 + 12000 * (W0 + 3) * (W0 + 3)) ≤
      S * (S * S * 25000) := by
    have hW1 : W1 + 2 ≤ S := by omega
    have hW03 : W0 + 3 ≤ S := by omega
    have h9 : 9000 ≤ S * S * 10000 := by
      have hSS : 1 ≤ S * S := Nat.mul_pos hS1 hS1
      have hm := Nat.mul_le_mul_right 10000 hSS
      rw [Nat.one_mul] at hm
      exact Nat.le_trans (by decide : 9000 ≤ 10000) hm
    have h12 : 12000 * (W0 + 3) * (W0 + 3) ≤ S * S * 15000 := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 12000 ≤ 15000) hW03) hW03
      have hComm : 15000 * S * S = S * S * 15000 := by
        rw [Nat.mul_assoc 15000 S S, Nat.mul_comm 15000 (S * S)]
      rw [hComm] at hm
      exact hm
    have hs := Nat.add_le_add h9 h12
    rw [← Nat.mul_add (S * S)] at hs
    exact Nat.mul_le_mul hW1 hs
  have hP : 5000 + 4 * ((W1 + 2) * (9000 + 12000 * (W0 + 3) * (W0 + 3))) + 120000 ≤
      (S * S * S) * 250000 := by
    have ha : 4 * ((W1 + 2) * (9000 + 12000 * (W0 + 3) * (W0 + 3))) ≤
        (S * S * S) * 100000 := by
      have hm := Nat.mul_le_mul_left 4 hInner
      have hEq : 4 * (S * (S * S * 25000)) = (S * S * S) * (4 * 25000) := by
        rw [← Nat.mul_assoc S (S * S) 25000, ← Nat.mul_assoc S S S,
          ← Nat.mul_assoc 4 (S * S * S) 25000, Nat.mul_comm 4 (S * S * S),
          Nat.mul_assoc (S * S * S) 4 25000]
      rw [hEq] at hm
      exact hm
    have hb : 5000 + 120000 ≤ (S * S * S) * 150000 := by
      have hS3 : 1 ≤ S * S * S := Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1
      have hm := Nat.mul_le_mul_right 150000 hS3
      rw [Nat.one_mul] at hm
      exact Nat.le_trans (by decide : 5000 + 120000 ≤ 150000) hm
    have hRe : ∀ c1 x c2 : Nat, c1 + x + c2 = x + (c1 + c2) := by intro c1 x c2; omega
    rw [hRe 5000 (4 * ((W1 + 2) * (9000 + 12000 * (W0 + 3) * (W0 + 3)))) 120000]
    have hs := Nat.add_le_add ha hb
    rw [← Nat.mul_add (S * S * S)] at hs
    exact hs
  have hM2 : (4 * S) * (4 * S) = (S * S) * 16 := by
    rw [Nat.mul_mul_mul_comm 4 S 4 S, Nat.mul_comm (4 * 4) (S * S)]
  have hProd := Nat.mul_le_mul hK1 (Nat.mul_le_mul (Nat.mul_le_mul hM hM) hP)
  rw [hM2] at hProd
  have hAssoc : S * ((S * S * 16) * (S * S * S * 250000)) =
      (S * S * S * S * S * S) * (16 * 250000) := by
    rw [Nat.mul_comm (S * S) 16, Nat.mul_assoc 16 (S * S) (S * S * S * 250000),
      ← Nat.mul_assoc (S * S) (S * S * S) 250000,
      Nat.mul_comm 16 (_ * 250000),
      ← Nat.mul_assoc S _ 16, ← Nat.mul_assoc S _ 250000]
    have hS6 : S * (S * S * (S * S * S)) = S * S * S * S * S * S := by
      simp only [Nat.mul_assoc]
    rw [hS6, Nat.mul_assoc (S * S * S * S * S * S) 250000 16, Nat.mul_comm 250000 16]
  rw [hAssoc] at hProd
  exact Nat.le_trans hProd (Nat.mul_le_mul_left _ (by decide))

/-- Fixed-length `G_0^*` evaluator for `shrPV1`: under fixed highest-bit length `K ≤ ws 0` of
`inWires 0`, derives `targetSpec (shrWordTarget yV) K outV j` (`bitAt outV j ↔ bitAt yV (j + K)`)
for all `j < ws 1 + ws 0 + 2` in pure `G_0^*`. -/
def g0StarB_shrPV1_fixedK {c cTot : QCircuit} {ws : Fin 2 → Nat}
    (inWires : ∀ i : Fin 2, Fin (ws i) → Nat) (hin : ∀ i j, inWires i j < c.size)
    (K : Nat) (hK : K ≤ ws 0)
    (hExt : (compileFunc c (shrPV1 (b := false)) inWires hin).circuit.Extends cTot)
    (BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hHiBot : ∀ m (hm : m < ws 0), K ≤ m → qIff (.fvar (b + inWires 0 ⟨m, hm⟩)) .bot ∈ Γ)
    (hTopK : ∀ (hPos : 0 < K),
      qIff (.fvar (b + inWires 0 ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hK⟩))
        .top ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (targetSpec (shrWordTarget (circuitBitVec b (inWires 1))) K
        (circuitBitVec b (compileFunc c (shrPV1 (b := false)) inWires hin).wires))
        (ws 1 + ws 0 + 2) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost
        ((ws 0 + ws 1 + 4) * (ws 0 + ws 1 + 4) * (ws 0 + ws 1 + 4) *
          (ws 0 + ws 1 + 4) * (ws 0 + ws 1 + 4) * (ws 0 + ws 1 + 4) * 5000000) Γ Δ) := by
  let W0 := ws 0
  let W1 := ws 1
  let yV := circuitBitVec b (inWires 1)
  have hyA := bitVecAtom_circuitBitVec b (inWires 1)
  let PStep := (W1 + 2) * (9000 + 12000 * (W0 + 3) * (W0 + 3))
  have hPStep5 : 5000 ≤ PStep := by
    have h1 : 1 ≤ W1 + 2 := by omega
    have h2 : 9000 ≤ 9000 + 12000 * (W0 + 3) * (W0 + 3) := Nat.le_add_right _ _
    have hm := Nat.mul_le_mul h1 h2
    rw [Nat.one_mul] at hm
    exact Nat.le_trans (by decide : 5000 ≤ 9000) hm
  have hSucc0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  have hStepW : funcOutWidth (.comp .half (vec1 (.proj 1)))
      (consBounds (ws 0)
        (consBounds (Nat.max (funcOutWidth (.proj 0) (fun i => ws i.succ))
          (funcOutWidth (.proj 1) ws)) (fun r => ws r.succ))) = ws 1 := by
    dsimp only [funcOutWidth, vec1]
    change Fin.cases (ws 0) _ (Fin.succ 0) = ws 1
    rw [Fin.cases_succ]
    dsimp only [consBounds]
    rw [Fin.cases_zero, hSucc0, nat_max_self]
  let dLoop := g0StarB_compileFunc_lrn_target (.proj 0)
    (.comp .half (vec1 (.proj 1))) (.comp .half (vec1 (.proj 1))) (.proj 1)
    inWires hin K hK hExt (isQFree_shrWordTarget hyA) (qSize_shrWordTarget_le hyA)
    (W1 + W0 + 2) 5000 PStep BCont hDef hHiBot hTopK
    (fun {rBase zW} hrBase _ _ j _ {Γ' Δ'} _ => by
      subst hrBase
      dsimp only [funcOutWidth, compileFuncCore]
      change GStarBounded 0 Γ'
        (targetSpec (shrWordTarget yV) 0
          (circuitBitVec b (padWireVec (Nat.max (ws ((0 : Fin 1).succ)) (ws 1))
            (inWires ((0 : Fin 1).succ)) zW)) j :: Δ')
        (polyCost 5000 Γ' Δ')
      rw [hSucc0]
      if hj1 : j < ws 1 then
        have hjMax : j < Nat.max (ws 1) (ws 1) := by rw [nat_max_self]; exact hj1
        have hGoal : targetSpec (shrWordTarget yV) 0
            (circuitBitVec b (padWireVec (Nat.max (ws 1) (ws 1)) (inWires 1) zW)) j =
            qIff (bitAt yV j) (bitAt yV j) := by
          dsimp only [targetSpec, shrWordTarget, bitAt, circuitBitVec, padWireVec, yV]
          simp only [hjMax, hj1, ↓reduceDIte, Nat.add_zero]
        rw [hGoal]
        exact (g0StarB_qIff_refl (bitAt yV j) (isQFree_bitAt hyA j)
          (Nat.le_trans (Nat.le_of_eq (qSize_bitAt hyA j)) (by decide))).mono
          (polyCost_mono (by decide) Γ' Δ')
      else
        have hjNot : ¬(j < Nat.max (ws 1) (ws 1)) := by rw [nat_max_self]; exact hj1
        have hGoal : targetSpec (shrWordTarget yV) 0
            (circuitBitVec b (padWireVec (Nat.max (ws 1) (ws 1)) (inWires 1) zW)) j =
            qIff .bot .bot := by
          dsimp only [targetSpec, shrWordTarget, bitAt, circuitBitVec, yV]
          simp only [hjNot, hj1, ↓reduceDIte, Nat.add_zero]
        rw [hGoal]
        exact (g0StarB_qIff_refl .bot rfl (by decide)).mono
          (polyCost_mono (by decide) Γ' Δ'))
    (fun t' _ {zW c' curW prevW hiw} _ _ heS0 j hj {Γ' Δ'} hSub hP =>
      (g0StarB_shrPV1_half_step (prevW := prevW) (inWires 1) heS0 t' j hj
        (fun φ hφ => hSub φ (hDef φ hφ)) hP).mono (polyCost_mono hPStep5 Γ' Δ'))
    (fun t' _ {zW c' curW prevW hiw} _ _ heS1 j hj {Γ' Δ'} hSub hP =>
      (g0StarB_shrPV1_half_step (prevW := prevW) (inWires 1) heS1 t' j hj
        (fun φ hφ => hSub φ (hDef φ hφ)) hP).mono (polyCost_mono hPStep5 Γ' Δ'))
    (fun t' ht'K {zW c' curW hiw rawW} WbdEq hrawB hbdB _ _ heLe {Γ' Δ'} hSub hRaw => by
      let bdW : Fin W1 → Nat := fun j =>
        (compileFuncCore (.proj 1) c' (consWires curW (fun i => inWires i.succ)) hiw).wires
          ⟨j.val, by rw [WbdEq]; exact j.isLt⟩
      have hBdEq : circuitBitVec b bdW = yV := rfl
      let ch := leChain_addBvLeFlex rawW bdW hrawB hbdB heLe b Γ'
        (fun φ hφ => hSub φ (hDef φ hφ))
      have hNWidth : Nat.max
          (Nat.max
            (funcOutWidth (.comp .half (vec1 (.proj 1)))
              (consBounds (ws 0)
                (consBounds
                  (Nat.max (funcOutWidth (.proj 0) (fun i => ws i.succ))
                    (funcOutWidth (.proj 1) ws))
                  (fun r => ws r.succ))))
            (funcOutWidth (.comp .half (vec1 (.proj 1)))
              (consBounds (ws 0)
                (consBounds
                  (Nat.max (funcOutWidth (.proj 0) (fun i => ws i.succ))
                    (funcOutWidth (.proj 1) ws))
                  (fun r => ws r.succ)))))
          W1 = W1 := by
        rw [hStepW, nat_max_self]
        dsimp only [W1]
        exact nat_max_self _
      let dShr := g0StarB_shr_le_self
        (bitVecAtom_circuitBitVec b rawW) (bitVecAtom_circuitBitVec b bdW) ch
        (by rw [hNWidth]) (t' + 1)
        (fun k hkN => by
          rw [hNWidth] at hkN
          have hkNinv : k < W1 + W0 + 2 := by omega
          simpa only [targetSpec, shrWordTarget, hBdEq] using hRaw k hkNinv)
        (Δ := Δ')
      refine dShr.mono (polyCost_mono ?_ Γ' Δ')
      rw [hNWidth]
      have ht3 : t' + 1 + 2 ≤ W0 + 3 := by omega
      exact Nat.mul_le_mul_left (W1 + 2)
        (Nat.add_le_add_left
          (Nat.mul_le_mul (Nat.mul_le_mul_left 12000 ht3) ht3) 9000))
    dCont
  refine dLoop.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  rw [hStepW, nat_max_self]
  dsimp only [funcOutWidth, W0, W1] at *
  rw [hSucc0, nat_max_self]
  exact shrPV1_fixedK_arith (ws 0) (ws 1) K hK


/-- Derive `Γ ⊢ .top :: Δ` at `polyCost 2000 Γ Δ`. -/
def g0StarB_topR (Γ Δ : List QForm) : GStarBounded 0 Γ (.top :: Δ) (polyCost 2000 Γ Δ) :=
  ((g0StarBRule (k := 0) Fin.elim0 (fun j => Fin.elim0 j) [] .top Γ Δ (by decide)
    (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun j => Fin.elim0 j)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ⟨(fun _ h => nomatch h), Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono
    (polyCost_mono (by decide : 400 * 1 + 1000 ≤ 2000) Γ Δ)

end PNP.S12ToG1Star
