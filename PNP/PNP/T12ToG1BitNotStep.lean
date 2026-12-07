/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.T12ToG1BitNotEval

/-!
# Propositional `G_1^*` Compilation of `T12BasicAx` (`bitNotTop`, `bitNotStep`, & All 10 Schemas)

This module completes the propositional `G_1^*` compilation of all 10 open arithmetic axiom schemas
of `T12BasicAx` from `PNP.T12PLSCore` (Krajíček & Pudlák 1990; Krajíček 1995, Ch. 9):

1. **Section 1 — Top-Down All-Ones Dominance, Highest-Bit Transfer, & `y ≤ y + 1` in `G_0^*`:**
   - `g0StarB_onesLe_forces_top`: top-down `G_0^*` propagation showing `(2^L - 1) ≤ v` forces every
     low bit `v[k]` (`k < L`) to `.top` whenever high bits `v[j]` (`L ≤ j < N`) equal `.bot`.
   - `g0StarB_transfer_cBitSpec`: linear `G_0^*` transfer of highest-bit length `L` hypotheses across
     pointwise bit-vector equality `bvEqList`.
   - `g0StarB_bvSuccBit_extend` and `g0StarB_le_succSelf`: pure `G_0^*` proof of `y ≤ succ(y)`.
2. **Section 2 — Propositional `G_1^*` Compilation of `T12BasicAx.bitNotTop`:**
   - `g1StarB_t12_bitNotTop`: `(x ≤ c ∧ onesLen(c) ≤ ~c(x)) → x = 0` via pure `G_0^*` evaluation of
     `onesLenFunc` and `bitNotLenPV1` under `(Wc + 1)`-way highest-bit case analysis.
3. **Section 3 — Propositional `G_1^*` Compilation of `T12BasicAx.bitNotStep`:**
   - `g1StarB_t12_bitNotStep`: `(x ≤ c ∧ (succ(y) ≤ x ∧ a ≤ ~c(x))) → (y ≤ c ∧ succ(a) ≤ ~c(y))`
     via masked bitwise-complement order reversal (`g0StarB_leComplement`) and strict-order
     dichotomy (`g0StarB_succ_le_iff_not_le`).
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

/-! ## Section 1: Top-Down All-Ones Dominance, Highest-Bit Transfer, & `y ≤ y + 1` in `G_0^*` -/

/-- Truth-table step `[w₁, w₁ ↔ bvLeStep(u, v, w₀), u ↔ ⊤] ⊢ w₀` for `g0StarB_onesLe_forces_top`. -/
private theorem onesLe_down_top_valid :
    boolSeqValidAll (k := 4)
      [.var 0, BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 1) .top]
      [.var 3] = true := by
  decide

/-- Truth-table step `[w₁, w₁ ↔ bvLeStep(u, v, w₀), v ↔ ⊥] ⊢ w₀` for `g0StarB_onesLe_forces_top`. -/
private theorem onesLe_down_bot_valid :
    boolSeqValidAll (k := 4)
      [.var 0, BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 2) .bot]
      [.var 3] = true := by
  decide

/-- Truth-table conclusion `[w₁, w₁ ↔ bvLeStep(u, v, w₀), u ↔ ⊤] ⊢ (v ↔ ⊤)` at bit `k < L`. -/
private theorem onesLe_end_top_valid :
    boolSeqValidAll (k := 4)
      [.var 0, BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 1) .top]
      [BoolForm.iff (.var 2) .top] = true := by
  decide

/-- Lift a `LeChain` along a context inclusion `∀ a ∈ Γ₁, a ∈ Γ₂` at identical step cost. -/
def LeChain.lift {Γ₁ Γ₂ : List QForm} {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (ch : LeChain Γ₁ u v N PStep) (hSub : ∀ a ∈ Γ₁, a ∈ Γ₂) : LeChain Γ₂ u v N PStep where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base := fun Γ' Δ' h' => ch.base Γ' Δ' (fun a ha => h' a (hSub a ha))
  step := fun k hk Γ' Δ' h' => ch.step k hk Γ' Δ' (fun a ha => h' a (hSub a ha))

/-- Cut `qIff .bot .bot` off the head of `Γ` in `G_0^*` at additive cost `polyCost 1400 Γ Δ`. -/
private def g0StarB_cut_botIff {Γ Δ : List QForm} {B : Nat}
    (dB0 : GStarBounded 0 (qIff .bot .bot :: Γ) Δ B) :
    GStarBounded 0 Γ Δ (B + polyCost 1400 Γ Δ) :=
  ((gStarB_qIff_bot_bot (r := 0) Γ Δ).cutQFree (qIff .bot .bot) rfl dB0).mono (by
    have hs := seqSize_le_polyCost Γ Δ
    have h20 := polyCost_add_self (P₁ := 1) (P₂ := 20) Γ Δ
    have h1400 := polyCost_mono (by omega : 1 + 20 ≤ 1400) Γ Δ
    omega)

/-- Convert `GStarBounded r Γ Δ B` to `GStarBounded r Γ Δ (0 + B)`. -/
private def GStarBounded.toZeroAdd {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ B) : GStarBounded r Γ Δ (0 + B) :=
  d.mono (Nat.le_of_eq (Nat.zero_add B).symm)

/-- Convert `GStarBounded r Γ Δ (0 + B)` to `GStarBounded r Γ Δ B`. -/
private def GStarBounded.ofZeroAdd {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ (0 + B)) : GStarBounded r Γ Δ B :=
  d.mono (Nat.le_of_eq (Nat.zero_add B))

/-- Pure `Nat` budget bound for `g0StarB_onesLe_forces_top`. -/
private theorem onesLe_forces_top_arith (N k PStep : Nat) (hkN : k < N) :
    (((N - (k + 1) + 1) * (PStep + 1900 + 3 * 1 + 10) + (PStep + 1900) + 3 * 1 + 10) +
      (PStep + (400 * 1 + 1000) + 30 + 5) + 1 + 5) + 7 + 2 ≤
    (N + 1) * (PStep + 2000) + 2 * PStep + 5000 := by
  have h1 : (N - (k + 1) + 1) * (PStep + 1900 + 3 * 1 + 10) ≤ (N + 1) * (PStep + 2000) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : ((PStep + 1900) + 3 * 1 + 10) + (PStep + (400 * 1 + 1000) + 30 + 5) + 1 + 5 + 7 + 2 ≤
      2 * PStep + 5000 := by omega
  have hL : ∀ a b c d e f g h i : Nat,
      (((a + b + c + d) + e + f + g) + h + i) = a + ((b + c + d) + e + f + g + h + i) := by
    intros; omega
  rw [hL, Nat.add_assoc ((N + 1) * (PStep + 2000))]
  exact Nat.add_le_add h1 h2

/-- Derive `Γ ⊢ Q :: Δ` at `polyCost (QSz + 5) Γ Δ` from `Q ∈ Γ` and `qSize Q ≤ QSz`. -/
private def g0StarB_ax_dropR {Γ Δ : List QForm} (Q : QForm) (QSz : Nat)
    (hMem : Q ∈ Γ) (hSz : qSize Q ≤ QSz) :
    GStarBounded 0 Γ (Q :: Δ) (polyCost (QSz + 5) Γ Δ) :=
  (GStarBounded.ax Q hMem List.mem_cons_self).mono (by
    have hs := seqSize_le_polyCost Γ (Q :: Δ)
    have hE := polyCost_ext (P₁ := 1) (P₂ := QSz + 5) (K := 1) (Q := QSz) Γ Δ [] [Q]
      (by simp) (by simp only [qListSize]; omega) (by omega) (by omega)
    simp only [List.nil_append, List.cons_append] at hE
    exact Nat.le_trans hs (Nat.le_trans hE
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))

/-- Top-down `G_0^*` propagation on `ch : LeChain Γ u v N PStep`: if `ch.wire N ∈ Γ`, `u` has all
bits `< L` equal to `.top`, and `v` has all bits `[L, N)` equal to `.bot`, then every low bit
`k < L` (`k < N`) of `v` satisfies `qIff (bitAt v k) .top`. -/
def g0StarB_onesLe_forces_top {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (ch : LeChain Γ u v N PStep) (hTop : ch.wire N ∈ Γ) (L : Nat)
    (hVBot : ∀ j, L ≤ j → j < N → qIff (bitAt v j) .bot ∈ Γ)
    (hUTop : ∀ j, j < L → qIff (bitAt u j) .top ∈ Γ)
    (k : Nat) (hkL : k < L) (hkN : k < N) :
    GStarBounded 0 Γ (qIff (bitAt v k) .top :: Δ)
      (polyCost ((N + 1) * (PStep + 2000) + 2 * PStep + 5000) Γ Δ) := by
  let F : Nat → QForm := fun j => ch.wire (N - Nat.min j N)
  have hQF : ∀ j, IsQFree (F j) = true := fun j =>
    (ch.wire_atom (N - Nat.min j N) (Nat.sub_le N _)).1
  have hSz : ∀ j ≤ N - (k + 1), qSize (F j) ≤ 1 := fun j _ =>
    Nat.le_of_eq (ch.wire_atom (N - Nat.min j N) (Nat.sub_le N _)).2
  let target := qIff (bitAt v k) .top
  let dLoop := g0StarB_chainLoop F hQF (PStep + 1900) 1 (N - (k + 1)) hSz Γ (target :: Δ)
    (fun Δ' =>
      have hF0 : F 0 = ch.wire N := by simp only [F, Nat.zero_min, Nat.sub_zero]
      have hMem0 : GStarBounded 0 Γ (ch.wire N :: Δ') (polyCost (1 + 5) Γ (ch.wire N :: Δ')) :=
        (g0StarB_ax_dropR (ch.wire N) 1 hTop
          (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2) (Δ := Δ')).mono
          (polyCost_mono_consR 6 Γ Δ' (ch.wire N))
      (hMem0.castHeadR hF0.symm).mono
        (polyCost_mono (by omega) Γ (F 0 :: Δ')))
    (fun j hj Δ' => by
      let Γj := accumList F (j + 1) ++ Γ
      have hSubJ : ∀ a ∈ Γ, a ∈ Γj := fun _ h => List.mem_append_right _ h
      have hFjIn : F j ∈ Γj := List.mem_append_left _ List.mem_cons_self
      let idx := N - (j + 1)
      have hIdxLt : idx < N := by dsimp only [idx]; omega
      have hFj : F j = ch.wire (idx + 1) := by
        have hMin : Nat.min j N = j := Nat.min_eq_left (by omega)
        have hSub : N - j = idx + 1 := by dsimp only [idx]; omega
        simp only [F, hMin, hSub]
      have hFj1 : F (j + 1) = ch.wire idx := by
        have hMin : Nat.min (j + 1) N = j + 1 := Nat.min_eq_left (by omega)
        simp only [F, hMin, idx]
      let qS := qIff (ch.wire (idx + 1)) (bvLeStepForm (bitAt u idx) (bitAt v idx) (ch.wire idx))
      let dS := ch.step idx hIdxLt Γj (F (j + 1) :: Δ') hSubJ
      have hQFS : IsQFree qS = true := isQFree_qIff
        (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).1
        (isQFree_bvLeStepForm (isQFree_bitAt hu idx) (isQFree_bitAt hv idx)
          (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).1)
      have hSzS : qSize qS ≤ 30 := by
        dsimp only [qS, qIff]
        simp only [qSize, (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).2,
          qSize_bvLeStepForm (qSize_bitAt hu idx) (qSize_bitAt hv idx)
            (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).2]; decide
      if hIdxL : idx < L then
        let dRule := g0StarBRuleR (k := 4)
          ![ch.wire (idx + 1), bitAt u idx, bitAt v idx, ch.wire idx]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).1
            · exact isQFree_bitAt hu idx
            · exact isQFree_bitAt hv idx
            · exact (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).1)
          [.var 0, BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
           BoolForm.iff (.var 1) .top]
          (.var 3) (qS :: Γj) Δ' onesLe_down_top_valid
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (by rw [← hFj]; exact hFjIn)
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hSubJ _ (hUTop idx hIdxL)))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).2
            · exact Nat.le_of_eq (qSize_bitAt hu idx)
            · exact Nat.le_of_eq (qSize_bitAt hv idx)
            · exact Nat.le_of_eq (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
        exact (g0StarBCutPolyGen 30 hQFS hSzS dS
          (dRule.castRPoly (congrArg (· :: Δ') hFj1.symm))).mono
          (polyCost_mono (by omega) Γj (F (j + 1) :: Δ'))
      else
        let dRule := g0StarBRuleR (k := 4)
          ![ch.wire (idx + 1), bitAt u idx, bitAt v idx, ch.wire idx]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).1
            · exact isQFree_bitAt hu idx
            · exact isQFree_bitAt hv idx
            · exact (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).1)
          [.var 0, BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
           BoolForm.iff (.var 2) .bot]
          (.var 3) (qS :: Γj) Δ' onesLe_down_bot_valid
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (by rw [← hFj]; exact hFjIn)
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hSubJ _ (hVBot idx (by omega) hIdxLt)))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).2
            · exact Nat.le_of_eq (qSize_bitAt hu idx)
            · exact Nat.le_of_eq (qSize_bitAt hv idx)
            · exact Nat.le_of_eq (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
        exact (g0StarBCutPolyGen 30 hQFS hSzS dS
          (dRule.castRPoly (congrArg (· :: Δ') hFj1.symm))).mono
          (polyCost_mono (by omega) Γj (F (j + 1) :: Δ')))
  have hFEnd : F (N - (k + 1)) = ch.wire (k + 1) := by
    have hMin : Nat.min (N - (k + 1)) N = N - (k + 1) := Nat.min_eq_left (by omega)
    have hSub : N - (N - (k + 1)) = k + 1 := by omega
    simp only [F, hMin, hSub]
  let qSk := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire k))
  let dSk := ch.step k hkN (ch.wire (k + 1) :: Γ) (target :: Δ)
    (fun _ h => List.mem_cons_of_mem _ h)
  let dEndRule := g0StarBRuleR (k := 4)
    ![ch.wire (k + 1), bitAt u k, bitAt v k, ch.wire k]
    (fun r => by
      fin_cases r
      · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).1
      · exact isQFree_bitAt hu k
      · exact isQFree_bitAt hv k
      · exact (ch.wire_atom k (Nat.le_of_lt hkN)).1)
    [.var 0, BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
     BoolForm.iff (.var 1) .top]
    (BoolForm.iff (.var 2) .top)
    (qSk :: ch.wire (k + 1) :: Γ) Δ onesLe_end_top_valid
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hUTop k hkL)))
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).2
      · exact Nat.le_of_eq (qSize_bitAt hu k)
      · exact Nat.le_of_eq (qSize_bitAt hv k)
      · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hkN)).2)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  have hQFSk : IsQFree qSk = true := isQFree_qIff
    (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).1
    (isQFree_bvLeStepForm (isQFree_bitAt hu k) (isQFree_bitAt hv k)
      (ch.wire_atom k (Nat.le_of_lt hkN)).1)
  have hSzSk : qSize qSk ≤ 30 := by
    dsimp only [qSk, qIff]
    simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).2,
      qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv k)
        (ch.wire_atom k (Nat.le_of_lt hkN)).2]; decide
  let dCutSk := g0StarBCutPolyGen 30 hQFSk hSzSk dSk (dEndRule.castRPoly rfl)
  let dCutLoop := (g0StarBCutPolyGen 1 (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).1
    (Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).2)
    (dLoop.castHeadR hFEnd) dCutSk).dropRPoly (R := target) (Rsz := 7)
    (by dsimp only [target, qIff]; simp only [qSize, qSize_bitAt hv k]; decide)
  exact dCutLoop.mono (polyCost_mono (onesLe_forces_top_arith N k PStep hkN) Γ Δ)

/-- Bundled per-bit highest-bit specification on `uV : BitVecQ Wc` at length `L`:
encodes `uV[L - 1] ↔ ⊤` (when `0 < L`) and `uV[j] ↔ ⊥` (for all `L ≤ j < Wc`). -/
def cBitSpec (L : Nat) {Wc : Nat} (uV : BitVecQ Wc) (j : Nat) : QForm :=
  if j < L then
    if j + 1 = L then qIff (bitAt uV j) .top else .top
  else
    qIff (bitAt uV j) .bot

/-- `cBitSpec L uV j` is quantifier-free for atomic `uV`. -/
theorem isQFree_cBitSpec (L : Nat) {Wc : Nat} {uV : BitVecQ Wc} (hu : BitVecAtom uV) (j : Nat) :
    IsQFree (cBitSpec L uV j) = true := by
  dsimp only [cBitSpec]
  split
  · split
    · exact isQFree_qIff (isQFree_bitAt hu j) rfl
    · rfl
  · exact isQFree_qIff (isQFree_bitAt hu j) rfl

/-- `qSize (cBitSpec L uV j) ≤ 7` for atomic `uV`. -/
theorem qSize_cBitSpec_le (L : Nat) {Wc : Nat} {uV : BitVecQ Wc} (hu : BitVecAtom uV) (j : Nat) :
    qSize (cBitSpec L uV j) ≤ 7 := by
  dsimp only [cBitSpec]
  split
  · split
    · dsimp only [qIff]; simp only [qSize, qSize_bitAt hu j]; decide
    · decide
  · dsimp only [qIff]; simp only [qSize, qSize_bitAt hu j]; decide

/-- Extract `hHiBot` for `uW` from `cBitSpec L (circuitBitVec b uW)`. -/
theorem cBitSpec_hiBot {Wc : Nat} (L b : Nat) (uW : Fin Wc → Nat) {Γ : List QForm}
    (hMem : ∀ j < Wc, cBitSpec L (circuitBitVec b uW) j ∈ Γ) :
    ∀ m (hm : m < Wc), L ≤ m → qIff (.fvar (b + uW ⟨m, hm⟩)) .bot ∈ Γ := by
  intro m hm hLm
  have h := hMem m hm
  have hNotLt : ¬(m < L) := by omega
  dsimp only [cBitSpec, bitAt, circuitBitVec] at h
  simp only [hNotLt, hm, ↓reduceIte, ↓reduceDIte] at h
  exact h

/-- Extract `hTopL` for `uW` from `cBitSpec L (circuitBitVec b uW)`. -/
theorem cBitSpec_topL {Wc : Nat} (L b : Nat) (hL : L ≤ Wc) (uW : Fin Wc → Nat) {Γ : List QForm}
    (hMem : ∀ j < Wc, cBitSpec L (circuitBitVec b uW) j ∈ Γ) :
    ∀ (hPos : 0 < L),
      qIff (.fvar (b + uW ⟨L - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hL⟩))
        .top ∈ Γ := by
  intro hPos
  have hjW : L - 1 < Wc := Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hL
  have h := hMem (L - 1) hjW
  have hjL : L - 1 < L := Nat.sub_lt hPos Nat.one_pos
  have hjEq : (L - 1) + 1 = L := by omega
  dsimp only [cBitSpec, bitAt, circuitBitVec] at h
  simp only [hjL, hjEq, hjW, ↓reduceIte, ↓reduceDIte] at h
  exact h

/-- Transfer highest-bit length `L ≤ Wu` specifications from `cV` to `uV` across `bvBitEq cV uV`
in pure `G_0^*`. -/
def g0StarB_transfer_cBitSpec {Wc Wu : Nat} (hWu : Wu = Wc) {cV : BitVecQ Wc} {uV : BitVecQ Wu}
    (hc : BitVecAtom cV) (hu : BitVecAtom uV) (L : Nat) (hL : L ≤ Wu)
    (BCont : Nat) {Γ Δ : List QForm}
    (hEq : ∀ j < Nat.max Wc Wu, bvBitEq cV uV j ∈ Γ)
    (hHiBot : ∀ j, L ≤ j → j < Wc → qIff (bitAt cV j) .bot ∈ Γ)
    (hTopL : 0 < L → qIff (bitAt cV (L - 1)) .top ∈ Γ)
    (dCont : GStarBounded 0 (accumList (cBitSpec L uV) Wu ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (Wu * 3000 + 3000) Γ Δ) := by
  cases hWu
  let F := cBitSpec L uV
  have hFQF : ∀ j, IsQFree (F j) = true := isQFree_cBitSpec L hu
  have hFSz : ∀ j < Wc, qSize (F j) ≤ 7 := fun j _ => qSize_cBitSpec_le L hu j
  let dAcc := g0StarBAccumCuts F hFQF 2500 7 BCont Wc hFSz
    (fun j hj => by
      let Γj := accumList F j ++ Γ
      have subJ : ∀ a ∈ Γ, a ∈ Γj := fun _ h => List.mem_append_right _ h
      have hjMax : j < Nat.max Wc Wc := by rw [nat_max_self]; exact hj
      if hjL : j < L then
        if hjEq : j + 1 = L then
          have hPos : 0 < L := by omega
          have hjSub : j = L - 1 := by omega
          have hTopC : qIff (bitAt cV j) .top ∈ Γj := by
            rw [hjSub]; exact subJ _ (hTopL hPos)
          have hGoal : F j = qIff (bitAt uV j) .top := by
            dsimp only [F, cBitSpec]; simp only [hjL, hjEq, ↓reduceIte]
          exact ((g0StarBRule (k := 2) ![bitAt cV j, bitAt uV j]
            (fun r => by fin_cases r <;> [exact isQFree_bitAt hc j; exact isQFree_bitAt hu j])
            [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 0) .top]
            (BoolForm.iff (.var 1) .top) Γj Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact subJ _ (hEq j hjMax)
              · exact hTopC)
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r <;>
                [exact Nat.le_of_eq (qSize_bitAt hc j); exact Nat.le_of_eq (qSize_bitAt hu j)])
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩).castHeadR hGoal.symm).mono
            (polyCost_mono (by decide) Γj Δ)
        else
          have hGoal : F j = .top := by
            dsimp only [F, cBitSpec]; simp only [hjL, hjEq, ↓reduceIte]
          exact ((g0StarB_topR Γj Δ).castHeadR hGoal.symm).mono
            (polyCost_mono (by omega) Γj Δ)
      else
        have hGoal : F j = qIff (bitAt uV j) .bot := by
          dsimp only [F, cBitSpec]; simp only [hjL, ↓reduceIte]
        exact ((g0StarBRule (k := 2) ![bitAt cV j, bitAt uV j]
          (fun r => by fin_cases r <;> [exact isQFree_bitAt hc j; exact isQFree_bitAt hu j])
          [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 0) .bot]
          (BoolForm.iff (.var 1) .bot) Γj Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact subJ _ (hEq j hjMax)
            · exact subJ _ (hHiBot j (by omega) hj))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r <;>
              [exact Nat.le_of_eq (qSize_bitAt hc j); exact Nat.le_of_eq (qSize_bitAt hu j)])
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩).castHeadR hGoal.symm).mono
          (polyCost_mono (by decide) Γj Δ))
    dCont
  exact dAcc.mono (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Extend `bvSuccBit y sy` from `k < Wy + 2` (`Wsy ≤ Wy + 1`) to arbitrary `k < N` in `G_0^*`. -/
def g0StarB_bvSuccBit_extend {Wy Wsy : Nat} {y : BitVecQ Wy} {sy : BitVecQ Wsy}
    (hy : BitVecAtom y) (hsy : BitVecAtom sy) (hWsy : Wsy ≤ Wy + 1) (N BCont : Nat)
    {Γ Δ : List QForm} (hSucc : ∀ k < Wy + 2, bvSuccBit y sy k ∈ Γ)
    (dCont : GStarBounded 0 (accumList (bvSuccBit y sy) N ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((N + 1) * (4000 * (N + 2))) Γ Δ) := by
  let F := bvSuccBit y sy
  have hFQF : ∀ k, IsQFree (F k) = true := fun k => isQFree_bvSuccBit hy hsy k
  have hFSz : ∀ k < N, qSize (F k) ≤ 8 * N + 25 := fun k hk =>
    Nat.le_trans (qSize_bvSuccBit_le hy hsy k) (by omega)
  let dAcc := g0StarBAccumCuts F hFQF (1200 * (N + 2)) (8 * N + 25) BCont N hFSz
    (fun k hk => by
      let Γk := accumList F k ++ Γ
      have subK : ∀ a ∈ Γ, a ∈ Γk := fun _ h => List.mem_append_right _ h
      if hkW : k < Wy + 2 then
        have hMem := g0StarB_ax_dropR (F k) (8 * N + 25) (subK _ (hSucc k hkW)) (hFSz k hk) (Δ := Δ)
        exact hMem.mono (polyCost_mono (by omega) Γk Δ)
      else
        have hkEq : k = (k - 1) + 1 := by omega
        have hNotY : ¬(k < Wy) := by omega
        have hNotSY : ¬(k < Wsy) := by omega
        have hNotY1 : ¬(k - 1 < Wy) := by omega
        have hAnd : andPrefix y k = .and (andPrefix y (k - 1)) .bot := by
          conv_lhs => rw [hkEq]
          simp only [andPrefix, bitAt, hNotY1, ↓reduceDIte]
        have hGoal : (BoolForm.iff .bot (qXorBF .bot (.and (.var 0) .bot))).inst
            ![andPrefix y (k - 1)] = F k := by
          dsimp only [F, bvSuccBit]
          rw [hAnd]
          simp only [BoolForm.inst, bitAt, hNotY, hNotSY, ↓reduceDIte, qIff, qXor, qXorBF]
          rfl
        let dR := (g0StarBRule (k := 1) ![andPrefix y (k - 1)]
          (fun r => by fin_cases r; exact isQFree_andPrefix hy (k - 1))
          [] (BoolForm.iff .bot (qXorBF .bot (.and (.var 0) .bot))) Γk Δ (by decide)
          (fun _ h => nomatch h)
          (2 * N + 1) (by omega)
          (fun r => by
            fin_cases r
            exact Nat.le_trans (Nat.le_of_eq (qSize_andPrefix hy (k - 1))) (by omega))
          (by decide) (by decide)
          ⟨(fun _ h => nomatch h), by decide⟩).castHeadR hGoal
        exact dR.mono (polyCost_mono (by omega) Γk Δ))
    dCont
  refine dAcc.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  have hStep : 1200 * (N + 2) + (8 * N + 25) + 2 ≤ 4000 * (N + 2) := by omega
  have hEnd : 1200 * (N + 2) + 1 ≤ 4000 * (N + 2) := by omega
  have hSplit : (N + 1) * (4000 * (N + 2)) = N * (4000 * (N + 2)) + 4000 * (N + 2) := by
    rw [Nat.add_mul N 1, Nat.one_mul]
  rw [hSplit, Nat.add_assoc (N * _)]
  exact Nat.add_le_add (Nat.mul_le_mul_left N hStep) hEnd

/-- Pure `Nat` budget collapse for `bvSuccBit` extension plus weakening overhead. -/
private theorem bvSuccBit_extend_weaken_arith (N : Nat) :
    (32 + N + N * (8 * N + 25)) + (N + 1) * (4000 * (N + 2)) ≤ (N + 1) * (5000 * (N + 2)) := by
  have hA : N * (8 * N + 25) ≤ (N + 1) * (100 * (N + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hB : 32 + N ≤ (N + 1) * (900 * (N + 2)) := by
    have h1 : 32 + N ≤ (N + 1) * 900 := by omega
    have hm := Nat.mul_le_mul_left ((N + 1) * 900) (by omega : 1 ≤ N + 2)
    rw [Nat.mul_one, Nat.mul_assoc] at hm
    exact Nat.le_trans h1 hm
  have h1 : 32 + N + N * (8 * N + 25) ≤ (N + 1) * (1000 * (N + 2)) := by
    have hs := Nat.add_le_add hB hA
    rw [← Nat.mul_add (N + 1), ← Nat.add_mul] at hs
    exact Nat.le_trans hs
      (Nat.mul_le_mul_left (N + 1) (Nat.mul_le_mul_right (N + 2) (Nat.le_of_ble_eq_true rfl)))
  have hs := Nat.add_le_add h1 (Nat.le_refl ((N + 1) * (4000 * (N + 2))))
  rw [← Nat.mul_add (N + 1), ← Nat.add_mul] at hs
  exact hs

/-- Derive `accumList (bvSuccBit uV suV) N` in `G_0^*` from `compileSucc` definitions in `cTot`. -/
private def g0StarB_compileSucc_extend (c cTot : QCircuit) {ws : Fin 1 → Nat}
    (inW : ∀ i, Fin (ws i) → Nat) (hin : ∀ i j, inW i j < c.size)
    (hExt : (compileFunc c succFunc inW hin).circuit.Extends cTot)
    (N : Nat) {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (bvSuccBit (circuitBitVec b (inW 0))
        (circuitBitVec b (compileFunc c succFunc inW hin).wires)) N ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost
        ((ws 0 + 1) * (45000 * ((4 + ws 0) * (4 + ws 0) * (4 + ws 0))) +
          ((N + 1) * (5000 * (N + 2)) + 0) + (ws 0 + 2) + (ws 0 + 2) * (8 * (ws 0 + 2) + 25))
        Γ Δ) := by
  let uV := circuitBitVec b (inW 0)
  let suV := circuitBitVec b (compileFunc c succFunc inW hin).wires
  have hu := bitVecAtom_circuitBitVec b (inW 0)
  have hsu := bitVecAtom_circuitBitVec b (compileFunc c succFunc inW hin).wires
  have hWsu : funcOutWidth succFunc ws ≤ ws 0 + 1 := by
    dsimp only [funcOutWidth, succFunc, onePV1]; exact Nat.max_le.mpr ⟨by omega, Nat.le_refl _⟩
  let dB0w := dCont.weakenSubLPolyBase (Γ₂ := accumList (bvSuccBit uV suV) (ws 0 + 2) ++ Γ)
    (K := N) (Q := N * (8 * N + 25))
    (fun _ h => List.mem_append_right _ h)
    (by simp only [List.length_append]; omega)
    (by simp only [qListSize_append]; omega)
    (Nat.le_of_eq (accumList_length _ N))
    (qListSize_accumList_le (bvSuccBit uV suV) (8 * N + 25) N
      (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hu hsu k) (by omega)))
  let dExt0 := g0StarB_bvSuccBit_extend hu hsu hWsu N _
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt (bvSuccBit uV suV) hk)) dB0w
  let dExt : GStarBounded 0 (accumList (bvSuccBit uV suV) (ws 0 + 2) ++ Γ) Δ
      (BCont + polyCost ((N + 1) * (5000 * (N + 2))) _ _) :=
    dExt0.mono (by
      rw [Nat.add_assoc BCont]
      exact Nat.add_le_add_left (Nat.le_trans (polyCost_add_self _ _)
        (polyCost_mono (bvSuccBit_extend_weaken_arith N) _ _)) BCont)
  exact g0StarB_seq_ctx (K₁ := ws 0 + 2) (Q₁ := (ws 0 + 2) * (8 * (ws 0 + 2) + 25))
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le (bvSuccBit uV suV) (8 * (ws 0 + 2) + 25) (ws 0 + 2)
      (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hu hsu k) (by omega)))
    (fun B1 dB1 => g0StarB_compileSucc_spec c cTot inW hin hExt B1 hDef dB1)
    (dExt.mono (Nat.add_le_add_left (polyCost_mono (Nat.le_add_right _ 0) _ _) BCont))

/-- Truth-table step `[c ∨ w₀, sy ↔ y ⊕ c, w₁ ↔ bvLeStep(y, sy, w₀)] ⊢ (c ∧ y) ∨ w₁`
for `g0StarB_le_succSelf`. -/
private theorem le_succSelf_step_valid :
    boolSeqValidAll (k := 5)
      [.or (.var 2) (.var 3),
       BoolForm.iff (.var 1) (qXorBF (.var 0) (.var 2)),
       BoolForm.iff (.var 4) (bvLeStepBF (.var 0) (.var 1) (.var 3))]
      [.or (.and (.var 2) (.var 0)) (.var 4)] = true := by
  decide

/-- Pure `G_0^*` self-successor dominance `y ≤ succ(y)` (`Wy < N`): given `bvSuccBit y sy k ∈ Γ`
for all `k < N`, derives `chYS.wire N`. -/
def g0StarB_le_succSelf {Wy Wsy N PStep : Nat} {y : BitVecQ Wy} {sy : BitVecQ Wsy}
    (hy : BitVecAtom y) (hsy : BitVecAtom sy) {Γ Δ : List QForm}
    (chYS : LeChain Γ y sy N PStep) (hWy : Wy < N)
    (hSucc : ∀ k < N, bvSuccBit y sy k ∈ Γ) :
    GStarBounded 0 Γ (chYS.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 3000 * N + 8000) + PStep + 4000 * N + 10000) Γ Δ) := by
  let F : Nat → QForm := fun k => .or (andPrefix y k) (chYS.wire (Nat.min k N))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have ha := isQFree_andPrefix hy k
    have hb := (chYS.wire_atom _ (Nat.min_le_right k N)).1
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb ⊢
    exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 2 * N + 4 := fun k hk => by
    dsimp only [F]
    simp only [qSize, qSize_andPrefix hy k, (chYS.wire_atom _ (Nat.min_le_right k N)).2]
    omega
  let dLoop := g0StarB_chainLoop F hQF (PStep + 2000 * N + 6000) (2 * N + 4) N hSz Γ
    (chYS.wire N :: Δ)
    (fun Δ' =>
      have hF0 : F 0 = .or .top (chYS.wire 0) := by simp only [F, andPrefix, Nat.zero_min]
      ((g0StarBRuleR (k := 1) ![chYS.wire 0]
        (fun r => by fin_cases r; exact (chYS.wire_atom 0 (Nat.zero_le N)).1)
        [] (.or .top (.var 0)) Γ Δ' (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1)
        (fun r => by fin_cases r; exact Nat.le_of_eq (chYS.wire_atom 0 (Nat.zero_le N)).2)
        (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castRPoly
        (by apply congrArg (· :: Δ'); rw [hF0]; rfl)).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' => by
      have hFm : F m = .or (andPrefix y m) (chYS.wire m) := by
        simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .or (.and (andPrefix y m) (bitAt y m)) (chYS.wire (m + 1)) := by
        simp only [F, andPrefix, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      have hFmIn : .or (andPrefix y m) (chYS.wire m) ∈ accumList F (m + 1) := by
        rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m)
      exact (chYS.cutStep hy hsy m hm (fun _ h => List.mem_append_right _ h)
        ((g0StarBRuleR (k := 5)
          ![bitAt y m, bitAt sy m, andPrefix y m, chYS.wire m, chYS.wire (m + 1)]
          (fun r => by
            fin_cases r
            · exact isQFree_bitAt hy m
            · exact isQFree_bitAt hsy m
            · exact isQFree_andPrefix hy m
            · exact (chYS.wire_atom m (Nat.le_of_lt hm)).1
            · exact (chYS.wire (m + 1) |> fun _ => (chYS.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1))
          [.or (.var 2) (.var 3),
           BoolForm.iff (.var 1) (qXorBF (.var 0) (.var 2)),
           BoolForm.iff (.var 4) (bvLeStepBF (.var 0) (.var 1) (.var 3))]
          (.or (.and (.var 2) (.var 0)) (.var 4))
          (qIff (chYS.wire (m + 1)) (bvLeStepForm (bitAt y m) (bitAt sy m) (chYS.wire m)) ::
            (accumList F (m + 1) ++ Γ)) Δ'
          le_succSelf_step_valid
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ hFmIn)
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hSucc m hm))
            · exact List.mem_cons_self)
          (2 * N + 1) (by omega)
          (fun r => by
            fin_cases r
            · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy m)) (by omega)
            · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hsy m)) (by omega)
            · exact Nat.le_trans (Nat.le_of_eq (qSize_andPrefix hy m)) (by omega)
            · exact Nat.le_trans (Nat.le_of_eq (chYS.wire_atom m (Nat.le_of_lt hm)).2) (by omega)
            · exact Nat.le_trans
                (Nat.le_of_eq (chYS.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by omega))
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hFm1]; rfl))).mono (polyCost_mono (by omega) _ _))
  have hAndN : andPrefix y N = .and (andPrefix y (N - 1)) .bot := by
    have hEq : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hEq]
    simp only [andPrefix, bitAt, show ¬(N - 1 < Wy) by omega, ↓reduceDIte]
  have hFN : F N = .or (.and (andPrefix y (N - 1)) .bot) (chYS.wire N) := by
    simp only [F, hAndN, Nat.min_self]
  let dEnd := (g0StarBRuleR (k := 2) ![andPrefix y (N - 1), chYS.wire N]
    (fun r => by
      fin_cases r
      · exact isQFree_andPrefix hy (N - 1)
      · exact (chYS.wire_atom N (Nat.le_refl N)).1)
    [.or (.and (.var 0) .bot) (.var 1)] (.var 1) (F N :: Γ) Δ (by decide)
    (fun g hg => by
      rcases List.mem_singleton.mp hg with rfl
      change QForm.or (.and (andPrefix y (N - 1)) .bot) (chYS.wire N) ∈ F N :: Γ
      rw [← hFN]; exact List.mem_cons_self)
    (2 * N + 1) (by omega)
    (fun r => by
      fin_cases r
      · exact Nat.le_trans (Nat.le_of_eq (qSize_andPrefix hy (N - 1))) (by omega)
      · exact Nat.le_trans (Nat.le_of_eq (chYS.wire_atom N (Nat.le_refl N)).2) (by omega))
    (by decide) (by decide)
    ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly rfl
  let dLoopM := dLoop.mono (polyCost_mono
    (chainLoop_coeff_le2 N (PStep + 2000 * N + 6000) (2 * N + 4) PStep (3000 * N) 8000
      (by omega)) Γ (chYS.wire N :: Δ))
  let dFin := (g0StarBCutPolyGen (2 * N + 4) (hQF N) (hSz N (Nat.le_refl N))
    dLoopM dEnd).dropRPoly (R := chYS.wire N) (Rsz := 1)
    (Nat.le_of_eq (chYS.wire_atom N (Nat.le_refl N)).2)
  exact dFin.mono (polyCost_mono (by
    generalize (N + 1) * (PStep + (3000 * N) + 8000) = X
    omega) Γ Δ)

/-! ## Section 2: Propositional `G_1^*` Compilation of `T12BasicAx.bitNotTop` -/

/-- Truth-table step `[bn ↔ ⊤, bn ↔ ¬xB, xA ↔ xB, xR ↔ xA] ⊢ (xR ↔ ⊥)` for `bitNotTop`. -/
private theorem bitNotTop_low_valid :
    boolSeqValidAll (k := 4)
      [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 0) (.neg (.var 1)),
       BoolForm.iff (.var 2) (.var 1), BoolForm.iff (.var 3) (.var 2)]
      [BoolForm.iff (.var 3) .bot] = true := by
  decide

/-- Fixed-`L` branch deriving `bvBitEq xRV zRV k` (`k < ws2 1`) in pure `G_0^*` for `bitNotTop`. -/
private def g0StarB_bitNotTop_bit_at_L {ws2 : Fin 2 → Nat}
    {cOnes cBN cTotB : QCircuit} {bB : Nat}
    (wOnes : ∀ i : Fin 1, Fin ((fun _ : Fin 1 => ws2 0) i) → Nat)
    (hOnesLt : ∀ i j, wOnes i j < cOnes.size)
    (eOnes : (compileFunc cOnes (onesLenFunc (b := false)) wOnes hOnesLt).circuit.Extends cTotB)
    (wBN : ∀ i : Fin 2, Fin (ws2 i) → Nat)
    (hBNLt : ∀ i j, wBN i j < cBN.size)
    (eBN : (compileFunc cBN (bitNotLenPV1 (b := false)) wBN hBNLt).circuit.Extends cTotB)
    {cAV : BitVecQ (ws2 0)} {xAV xRV : BitVecQ (ws2 1)} {zRV : BitVecQ 0}
    (hcA : BitVecAtom cAV) (hxA : BitVecAtom xAV) (hxR : BitVecAtom xRV) (hzR : BitVecAtom zRV)
    {Γ Δ : List QForm}
    (hBotIff : qIff .bot .bot ∈ Γ)
    (hDefB : ∀ φ ∈ circuitDefList cTotB bB, φ ∈ Γ)
    (chXC : LeChain Γ xAV cAV (Nat.max (ws2 1) (ws2 0) + 1) 9000)
    (hXCTop : chXC.wire (Nat.max (ws2 1) (ws2 0) + 1) ∈ Γ)
    (chOnesBN : LeChain Γ
      (circuitBitVec bB (compileFunc cOnes (onesLenFunc (b := false)) wOnes hOnesLt).wires)
      (circuitBitVec bB (compileFunc cBN (bitNotLenPV1 (b := false)) wBN hBNLt).wires)
      (ws2 0 + 1) 9000)
    (hOnesBNTop : chOnesBN.wire (ws2 0 + 1) ∈ Γ)
    (hEqC1 : ∀ j < Nat.max (ws2 0) (ws2 0), bvBitEq cAV (circuitBitVec bB (wOnes 0)) j ∈ Γ)
    (hEqC2 : ∀ j < Nat.max (ws2 0) (ws2 0), bvBitEq cAV (circuitBitVec bB (wBN 0)) j ∈ Γ)
    (hEqX2 : ∀ j < Nat.max (ws2 1) (ws2 1), bvBitEq xAV (circuitBitVec bB (wBN 1)) j ∈ Γ)
    (hEqXR : ∀ j < Nat.max (ws2 1) (ws2 1), bvBitEq xRV xAV j ∈ Γ)
    (L : Nat) (hL : L ≤ ws2 0)
    (hHiBotC : ∀ j, L ≤ j → j < ws2 0 → qIff (bitAt cAV j) .bot ∈ Γ)
    (hTopLC : 0 < L → qIff (bitAt cAV (L - 1)) .top ∈ Γ)
    (k : Nat) (hk : k < ws2 1) :
    GStarBounded 0 Γ (bvBitEq xRV zRV k :: Δ)
      (polyCost ((2 * ws2 0 + ws2 1 + 8) ^ 9 * 6000000000) Γ Δ) := by
  let Wc := ws2 0
  let Wx := ws2 1
  let goal := bvBitEq xRV zRV k
  have hGoalEq : goal = qIff (bitAt xRV k) .bot := rfl
  have hGoalSz : qSize goal ≤ 7 := Nat.le_of_eq (qSize_bvBitEq hxR hzR k)
  have hkMaxX : k < Nat.max Wx Wx := by rw [nat_max_self]; exact hk
  if hkL : k < L then
    let onesV := circuitBitVec bB (compileFunc cOnes (onesLenFunc (b := false)) wOnes hOnesLt).wires
    let bnV := circuitBitVec bB (compileFunc cBN (bitNotLenPV1 (b := false)) wBN hBNLt).wires
    let xB2V := circuitBitVec bB (wBN 1)
    have hOnesA := bitVecAtom_circuitBitVec bB
      (compileFunc cOnes (onesLenFunc (b := false)) wOnes hOnesLt).wires
    have hBNA := bitVecAtom_circuitBitVec bB
      (compileFunc cBN (bitNotLenPV1 (b := false)) wBN hBNLt).wires
    have hxB2A := bitVecAtom_circuitBitVec bB (wBN 1)
    let E1 := accumList (cBitSpec L (circuitBitVec bB (wOnes 0))) Wc
    let E2 := accumList (cBitSpec L (circuitBitVec bB (wBN 0))) Wc
    let E3 := accumList (targetSpec onesWordTarget L onesV) (Wc + 2)
    let E4 := accumList (targetSpec (bitNotWordTarget xB2V) L bnV) (Wc + 2)
    let Γ1 := E1 ++ Γ
    let Γ2 := E2 ++ Γ1
    let Γ3 := E3 ++ Γ2
    let Γ4 := E4 ++ Γ3
    have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_append_right _ h
    have s02 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => List.mem_append_right _ (s01 _ h)
    have s03 : ∀ a ∈ Γ, a ∈ Γ3 := fun _ h => List.mem_append_right _ (s02 _ h)
    have s04 : ∀ a ∈ Γ, a ∈ Γ4 := fun _ h => List.mem_append_right _ (s03 _ h)
    have hkWc1 : k < Wc + 1 := by omega
    have hkWc2 : k < Wc + 2 := by omega
    let ch4 := chOnesBN.lift s04
    let dTopBN :=
      g0StarB_onesLe_forces_top hOnesA hBNA ch4 (s04 _ hOnesBNTop) L
        (fun j hLj hjN => by
          have hj2 : j < Wc + 2 := by omega
          have hm := List.mem_append_left Γ3
            (mem_accumList_of_lt (targetSpec (bitNotWordTarget xB2V) L bnV) hj2)
          have hNotLt : ¬(j < L) := by omega
          dsimp only [targetSpec, bitNotWordTarget] at hm
          simp only [hNotLt, ↓reduceIte] at hm
          exact hm)
        (fun j hjL => by
          have hj2 : j < Wc + 2 := by omega
          have hm := List.mem_append_right E4 (List.mem_append_left Γ2
            (mem_accumList_of_lt (targetSpec onesWordTarget L onesV) hj2))
          dsimp only [targetSpec, onesWordTarget] at hm
          simp only [hjL, ↓reduceIte] at hm
          exact hm)
        k hkL hkWc1 (Δ := goal :: Δ)
    have hBNkSpec : qIff (bitAt bnV k) (.neg (bitAt xB2V k)) ∈ Γ4 := by
      have hm := List.mem_append_left Γ3
        (mem_accumList_of_lt (targetSpec (bitNotWordTarget xB2V) L bnV) hkWc2)
      dsimp only [targetSpec, bitNotWordTarget] at hm
      simp only [hkL, ↓reduceIte] at hm
      exact hm
    let dRule := (g0StarBRuleR (k := 4) ![bitAt bnV k, bitAt xB2V k, bitAt xAV k, bitAt xRV k]
      (fun r => by
        fin_cases r
        · exact isQFree_bitAt hBNA k
        · exact isQFree_bitAt hxB2A k
        · exact isQFree_bitAt hxA k
        · exact isQFree_bitAt hxR k)
      [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 0) (.neg (.var 1)),
       BoolForm.iff (.var 2) (.var 1), BoolForm.iff (.var 3) (.var 2)]
      (BoolForm.iff (.var 3) .bot)
      (qIff (bitAt bnV k) .top :: Γ4) Δ bitNotTop_low_valid
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hBNkSpec
        · exact List.mem_cons_of_mem _ (s04 _ (hEqX2 k hkMaxX))
        · exact List.mem_cons_of_mem _ (s04 _ (hEqXR k hkMaxX)))
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (qSize_bitAt hBNA k)
        · exact Nat.le_of_eq (qSize_bitAt hxB2A k)
        · exact Nat.le_of_eq (qSize_bitAt hxA k)
        · exact Nat.le_of_eq (qSize_bitAt hxR k))
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩).castHeadR hGoalEq.symm
    let dCore : GStarBounded 0 Γ4 (goal :: Δ)
        (0 + polyCost ((Wc + 2) * 12000 + 30000) Γ4 (goal :: Δ)) :=
      ((g0StarBCutPolyGen 7 (isQFree_qIff (isQFree_bitAt hBNA k) rfl)
        (by dsimp only [qIff]; simp only [qSize, qSize_bitAt hBNA k]; decide)
        dTopBN dRule).mono (polyCost_mono (by omega) Γ4 (goal :: Δ))).toZeroAdd
    let d4 := g0StarB_seq_ctx (K₁ := Wc + 2) (Q₁ := (Wc + 2) * 9)
      (Nat.le_of_eq (accumList_length _ (Wc + 2)))
      (qListSize_accumList_le (targetSpec (bitNotWordTarget xB2V) L bnV) 9 (Wc + 2)
        (fun j _ => qSize_targetSpec_le (qSize_bitNotWordTarget_le hxB2A) L hBNA j))
      (fun B dB => g0StarB_bitNotLen_fixedL wBN hBNLt L hL eBN B
        (fun φ hφ => s03 φ (hDefB φ hφ))
        (cBitSpec_hiBot L bB (wBN 0) (fun j hj => List.mem_append_right E3
          (List.mem_append_left Γ1 (mem_accumList_of_lt (cBitSpec L (circuitBitVec bB (wBN 0))) hj))))
        (cBitSpec_topL L bB hL (wBN 0) (fun j hj => List.mem_append_right E3
          (List.mem_append_left Γ1 (mem_accumList_of_lt (cBitSpec L (circuitBitVec bB (wBN 0))) hj))))
        dB) dCore
    let d3 := g0StarB_seq_ctx (K₁ := Wc + 2) (Q₁ := (Wc + 2) * 9)
      (Nat.le_of_eq (accumList_length _ (Wc + 2)))
      (qListSize_accumList_le (targetSpec onesWordTarget L onesV) 9 (Wc + 2)
        (fun j _ => qSize_targetSpec_le qSize_onesWordTarget_le L hOnesA j))
      (fun B dB => g0StarB_onesLen_fixedL wOnes hOnesLt L hL eOnes B
        (fun φ hφ => s02 φ (hDefB φ hφ))
        (cBitSpec_hiBot L bB (wOnes 0) (fun j hj => List.mem_append_right E2
          (List.mem_append_left Γ (mem_accumList_of_lt (cBitSpec L (circuitBitVec bB (wOnes 0))) hj))))
        (cBitSpec_topL L bB hL (wOnes 0) (fun j hj => List.mem_append_right E2
          (List.mem_append_left Γ (mem_accumList_of_lt (cBitSpec L (circuitBitVec bB (wOnes 0))) hj))))
        dB) d4
    let d2 := g0StarB_seq_ctx (K₁ := Wc) (Q₁ := Wc * 7)
      (Nat.le_of_eq (accumList_length _ Wc))
      (qListSize_accumList_le (cBitSpec L (circuitBitVec bB (wBN 0))) 7 Wc
        (fun j _ => qSize_cBitSpec_le L (bitVecAtom_circuitBitVec bB (wBN 0)) j))
      (fun B dB => g0StarB_transfer_cBitSpec rfl hcA (bitVecAtom_circuitBitVec bB (wBN 0)) L hL B
        (fun j hj => s01 _ (hEqC2 j hj))
        (fun j hLj hjW => s01 _ (hHiBotC j hLj hjW))
        (fun hPos => s01 _ (hTopLC hPos)) dB) d3
    let d1 := (g0StarB_seq_ctx (K₁ := Wc) (Q₁ := Wc * 7)
      (Nat.le_of_eq (accumList_length _ Wc))
      (qListSize_accumList_le (cBitSpec L (circuitBitVec bB (wOnes 0))) 7 Wc
        (fun j _ => qSize_cBitSpec_le L (bitVecAtom_circuitBitVec bB (wOnes 0)) j))
      (fun B dB => g0StarB_transfer_cBitSpec rfl hcA (bitVecAtom_circuitBitVec bB (wOnes 0)) L hL B
        hEqC1 hHiBotC hTopLC dB) d2).ofZeroAdd.dropRPoly (R := goal) (Rsz := 7) hGoalSz
    refine d1.mono (polyCost_mono ?_ Γ Δ)
    clear d1 d2 d3 d4 dCore dRule dTopBN hBNkSpec ch4
    let S := 2 * Wc + Wx + 8
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hS9 : (2 * ws2 0 + ws2 1 + 8) ^ 9 = S * S * S * S * S * S * S * S * S := by
      change S ^ 9 = _
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hS9]
    have hWc4 : Wc + 4 ≤ S := by dsimp only [S]; omega
    have hS4 : (Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) ≤
        S * S * S * S * S * S * S * S * S := by
      have h4 : (Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) ≤ S * S * S * S :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hWc4 hWc4) hWc4) hWc4
      have hRest : 1 ≤ S * S * S * S * S :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hS1) hS1
      have hm := Nat.mul_le_mul h4 hRest
      simpa only [Nat.mul_one, Nat.mul_assoc] using hm
    have hOnesLe : (Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) * 5000000 ≤
        S * S * S * S * S * S * S * S * S * 100000000 :=
      Nat.mul_le_mul hS4 (Nat.le_of_ble_eq_true rfl)
    have hLin : Wc * 3000 + 3000 +
        (Wc * 3000 + 3000 +
          ((Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) * 5000000 +
            (S * S * S * S * S * S * S * S * S * 4000000000 +
              ((Wc + 2) * 12000 + 30000) + (Wc + 2) + (Wc + 2) * 9) +
            (Wc + 2) + (Wc + 2) * 9) +
          Wc + Wc * 7) +
        Wc + Wc * 7 + 7 + 2 ≤
        S * S * S * S * S * S * S * S * S * 6000000000 := by
      let P9 := S * S * S * S * S * S * S * S * S
      have hSmall : (Wc * 3000 + 3000) + (Wc * 3000 + 3000) + ((Wc + 2) * 12000 + 30000) +
          (Wc + 2) + (Wc + 2) * 9 + (Wc + 2) + (Wc + 2) * 9 +
          Wc + Wc * 7 + Wc + Wc * 7 + 7 + 2 ≤ P9 * 100000 := by
        have hS_le_P9 : S ≤ P9 := by
          have hRest : 1 ≤ S * S * S * S * S * S * S * S :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hS1) hS1) hS1) hS1) hS1
          have hm := Nat.mul_le_mul_left S hRest
          rw [Nat.mul_one] at hm
          dsimp only [P9]; simpa only [Nat.mul_assoc] using hm
        have h1 : (Wc * 3000 + 3000) + (Wc * 3000 + 3000) + ((Wc + 2) * 12000 + 30000) +
            (Wc + 2) + (Wc + 2) * 9 + (Wc + 2) + (Wc + 2) * 9 +
            Wc + Wc * 7 + Wc + Wc * 7 + 7 + 2 ≤ S * 50000 := by
          dsimp only [S]; omega
        exact Nat.le_trans h1 (Nat.mul_le_mul hS_le_P9 (Nat.le_of_ble_eq_true rfl))
      have hRe : ∀ a b o p c d e f g h i j k l m : Nat,
          a + (b + (o + (p + c + d + e) + f + g) + h + i) + j + k + l + m =
          o + p + (a + b + c + d + e + f + g + h + i + j + k + l + m) := by
        intros; omega
      rw [hRe]
      have hSum := Nat.add_le_add (Nat.add_le_add hOnesLe (Nat.le_refl (P9 * 4000000000))) hSmall
      rw [← Nat.mul_add P9, ← Nat.mul_add P9] at hSum
      exact Nat.le_trans hSum (Nat.mul_le_mul_left P9 (Nat.le_of_ble_eq_true rfl))
    exact hLin
  else
    let N_xc := Nat.max Wx Wc + 1
    have hkNxc : k < N_xc :=
      Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.le_max_left Wx Wc) (Nat.le_succ _))
    let dZeroX := g0StarB_le_tail_zero hxA hcA chXC hXCTop L
      (fun j hLj _ => by
        if hjWc : j < Wc then
          exact hHiBotC j hLj hjWc
        else
          dsimp only [Wc] at hjWc
          have hEqB : bitAt cAV j = .bot := by simp only [bitAt, hjWc, ↓reduceDIte]
          rw [hEqB]; exact hBotIff)
      k (by omega) hkNxc (Δ := goal :: Δ)
    let dRule := (g0StarBRuleR (k := 2) ![bitAt xAV k, bitAt xRV k]
      (fun r => by fin_cases r <;> [exact isQFree_bitAt hxA k; exact isQFree_bitAt hxR k])
      [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 1) (.var 0)]
      (BoolForm.iff (.var 1) .bot)
      (qIff (bitAt xAV k) .bot :: Γ) Δ (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hEqXR k hkMaxX))
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r <;>
          [exact Nat.le_of_eq (qSize_bitAt hxA k); exact Nat.le_of_eq (qSize_bitAt hxR k)])
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩).castHeadR hGoalEq.symm
    let dCut := (g0StarBCutPolyGen 7 (isQFree_qIff (isQFree_bitAt hxA k) rfl)
      (by dsimp only [qIff]; simp only [qSize, qSize_bitAt hxA k]; decide)
      dZeroX dRule).dropRPoly (R := goal) (Rsz := 7) hGoalSz
    refine dCut.mono (polyCost_mono ?_ Γ Δ)
    let S := 2 * Wc + Wx + 8
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hNxcS : N_xc + 1 ≤ S := by
      dsimp only [N_xc, S]
      have hm : Nat.max Wx Wc ≤ Wx + Wc :=
        Nat.max_le.mpr ⟨Nat.le_add_right Wx Wc, Nat.le_add_left Wc Wx⟩
      omega
    have h1 : (((N_xc + 1) * (9000 + 2000) + 2 * 9000 + 5000) + (400 * 1 + 1000) + 7 + 5) +
        7 + 2 ≤ S * 50000 := by
      have ha : (N_xc + 1) * 11000 ≤ S * 11000 := Nat.mul_le_mul_right 11000 hNxcS
      have hb : 2 * 9000 + 5000 + (400 * 1 + 1000) + 7 + 5 + 7 + 2 ≤ S * 39000 :=
        Nat.le_trans (by omega) (Nat.mul_le_mul_right 39000 hS1)
      have hs := Nat.add_le_add ha hb
      rw [← Nat.mul_add S] at hs
      have hRe : (((N_xc + 1) * (9000 + 2000) + 2 * 9000 + 5000) + (400 * 1 + 1000) + 7 + 5) +
          7 + 2 =
          (N_xc + 1) * 11000 + (2 * 9000 + 5000 + (400 * 1 + 1000) + 7 + 5 + 7 + 2) := by omega
      rw [hRe]
      exact Nat.le_trans hs (Nat.mul_le_mul_left S (Nat.le_of_ble_eq_true rfl))
    have hS9 : S ≤ S ^ 9 := by
      have hRest : 1 ≤ S * S * S * S * S * S * S * S :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hS1) hS1) hS1) hS1) hS1
      have hm := Nat.mul_le_mul_left S hRest
      rw [Nat.mul_one] at hm
      have hPow : S ^ 9 = S * (S * S * S * S * S * S * S * S) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      rw [hPow]; exact hm
    exact Nat.le_trans h1 (Nat.mul_le_mul hS9 (Nat.le_of_ble_eq_true rfl))

/-- Body polynomial envelope for `T12BasicAx.bitNotTop`. -/
def t12BitNotTopBodyPoly {ctx : Nat} (c x : PV1Term false ctx) : PolyBound :=
  let wS := (((PolyBound.const 2).mul (termBitPoly c)).add (termBitPoly x)).add (PolyBound.const 10)
  let cS := ((PolyBound.const 4).mul (termCongrPoly c)).add
    ((PolyBound.const 4).mul (termCongrPoly x))
  let w6 := ((wS.mul wS).mul (wS.mul wS)).mul (wS.mul wS)
  let w11 := w6.mul ((wS.mul wS).mul ((wS.mul wS).mul wS))
  (cS.add ((PolyBound.const 8000000000).mul w11)).add (PolyBound.const 500000)

/-- Full polynomial envelope for `T12BasicAx.bitNotTop`. -/
def t12BitNotTopPoly {ctx : Nat} (c x : PV1Term false ctx) : PolyBound :=
  impConjLeWrapperPoly (proveEqPoly (t12BitNotTopBodyPoly c x) x zeroTerm)
    x c (onesLenTerm c) (bitNotLenTerm c x) x zeroTerm

/-- Pure `Nat` budget bound for `g1StarB_t12_bitNotTop` (isolated from circuit definitions). -/
private theorem t12_bitNotTop_body_arith (Cc Cx Wc Wx S Ctot Out : Nat)
    (hS : 2 * Wc + Wx + 10 ≤ S) (hC : 4 * Cc + 4 * Cx ≤ Ctot)
    (hOut : Ctot + 8000000000 *
      ((S * S * (S * S) * (S * S)) * (S * S * (S * S * S))) + 500000 ≤ Out) :
    let P_bit := (Wc + 1) * (((2 * Wc + Wx + 8) ^ 9 * 6000000000) + 4 * Wc + 10) +
      (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100
    Cx + (Cc + (Cc + (Cx +
      (1400 + ((32 + Wx + 7 * Wx) +
        (Wx * ((P_bit + 10) + 7 + 2) + (P_bit + 10) + 1)) + 1 + 7) +
      8 * Wx) + 8 * Wc) + 8 * Wc) + 8 * Wx ≤ Out := by
  dsimp only
  let S0 := 2 * Wc + Wx + 8
  let P_bit := (Wc + 1) * ((S0 ^ 9 * 6000000000) + 4 * Wc + 10) +
    (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100
  have hS10 : 10 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hS0S : S0 ≤ S := by dsimp only [S0]; omega
  have hWx1S : Wx + 1 ≤ S := by omega
  have hWc1S : Wc + 1 ≤ S := by omega
  let P9S := S * S * (S * S) * (S * S) * (S * S * S)
  let P11 := (S * S * (S * S) * (S * S)) * (S * S * (S * S * S))
  have hP9 : S0 ^ 9 ≤ P9S := by
    have hPow : S0 ^ 9 = S0 * S0 * (S0 * S0) * (S0 * S0) * (S0 * S0 * S0) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hPow]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul hS0S hS0S) (Nat.mul_le_mul hS0S hS0S))
        (Nat.mul_le_mul hS0S hS0S))
      (Nat.mul_le_mul (Nat.mul_le_mul hS0S hS0S) hS0S)
  have hP9S_ge_S3 : S * S * S ≤ P9S := by
    have hR : 1 ≤ S * S * (S * S) * (S * S) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) (Nat.mul_pos hS1 hS1)) (Nat.mul_pos hS1 hS1)
    have hm := Nat.mul_le_mul hR (Nat.le_refl (S * (S * S)))
    rw [Nat.one_mul] at hm
    dsimp only [P9S]; simpa only [Nat.mul_assoc] using hm
  have hBr : (P_bit + 10) + 7 + 2 ≤ S * (P9S * 7000000000) := by
    have hInner1 : S0 ^ 9 * 6000000000 + 4 * Wc + 10 ≤ P9S * 6500000000 := by
      have ha : S0 ^ 9 * 6000000000 ≤ P9S * 6000000000 := Nat.mul_le_mul_right _ hP9
      have hb : 4 * Wc + 10 ≤ P9S * 500000000 := by
        have hLin : 4 * Wc + 10 ≤ S * S * S * 10 := by
          have hSS : 1 ≤ S * S := Nat.mul_pos hS1 hS1
          have hm := Nat.mul_le_mul (by omega : 4 * Wc + 10 ≤ S * 10) hSS
          simpa only [Nat.mul_one, Nat.mul_assoc, Nat.mul_comm 10] using hm
        exact Nat.le_trans hLin (Nat.mul_le_mul hP9S_ge_S3 (Nat.le_of_ble_eq_true rfl))
      have hs := Nat.add_le_add ha hb
      rw [← Nat.mul_add P9S] at hs
      have hRe : S0 ^ 9 * 6000000000 + 4 * Wc + 10 =
          S0 ^ 9 * 6000000000 + (4 * Wc + 10) := by omega
      rw [hRe]
      exact Nat.le_trans hs (Nat.mul_le_mul_left P9S (Nat.le_of_ble_eq_true rfl))
    have hPart1 : (Wc + 1) * (S0 ^ 9 * 6000000000 + 4 * Wc + 10) ≤ S * (P9S * 6500000000) :=
      Nat.mul_le_mul hWc1S hInner1
    have hPart2 : (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 119 ≤ S * (P9S * 500000000) := by
      have hC3 : (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) ≤ S * (S * S * 6000) := by
        have hm := Nat.mul_le_mul hWc1S (Nat.mul_le_mul (Nat.mul_le_mul_left 6000 hWc1S) hWc1S)
        have hComm : 6000 * S * S = S * S * 6000 := by
          rw [Nat.mul_assoc 6000 S S, Nat.mul_comm 6000 (S * S)]
        rw [hComm] at hm; exact hm
      have hS_P9 : S * S ≤ P9S :=
        Nat.le_trans (by
          have hm := Nat.mul_le_mul_left (S * S) hS1
          rwa [Nat.mul_one] at hm) hP9S_ge_S3
      have hSub2 : S * (S * S * 6000) + 119 ≤ S * (P9S * 500000000) := by
        have ha : S * (S * S * 6000) ≤ S * (P9S * 100000) :=
          Nat.mul_le_mul_left S (Nat.mul_le_mul hS_P9 (Nat.le_of_ble_eq_true rfl))
        have hb : 119 ≤ S * (P9S * 100000) := by
          have hSP9 : 1 ≤ S * P9S :=
            Nat.mul_pos hS1 (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hP9S_ge_S3)
          have hm := Nat.mul_le_mul_right 100000 hSP9
          rw [Nat.one_mul, Nat.mul_assoc] at hm
          exact Nat.le_trans (Nat.le_of_ble_eq_true rfl) hm
        have hs := Nat.add_le_add ha hb
        rw [← Nat.mul_add S, ← Nat.mul_add P9S] at hs
        exact Nat.le_trans hs
          (Nat.mul_le_mul_left S (Nat.mul_le_mul_left P9S (Nat.le_of_ble_eq_true rfl)))
      exact Nat.le_trans (Nat.add_le_add_right hC3 119) hSub2
    have hRe : (P_bit + 10) + 7 + 2 =
        (Wc + 1) * (S0 ^ 9 * 6000000000 + 4 * Wc + 10) +
        ((Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 119) := by
      dsimp only [P_bit]; omega
    rw [hRe]
    have hs := Nat.add_le_add hPart1 hPart2
    rw [← Nat.mul_add S, ← Nat.mul_add P9S] at hs
    exact hs
  have hWxBr : Wx * ((P_bit + 10) + 7 + 2) + (P_bit + 10) + 1 ≤ P11 * 7000000000 := by
    have h1 : Wx * ((P_bit + 10) + 7 + 2) + (P_bit + 10) + 1 ≤
        (Wx + 1) * ((P_bit + 10) + 7 + 2) := by
      rw [Nat.add_mul Wx 1, Nat.one_mul]
      omega
    have hm := Nat.mul_le_mul hWx1S hBr
    have hEqP : S * (S * (P9S * 7000000000)) = P11 * 7000000000 := by
      dsimp only [P11, P9S]; simp only [Nat.mul_assoc]
    rw [hEqP] at hm
    exact Nat.le_trans h1 hm
  have hRem : 50 * Wx + 40 * Wc + 40 * Wc + 40 * Wx + 25000 ≤ P11 * 1000000000 := by
    have hLin : 50 * Wx + 40 * Wc + 40 * Wc + 40 * Wx ≤ S * 120 := by omega
    have hS_P11 : S ≤ P11 := by
      have hR : 1 ≤ S * (S * S) * (S * S) * (S * S * (S * S * S)) :=
        Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos hS1 (Nat.mul_pos hS1 hS1)) (Nat.mul_pos hS1 hS1))
          (Nat.mul_pos (Nat.mul_pos hS1 hS1) (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1))
      have hm := Nat.mul_le_mul_left S hR
      rw [Nat.mul_one] at hm
      dsimp only [P11]; simpa only [Nat.mul_assoc] using hm
    have hP11_pos : 1 ≤ P11 := Nat.le_trans hS1 hS_P11
    have ha : 50 * Wx + 40 * Wc + 40 * Wc + 40 * Wx ≤ P11 * 100000 :=
      Nat.le_trans hLin (Nat.mul_le_mul hS_P11 (Nat.le_of_ble_eq_true rfl))
    have hb : 25000 ≤ P11 * 100000 := by
      have hm := Nat.mul_le_mul_right 100000 hP11_pos
      rw [Nat.one_mul] at hm
      exact Nat.le_trans (Nat.le_of_ble_eq_true rfl) hm
    have hs := Nat.add_le_add ha hb
    rw [← Nat.mul_add P11] at hs
    exact Nat.le_trans hs (Nat.mul_le_mul_left P11 (Nat.le_of_ble_eq_true rfl))
  have hCombine : Cx + (Cc + (Cc + (Cx +
      (1400 + ((32 + Wx + 7 * Wx) +
        (Wx * ((P_bit + 10) + 7 + 2) + (P_bit + 10) + 1)) + 1 + 7) +
      8 * Wx) + 8 * Wc) + 8 * Wc) + 8 * Wx ≤
      (2 * Cc + 2 * Cx) +
      (Wx * ((P_bit + 10) + 7 + 2) + (P_bit + 10) + 1) +
      (50 * Wx + 40 * Wc + 40 * Wc + 40 * Wx + 25000) := by
    clear hWxBr hRem hBr hP9 hP9S_ge_S3 hC hOut hS hS1 hS10 hS0S hWx1S hWc1S
    have hPure : ∀ (Cc Cx Wc Wx Z : Nat),
        Cx + (Cc + (Cc + (Cx +
          (1400 + ((32 + Wx + 7 * Wx) + Z) + 1 + 7) +
          8 * Wx) + 8 * Wc) + 8 * Wc) + 8 * Wx ≤
          (2 * Cc + 2 * Cx) + Z + (50 * Wx + 40 * Wc + 40 * Wc + 40 * Wx + 25000) := by
      intros; omega
    exact hPure Cc Cx Wc Wx _
  have hTotP11 : (Wx * ((P_bit + 10) + 7 + 2) + (P_bit + 10) + 1) +
      (50 * Wx + 40 * Wc + 40 * Wc + 40 * Wx + 25000) ≤
      8000000000 * P11 := by
    have hs := Nat.add_le_add hWxBr hRem
    rw [← Nat.mul_add P11, Nat.mul_comm P11] at hs
    exact hs
  have hC2 : 2 * Cc + 2 * Cx ≤ Ctot := by omega
  have hAll := Nat.add_le_add hC2 hTotP11
  rw [← Nat.add_assoc] at hAll
  exact Nat.le_trans hCombine (Nat.le_trans hAll (Nat.le_trans (Nat.le_add_right _ 500000) hOut))

/-- `G_1^*` compilation of `T12BasicAx.bitNotTop`: `(x ≤ c ∧ onesLen(c) ≤ ~c(x)) → x = 0`. -/
def g1StarB_t12_bitNotTop {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (c x : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.conj (.le x c) (.le (onesLenTerm c) (bitNotLenTerm c x))) (.eq x zeroTerm)) :: Δ)
      (polyCost ((t12BitNotTopPoly c x).eval M) Γ Δ) :=
  g1StarB_proveImpConjLeEqR env hA hM x c (onesLenTerm c) (bitNotLenTerm c x) x zeroTerm
    (t12BitNotTopBodyPoly c x) Γ Δ
    (fun bA bB bR {Γ' Δ'} B' hOutA hOutB hDefA hDefB hDefR dB => by
      let Wc := termWidth m c
      let Wx := termWidth m x
      let cTotA := (compileLeCircuit m env x c).1
      let cTotB := (compileLeCircuit m env (onesLenTerm c) (bitNotLenTerm c x)).1
      let cTotR := (compileEqCircuit m env x zeroTerm).1
      -- Unpack `bA` (`x ≤ c`)
      let rXA := compileTerm QCircuit.empty m env x
      let rCA := compileTerm rXA.circuit m env c
      let rLeA := addBvLeFlex rCA.circuit rXA.wires rCA.wires
        (fun j => Nat.lt_of_lt_of_le (rXA.lt j) (rXA.circuit.size_le_of_extends rCA.ext)) rCA.lt
      have eCA : rCA.circuit.Extends cTotA := rCA.circuit.extends_of_logicExtends rLeA.ext
      have eXA : rXA.circuit.Extends cTotA := rXA.circuit.extends_trans rCA.ext eCA
      -- Unpack `bB` (`onesLen(c) ≤ bitNotLen(c, x)`)
      let rOnesOutB := compileTerm QCircuit.empty m env (onesLenTerm c)
      let rBNOutB := compileTerm rOnesOutB.circuit m env (bitNotLenTerm c x)
      let rLeB := addBvLeFlex rBNOutB.circuit rOnesOutB.wires rBNOutB.wires
        (fun j => Nat.lt_of_lt_of_le (rOnesOutB.lt j)
          (rOnesOutB.circuit.size_le_of_extends rBNOutB.ext)) rBNOutB.lt
      have eBNOutB : rBNOutB.circuit.Extends cTotB := rBNOutB.circuit.extends_of_logicExtends rLeB.ext
      have eOnesOutB : rOnesOutB.circuit.Extends cTotB :=
        rOnesOutB.circuit.extends_trans rBNOutB.ext eBNOutB
      let stepOnes := fun (j : Fin 1) (c' : QCircuit) => compileTerm c' m env ((fun _ : Fin 1 => c) j)
      let rArgsOnes := compileTermFam QCircuit.empty stepOnes
      let rOnesF := compileFunc rArgsOnes.circuit (onesLenFunc (b := false)) rArgsOnes.wires rArgsOnes.lt
      have eOnesF : rOnesF.circuit.Extends cTotB := eOnesOutB
      have eArgsOnes : rArgsOnes.circuit.Extends cTotB :=
        rArgsOnes.circuit.extends_trans (rArgsOnes.circuit.extends_of_logicExtends rOnesF.ext) eOnesF
      have hProjOnes := compileTermFam_proj_spec QCircuit.empty stepOnes 0
      let rCB1 := compileTerm (compileTermFam_start QCircuit.empty stepOnes 0) m env c
      have eCB1 : rCB1.circuit.Extends cTotB := rCB1.circuit.extends_trans hProjOnes.1 eArgsOnes
      have hCB1Eq : rArgsOnes.wires 0 = rCB1.wires := hProjOnes.2
      let stepBN := fun (j : Fin 2) (c' : QCircuit) => compileTerm c' m env (vec2 c x j)
      let rArgsBN := compileTermFam rOnesOutB.circuit stepBN
      let rBNF := compileFunc rArgsBN.circuit (bitNotLenPV1 (b := false)) rArgsBN.wires rArgsBN.lt
      have eBNF : rBNF.circuit.Extends cTotB := eBNOutB
      have eArgsBN : rArgsBN.circuit.Extends cTotB :=
        rArgsBN.circuit.extends_trans (rArgsBN.circuit.extends_of_logicExtends rBNF.ext) eBNF
      have hProjBN0 := compileTermFam_proj_spec rOnesOutB.circuit stepBN 0
      have hProjBN1 := compileTermFam_proj_spec rOnesOutB.circuit stepBN 1
      let rCB2 := compileTerm (compileTermFam_start rOnesOutB.circuit stepBN 0) m env c
      let rXB2 := compileTerm (compileTermFam_start rOnesOutB.circuit stepBN 1) m env x
      have eCB2 : rCB2.circuit.Extends cTotB := rCB2.circuit.extends_trans hProjBN0.1 eArgsBN
      have eXB2 : rXB2.circuit.Extends cTotB := rXB2.circuit.extends_trans hProjBN1.1 eArgsBN
      have hCB2Eq : rArgsBN.wires 0 = rCB2.wires := hProjBN0.2
      have hXB2Eq : rArgsBN.wires 1 = rXB2.wires := hProjBN1.2
      -- Unpack `bR` (`x = zeroTerm`)
      let rXR := compileTerm QCircuit.empty m env x
      let rZR := compileTerm rXR.circuit m env zeroTerm
      let rEqR := addBvEqFlex rZR.circuit rXR.wires rZR.wires
        (fun j => Nat.lt_of_lt_of_le (rXR.lt j) (rXR.circuit.size_le_of_extends rZR.ext)) rZR.lt
      have eZR : rZR.circuit.Extends cTotR := rZR.circuit.extends_of_logicExtends rEqR.ext
      have eXR : rXR.circuit.Extends cTotR := rXR.circuit.extends_trans rZR.ext eZR
      -- Bit-vectors
      let xAV := circuitBitVec bA rXA.wires
      let cAV := circuitBitVec bA rCA.wires
      let xRV := circuitBitVec bR rXR.wires
      let zRV := circuitBitVec bR rZR.wires
      have hxA := bitVecAtom_circuitBitVec bA rXA.wires
      have hcA := bitVecAtom_circuitBitVec bA rCA.wires
      have hxR := bitVecAtom_circuitBitVec bR rXR.wires
      have hzR := bitVecAtom_circuitBitVec bR rZR.wires
      have hWOnes : termWidth m (onesLenTerm c) = Wc + 1 := by
        dsimp only [onesLenTerm, termWidth, onesLenFunc, funcOutWidth, Wc]
        exact nat_zero_max (termWidth m c + 1)
      have hWBN : termWidth m (bitNotLenTerm c x) = Wc + 1 := by
        dsimp only [bitNotLenTerm, termWidth, bitNotLenPV1, funcOutWidth, onesLenFunc, vec3, vec2,
          vec1, Wc]
        rw [nat_zero_max, nat_zero_max]; rfl
      have hNOnes : Nat.max (termWidth m (onesLenTerm c)) (termWidth m (bitNotLenTerm c x)) ≤
          Wc + 1 := by
        rw [hWOnes, hWBN, nat_max_self]
      have hWZ : termWidth m (zeroTerm (ctx := ctx)) = 0 := rfl
      have hMaxXZ : Nat.max Wx (termWidth m (zeroTerm (ctx := ctx))) = Wx := by
        rw [hWZ]; exact Nat.max_eq_left (Nat.zero_le Wx)
      -- Synchronized context
      let Γ1 := bvEqList xRV xAV ++ Γ'
      let Γ2 := bvEqList cAV (circuitBitVec bB (rArgsOnes.wires 0)) ++ Γ1
      let Γ3 := bvEqList cAV (circuitBitVec bB (rArgsBN.wires 0)) ++ Γ2
      let Γ4 := bvEqList xAV (circuitBitVec bB (rArgsBN.wires 1)) ++ Γ3
      let Γ5 := qIff .bot .bot :: Γ4
      have s01 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have s02 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (s01 _ h)
      have s03 : ∀ a ∈ Γ', a ∈ Γ3 := fun _ h => List.mem_append_right _ (s02 _ h)
      have s04 : ∀ a ∈ Γ', a ∈ Γ4 := fun _ h => List.mem_append_right _ (s03 _ h)
      have s05 : ∀ a ∈ Γ', a ∈ Γ5 := fun _ h => List.mem_cons_of_mem _ (s04 _ h)
      -- Accumulate `bvBitEq xRV zRV k` over `k < Wx`
      let F_eq := bvBitEq xRV zRV
      let P_bit := (Wc + 1) * (((2 * Wc + Wx + 8) ^ 9 * 6000000000) + 4 * Wc + 10) +
        (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100
      have hLen05 : Γ'.length ≤ Γ5.length ∧ qListSize Γ' ≤ qListSize Γ5 := by
        simp only [Γ5, Γ4, Γ3, Γ2, Γ1, List.length_cons, List.length_append, qListSize,
          qListSize_append]
        exact ⟨by omega, by omega⟩
      let dB5 := (dB.castL (by
        dsimp only [bvEqList, bvEqListN]
        rw [hMaxXZ])).weakenSubLPolyBase (K := Wx) (Q := 7 * Wx) s05 hLen05.1 hLen05.2
        (Nat.le_of_eq (accumList_length F_eq Wx))
        (by
          have hq := qListSize_accumList_le F_eq 7 Wx
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq hxR hzR k))
          simpa only [Nat.mul_comm] using hq)
      let dAcc0 := g0StarBAccumCuts F_eq (fun k => isQFree_bvBitEq hxR hzR k) (P_bit + 10) 7 _ Wx
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq hxR hzR k))
        (fun k hk => by
          let Γk := accumList F_eq k ++ Γ5
          have subK : ∀ a ∈ Γ5, a ∈ Γk := fun _ h => List.mem_append_right _ h
          let chXC := leChain_compileLe m env x c (Nat.max Wx Wc + 1) (Nat.le_succ _) bA Γk
            (fun φ hφ => subK _ (s05 _ (hDefA φ hφ)))
          have hXCTop : chXC.wire (Nat.max Wx Wc + 1) ∈ Γk := by
            rw [leChain_compileLe_wire_top m env x c (Nat.max Wx Wc + 1) (Nat.le_succ _) bA Γk
              (fun φ hφ => subK _ (s05 _ (hDefA φ hφ)))]
            exact subK _ (s05 _ hOutA)
          let chOBRaw := leChain_compileLe m env (onesLenTerm c) (bitNotLenTerm c x) (Wc + 1)
            hNOnes bB Γk (fun φ hφ => subK _ (s05 _ (hDefB φ hφ)))
          have hOBTop : chOBRaw.wire (Wc + 1) ∈ Γk := by
            rw [leChain_compileLe_wire_top m env (onesLenTerm c) (bitNotLenTerm c x) (Wc + 1)
              hNOnes bB Γk (fun φ hφ => subK _ (s05 _ (hDefB φ hφ)))]
            exact subK _ (s05 _ hOutB)
          let runBit := fun (L : Nat) (hL : L ≤ Wc) {ΓL : List QForm}
              (hSubL : ∀ a ∈ Γk, a ∈ ΓL)
              (hHi : ∀ j, L ≤ j → j < Wc → qIff (bitAt cAV j) .bot ∈ ΓL)
              (hTop : ∀ (hPos : 0 < L), qIff (bitAt cAV (L - 1)) .top ∈ ΓL) =>
            (g0StarB_bitNotTop_bit_at_L (ws2 := fun i => termWidth m (vec2 c x i)) (zRV := zRV)
              rArgsOnes.wires rArgsOnes.lt eOnesF
              rArgsBN.wires rArgsBN.lt eBNF hcA hxA hxR hzR
              (hSubL _ (subK _ List.mem_cons_self))
              (fun φ hφ => hSubL _ (subK _ (s05 _ (hDefB φ hφ))))
              (chXC.lift hSubL) (hSubL _ hXCTop) (chOBRaw.lift hSubL) (hSubL _ hOBTop)
              (fun j hj => hSubL _ (subK _ (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_append_right _ (List.mem_append_left _
                  (mem_accumList_of_lt (bvBitEq cAV (circuitBitVec bB (rArgsOnes.wires 0))) hj)))))))
              (fun j hj => hSubL _ (subK _ (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_append_left _
                  (mem_accumList_of_lt (bvBitEq cAV (circuitBitVec bB (rArgsBN.wires 0))) hj))))))
              (fun j hj => hSubL _ (subK _ (List.mem_cons_of_mem _ (List.mem_append_left _
                (mem_accumList_of_lt (bvBitEq xAV (circuitBitVec bB (rArgsBN.wires 1))) hj)))))
              (fun j hj => hSubL _ (subK _ (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
                  (mem_accumList_of_lt (bvBitEq xRV xAV) hj))))))))
              L hL hHi hTop k hk).mono (polyCost_mono_consR _ ΓL Δ' (F_eq k))
          let dCases := gStarB_highestBit_cases (r := 0) hcA (Γ := Γk) (Δ := F_eq k :: Δ')
            (fun {ΓL} hSubL hZeroC =>
              runBit 0 (Nat.zero_le Wc) hSubL (fun j _ hjW => hZeroC j hjW) (fun hPos => nomatch hPos))
            (fun m0 hm0 {ΓL} hSubL hTopm0 hHi0 =>
              runBit (m0 + 1) (Nat.succ_le_of_lt hm0) hSubL
                (fun j hLj hjW => hHi0 j (by omega) hjW)
                (fun _ => by simpa only [Nat.add_sub_cancel] using hTopm0))
          have hDrop : P_bit + 7 + 2 ≤ P_bit + 10 := by
            rw [Nat.add_assoc P_bit 7 2]
            exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) P_bit
          exact (dCases.dropRPoly (R := F_eq k) (Rsz := 7)
            (Nat.le_of_eq (qSize_bvBitEq hxR hzR k))).mono (polyCost_mono hDrop Γk Δ'))
        dB5
      let dAcc : GStarBounded 0 Γ5 Δ'
          (B' + polyCost
            ((32 + Wx + 7 * Wx) + (Wx * ((P_bit + 10) + 7 + 2) + (P_bit + 10) + 1)) Γ5 Δ') :=
        dAcc0.mono (by
          rw [Nat.add_assoc B']
          exact Nat.add_le_add_left (polyCost_add_self Γ5 Δ') B')
      let d5 := g0StarB_seq_ctx (E₁ := [qIff .bot .bot]) (K₁ := 1) (Q₁ := 7) (Nat.le_refl 1)
        (by dsimp only [qListSize, qIff, qSize]; decide)
        (fun _ dB0 => g0StarB_cut_botIff dB0) dAcc
      let d4 := g0StarB_seq_bvEq hxA (bitVecAtom_circuitBitVec bB (rArgsBN.wires 1))
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXA eXB2 B
          (fun φ hφ => s03 _ (hDefA φ hφ)) (fun φ hφ => s03 _ (hDefB φ hφ))
          (dB0.castL (congrArg (fun w => bvEqList xAV (circuitBitVec bB w) ++ Γ3) hXB2Eq.symm))) d5
      let d3 := g0StarB_seq_bvEq hcA (bitVecAtom_circuitBitVec bB (rArgsBN.wires 0))
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr c env hA M hM eCA eCB2 B
          (fun φ hφ => s02 _ (hDefA φ hφ)) (fun φ hφ => s02 _ (hDefB φ hφ))
          (dB0.castL (congrArg (fun w => bvEqList cAV (circuitBitVec bB w) ++ Γ2) hCB2Eq.symm))) d4
      let d2 := g0StarB_seq_bvEq hcA (bitVecAtom_circuitBitVec bB (rArgsOnes.wires 0))
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr c env hA M hM eCA eCB1 B
          (fun φ hφ => s01 _ (hDefA φ hφ)) (fun φ hφ => s01 _ (hDefB φ hφ))
          (dB0.castL (congrArg (fun w => bvEqList cAV (circuitBitVec bB w) ++ Γ1) hCB1Eq.symm))) d3
      let d1 := g0StarB_seq_bvEq hxR hxA
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXR eXA B hDefR hDefA dB0) d2
      refine d1.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
      have hWsOnes0 : termWidth m ((fun _ : Fin 1 => c) 0) = Wc := rfl
      have hWsBN0 : termWidth m (vec2 c x 0) = Wc := rfl
      have hWsBN1 : termWidth m (vec2 c x 1) = Wx := rfl
      have hTx : termWidth m x = Wx := rfl
      rw [hWsOnes0, hWsBN0, hWsBN1, hTx]
      simp only [Nat.max_self]
      clear d1 d2 d3 d4 d5 dAcc dAcc0 dB5
      have hWcM : Wc ≤ (termBitPoly c).eval M :=
        Nat.le_trans (termWidth_le_poly m c) ((termBitPoly c).eval_mono hM)
      have hWxM : Wx ≤ (termBitPoly x).eval M :=
        Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
      let wS := (((PolyBound.const 2).mul (termBitPoly c)).add (termBitPoly x)).add
        (PolyBound.const 10)
      let cS := ((PolyBound.const 4).mul (termCongrPoly c)).add
        ((PolyBound.const 4).mul (termCongrPoly x))
      let w6 := ((wS.mul wS).mul (wS.mul wS)).mul (wS.mul wS)
      let w11 := w6.mul ((wS.mul wS).mul ((wS.mul wS).mul wS))
      have hwS : 2 * Wc + Wx + 10 ≤ wS.eval M := by
        have hm2 := PolyBound.eval_mul (PolyBound.const 2) (termBitPoly c) M
        have ha1 := PolyBound.le_eval_add ((PolyBound.const 2).mul (termBitPoly c))
          (termBitPoly x) M
        have ha2 := PolyBound.le_eval_add
          (((PolyBound.const 2).mul (termBitPoly c)).add (termBitPoly x)) (PolyBound.const 10) M
        rw [PolyBound.eval_const] at hm2 ha2
        dsimp only [wS]; omega
      have hcS : 4 * (termCongrPoly c).eval M + 4 * (termCongrPoly x).eval M ≤ cS.eval M := by
        have hmC := PolyBound.eval_mul (PolyBound.const 4) (termCongrPoly c) M
        have hmX := PolyBound.eval_mul (PolyBound.const 4) (termCongrPoly x) M
        have ha := PolyBound.le_eval_add ((PolyBound.const 4).mul (termCongrPoly c))
          ((PolyBound.const 4).mul (termCongrPoly x)) M
        rw [PolyBound.eval_const] at hmC hmX
        dsimp only [cS]; omega
      have hw11Eq : w11.eval M =
          ((wS.eval M * wS.eval M * (wS.eval M * wS.eval M)) * (wS.eval M * wS.eval M)) *
            ((wS.eval M * wS.eval M) * ((wS.eval M * wS.eval M) * wS.eval M)) := by
        dsimp only [w11, w6]; simp only [PolyBound.eval_mul]
      have haOut1 := PolyBound.le_eval_add cS ((PolyBound.const 8000000000).mul w11) M
      have haOut2 := PolyBound.le_eval_add (cS.add ((PolyBound.const 8000000000).mul w11))
        (PolyBound.const 500000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const, hw11Eq] at haOut1
      rw [PolyBound.eval_const] at haOut2
      exact t12_bitNotTop_body_arith ((termCongrPoly c).eval M) ((termCongrPoly x).eval M) Wc Wx
        (wS.eval M) (cS.eval M) ((t12BitNotTopBodyPoly c x).eval M)
        hwS hcS (by
          dsimp only [t12BitNotTopBodyPoly, w11, w6, wS, cS] at haOut1 haOut2 ⊢
          omega))

/-! ## Section 3: Propositional `G_1^*` Compilation of `T12BasicAx.bitNotStep` -/

/-- Pure `PolyBound` helper `p.eval M + 70 ≤ (p.add (.const 80)).eval M` with zero `let` unfolding. -/
private theorem poly_add_80_ge (p : PolyBound) (M : Nat) :
    p.eval M + 70 ≤ (p.add (PolyBound.const 80)).eval M := by
  have h := PolyBound.le_eval_add p (PolyBound.const 80) M
  simp only [PolyBound.eval_const] at h
  omega

/-- Structural `G_1^*` sequent combinator splitting `(A ∧ (B ∧ C)) → (D ∧ E)` into `B, A ⊢ D`
and `B, C, A ⊢ E` with zero formula-size overhead. -/
private def g1StarB_impConj3_andR {Γ Δ : List QForm} {P₁ P₂ : Nat} (A B C D E : QForm)
    (d₁ : ∀ {Δ' : List QForm},
      GStarBounded 1 (B :: A :: Γ) (D :: Δ') (polyCost P₁ (B :: A :: Γ) (D :: Δ')))
    (d₂ : ∀ {Δ' : List QForm},
      GStarBounded 1 (B :: C :: A :: Γ) (E :: Δ') (polyCost P₂ (B :: C :: A :: Γ) (E :: Δ'))) :
    GStarBounded 1 Γ (.imp (.and A (.and B C)) (.and D E) :: Δ)
      (polyCost (P₁ + P₂ + 20) Γ (.imp (.and A (.and B C)) (.and D E) :: Δ)) := by
  let d1W := gStarB_exchangeL0 C B (gStarB_weakenL_poly C (d₁ (Δ' := Δ)))
  let dAndR := gStarB_andR_poly D E d1W (d₂ (Δ' := Δ))
  let dAndBC := gStarB_andL_poly2 B C dAndR
  let dEx := gStarB_exchangeL0 (.and B C) A dAndBC
  let dAndA := gStarB_andL_poly2 A (.and B C) dEx
  let dImp := gStarB_impR_poly2 (.and A (.and B C)) (.and D E) dAndA
  exact dImp.mono (polyCost_mono (by omega) Γ _)

/-- Polynomial envelope for unpacking 2 left `.le` hypotheses around `proveLePoly pBody r₁ r₂`. -/
def unpack2LeProveLePoly {ctx : Nat} (pBody : PolyBound)
    (b₁ b₂ a₁ a₂ r₁ r₂ : PV1Term false ctx) : PolyBound :=
  let pR := proveLePoly pBody r₁ r₂
  let pA := (unpackAtomPoly pR a₁ a₂).add (PolyBound.const 40)
  unpackAtomPoly pA b₁ b₂

/-- Unpack `B = (b₁ ≤ b₂)` and `A = (a₁ ≤ a₂)` on the left and `R = (r₁ ≤ r₂)` on the right in `G_1^*`. -/
private def g1StarB_unpack2Le_proveLeR_g1 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (b₁ b₂ a₁ a₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (bB bA bR : Nat) {Γ' Δ' : List QForm},
      (∀ x ∈ Γ, x ∈ Γ') →
      .fvar (bB + (compileLeCircuit m env b₁ b₂).2) ∈ Γ' →
      .fvar (bA + (compileLeCircuit m env a₁ a₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env b₁ b₂).1 bB, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env a₁ a₂).1 bA, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 1 Γ' (.fvar (bR + (compileLeCircuit m env r₁ r₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1
      (translateBussFormPol false m env (.le b₁ b₂) ::
        translateBussFormPol false m env (.le a₁ a₂) :: Γ)
      (translateBussFormPol true m env (.le r₁ r₂) :: Δ)
      (polyCost ((unpack2LeProveLePoly pBody b₁ b₂ a₁ a₂ r₁ r₂).eval M)
        (translateBussFormPol false m env (.le b₁ b₂) ::
          translateBussFormPol false m env (.le a₁ a₂) :: Γ)
        (translateBussFormPol true m env (.le r₁ r₂) :: Δ)) := by
  let A := translateBussFormPol false m env (.le a₁ a₂)
  let Goal := translateBussFormPol true m env (.le r₁ r₂)
  let cB := (compileLeCircuit m env b₁ b₂).1
  let wB := (compileLeCircuit m env b₁ b₂).2
  let cA := (compileLeCircuit m env a₁ a₂).1
  let wA := (compileLeCircuit m env a₁ a₂).2
  let bB := freshBase cB (A :: Γ) (Goal :: Δ)
  let EB := QForm.fvar (bB + wB) :: circuitDefList cB bB
  let bA := freshBase cA (EB ++ Γ) (Goal :: Δ)
  let dIn := (g1StarB_proveLeR_g1 env hA hM r₁ r₂ pBody
    (.fvar (bA + wA) :: (circuitDefList cA bA ++ (EB ++ Γ))) Δ
    (fun bR {_ _} hSub hDefR =>
      hBody bB bA bR
        (fun x hx => hSub x (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ hx))))
        (hSub _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ List.mem_cons_self))))
        (hSub _ List.mem_cons_self)
        (fun _ hφ => hSub _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_cons_of_mem _ hφ)))))
        (fun _ hφ => hSub _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR)).mono (polyCost_mono_consR _ _ Δ Goal)
  let dUnA := g1StarB_unpackLeFalseL env hA hM a₁ a₂ (proveLePoly pBody r₁ r₂)
    (EB ++ Γ) (Goal :: Δ) dIn
  let dPull := (dUnA.pullMidLPoly EB A).mono
    (polyCost_mono (poly_add_40_ge (unpackAtomPoly (proveLePoly pBody r₁ r₂) a₁ a₂) M)
      (EB ++ (A :: Γ)) (Goal :: Δ))
  exact g1StarB_unpackLeFalseL env hA hM b₁ b₂
    ((unpackAtomPoly (proveLePoly pBody r₁ r₂) a₁ a₂).add (PolyBound.const 40))
    (A :: Γ) (Goal :: Δ) dPull

/-- Polynomial envelope for unpacking 3 left `.le` hypotheses around `proveLePoly pBody r₁ r₂`. -/
def unpack3LeProveLePoly {ctx : Nat} (pBody : PolyBound)
    (b₁ b₂ c₁ c₂ a₁ a₂ r₁ r₂ : PV1Term false ctx) : PolyBound :=
  let p2 := (unpack2LeProveLePoly pBody c₁ c₂ a₁ a₂ r₁ r₂).add (PolyBound.const 80)
  unpackAtomPoly p2 b₁ b₂

/-- Unpack `B = (b₁ ≤ b₂)`, `C = (c₁ ≤ c₂)`, and `A = (a₁ ≤ a₂)` on the left and `R = (r₁ ≤ r₂)`
on the right in `G_1^*`. -/
private def g1StarB_unpack3Le_proveLeR_g1 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (b₁ b₂ c₁ c₂ a₁ a₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (bB bC bA bR : Nat) {Γ' Δ' : List QForm},
      .fvar (bB + (compileLeCircuit m env b₁ b₂).2) ∈ Γ' →
      .fvar (bC + (compileLeCircuit m env c₁ c₂).2) ∈ Γ' →
      .fvar (bA + (compileLeCircuit m env a₁ a₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env b₁ b₂).1 bB, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env c₁ c₂).1 bC, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env a₁ a₂).1 bA, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 1 Γ' (.fvar (bR + (compileLeCircuit m env r₁ r₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1
      (translateBussFormPol false m env (.le b₁ b₂) ::
        translateBussFormPol false m env (.le c₁ c₂) ::
        translateBussFormPol false m env (.le a₁ a₂) :: Γ)
      (translateBussFormPol true m env (.le r₁ r₂) :: Δ)
      (polyCost ((unpack3LeProveLePoly pBody b₁ b₂ c₁ c₂ a₁ a₂ r₁ r₂).eval M)
        (translateBussFormPol false m env (.le b₁ b₂) ::
          translateBussFormPol false m env (.le c₁ c₂) ::
          translateBussFormPol false m env (.le a₁ a₂) :: Γ)
        (translateBussFormPol true m env (.le r₁ r₂) :: Δ)) := by
  let C := translateBussFormPol false m env (.le c₁ c₂)
  let A := translateBussFormPol false m env (.le a₁ a₂)
  let Goal := translateBussFormPol true m env (.le r₁ r₂)
  let cB := (compileLeCircuit m env b₁ b₂).1
  let wB := (compileLeCircuit m env b₁ b₂).2
  let bB := freshBase cB (C :: A :: Γ) (Goal :: Δ)
  let EB := QForm.fvar (bB + wB) :: circuitDefList cB bB
  let d2 := g1StarB_unpack2Le_proveLeR_g1 env hA hM c₁ c₂ a₁ a₂ r₁ r₂ pBody (EB ++ Γ) Δ
    (fun bC bA bR {_ _} hSubEB hOutC hOutA hDefC hDefA hDefR =>
      hBody bB bC bA bR
        (hSubEB _ (List.mem_append_left _ List.mem_cons_self))
        hOutC hOutA
        (fun _ hφ => hSubEB _ (List.mem_append_left _ (List.mem_cons_of_mem _ hφ)))
        hDefC hDefA hDefR)
  let dSwap := gStarB_exchangeL0 C A d2
  let dPullA := dSwap.pullMidLPoly (C :: EB) A
  let dPullC := (dPullA.pullMidLPoly EB C).mono
    (polyCost_mono
      (Nat.le_trans (by omega : (unpack2LeProveLePoly pBody c₁ c₂ a₁ a₂ r₁ r₂).eval M + 2 + 33 + 33 ≤
          (unpack2LeProveLePoly pBody c₁ c₂ a₁ a₂ r₁ r₂).eval M + 70)
        (poly_add_80_ge (unpack2LeProveLePoly pBody c₁ c₂ a₁ a₂ r₁ r₂) M))
      (EB ++ (C :: A :: Γ)) (Goal :: Δ))
  exact g1StarB_unpackLeFalseL env hA hM b₁ b₂
    ((unpack2LeProveLePoly pBody c₁ c₂ a₁ a₂ r₁ r₂).add (PolyBound.const 80))
    (C :: A :: Γ) (Goal :: Δ) dPullC

/-- Truth-table step `[ys, syx, (ys ∧ syx) → yx, xc, (yx ∧ xc) → yc] ⊢ yc` for `y ≤ c`. -/
private theorem leTrans2_chain_valid :
    boolSeqValidAll (k := 5)
      [.var 0, .var 1, .imp (.and (.var 0) (.var 1)) (.var 2),
       .var 3, .imp (.and (.var 2) (.var 3)) (.var 4)]
      [.var 4] = true := by
  decide

/-- Pure `G_0^*` combination of `y ≤ sy`, `sy ≤ x`, and `x ≤ c` into `y ≤ c`. -/
private def g0StarB_chain_y_le_c {Wy Wsy Wx Wc N P1 P2 P3 P4 P5 : Nat}
    {yBV : BitVecQ Wy} {syV : BitVecQ Wsy} {yV : BitVecQ Wy} {xV : BitVecQ Wx} {cV : BitVecQ Wc}
    (hyB : BitVecAtom yBV) (hsy : BitVecAtom syV) (hy : BitVecAtom yV)
    (hx : BitVecAtom xV) (hc : BitVecAtom cV)
    {Γ Δ : List QForm}
    (chYS0 : LeChain Γ yBV syV N P1)
    (chYS : LeChain Γ yV syV N P2) (hYSEq : chYS.wire N = chYS0.wire N)
    (chSYX : LeChain Γ syV xV N P3) (hSYXTop : chSYX.wire N ∈ Γ)
    (chYX : LeChain Γ yV xV N P4)
    (chXC : LeChain Γ xV cV N P5) (hXCTop : chXC.wire N ∈ Γ)
    (chYC : LeChain Γ yV cV N 14000)
    (hWy : Wy < N) (hSucc : ∀ k < N, bvSuccBit yBV syV k ∈ Γ) :
    GStarBounded 0 Γ (chYC.wire N :: Δ)
      (polyCost
        ((N + 1) * (P1 + P2 + P3 + P4 + P4 + P5 + 14000 + 3000 * N + 25000) +
          (P1 + P2 + P3 + P4 + P4 + P5 + 14000 + 4000 * N + 35000)) Γ Δ) := by
  let goal := chYC.wire N
  let t1 := QForm.imp (.and (chYS.wire N) (chSYX.wire N)) (chYX.wire N)
  let t2 := QForm.imp (.and (chYX.wire N) (chXC.wire N)) (chYC.wire N)
  have ht1QF : IsQFree t1 = true := by
    have ha := (chYS.wire_atom N (Nat.le_refl N)).1
    have hb := (chSYX.wire_atom N (Nat.le_refl N)).1
    have hc0 := (chYX.wire_atom N (Nat.le_refl N)).1
    simp only [t1, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb hc0 ⊢
    exact ⟨⟨⟨ha.1, hb.1⟩, hc0.1⟩, ⟨ha.2, hb.2⟩, hc0.2⟩
  have ht2QF : IsQFree t2 = true := by
    have ha := (chYX.wire_atom N (Nat.le_refl N)).1
    have hb := (chXC.wire_atom N (Nat.le_refl N)).1
    have hc0 := (chYC.wire_atom N (Nat.le_refl N)).1
    simp only [t2, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb hc0 ⊢
    exact ⟨⟨⟨ha.1, hb.1⟩, hc0.1⟩, ⟨ha.2, hb.2⟩, hc0.2⟩
  have ht1Sz : qSize t1 ≤ 5 := by
    dsimp only [t1]
    simp only [qSize, (chYS.wire_atom N (Nat.le_refl N)).2,
      (chSYX.wire_atom N (Nat.le_refl N)).2, (chYX.wire_atom N (Nat.le_refl N)).2]
    exact Nat.le_refl 5
  have ht2Sz : qSize t2 ≤ 5 := by
    dsimp only [t2]
    simp only [qSize, (chYX.wire_atom N (Nat.le_refl N)).2,
      (chXC.wire_atom N (Nat.le_refl N)).2, (chYC.wire_atom N (Nat.le_refl N)).2]
    exact Nat.le_refl 5
  let dYS := (g0StarB_le_succSelf hyB hsy chYS0 hWy hSucc (Δ := goal :: Δ)).castHeadR hYSEq.symm
  let dT1 := g0StarB_leTrans hy hsy hx (Γ := chYS.wire N :: Γ) (Δ := goal :: Δ)
    (chYS.lift (fun _ h => List.mem_cons_of_mem _ h))
    (chSYX.lift (fun _ h => List.mem_cons_of_mem _ h))
    (chYX.lift (fun _ h => List.mem_cons_of_mem _ h))
  let dT2 := g0StarB_leTrans hy hx hc (Γ := t1 :: chYS.wire N :: Γ) (Δ := goal :: Δ)
    (chYX.lift (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    (chXC.lift (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    (chYC.lift (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  let dEnd := (g0StarBRuleR (k := 5)
    ![chYS.wire N, chSYX.wire N, chYX.wire N, chXC.wire N, chYC.wire N]
    (fun r => by
      fin_cases r
      · exact (chYS.wire_atom N (Nat.le_refl N)).1
      · exact (chSYX.wire_atom N (Nat.le_refl N)).1
      · exact (chYX.wire_atom N (Nat.le_refl N)).1
      · exact (chXC.wire_atom N (Nat.le_refl N)).1
      · exact (chYC.wire_atom N (Nat.le_refl N)).1)
    [.var 0, .var 1, .imp (.and (.var 0) (.var 1)) (.var 2),
     .var 3, .imp (.and (.var 2) (.var 3)) (.var 4)]
    (.var 4)
    (t2 :: t1 :: chYS.wire N :: Γ) Δ leTrans2_chain_valid
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hSYXTop))
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hXCTop))
      · exact List.mem_cons_self)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (chYS.wire_atom N (Nat.le_refl N)).2
      · exact Nat.le_of_eq (chSYX.wire_atom N (Nat.le_refl N)).2
      · exact Nat.le_of_eq (chYX.wire_atom N (Nat.le_refl N)).2
      · exact Nat.le_of_eq (chXC.wire_atom N (Nat.le_refl N)).2
      · exact Nat.le_of_eq (chYC.wire_atom N (Nat.le_refl N)).2)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide), by decide⟩).castRPoly rfl
  let dCut := (g0StarBCutPolyGen 1 (chYS.wire_atom N (Nat.le_refl N)).1
    (Nat.le_of_eq (chYS.wire_atom N (Nat.le_refl N)).2) dYS
    (g0StarBCutPolyGen 5 ht1QF ht1Sz dT1
      (g0StarBCutPolyGen 5 ht2QF ht2Sz dT2 dEnd))).dropRPoly (R := goal) (Rsz := 1)
    (Nat.le_of_eq (chYC.wire_atom N (Nat.le_refl N)).2)
  refine dCut.mono (polyCost_mono ?_ Γ Δ)
  have h1 : (N + 1) * (P1 + 3000 * N + 8000) + (N + 1) * (P2 + P3 + P4 + 7100) +
      (N + 1) * (P4 + P5 + 14000 + 7100) =
      (N + 1) * (P1 + P2 + P3 + P4 + P4 + P5 + 14000 + 3000 * N + 22200) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    have hS : (P1 + 3000 * N + 8000) + (P2 + P3 + P4 + 7100) + (P4 + P5 + 14000 + 7100) =
        P1 + P2 + P3 + P4 + P4 + P5 + 14000 + 3000 * N + 22200 := by omega
    rw [hS]
  have hPure : ∀ a b c P1 P2 P3 P4 P5 N : Nat,
      ((a + P1 + 4000 * N + 10000) +
        ((b + P2 + P3 + P4 + 7100) +
          ((c + P4 + P5 + 14000 + 7100) + (400 * 1 + 1000) + 5 + 5) +
          5 + 5) +
        1 + 5) + 1 + 2 =
      (a + b + c) + (P1 + P2 + P3 + P4 + P4 + P5 + 14000 + 4000 * N + 25629) := by
    intros; omega
  clear dCut dEnd dT2 dT1 dYS ht1Sz ht2Sz ht1QF ht2QF
  rw [hPure ((N + 1) * (P1 + 3000 * N + 8000)) ((N + 1) * (P2 + P3 + P4 + 7100))
    ((N + 1) * (P4 + P5 + 14000 + 7100)) P1 P2 P3 P4 P5 N, h1]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left (N + 1) (by omega))
    (by omega)

/-- Part 1 body polynomial envelope for `T12BasicAx.bitNotStep` (`y ≤ c`). -/
def t12BitNotStepPart1BodyPoly {ctx : Nat} (c x y : PV1Term false ctx) : PolyBound :=
  let wS := (((termBitPoly c).add (termBitPoly x)).add (termBitPoly y)).add (PolyBound.const 6)
  let cS := ((termCongrPoly c).add (termCongrPoly x)).add (termCongrPoly y)
  (cS.add ((PolyBound.const 500000).mul ((wS.mul wS).mul (wS.mul wS)))).add
    (PolyBound.const 500000)

/-- Pure `Nat` budget bound for `g1StarB_t12_bitNotStep_part1` (isolated from circuits). -/
private theorem t12_bitNotStep_part1_arith (Cc Cx Cy Wc Wx Wy S Ctot Out : Nat)
    (hS : Wc + Wx + Wy + 6 ≤ S) (hC : Cc + Cx + Cy ≤ Ctot)
    (hOut : Ctot + 500000 * ((S * S) * (S * S)) + 500000 ≤ Out) :
    let N := Wc + Wx + Wy + 3
    let P0 := (N + 1) * (14000 + 17500 + 12500 + 14000 + 14000 + 12500 + 14000 + 3000 * N + 25000) +
      (14000 + 17500 + 12500 + 14000 + 14000 + 12500 + 14000 + 4000 * N + 35000)
    let P_le := (P0 + 3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000
    let P_succ := ((Wy + 1) * (45000 * ((4 + Wy) * (4 + Wy) * (4 + Wy))) +
      ((N + 1) * (5000 * (N + 2)) + 0) + (Wy + 2) + (Wy + 2) * (8 * (Wy + 2) + 25)) +
      P_le + 46 * N + 3 * (N * (8 * N + 25)) + 30
    (Cx + (Cy + (Cc + P_succ + 46 * Wc + 3 * (7 * Wc) + 30) +
      46 * Wy + 3 * (7 * Wy) + 30) + 46 * Wx + 3 * (7 * Wx) + 30) + 1 + 2 ≤ Out := by
  dsimp only
  let N := Wc + Wx + Wy + 3
  have hNS : N + 2 ≤ S := by dsimp only [N]; omega
  have hWy4S : 4 + Wy ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hS2 : 1 ≤ S * S := Nat.mul_pos hS1 hS1
  have hSucc1 : (Wy + 1) * (45000 * ((4 + Wy) * (4 + Wy) * (4 + Wy))) ≤
      45000 * ((S * S) * (S * S)) := by
    have hm := Nat.mul_le_mul (by omega : Wy + 1 ≤ S)
      (Nat.mul_le_mul_left 45000
        (Nat.mul_le_mul (Nat.mul_le_mul hWy4S hWy4S) hWy4S))
    have hRe : S * (45000 * (S * S * S)) = 45000 * ((S * S) * (S * S)) := by
      rw [Nat.mul_left_comm S 45000, ← Nat.mul_assoc S (S * S) S, ← Nat.mul_assoc S S S,
        Nat.mul_assoc (S * S) S S]
    rw [hRe] at hm; exact hm
  have hQuadr : (N + 1) * (5000 * (N + 2)) + (Wy + 2) + (Wy + 2) * (8 * (Wy + 2) + 25) + 1 +
      ((N + 1) * (98500 + 3000 * N + 25000) + (98500 + 4000 * N + 35000) +
        3000 * (N + 1) + 5000 + 3000 * (N + 1) + 5000) +
      46 * N + 3 * (N * (8 * N + 25)) + 30 +
      (32 * Wx + 4500 + 32 * Wy + 4500 + 32 * Wc + 4500 +
        67 * Wc + 30 + 67 * Wy + 30 + 67 * Wx + 30) ≤
      455000 * ((S * S) * (S * S)) := by
    have hA : (N + 1) * (5000 * (N + 2)) ≤ 5000 * (S * S) := by
      have hm := Nat.mul_le_mul (by omega : N + 1 ≤ S) (Nat.mul_le_mul_left 5000 hNS)
      rwa [Nat.mul_left_comm S 5000 S] at hm
    have hB : (Wy + 2) * (8 * (Wy + 2) + 25) ≤ 40 * (S * S) := by
      have hm := Nat.mul_le_mul (by omega : Wy + 2 ≤ S) (by omega : 8 * (Wy + 2) + 25 ≤ 40 * S)
      rwa [Nat.mul_left_comm S 40 S] at hm
    have hC0 : (N + 1) * (98500 + 3000 * N + 25000) ≤ 130000 * (S * S) := by
      have hm := Nat.mul_le_mul (by clear hA hB hSucc1 hOut hC; dsimp only [N]; omega : N + 1 ≤ S)
        (by clear hA hB hSucc1 hOut hC; dsimp only [N]; omega :
          98500 + 3000 * N + 25000 ≤ 130000 * S)
      rwa [Nat.mul_left_comm S 130000 S] at hm
    have hD : 3 * (N * (8 * N + 25)) ≤ 100 * (S * S) := by
      have hm := Nat.mul_le_mul (by clear hA hB hC0 hSucc1 hOut hC; dsimp only [N]; omega : N ≤ S)
        (by clear hA hB hC0 hSucc1 hOut hC; dsimp only [N]; omega : 8 * N + 25 ≤ 33 * S)
      rw [Nat.mul_left_comm S 33 S] at hm
      have hm3 := Nat.mul_le_mul_left 3 hm
      rw [← Nat.mul_assoc 3 33] at hm3
      exact Nat.le_trans hm3 (Nat.mul_le_mul_right (S * S) (Nat.le_of_ble_eq_true rfl))
    have hE : (Wy + 2) + 1 + (98500 + 4000 * N + 35000 + 3000 * (N + 1) + 5000 +
        3000 * (N + 1) + 5000) + 46 * N + 30 +
        (32 * Wx + 4500 + 32 * Wy + 4500 + 32 * Wc + 4500 +
          67 * Wc + 30 + 67 * Wy + 30 + 67 * Wx + 30) ≤ 200000 * (S * S) := by
      clear hA hB hC0 hD hSucc1 hOut hC
      have hLin : (Wy + 2) + 1 + (98500 + 4000 * N + 35000 + 3000 * (N + 1) + 5000 +
          3000 * (N + 1) + 5000) + 46 * N + 30 +
          (32 * Wx + 4500 + 32 * Wy + 4500 + 32 * Wc + 4500 +
            67 * Wc + 30 + 67 * Wy + 30 + 67 * Wx + 30) ≤ 200000 * S := by
        dsimp only [N]; omega
      have hm := Nat.mul_le_mul_left (200000 * S) hS1
      rw [Nat.mul_one, Nat.mul_assoc] at hm
      exact Nat.le_trans hLin hm
    have hSS_le_S4 : S * S ≤ (S * S) * (S * S) := by
      have hm := Nat.mul_le_mul_left (S * S) hS2
      rwa [Nat.mul_one] at hm
    have hSum : ∀ (X1 X2 X3 X4 Wc Wx Wy N SS : Nat),
        X1 ≤ 5000 * SS → X2 ≤ 40 * SS → X3 ≤ 130000 * SS → X4 ≤ 100 * SS →
        (Wy + 2) + 1 + (98500 + 4000 * N + 35000 + 3000 * (N + 1) + 5000 +
          3000 * (N + 1) + 5000) + 46 * N + 30 +
          (32 * Wx + 4500 + 32 * Wy + 4500 + 32 * Wc + 4500 +
            67 * Wc + 30 + 67 * Wy + 30 + 67 * Wx + 30) ≤ 200000 * SS →
        X1 + (Wy + 2) + X2 + 1 +
          (X3 + (98500 + 4000 * N + 35000) + 3000 * (N + 1) + 5000 + 3000 * (N + 1) + 5000) +
          46 * N + X4 + 30 +
          (32 * Wx + 4500 + 32 * Wy + 4500 + 32 * Wc + 4500 +
            67 * Wc + 30 + 67 * Wy + 30 + 67 * Wx + 30) ≤ 455000 * SS := by
      intros; omega
    exact Nat.le_trans (hSum _ _ _ _ Wc Wx Wy N (S * S) hA hB hC0 hD hE)
      (Nat.mul_le_mul_left 455000 hSS_le_S4)
  have h14k : 14000 + 17500 + 12500 + 14000 + 14000 + 12500 + 14000 = 98500 := rfl
  rw [h14k]
  have hFin : ∀ (Cc Cx Cy Wc Wx Wy N Y1 Y2 Y3 Y4 Y5 S4 Ctot Out : Nat),
      Cc + Cx + Cy ≤ Ctot → Ctot + 500000 * S4 + 500000 ≤ Out →
      Y1 ≤ 45000 * S4 →
      Y2 + (Wy + 2) + Y3 + 1 +
        (Y4 + (98500 + 4000 * N + 35000) + 3000 * (N + 1) + 5000 + 3000 * (N + 1) + 5000) +
        46 * N + Y5 + 30 +
        (32 * Wx + 4500 + 32 * Wy + 4500 + 32 * Wc + 4500 +
          67 * Wc + 30 + 67 * Wy + 30 + 67 * Wx + 30) ≤ 455000 * S4 →
      (Cx + (Cy + (Cc +
        ((Y1 + (Y2 + 0) + (Wy + 2) + Y3) +
          ((Y4 + (98500 + 4000 * N + 35000) + 3000 * (N + 1) + 5000) +
            3000 * (N + 1) + 5000) + 46 * N + Y5 + 30) +
        46 * Wc + 3 * (7 * Wc) + 30) +
        46 * Wy + 3 * (7 * Wy) + 30) + 46 * Wx + 3 * (7 * Wx) + 30) + 1 + 2 ≤ Out := by
    intros; omega
  exact hFin Cc Cx Cy Wc Wx Wy N _ _ _ _ _ ((S * S) * (S * S)) Ctot Out hC hOut hSucc1 hQuadr

/-- Part 1 of `g1StarB_t12_bitNotStep`: derives `y ≤ c` from `succ(y) ≤ x` and `x ≤ c` in `G_1^*`. -/
private def g1StarB_t12_bitNotStep_part1 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (c x y : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1
      (translateBussFormPol false m env (.le (succTerm y) x) ::
        translateBussFormPol false m env (.le x c) :: Γ)
      (translateBussFormPol true m env (.le y c) :: Δ)
      (polyCost
        ((unpack2LeProveLePoly (t12BitNotStepPart1BodyPoly c x y) (succTerm y) x x c y c).eval M)
        (translateBussFormPol false m env (.le (succTerm y) x) ::
          translateBussFormPol false m env (.le x c) :: Γ)
        (translateBussFormPol true m env (.le y c) :: Δ)) :=
  g1StarB_unpack2Le_proveLeR_g1 env hA hM (succTerm y) x x c y c
    (t12BitNotStepPart1BodyPoly c x y) Γ Δ
    (fun bB bA bR {Γ' Δ'} _ hOutB hOutA hDefB hDefA hDefR => by
      let Wc := termWidth m c
      let Wx := termWidth m x
      let Wy := termWidth m y
      let N := Wc + Wx + Wy + 3
      let cTotB := (compileLeCircuit m env (succTerm y) x).1
      let cTotA := (compileLeCircuit m env x c).1
      let cTotR := (compileLeCircuit m env y c).1
      -- Unpack `bB` (`succTerm y ≤ x`)
      let rSYB := compileTerm QCircuit.empty m env (succTerm y)
      let rXB := compileTerm rSYB.circuit m env x
      let rLeB := addBvLeFlex rXB.circuit rSYB.wires rXB.wires
        (fun j => Nat.lt_of_lt_of_le (rSYB.lt j) (rSYB.circuit.size_le_of_extends rXB.ext)) rXB.lt
      have eXB : rXB.circuit.Extends cTotB := rXB.circuit.extends_of_logicExtends rLeB.ext
      have eSYB : rSYB.circuit.Extends cTotB := rSYB.circuit.extends_trans rXB.ext eXB
      let stepSY := fun (j : Fin 1) (c' : QCircuit) => compileTerm c' m env (vec1 y j)
      let rArgsSY := compileTermFam QCircuit.empty stepSY
      let rSYF := compileFunc rArgsSY.circuit succFunc rArgsSY.wires rArgsSY.lt
      have eSYF : rSYF.circuit.Extends cTotB := eSYB
      have eArgsSY : rArgsSY.circuit.Extends cTotB :=
        rArgsSY.circuit.extends_trans (rArgsSY.circuit.extends_of_logicExtends rSYF.ext) eSYF
      have hProjSY := compileTermFam_proj_spec QCircuit.empty stepSY 0
      let rYB := compileTerm (compileTermFam_start QCircuit.empty stepSY 0) m env y
      have eYB : rYB.circuit.Extends cTotB := rYB.circuit.extends_trans hProjSY.1 eArgsSY
      have hYBEq : rArgsSY.wires 0 = rYB.wires := hProjSY.2
      -- Unpack `bA` (`x ≤ c`) and `bR` (`y ≤ c`)
      let rXA := compileTerm QCircuit.empty m env x
      let rCA := compileTerm rXA.circuit m env c
      let rLeA := addBvLeFlex rCA.circuit rXA.wires rCA.wires
        (fun j => Nat.lt_of_lt_of_le (rXA.lt j) (rXA.circuit.size_le_of_extends rCA.ext)) rCA.lt
      have eCA : rCA.circuit.Extends cTotA := rCA.circuit.extends_of_logicExtends rLeA.ext
      have eXA : rXA.circuit.Extends cTotA := rXA.circuit.extends_trans rCA.ext eCA
      let rYR := compileTerm QCircuit.empty m env y
      let rCR := compileTerm rYR.circuit m env c
      let rLeR := addBvLeFlex rCR.circuit rYR.wires rCR.wires
        (fun j => Nat.lt_of_lt_of_le (rYR.lt j) (rYR.circuit.size_le_of_extends rCR.ext)) rCR.lt
      have eCR : rCR.circuit.Extends cTotR := rCR.circuit.extends_of_logicExtends rLeR.ext
      have eYR : rYR.circuit.Extends cTotR := rYR.circuit.extends_trans rCR.ext eCR
      -- Bit-vectors
      let yBV := circuitBitVec bB (rArgsSY.wires 0)
      let syV := circuitBitVec bB rSYB.wires
      let xBV := circuitBitVec bB rXB.wires
      let xV := circuitBitVec bA rXA.wires
      let cAV := circuitBitVec bA rCA.wires
      let yV := circuitBitVec bR rYR.wires
      let cV := circuitBitVec bR rCR.wires
      have hyB := bitVecAtom_circuitBitVec bB (rArgsSY.wires 0)
      have hsy := bitVecAtom_circuitBitVec bB rSYB.wires
      have hxB := bitVecAtom_circuitBitVec bB rXB.wires
      have hx := bitVecAtom_circuitBitVec bA rXA.wires
      have hcA := bitVecAtom_circuitBitVec bA rCA.wires
      have hy := bitVecAtom_circuitBitVec bR rYR.wires
      have hc := bitVecAtom_circuitBitVec bR rCR.wires
      have hWSY : termWidth m (succTerm y) = Wy + 1 :=
        Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le Wy))
      have hNB : Nat.max (termWidth m (succTerm y)) Wx ≤ N := by
        rw [hWSY]; dsimp only [N]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hNA : Nat.max Wx Wc ≤ N := by
        dsimp only [N]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hNR : Nat.max Wy Wc ≤ N := by
        dsimp only [N]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
      let Γ1 := bvEqList xV xBV ++ Γ'
      let Γ2 := bvEqList yV yBV ++ Γ1
      let Γ3 := bvEqList cV cAV ++ Γ2
      let succL := accumList (bvSuccBit yBV syV) N
      let Γ4 := succL ++ Γ3
      have s01 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have s02 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (s01 _ h)
      have s03 : ∀ a ∈ Γ', a ∈ Γ3 := fun _ h => List.mem_append_right _ (s02 _ h)
      have s04 : ∀ a ∈ Γ', a ∈ Γ4 := fun _ h => List.mem_append_right _ (s03 _ h)
      let outF := QForm.fvar (bR + (compileLeCircuit m env y c).2)
      let dLe := g1StarB_withLeChain hyB hsy N
        (((N + 1) * (14000 + 17500 + 12500 + 14000 + 14000 + 12500 + 14000 + 3000 * N + 25000) +
          (14000 + 17500 + 12500 + 14000 + 14000 + 12500 + 14000 + 4000 * N + 35000)) +
          3000 * (N + 1) + 5000)
        (by rw [show termWidth m (vec1 y 0) = Wy from rfl, hWSY]; dsimp only [N];
            exact Nat.max_le.mpr ⟨by omega, by omega⟩)
        (Γ := Γ4) (Δ := outF :: Δ')
        (fun {Γ5} sub45 chYS0 =>
          g1StarB_withLeChain hy hx N
            ((N + 1) * (14000 + 17500 + 12500 + 14000 + 14000 + 12500 + 14000 + 3000 * N + 25000) +
              (14000 + 17500 + 12500 + 14000 + 14000 + 12500 + 14000 + 4000 * N + 35000))
            (by dsimp only [N]; exact Nat.max_le.mpr ⟨by omega, by omega⟩)
            (Γ := Γ5) (Δ := outF :: Δ')
            (fun {Γ6} sub56 chYX => by
              have sub46 : ∀ a ∈ Γ4, a ∈ Γ6 := fun _ h => sub56 _ (sub45 _ h)
              have sub06 : ∀ a ∈ Γ', a ∈ Γ6 := fun _ h => sub46 _ (s04 _ h)
              let chYS0' := chYS0.lift sub56
              let chYS := chYS0'.transferBvEqL hyB hsy hy
                (fun k hk => sub46 _ (List.mem_append_right _ (List.mem_append_right _
                  (List.mem_append_left _ (mem_accumList_of_lt (bvBitEq yV yBV) hk)))))
              let chSYXRaw := leChain_compileLe m env (succTerm y) x N hNB bB Γ6
                (fun φ hφ => sub06 _ (hDefB φ hφ))
              have hSYXTop : chSYXRaw.wire N ∈ Γ6 := by
                rw [leChain_compileLe_wire_top m env (succTerm y) x N hNB bB Γ6
                  (fun φ hφ => sub06 _ (hDefB φ hφ))]
                exact sub06 _ hOutB
              let chSYX := chSYXRaw.transferBvEqR hsy hxB hx
                (fun k hk => sub46 _ (List.mem_append_right _ (List.mem_append_right _
                  (List.mem_append_right _ (List.mem_append_left _
                    (mem_accumList_of_lt (bvBitEq xV xBV) hk))))))
              let chXCRaw := leChain_compileLe m env x c N hNA bA Γ6
                (fun φ hφ => sub06 _ (hDefA φ hφ))
              have hXCTop : chXCRaw.wire N ∈ Γ6 := by
                rw [leChain_compileLe_wire_top m env x c N hNA bA Γ6
                  (fun φ hφ => sub06 _ (hDefA φ hφ))]
                exact sub06 _ hOutA
              let chXC := chXCRaw.transferBvEqR hx hcA hc
                (fun k hk => sub46 _ (List.mem_append_right _
                  (List.mem_append_left _ (mem_accumList_of_lt (bvBitEq cV cAV) hk))))
              let chYC := (leChain_compileLe m env y c N hNR bR Γ6
                (fun φ hφ => sub06 _ (hDefR φ hφ))).monoP (P₂ := 14000) (Nat.le_of_ble_eq_true rfl)
              have hYCTop : chYC.wire N = outF :=
                leChain_compileLe_wire_top m env y c N hNR bR Γ6 (fun φ hφ => sub06 _ (hDefR φ hφ))
              have hWy0 : termWidth m (vec1 y 0) < N := by
                change Wy < N; dsimp only [N]; omega
              let dCore := g0StarB_chain_y_le_c hyB hsy hy hx hc chYS0' chYS rfl chSYX hSYXTop
                chYX chXC hXCTop chYC hWy0
                (fun k hk => sub46 _ (List.mem_append_left _
                  (mem_accumList_of_lt (bvSuccBit yBV syV) hk)))
                (Δ := Δ')
              exact ((dCore.castHeadR hYCTop).monoRank (Nat.zero_le 1)).mono
                (polyCost_mono_consR _ Γ6 Δ' outF)))
      let d4 := g1StarB_lift_qfree_ctx (K := N) (Q := N * (8 * N + 25))
        (fun e he => by
          rcases mem_accumList_inv he with ⟨k, _, rfl⟩
          exact isQFree_bvSuccBit hyB hsy k)
        (Nat.le_of_eq (accumList_length _ N))
        (qListSize_accumList_le (bvSuccBit yBV syV) (8 * N + 25) N
          (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hyB hsy k) (by omega)))
        (fun B dB0 => g0StarB_compileSucc_extend rArgsSY.circuit cTotB rArgsSY.wires rArgsSY.lt
          eSYF N B (fun φ hφ => s03 _ (hDefB φ hφ)) dB0)
        dLe
      let d3 := g1StarB_lift_bvEq hc hcA
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr c env hA M hM eCR eCA B
          (fun φ hφ => s02 _ (hDefR φ hφ)) (fun φ hφ => s02 _ (hDefA φ hφ)) dB0) d4
      let d2 := g1StarB_lift_bvEq hy hyB
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr y env hA M hM eYR eYB B
          (fun φ hφ => s01 _ (hDefR φ hφ)) (fun φ hφ => s01 _ (hDefB φ hφ))
          (dB0.castL (congrArg (fun w => bvEqList yV (circuitBitVec bB w) ++ Γ1) hYBEq.symm))) d3
      let d1 := g1StarB_lift_bvEq hx hxB
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXA eXB B hDefA hDefB dB0) d2
      refine (d1.dropRPoly (R := outF) (Rsz := 1) (Nat.le_refl 1)).mono (polyCost_mono ?_ Γ' Δ')
      have hWsSY0 : termWidth m (vec1 y 0) = Wy := rfl
      have hTx : termWidth m x = Wx := rfl
      have hTy : termWidth m y = Wy := rfl
      have hTc : termWidth m c = Wc := rfl
      rw [hWsSY0, hTx, hTy, hTc]
      simp only [Nat.max_self]
      clear d1 d2 d3 d4 dLe
      have hWcM : Wc ≤ (termBitPoly c).eval M :=
        Nat.le_trans (termWidth_le_poly m c) ((termBitPoly c).eval_mono hM)
      have hWxM : Wx ≤ (termBitPoly x).eval M :=
        Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
      have hWyM : Wy ≤ (termBitPoly y).eval M :=
        Nat.le_trans (termWidth_le_poly m y) ((termBitPoly y).eval_mono hM)
      let wS := (((termBitPoly c).add (termBitPoly x)).add (termBitPoly y)).add (PolyBound.const 6)
      let cS := ((termCongrPoly c).add (termCongrPoly x)).add (termCongrPoly y)
      have hwS : Wc + Wx + Wy + 6 ≤ wS.eval M := by
        have h1 := PolyBound.le_eval_add (termBitPoly c) (termBitPoly x) M
        have h2 := PolyBound.le_eval_add ((termBitPoly c).add (termBitPoly x)) (termBitPoly y) M
        have h3 := PolyBound.le_eval_add
          (((termBitPoly c).add (termBitPoly x)).add (termBitPoly y)) (PolyBound.const 6) M
        rw [PolyBound.eval_const] at h3; dsimp only [wS]; omega
      have hcS : (termCongrPoly c).eval M + (termCongrPoly x).eval M + (termCongrPoly y).eval M ≤
          cS.eval M := by
        have h1 := PolyBound.le_eval_add (termCongrPoly c) (termCongrPoly x) M
        have h2 := PolyBound.le_eval_add ((termCongrPoly c).add (termCongrPoly x))
          (termCongrPoly y) M
        dsimp only [cS]; omega
      have ha1 := PolyBound.le_eval_add cS ((PolyBound.const 500000).mul ((wS.mul wS).mul (wS.mul wS))) M
      have ha2 := PolyBound.le_eval_add
        (cS.add ((PolyBound.const 500000).mul ((wS.mul wS).mul (wS.mul wS))))
        (PolyBound.const 500000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_mul, PolyBound.eval_mul] at ha1
      rw [PolyBound.eval_const] at ha2
      exact t12_bitNotStep_part1_arith
        ((termCongrPoly c).eval M) ((termCongrPoly x).eval M) ((termCongrPoly y).eval M)
        Wc Wx Wy (wS.eval M) (cS.eval M) ((t12BitNotStepPart1BodyPoly c x y).eval M)
        hwS hcS (by
          dsimp only [t12BitNotStepPart1BodyPoly, wS, cS] at ha1 ha2 ⊢; omega))

/-- Gate-free atomic mask `constTopVec L : BitVecQ L` (`bit k = ⊤` for `k < L`, `⊥` for `k ≥ L`). -/
def constTopVec (L : Nat) : BitVecQ L := fun _ => .top

/-- `constTopVec L` is atomic (`IsQFree = true` and `qSize = 1`). -/
theorem bitVecAtom_constTopVec (L : Nat) : BitVecAtom (constTopVec L) :=
  fun _ => ⟨rfl, rfl⟩

/-- Truth-table step `[sy_le_x, a_le_bnx, comp ↔ x_le_y, sy_le_x ↔ ¬x_le_y,
(bny_le_a ∧ a_le_bnx) → comp] ⊢ ¬bny_le_a` for `bitNotStep`. -/
private theorem bitNotStep_notBNYA_valid :
    boolSeqValidAll (k := 5)
      [.var 0, .var 1, BoolForm.iff (.var 2) (.var 3),
       BoolForm.iff (.var 0) (.neg (.var 3)),
       .imp (.and (.var 4) (.var 1)) (.var 2)]
      [.neg (.var 4)] = true := by
  decide

/-- Truth-table step `[¬bny_le_a, sa_le_bny ↔ ¬bny_le_a] ⊢ sa_le_bny` for `bitNotStep`. -/
private theorem bitNotStep_sa_valid :
    boolSeqValidAll (k := 2)
      [.neg (.var 0), BoolForm.iff (.var 1) (.neg (.var 0))]
      [.var 1] = true := by
  decide

/-- Derive `qIff (bitAt bnV k) (.and (bitAt (constTopVec L) k) (.neg (bitAt vV k)))` in `G_0^*`
from `targetSpec (bitNotWordTarget vRefV) L bnV` and `bvEqList vV vRefV`. -/
private def g0StarB_bitNot_mask_bit {Wc Wv : Nat}
    {vV vRefV : BitVecQ Wv} {bnV : BitVecQ (Wc + 1)}
    (hv : BitVecAtom vV) (hvRef : BitVecAtom vRefV) (hbn : BitVecAtom bnV)
    {Γ Δ : List QForm} (L : Nat) (hL : L ≤ Wc)
    (hEq : ∀ j < Nat.max Wv Wv, bvBitEq vV vRefV j ∈ Γ)
    (hSpec : ∀ j < Wc + 2, targetSpec (bitNotWordTarget vRefV) L bnV j ∈ Γ) (k : Nat) :
    GStarBounded 0 Γ
      (qIff (bitAt bnV k) (.and (bitAt (constTopVec L) k) (.neg (bitAt vV k))) :: Δ)
      (polyCost 3000 Γ Δ) := by
  let goal := qIff (bitAt bnV k) (.and (bitAt (constTopVec L) k) (.neg (bitAt vV k)))
  have hmk := bitVecAtom_constTopVec L
  have hGoalSz : qSize goal ≤ 15 := by
    dsimp only [goal, qIff]
    simp only [qSize, qSize_bitAt hbn k, qSize_bitAt hmk k, qSize_bitAt hv k]; decide
  if hkL : k < L then
    have hMaskT : bitAt (constTopVec L) k = .top := by
      simp only [bitAt, constTopVec, hkL, ↓reduceDIte]
    have hkWc2 : k < Wc + 2 := by omega
    have hBNk : qIff (bitAt bnV k) (.neg (bitAt vRefV k)) ∈ Γ := by
      have hm := hSpec k hkWc2
      dsimp only [targetSpec, bitNotWordTarget] at hm
      simp only [hkL, ↓reduceIte] at hm
      exact hm
    let dEq := g0StarB_bvBitEq_any hv hvRef Γ (goal :: Δ) hEq k
    let dRule := (g0StarBRuleR (k := 3) ![bitAt bnV k, bitAt vRefV k, bitAt vV k]
      (fun r => by
        fin_cases r
        · exact isQFree_bitAt hbn k
        · exact isQFree_bitAt hvRef k
        · exact isQFree_bitAt hv k)
      [BoolForm.iff (.var 0) (.neg (.var 1)), BoolForm.iff (.var 2) (.var 1)]
      (BoolForm.iff (.var 0) (.and .top (.neg (.var 2))))
      (bvBitEq vV vRefV k :: Γ) Δ (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact List.mem_cons_of_mem _ hBNk
        · exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (qSize_bitAt hbn k)
        · exact Nat.le_of_eq (qSize_bitAt hvRef k)
        · exact Nat.le_of_eq (qSize_bitAt hv k))
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩).castRPoly
      (congrArg (· :: Δ) (show BoolForm.inst ![bitAt bnV k, bitAt vRefV k, bitAt vV k]
        (BoolForm.iff (.var 0) (.and .top (.neg (.var 2)))) = goal by
        dsimp only [goal, BoolForm.inst, BoolForm.iff, qIff]; rw [hMaskT]; rfl))
    let dCut := (g0StarBCutPolyGen 7 (isQFree_bvBitEq hv hvRef k)
      (Nat.le_of_eq (qSize_bvBitEq hv hvRef k)) dEq dRule).dropRPoly (R := goal) (Rsz := 15) hGoalSz
    exact dCut.mono (polyCost_mono (by omega) Γ Δ)
  else
    have hMaskB : bitAt (constTopVec L) k = .bot := by
      simp only [bitAt, constTopVec, hkL, ↓reduceDIte]
    if hkWc2 : k < Wc + 2 then
      have hBNk : qIff (bitAt bnV k) .bot ∈ Γ := by
        have hm := hSpec k hkWc2
        dsimp only [targetSpec, bitNotWordTarget] at hm
        simp only [hkL, ↓reduceIte] at hm
        exact hm
      let dRule := (g0StarBRule (k := 2) ![bitAt bnV k, bitAt vV k]
        (fun r => by fin_cases r <;> [exact isQFree_bitAt hbn k; exact isQFree_bitAt hv k])
        [BoolForm.iff (.var 0) .bot]
        (BoolForm.iff (.var 0) (.and .bot (.neg (.var 1))))
        Γ Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hBNk)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r <;>
            [exact Nat.le_of_eq (qSize_bitAt hbn k); exact Nat.le_of_eq (qSize_bitAt hv k)])
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castHeadR
        (show BoolForm.inst ![bitAt bnV k, bitAt vV k]
          (BoolForm.iff (.var 0) (.and .bot (.neg (.var 1)))) = goal by
          dsimp only [goal, BoolForm.inst, BoolForm.iff, qIff]; rw [hMaskB]; rfl)
      exact dRule.mono (polyCost_mono (by omega) Γ Δ)
    else
      have hBNB : bitAt bnV k = .bot := by
        simp only [bitAt, show ¬(k < Wc + 1) by omega, ↓reduceDIte]
      let dRule := (g0StarBRule (k := 1) ![bitAt vV k]
        (fun r => by fin_cases r; exact isQFree_bitAt hv k)
        [] (BoolForm.iff .bot (.and .bot (.neg (.var 0))))
        Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1)
        (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hv k))
        (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castHeadR
        (show BoolForm.inst ![bitAt vV k]
          (BoolForm.iff .bot (.and .bot (.neg (.var 0)))) = goal by
          dsimp only [goal, BoolForm.inst, BoolForm.iff, qIff]; rw [hMaskB, hBNB]; rfl)
      exact dRule.mono (polyCost_mono (by omega) Γ Δ)

/-- Derive `.imp (bitAt uV k) (bitAt (constTopVec L) k)` (`k < N`) in `G_0^*` from `uV ≤ cV`
and `cV[j] ↔ ⊥` for `L ≤ j < Wc`. -/
private def g0StarB_le_mask_bit {Wu Wc N PStep : Nat}
    {uV : BitVecQ Wu} {cV : BitVecQ Wc} (hu : BitVecAtom uV) (hc : BitVecAtom cV)
    {Γ Δ : List QForm} (hBotIff : qIff .bot .bot ∈ Γ)
    (chUC : LeChain Γ uV cV N PStep) (hTop : chUC.wire N ∈ Γ) (L : Nat)
    (hHiBotC : ∀ j, L ≤ j → j < Wc → qIff (bitAt cV j) .bot ∈ Γ)
    (k : Nat) (hkN : k < N) :
    GStarBounded 0 Γ (.imp (bitAt uV k) (bitAt (constTopVec L) k) :: Δ)
      (polyCost ((N + 1) * (PStep + 2000) + 2 * PStep + 7000) Γ Δ) := by
  let goal := QForm.imp (bitAt uV k) (bitAt (constTopVec L) k)
  have hmk := bitVecAtom_constTopVec L
  have hGoalSz : qSize goal ≤ 3 := by
    dsimp only [goal]; simp only [qSize, qSize_bitAt hu k, qSize_bitAt hmk k]; decide
  if hkL : k < L then
    have hMaskT : bitAt (constTopVec L) k = .top := by
      simp only [bitAt, constTopVec, hkL, ↓reduceDIte]
    let dRule := (g0StarBRule (k := 1) ![bitAt uV k]
      (fun r => by fin_cases r; exact isQFree_bitAt hu k)
      [] (.imp (.var 0) .top) Γ Δ (by decide) (fun _ h => nomatch h)
      1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hu k))
      (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castHeadR
      (show BoolForm.inst ![bitAt uV k] (.imp (.var 0) .top) = goal by
        dsimp only [goal, BoolForm.inst]; rw [hMaskT]; rfl)
    exact dRule.mono (polyCost_mono (by omega) Γ Δ)
  else
    have hMaskB : bitAt (constTopVec L) k = .bot := by
      simp only [bitAt, constTopVec, hkL, ↓reduceDIte]
    let dZero := g0StarB_le_tail_zero hu hc chUC hTop L
      (fun j hLj _ => by
        if hjWc : j < Wc then exact hHiBotC j hLj hjWc
        else
          have hEqB : bitAt cV j = .bot := by simp only [bitAt, hjWc, ↓reduceDIte]
          rw [hEqB]; exact hBotIff)
      k (by omega) hkN (Δ := goal :: Δ)
    let dRule := (g0StarBRuleR (k := 1) ![bitAt uV k]
      (fun r => by fin_cases r; exact isQFree_bitAt hu k)
      [BoolForm.iff (.var 0) .bot] (.imp (.var 0) .bot)
      (qIff (bitAt uV k) .bot :: Γ) Δ (by decide)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hu k))
      (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
      (congrArg (· :: Δ) (show BoolForm.inst ![bitAt uV k] (.imp (.var 0) .bot) = goal by
        dsimp only [goal, BoolForm.inst]; rw [hMaskB]; rfl))
    let dCut := (g0StarBCutPolyGen 7 (isQFree_qIff (isQFree_bitAt hu k) rfl)
      (by dsimp only [qIff]; simp only [qSize, qSize_bitAt hu k]; decide)
      dZero dRule).dropRPoly (R := goal) (Rsz := 3) hGoalSz
    exact dCut.mono (polyCost_mono (by omega) Γ Δ)

/-- Scale-factored constant `Nat` inequality (keeps all `≤` witnesses below `600`). -/
private theorem nat_le_scaled {a b : Nat} (s a' b' : Nat)
    (ha : a = a' * s) (hb : b = b' * s) (h : a' ≤ b') : a ≤ b := by
  rw [ha, hb]; exact Nat.mul_le_mul_right s h

/-- Rounded constant `Nat` inequality via `a + r = a' * s` and `a' ≤ b'`. -/
private theorem nat_le_rounded {a b : Nat} (s r a' b' : Nat)
    (ha : a + r = a' * s) (hb : b = b' * s) (h : a' ≤ b') : a ≤ b :=
  Nat.le_trans (Nat.le_add_right a r) (by rw [ha, hb]; exact Nat.mul_le_mul_right s h)

/-- Linear bound helper `a * N + b ≤ c * (N + 2)` from `a ≤ c` and `b ≤ c * 2` (GMP-safe). -/
private theorem lin_le_mul_add2 (a b c N : Nat) (h1 : a ≤ c) (h2 : b ≤ c * 2) :
    a * N + b ≤ c * (N + 2) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right N h1) h2

/-- Quadratic helper for `N * (a * N + b + 5) + (a * N + b + 1) ≤ (N + 2) * (N + 2) * (2 * c)`. -/
private theorem quad_lin_le_Q (a b c N : Nat)
    (h1 : a ≤ c) (h2 : b + 5 ≤ c * 2) (h3 : b + 1 ≤ c * 2) :
    N * ((a * N + b) + 3 + 2) + (a * N + b) + 1 ≤ (N + 2) * (N + 2) * (c + c) := by
  have h1Q : N + 2 ≤ (N + 2) * (N + 2) := by
    have hm := Nat.mul_le_mul_left (N + 2) (show 1 ≤ N + 2 by omega)
    rwa [Nat.mul_one] at hm
  have hA : a * N + b + 3 + 2 ≤ c * (N + 2) := by
    rw [Nat.add_assoc (a * N), Nat.add_assoc (a * N)]
    exact lin_le_mul_add2 a (b + (3 + 2)) c N h1 h2
  have hB : a * N + b + 1 ≤ c * (N + 2) := by
    rw [Nat.add_assoc (a * N)]
    exact lin_le_mul_add2 a (b + 1) c N h1 h3
  have hm1 := Nat.mul_le_mul (show N ≤ N + 2 by omega) hA
  rw [← Nat.mul_assoc, Nat.mul_right_comm (N + 2) c (N + 2)] at hm1
  rw [Nat.mul_comm c] at hB
  have hm2 := Nat.le_trans hB (Nat.mul_le_mul_right c h1Q)
  rw [Nat.add_assoc (N * _)]
  have hs := Nat.add_le_add hm1 hm2
  rwa [← Nat.mul_add ((N + 2) * (N + 2))] at hs

/-- Pure `Nat` budget collapse for `g0StarB_bitNotStep_core_at_L`. -/
private theorem bitNotStep_core_at_L_arith (N : Nat) :
    (((((N + 1) * (14000 + 14000 + 12500 + 14000 + 14000 + 9000 + 14000 + 3000 * N + 25000) +
      (14000 + 14000 + 12500 + 14000 + 14000 + 9000 + 14000 + 4000 * N + 35000)) +
      ((N * (((N + 1) * (9000 + 2000) + 2 * 9000 + 7000) + 3 + 2) +
        ((N + 1) * (9000 + 2000) + 2 * 9000 + 7000) + 1) +
        ((N * (((N + 1) * (14000 + 2000) + 2 * 14000 + 7000) + 3 + 2) +
          ((N + 1) * (14000 + 2000) + 2 * 14000 + 7000) + 1) +
          ((N * (3000 + 15 + 2) + 3000 + 1) +
            ((N * (3000 + 15 + 2) + 3000 + 1) + ((N + 2) * (N + 2) * 50000) +
              N + N * 15) +
            N + N * 15) +
          N + N * 3) +
        N + N * 3) +
      1 + 5) + 1 + 2)) ≤
    (N + 2) * (N + 2) * 1000000 := by
  let Q := (N + 2) * (N + 2)
  have h1Q : N + 2 ≤ Q := by
    have hm := Nat.mul_le_mul_left (N + 2) (show 1 ≤ N + 2 by omega)
    rwa [Nat.mul_one] at hm
  have hYC : (N + 1) * (14000 + 14000 + 12500 + 14000 + 14000 + 9000 + 14000 + 3000 * N + 25000) +
      (14000 + 14000 + 12500 + 14000 + 14000 + 9000 + 14000 + 4000 * N + 35000) ≤
      Q * 150000 := by
    have hE1 : 14000 + 14000 + 12500 + 14000 + 14000 + 9000 + 14000 + 3000 * N + 25000 =
        3000 * N + 116500 := by clear h1Q; omega
    have hE2 : 14000 + 14000 + 12500 + 14000 + 14000 + 9000 + 14000 + 4000 * N + 35000 =
        4000 * N + 126500 := by clear h1Q hE1; omega
    rw [hE1, hE2]
    have hA : (N + 1) * (3000 * N + 116500) ≤ Q * 60000 := by
      have hm := Nat.mul_le_mul (Nat.le_succ (N + 1))
        (lin_le_mul_add2 3000 116500 60000 N
          (nat_le_scaled 1000 3 60 rfl rfl (by decide))
          (nat_le_scaled 500 233 240 rfl rfl (by decide)))
      rwa [← Nat.mul_assoc, Nat.mul_right_comm (N + 2) 60000 (N + 2)] at hm
    have hB : 4000 * N + 126500 ≤ Q * 90000 := by
      have hL := lin_le_mul_add2 4000 126500 90000 N
        (nat_le_scaled 1000 4 90 rfl rfl (by decide))
        (nat_le_scaled 500 253 360 rfl rfl (by decide))
      rw [Nat.mul_comm 90000] at hL
      exact Nat.le_trans hL (Nat.mul_le_mul_right 90000 h1Q)
    have hs := Nat.add_le_add hA hB
    rw [← Nat.mul_add Q, show 60000 + 90000 = 150000 by omega] at hs; exact hs
  have hXM : N * (((N + 1) * (9000 + 2000) + 2 * 9000 + 7000) + 3 + 2) +
      ((N + 1) * (9000 + 2000) + 2 * 9000 + 7000) + 1 ≤ Q * 100000 := by
    have hE : (N + 1) * (9000 + 2000) + 2 * 9000 + 7000 = 11000 * N + 36000 := by
      clear hYC h1Q; omega
    rw [hE, show 100000 = 50000 + 50000 by omega]
    exact quad_lin_le_Q 11000 36000 50000 N
      (nat_le_scaled 1000 11 50 rfl rfl (by decide))
      (nat_le_rounded 1000 995 37 100 rfl rfl (by decide))
      (nat_le_rounded 1000 999 37 100 rfl rfl (by decide))
  have hYM : N * (((N + 1) * (14000 + 2000) + 2 * 14000 + 7000) + 3 + 2) +
      ((N + 1) * (14000 + 2000) + 2 * 14000 + 7000) + 1 ≤ Q * 100000 := by
    have hE : (N + 1) * (14000 + 2000) + 2 * 14000 + 7000 = 16000 * N + 51000 := by
      clear hYC hXM h1Q; omega
    rw [hE, show 100000 = 50000 + 50000 by omega]
    exact quad_lin_le_Q 16000 51000 50000 N
      (nat_le_scaled 1000 16 50 rfl rfl (by decide))
      (nat_le_rounded 1000 995 52 100 rfl rfl (by decide))
      (nat_le_rounded 1000 999 52 100 rfl rfl (by decide))
  have hTail : ((N * (3000 + 15 + 2) + 3000 + 1) + (N * (3000 + 15 + 2) + 3000 + 1)) +
      ((N + N * 15) + (N + N * 15) + (N + N * 3) + (N + N * 3)) + 9 ≤ Q * 50000 := by
    have hLin : ((N * (3000 + 15 + 2) + 3000 + 1) + (N * (3000 + 15 + 2) + 3000 + 1)) +
        ((N + N * 15) + (N + N * 15) + (N + N * 3) + (N + N * 3)) + 9 = 6074 * N + 6011 := by
      clear hYC hXM hYM h1Q; omega
    rw [hLin]
    have hL := lin_le_mul_add2 6074 6011 50000 N
      (nat_le_rounded 1000 926 7 50 rfl rfl (by decide))
      (nat_le_rounded 1000 989 7 100 rfl rfl (by decide))
    rw [Nat.mul_comm 50000] at hL
    exact Nat.le_trans hL (Nat.mul_le_mul_right 50000 h1Q)
  have hFlat : ∀ (a b c d e f n1 n2 n3 n4 : Nat),
      ((((a + (b + (c + (d + (e + f + n1) + n2) + n3) + n4) + 1 + 5) + 1 + 2))) =
      a + b + c + f + ((d + e) + (n1 + n2 + n3 + n4) + 9) := by
    clear hYC hXM hYM hTail h1Q; intros; omega
  have hAssocN : ∀ (x y z : Nat), x + y + z = x + (y + z) := fun _ _ _ => Nat.add_assoc _ _ _
  rw [hAssocN _ N (N * 15), hAssocN _ N (N * 15), hAssocN _ N (N * 3), hAssocN _ N (N * 3)]
  rw [hFlat]
  have hSum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hYC hXM) hYM)
    (Nat.le_refl (Q * 50000))) hTail
  have hQSum : Q * 150000 + Q * 100000 + Q * 100000 + Q * 50000 + Q * 50000 ≤ Q * 1000000 := by
    rw [← Nat.mul_add Q, ← Nat.mul_add Q, ← Nat.mul_add Q, ← Nat.mul_add Q]
    exact Nat.mul_le_mul_left Q (nat_le_scaled 10000 45 100 rfl rfl (by decide))
  exact Nat.le_trans hSum hQSum

/-- Quadratic block helper for `bitNotStep_inner4_arith` (GMP-safe). -/
private theorem inner4_quad_block (k a b c d e : Nat)
    (h1 : a + 32000 + b + 40000 + 9000 ≤ 150000)
    (h2 : 5 * (a + 32000 + b) + c + d + 36000 + e ≤ 600000) :
    (k + 4 + 1) * (a + 8000 * (k + 4) + b) + c + d + 9000 * (k + 4) + e ≤
      15000 * (k * k) + 150000 * k + 600000 := by
  have hRe4 : ∀ u v w z : Nat, u + (v + w) + z = v + (u + w + z) := fun _ _ _ _ => by omega
  have hReQ : ∀ u v w z : Nat, u + v + (w + z) = u + (v + w) + z := fun _ _ _ _ => by omega
  have hC : ∀ q l1 c1 c2 c3 l2 c4 c5 : Nat,
      q + l1 + c1 + c2 + c3 + (l2 + c4) + c5 = q + (l1 + l2) + (c1 + c2 + c3 + c4 + c5) :=
    fun _ _ _ _ _ _ _ _ => by omega
  have hA : a + 8000 * (k + 4) + b = 8000 * k + (a + 32000 + b) := by
    rw [Nat.mul_add 8000 k 4, show 8000 * 4 = 32000 from rfl, hRe4]
  have hM : (k + 4 + 1) * (8000 * k + (a + 32000 + b)) =
      8000 * (k * k) + (a + 32000 + b + 40000) * k + 5 * (a + 32000 + b) := by
    rw [show k + 4 + 1 = k + 5 from rfl, Nat.add_mul k 5, Nat.mul_add k, Nat.mul_add 5,
      Nat.mul_left_comm k 8000 k, ← Nat.mul_assoc 5 8000 k, show 5 * 8000 = 40000 from rfl,
      Nat.mul_comm k (a + 32000 + b), hReQ, ← Nat.add_mul (a + 32000 + b) 40000 k]
  rw [hA, hM, Nat.mul_add 9000 k 4, show 9000 * 4 = 36000 from rfl, hC,
    ← Nat.add_mul (a + 32000 + b + 40000) 9000 k]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right (k * k) (nat_le_scaled 1000 8 15 rfl rfl (by decide)))
      (Nat.mul_le_mul_right k h1)) h2

/-- Pure `Nat` budget bound for the 4-cut inner block in `g0StarB_bitNotStep_core_at_L`. -/
private theorem bitNotStep_inner4_arith (N : Nat) (hN4 : 4 ≤ N) :
    ((N + 1) * (14000 + 14000 + 8500) + 14000 + 14000 + 8500) +
      (((N + 1) * (14000 + 12500 + 8000 * N + 26000) + 14000 + 12500 + 9000 * N + 28000) +
        (((N + 1) * (14000 + 12500 + 14000 + 7100) + 14000 + 12500 + 14000 + 7100) +
          (((N + 1) * (14000 + 9000 + 8000 * N + 26000) + 14000 + 9000 + 9000 * N + 28000) +
            ((400 * 1 + 1000) + (400 * 1 + 1000) + 2 + 5) + 9 + 5) + 5 + 5) + 9 + 5) + 7 + 5 ≤
    (N + 2) * (N + 2) * 50000 := by
  have hk : N = (N - 4) + 4 := by omega
  generalize N - 4 = k at hk
  subst hk
  have hReQ : ∀ a b c d : Nat, a + b + (c + d) = a + (b + c) + d := fun _ _ _ _ => by omega
  have hB1 : (k + 4 + 1) * (14000 + 14000 + 8500) + 14000 + 14000 + 8500 ≤
      100000 * k + 300000 := by
    rw [show k + 4 + 1 = k + 5 from rfl, show 14000 + 14000 + 8500 = 36500 from rfl,
      Nat.add_mul k 5, Nat.mul_comm k, Nat.add_assoc (36500 * k), Nat.add_assoc (36500 * k),
      Nat.add_assoc (36500 * k)]
    exact Nat.add_le_add (Nat.mul_le_mul_right k (nat_le_scaled 500 73 200 rfl rfl (by decide)))
      (nat_le_scaled 1000 219 300 rfl rfl (by decide))
  have hB2 := inner4_quad_block k (14000 + 12500) 26000 14000 12500 28000
    (nat_le_scaled 500 267 300 rfl rfl (by decide))
    (nat_le_scaled 1000 513 600 rfl rfl (by decide))
  have hB3 : (k + 4 + 1) * (14000 + 12500 + 14000 + 7100) + 14000 + 12500 + 14000 + 7100 ≤
      100000 * k + 300000 := by
    rw [show k + 4 + 1 = k + 5 from rfl, show 14000 + 12500 + 14000 + 7100 = 47600 from rfl,
      Nat.add_mul k 5, Nat.mul_comm k, Nat.add_assoc (47600 * k), Nat.add_assoc (47600 * k),
      Nat.add_assoc (47600 * k), Nat.add_assoc (47600 * k)]
    exact Nat.add_le_add (Nat.mul_le_mul_right k (nat_le_scaled 200 238 500 rfl rfl (by decide)))
      (nat_le_rounded 1000 400 286 300 rfl rfl (by decide))
  have hB4 : (k + 4 + 1) * (14000 + 9000 + 8000 * (k + 4) + 26000) +
      14000 + 9000 + 9000 * (k + 4) + 28000 +
      ((400 * 1 + 1000) + (400 * 1 + 1000) + 2 + 5) + 9 + 5 + 5 + 5 + 9 + 5 + 7 + 5 ≤
      15000 * (k * k) + 150000 * k + 600000 := by
    have hC : ((400 * 1 + 1000) + (400 * 1 + 1000) + 2 + 5) = 2807 := rfl
    have hT : ∀ a : Nat, a + 28000 + 2807 + 9 + 5 + 5 + 5 + 9 + 5 + 7 + 5 = a + 30857 := by
      clear hB1 hB2 hB3 hReQ hN4 hC; intros; omega
    rw [hC, hT]
    exact inner4_quad_block k (14000 + 9000) 26000 14000 9000 30857
      (nat_le_scaled 1000 130 150 rfl rfl (by decide))
      (nat_le_rounded 1000 143 495 600 rfl rfl (by decide))
  have hR : (k + 4 + 2) * (k + 4 + 2) * 50000 =
      50000 * (k * k) + 600000 * k + 1800000 := by
    rw [show k + 4 + 2 = k + 6 from rfl, Nat.add_mul k 6, Nat.mul_add k, Nat.mul_add 6,
      Nat.add_mul (k * k + k * 6), Nat.add_mul (k * k) (k * 6), Nat.mul_comm (k * k) 50000,
      Nat.add_mul (6 * k) (6 * 6), hReQ, Nat.mul_comm k 6, Nat.mul_assoc 6 k 50000,
      Nat.mul_comm k 50000, ← Nat.mul_assoc 6 50000 k, ← Nat.add_mul (6 * 50000) (6 * 50000) k]
  have hFlat : ∀ b1 b2 b3 b4 c : Nat,
      b1 + (b2 + (b3 + (b4 + c + 9 + 5) + 5 + 5) + 9 + 5) + 7 + 5 =
      b1 + b2 + b3 + (b4 + c + 9 + 5 + 5 + 5 + 9 + 5 + 7 + 5) := by
    clear hB1 hB2 hB3 hB4 hR hReQ hN4; intros; omega
  rw [hFlat, hR]
  have hSum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hB1 hB2) hB3) hB4
  have hComb : (100000 * k + 300000) + (15000 * (k * k) + 150000 * k + 600000) +
      (100000 * k + 300000) + (15000 * (k * k) + 150000 * k + 600000) =
      (15000 + 15000) * (k * k) + (100000 + 150000 + 100000 + 150000) * k +
        (300000 + 600000 + 300000 + 600000) := by
    have hP : ∀ q1 q2 l1 l2 l3 l4 c1 c2 c3 c4 : Nat,
        (l1 + c1) + (q1 + l2 + c2) + (l3 + c3) + (q2 + l4 + c4) =
        (q1 + q2) + (l1 + l2 + l3 + l4) + (c1 + c2 + c3 + c4) := by
      clear hB1 hB2 hB3 hB4 hR hFlat hSum hReQ hN4; intros; omega
    rw [Nat.add_mul 15000 15000 (k * k),
      Nat.add_mul (100000 + 150000 + 100000) 150000 k,
      Nat.add_mul (100000 + 150000) 100000 k, Nat.add_mul 100000 150000 k]
    exact hP _ _ _ _ _ _ _ _ _ _
  rw [hComb] at hSum
  exact Nat.le_trans hSum (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right (k * k) (nat_le_scaled 10000 3 5 rfl rfl (by decide)))
      (Nat.mul_le_mul_right k (nat_le_scaled 100000 5 6 rfl rfl (by decide))))
    (Nat.le_refl _))

/-- Pure `G_0^*` masked-complement core for a fixed highest-bit length `L ≤ Wc` in `bitNotStep`:
derives `chSABNY.wire N` once `bitNotWordTarget` has been evaluated for both `bnxV` and `bnyV`. -/
private def g0StarB_bitNotStep_core_at_L {Wc WcY Wx Wy Wsy Wa Wsa N : Nat} (hWcY : WcY = Wc)
    {cV : BitVecQ Wc} {xV xCV : BitVecQ Wx} {yV yRV : BitVecQ Wy}
    {syV : BitVecQ Wsy} {aV : BitVecQ Wa} {saV : BitVecQ Wsa}
    {bnxV : BitVecQ (Wc + 1)} {bnyV : BitVecQ (WcY + 1)}
    (hc : BitVecAtom cV) (hx : BitVecAtom xV) (hxC : BitVecAtom xCV)
    (hy : BitVecAtom yV) (hyR : BitVecAtom yRV) (hsy : BitVecAtom syV)
    (ha : BitVecAtom aV) (hsa : BitVecAtom saV)
    (hbnx : BitVecAtom bnxV) (hbny : BitVecAtom bnyV)
    {Γ Δ : List QForm}
    (hBotIff : qIff .bot .bot ∈ Γ)
    (chXC : LeChain Γ xV cV N 9000) (hXCTop : chXC.wire N ∈ Γ)
    (chSYX : LeChain Γ syV xV N 12500) (hSYXTop : chSYX.wire N ∈ Γ)
    (chABNX : LeChain Γ aV bnxV N 12500) (hABNXTop : chABNX.wire N ∈ Γ)
    (chSABNY : LeChain Γ saV bnyV N 9000)
    (chYS : LeChain Γ yV syV N 14000)
    (chYX : LeChain Γ yV xV N 14000)
    (chYC : LeChain Γ yV cV N 14000)
    (chXY : LeChain Γ xV yV N 14000)
    (chComp : LeChain Γ bnyV bnxV N 14000)
    (chBNYA : LeChain Γ bnyV aV N 14000)
    (hN : Wc + Wx + Wy + Wa + 4 ≤ N)
    (hSuccY : ∀ k < N, bvSuccBit yV syV k ∈ Γ)
    (hSuccA : ∀ k < N, bvSuccBit aV saV k ∈ Γ)
    (hEqXC : ∀ k < Nat.max Wx Wx, bvBitEq xV xCV k ∈ Γ)
    (hEqYR : ∀ k < Nat.max Wy Wy, bvBitEq yV yRV k ∈ Γ)
    (L : Nat) (hL : L ≤ Wc)
    (hHiBotC : ∀ j, L ≤ j → j < Wc → qIff (bitAt cV j) .bot ∈ Γ)
    (hBNXSpec : ∀ j < Wc + 2, targetSpec (bitNotWordTarget xCV) L bnxV j ∈ Γ)
    (hBNYSpec : ∀ j < WcY + 2, targetSpec (bitNotWordTarget yRV) L bnyV j ∈ Γ) :
    GStarBounded 0 Γ (chSABNY.wire N :: Δ)
      (polyCost ((N + 2) * (N + 2) * 1000000) Γ Δ) := by
  cases hWcY
  let goal := chSABNY.wire N
  have hGoalSz : qSize goal ≤ 1 := Nat.le_of_eq (chSABNY.wire_atom N (Nat.le_refl N)).2
  have hWyN : Wy < N := by omega
  have hWaN : Wa < N := by omega
  let dYC0 := g0StarB_chain_y_le_c hy hsy hy hx hc chYS chYS rfl chSYX hSYXTop chYX chXC hXCTop
    chYC hWyN hSuccY (Δ := goal :: Δ)
  let Γ0 := chYC.wire N :: Γ
  have s0 : ∀ q ∈ Γ, q ∈ Γ0 := fun _ h => List.mem_cons_of_mem _ h
  let mask := constTopVec L
  have hmk := bitVecAtom_constTopVec L
  let F_xm : Nat → QForm := fun k => .imp (bitAt xV k) (bitAt mask k)
  let F_ym : Nat → QForm := fun k => .imp (bitAt yV k) (bitAt mask k)
  let F_bnx : Nat → QForm := fun k => qIff (bitAt bnxV k) (.and (bitAt mask k) (.neg (bitAt xV k)))
  let F_bny : Nat → QForm := fun k => qIff (bitAt bnyV k) (.and (bitAt mask k) (.neg (bitAt yV k)))
  have hQF_xm : ∀ k, IsQFree (F_xm k) = true := fun k => by
    have ha0 := isQFree_bitAt hx k; have hb0 := isQFree_bitAt hmk k
    simp only [F_xm, mask, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha0 hb0 ⊢
    exact ⟨⟨ha0.1, hb0.1⟩, ha0.2, hb0.2⟩
  have hQF_ym : ∀ k, IsQFree (F_ym k) = true := fun k => by
    have ha0 := isQFree_bitAt hy k; have hb0 := isQFree_bitAt hmk k
    simp only [F_ym, mask, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha0 hb0 ⊢
    exact ⟨⟨ha0.1, hb0.1⟩, ha0.2, hb0.2⟩
  have hQF_bnx : ∀ k, IsQFree (F_bnx k) = true := fun k => by
    have ha0 := isQFree_bitAt hbnx k
    have hb0 := isQFree_bitAt hmk k
    have hc0 := isQFree_bitAt hx k
    apply isQFree_qIff ha0
    simp only [mask, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hb0 hc0 ⊢
    exact ⟨⟨hb0.1, hc0.1⟩, hb0.2, hc0.2⟩
  have hQF_bny : ∀ k, IsQFree (F_bny k) = true := fun k => by
    have ha0 := isQFree_bitAt hbny k
    have hb0 := isQFree_bitAt hmk k
    have hc0 := isQFree_bitAt hy k
    apply isQFree_qIff ha0
    simp only [mask, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hb0 hc0 ⊢
    exact ⟨⟨hb0.1, hc0.1⟩, hb0.2, hc0.2⟩
  have hSz_xm : ∀ k < N, qSize (F_xm k) ≤ 3 := fun k _ => by
    dsimp only [F_xm, mask]; simp only [qSize, qSize_bitAt hx k, qSize_bitAt hmk k]; decide
  have hSz_ym : ∀ k < N, qSize (F_ym k) ≤ 3 := fun k _ => by
    dsimp only [F_ym, mask]; simp only [qSize, qSize_bitAt hy k, qSize_bitAt hmk k]; decide
  have hSz_bnx : ∀ k < N, qSize (F_bnx k) ≤ 15 := fun k _ => by
    dsimp only [F_bnx, mask, qIff]
    simp only [qSize, qSize_bitAt hbnx k, qSize_bitAt hmk k, qSize_bitAt hx k]; decide
  have hSz_bny : ∀ k < N, qSize (F_bny k) ≤ 15 := fun k _ => by
    dsimp only [F_bny, mask, qIff]
    simp only [qSize, qSize_bitAt hbny k, qSize_bitAt hmk k, qSize_bitAt hy k]; decide
  let Γ1 := accumList F_xm N ++ Γ0
  let Γ2 := accumList F_ym N ++ Γ1
  let Γ3 := accumList F_bnx N ++ Γ2
  let Γ4 := accumList F_bny N ++ Γ3
  have s01 : ∀ q ∈ Γ0, q ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have s02 : ∀ q ∈ Γ0, q ∈ Γ2 := fun _ h => List.mem_append_right _ (s01 _ h)
  have s03 : ∀ q ∈ Γ0, q ∈ Γ3 := fun _ h => List.mem_append_right _ (s02 _ h)
  have s04 : ∀ q ∈ Γ0, q ∈ Γ4 := fun _ h => List.mem_append_right _ (s03 _ h)
  let qComp := qIff (chComp.wire N) (chXY.wire N)
  let qSYX := qIff (chSYX.wire N) (.neg (chXY.wire N))
  let qTrans := QForm.imp (.and (chBNYA.wire N) (chABNX.wire N)) (chComp.wire N)
  let qSAB := qIff (chSABNY.wire N) (.neg (chBNYA.wire N))
  have hqCompQ : IsQFree qComp = true :=
    isQFree_qIff (chComp.wire_atom N (Nat.le_refl N)).1 (chXY.wire_atom N (Nat.le_refl N)).1
  have hqSYXQ : IsQFree qSYX = true := by
    have hb := (chXY.wire_atom N (Nat.le_refl N)).1
    exact isQFree_qIff (chSYX.wire_atom N (Nat.le_refl N)).1
      (by simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hb ⊢; exact hb)
  have hqTransQ : IsQFree qTrans = true := by
    have ha0 := (chBNYA.wire_atom N (Nat.le_refl N)).1
    have hb0 := (chABNX.wire_atom N (Nat.le_refl N)).1
    have hc0 := (chComp.wire_atom N (Nat.le_refl N)).1
    simp only [qTrans, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha0 hb0 hc0 ⊢
    exact ⟨⟨⟨ha0.1, hb0.1⟩, hc0.1⟩, ⟨ha0.2, hb0.2⟩, hc0.2⟩
  have hqSABQ : IsQFree qSAB = true := by
    have hb := (chBNYA.wire_atom N (Nat.le_refl N)).1
    exact isQFree_qIff (chSABNY.wire_atom N (Nat.le_refl N)).1
      (by simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hb ⊢; exact hb)
  have hqCompS : qSize qComp ≤ 7 := by
    dsimp only [qComp, qIff]
    simp only [qSize, (chComp.wire_atom N (Nat.le_refl N)).2,
      (chXY.wire_atom N (Nat.le_refl N)).2]; decide
  have hqSYXS : qSize qSYX ≤ 9 := by
    dsimp only [qSYX, qIff]
    simp only [qSize, (chSYX.wire_atom N (Nat.le_refl N)).2,
      (chXY.wire_atom N (Nat.le_refl N)).2]; decide
  have hqTransS : qSize qTrans ≤ 5 := by
    dsimp only [qTrans]
    simp only [qSize, (chBNYA.wire_atom N (Nat.le_refl N)).2,
      (chABNX.wire_atom N (Nat.le_refl N)).2, (chComp.wire_atom N (Nat.le_refl N)).2]; decide
  have hqSABS : qSize qSAB ≤ 9 := by
    dsimp only [qSAB, qIff]
    simp only [qSize, (chSABNY.wire_atom N (Nat.le_refl N)).2,
      (chBNYA.wire_atom N (Nat.le_refl N)).2]; decide
  let dComp := g0StarB_leComplement hx hy hbnx hbny hmk
    (chXY.lift (fun _ h => s04 _ (s0 _ h)))
    (chComp.lift (fun _ h => s04 _ (s0 _ h)))
    (fun k hk => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt F_xm hk)))))
    (fun k hk => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (mem_accumList_of_lt F_ym hk))))
    (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt F_bnx hk)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt F_bny hk))
    (Δ := goal :: Δ)
  let dSYX := g0StarB_succ_le_iff_not_le hx hy hsy (Γ := qComp :: Γ4) (Δ := goal :: Δ)
    (chXY.lift (fun _ h => List.mem_cons_of_mem _ (s04 _ (s0 _ h))))
    (chSYX.lift (fun _ h => List.mem_cons_of_mem _ (s04 _ (s0 _ h))))
    hWyN (fun k hk => List.mem_cons_of_mem _ (s04 _ (s0 _ (hSuccY k hk))))
  let dTrans := g0StarB_leTrans hbny ha hbnx (Γ := qSYX :: qComp :: Γ4) (Δ := goal :: Δ)
    (chBNYA.lift (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (s0 _ h)))))
    (chABNX.lift (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (s0 _ h)))))
    (chComp.lift (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (s0 _ h)))))
  let dSAB := g0StarB_succ_le_iff_not_le hbny ha hsa
    (Γ := qTrans :: qSYX :: qComp :: Γ4) (Δ := goal :: Δ)
    (chBNYA.lift (fun _ h => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (s0 _ h))))))
    (chSABNY.lift (fun _ h => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (s0 _ h))))))
    hWaN (fun k hk => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (s0 _ (hSuccA k hk))))))
  let dNotBNYA := g0StarBRule (k := 5)
    ![chSYX.wire N, chABNX.wire N, chComp.wire N, chXY.wire N, chBNYA.wire N]
    (fun r => by
      fin_cases r
      · exact (chSYX.wire_atom N (Nat.le_refl N)).1
      · exact (chABNX.wire_atom N (Nat.le_refl N)).1
      · exact (chComp.wire_atom N (Nat.le_refl N)).1
      · exact (chXY.wire_atom N (Nat.le_refl N)).1
      · exact (chBNYA.wire_atom N (Nat.le_refl N)).1)
    [.var 0, .var 1, BoolForm.iff (.var 2) (.var 3),
     BoolForm.iff (.var 0) (.neg (.var 3)),
     .imp (.and (.var 4) (.var 1)) (.var 2)]
    (.neg (.var 4))
    (qSAB :: qTrans :: qSYX :: qComp :: Γ4) (goal :: Δ) bitNotStep_notBNYA_valid
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (s0 _ hSYXTop)))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s04 _ (s0 _ hABNXTop)))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (chSYX.wire_atom N (Nat.le_refl N)).2
      · exact Nat.le_of_eq (chABNX.wire_atom N (Nat.le_refl N)).2
      · exact Nat.le_of_eq (chComp.wire_atom N (Nat.le_refl N)).2
      · exact Nat.le_of_eq (chXY.wire_atom N (Nat.le_refl N)).2
      · exact Nat.le_of_eq (chBNYA.wire_atom N (Nat.le_refl N)).2)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide), by decide⟩
  let dSaRule := (g0StarBRuleR (k := 2) ![chBNYA.wire N, chSABNY.wire N]
    (fun r => by
      fin_cases r
      · exact (chBNYA.wire_atom N (Nat.le_refl N)).1
      · exact (chSABNY.wire_atom N (Nat.le_refl N)).1)
    [.neg (.var 0), BoolForm.iff (.var 1) (.neg (.var 0))] (.var 1)
    (.neg (chBNYA.wire N) :: qSAB :: qTrans :: qSYX :: qComp :: Γ4) Δ bitNotStep_sa_valid
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (chBNYA.wire_atom N (Nat.le_refl N)).2
      · exact Nat.le_of_eq (chSABNY.wire_atom N (Nat.le_refl N)).2)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩).castRPoly rfl
  have hqNotBNYAQ : IsQFree (.neg (chBNYA.wire N)) = true := by
    have hb := (chBNYA.wire_atom N (Nat.le_refl N)).1
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hb ⊢; exact hb
  have hqNotBNYAS : qSize (.neg (chBNYA.wire N)) ≤ 2 := by
    simp only [qSize, (chBNYA.wire_atom N (Nat.le_refl N)).2]; decide
  let dEndRule := g0StarBCutPolyGen 2 hqNotBNYAQ hqNotBNYAS dNotBNYA dSaRule
  let dInner4 : GStarBounded 0 Γ4 (goal :: Δ)
      (0 + polyCost ((N + 2) * (N + 2) * 50000) Γ4 (goal :: Δ)) := by
    let dCuts := g0StarBCutPolyGen 7 hqCompQ hqCompS dComp
      (g0StarBCutPolyGen 9 hqSYXQ hqSYXS dSYX
        (g0StarBCutPolyGen 5 hqTransQ hqTransS dTrans
          (g0StarBCutPolyGen 9 hqSABQ hqSABS dSAB dEndRule)))
    refine (dCuts.mono (polyCost_mono (bitNotStep_inner4_arith N (by omega)) Γ4 (goal :: Δ))).toZeroAdd
  let d4 := g0StarB_seq_ctx (K₁ := N) (Q₁ := N * 15)
    (Nat.le_of_eq (accumList_length F_bny N)) (qListSize_accumList_le F_bny 15 N hSz_bny)
    (fun B dB0 => g0StarBAccumCuts F_bny hQF_bny 3000 15 B N hSz_bny
      (fun k _ => g0StarB_bitNot_mask_bit hy hyR hbny L hL
        (fun j hj => List.mem_append_right _ (s03 _ (s0 _ (hEqYR j hj))))
        (fun j hj => List.mem_append_right _ (s03 _ (s0 _ (hBNYSpec j hj)))) k) dB0)
    dInner4
  let d3 := g0StarB_seq_ctx (K₁ := N) (Q₁ := N * 15)
    (Nat.le_of_eq (accumList_length F_bnx N)) (qListSize_accumList_le F_bnx 15 N hSz_bnx)
    (fun B dB0 => g0StarBAccumCuts F_bnx hQF_bnx 3000 15 B N hSz_bnx
      (fun k _ => g0StarB_bitNot_mask_bit hx hxC hbnx L hL
        (fun j hj => List.mem_append_right _ (s02 _ (s0 _ (hEqXC j hj))))
        (fun j hj => List.mem_append_right _ (s02 _ (s0 _ (hBNXSpec j hj)))) k) dB0)
    d4
  let d2 := g0StarB_seq_ctx (K₁ := N) (Q₁ := N * 3)
    (Nat.le_of_eq (accumList_length F_ym N)) (qListSize_accumList_le F_ym 3 N hSz_ym)
    (fun B dB0 => g0StarBAccumCuts F_ym hQF_ym
      ((N + 1) * (14000 + 2000) + 2 * 14000 + 7000) 3 B N hSz_ym
      (fun k hk => g0StarB_le_mask_bit hy hc
        (List.mem_append_right _ (s01 _ (s0 _ hBotIff)))
        (chYC.lift (fun _ h => List.mem_append_right _ (s01 _ (s0 _ h))))
        (List.mem_append_right _ (s01 _ List.mem_cons_self))
        L (fun j hLj hjW => List.mem_append_right _ (s01 _ (s0 _ (hHiBotC j hLj hjW))))
        k hk) dB0)
    d3
  let d1 := (g0StarB_seq_ctx (K₁ := N) (Q₁ := N * 3)
    (Nat.le_of_eq (accumList_length F_xm N)) (qListSize_accumList_le F_xm 3 N hSz_xm)
    (fun B dB0 => g0StarBAccumCuts F_xm hQF_xm
      ((N + 1) * (9000 + 2000) + 2 * 9000 + 7000) 3 B N hSz_xm
      (fun k hk => g0StarB_le_mask_bit hx hc
        (List.mem_append_right _ (s0 _ hBotIff))
        (chXC.lift (fun _ h => List.mem_append_right _ (s0 _ h)))
        (List.mem_append_right _ (s0 _ hXCTop))
        L (fun j hLj hjW => List.mem_append_right _ (s0 _ (hHiBotC j hLj hjW)))
        k hk) dB0)
    d2).ofZeroAdd
  let dFin := (g0StarBCutPolyGen 1 (chYC.wire_atom N (Nat.le_refl N)).1
    (Nat.le_of_eq (chYC.wire_atom N (Nat.le_refl N)).2) dYC0 d1).dropRPoly (R := goal) (Rsz := 1)
    hGoalSz
  exact dFin.mono (polyCost_mono (bitNotStep_core_at_L_arith N) Γ Δ)

/-- Fixed-`L` rank-`1` branch for `g1StarB_t12_bitNotStep_part2`: lifts `cBitSpec` and
`g0StarB_bitNotLen_fixedL` on both `bnx` and `bny`, then calls `g0StarB_bitNotStep_core_at_L`. -/
private def g1StarB_bitNotStep_branch_at_L {wsX wsY : Fin 2 → Nat}
    {Wsy Wa Wsa N : Nat}
    {cBNX cTotC cBNY cTotR : QCircuit} {bC bR : Nat}
    (wBNX : ∀ i : Fin 2, Fin (wsX i) → Nat) (hBNXLt : ∀ i j, wBNX i j < cBNX.size)
    (eBNX : (compileFunc cBNX (bitNotLenPV1 (b := false)) wBNX hBNXLt).circuit.Extends cTotC)
    (wBNY : ∀ i : Fin 2, Fin (wsY i) → Nat) (hBNYLt : ∀ i j, wBNY i j < cBNY.size)
    (eBNY : (compileFunc cBNY (bitNotLenPV1 (b := false)) wBNY hBNYLt).circuit.Extends cTotR)
    (hY0 : wsY 0 = wsX 0)
    {cV : BitVecQ (wsX 0)} {xV : BitVecQ (wsX 1)} {yV : BitVecQ (wsY 1)}
    {syV : BitVecQ Wsy} {aV : BitVecQ Wa} {saV : BitVecQ Wsa}
    (hc : BitVecAtom cV) (hx : BitVecAtom xV) (hy : BitVecAtom yV)
    (hsy : BitVecAtom syV) (ha : BitVecAtom aV) (hsa : BitVecAtom saV)
    {Γ Δ : List QForm}
    (hBotIff : qIff .bot .bot ∈ Γ)
    (hDefC : ∀ φ ∈ circuitDefList cTotC bC, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (chXC : LeChain Γ xV cV N 9000) (hXCTop : chXC.wire N ∈ Γ)
    (chSYX : LeChain Γ syV xV N 12500) (hSYXTop : chSYX.wire N ∈ Γ)
    (chABNX : LeChain Γ aV
      (circuitBitVec bC (compileFunc cBNX (bitNotLenPV1 (b := false)) wBNX hBNXLt).wires) N 12500)
    (hABNXTop : chABNX.wire N ∈ Γ)
    (chSABNY : LeChain Γ saV
      (circuitBitVec bR (compileFunc cBNY (bitNotLenPV1 (b := false)) wBNY hBNYLt).wires) N 9000)
    (chYS : LeChain Γ yV syV N 14000)
    (chYX : LeChain Γ yV xV N 14000)
    (chYC : LeChain Γ yV cV N 14000)
    (chXY : LeChain Γ xV yV N 14000)
    (chComp : LeChain Γ
      (circuitBitVec bR (compileFunc cBNY (bitNotLenPV1 (b := false)) wBNY hBNYLt).wires)
      (circuitBitVec bC (compileFunc cBNX (bitNotLenPV1 (b := false)) wBNX hBNXLt).wires) N 14000)
    (chBNYA : LeChain Γ
      (circuitBitVec bR (compileFunc cBNY (bitNotLenPV1 (b := false)) wBNY hBNYLt).wires) aV N 14000)
    (hN : wsX 0 + wsX 1 + wsY 1 + Wa + 4 ≤ N)
    (hSuccY : ∀ k < N, bvSuccBit yV syV k ∈ Γ)
    (hSuccA : ∀ k < N, bvSuccBit aV saV k ∈ Γ)
    (hEqCC : ∀ k < Nat.max (wsX 0) (wsX 0), bvBitEq cV (circuitBitVec bC (wBNX 0)) k ∈ Γ)
    (hEqXC : ∀ k < Nat.max (wsX 1) (wsX 1), bvBitEq xV (circuitBitVec bC (wBNX 1)) k ∈ Γ)
    (hEqCR : ∀ k < Nat.max (wsX 0) (wsY 0), bvBitEq cV (circuitBitVec bR (wBNY 0)) k ∈ Γ)
    (hEqYR : ∀ k < Nat.max (wsY 1) (wsY 1), bvBitEq yV (circuitBitVec bR (wBNY 1)) k ∈ Γ)
    (L : Nat) (hL : L ≤ wsX 0)
    (hHiBotC : ∀ j, L ≤ j → j < wsX 0 → qIff (bitAt cV j) .bot ∈ Γ)
    (hTopLC : 0 < L → qIff (bitAt cV (L - 1)) .top ∈ Γ) :
    GStarBounded 1 Γ (chSABNY.wire N :: Δ)
      (polyCost ((2 * N + 8) ^ 9 * 10000000000) Γ (chSABNY.wire N :: Δ)) := by
  let Wc := wsX 0
  let Wx := wsX 1
  let Wy := wsY 1
  have hLY : L ≤ wsY 0 := by rw [hY0]; exact hL
  let goal := chSABNY.wire N
  let bnxV := circuitBitVec bC (compileFunc cBNX (bitNotLenPV1 (b := false)) wBNX hBNXLt).wires
  let bnyV := circuitBitVec bR (compileFunc cBNY (bitNotLenPV1 (b := false)) wBNY hBNYLt).wires
  let xCV := circuitBitVec bC (wBNX 1)
  let yRV := circuitBitVec bR (wBNY 1)
  have hbnx := bitVecAtom_circuitBitVec bC
    (compileFunc cBNX (bitNotLenPV1 (b := false)) wBNX hBNXLt).wires
  have hbny := bitVecAtom_circuitBitVec bR
    (compileFunc cBNY (bitNotLenPV1 (b := false)) wBNY hBNYLt).wires
  have hxC := bitVecAtom_circuitBitVec bC (wBNX 1)
  have hyR := bitVecAtom_circuitBitVec bR (wBNY 1)
  let E1 := accumList (cBitSpec L (circuitBitVec bC (wBNX 0))) Wc
  let E2 := accumList (cBitSpec L (circuitBitVec bR (wBNY 0))) (wsY 0)
  let E3 := accumList (targetSpec (bitNotWordTarget xCV) L bnxV) (Wc + 2)
  let E4 := accumList (targetSpec (bitNotWordTarget yRV) L bnyV) (wsY 0 + 2)
  let Γ1 := E1 ++ Γ
  let Γ2 := E2 ++ Γ1
  let Γ3 := E3 ++ Γ2
  let Γ4 := E4 ++ Γ3
  have s01 : ∀ q ∈ Γ, q ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have s02 : ∀ q ∈ Γ, q ∈ Γ2 := fun _ h => List.mem_append_right _ (s01 _ h)
  have s03 : ∀ q ∈ Γ, q ∈ Γ3 := fun _ h => List.mem_append_right _ (s02 _ h)
  have s04 : ∀ q ∈ Γ, q ∈ Γ4 := fun _ h => List.mem_append_right _ (s03 _ h)
  let dCore : GStarBounded 0 Γ4 (goal :: Δ)
      (0 + polyCost ((N + 2) * (N + 2) * 1000000) Γ4 (goal :: Δ)) :=
    ((g0StarB_bitNotStep_core_at_L hY0 hc hx hxC hy hyR hsy ha hsa hbnx hbny
      (s04 _ hBotIff)
      (chXC.lift s04) (s04 _ hXCTop) (chSYX.lift s04) (s04 _ hSYXTop)
      (chABNX.lift s04) (s04 _ hABNXTop) (chSABNY.lift s04)
      (chYS.lift s04) (chYX.lift s04) (chYC.lift s04) (chXY.lift s04)
      (chComp.lift s04) (chBNYA.lift s04) hN
      (fun k hk => s04 _ (hSuccY k hk)) (fun k hk => s04 _ (hSuccA k hk))
      (fun k hk => s04 _ (hEqXC k hk)) (fun k hk => s04 _ (hEqYR k hk))
      L hL (fun j hLj hjW => s04 _ (hHiBotC j hLj hjW))
      (fun j hj => List.mem_append_right E4 (List.mem_append_left Γ2
        (mem_accumList_of_lt (targetSpec (bitNotWordTarget xCV) L bnxV) hj)))
      (fun j hj => List.mem_append_left Γ3
        (mem_accumList_of_lt (targetSpec (bitNotWordTarget yRV) L bnyV) hj))
      (Δ := Δ)).mono (polyCost_mono_consR _ Γ4 Δ goal)).toZeroAdd
  let d4 := g0StarB_seq_ctx (K₁ := wsY 0 + 2) (Q₁ := (wsY 0 + 2) * 9)
    (Nat.le_of_eq (accumList_length _ (wsY 0 + 2)))
    (qListSize_accumList_le (targetSpec (bitNotWordTarget yRV) L bnyV) 9 (wsY 0 + 2)
      (fun j _ => qSize_targetSpec_le (qSize_bitNotWordTarget_le hyR) L hbny j))
    (fun B dB0 => g0StarB_bitNotLen_fixedL wBNY hBNYLt L hLY eBNY B
      (fun φ hφ => s03 φ (hDefR φ hφ))
      (cBitSpec_hiBot L bR (wBNY 0) (fun j hj => List.mem_append_right E3
        (List.mem_append_left Γ1 (mem_accumList_of_lt (cBitSpec L (circuitBitVec bR (wBNY 0))) hj))))
      (cBitSpec_topL L bR hLY (wBNY 0) (fun j hj => List.mem_append_right E3
        (List.mem_append_left Γ1 (mem_accumList_of_lt (cBitSpec L (circuitBitVec bR (wBNY 0))) hj))))
      dB0) dCore
  let d3 := g0StarB_seq_ctx (K₁ := Wc + 2) (Q₁ := (Wc + 2) * 9)
    (Nat.le_of_eq (accumList_length _ (Wc + 2)))
    (qListSize_accumList_le (targetSpec (bitNotWordTarget xCV) L bnxV) 9 (Wc + 2)
      (fun j _ => qSize_targetSpec_le (qSize_bitNotWordTarget_le hxC) L hbnx j))
    (fun B dB0 => g0StarB_bitNotLen_fixedL wBNX hBNXLt L hL eBNX B
      (fun φ hφ => s02 φ (hDefC φ hφ))
      (cBitSpec_hiBot L bC (wBNX 0) (fun j hj => List.mem_append_right E2
        (List.mem_append_left Γ (mem_accumList_of_lt (cBitSpec L (circuitBitVec bC (wBNX 0))) hj))))
      (cBitSpec_topL L bC hL (wBNX 0) (fun j hj => List.mem_append_right E2
        (List.mem_append_left Γ (mem_accumList_of_lt (cBitSpec L (circuitBitVec bC (wBNX 0))) hj))))
      dB0) d4
  let d2 := g0StarB_seq_ctx (K₁ := wsY 0) (Q₁ := wsY 0 * 7)
    (Nat.le_of_eq (accumList_length _ (wsY 0)))
    (qListSize_accumList_le (cBitSpec L (circuitBitVec bR (wBNY 0))) 7 (wsY 0)
      (fun j _ => qSize_cBitSpec_le L (bitVecAtom_circuitBitVec bR (wBNY 0)) j))
    (fun B dB0 => g0StarB_transfer_cBitSpec hY0 hc (bitVecAtom_circuitBitVec bR (wBNY 0)) L hLY B
      (fun j hj => s01 _ (hEqCR j hj))
      (fun j hLj hjW => s01 _ (hHiBotC j hLj hjW))
      (fun hPos => s01 _ (hTopLC hPos)) dB0) d3
  let d1 := (g0StarB_seq_ctx (K₁ := Wc) (Q₁ := Wc * 7)
    (Nat.le_of_eq (accumList_length _ Wc))
    (qListSize_accumList_le (cBitSpec L (circuitBitVec bC (wBNX 0))) 7 Wc
      (fun j _ => qSize_cBitSpec_le L (bitVecAtom_circuitBitVec bC (wBNX 0)) j))
    (fun B dB0 => g0StarB_transfer_cBitSpec rfl hc (bitVecAtom_circuitBitVec bC (wBNX 0)) L hL B
      hEqCC hHiBotC hTopLC dB0) d2).ofZeroAdd.monoRank (Nat.zero_le 1)
  refine d1.mono (polyCost_mono ?_ Γ (goal :: Δ))
  rw [hY0]
  clear d1 d2 d3 d4 dCore
  let S := 2 * N + 8
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hP9X : (2 * Wc + Wx + 8) ^ 9 ≤ S ^ 9 :=
    Nat.pow_le_pow_left (by dsimp only [S]; omega) 9
  have hP9Y : (2 * Wc + Wy + 8) ^ 9 ≤ S ^ 9 :=
    Nat.pow_le_pow_left (by dsimp only [S]; omega) 9
  have hS2_le_S9 : (N + 2) * (N + 2) ≤ S ^ 9 := by
    have h2 : (N + 2) * (N + 2) ≤ S * S := Nat.mul_le_mul (by dsimp only [S]; omega)
      (by dsimp only [S]; omega)
    have hR : 1 ≤ S * S * S * S * S * S * S :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hS1)
        hS1) hS1) hS1
    have hPow : S ^ 9 = S * S * (S * S * S * S * S * S * S) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hPow]
    have hm := Nat.mul_le_mul h2 hR
    rwa [Nat.mul_one] at hm
  have hRem : (Wc * 3000 + 3000) + (Wc * 3000 + 3000) +
      (Wc + 2) + (Wc + 2) * 9 + (Wc + 2) + (Wc + 2) * 9 +
      Wc + Wc * 7 + Wc + Wc * 7 ≤ S ^ 9 * 1000000 := by
    have hLin : (Wc * 3000 + 3000) + (Wc * 3000 + 3000) +
        (Wc + 2) + (Wc + 2) * 9 + (Wc + 2) + (Wc + 2) * 9 +
        Wc + Wc * 7 + Wc + Wc * 7 ≤ (N + 2) * (N + 2) * 10000 := by
      have h1 : (Wc * 3000 + 3000) + (Wc * 3000 + 3000) +
          (Wc + 2) + (Wc + 2) * 9 + (Wc + 2) + (Wc + 2) * 9 +
          Wc + Wc * 7 + Wc + Wc * 7 ≤ (N + 2) * 10000 := by omega
      have h2 : 1 ≤ N + 2 := by omega
      have hm := Nat.mul_le_mul_right 10000
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (N + 2)).symm) (Nat.mul_le_mul_left (N + 2) h2))
      exact Nat.le_trans h1 hm
    exact Nat.le_trans hLin (Nat.mul_le_mul hS2_le_S9 (Nat.le_of_ble_eq_true rfl))
  have hCore : (N + 2) * (N + 2) * 1000000 ≤ S ^ 9 * 1000000 :=
    Nat.mul_le_mul_right 1000000 hS2_le_S9
  have hRe : ∀ a b x1 y1 c d e f g h i j k : Nat,
      a + (b + (x1 + (y1 + c + d + e) + f + g) + h + i) + j + k =
      x1 + y1 + c + (a + b + d + e + f + g + h + i + j + k) := by
    intros; omega
  rw [hRe]
  have hX := Nat.mul_le_mul_right 4000000000 hP9X
  have hY := Nat.mul_le_mul_right 4000000000 hP9Y
  have hSum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hX hY) hCore) hRem
  rw [← Nat.mul_add (S ^ 9), ← Nat.mul_add (S ^ 9), ← Nat.mul_add (S ^ 9)] at hSum
  exact Nat.le_trans hSum (Nat.mul_le_mul_left (S ^ 9) (Nat.le_of_ble_eq_true rfl))

/-- Part 2 body polynomial envelope for `T12BasicAx.bitNotStep` (`succ(a) ≤ ~c(y)`). -/
def t12BitNotStepPart2BodyPoly {ctx : Nat} (c x y a : PV1Term false ctx) : PolyBound :=
  let nP := ((((termBitPoly c).add (termBitPoly x)).add (termBitPoly y)).add
    (termBitPoly a)).add (PolyBound.const 10)
  let sP := ((PolyBound.const 2).mul nP).add (PolyBound.const 12)
  let s5 := ((sP.mul sP).mul (sP.mul sP)).mul sP
  let s10 := s5.mul s5
  let cS := (((PolyBound.const 4).mul (termCongrPoly c)).add
    ((PolyBound.const 4).mul (termCongrPoly x))).add
    (((PolyBound.const 4).mul (termCongrPoly y)).add
      ((PolyBound.const 4).mul (termCongrPoly a)))
  (cS.add ((PolyBound.const 12000000000).mul s10)).add (PolyBound.const 500000)

/-- Pure `Nat` budget collapse for `g1StarB_t12_bitNotStep_part2` (isolated from circuits). -/
private theorem t12_bitNotStep_part2_arith (Cc Cx Cy Ca Wc Wx Wy Wa S Ctot Out : Nat)
    (hS : 2 * (Wc + Wx + Wy + Wa + 10) + 12 ≤ S)
    (hC : 4 * Cc + 4 * Cx + 4 * Cy + 4 * Ca ≤ Ctot)
    (hOut : Ctot + 12000000000 * (((S * S * (S * S)) * S) * ((S * S * (S * S)) * S)) +
      500000 ≤ Out) :
    let N := Wc + Wx + Wy + Wa + 4
    let P_cases := (Wc + 1) * (((2 * N + 8) ^ 9 * 10000000000) + 4 * Wc + 10) +
      (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100
    let P_ch := ((((((P_cases + 3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) +
      3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) +
      3000 * (N + 1) + 5000)
    let P_bot := 1400 + P_ch + 46 * 1 + 3 * 7 + 30
    let P_sa := ((Wa + 1) * (45000 * ((4 + Wa) * (4 + Wa) * (4 + Wa))) +
      ((N + 1) * (5000 * (N + 2)) + 0) + (Wa + 2) + (Wa + 2) * (8 * (Wa + 2) + 25)) +
      P_bot + 46 * N + 3 * (N * (8 * N + 25)) + 30
    let P_sy := ((Wy + 1) * (45000 * ((4 + Wy) * (4 + Wy) * (4 + Wy))) +
      ((N + 1) * (5000 * (N + 2)) + 0) + (Wy + 2) + (Wy + 2) * (8 * (Wy + 2) + 25)) +
      P_sa + 46 * N + 3 * (N * (8 * N + 25)) + 30
    (Cx + (Ca + (Cc + (Cx + (Cc + (Cy + P_sy + 46 * Wy + 3 * (7 * Wy) + 30) +
      46 * Wc + 3 * (7 * Wc) + 30) + 46 * Wx + 3 * (7 * Wx) + 30) +
      46 * Wc + 3 * (7 * Wc) + 30) + 46 * Wa + 3 * (7 * Wa) + 30) +
      46 * Wx + 3 * (7 * Wx) + 30) + 1 + 2 ≤ Out := by
  dsimp only
  let N := Wc + Wx + Wy + Wa + 4
  let P10 := ((S * S * (S * S)) * S) * ((S * S * (S * S)) * S)
  let P9 := S * S * (S * S) * S * (S * S * (S * S))
  have hS1 : 1 ≤ S := by omega
  have hS10 : 10 ≤ S := by omega
  have hNS : 2 * N + 8 ≤ S := by dsimp only [N]; omega
  have hWc1S : Wc + 1 ≤ S := by omega
  have hPow9 : (2 * N + 8) ^ 9 ≤ P9 := by
    have hPow : (2 * N + 8) ^ 9 =
        (2 * N + 8) * (2 * N + 8) * ((2 * N + 8) * (2 * N + 8)) * (2 * N + 8) *
          ((2 * N + 8) * (2 * N + 8) * ((2 * N + 8) * (2 * N + 8))) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hPow]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hNS hNS) (Nat.mul_le_mul hNS hNS)) hNS)
      (Nat.mul_le_mul (Nat.mul_le_mul hNS hNS) (Nat.mul_le_mul hNS hNS))
  have hS4_le_P10 : S * S * (S * S) ≤ P10 := by
    have hR : 1 ≤ S * ((S * S * (S * S)) * S) :=
      Nat.mul_pos hS1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) (Nat.mul_pos hS1 hS1)) hS1)
    have hm := Nat.mul_le_mul (Nat.le_refl (S * S * (S * S))) hR
    rw [Nat.mul_one] at hm
    dsimp only [P10]; simpa only [Nat.mul_assoc] using hm
  have hS3_le_P10 : S * S * S ≤ P10 := by
    have h1 : S * S * S ≤ S * S * (S * S) := by
      have hm := Nat.mul_le_mul_left (S * S * S) hS1
      simpa only [Nat.mul_one, Nat.mul_assoc] using hm
    exact Nat.le_trans h1 hS4_le_P10
  have hCases : (Wc + 1) * (((2 * N + 8) ^ 9 * 10000000000) + 4 * Wc + 10) +
      (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100 ≤ P10 * 11000000000 := by
    have hMain : (Wc + 1) * ((2 * N + 8) ^ 9 * 10000000000) ≤ P10 * 10000000000 := by
      have hm := Nat.mul_le_mul hWc1S (Nat.mul_le_mul_right 10000000000 hPow9)
      have hEq : S * (P9 * 10000000000) = P10 * 10000000000 := by
        dsimp only [P10, P9]; simp only [Nat.mul_assoc]
      rwa [hEq] at hm
    have hSmall : (Wc + 1) * (4 * Wc + 10) + (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100 ≤
        P10 * 1000000000 := by
      have ha : (Wc + 1) * (4 * Wc + 10) ≤ S * S * S * 10 := by
        have hm := Nat.mul_le_mul hWc1S (by omega : 4 * Wc + 10 ≤ S * 10)
        have h1 : S * (S * 10) ≤ S * S * S * 10 := by
          have hm2 := Nat.mul_le_mul_left (S * S) hS1
          rw [Nat.mul_one] at hm2
          have hm3 := Nat.mul_le_mul_right 10 hm2
          rwa [Nat.mul_assoc S S 10] at hm3
        exact Nat.le_trans hm h1
      have hb : (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) ≤ S * S * S * 6000 := by
        have hm := Nat.mul_le_mul hWc1S (Nat.mul_le_mul (Nat.mul_le_mul_left 6000 hWc1S) hWc1S)
        have hEq : S * (6000 * S * S) = S * S * S * 6000 := by
          rw [Nat.mul_assoc 6000 S S, Nat.mul_comm 6000 (S * S), ← Nat.mul_assoc S (S * S) 6000,
            ← Nat.mul_assoc S S S]
        rwa [hEq] at hm
      have hc0 : 100 ≤ S * S * S * 100 := by
        have hS3 : 1 ≤ S * S * S := Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1
        have hm := Nat.mul_le_mul_right 100 hS3
        rwa [Nat.one_mul] at hm
      have hs := Nat.add_le_add (Nat.add_le_add ha hb) hc0
      rw [← Nat.mul_add (S * S * S), ← Nat.mul_add (S * S * S)] at hs
      exact Nat.le_trans hs (Nat.mul_le_mul hS3_le_P10 (Nat.le_of_ble_eq_true rfl))
    have hDist : (Wc + 1) * (((2 * N + 8) ^ 9 * 10000000000) + 4 * Wc + 10) =
        (Wc + 1) * ((2 * N + 8) ^ 9 * 10000000000) + (Wc + 1) * (4 * Wc + 10) := by
      rw [Nat.add_assoc ((2 * N + 8) ^ 9 * 10000000000), Nat.mul_add]
    rw [hDist]
    have hRe : (Wc + 1) * ((2 * N + 8) ^ 9 * 10000000000) + (Wc + 1) * (4 * Wc + 10) +
        (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100 =
        (Wc + 1) * ((2 * N + 8) ^ 9 * 10000000000) +
        ((Wc + 1) * (4 * Wc + 10) + (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100) := by omega
    rw [hRe]
    have hs := Nat.add_le_add hMain hSmall
    rw [← Nat.mul_add P10] at hs
    exact hs
  have hRest : (Wa + 1) * (45000 * ((4 + Wa) * (4 + Wa) * (4 + Wa))) +
      (Wy + 1) * (45000 * ((4 + Wy) * (4 + Wy) * (4 + Wy))) +
      2 * ((N + 1) * (5000 * (N + 2))) +
      (Wa + 2) * (8 * (Wa + 2) + 25) + (Wy + 2) * (8 * (Wy + 2) + 25) +
      2 * (3 * (N * (8 * N + 25))) +
      (6 * (3000 * (N + 1) + 5000) + 1400 + 46 + 21 + 30 +
        (Wa + 2) + 1 + 46 * N + 30 + (Wy + 2) + 1 + 46 * N + 30 +
        (99 * Wx + 4530 + 99 * Wa + 4530 + 99 * Wc + 4530 +
          99 * Wx + 4530 + 99 * Wc + 4530 + 99 * Wy + 4530)) ≤
      P10 * 1000000000 := by
    have hWa4 : 4 + Wa ≤ S := by omega
    have hWy4 : 4 + Wy ≤ S := by omega
    have hA : (Wa + 1) * (45000 * ((4 + Wa) * (4 + Wa) * (4 + Wa))) ≤
        S * S * (S * S) * 45000 := by
      have hm := Nat.mul_le_mul (by omega : Wa + 1 ≤ S)
        (Nat.mul_le_mul_left 45000 (Nat.mul_le_mul (Nat.mul_le_mul hWa4 hWa4) hWa4))
      have hEq : S * (45000 * (S * S * S)) = S * S * (S * S) * 45000 := by
        rw [Nat.mul_left_comm S 45000, Nat.mul_comm 45000]
        simp only [Nat.mul_assoc]
      rwa [hEq] at hm
    have hB : (Wy + 1) * (45000 * ((4 + Wy) * (4 + Wy) * (4 + Wy))) ≤
        S * S * (S * S) * 45000 := by
      have hm := Nat.mul_le_mul (by omega : Wy + 1 ≤ S)
        (Nat.mul_le_mul_left 45000 (Nat.mul_le_mul (Nat.mul_le_mul hWy4 hWy4) hWy4))
      have hEq : S * (45000 * (S * S * S)) = S * S * (S * S) * 45000 := by
        rw [Nat.mul_left_comm S 45000, Nat.mul_comm 45000]
        simp only [Nat.mul_assoc]
      rwa [hEq] at hm
    have hC0 : 2 * ((N + 1) * (5000 * (N + 2))) ≤ S * S * (S * S) * 10000 := by
      have h1 : (N + 1) * (5000 * (N + 2)) ≤ S * S * 5000 := by
        have hm := Nat.mul_le_mul (by dsimp only [N]; omega : N + 1 ≤ S)
          (Nat.mul_le_mul_left 5000 (by dsimp only [N]; omega : N + 2 ≤ S))
        rwa [Nat.mul_left_comm S 5000 S, Nat.mul_comm 5000 (S * S)] at hm
      have h2 : S * S * 5000 ≤ S * S * (S * S) * 5000 :=
        Nat.mul_le_mul_right 5000
          (by have hm := Nat.mul_le_mul_left (S * S) (Nat.mul_pos hS1 hS1); rwa [Nat.mul_one] at hm)
      have h3 := Nat.mul_le_mul_left 2 (Nat.le_trans h1 h2)
      rwa [Nat.mul_left_comm 2 (S * S * (S * S)) 5000] at h3
    have hQuad : (Wa + 2) * (8 * (Wa + 2) + 25) + (Wy + 2) * (8 * (Wy + 2) + 25) +
        2 * (3 * (N * (8 * N + 25))) ≤ S * S * (S * S) * 500 := by
      have h1 : (Wa + 2) * (8 * (Wa + 2) + 25) ≤ S * S * 40 := by
        have hm := Nat.mul_le_mul (by omega : Wa + 2 ≤ S) (by omega : 8 * (Wa + 2) + 25 ≤ S * 40)
        rwa [← Nat.mul_assoc S S 40] at hm
      have h2 : (Wy + 2) * (8 * (Wy + 2) + 25) ≤ S * S * 40 := by
        have hm := Nat.mul_le_mul (by omega : Wy + 2 ≤ S) (by omega : 8 * (Wy + 2) + 25 ≤ S * 40)
        rwa [← Nat.mul_assoc S S 40] at hm
      have h3 : 2 * (3 * (N * (8 * N + 25))) ≤ S * S * 240 := by
        have hm := Nat.mul_le_mul (by dsimp only [N]; omega : N ≤ S)
          (by dsimp only [N]; omega : 8 * N + 25 ≤ S * 40)
        rw [← Nat.mul_assoc S S 40] at hm
        have hm6 := Nat.mul_le_mul_left 6 hm
        have hL : 2 * (3 * (N * (8 * N + 25))) = 6 * (N * (8 * N + 25)) := by omega
        have hR : 6 * (S * S * 40) = S * S * 240 := by
          rw [Nat.mul_comm 6, Nat.mul_assoc (S * S) 40 6]
        rwa [← hL, hR] at hm6
      have hs := Nat.add_le_add (Nat.add_le_add h1 h2) h3
      rw [← Nat.mul_add (S * S), ← Nat.mul_add (S * S)] at hs
      have hSS : S * S ≤ S * S * (S * S) := by
        have hm := Nat.mul_le_mul_left (S * S) (Nat.mul_pos hS1 hS1); rwa [Nat.mul_one] at hm
      exact Nat.le_trans hs (Nat.mul_le_mul hSS (Nat.le_of_ble_eq_true rfl))
    have hLin : 6 * (3000 * (N + 1) + 5000) + 1400 + 46 + 21 + 30 +
        (Wa + 2) + 1 + 46 * N + 30 + (Wy + 2) + 1 + 46 * N + 30 +
        (99 * Wx + 4530 + 99 * Wa + 4530 + 99 * Wc + 4530 +
          99 * Wx + 4530 + 99 * Wc + 4530 + 99 * Wy + 4530) ≤ S * S * (S * S) * 100000 := by
      clear hA hB hC0 hQuad hCases hPow9 hS4_le_P10 hS3_le_P10 hC hOut
      have h1 : 6 * (3000 * (N + 1) + 5000) + 1400 + 46 + 21 + 30 +
          (Wa + 2) + 1 + 46 * N + 30 + (Wy + 2) + 1 + 46 * N + 30 +
          (99 * Wx + 4530 + 99 * Wa + 4530 + 99 * Wc + 4530 +
            99 * Wx + 4530 + 99 * Wc + 4530 + 99 * Wy + 4530) ≤ S * 20000 := by
        dsimp only [N]; omega
      have hS_S4 : S ≤ S * S * (S * S) := by
        have hm := Nat.mul_le_mul_left S (Nat.mul_pos hS1 (Nat.mul_pos hS1 hS1))
        simpa only [Nat.mul_one, Nat.mul_assoc] using hm
      exact Nat.le_trans h1 (Nat.mul_le_mul hS_S4 (Nat.le_of_ble_eq_true rfl))
    have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB) hC0) hQuad) hLin
    rw [← Nat.mul_add (S * S * (S * S)), ← Nat.mul_add (S * S * (S * S)),
      ← Nat.mul_add (S * S * (S * S)), ← Nat.mul_add (S * S * (S * S))] at hs
    have hRe : ∀ a1 b1 c1 d1 d2 d3 e1 : Nat,
        a1 + b1 + c1 + d1 + d2 + d3 + e1 = a1 + b1 + c1 + (d1 + d2 + d3) + e1 := by
      intros; omega
    rw [hRe]
    exact Nat.le_trans hs (Nat.mul_le_mul hS4_le_P10 (Nat.le_of_ble_eq_true rfl))
  have hCombine : (Cx + (Ca + (Cc + (Cx + (Cc + (Cy +
      (((Wy + 1) * (45000 * ((4 + Wy) * (4 + Wy) * (4 + Wy))) +
        ((N + 1) * (5000 * (N + 2)) + 0) + (Wy + 2) + (Wy + 2) * (8 * (Wy + 2) + 25)) +
        (((Wa + 1) * (45000 * ((4 + Wa) * (4 + Wa) * (4 + Wa))) +
          ((N + 1) * (5000 * (N + 2)) + 0) + (Wa + 2) + (Wa + 2) * (8 * (Wa + 2) + 25)) +
          (1400 +
            ((((((((Wc + 1) * (((2 * N + 8) ^ 9 * 10000000000) + 4 * Wc + 10) +
              (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100) + 3000 * (N + 1) + 5000) +
              3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) +
              3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) + 46 * 1 + 3 * 7 + 30) +
          46 * N + 3 * (N * (8 * N + 25)) + 30) +
        46 * N + 3 * (N * (8 * N + 25)) + 30) +
      46 * Wy + 3 * (7 * Wy) + 30) + 46 * Wc + 3 * (7 * Wc) + 30) +
      46 * Wx + 3 * (7 * Wx) + 30) + 46 * Wc + 3 * (7 * Wc) + 30) +
      46 * Wa + 3 * (7 * Wa) + 30) + 46 * Wx + 3 * (7 * Wx) + 30) + 1 + 2 ≤
      (2 * Cc + 2 * Cx + Cy + Ca) +
      ((Wc + 1) * (((2 * N + 8) ^ 9 * 10000000000) + 4 * Wc + 10) +
        (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100) +
      ((Wa + 1) * (45000 * ((4 + Wa) * (4 + Wa) * (4 + Wa))) +
        (Wy + 1) * (45000 * ((4 + Wy) * (4 + Wy) * (4 + Wy))) +
        2 * ((N + 1) * (5000 * (N + 2))) +
        (Wa + 2) * (8 * (Wa + 2) + 25) + (Wy + 2) * (8 * (Wy + 2) + 25) +
        2 * (3 * (N * (8 * N + 25))) +
        (6 * (3000 * (N + 1) + 5000) + 1400 + 46 + 21 + 30 +
          (Wa + 2) + 1 + 46 * N + 30 + (Wy + 2) + 1 + 46 * N + 30 +
          (99 * Wx + 4530 + 99 * Wa + 4530 + 99 * Wc + 4530 +
            99 * Wx + 4530 + 99 * Wc + 4530 + 99 * Wy + 4530))) := by
    clear hCases hRest hPow9 hS4_le_P10 hS3_le_P10 hC hOut hS hS1 hS10 hNS hWc1S
    have hPure : ∀ (Cc Cx Cy Ca Wc Wx Wy Wa N ZC ZA ZY ZN ZQA ZQY ZQN : Nat),
        (Cx + (Ca + (Cc + (Cx + (Cc + (Cy +
          ((ZY + (ZN + 0) + (Wy + 2) + ZQY) +
            ((ZA + (ZN + 0) + (Wa + 2) + ZQA) +
              (1400 +
                ((((((ZC + 3000 * (N + 1) + 5000) +
                  3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) +
                  3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) +
                  3000 * (N + 1) + 5000) + 46 * 1 + 3 * 7 + 30) +
              46 * N + ZQN + 30) +
            46 * N + ZQN + 30) +
          46 * Wy + 3 * (7 * Wy) + 30) + 46 * Wc + 3 * (7 * Wc) + 30) +
          46 * Wx + 3 * (7 * Wx) + 30) + 46 * Wc + 3 * (7 * Wc) + 30) +
          46 * Wa + 3 * (7 * Wa) + 30) + 46 * Wx + 3 * (7 * Wx) + 30) + 1 + 2 ≤
          (2 * Cc + 2 * Cx + Cy + Ca) + ZC +
          (ZA + ZY + 2 * ZN + ZQA + ZQY + 2 * ZQN +
            (6 * (3000 * (N + 1) + 5000) + 1400 + 46 + 21 + 30 +
              (Wa + 2) + 1 + 46 * N + 30 + (Wy + 2) + 1 + 46 * N + 30 +
              (99 * Wx + 4530 + 99 * Wa + 4530 + 99 * Wc + 4530 +
                99 * Wx + 4530 + 99 * Wc + 4530 + 99 * Wy + 4530))) := by
      intros; omega
    exact hPure Cc Cx Cy Ca Wc Wx Wy Wa N _ _ _ _ _ _ _
  have hTotP10 := Nat.add_le_add hCases hRest
  rw [← Nat.mul_add P10, Nat.mul_comm P10] at hTotP10
  have hAll := Nat.add_le_add (by omega : 2 * Cc + 2 * Cx + Cy + Ca ≤ Ctot) hTotP10
  rw [← Nat.add_assoc] at hAll
  exact Nat.le_trans hCombine (Nat.le_trans hAll (Nat.le_trans (Nat.le_add_right _ 500000) hOut))

/-- Allocates the 6 auxiliary `LeChain`s and runs `gStarB_highestBit_cases` over `cV` for Part 2
of `g1StarB_t12_bitNotStep`. -/
private def g1StarB_bitNotStep_part2_le {wsX wsY : Fin 2 → Nat}
    {Wsy Wa Wsa N : Nat}
    {cBNX cTotC cBNY cTotR : QCircuit} {bC bR : Nat}
    (wBNX : ∀ i : Fin 2, Fin (wsX i) → Nat) (hBNXLt : ∀ i j, wBNX i j < cBNX.size)
    (eBNX : (compileFunc cBNX (bitNotLenPV1 (b := false)) wBNX hBNXLt).circuit.Extends cTotC)
    (wBNY : ∀ i : Fin 2, Fin (wsY i) → Nat) (hBNYLt : ∀ i j, wBNY i j < cBNY.size)
    (eBNY : (compileFunc cBNY (bitNotLenPV1 (b := false)) wBNY hBNYLt).circuit.Extends cTotR)
    (hY0 : wsY 0 = wsX 0)
    {cV : BitVecQ (wsX 0)} {xV : BitVecQ (wsX 1)} {yV : BitVecQ (wsY 1)}
    {syV : BitVecQ Wsy} {aV : BitVecQ Wa} {saV : BitVecQ Wsa}
    (hc : BitVecAtom cV) (hx : BitVecAtom xV) (hy : BitVecAtom yV)
    (hsy : BitVecAtom syV) (ha : BitVecAtom aV) (hsa : BitVecAtom saV)
    {Γ Δ : List QForm}
    (hBotIff : qIff .bot .bot ∈ Γ)
    (hDefC : ∀ φ ∈ circuitDefList cTotC bC, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (chXC : LeChain Γ xV cV N 9000) (hXCTop : chXC.wire N ∈ Γ)
    (chSYX : LeChain Γ syV xV N 12500) (hSYXTop : chSYX.wire N ∈ Γ)
    (chABNX : LeChain Γ aV
      (circuitBitVec bC (compileFunc cBNX (bitNotLenPV1 (b := false)) wBNX hBNXLt).wires) N 12500)
    (hABNXTop : chABNX.wire N ∈ Γ)
    (chSABNY : LeChain Γ saV
      (circuitBitVec bR (compileFunc cBNY (bitNotLenPV1 (b := false)) wBNY hBNYLt).wires) N 9000)
    (hN : wsX 0 + wsX 1 + wsY 1 + Wa + 4 ≤ N) (hWsy : Wsy ≤ N)
    (hSuccY : ∀ k < N, bvSuccBit yV syV k ∈ Γ)
    (hSuccA : ∀ k < N, bvSuccBit aV saV k ∈ Γ)
    (hEqCC : ∀ k < Nat.max (wsX 0) (wsX 0), bvBitEq cV (circuitBitVec bC (wBNX 0)) k ∈ Γ)
    (hEqXC : ∀ k < Nat.max (wsX 1) (wsX 1), bvBitEq xV (circuitBitVec bC (wBNX 1)) k ∈ Γ)
    (hEqCR : ∀ k < Nat.max (wsX 0) (wsY 0), bvBitEq cV (circuitBitVec bR (wBNY 0)) k ∈ Γ)
    (hEqYR : ∀ k < Nat.max (wsY 1) (wsY 1), bvBitEq yV (circuitBitVec bR (wBNY 1)) k ∈ Γ) :
    GStarBounded 1 Γ (chSABNY.wire N :: Δ)
      (polyCost
        ((((((((wsX 0 + 1) * (((2 * N + 8) ^ 9 * 10000000000) + 4 * wsX 0 + 10) +
          (wsX 0 + 1) * (6000 * (wsX 0 + 1) * (wsX 0 + 1)) + 100) +
          3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) +
          3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000) +
          3000 * (N + 1) + 5000) + 3000 * (N + 1) + 5000)
        Γ (chSABNY.wire N :: Δ)) := by
  let Wc := wsX 0
  let outF := chSABNY.wire N
  let P_cases := (Wc + 1) * (((2 * N + 8) ^ 9 * 10000000000) + 4 * Wc + 10) +
    (Wc + 1) * (6000 * (Wc + 1) * (Wc + 1)) + 100
  let P1 := P_cases + 3000 * (N + 1) + 5000
  let P2 := P1 + 3000 * (N + 1) + 5000
  let P3 := P2 + 3000 * (N + 1) + 5000
  let P4 := P3 + 3000 * (N + 1) + 5000
  let P5 := P4 + 3000 * (N + 1) + 5000
  have hbnx := bitVecAtom_circuitBitVec bC
    (compileFunc cBNX (bitNotLenPV1 (b := false)) wBNX hBNXLt).wires
  have hbny := bitVecAtom_circuitBitVec bR
    (compileFunc cBNY (bitNotLenPV1 (b := false)) wBNY hBNYLt).wires
  have hWBNX : funcOutWidth (bitNotLenPV1 (b := false)) wsX = wsX 0 + 1 := by
    dsimp only [funcOutWidth, bitNotLenPV1, onesLenFunc, vec3, vec1]
    rw [nat_zero_max, nat_zero_max]; rfl
  have hWBNY : funcOutWidth (bitNotLenPV1 (b := false)) wsY = wsY 0 + 1 := by
    dsimp only [funcOutWidth, bitNotLenPV1, onesLenFunc, vec3, vec1]
    rw [nat_zero_max, nat_zero_max]; rfl
  exact g1StarB_withLeChain hy hsy N P5 (Nat.max_le.mpr ⟨by omega, hWsy⟩) (Γ := Γ)
    (Δ := outF :: Δ) fun {G1} sub1 chYS =>
  g1StarB_withLeChain hy hx N P4 (Nat.max_le.mpr ⟨by omega, by omega⟩) (Γ := G1)
    (Δ := outF :: Δ) fun {G2} sub2 chYX =>
  g1StarB_withLeChain hy hc N P3 (Nat.max_le.mpr ⟨by omega, by omega⟩) (Γ := G2)
    (Δ := outF :: Δ) fun {G3} sub3 chYC =>
  g1StarB_withLeChain hx hy N P2 (Nat.max_le.mpr ⟨by omega, by omega⟩) (Γ := G3)
    (Δ := outF :: Δ) fun {G4} sub4 chXY =>
  g1StarB_withLeChain hbny hbnx N P1
    (by rw [hWBNY, hWBNX, hY0]; exact Nat.max_le.mpr ⟨by omega, by omega⟩)
    (Γ := G4) (Δ := outF :: Δ) fun {G5} sub5 chComp =>
  g1StarB_withLeChain hbny ha N P_cases
    (by rw [hWBNY, hY0]; exact Nat.max_le.mpr ⟨by omega, by omega⟩)
    (Γ := G5) (Δ := outF :: Δ) fun {G6} sub6 chBNYA => by
    have sub0 : ∀ q ∈ Γ, q ∈ G6 := fun _ h => sub6 _ (sub5 _ (sub4 _ (sub3 _ (sub2 _ (sub1 _ h)))))
    let runBranch := fun (L : Nat) (hL : L ≤ Wc) {GL : List QForm} (hSubL : ∀ q ∈ G6, q ∈ GL)
        (hHi : ∀ j, L ≤ j → j < Wc → qIff (bitAt cV j) .bot ∈ GL)
        (hTop : ∀ (hPos : 0 < L), qIff (bitAt cV (L - 1)) .top ∈ GL) =>
      g1StarB_bitNotStep_branch_at_L wBNX hBNXLt eBNX wBNY hBNYLt eBNY hY0 hc hx hy hsy ha hsa
        (hSubL _ (sub0 _ hBotIff))
        (fun φ hφ => hSubL _ (sub0 _ (hDefC φ hφ))) (fun φ hφ => hSubL _ (sub0 _ (hDefR φ hφ)))
        (chXC.lift (fun _ h => hSubL _ (sub0 _ h))) (hSubL _ (sub0 _ hXCTop))
        (chSYX.lift (fun _ h => hSubL _ (sub0 _ h))) (hSubL _ (sub0 _ hSYXTop))
        (chABNX.lift (fun _ h => hSubL _ (sub0 _ h))) (hSubL _ (sub0 _ hABNXTop))
        (chSABNY.lift (fun _ h => hSubL _ (sub0 _ h)))
        (chYS.lift (fun _ h => hSubL _ (sub6 _ (sub5 _ (sub4 _ (sub3 _ (sub2 _ h)))))))
        (chYX.lift (fun _ h => hSubL _ (sub6 _ (sub5 _ (sub4 _ (sub3 _ h))))))
        (chYC.lift (fun _ h => hSubL _ (sub6 _ (sub5 _ (sub4 _ h)))))
        (chXY.lift (fun _ h => hSubL _ (sub6 _ (sub5 _ h))))
        (chComp.lift (fun _ h => hSubL _ (sub6 _ h))) (chBNYA.lift hSubL) hN
        (fun k hk => hSubL _ (sub0 _ (hSuccY k hk))) (fun k hk => hSubL _ (sub0 _ (hSuccA k hk)))
        (fun k hk => hSubL _ (sub0 _ (hEqCC k hk))) (fun k hk => hSubL _ (sub0 _ (hEqXC k hk)))
        (fun k hk => hSubL _ (sub0 _ (hEqCR k hk))) (fun k hk => hSubL _ (sub0 _ (hEqYR k hk)))
        L hL hHi hTop (Δ := Δ)
    exact gStarB_highestBit_cases (r := 1) hc (Γ := G6) (Δ := outF :: Δ)
      (fun {GL} hSubL hZeroC =>
        runBranch 0 (Nat.zero_le Wc) hSubL (fun j _ hjW => hZeroC j hjW) (fun hPos => nomatch hPos))
      (fun m0 hm0 {GL} hSubL hTopm0 hHi0 =>
        runBranch (m0 + 1) (Nat.succ_le_of_lt hm0) hSubL (fun j hLj hjW => hHi0 j (by omega) hjW)
          (fun _ => by simpa only [Nat.add_sub_cancel] using hTopm0))

/-- Part 2 of `g1StarB_t12_bitNotStep`: derives `succ(a) ≤ ~c(y)` from `succ(y) ≤ x`,
`a ≤ ~c(x)`, and `x ≤ c` in `G_1^*`. -/
private def g1StarB_t12_bitNotStep_part2 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (c x y a : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1
      (translateBussFormPol false m env (.le (succTerm y) x) ::
        translateBussFormPol false m env (.le a (bitNotLenTerm c x)) ::
        translateBussFormPol false m env (.le x c) :: Γ)
      (translateBussFormPol true m env (.le (succTerm a) (bitNotLenTerm c y)) :: Δ)
      (polyCost
        ((unpack3LeProveLePoly (t12BitNotStepPart2BodyPoly c x y a)
          (succTerm y) x a (bitNotLenTerm c x) x c (succTerm a) (bitNotLenTerm c y)).eval M)
        (translateBussFormPol false m env (.le (succTerm y) x) ::
          translateBussFormPol false m env (.le a (bitNotLenTerm c x)) ::
          translateBussFormPol false m env (.le x c) :: Γ)
        (translateBussFormPol true m env (.le (succTerm a) (bitNotLenTerm c y)) :: Δ)) :=
  g1StarB_unpack3Le_proveLeR_g1 env hA hM
    (succTerm y) x a (bitNotLenTerm c x) x c (succTerm a) (bitNotLenTerm c y)
    (t12BitNotStepPart2BodyPoly c x y a) Γ Δ
    (fun bB bC bA bR {Γ' Δ'} hOutB hOutC hOutA hDefB hDefC hDefA hDefR => by
      let Wc := termWidth m c
      let Wx := termWidth m x
      let Wy := termWidth m y
      let Wa := termWidth m a
      let N := Wc + Wx + Wy + Wa + 4
      let cTotB := (compileLeCircuit m env (succTerm y) x).1
      let cTotC := (compileLeCircuit m env a (bitNotLenTerm c x)).1
      let cTotA := (compileLeCircuit m env x c).1
      let cTotR := (compileLeCircuit m env (succTerm a) (bitNotLenTerm c y)).1
      -- Unpack `bB` (`succTerm y ≤ x`)
      let rSYB := compileTerm QCircuit.empty m env (succTerm y)
      let rXB := compileTerm rSYB.circuit m env x
      let rLeB := addBvLeFlex rXB.circuit rSYB.wires rXB.wires
        (fun j => Nat.lt_of_lt_of_le (rSYB.lt j) (rSYB.circuit.size_le_of_extends rXB.ext)) rXB.lt
      have eXB : rXB.circuit.Extends cTotB := rXB.circuit.extends_of_logicExtends rLeB.ext
      have eSYB : rSYB.circuit.Extends cTotB := rSYB.circuit.extends_trans rXB.ext eXB
      let stepSY := fun (j : Fin 1) (c' : QCircuit) => compileTerm c' m env (vec1 y j)
      let rArgsSY := compileTermFam QCircuit.empty stepSY
      let rSYF := compileFunc rArgsSY.circuit succFunc rArgsSY.wires rArgsSY.lt
      have eSYF : rSYF.circuit.Extends cTotB := eSYB
      -- Unpack `bC` (`a ≤ bitNotLenTerm c x`)
      let rAC := compileTerm QCircuit.empty m env a
      let rBNXC := compileTerm rAC.circuit m env (bitNotLenTerm c x)
      let rLeC := addBvLeFlex rBNXC.circuit rAC.wires rBNXC.wires
        (fun j => Nat.lt_of_lt_of_le (rAC.lt j) (rAC.circuit.size_le_of_extends rBNXC.ext)) rBNXC.lt
      have eBNXC : rBNXC.circuit.Extends cTotC := rBNXC.circuit.extends_of_logicExtends rLeC.ext
      have eAC : rAC.circuit.Extends cTotC := rAC.circuit.extends_trans rBNXC.ext eBNXC
      let stepBNX := fun (j : Fin 2) (c' : QCircuit) => compileTerm c' m env (vec2 c x j)
      let rArgsBNX := compileTermFam rAC.circuit stepBNX
      let rBNXF := compileFunc rArgsBNX.circuit (bitNotLenPV1 (b := false)) rArgsBNX.wires rArgsBNX.lt
      have eBNXF : rBNXF.circuit.Extends cTotC := eBNXC
      have eArgsBNX : rArgsBNX.circuit.Extends cTotC :=
        rArgsBNX.circuit.extends_trans (rArgsBNX.circuit.extends_of_logicExtends rBNXF.ext) eBNXF
      have hProjBNX0 := compileTermFam_proj_spec rAC.circuit stepBNX 0
      have hProjBNX1 := compileTermFam_proj_spec rAC.circuit stepBNX 1
      let rCC := compileTerm (compileTermFam_start rAC.circuit stepBNX 0) m env c
      let rXC := compileTerm (compileTermFam_start rAC.circuit stepBNX 1) m env x
      have eCC : rCC.circuit.Extends cTotC := rCC.circuit.extends_trans hProjBNX0.1 eArgsBNX
      have eXC : rXC.circuit.Extends cTotC := rXC.circuit.extends_trans hProjBNX1.1 eArgsBNX
      have hCCEq : rArgsBNX.wires 0 = rCC.wires := hProjBNX0.2
      have hXCEq : rArgsBNX.wires 1 = rXC.wires := hProjBNX1.2
      -- Unpack `bA` (`x ≤ c`)
      let rXA := compileTerm QCircuit.empty m env x
      let rCA := compileTerm rXA.circuit m env c
      let rLeA := addBvLeFlex rCA.circuit rXA.wires rCA.wires
        (fun j => Nat.lt_of_lt_of_le (rXA.lt j) (rXA.circuit.size_le_of_extends rCA.ext)) rCA.lt
      have eCA : rCA.circuit.Extends cTotA := rCA.circuit.extends_of_logicExtends rLeA.ext
      have eXA : rXA.circuit.Extends cTotA := rXA.circuit.extends_trans rCA.ext eCA
      -- Unpack `bR` (`succTerm a ≤ bitNotLenTerm c y`)
      let rSAR := compileTerm QCircuit.empty m env (succTerm a)
      let rBNYR := compileTerm rSAR.circuit m env (bitNotLenTerm c y)
      let rLeR := addBvLeFlex rBNYR.circuit rSAR.wires rBNYR.wires
        (fun j => Nat.lt_of_lt_of_le (rSAR.lt j) (rSAR.circuit.size_le_of_extends rBNYR.ext)) rBNYR.lt
      have eBNYR : rBNYR.circuit.Extends cTotR := rBNYR.circuit.extends_of_logicExtends rLeR.ext
      have eSAR : rSAR.circuit.Extends cTotR := rSAR.circuit.extends_trans rBNYR.ext eBNYR
      let stepSA := fun (j : Fin 1) (c' : QCircuit) => compileTerm c' m env (vec1 a j)
      let rArgsSA := compileTermFam QCircuit.empty stepSA
      let rSAF := compileFunc rArgsSA.circuit succFunc rArgsSA.wires rArgsSA.lt
      have eSAF : rSAF.circuit.Extends cTotR := eSAR
      have eArgsSA : rArgsSA.circuit.Extends cTotR :=
        rArgsSA.circuit.extends_trans (rArgsSA.circuit.extends_of_logicExtends rSAF.ext) eSAF
      have hProjSA := compileTermFam_proj_spec QCircuit.empty stepSA 0
      let rAR := compileTerm (compileTermFam_start QCircuit.empty stepSA 0) m env a
      have eAR : rAR.circuit.Extends cTotR := rAR.circuit.extends_trans hProjSA.1 eArgsSA
      have hAREq : rArgsSA.wires 0 = rAR.wires := hProjSA.2
      let stepBNY := fun (j : Fin 2) (c' : QCircuit) => compileTerm c' m env (vec2 c y j)
      let rArgsBNY := compileTermFam rSAR.circuit stepBNY
      let rBNYF := compileFunc rArgsBNY.circuit (bitNotLenPV1 (b := false)) rArgsBNY.wires rArgsBNY.lt
      have eBNYF : rBNYF.circuit.Extends cTotR := eBNYR
      have eArgsBNY : rArgsBNY.circuit.Extends cTotR :=
        rArgsBNY.circuit.extends_trans (rArgsBNY.circuit.extends_of_logicExtends rBNYF.ext) eBNYF
      have hProjBNY0 := compileTermFam_proj_spec rSAR.circuit stepBNY 0
      have hProjBNY1 := compileTermFam_proj_spec rSAR.circuit stepBNY 1
      let rCR := compileTerm (compileTermFam_start rSAR.circuit stepBNY 0) m env c
      let rYR := compileTerm (compileTermFam_start rSAR.circuit stepBNY 1) m env y
      have eCR : rCR.circuit.Extends cTotR := rCR.circuit.extends_trans hProjBNY0.1 eArgsBNY
      have eYR : rYR.circuit.Extends cTotR := rYR.circuit.extends_trans hProjBNY1.1 eArgsBNY
      have hCREq : rArgsBNY.wires 0 = rCR.wires := hProjBNY0.2
      have hYREq : rArgsBNY.wires 1 = rYR.wires := hProjBNY1.2
      -- Also project `rYB` from `rArgsSY` for `yV == yRV`
      have eArgsSY : rArgsSY.circuit.Extends cTotB :=
        rArgsSY.circuit.extends_trans (rArgsSY.circuit.extends_of_logicExtends rSYF.ext) eSYF
      have hProjSY := compileTermFam_proj_spec QCircuit.empty stepSY 0
      let rYB := compileTerm (compileTermFam_start QCircuit.empty stepSY 0) m env y
      have eYB : rYB.circuit.Extends cTotB := rYB.circuit.extends_trans hProjSY.1 eArgsSY
      have hYBEq : rArgsSY.wires 0 = rYB.wires := hProjSY.2
      -- Widths
      have hWSY : termWidth m (succTerm y) = Wy + 1 :=
        Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le Wy))
      have hWSA : termWidth m (succTerm a) = Wa + 1 :=
        Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le Wa))
      have hWBNX : termWidth m (bitNotLenTerm c x) = Wc + 1 := by
        dsimp only [bitNotLenTerm, termWidth, bitNotLenPV1, funcOutWidth, onesLenFunc, vec3, vec2,
          vec1, Wc]
        rw [nat_zero_max, nat_zero_max]; rfl
      have hWBNY : termWidth m (bitNotLenTerm c y) = Wc + 1 := by
        dsimp only [bitNotLenTerm, termWidth, bitNotLenPV1, funcOutWidth, onesLenFunc, vec3, vec2,
          vec1, Wc]
        rw [nat_zero_max, nat_zero_max]; rfl
      have hNB : Nat.max (termWidth m (succTerm y)) Wx ≤ N := by
        rw [hWSY]; dsimp only [N]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hNC : Nat.max Wa (termWidth m (bitNotLenTerm c x)) ≤ N := by
        rw [hWBNX]; dsimp only [N]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hNA : Nat.max Wx Wc ≤ N := by
        dsimp only [N]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hNR : Nat.max (termWidth m (succTerm a)) (termWidth m (bitNotLenTerm c y)) ≤ N := by
        rw [hWSA, hWBNY]; dsimp only [N]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
      -- Canonical bit-vectors
      let cV := circuitBitVec bA rCA.wires
      let xV := circuitBitVec bA rXA.wires
      let yV := circuitBitVec bB (rArgsSY.wires 0)
      let syV := circuitBitVec bB rSYB.wires
      let aV := circuitBitVec bR (rArgsSA.wires 0)
      let saV := circuitBitVec bR rSAR.wires
      let bnxV := circuitBitVec bC rBNXC.wires
      let bnyV := circuitBitVec bR rBNYR.wires
      have hc := bitVecAtom_circuitBitVec bA rCA.wires
      have hx := bitVecAtom_circuitBitVec bA rXA.wires
      have hy := bitVecAtom_circuitBitVec bB (rArgsSY.wires 0)
      have hsy := bitVecAtom_circuitBitVec bB rSYB.wires
      have ha := bitVecAtom_circuitBitVec bR (rArgsSA.wires 0)
      have hsa := bitVecAtom_circuitBitVec bR rSAR.wires
      have hbnx := bitVecAtom_circuitBitVec bC rBNXC.wires
      have hbny := bitVecAtom_circuitBitVec bR rBNYR.wires
      -- Synchronized context
      let Γ1 := bvEqList xV (circuitBitVec bB rXB.wires) ++ Γ'
      let Γ2 := bvEqList aV (circuitBitVec bC rAC.wires) ++ Γ1
      let Γ3 := bvEqList cV (circuitBitVec bC (rArgsBNX.wires 0)) ++ Γ2
      let Γ4 := bvEqList xV (circuitBitVec bC (rArgsBNX.wires 1)) ++ Γ3
      let Γ5 := bvEqList cV (circuitBitVec bR (rArgsBNY.wires 0)) ++ Γ4
      let Γ6 := bvEqList yV (circuitBitVec bR (rArgsBNY.wires 1)) ++ Γ5
      let Γ7 := accumList (bvSuccBit yV syV) N ++ Γ6
      let Γ8 := accumList (bvSuccBit aV saV) N ++ Γ7
      let Γ9 := qIff .bot .bot :: Γ8
      have s01 : ∀ q ∈ Γ', q ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have s02 : ∀ q ∈ Γ', q ∈ Γ2 := fun _ h => List.mem_append_right _ (s01 _ h)
      have s03 : ∀ q ∈ Γ', q ∈ Γ3 := fun _ h => List.mem_append_right _ (s02 _ h)
      have s04 : ∀ q ∈ Γ', q ∈ Γ4 := fun _ h => List.mem_append_right _ (s03 _ h)
      have s05 : ∀ q ∈ Γ', q ∈ Γ5 := fun _ h => List.mem_append_right _ (s04 _ h)
      have s06 : ∀ q ∈ Γ', q ∈ Γ6 := fun _ h => List.mem_append_right _ (s05 _ h)
      have s07 : ∀ q ∈ Γ', q ∈ Γ7 := fun _ h => List.mem_append_right _ (s06 _ h)
      have s08 : ∀ q ∈ Γ', q ∈ Γ8 := fun _ h => List.mem_append_right _ (s07 _ h)
      have s09 : ∀ q ∈ Γ', q ∈ Γ9 := fun _ h => List.mem_cons_of_mem _ (s08 _ h)
      have m8 : ∀ q ∈ Γ8, q ∈ Γ9 := fun _ h => List.mem_cons_of_mem _ h
      have m7 : ∀ q ∈ Γ7, q ∈ Γ9 := fun _ h => m8 _ (List.mem_append_right _ h)
      have m6 : ∀ q ∈ Γ6, q ∈ Γ9 := fun _ h => m7 _ (List.mem_append_right _ h)
      have m5 : ∀ q ∈ Γ5, q ∈ Γ9 := fun _ h => m6 _ (List.mem_append_right _ h)
      have m4 : ∀ q ∈ Γ4, q ∈ Γ9 := fun _ h => m5 _ (List.mem_append_right _ h)
      have m3 : ∀ q ∈ Γ3, q ∈ Γ9 := fun _ h => m4 _ (List.mem_append_right _ h)
      have m2 : ∀ q ∈ Γ2, q ∈ Γ9 := fun _ h => m3 _ (List.mem_append_right _ h)
      have m1 : ∀ q ∈ Γ1, q ∈ Γ9 := fun _ h => m2 _ (List.mem_append_right _ h)
      let outF := QForm.fvar (bR + (compileLeCircuit m env (succTerm a) (bitNotLenTerm c y)).2)
      let chXC := leChain_compileLe m env x c N hNA bA Γ9 (fun φ hφ => s09 _ (hDefA φ hφ))
      have hXCTop : chXC.wire N ∈ Γ9 := by
        rw [leChain_compileLe_wire_top m env x c N hNA bA Γ9 (fun φ hφ => s09 _ (hDefA φ hφ))]
        exact s09 _ hOutA
      let chSYXRaw := leChain_compileLe m env (succTerm y) x N hNB bB Γ9
        (fun φ hφ => s09 _ (hDefB φ hφ))
      have hSYXTop : chSYXRaw.wire N ∈ Γ9 := by
        rw [leChain_compileLe_wire_top m env (succTerm y) x N hNB bB Γ9
          (fun φ hφ => s09 _ (hDefB φ hφ))]
        exact s09 _ hOutB
      let chSYX := chSYXRaw.transferBvEqR hsy (bitVecAtom_circuitBitVec bB rXB.wires) hx
        (fun k hk => m1 _ (List.mem_append_left _
          (mem_accumList_of_lt (bvBitEq xV (circuitBitVec bB rXB.wires)) hk)))
      let chABNXRaw := leChain_compileLe m env a (bitNotLenTerm c x) N hNC bC Γ9
        (fun φ hφ => s09 _ (hDefC φ hφ))
      have hABNXTop : chABNXRaw.wire N ∈ Γ9 := by
        rw [leChain_compileLe_wire_top m env a (bitNotLenTerm c x) N hNC bC Γ9
          (fun φ hφ => s09 _ (hDefC φ hφ))]
        exact s09 _ hOutC
      let chABNX := chABNXRaw.transferBvEqL (bitVecAtom_circuitBitVec bC rAC.wires) hbnx ha
        (fun k hk => m2 _ (List.mem_append_left _
          (mem_accumList_of_lt (bvBitEq aV (circuitBitVec bC rAC.wires)) hk)))
      let chSABNY := leChain_compileLe m env (succTerm a) (bitNotLenTerm c y) N hNR bR Γ9
        (fun φ hφ => s09 _ (hDefR φ hφ))
      have hSABTop : chSABNY.wire N = outF :=
        leChain_compileLe_wire_top m env (succTerm a) (bitNotLenTerm c y) N hNR bR Γ9
          (fun φ hφ => s09 _ (hDefR φ hφ))
      let dLe := (g1StarB_bitNotStep_part2_le
        rArgsBNX.wires rArgsBNX.lt eBNXF rArgsBNY.wires rArgsBNY.lt eBNYF rfl
        hc hx hy hsy ha hsa List.mem_cons_self
        (fun φ hφ => s09 _ (hDefC φ hφ)) (fun φ hφ => s09 _ (hDefR φ hφ))
        chXC hXCTop chSYX hSYXTop chABNX hABNXTop chSABNY
        (Nat.le_refl N) (by rw [hWSY]; dsimp only [N]; omega)
        (fun k hk => m7 _ (List.mem_append_left _ (mem_accumList_of_lt (bvSuccBit yV syV) hk)))
        (fun k hk => m8 _ (List.mem_append_left _ (mem_accumList_of_lt (bvSuccBit aV saV) hk)))
        (fun k hk => m3 _ (List.mem_append_left _
          (mem_accumList_of_lt (bvBitEq cV (circuitBitVec bC (rArgsBNX.wires 0))) hk)))
        (fun k hk => m4 _ (List.mem_append_left _
          (mem_accumList_of_lt (bvBitEq xV (circuitBitVec bC (rArgsBNX.wires 1))) hk)))
        (fun k hk => m5 _ (List.mem_append_left _
          (mem_accumList_of_lt (bvBitEq cV (circuitBitVec bR (rArgsBNY.wires 0))) hk)))
        (fun k hk => m6 _ (List.mem_append_left _
          (mem_accumList_of_lt (bvBitEq yV (circuitBitVec bR (rArgsBNY.wires 1))) hk)))
        (Δ := Δ')).castRPoly (congrArg (· :: Δ') hSABTop)
      let dBot := g1StarB_lift_qfree_ctx (E := [qIff .bot .bot]) (K := 1) (Q := 7)
        (fun e he => by rcases List.mem_singleton.mp he with rfl; rfl)
        (Nat.le_refl 1) (by dsimp only [qListSize, qIff, qSize]; decide)
        (fun _ dB0 => g0StarB_cut_botIff dB0) dLe
      let dSA := g1StarB_lift_qfree_ctx (K := N) (Q := N * (8 * N + 25))
        (fun e he => by
          rcases mem_accumList_inv he with ⟨k, _, rfl⟩; exact isQFree_bvSuccBit ha hsa k)
        (Nat.le_of_eq (accumList_length _ N))
        (qListSize_accumList_le (bvSuccBit aV saV) (8 * N + 25) N
          (fun k hk => Nat.le_trans (qSize_bvSuccBit_le ha hsa k) (by omega)))
        (fun B dB0 => g0StarB_compileSucc_extend rArgsSA.circuit cTotR rArgsSA.wires rArgsSA.lt
          eSAF N B (fun φ hφ => s07 _ (hDefR φ hφ)) dB0) dBot
      let dSY := g1StarB_lift_qfree_ctx (K := N) (Q := N * (8 * N + 25))
        (fun e he => by
          rcases mem_accumList_inv he with ⟨k, _, rfl⟩; exact isQFree_bvSuccBit hy hsy k)
        (Nat.le_of_eq (accumList_length _ N))
        (qListSize_accumList_le (bvSuccBit yV syV) (8 * N + 25) N
          (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hy hsy k) (by omega)))
        (fun B dB0 => g0StarB_compileSucc_extend rArgsSY.circuit cTotB rArgsSY.wires rArgsSY.lt
          eSYF N B (fun φ hφ => s06 _ (hDefB φ hφ)) dB0) dSA
      let d6 := g1StarB_lift_bvEq hy (bitVecAtom_circuitBitVec bR (rArgsBNY.wires 1))
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr y env hA M hM eYB eYR B
          (fun φ hφ => s05 _ (hDefB φ hφ)) (fun φ hφ => s05 _ (hDefR φ hφ))
          (dB0.castL (by
            have h1 := congrArg (fun w => bvEqList (circuitBitVec bB w) (circuitBitVec bR rYR.wires) ++ Γ5)
              hYBEq.symm
            have h2 := congrArg (fun w => bvEqList yV (circuitBitVec bR w) ++ Γ5) hYREq.symm
            exact h1.trans h2))) dSY
      let d5 := g1StarB_lift_bvEq hc (bitVecAtom_circuitBitVec bR (rArgsBNY.wires 0))
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr c env hA M hM eCA eCR B
          (fun φ hφ => s04 _ (hDefA φ hφ)) (fun φ hφ => s04 _ (hDefR φ hφ))
          (dB0.castL (congrArg (fun w => bvEqList cV (circuitBitVec bR w) ++ Γ4) hCREq.symm))) d6
      let d4 := g1StarB_lift_bvEq hx (bitVecAtom_circuitBitVec bC (rArgsBNX.wires 1))
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXA eXC B
          (fun φ hφ => s03 _ (hDefA φ hφ)) (fun φ hφ => s03 _ (hDefC φ hφ))
          (dB0.castL (congrArg (fun w => bvEqList xV (circuitBitVec bC w) ++ Γ3) hXCEq.symm))) d5
      let d3 := g1StarB_lift_bvEq hc (bitVecAtom_circuitBitVec bC (rArgsBNX.wires 0))
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr c env hA M hM eCA eCC B
          (fun φ hφ => s02 _ (hDefA φ hφ)) (fun φ hφ => s02 _ (hDefC φ hφ))
          (dB0.castL (congrArg (fun w => bvEqList cV (circuitBitVec bC w) ++ Γ2) hCCEq.symm))) d4
      let d2 := g1StarB_lift_bvEq ha (bitVecAtom_circuitBitVec bC rAC.wires)
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr a env hA M hM eAR eAC B
          (fun φ hφ => s01 _ (hDefR φ hφ)) (fun φ hφ => s01 _ (hDefC φ hφ))
          (dB0.castL (congrArg (fun w => bvEqList (circuitBitVec bR w) (circuitBitVec bC rAC.wires) ++ Γ1)
            hAREq.symm))) d3
      let d1 := g1StarB_lift_bvEq hx (bitVecAtom_circuitBitVec bB rXB.wires)
        (fun B dB0 => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXA eXB B hDefA hDefB dB0) d2
      refine (d1.dropRPoly (R := outF) (Rsz := 1) (Nat.le_refl 1)).mono (polyCost_mono ?_ Γ' Δ')
      have hwSY0 : termWidth m (vec1 y 0) = Wy := rfl
      have hwSA0 : termWidth m (vec1 a 0) = Wa := rfl
      have hwBNX0 : termWidth m (vec2 c x 0) = Wc := rfl
      have hwBNX1 : termWidth m (vec2 c x 1) = Wx := rfl
      have hwBNY0 : termWidth m (vec2 c y 0) = Wc := rfl
      have hwBNY1 : termWidth m (vec2 c y 1) = Wy := rfl
      have hTc : termWidth m c = Wc := rfl
      have hTx : termWidth m x = Wx := rfl
      have hTy : termWidth m y = Wy := rfl
      have hTa : termWidth m a = Wa := rfl
      rw [hwSY0, hwSA0, hwBNX0, hwBNX1, hwBNY0, hwBNY1]
      simp only [hTc, hTx, hTy, hTa, Nat.max_self]
      clear d1 d2 d3 d4 d5 d6 dSY dSA dBot dLe
      have hWcM : Wc ≤ (termBitPoly c).eval M :=
        Nat.le_trans (termWidth_le_poly m c) ((termBitPoly c).eval_mono hM)
      have hWxM : Wx ≤ (termBitPoly x).eval M :=
        Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
      have hWyM : Wy ≤ (termBitPoly y).eval M :=
        Nat.le_trans (termWidth_le_poly m y) ((termBitPoly y).eval_mono hM)
      have hWaM : Wa ≤ (termBitPoly a).eval M :=
        Nat.le_trans (termWidth_le_poly m a) ((termBitPoly a).eval_mono hM)
      let nP := ((((termBitPoly c).add (termBitPoly x)).add (termBitPoly y)).add
        (termBitPoly a)).add (PolyBound.const 10)
      let sP := ((PolyBound.const 2).mul nP).add (PolyBound.const 12)
      let s5 := ((sP.mul sP).mul (sP.mul sP)).mul sP
      let s10 := s5.mul s5
      let cS := (((PolyBound.const 4).mul (termCongrPoly c)).add
        ((PolyBound.const 4).mul (termCongrPoly x))).add
        (((PolyBound.const 4).mul (termCongrPoly y)).add
          ((PolyBound.const 4).mul (termCongrPoly a)))
      have hnP : Wc + Wx + Wy + Wa + 10 ≤ nP.eval M := by
        have h1 := PolyBound.le_eval_add (termBitPoly c) (termBitPoly x) M
        have h2 := PolyBound.le_eval_add ((termBitPoly c).add (termBitPoly x)) (termBitPoly y) M
        have h3 := PolyBound.le_eval_add
          (((termBitPoly c).add (termBitPoly x)).add (termBitPoly y)) (termBitPoly a) M
        have h4 := PolyBound.le_eval_add
          ((((termBitPoly c).add (termBitPoly x)).add (termBitPoly y)).add (termBitPoly a))
          (PolyBound.const 10) M
        rw [PolyBound.eval_const] at h4; dsimp only [nP]; omega
      have hsP : 2 * (Wc + Wx + Wy + Wa + 10) + 12 ≤ sP.eval M := by
        have hm := PolyBound.eval_mul (PolyBound.const 2) nP M
        have ha0 := PolyBound.le_eval_add ((PolyBound.const 2).mul nP) (PolyBound.const 12) M
        rw [PolyBound.eval_const] at hm ha0; dsimp only [sP]; omega
      have hcS : 4 * (termCongrPoly c).eval M + 4 * (termCongrPoly x).eval M +
          4 * (termCongrPoly y).eval M + 4 * (termCongrPoly a).eval M ≤ cS.eval M := by
        have hmC := PolyBound.eval_mul (PolyBound.const 4) (termCongrPoly c) M
        have hmX := PolyBound.eval_mul (PolyBound.const 4) (termCongrPoly x) M
        have hmY := PolyBound.eval_mul (PolyBound.const 4) (termCongrPoly y) M
        have hmA := PolyBound.eval_mul (PolyBound.const 4) (termCongrPoly a) M
        have h1 := PolyBound.le_eval_add ((PolyBound.const 4).mul (termCongrPoly c))
          ((PolyBound.const 4).mul (termCongrPoly x)) M
        have h2 := PolyBound.le_eval_add ((PolyBound.const 4).mul (termCongrPoly y))
          ((PolyBound.const 4).mul (termCongrPoly a)) M
        have h3 := PolyBound.le_eval_add
          (((PolyBound.const 4).mul (termCongrPoly c)).add
            ((PolyBound.const 4).mul (termCongrPoly x)))
          (((PolyBound.const 4).mul (termCongrPoly y)).add
            ((PolyBound.const 4).mul (termCongrPoly a))) M
        rw [PolyBound.eval_const] at hmC hmX hmY hmA; dsimp only [cS]; omega
      have hs10Eq : s10.eval M =
          (((sP.eval M * sP.eval M * (sP.eval M * sP.eval M)) * sP.eval M) *
            ((sP.eval M * sP.eval M * (sP.eval M * sP.eval M)) * sP.eval M)) := by
        dsimp only [s10, s5]; simp only [PolyBound.eval_mul]
      have ha1 := PolyBound.le_eval_add cS ((PolyBound.const 12000000000).mul s10) M
      have ha2 := PolyBound.le_eval_add (cS.add ((PolyBound.const 12000000000).mul s10))
        (PolyBound.const 500000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const, hs10Eq] at ha1
      rw [PolyBound.eval_const] at ha2
      exact t12_bitNotStep_part2_arith
        ((termCongrPoly c).eval M) ((termCongrPoly x).eval M)
        ((termCongrPoly y).eval M) ((termCongrPoly a).eval M)
        Wc Wx Wy Wa (sP.eval M) (cS.eval M) ((t12BitNotStepPart2BodyPoly c x y a).eval M)
        hsP hcS (by
          dsimp only [t12BitNotStepPart2BodyPoly, s10, s5, sP, nP, cS] at ha1 ha2 ⊢; omega))

/-- Full polynomial envelope for `T12BasicAx.bitNotStep`. -/
def t12BitNotStepPoly {ctx : Nat} (c x y a : PV1Term false ctx) : PolyBound :=
  let p1 := unpack2LeProveLePoly (t12BitNotStepPart1BodyPoly c x y) (succTerm y) x x c y c
  let p2 := unpack3LeProveLePoly (t12BitNotStepPart2BodyPoly c x y a)
    (succTerm y) x a (bitNotLenTerm c x) x c (succTerm a) (bitNotLenTerm c y)
  let pSz := ((((atomDualPoly x c).add (atomDualPoly (succTerm y) x)).add
    (atomDualPoly a (bitNotLenTerm c x))).add (atomDualPoly y c)).add
    (atomDualPoly (succTerm a) (bitNotLenTerm c y))
  ((p1.add p2).add pSz).add (PolyBound.const 100)

/-- `G_1^*` compilation of `T12BasicAx.bitNotStep`:
`(x ≤ c ∧ (succ(y) ≤ x ∧ a ≤ ~c(x))) → (y ≤ c ∧ succ(a) ≤ ~c(y))`. -/
def g1StarB_t12_bitNotStep {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (c x y a : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl
          (.conj (.le x c) (.conj (.le (succTerm y) x) (.le a (bitNotLenTerm c x))))
          (.conj (.le y c) (.le (succTerm a) (bitNotLenTerm c y)))) :: Δ)
      (polyCost ((t12BitNotStepPoly c x y a).eval M) Γ Δ) := by
  let A := translateBussFormPol false m env (.le x c)
  let B := translateBussFormPol false m env (.le (succTerm y) x)
  let C := translateBussFormPol false m env (.le a (bitNotLenTerm c x))
  let D := translateBussFormPol true m env (.le y c)
  let E := translateBussFormPol true m env (.le (succTerm a) (bitNotLenTerm c y))
  let dWrap := g1StarB_impConj3_andR A B C D E
    (fun {Δ'} => g1StarB_t12_bitNotStep_part1 env hA hM c x y Γ Δ')
    (fun {Δ'} => g1StarB_t12_bitNotStep_part2 env hA hM c x y a Γ Δ')
    (Δ := Δ)
  have hSzA : qSize A ≤ (atomDualPoly x c).eval M + 1 :=
    Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false x c).2 (Nat.le_succ _)
  have hSzB : qSize B ≤ (atomDualPoly (succTerm y) x).eval M + 1 :=
    Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false (succTerm y) x).2 (Nat.le_succ _)
  have hSzC : qSize C ≤ (atomDualPoly a (bitNotLenTerm c x)).eval M + 1 :=
    Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false a (bitNotLenTerm c x)).2 (Nat.le_succ _)
  have hSzD : qSize D ≤ (atomDualPoly y c).eval M :=
    (qSize_atomPol_le_dualPoly hA hM true y c).2
  have hSzE : qSize E ≤ (atomDualPoly (succTerm a) (bitNotLenTerm c y)).eval M :=
    (qSize_atomPol_le_dualPoly hA hM true (succTerm a) (bitNotLenTerm c y)).2
  let pSz := ((((atomDualPoly x c).add (atomDualPoly (succTerm y) x)).add
    (atomDualPoly a (bitNotLenTerm c x))).add (atomDualPoly y c)).add
    (atomDualPoly (succTerm a) (bitNotLenTerm c y))
  have hGoalSz : qSize (.imp (.and A (.and B C)) (.and D E)) ≤ pSz.eval M + 10 := by
    have h1 := PolyBound.le_eval_add (atomDualPoly x c) (atomDualPoly (succTerm y) x) M
    have h2 := PolyBound.le_eval_add ((atomDualPoly x c).add (atomDualPoly (succTerm y) x))
      (atomDualPoly a (bitNotLenTerm c x)) M
    have h3 := PolyBound.le_eval_add
      (((atomDualPoly x c).add (atomDualPoly (succTerm y) x)).add
        (atomDualPoly a (bitNotLenTerm c x))) (atomDualPoly y c) M
    have h4 := PolyBound.le_eval_add
      ((((atomDualPoly x c).add (atomDualPoly (succTerm y) x)).add
        (atomDualPoly a (bitNotLenTerm c x))).add (atomDualPoly y c))
      (atomDualPoly (succTerm a) (bitNotLenTerm c y)) M
    simp only [qSize]
    dsimp only [pSz] at h4 ⊢
    omega
  let dDrop := dWrap.dropRPoly (R := .imp (.and A (.and B C)) (.and D E)) (Rsz := pSz.eval M + 10)
    hGoalSz
  refine dDrop.mono (polyCost_mono ?_ Γ Δ)
  let p1 := unpack2LeProveLePoly (t12BitNotStepPart1BodyPoly c x y) (succTerm y) x x c y c
  let p2 := unpack3LeProveLePoly (t12BitNotStepPart2BodyPoly c x y a)
    (succTerm y) x a (bitNotLenTerm c x) x c (succTerm a) (bitNotLenTerm c y)
  have h12 := PolyBound.le_eval_add p1 p2 M
  have hS := PolyBound.le_eval_add (p1.add p2) pSz M
  have hC := PolyBound.le_eval_add ((p1.add p2).add pSz) (PolyBound.const 100) M
  rw [PolyBound.eval_const] at hC
  dsimp only [t12BitNotStepPoly, p1, p2, pSz] at h12 hS hC ⊢
  omega

end PNP.S12ToG1Star


