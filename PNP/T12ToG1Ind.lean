/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.T12ToG1Core

/-!
# Dyadic-Shift Binary-Doubling `Σᵇ₁-IND` & DAG `G_1` Quantifier Compilers

This module completes the `G_1` DAG induction and quantifier compilation engine for Buss's
bounded arithmetic `T¹₂` (Krajíček & Pudlák 1990; Krajíček 1995, Ch. 9):

## Contents

1. **Section 1 — Bit-Vector Shift/Cons Primitives & `G_0^*` Successor/Dominance Lemmas:**
   Bit-vector shift operations `shiftVec`, `consBit`, `shiftDown`, and `prefVec`, together with
   polynomial `G_0^*` proofs for the dyadic doubling successor invariants
   (`g0StarB_bvSuccBit_botTop`, `g0StarB_bvSuccBit_topBot`, `g0StarB_bvSuccBit_congr`),
   the midpoint upper-bound lemma `g0StarB_mid_le_hi`, and prefix dominance `g0StarB_le_hiPref_tV`.
2. **Section 2 — Dyadic-Shift Binary-Doubling `Σᵇ₁-IND` Compiler (`gDag1_sigma1b_ind`):**
   Constructs `O(W)` doubling handles `idx_0, …, idx_{W-1}` inside a single monotonic `GDAGState`
   by calling `GDAGState.applySubstSimult` twice per level on `idx_k` (zero duplication of earlier
   DAG lines), followed by an MSB-to-LSB `W`-step walk cutting on the compiled bits of `t`.
3. **Section 3 — DAG `G_1` Quantifier Rule Combinators:**
   Uniform `polyCost`-bounded `GDAGBounded 1` compilers for `bExL`, `bExR`, `sExR`, `sAllL`,
   `sAllR`, and `sExL`.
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

/-! ## Section 1: Bit-Vector Shift/Cons Primitives & `G_0^*` Successor/Dominance Lemmas -/

/-- Left-shift a `W`-bit vector by `k` bit positions, filling low bits `< k` with `.bot`. -/
def shiftVec {W : Nat} (k : Nat) (v : BitVecQ W) : BitVecQ W :=
  fun j => if h : k ≤ j.val then v ⟨j.val - k, by omega⟩ else .bot

/-- Prepend bit `b` at LSB `0` and shift bits `0 .. W - 2` up by one position (dropping MSB). -/
def consBit {W : Nat} (b : QForm) (v : BitVecQ W) : BitVecQ W :=
  fun j => if h : j.val = 0 then b else v ⟨j.val - 1, by omega⟩

/-- Right-shift a `W`-bit vector by `d` positions, padding out-of-range high bits with `.bot`. -/
def shiftDown {W : Nat} (d : Nat) (v : BitVecQ W) : BitVecQ W :=
  fun j => bitAt v (j.val + d)

/-- Prefix-masked vector agreeing with `v` on bits `≥ k` and `.bot` on bits `< k`. -/
def prefVec {W : Nat} (v : BitVecQ W) (k : Nat) : BitVecQ W :=
  fun j => if k ≤ j.val then v j else .bot

/-- `shiftVec` preserves atomicity (`BitVecAtom`). -/
theorem bitVecAtom_shiftVec {W : Nat} (k : Nat) {v : BitVecQ W} (hv : BitVecAtom v) :
    BitVecAtom (shiftVec k v) := fun j => by
  dsimp only [shiftVec]
  split
  · exact hv _
  · exact ⟨rfl, rfl⟩

/-- `consBit` preserves atomicity when `b` is a size-`1` quantifier-free atom. -/
theorem bitVecAtom_consBit {W : Nat} {b : QForm} (hbQF : IsQFree b = true) (hbSz : qSize b = 1)
    {v : BitVecQ W} (hv : BitVecAtom v) : BitVecAtom (consBit b v) := fun j => by
  dsimp only [consBit]
  split
  · exact ⟨hbQF, hbSz⟩
  · exact hv _

/-- `shiftDown` preserves atomicity (`BitVecAtom`). -/
theorem bitVecAtom_shiftDown {W : Nat} (d : Nat) {v : BitVecQ W} (hv : BitVecAtom v) :
    BitVecAtom (shiftDown d v) := fun j =>
  ⟨isQFree_bitAt hv (j.val + d), qSize_bitAt hv (j.val + d)⟩

/-- `prefVec` preserves atomicity (`BitVecAtom`). -/
theorem bitVecAtom_prefVec {W : Nat} {v : BitVecQ W} (hv : BitVecAtom v) (k : Nat) :
    BitVecAtom (prefVec v k) := fun j => by
  dsimp only [prefVec]
  split
  · exact hv j
  · exact ⟨rfl, rfl⟩

/-- `shiftVec 0 v = v`. -/
theorem shiftVec_zero {W : Nat} (v : BitVecQ W) : shiftVec 0 v = v := by
  funext ⟨j, hj⟩
  simp only [shiftVec, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]

/-- Dyadic shift identity: `shiftVec k (consBit .bot v) = shiftVec (k + 1) v`. -/
theorem shiftVec_consBit_bot {W : Nat} (k : Nat) (v : BitVecQ W) :
    shiftVec k (consBit .bot v) = shiftVec (k + 1) v := by
  funext ⟨j, hj⟩
  dsimp only [shiftVec, consBit]
  by_cases h1 : k ≤ j
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : k + 1 ≤ j
    · have hne : j - k ≠ 0 := by omega
      simp only [h2, hne, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp only; omega))
    · have heq : j - k = 0 := by omega
      simp only [h2, heq, ↓reduceDIte]
  · have h2 : ¬(k + 1 ≤ j) := by omega
    simp only [h1, h2, ↓reduceDIte]

/-- Prefix-walk shift identity: `shiftVec k (consBit .bot (shiftDown (k + 1) v)) = prefVec v (k + 1)`. -/
theorem shiftVec_consBit_bot_shiftDown {W : Nat} (k : Nat) (v : BitVecQ W) :
    shiftVec k (consBit .bot (shiftDown (k + 1) v)) = prefVec v (k + 1) := by
  rw [shiftVec_consBit_bot]
  funext ⟨j, hj⟩
  dsimp only [shiftVec, shiftDown, prefVec, bitAt]
  by_cases h : k + 1 ≤ j
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    have hAdd : j - (k + 1) + (k + 1) = j := by omega
    have hLt : j - (k + 1) + (k + 1) < W := by omega
    simp only [hLt, ↓reduceDIte]
    congr 1; apply Fin.ext; exact hAdd
  · simp only [h, ↓reduceDIte, ↓reduceIte]

/-- `prefVec v 0 = v`. -/
theorem prefVec_zero {W : Nat} (v : BitVecQ W) : prefVec v 0 = v := by
  funext ⟨j, hj⟩; simp only [prefVec, Nat.zero_le, ↓reduceIte]

/-- `prefVec v W` is the all-`.bot` bit-vector. -/
theorem prefVec_full {W : Nat} (v : BitVecQ W) : prefVec v W = fun _ => .bot := by
  funext ⟨j, hj⟩
  have h : ¬(W ≤ j) := by omega
  simp only [prefVec, h, ↓reduceIte]

/-- `truncBitVec v W = v`. -/
theorem truncBitVec_self {W : Nat} (v : BitVecQ W) : truncBitVec v W = v := by
  funext ⟨j, hj⟩; simp only [truncBitVec, bitAt, hj, ↓reduceDIte]

/-- `substFVar σ` commutes pointwise with `shiftVec k`. -/
theorem substFVar_shiftVec (σ : Nat → QForm) {W : Nat} (k : Nat) (v : BitVecQ W) :
    (fun j => substFVar σ (shiftVec k v j)) = shiftVec k (fun j => substFVar σ (v j)) := by
  funext ⟨j, hj⟩
  dsimp only [shiftVec]
  split
  · rfl
  · rfl

/-- `substFVar σ` commutes pointwise with `truncBitVec`. -/
theorem substFVar_truncBitVec (σ : Nat → QForm) {W : Nat} (L : Nat) (v : BitVecQ W) :
    (fun j => substFVar σ (truncBitVec v L j)) = truncBitVec (fun j => substFVar σ (v j)) L := by
  funext ⟨j, hj⟩
  dsimp only [truncBitVec, bitAt]
  split
  · rfl
  · rfl

/-- `substFVar σ` commutes with `bitAt`. -/
theorem substFVar_bitAt (σ : Nat → QForm) {W : Nat} (v : BitVecQ W) (j : Nat) :
    substFVar σ (bitAt v j) = bitAt (fun i => substFVar σ (v i)) j := by
  dsimp only [bitAt]
  split
  · rfl
  · rfl

/-- `substFVar σ` commutes with `andPrefix`. -/
theorem substFVar_andPrefix (σ : Nat → QForm) {W : Nat} (v : BitVecQ W) :
    ∀ k : Nat, substFVar σ (andPrefix v k) = andPrefix (fun i => substFVar σ (v i)) k
  | 0 => rfl
  | k + 1 => by
      simp only [andPrefix, substFVar, substFVar_andPrefix σ v k, substFVar_bitAt σ v k]

/-- `substFVar σ` commutes with `bvSuccBit`. -/
theorem substFVar_bvSuccBit (σ : Nat → QForm) {W₁ W₂ : Nat} (u : BitVecQ W₁) (y : BitVecQ W₂)
    (k : Nat) :
    substFVar σ (bvSuccBit u y k) =
      bvSuccBit (fun i => substFVar σ (u i)) (fun i => substFVar σ (y i)) k := by
  simp only [bvSuccBit, qIff, qXor, substFVar, substFVar_bitAt, substFVar_andPrefix]

/-- `bitAt (truncBitVec (consBit b v) L) 0 = b` whenever `0 < L` and `0 < W`. -/
theorem bitAt_trunc_consBit_zero {W L : Nat} (hW : 0 < W) (hL : 0 < L) (b : QForm) (v : BitVecQ W) :
    bitAt (truncBitVec (consBit b v) L) 0 = b := by
  simp only [bitAt, truncBitVec, consBit, hL, hW, ↓reduceDIte]

/-- `bitAt (truncBitVec (consBit b v) (L + 1)) (r + 1) = bitAt (truncBitVec v L) r` when `L < W`. -/
theorem bitAt_trunc_consBit_succ {W L : Nat} (hLW : L < W) (b : QForm) (v : BitVecQ W) (r : Nat) :
    bitAt (truncBitVec (consBit b v) (L + 1)) (r + 1) = bitAt (truncBitVec v L) r := by
  dsimp only [bitAt, truncBitVec]
  by_cases hr : r < L
  · have hr1 : r + 1 < L + 1 := by omega
    have hrW : r < W := by omega
    have hr1W : r + 1 < W := by omega
    have hne : r + 1 ≠ 0 := by omega
    simp only [hr, hr1, hrW, hr1W, consBit, hne, ↓reduceDIte, Nat.add_sub_cancel]
  · have hr1 : ¬(r + 1 < L + 1) := by omega
    simp only [hr, hr1, ↓reduceDIte]

/-- `bitAt (shiftVec k v) j` characterization. -/
theorem bitAt_shiftVec {W : Nat} (k : Nat) (v : BitVecQ W) (j : Nat) :
    bitAt (shiftVec k v) j = if h : k ≤ j ∧ j < W then v ⟨j - k, by omega⟩ else .bot := by
  dsimp only [bitAt, shiftVec]
  by_cases hj : j < W
  · simp only [hj, ↓reduceDIte]
    by_cases hk : k ≤ j
    · have hboth : k ≤ j ∧ j < W := ⟨hk, hj⟩
      simp only [hk, hboth, and_self, ↓reduceDIte]
    · have hnot : ¬(k ≤ j ∧ j < W) := by omega
      simp only [hk, hnot, false_and, ↓reduceDIte]
  · have hnot : ¬(k ≤ j ∧ j < W) := by omega
    simp only [hj, hnot, and_false, ↓reduceDIte]

/-- `bitAt (shiftVec k (consBit b v)) j` for `j < k` is `.bot`. -/
theorem bitAt_shiftVec_lt {W : Nat} (k : Nat) (v : BitVecQ W) {j : Nat} (hjk : j < k) :
    bitAt (shiftVec k v) j = .bot := by
  rw [bitAt_shiftVec]
  have h : ¬(k ≤ j ∧ j < W) := by omega
  simp only [h, ↓reduceDIte]

/-- `bitAt (shiftVec k (consBit b v)) k = b` when `k < W`. -/
theorem bitAt_shiftVec_consBit_eq {W : Nat} {k : Nat} (hkW : k < W) (b : QForm) (v : BitVecQ W) :
    bitAt (shiftVec k (consBit b v)) k = b := by
  rw [bitAt_shiftVec]
  have h : k ≤ k ∧ k < W := ⟨Nat.le_refl k, hkW⟩
  simp only [h, and_self, ↓reduceDIte, consBit, Nat.sub_self]

/-- `bitAt (shiftVec k (consBit b v)) (k + 1 + i) = bitAt (truncBitVec v (W - (k + 1))) i`. -/
theorem bitAt_shiftVec_consBit_gt {W : Nat} (k : Nat) (b : QForm) (v : BitVecQ W) (i : Nat) :
    bitAt (shiftVec k (consBit b v)) (k + 1 + i) = bitAt (truncBitVec v (W - (k + 1))) i := by
  rw [bitAt_shiftVec]
  dsimp only [bitAt, truncBitVec]
  by_cases hi : i < W - (k + 1)
  · have h1 : k ≤ k + 1 + i ∧ k + 1 + i < W := by omega
    have hiW : i < W := by omega
    have hne : k + 1 + i - k ≠ 0 := by omega
    simp only [h1, and_self, hi, hiW, ↓reduceDIte, consBit, hne]
    exact congrArg v (Fin.ext (by dsimp only; omega))
  · have h1 : ¬(k ≤ k + 1 + i ∧ k + 1 + i < W) := by omega
    simp only [h1, hi, ↓reduceDIte]

/-- `bitAt (shiftVec (k + 1) v) (k + 1 + i) = bitAt (truncBitVec v (W - (k + 1))) i`. -/
theorem bitAt_shiftVec_succ_gt {W : Nat} (k : Nat) (v : BitVecQ W) (i : Nat) :
    bitAt (shiftVec (k + 1) v) (k + 1 + i) = bitAt (truncBitVec v (W - (k + 1))) i := by
  rw [bitAt_shiftVec]
  dsimp only [bitAt, truncBitVec]
  by_cases hi : i < W - (k + 1)
  · have h1 : k + 1 ≤ k + 1 + i ∧ k + 1 + i < W := by omega
    have hiW : i < W := by omega
    simp only [h1, and_self, hi, hiW, ↓reduceDIte]
    exact congrArg v (Fin.ext (by dsimp only; omega))
  · have h1 : ¬(k + 1 ≤ k + 1 + i ∧ k + 1 + i < W) := by omega
    simp only [h1, hi, ↓reduceDIte]

/-- Pure `Nat` helper for recursive `andPrefix` induction bounds (zero `GStarBounded` in scope). -/
private theorem andPrefix_rec_arith (r a b : Nat) (ha : 1200 ≤ a) (hb : 5000 ≤ b) :
    (r + 1) * (a * r + b) + (400 * (2 * (r + 1) + 2) + 1000) + (8 * (r + 1) + 12) + 5 +
      (8 * (r + 2) + 12) + 2 ≤
      (r + 2) * (a * (r + 1) + b) := by
  have h1 : (r + 1) * (a * r + b) ≤ (r + 1) * (a * (r + 1) + b) :=
    Nat.mul_le_mul_left (r + 1) (Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_succ r)) b)
  have h2 : (r + 2) * (a * (r + 1) + b) = (r + 1) * (a * (r + 1) + b) + (a * (r + 1) + b) :=
    Nat.succ_mul (r + 1) _
  have h3 : 1200 * (r + 1) ≤ a * (r + 1) := Nat.mul_le_mul_right (r + 1) ha
  omega

/-- Pure `Nat` helper for `bvSuccBit` cut bounds. -/
private theorem bvSuccBit_cut_arith (r a₁ b₁ a₂ b₂ : Nat)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (ha₂ : 1200 ≤ a₂) (hb₂ : 5000 ≤ b₂) :
    (r + 1) * (a₁ * r + b₁) + (400 * (2 * (r + 1) + 2) + 1000) + (8 * (r + 1) + 12) + 5 ≤
      (r + 3) * (a₂ * (r + 1) + b₂) := by
  have h1 : (r + 1) * (a₁ * r + b₁) ≤ (r + 1) * (a₂ * (r + 1) + b₂) :=
    Nat.mul_le_mul_left (r + 1) (Nat.add_le_add (Nat.mul_le_mul ha (Nat.le_succ r)) hb)
  have h2 : (r + 3) * (a₂ * (r + 1) + b₂) =
      (r + 1) * (a₂ * (r + 1) + b₂) + 2 * (a₂ * (r + 1) + b₂) :=
    Nat.add_mul (r + 1) 2 _
  have h3 : 1200 * (r + 1) ≤ a₂ * (r + 1) := Nat.mul_le_mul_right (r + 1) ha₂
  omega

/-- If `bitAt u 0 = .bot`, then `G_0^*` unconditionally proves `qIff (andPrefix u (r + 1)) .bot`. -/
def g0StarB_andPrefix_bot0 {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u)
    (h0 : bitAt u 0 = .bot) {Γ Δ : List QForm} :
    ∀ r : Nat,
      GStarBounded 0 Γ (qIff (andPrefix u (r + 1)) .bot :: Δ)
        (polyCost ((r + 1) * (2000 * r + 6000)) Γ Δ)
  | 0 =>
      have hEq : qIff (andPrefix u 1) .bot =
          (BoolForm.iff (.and .top .bot) .bot).inst (k := 0) Fin.elim0 := by
        simp only [andPrefix, h0, BoolForm.iff, BoolForm.inst, qIff]
      ((g0StarBRule (k := 0) Fin.elim0 (fun i => i.elim0) []
        (BoolForm.iff (.and .top .bot) .bot) Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun i => i.elim0) (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castR (congrArg (· :: Δ) hEq.symm)).mono
        (polyCost_mono (by decide) _ _)
  | r + 1 =>
      let P := qIff (andPrefix u (r + 1)) .bot
      let R := qIff (andPrefix u (r + 2)) .bot
      have hPQF : IsQFree P = true := isQFree_qIff (isQFree_andPrefix hu (r + 1)) rfl
      have hPSz : qSize P ≤ 8 * (r + 1) + 12 := by
        simp only [P, qIff, qSize, qSize_andPrefix hu (r + 1)]; omega
      have hRSz : qSize R ≤ 8 * (r + 2) + 12 := by
        simp only [R, qIff, qSize, qSize_andPrefix hu (r + 2)]; omega
      let ih := g0StarB_andPrefix_bot0 hu h0 (Γ := Γ) (Δ := R :: Δ) r
      let dStep := g0StarBRuleR (k := 2) ![andPrefix u (r + 1), bitAt u (r + 1)]
        (fun j => by fin_cases j; exact isQFree_andPrefix hu (r + 1); exact isQFree_bitAt hu (r + 1))
        [BoolForm.iff (.var 0) .bot]
        (BoolForm.iff (.and (.var 0) (.var 1)) .bot)
        (P :: Γ) Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
        (2 * (r + 1) + 2) (by omega)
        (fun j => by
          fin_cases j
          · change qSize (andPrefix u (r + 1)) ≤ _; rw [qSize_andPrefix hu (r + 1)]; omega
          · change qSize (bitAt u (r + 1)) ≤ _; rw [qSize_bitAt hu (r + 1)]; omega)
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      have hGoalEq : (BoolForm.iff (.and (.var 0) (.var 1)) .bot).inst
          ![andPrefix u (r + 1), bitAt u (r + 1)] = R := by
        simp only [R, andPrefix, BoolForm.iff, BoolForm.inst, qIff,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ((g0StarBCutPolyGen (8 * (r + 1) + 12) hPQF hPSz ih
        (dStep.castRPoly (congrArg (· :: Δ) hGoalEq))).dropRPoly (R := R)
        (Rsz := 8 * (r + 2) + 12) hRSz).mono
        (polyCost_mono (andPrefix_rec_arith r 2000 6000 (by decide) (by decide)) _ _)

/-- Unconditional `G_0^*` proof of `bvSuccBit (trunc (consBit .bot v) L) (trunc (consBit .top v) L) j`
for every `j < L + 1` whenever `1 ≤ L ≤ W`. -/
def g0StarB_bvSuccBit_botTop {W L : Nat} (hL1 : 1 ≤ L) (hLW : L ≤ W)
    {v : BitVecQ W} (hv : BitVecAtom v) (j : Nat) {Γ Δ : List QForm} :
    GStarBounded 0 Γ
      (bvSuccBit (truncBitVec (consBit .bot v) L) (truncBitVec (consBit .top v) L) j :: Δ)
      (polyCost ((j + 2) * (2500 * j + 10000)) Γ
        (bvSuccBit (truncBitVec (consBit .bot v) L) (truncBitVec (consBit .top v) L) j :: Δ)) := by
  let u := truncBitVec (consBit .bot v) L
  let y := truncBitVec (consBit .top v) L
  have hu : BitVecAtom u := bitVecAtom_truncBitVec (bitVecAtom_consBit rfl rfl hv) L
  have hU0 : bitAt u 0 = .bot := bitAt_trunc_consBit_zero (by omega) (by omega) .bot v
  have hY0 : bitAt y 0 = .top := bitAt_trunc_consBit_zero (by omega) (by omega) .top v
  cases j with
  | zero =>
      have hEq : bvSuccBit u y 0 =
          (BoolForm.iff .top (qXorBF .bot .top)).inst (k := 0) Fin.elim0 := by
        simp only [bvSuccBit, hU0, hY0, andPrefix, BoolForm.iff, qXorBF, BoolForm.inst, qIff, qXor]
      exact ((g0StarBRuleR (k := 0) Fin.elim0 (fun i => i.elim0) []
        (BoolForm.iff .top (qXorBF .bot .top)) Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun i => i.elim0) (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castRPoly (congrArg (· :: Δ) hEq.symm)).mono
        (polyCost_mono (by decide) _ _)
  | succ r =>
      have hBitEq : bitAt y (r + 1) = bitAt u (r + 1) := by
        dsimp only [u, y, bitAt, truncBitVec]
        by_cases hr : r + 1 < L
        · have hrW : r + 1 < W := by omega
          have hne : r + 1 ≠ 0 := by omega
          simp only [hr, hrW, ↓reduceDIte, consBit, hne]
        · simp only [hr, ↓reduceDIte]
      let P := qIff (andPrefix u (r + 1)) .bot
      have hPQF : IsQFree P = true := isQFree_qIff (isQFree_andPrefix hu (r + 1)) rfl
      have hPSz : qSize P ≤ 8 * (r + 1) + 12 := by
        simp only [P, qIff, qSize, qSize_andPrefix hu (r + 1)]; omega
      let dBot := g0StarB_andPrefix_bot0 hu hU0 (Γ := Γ) (Δ := bvSuccBit u y (r + 1) :: Δ) r
      let dStep := g0StarBRuleR (k := 2) ![bitAt u (r + 1), andPrefix u (r + 1)]
        (fun i => by fin_cases i; exact isQFree_bitAt hu (r + 1); exact isQFree_andPrefix hu (r + 1))
        [BoolForm.iff (.var 1) .bot]
        (BoolForm.iff (.var 0) (qXorBF (.var 0) (.var 1)))
        (P :: Γ) Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
        (2 * (r + 1) + 2) (by omega)
        (fun i => by
          fin_cases i
          · change qSize (bitAt u (r + 1)) ≤ _; rw [qSize_bitAt hu (r + 1)]; omega
          · change qSize (andPrefix u (r + 1)) ≤ _; rw [qSize_andPrefix hu (r + 1)]; omega)
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      have hGoalEq : (BoolForm.iff (.var 0) (qXorBF (.var 0) (.var 1))).inst
          ![bitAt u (r + 1), andPrefix u (r + 1)] = bvSuccBit u y (r + 1) := by
        simp only [bvSuccBit, hBitEq, BoolForm.iff, qXorBF, BoolForm.inst, qIff, qXor,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (g0StarBCutPolyGen (8 * (r + 1) + 12) hPQF hPSz dBot
        (dStep.castRPoly (congrArg (· :: Δ) hGoalEq))).mono
        (polyCost_mono (bvSuccBit_cut_arith r 2000 6000 2500 10000
          (by decide) (by decide) (by decide) (by decide)) _ _)

/-- Unconditional `G_0^*` equivalence
`andPrefix (trunc (consBit .top q) (m' + 1)) (r + 1) ↔ andPrefix (trunc q m') r` when `m' < W`. -/
def g0StarB_andPrefix_top0 {W m' : Nat} (hmW : m' < W) {q : BitVecQ W} (hq : BitVecAtom q)
    {Γ Δ : List QForm} :
    ∀ r : Nat,
      GStarBounded 0 Γ
        (qIff (andPrefix (truncBitVec (consBit .top q) (m' + 1)) (r + 1))
          (andPrefix (truncBitVec q m') r) :: Δ)
        (polyCost ((r + 1) * (2500 * r + 10000)) Γ Δ)
  | 0 =>
      let u := truncBitVec (consBit .top q) (m' + 1)
      have hU0 : bitAt u 0 = .top := bitAt_trunc_consBit_zero (by omega) (by omega) .top q
      have hEq : qIff (andPrefix u 1) (andPrefix (truncBitVec q m') 0) =
          (BoolForm.iff (.and .top .top) .top).inst (k := 0) Fin.elim0 := by
        simp only [andPrefix, hU0, BoolForm.iff, BoolForm.inst, qIff]
      ((g0StarBRule (k := 0) Fin.elim0 (fun i => i.elim0) []
        (BoolForm.iff (.and .top .top) .top) Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun i => i.elim0) (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castR (congrArg (· :: Δ) hEq.symm)).mono
        (polyCost_mono (by decide) _ _)
  | r + 1 =>
      let u := truncBitVec (consBit .top q) (m' + 1)
      let u0 := truncBitVec q m'
      have hu : BitVecAtom u := bitVecAtom_truncBitVec (bitVecAtom_consBit rfl rfl hq) (m' + 1)
      have hu0 : BitVecAtom u0 := bitVecAtom_truncBitVec hq m'
      have hBit : bitAt u (r + 1) = bitAt u0 r := bitAt_trunc_consBit_succ hmW .top q r
      let P := qIff (andPrefix u (r + 1)) (andPrefix u0 r)
      let R := qIff (andPrefix u (r + 2)) (andPrefix u0 (r + 1))
      have hPQF : IsQFree P = true :=
        isQFree_qIff (isQFree_andPrefix hu (r + 1)) (isQFree_andPrefix hu0 r)
      have hPSz : qSize P ≤ 8 * (r + 1) + 12 := by
        simp only [P, qIff, qSize, qSize_andPrefix hu (r + 1), qSize_andPrefix hu0 r]; omega
      have hRSz : qSize R ≤ 8 * (r + 2) + 12 := by
        simp only [R, qIff, qSize, qSize_andPrefix hu (r + 2), qSize_andPrefix hu0 (r + 1)]; omega
      let ih := g0StarB_andPrefix_top0 hmW hq (Γ := Γ) (Δ := R :: Δ) r
      let dStep := g0StarBRuleR (k := 3) ![andPrefix u (r + 1), andPrefix u0 r, bitAt u0 r]
        (fun i => by
          fin_cases i
          · exact isQFree_andPrefix hu (r + 1)
          · exact isQFree_andPrefix hu0 r
          · exact isQFree_bitAt hu0 r)
        [BoolForm.iff (.var 0) (.var 1)]
        (BoolForm.iff (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2)))
        (P :: Γ) Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
        (2 * (r + 1) + 2) (by omega)
        (fun i => by
          fin_cases i
          · change qSize (andPrefix u (r + 1)) ≤ _; rw [qSize_andPrefix hu (r + 1)]; omega
          · change qSize (andPrefix u0 r) ≤ _; rw [qSize_andPrefix hu0 r]; omega
          · change qSize (bitAt u0 r) ≤ _; rw [qSize_bitAt hu0 r]; omega)
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      have hGoalEq : (BoolForm.iff (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2))).inst
          ![andPrefix u (r + 1), andPrefix u0 r, bitAt u0 r] = R := by
        simp only [R, andPrefix, hBit, BoolForm.iff, BoolForm.inst, qIff,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
      ((g0StarBCutPolyGen (8 * (r + 1) + 12) hPQF hPSz ih
        (dStep.castRPoly (congrArg (· :: Δ) hGoalEq))).dropRPoly (R := R)
        (Rsz := 8 * (r + 2) + 12) hRSz).mono
        (polyCost_mono (andPrefix_rec_arith r 2500 10000 (by decide) (by decide)) _ _)

/-- Derive `bvSuccBit (trunc (consBit .top q) (m'+1)) (trunc (consBit .bot q₁) (m'+1)) j` in `G_0^*`
from `bvSuccBit (trunc q m') (trunc q₁ m') (j - 1) ∈ Γ` (for `j ≥ 1`, unconditional for `j = 0`). -/
def g0StarB_bvSuccBit_topBot {W m' : Nat} (hmW : m' < W)
    {q q₁ : BitVecQ W} (hq : BitVecAtom q) (hq₁ : BitVecAtom q₁)
    (j : Nat) {Γ Δ : List QForm}
    (hMem : ∀ r : Nat, r + 1 = j → bvSuccBit (truncBitVec q m') (truncBitVec q₁ m') r ∈ Γ) :
    GStarBounded 0 Γ
      (bvSuccBit (truncBitVec (consBit .top q) (m' + 1))
        (truncBitVec (consBit .bot q₁) (m' + 1)) j :: Δ)
      (polyCost ((j + 2) * (3000 * j + 12000)) Γ
        (bvSuccBit (truncBitVec (consBit .top q) (m' + 1))
          (truncBitVec (consBit .bot q₁) (m' + 1)) j :: Δ)) := by
  let u := truncBitVec (consBit .top q) (m' + 1)
  let y := truncBitVec (consBit .bot q₁) (m' + 1)
  let u0 := truncBitVec q m'
  let y0 := truncBitVec q₁ m'
  have hu : BitVecAtom u := bitVecAtom_truncBitVec (bitVecAtom_consBit rfl rfl hq) (m' + 1)
  have hu0 : BitVecAtom u0 := bitVecAtom_truncBitVec hq m'
  have hy0 : BitVecAtom y0 := bitVecAtom_truncBitVec hq₁ m'
  cases j with
  | zero =>
      have hU0 : bitAt u 0 = .top := bitAt_trunc_consBit_zero (by omega) (by omega) .top q
      have hY0 : bitAt y 0 = .bot := bitAt_trunc_consBit_zero (by omega) (by omega) .bot q₁
      have hEq : bvSuccBit u y 0 =
          (BoolForm.iff .bot (qXorBF .top .top)).inst (k := 0) Fin.elim0 := by
        simp only [bvSuccBit, hU0, hY0, andPrefix, BoolForm.iff, qXorBF, BoolForm.inst, qIff, qXor]
      exact ((g0StarBRuleR (k := 0) Fin.elim0 (fun i => i.elim0) []
        (BoolForm.iff .bot (qXorBF .top .top)) Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun i => i.elim0) (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castRPoly (congrArg (· :: Δ) hEq.symm)).mono
        (polyCost_mono (by decide) _ _)
  | succ r =>
      have hBU : bitAt u (r + 1) = bitAt u0 r := bitAt_trunc_consBit_succ hmW .top q r
      have hBY : bitAt y (r + 1) = bitAt y0 r := bitAt_trunc_consBit_succ hmW .bot q₁ r
      let P := qIff (andPrefix u (r + 1)) (andPrefix u0 r)
      have hPQF : IsQFree P = true :=
        isQFree_qIff (isQFree_andPrefix hu (r + 1)) (isQFree_andPrefix hu0 r)
      have hPSz : qSize P ≤ 8 * (r + 1) + 12 := by
        simp only [P, qIff, qSize, qSize_andPrefix hu (r + 1), qSize_andPrefix hu0 r]; omega
      let dTop := g0StarB_andPrefix_top0 hmW hq (Γ := Γ) (Δ := bvSuccBit u y (r + 1) :: Δ) r
      let dStep := g0StarBRuleR (k := 4)
        ![bitAt y0 r, bitAt u0 r, andPrefix u0 r, andPrefix u (r + 1)]
        (fun i => by
          fin_cases i
          · exact isQFree_bitAt hy0 r
          · exact isQFree_bitAt hu0 r
          · exact isQFree_andPrefix hu0 r
          · exact isQFree_andPrefix hu (r + 1))
        [BoolForm.iff (.var 0) (qXorBF (.var 1) (.var 2)), BoolForm.iff (.var 3) (.var 2)]
        (BoolForm.iff (.var 0) (qXorBF (.var 1) (.var 3)))
        (P :: Γ) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_of_mem _ (hMem r rfl)
          · exact List.mem_cons_self)
        (2 * (r + 1) + 2) (by omega)
        (fun i => by
          fin_cases i
          · change qSize (bitAt y0 r) ≤ _; rw [qSize_bitAt hy0 r]; omega
          · change qSize (bitAt u0 r) ≤ _; rw [qSize_bitAt hu0 r]; omega
          · change qSize (andPrefix u0 r) ≤ _; rw [qSize_andPrefix hu0 r]; omega
          · change qSize (andPrefix u (r + 1)) ≤ _; rw [qSize_andPrefix hu (r + 1)]; omega)
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩
      have hGoalEq : (BoolForm.iff (.var 0) (qXorBF (.var 1) (.var 3))).inst
          ![bitAt y0 r, bitAt u0 r, andPrefix u0 r, andPrefix u (r + 1)] = bvSuccBit u y (r + 1) := by
        simp only [bvSuccBit, hBU, hBY, BoolForm.iff, qXorBF, BoolForm.inst, qIff, qXor,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      exact (g0StarBCutPolyGen (8 * (r + 1) + 12) hPQF hPSz dTop
        (dStep.castRPoly (congrArg (· :: Δ) hGoalEq))).mono
        (polyCost_mono (bvSuccBit_cut_arith r 2500 10000 3000 12000
          (by decide) (by decide) (by decide) (by decide)) _ _)

/-- Congruence of `andPrefix`: if `bvBitEq u₁ u₂ j ∈ Γ` for all `j < k`, then `G_0^*` proves
`qIff (andPrefix u₁ k) (andPrefix u₂ k)`. -/
def g0StarB_andPrefix_congr {W₁ W₂ : Nat} {u₁ : BitVecQ W₁} {u₂ : BitVecQ W₂}
    (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂) {Γ Δ : List QForm} :
    ∀ k : Nat, (∀ j < k, bvBitEq u₁ u₂ j ∈ Γ) →
      GStarBounded 0 Γ (qIff (andPrefix u₁ k) (andPrefix u₂ k) :: Δ)
        (polyCost ((k + 1) * (2500 * k + 10000)) Γ Δ)
  | 0, _ =>
      have hEq : qIff (andPrefix u₁ 0) (andPrefix u₂ 0) =
          (BoolForm.iff .top .top).inst (k := 0) Fin.elim0 := rfl
      ((g0StarBRule (k := 0) Fin.elim0 (fun i => i.elim0) []
        (BoolForm.iff .top .top) Γ Δ (by decide) (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (fun i => i.elim0) (by decide) (by decide)
        ⟨(fun _ h => nomatch h), by decide⟩).castR (congrArg (· :: Δ) hEq.symm)).mono
        (polyCost_mono (by decide) _ _)
  | k + 1, hEqs =>
      let P := qIff (andPrefix u₁ k) (andPrefix u₂ k)
      let R := qIff (andPrefix u₁ (k + 1)) (andPrefix u₂ (k + 1))
      have hPQF : IsQFree P = true :=
        isQFree_qIff (isQFree_andPrefix hu₁ k) (isQFree_andPrefix hu₂ k)
      have hPSz : qSize P ≤ 8 * (k + 1) + 12 := by
        simp only [P, qIff, qSize, qSize_andPrefix hu₁ k, qSize_andPrefix hu₂ k]; omega
      have hRSz : qSize R ≤ 8 * (k + 2) + 12 := by
        simp only [R, qIff, qSize, qSize_andPrefix hu₁ (k + 1), qSize_andPrefix hu₂ (k + 1)]; omega
      let ih := g0StarB_andPrefix_congr hu₁ hu₂ (Γ := Γ) (Δ := R :: Δ) k
        (fun j hj => hEqs j (Nat.lt_succ_of_lt hj))
      let dStep := g0StarBRuleR (k := 4) ![andPrefix u₁ k, andPrefix u₂ k, bitAt u₁ k, bitAt u₂ k]
        (fun i => by
          fin_cases i
          · exact isQFree_andPrefix hu₁ k
          · exact isQFree_andPrefix hu₂ k
          · exact isQFree_bitAt hu₁ k
          · exact isQFree_bitAt hu₂ k)
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3)]
        (BoolForm.iff (.and (.var 0) (.var 2)) (.and (.var 1) (.var 3)))
        (P :: Γ) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hEqs k (Nat.lt_succ_self k)))
        (2 * (k + 1) + 2) (by omega)
        (fun i => by
          fin_cases i
          · change qSize (andPrefix u₁ k) ≤ _; rw [qSize_andPrefix hu₁ k]; omega
          · change qSize (andPrefix u₂ k) ≤ _; rw [qSize_andPrefix hu₂ k]; omega
          · change qSize (bitAt u₁ k) ≤ _; rw [qSize_bitAt hu₁ k]; omega
          · change qSize (bitAt u₂ k) ≤ _; rw [qSize_bitAt hu₂ k]; omega)
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩
      have hGoalEq : (BoolForm.iff (.and (.var 0) (.var 2)) (.and (.var 1) (.var 3))).inst
          ![andPrefix u₁ k, andPrefix u₂ k, bitAt u₁ k, bitAt u₂ k] = R := by
        simp only [R, andPrefix, BoolForm.iff, BoolForm.inst, qIff,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      ((g0StarBCutPolyGen (8 * (k + 1) + 12) hPQF hPSz ih
        (dStep.castRPoly (congrArg (· :: Δ) hGoalEq))).dropRPoly (R := R)
        (Rsz := 8 * (k + 2) + 12) hRSz).mono
        (polyCost_mono (andPrefix_rec_arith k 2500 10000 (by decide) (by decide)) _ _)

/-- Pure `Nat` helper for `g0StarB_bvSuccBit_congr` budget collapse. -/
private theorem bvSuccBit_congr_arith (k : Nat) :
    (k + 1) * (2500 * k + 10000) +
      (400 * (2 * k + 2) + 1000 + (400 * (4 * k + 12) + 1000) + (8 * k + 25) + 5) +
      (8 * k + 12) + 5 ≤ (k + 2) * (4000 * k + 20000) := by
  have h1 : (k + 1) * (2500 * k + 10000) ≤ (k + 1) * (4000 * k + 20000) :=
    Nat.mul_le_mul_left (k + 1) (by omega)
  have h2 : (k + 2) * (4000 * k + 20000) = (k + 1) * (4000 * k + 20000) + (4000 * k + 20000) :=
    Nat.succ_mul (k + 1) _
  have h3 : (400 * (2 * k + 2) + 1000 + (400 * (4 * k + 12) + 1000) + (8 * k + 25) + 5) +
      (8 * k + 12) + 5 ≤ 4000 * k + 20000 := by omega
  have hL : (k + 1) * (2500 * k + 10000) +
      (400 * (2 * k + 2) + 1000 + (400 * (4 * k + 12) + 1000) + (8 * k + 25) + 5) +
      (8 * k + 12) + 5 =
      (k + 1) * (2500 * k + 10000) +
      ((400 * (2 * k + 2) + 1000 + (400 * (4 * k + 12) + 1000) + (8 * k + 25) + 5) +
      (8 * k + 12) + 5) := by simp only [Nat.add_assoc]
  rw [hL, h2]
  exact Nat.add_le_add h1 h3

/-- Pure `Nat` helper for `g0StarB_mid_le_hi` (`N = W` and `N ≠ W` cases). -/
private theorem mid_le_hi_arith (N PStep A : Nat) (hA : A ≤ 2 * N + 2) :
    (N + 1) * (PStep + 1500 * N + 6000 + 3 * (4 * N + 15) + 10) +
      (PStep + 1500 * N + 6000) + 3 * (4 * N + 15) + 10 +
      (400 * A + 1000) + (4 * N + 15) + 5 + 1 + 2 ≤
      (N + 1) * (PStep + 2000 * N + 8000) + PStep + 3000 * N + 10000 := by
  have h1 : (N + 1) * (PStep + 1500 * N + 6000 + 3 * (4 * N + 15) + 10) ≤
      (N + 1) * (PStep + 2000 * N + 8000) := Nat.mul_le_mul_left (N + 1) (by omega)
  have h2 : (PStep + 1500 * N + 6000) + 3 * (4 * N + 15) + 10 +
      (400 * A + 1000) + (4 * N + 15) + 5 + 1 + 2 ≤ PStep + 3000 * N + 10000 := by omega
  have hEq : (N + 1) * (PStep + 1500 * N + 6000 + 3 * (4 * N + 15) + 10) +
      (PStep + 1500 * N + 6000) + 3 * (4 * N + 15) + 10 +
      (400 * A + 1000) + (4 * N + 15) + 5 + 1 + 2 =
      (N + 1) * (PStep + 1500 * N + 6000 + 3 * (4 * N + 15) + 10) +
      ((PStep + 1500 * N + 6000) + 3 * (4 * N + 15) + 10 +
      (400 * A + 1000) + (4 * N + 15) + 5 + 1 + 2) := by simp only [Nat.add_assoc]
  have hEqR : (N + 1) * (PStep + 2000 * N + 8000) + PStep + 3000 * N + 10000 =
      (N + 1) * (PStep + 2000 * N + 8000) + (PStep + 3000 * N + 10000) := by
    simp only [Nat.add_assoc]
  rw [hEq, hEqR]
  exact Nat.add_le_add h1 h2

/-- Pure `Nat` helper for `g0StarB_le_hiPref_tV`. -/
private theorem le_hiPref_tV_arith (N PStep : Nat) :
    (N + 1) * (PStep + 3000 + 3 * 7 + 10) + (PStep + 3000) + 3 * 7 + 10 +
      (400 * 1 + 1000) + 7 + 5 + 1 + 2 ≤
      (N + 1) * (PStep + 3500) + PStep + 5000 := by
  have h1 : (N + 1) * (PStep + 3000 + 3 * 7 + 10) ≤ (N + 1) * (PStep + 3500) :=
    Nat.mul_le_mul_left (N + 1) (by omega)
  have h2 : (PStep + 3000) + 3 * 7 + 10 + (400 * 1 + 1000) + 7 + 5 + 1 + 2 ≤
      PStep + 5000 := by omega
  have hEq : (N + 1) * (PStep + 3000 + 3 * 7 + 10) + (PStep + 3000) + 3 * 7 + 10 +
      (400 * 1 + 1000) + 7 + 5 + 1 + 2 =
      (N + 1) * (PStep + 3000 + 3 * 7 + 10) +
      ((PStep + 3000) + 3 * 7 + 10 + (400 * 1 + 1000) + 7 + 5 + 1 + 2) := by
    simp only [Nat.add_assoc]
  have hEqR : (N + 1) * (PStep + 3500) + PStep + 5000 =
      (N + 1) * (PStep + 3500) + (PStep + 5000) := by simp only [Nat.add_assoc]
  rw [hEq, hEqR]
  exact Nat.add_le_add h1 h2

/-- Uniqueness/congruence of `bvSuccBit` in `G_0^*`: given `bvBitEq u₁ u₂ j` for `j ≤ k` and both
`bvSuccBit u₁ y₁ k`, `bvSuccBit u₂ y₂ k` in `Γ`, derives `bvBitEq y₁ y₂ k`. -/
def g0StarB_bvSuccBit_congr {W₁ W₂ W₃ W₄ : Nat}
    {u₁ : BitVecQ W₁} {u₂ : BitVecQ W₂} {y₁ : BitVecQ W₃} {y₂ : BitVecQ W₄}
    (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂) (hy₁ : BitVecAtom y₁) (hy₂ : BitVecAtom y₂)
    (k : Nat) {Γ Δ : List QForm}
    (hU : ∀ j ≤ k, bvBitEq u₁ u₂ j ∈ Γ)
    (hS1 : bvSuccBit u₁ y₁ k ∈ Γ) (hS2 : bvSuccBit u₂ y₂ k ∈ Γ) :
    GStarBounded 0 Γ (bvBitEq y₁ y₂ k :: Δ)
      (polyCost ((k + 2) * (4000 * k + 20000)) Γ (bvBitEq y₁ y₂ k :: Δ)) := by
  let P := qIff (andPrefix u₁ k) (andPrefix u₂ k)
  have hPQF : IsQFree P = true := isQFree_qIff (isQFree_andPrefix hu₁ k) (isQFree_andPrefix hu₂ k)
  have hPSz : qSize P ≤ 8 * k + 12 := by
    simp only [P, qIff, qSize, qSize_andPrefix hu₁ k, qSize_andPrefix hu₂ k]; omega
  let dC := g0StarB_andPrefix_congr hu₁ hu₂ (Γ := Γ) (Δ := bvBitEq y₁ y₂ k :: Δ) k
    (fun j hj => hU j (Nat.le_of_lt hj))
  let Q := qIff (bitAt y₁ k) (qXor (bitAt u₂ k) (andPrefix u₂ k))
  have hQQF : IsQFree Q = true := by
    have h1 := isQFree_bitAt hy₁ k
    have h2 := isQFree_bitAt hu₂ k
    have h3 := isQFree_andPrefix hu₂ k
    simp only [Q, qIff, qXor, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1.1, ⟨⟨h2.1, h3.1⟩, ⟨h2.1, h3.1⟩⟩⟩, ⟨⟨⟨h2.1, h3.1⟩, ⟨h2.1, h3.1⟩⟩, h1.1⟩⟩,
      ⟨⟨h1.2, ⟨⟨h2.2, h3.2⟩, ⟨h2.2, h3.2⟩⟩⟩, ⟨⟨⟨h2.2, h3.2⟩, ⟨h2.2, h3.2⟩⟩, h1.2⟩⟩⟩
  have hQSz : qSize Q ≤ 8 * k + 25 := by
    simp only [Q, qIff, qXor, qSize, qSize_bitAt hy₁ k, qSize_bitAt hu₂ k,
      qSize_andPrefix hu₂ k]; omega
  let dMid1 := g0StarBRule (k := 5)
    ![bitAt y₁ k, bitAt u₁ k, bitAt u₂ k, andPrefix u₁ k, andPrefix u₂ k]
    (fun i => by
      fin_cases i
      · exact isQFree_bitAt hy₁ k
      · exact isQFree_bitAt hu₁ k
      · exact isQFree_bitAt hu₂ k
      · exact isQFree_andPrefix hu₁ k
      · exact isQFree_andPrefix hu₂ k)
    [BoolForm.iff (.var 0) (qXorBF (.var 1) (.var 3)),
     BoolForm.iff (.var 1) (.var 2),
     BoolForm.iff (.var 3) (.var 4)]
    (BoolForm.iff (.var 0) (qXorBF (.var 2) (.var 4)))
    (P :: Γ) (bvBitEq y₁ y₂ k :: Δ) (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ hS1
      · exact List.mem_cons_of_mem _ (hU k (Nat.le_refl k))
      · exact List.mem_cons_self)
    (2 * k + 2) (by omega)
    (fun i => by
      fin_cases i
      · change qSize (bitAt y₁ k) ≤ _; rw [qSize_bitAt hy₁ k]; omega
      · change qSize (bitAt u₁ k) ≤ _; rw [qSize_bitAt hu₁ k]; omega
      · change qSize (bitAt u₂ k) ≤ _; rw [qSize_bitAt hu₂ k]; omega
      · change qSize (andPrefix u₁ k) ≤ _; rw [qSize_andPrefix hu₁ k]; omega
      · change qSize (andPrefix u₂ k) ≤ _; rw [qSize_andPrefix hu₂ k]; omega)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  let dMid2 := g0StarBRuleR (k := 3)
    ![bitAt y₁ k, bitAt y₂ k, qXor (bitAt u₂ k) (andPrefix u₂ k)]
    (fun i => by
      fin_cases i
      · exact isQFree_bitAt hy₁ k
      · exact isQFree_bitAt hy₂ k
      · change IsQFree (qXor (bitAt u₂ k) (andPrefix u₂ k)) = true
        have h2 := isQFree_bitAt hu₂ k; have h3 := isQFree_andPrefix hu₂ k
        simp only [qXor, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h2 h3 ⊢
        exact ⟨⟨⟨h2.1, h3.1⟩, ⟨h2.1, h3.1⟩⟩, ⟨⟨h2.2, h3.2⟩, ⟨h2.2, h3.2⟩⟩⟩)
    [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 2)]
    (BoolForm.iff (.var 0) (.var 1))
    (Q :: P :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS2))
    (4 * k + 12) (by omega)
    (fun i => by
      fin_cases i
      · change qSize (bitAt y₁ k) ≤ _; rw [qSize_bitAt hy₁ k]; omega
      · change qSize (bitAt y₂ k) ≤ _; rw [qSize_bitAt hy₂ k]; omega
      · change qSize (qXor (bitAt u₂ k) (andPrefix u₂ k)) ≤ _
        simp only [qXor, qSize, qSize_bitAt hu₂ k, qSize_andPrefix hu₂ k]; omega)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩
  let dStep := g0StarBCutPolyGen (8 * k + 25) hQQF hQSz dMid1 dMid2
  have hCut := g0StarBCutPolyGen (8 * k + 12) hPQF hPSz dC dStep
  exact hCut.mono (polyCost_mono (bvSuccBit_congr_arith k) _ _)

/-- **Midpoint Upper-Bound Lemma (`g0StarB_mid_le_hi`):**
For `k + 1 ≤ W ≤ N`, `m' := W - (k + 1)`, `u := shiftVec k (consBit .top q)`, and
`v := shiftVec (k + 1) q₁`, given `ch : LeChain Γ u v N PStep` and
`∀ j < m' + 1, bvSuccBit (truncBitVec q m') (truncBitVec q₁ m') j ∈ Γ`, derives `ch.wire N`
in `G_0^*` via the invariant `ch.wire (k + 1 + i) ↔ ¬(andPrefix (trunc q m') i)`. -/
def g0StarB_mid_le_hi {W k N PStep : Nat} (hkW : k + 1 ≤ W) (hWN : W ≤ N)
    {q q₁ : BitVecQ W} (hq : BitVecAtom q) (hq₁ : BitVecAtom q₁)
    {Γ Δ : List QForm}
    (ch : LeChain Γ (shiftVec k (consBit .top q)) (shiftVec (k + 1) q₁) N PStep)
    (hSucc : ∀ j < (W - (k + 1)) + 1,
      bvSuccBit (truncBitVec q (W - (k + 1))) (truncBitVec q₁ (W - (k + 1))) j ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 2000 * N + 8000) + PStep + 3000 * N + 10000) Γ Δ) := by
  let m' := W - (k + 1)
  let u := shiftVec k (consBit .top q)
  let v := shiftVec (k + 1) q₁
  let qT := truncBitVec q m'
  let q1T := truncBitVec q₁ m'
  have hu : BitVecAtom u := bitVecAtom_shiftVec k (bitVecAtom_consBit rfl rfl hq)
  have hv : BitVecAtom v := bitVecAtom_shiftVec (k + 1) hq₁
  have hqT : BitVecAtom qT := bitVecAtom_truncBitVec hq m'
  have hq1T : BitVecAtom q1T := bitVecAtom_truncBitVec hq₁ m'
  let F : Nat → QForm := fun j =>
    if j ≤ k then qIff (ch.wire (Nat.min j N)) .top
    else if j ≤ W then qIff (ch.wire (Nat.min j N)) (.neg (andPrefix qT (j - (k + 1))))
    else ch.wire (Nat.min j N)
  have hQF : ∀ j, IsQFree (F j) = true := fun j => by
    dsimp only [F]
    split
    · exact isQFree_qIff (ch.wire_atom _ (Nat.min_le_right j N)).1 rfl
    · split
      · exact isQFree_qIff (ch.wire_atom _ (Nat.min_le_right j N)).1 (isQFree_andPrefix hqT _)
      · exact (ch.wire_atom _ (Nat.min_le_right j N)).1
  have hSz : ∀ j ≤ N, qSize (F j) ≤ 4 * N + 15 := fun j hj => by
    dsimp only [F]
    split
    · simp only [qIff, qSize, (ch.wire_atom _ (Nat.min_le_right j N)).2]; omega
    · split
      · simp only [qIff, qSize, (ch.wire_atom _ (Nat.min_le_right j N)).2,
          qSize_andPrefix hqT _]; omega
      · simp only [(ch.wire_atom _ (Nat.min_le_right j N)).2]; omega
  let dLoop := g0StarB_chainLoop F hQF (PStep + 1500 * N + 6000) (4 * N + 15) N hSz Γ
    (ch.wire N :: Δ)
    (fun Δ' => by
      have hF0 : F 0 = qIff (ch.wire 0) .top := by
        simp only [F, Nat.zero_le, ↓reduceIte, Nat.zero_min]
      exact ((ch.base Γ Δ' (fun _ h => h)).castR (congrArg (· :: Δ') hF0.symm)).mono
        (Nat.le_trans (polyCost_mono (by omega) Γ Δ') (polyCost_mono_consR _ Γ Δ' (F 0))))
    (fun j hj Δ' => by
      have hMinJ : Nat.min j N = j := Nat.min_eq_left (Nat.le_of_lt hj)
      have hMinJ1 : Nat.min (j + 1) N = j + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hj)
      have hMemF : F j ∈ accumList F (j + 1) ++ Γ :=
        List.mem_append_left _ (mem_accumList_of_lt F (Nat.lt_succ_self j))
      let Γ' := accumList F (j + 1) ++ Γ
      by_cases hjk : j < k
      · have hFj : F j = qIff (ch.wire j) .top := by
          have h1 : j ≤ k := Nat.le_of_lt hjk
          simp only [F, h1, ↓reduceIte, hMinJ]
        have hFj1 : F (j + 1) = qIff (ch.wire (j + 1)) .top := by
          have h1 : j + 1 ≤ k := hjk
          simp only [F, h1, ↓reduceIte, hMinJ1]
        have hBU : bitAt u j = .bot := bitAt_shiftVec_lt k _ hjk
        have hBV : bitAt v j = .bot := bitAt_shiftVec_lt (k + 1) _ (by omega)
        let dR := g0StarBRuleR (k := 2) ![ch.wire (j + 1), ch.wire j]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
            · exact (ch.wire_atom j (Nat.le_of_lt hj)).1)
          [BoolForm.iff (.var 0) (bvLeStepBF .bot .bot (.var 1)), BoolForm.iff (.var 1) .top]
          (BoolForm.iff (.var 0) .top)
          (qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt v j) (ch.wire j)) :: Γ')
          Δ' (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · rw [hBU, hBV]; exact List.mem_cons_self
            · change qIff (ch.wire j) .top ∈ _
              rw [← hFj]; exact List.mem_cons_of_mem _ hMemF)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2
            · exact Nat.le_of_eq (ch.wire_atom j (Nat.le_of_lt hj)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩
        let dBody := dR.castRPoly (congrArg (· :: Δ') hFj1.symm)
        exact (ch.cutStep hu hv j hj (fun _ h => List.mem_append_right _ h) dBody).mono
          (polyCost_mono (by omega) _ _)
      · by_cases hjeq : j = k
        · subst hjeq
          have hFj : F j = qIff (ch.wire j) .top := by
            simp only [F, Nat.le_refl, ↓reduceIte, hMinJ]
          have hFj1 : F (j + 1) = qIff (ch.wire (j + 1)) (.neg .top) := by
            have h1 : ¬(j + 1 ≤ j) := by omega
            simp only [F, h1, hkW, ↓reduceIte, hMinJ1, Nat.sub_self, andPrefix]
          have hBU : bitAt u j = .top := bitAt_shiftVec_consBit_eq (by omega) .top q
          have hBV : bitAt v j = .bot := bitAt_shiftVec_lt (j + 1) _ (Nat.lt_succ_self j)
          let dR := g0StarBRuleR (k := 2) ![ch.wire (j + 1), ch.wire j]
            (fun r => by
              fin_cases r
              · exact (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
              · exact (ch.wire_atom j (Nat.le_of_lt hj)).1)
            [BoolForm.iff (.var 0) (bvLeStepBF .top .bot (.var 1)), BoolForm.iff (.var 1) .top]
            (BoolForm.iff (.var 0) (.neg .top))
            (qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt v j) (ch.wire j)) :: Γ')
            Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · rw [hBU, hBV]; exact List.mem_cons_self
              · change qIff (ch.wire j) .top ∈ _
                rw [← hFj]; exact List.mem_cons_of_mem _ hMemF)
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2
              · exact Nat.le_of_eq (ch.wire_atom j (Nat.le_of_lt hj)).2)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩
          let dBody := dR.castRPoly (congrArg (· :: Δ') hFj1.symm)
          exact (ch.cutStep hu hv j hj (fun _ h => List.mem_append_right _ h) dBody).mono
            (polyCost_mono (by omega) _ _)
        · by_cases hjW : j < W
          · let i := j - (k + 1)
            have hiLt : i < m' := by dsimp only [i, m']; omega
            have hJeq : k + 1 + i = j := by dsimp only [i]; omega
            have hFj : F j = qIff (ch.wire j) (.neg (andPrefix qT i)) := by
              have h1 : ¬(j ≤ k) := by omega
              have h2 : j ≤ W := Nat.le_of_lt hjW
              simp only [F, h1, h2, ↓reduceIte, hMinJ, i]
            have hFj1 : F (j + 1) = qIff (ch.wire (j + 1)) (.neg (.and (andPrefix qT i) (bitAt qT i))) := by
              have h1 : ¬(j + 1 ≤ k) := by omega
              have h2 : j + 1 ≤ W := hjW
              have hSub : j + 1 - (k + 1) = i + 1 := by dsimp only [i]; omega
              simp only [F, h1, h2, ↓reduceIte, hMinJ1, hSub, andPrefix]
            have hBU : bitAt u j = bitAt qT i := by
              rw [← hJeq]; exact bitAt_shiftVec_consBit_gt k .top q i
            have hBV : bitAt v j = bitAt q1T i := by
              rw [← hJeq]; exact bitAt_shiftVec_succ_gt k q₁ i
            have hSuccI : bvSuccBit qT q1T i ∈ Γ' :=
              List.mem_append_right _ (hSucc i (by omega))
            let dR := g0StarBRuleR (k := 5)
              ![ch.wire (j + 1), bitAt qT i, bitAt q1T i, ch.wire j, andPrefix qT i]
              (fun r => by
                fin_cases r
                · exact (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
                · exact isQFree_bitAt hqT i
                · exact isQFree_bitAt hq1T i
                · exact (ch.wire_atom j (Nat.le_of_lt hj)).1
                · exact isQFree_andPrefix hqT i)
              [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
               BoolForm.iff (.var 2) (qXorBF (.var 1) (.var 4)),
               BoolForm.iff (.var 3) (.neg (.var 4))]
              (BoolForm.iff (.var 0) (.neg (.and (.var 4) (.var 1))))
              (qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt v j) (ch.wire j)) :: Γ')
              Δ' (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl
                · rw [hBU, hBV]; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ hSuccI
                · change qIff (ch.wire j) (.neg (andPrefix qT i)) ∈ _
                  rw [← hFj]; exact List.mem_cons_of_mem _ hMemF)
              (2 * N + 2) (by omega)
              (fun r => by
                fin_cases r
                · change qSize (ch.wire (j + 1)) ≤ _; rw [(ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2]; omega
                · change qSize (bitAt qT i) ≤ _; rw [qSize_bitAt hqT i]; omega
                · change qSize (bitAt q1T i) ≤ _; rw [qSize_bitAt hq1T i]; omega
                · change qSize (ch.wire j) ≤ _; rw [(ch.wire_atom j (Nat.le_of_lt hj)).2]; omega
                · change qSize (andPrefix qT i) ≤ _; rw [qSize_andPrefix hqT i]; omega)
              (by decide) (by decide)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
            let dBody := dR.castRPoly (congrArg (· :: Δ') hFj1.symm)
            exact (ch.cutStep hu hv j hj (fun _ h => List.mem_append_right _ h) dBody).mono
              (polyCost_mono (by omega) _ _)
          · by_cases hjeqW : j = W
            · subst hjeqW
              have hFj : F j = qIff (ch.wire j) (.neg (andPrefix qT m')) := by
                have h1 : ¬(j ≤ k) := by omega
                simp only [F, h1, Nat.le_refl, ↓reduceIte, hMinJ, m']
              have hFj1 : F (j + 1) = ch.wire (j + 1) := by
                have h1 : ¬(j + 1 ≤ k) := by omega
                have h2 : ¬(j + 1 ≤ j) := by omega
                simp only [F, h1, h2, ↓reduceIte, hMinJ1]
              have hBU : bitAt u j = .bot := by
                rw [bitAt_shiftVec]
                have h : ¬(k ≤ j ∧ j < j) := by omega
                simp only [h, ↓reduceDIte]
              have hBV : bitAt v j = .bot := by
                rw [bitAt_shiftVec]
                have h : ¬(k + 1 ≤ j ∧ j < j) := by omega
                simp only [h, ↓reduceDIte]
              have hCarry : qIff .bot (qXor .bot (andPrefix qT m')) ∈ Γ' := by
                have h0 : bvSuccBit qT q1T m' ∈ Γ := hSucc m' (Nat.lt_succ_self m')
                have hB1 : bitAt qT m' = .bot := by simp only [qT, bitAt, truncBitVec, Nat.lt_irrefl, ↓reduceDIte]
                have hB2 : bitAt q1T m' = .bot := by simp only [q1T, bitAt, truncBitVec, Nat.lt_irrefl, ↓reduceDIte]
                simp only [bvSuccBit, hB1, hB2] at h0
                exact List.mem_append_right _ h0
              let dR := g0StarBRuleR (k := 3) ![ch.wire (j + 1), ch.wire j, andPrefix qT m']
                (fun r => by
                  fin_cases r
                  · exact (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
                  · exact (ch.wire_atom j (Nat.le_of_lt hj)).1
                  · exact isQFree_andPrefix hqT m')
                [BoolForm.iff (.var 0) (bvLeStepBF .bot .bot (.var 1)),
                 BoolForm.iff (.var 1) (.neg (.var 2)),
                 BoolForm.iff .bot (qXorBF .bot (.var 2))]
                (.var 0)
                (qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt v j) (ch.wire j)) :: Γ')
                Δ' (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl
                  · rw [hBU, hBV]; exact List.mem_cons_self
                  · change qIff (ch.wire j) (.neg (andPrefix qT m')) ∈ _
                    rw [← hFj]; exact List.mem_cons_of_mem _ hMemF
                  · exact List.mem_cons_of_mem _ hCarry)
                (2 * N + 2) (by omega)
                (fun r => by
                  fin_cases r
                  · change qSize (ch.wire (j + 1)) ≤ _; rw [(ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2]; omega
                  · change qSize (ch.wire j) ≤ _; rw [(ch.wire_atom j (Nat.le_of_lt hj)).2]; omega
                  · change qSize (andPrefix qT m') ≤ _; rw [qSize_andPrefix hqT m']; omega)
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
              let dBody := dR.castRPoly (congrArg (· :: Δ') hFj1.symm)
              exact (ch.cutStep hu hv j hj (fun _ h => List.mem_append_right _ h) dBody).mono
                (polyCost_mono (by omega) _ _)
            · have hFj : F j = ch.wire j := by
                have h1 : ¬(j ≤ k) := by omega
                have h2 : ¬(j ≤ W) := by omega
                simp only [F, h1, h2, ↓reduceIte, hMinJ]
              have hFj1 : F (j + 1) = ch.wire (j + 1) := by
                have h1 : ¬(j + 1 ≤ k) := by omega
                have h2 : ¬(j + 1 ≤ W) := by omega
                simp only [F, h1, h2, ↓reduceIte, hMinJ1]
              have hBU : bitAt u j = .bot := by
                rw [bitAt_shiftVec]
                have h : ¬(k ≤ j ∧ j < W) := by omega
                simp only [h, ↓reduceDIte]
              have hBV : bitAt v j = .bot := by
                rw [bitAt_shiftVec]
                have h : ¬(k + 1 ≤ j ∧ j < W) := by omega
                simp only [h, ↓reduceDIte]
              let dR := g0StarBRuleR (k := 2) ![ch.wire (j + 1), ch.wire j]
                (fun r => by
                  fin_cases r
                  · exact (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
                  · exact (ch.wire_atom j (Nat.le_of_lt hj)).1)
                [BoolForm.iff (.var 0) (bvLeStepBF .bot .bot (.var 1)), .var 1]
                (.var 0)
                (qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt v j) (ch.wire j)) :: Γ')
                Δ' (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl
                  · rw [hBU, hBV]; exact List.mem_cons_self
                  · change ch.wire j ∈ _
                    rw [← hFj]; exact List.mem_cons_of_mem _ hMemF)
                1 (Nat.le_refl 1)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_of_eq (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2
                  · exact Nat.le_of_eq (ch.wire_atom j (Nat.le_of_lt hj)).2)
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl <;> decide), by decide⟩
              let dBody := dR.castRPoly (congrArg (· :: Δ') hFj1.symm)
              exact (ch.cutStep hu hv j hj (fun _ h => List.mem_append_right _ h) dBody).mono
                (polyCost_mono (by omega) _ _))
  by_cases hNW : N = W
  · have hFN : F N = qIff (ch.wire N) (.neg (andPrefix qT m')) := by
      have h1 : ¬(N ≤ k) := by omega
      have h2 : N ≤ W := Nat.le_of_eq hNW
      have hSub : N - (k + 1) = m' := by dsimp only [m']; omega
      simp only [F, h1, h2, ↓reduceIte, Nat.min_self, hSub]
    have hCarry : qIff .bot (qXor .bot (andPrefix qT m')) ∈ Γ := by
      have h0 : bvSuccBit qT q1T m' ∈ Γ := hSucc m' (Nat.lt_succ_self m')
      have hB1 : bitAt qT m' = .bot := by simp only [qT, bitAt, truncBitVec, Nat.lt_irrefl, ↓reduceDIte]
      have hB2 : bitAt q1T m' = .bot := by simp only [q1T, bitAt, truncBitVec, Nat.lt_irrefl, ↓reduceDIte]
      simp only [bvSuccBit, hB1, hB2] at h0; exact h0
    let dEnd := g0StarBRuleR (k := 2) ![ch.wire N, andPrefix qT m']
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom N (Nat.le_refl N)).1
        · exact isQFree_andPrefix hqT m')
      [BoolForm.iff (.var 0) (.neg (.var 1)), BoolForm.iff .bot (qXorBF .bot (.var 1))]
      (.var 0)
      (F N :: Γ) Δ (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · change qIff (ch.wire N) (.neg (andPrefix qT m')) ∈ _
          rw [← hFN]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hCarry)
      (2 * N + 2) (by omega)
      (fun r => by
        fin_cases r
        · change qSize (ch.wire N) ≤ _; rw [(ch.wire_atom N (Nat.le_refl N)).2]; omega
        · change qSize (andPrefix qT m') ≤ _; rw [qSize_andPrefix hqT m']; omega)
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩
    have hCut := g0StarBCutPolyGen (4 * N + 15) (hQF N) (hSz N (Nat.le_refl N))
      (dLoop.mono (polyCost_mono (Nat.le_refl _) _ _)) dEnd
    exact (hCut.dropRPoly (R := ch.wire N) (Rsz := 1)
      (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)).mono
      (polyCost_mono (mid_le_hi_arith N PStep (2 * N + 2) (Nat.le_refl _)) _ _)
  · have hFN : F N = ch.wire N := by
      have h1 : ¬(N ≤ k) := by omega
      have h2 : ¬(N ≤ W) := by omega
      simp only [F, h1, h2, ↓reduceIte, Nat.min_self]
    let dEnd := g0StarBRuleR (k := 1) ![ch.wire N]
      (fun r => by fin_cases r; exact (ch.wire_atom N (Nat.le_refl N)).1)
      [.var 0] (.var 0) (F N :: Γ) Δ (by decide)
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        change ch.wire N ∈ _; rw [← hFN]; exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
      (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
    have hCut := g0StarBCutPolyGen (4 * N + 15) (hQF N) (hSz N (Nat.le_refl N))
      (dLoop.mono (polyCost_mono (Nat.le_refl _) _ _)) dEnd
    exact (hCut.dropRPoly (R := ch.wire N) (Rsz := 1)
      (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)).mono
      (polyCost_mono (mid_le_hi_arith N PStep 1 (by omega)) _ _)

/-- **Prefix Dominance Lemma (`g0StarB_le_hiPref_tV`):**
For `k < W ≤ N`, `hiPref := shiftVec k (consBit .top (shiftDown (k + 1) tV))`, given
`ch : LeChain Γ hiPref tV N PStep` and `tV ⟨k, hkW⟩ ∈ Γ`, proves `ch.wire N` in `G_0^*`. -/
def g0StarB_le_hiPref_tV {W k N PStep : Nat} (hkW : k < W) (_hWN : W ≤ N)
    {tV : BitVecQ W} (htV : BitVecAtom tV) {Γ Δ : List QForm}
    (ch : LeChain Γ (shiftVec k (consBit .top (shiftDown (k + 1) tV))) tV N PStep)
    (hBit : tV ⟨k, hkW⟩ ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 3500) + PStep + 5000) Γ Δ) := by
  let u := shiftVec k (consBit .top (shiftDown (k + 1) tV))
  have hu : BitVecAtom u :=
    bitVecAtom_shiftVec k (bitVecAtom_consBit rfl rfl (bitVecAtom_shiftDown (k + 1) htV))
  let F : Nat → QForm := fun j => qIff (ch.wire (Nat.min j N)) .top
  have hQF : ∀ j, IsQFree (F j) = true := fun j =>
    isQFree_qIff (ch.wire_atom _ (Nat.min_le_right j N)).1 rfl
  have hSz : ∀ j ≤ N, qSize (F j) ≤ 7 := fun j _ => by
    simp only [F, qIff, qSize, (ch.wire_atom _ (Nat.min_le_right j N)).2]; decide
  let dLoop := g0StarB_chainLoop F hQF (PStep + 3000) 7 N hSz Γ (ch.wire N :: Δ)
    (fun Δ' => by
      have hF0 : F 0 = qIff (ch.wire 0) .top := by simp only [F, Nat.zero_min]
      exact ((ch.base Γ Δ' (fun _ h => h)).castR (congrArg (· :: Δ') hF0.symm)).mono
        (Nat.le_trans (polyCost_mono (by omega) Γ Δ') (polyCost_mono_consR _ Γ Δ' (F 0))))
    (fun j hj Δ' => by
      have hMinJ : Nat.min j N = j := Nat.min_eq_left (Nat.le_of_lt hj)
      have hMinJ1 : Nat.min (j + 1) N = j + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hj)
      have hFj : F j = qIff (ch.wire j) .top := by simp only [F, hMinJ]
      have hFj1 : F (j + 1) = qIff (ch.wire (j + 1)) .top := by simp only [F, hMinJ1]
      let Γ' := accumList F (j + 1) ++ Γ
      have hMemF : qIff (ch.wire j) .top ∈ Γ' :=
        hFj ▸ List.mem_append_left _ (mem_accumList_of_lt F (Nat.lt_succ_self j))
      by_cases hjk : j < k
      · have hBU : bitAt u j = .bot := bitAt_shiftVec_lt k _ hjk
        let dR := g0StarBRuleR (k := 3) ![ch.wire (j + 1), bitAt tV j, ch.wire j]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
            · exact isQFree_bitAt htV j
            · exact (ch.wire_atom j (Nat.le_of_lt hj)).1)
          [BoolForm.iff (.var 0) (bvLeStepBF .bot (.var 1) (.var 2)), BoolForm.iff (.var 2) .top]
          (BoolForm.iff (.var 0) .top)
          (qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt tV j) (ch.wire j)) :: Γ')
          Δ' (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · rw [hBU]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ hMemF)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2
            · exact Nat.le_of_eq (qSize_bitAt htV j)
            · exact Nat.le_of_eq (ch.wire_atom j (Nat.le_of_lt hj)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩
        let dBody := dR.castRPoly (congrArg (· :: Δ') hFj1.symm)
        exact (ch.cutStep hu htV j hj (fun _ h => List.mem_append_right _ h) dBody).mono
          (polyCost_mono (by omega) _ _)
      · by_cases hjeq : j = k
        · subst hjeq
          have hBU : bitAt u j = .top := bitAt_shiftVec_consBit_eq hkW .top _
          have hBV : bitAt tV j = tV ⟨j, hkW⟩ := by simp only [bitAt, hkW, ↓reduceDIte]
          let dR := g0StarBRuleR (k := 3) ![ch.wire (j + 1), tV ⟨j, hkW⟩, ch.wire j]
            (fun r => by
              fin_cases r
              · exact (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
              · exact (htV ⟨j, hkW⟩).1
              · exact (ch.wire_atom j (Nat.le_of_lt hj)).1)
            [BoolForm.iff (.var 0) (bvLeStepBF .top (.var 1) (.var 2)),
             .var 1, BoolForm.iff (.var 2) .top]
            (BoolForm.iff (.var 0) .top)
            (qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt tV j) (ch.wire j)) :: Γ')
            Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · rw [hBU, hBV]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ hBit)
              · exact List.mem_cons_of_mem _ hMemF)
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2
              · exact Nat.le_of_eq (htV ⟨j, hkW⟩).2
              · exact Nat.le_of_eq (ch.wire_atom j (Nat.le_of_lt hj)).2)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
          let dBody := dR.castRPoly (congrArg (· :: Δ') hFj1.symm)
          exact (ch.cutStep hu htV j hj (fun _ h => List.mem_append_right _ h) dBody).mono
            (polyCost_mono (by omega) _ _)
        · have hEqBit : bitAt u j = bitAt tV j := by
            by_cases hjW : j < W
            · have hJeq : k + 1 + (j - (k + 1)) = j := by omega
              rw [← hJeq, bitAt_shiftVec_consBit_gt]
              have h1 : j - (k + 1) < W - (k + 1) := by omega
              have h2 : j - (k + 1) < W := by omega
              simp only [bitAt, truncBitVec, shiftDown, h1, h2, ↓reduceDIte]
              have h3 : j - (k + 1) + (k + 1) < W := by omega
              have h4 : k + 1 + (j - (k + 1)) < W := by omega
              simp only [h3, h4, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
            · rw [bitAt_shiftVec]
              have h1 : ¬(k ≤ j ∧ j < W) := by omega
              simp only [h1, bitAt, hjW, and_false, ↓reduceDIte]
          let dR := g0StarBRuleR (k := 3) ![ch.wire (j + 1), bitAt tV j, ch.wire j]
            (fun r => by
              fin_cases r
              · exact (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
              · exact isQFree_bitAt htV j
              · exact (ch.wire_atom j (Nat.le_of_lt hj)).1)
            [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 1) (.var 2)),
             BoolForm.iff (.var 2) .top]
            (BoolForm.iff (.var 0) .top)
            (qIff (ch.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt tV j) (ch.wire j)) :: Γ')
            Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · rw [hEqBit]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ hMemF)
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (ch.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2
              · exact Nat.le_of_eq (qSize_bitAt htV j)
              · exact Nat.le_of_eq (ch.wire_atom j (Nat.le_of_lt hj)).2)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide), by decide⟩
          let dBody := dR.castRPoly (congrArg (· :: Δ') hFj1.symm)
          exact (ch.cutStep hu htV j hj (fun _ h => List.mem_append_right _ h) dBody).mono
            (polyCost_mono (by omega) _ _))
  let dEnd := g0StarBRuleR (k := 1) ![ch.wire N]
    (fun r => by fin_cases r; exact (ch.wire_atom N (Nat.le_refl N)).1)
    [BoolForm.iff (.var 0) .top] (.var 0) (F N :: Γ) Δ (by decide)
    (fun g hg => by
      rcases List.mem_singleton.mp hg with rfl
      have hFN : F N = qIff (ch.wire N) .top := by simp only [F, Nat.min_self]
      change qIff (ch.wire N) .top ∈ _
      rw [← hFN]; exact List.mem_cons_self)
    1 (Nat.le_refl 1)
    (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
    (by decide) (by decide)
    ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
  have hCut := g0StarBCutPolyGen 7 (hQF N) (hSz N (Nat.le_refl N))
    (dLoop.mono (polyCost_mono (Nat.le_refl _) _ _)) dEnd
  exact (hCut.dropRPoly (R := ch.wire N) (Rsz := 1)
    (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)).mono
    (polyCost_mono (le_hiPref_tV_arith N PStep) _ _)

/-! ## Section 2: Binary-Doubling `Σᵇ₁-IND` Compiler (`gDag1_sigma1b_ind`) -/

/-- `bitAt` of a renamed term `t.rename Fin.succ` compiled in `consBitVec v env` matches `t` in `env`. -/
theorem bitAt_compileTerm_rename_succ {ctx W : Nat} {m : Fin ctx → Nat}
    (v : BitVecQ W) (env : ∀ i : Fin ctx, BitVecQ (m i)) (t : PV1Term false ctx)
    (c : QCircuit) (b j : Nat) :
    bitAt (circuitBitVec b
      (compileTerm c (consBounds W m) (consBitVec v env) (t.rename Fin.succ)).wires) j =
      bitAt (circuitBitVec b (compileTerm c m env t).wires) j := by
  have hSp := compileTerm_rename Fin.succ (consBounds W m) (consBitVec v env) t c
  have hW : termWidth (consBounds W m) (t.rename Fin.succ) = termWidth m t :=
    termWidth_rename Fin.succ (consBounds W m) t
  dsimp only [bitAt, circuitBitVec]
  by_cases hj : j < termWidth m t
  · have hj' : j < termWidth (consBounds W m) (t.rename Fin.succ) := by rw [hW]; exact hj
    simp only [hj, hj', ↓reduceDIte]
    exact congrArg (fun w => QForm.fvar (b + w)) (hSp.2 j hj' hj)
  · have hj' : ¬(j < termWidth (consBounds W m) (t.rename Fin.succ)) := by rw [hW]; exact hj
    simp only [hj, hj', ↓reduceDIte]

/-- `bvEqList` of two bit-vectors is invariant under pointwise `bitAt` equality. -/
theorem bvEqList_congr_bitAt {W₁ W₂ W₃ W₄ : Nat}
    {u₁ : BitVecQ W₁} {v₁ : BitVecQ W₂} {u₂ : BitVecQ W₃} {v₂ : BitVecQ W₄}
    (hMax : Nat.max W₁ W₂ = Nat.max W₃ W₄)
    (hU : ∀ j, bitAt u₁ j = bitAt u₂ j) (hV : ∀ j, bitAt v₁ j = bitAt v₂ j) :
    bvEqList u₁ v₁ = bvEqList u₂ v₂ := by
  dsimp only [bvEqList, bvEqListN]
  rw [hMax]
  have hFun : bvBitEq u₁ v₁ = bvBitEq u₂ v₂ := by
    funext j; simp only [bvBitEq, hU j, hV j]
  rw [hFun]

/-- Local helper: modus ponens on three atomic formulas in `G_0^*` (`A, B ∈ Γ` and `Γ ⊢ (A ∧ B) → C, C, Δ`). -/
private def g0StarB_mp_and_local {Γ Δ : List QForm} {P : Nat} (A B C : QForm)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1)
    (hBQF : IsQFree B = true) (hBSz : qSize B = 1)
    (hCQF : IsQFree C = true) (hCSz : qSize C = 1)
    (hA : A ∈ Γ) (hB : B ∈ Γ)
    (dImp : GStarBounded 0 Γ (.imp (.and A B) C :: C :: Δ) (polyCost P Γ (C :: Δ))) :
    GStarBounded 0 Γ (C :: Δ) (polyCost (P + 1500) Γ Δ) := by
  have hImpQF : IsQFree (.imp (.and A B) C) = true := by
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hAQF hBQF hCQF ⊢
    exact ⟨⟨⟨hAQF.1, hBQF.1⟩, hCQF.1⟩, ⟨⟨hAQF.2, hBQF.2⟩, hCQF.2⟩⟩
  have hImpSz : qSize (.imp (.and A B) C) ≤ 5 := by simp only [qSize, hASz, hBSz, hCSz]; decide
  let dR := g0StarBRuleR (k := 3) ![A, B, C]
    (fun r => by fin_cases r; exact hAQF; exact hBQF; exact hCQF)
    [.var 0, .var 1, .imp (.and (.var 0) (.var 1)) (.var 2)] (.var 2)
    (.imp (.and A B) C :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ hA
      · exact List.mem_cons_of_mem _ hB
      · exact List.mem_cons_self)
    1 (Nat.le_refl 1)
    (fun r => by fin_cases r; exact Nat.le_of_eq hASz; exact Nat.le_of_eq hBSz; exact Nat.le_of_eq hCSz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  exact ((g0StarBCutPolyGen 5 hImpQF hImpSz dImp dR).dropRPoly (R := C) (Rsz := 1)
    (Nat.le_of_eq hCSz)).mono (polyCost_mono (by omega) _ _)

/-- Transfer a `LeChain Γ u v N PStep` on the left argument along reversed `bvBitEq u u' k ∈ Γ`. -/
def LeChain.transferBvEqL_rev {W₁ W₂ W₃ N PStep : Nat} {Γ : List QForm}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {u' : BitVecQ W₃}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hu' : BitVecAtom u')
    (ch : LeChain Γ u v N PStep)
    (hU : ∀ k < Nat.max W₁ W₃, bvBitEq u u' k ∈ Γ) :
    LeChain Γ u' v N (PStep + 3500) where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base := fun Γ' Δ' hSub => (ch.base Γ' Δ' hSub).mono (polyCost_mono (by omega) _ _)
  step := fun k hk Γ' Δ' hSub => by
    let goal := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u' k) (bitAt v k) (ch.wire k))
    let qS := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire k))
    let dS := ch.step k hk Γ' (goal :: Δ') hSub
    let dEqU := g0StarB_bvBitEq_any hu hu' (qS :: Γ') (goal :: Δ')
      (fun j hj => List.mem_cons_of_mem _ (hSub _ (hU j hj))) k
    let dFin := g0StarBRuleR (k := 5)
      ![ch.wire (k + 1), bitAt u k, bitAt v k, ch.wire k, bitAt u' k]
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
        · exact isQFree_bitAt hu k
        · exact isQFree_bitAt hv k
        · exact (ch.wire_atom k (Nat.le_of_lt hk)).1
        · exact isQFree_bitAt hu' k)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 1) (.var 4)]
      (BoolForm.iff (.var 0) (bvLeStepBF (.var 4) (.var 2) (.var 3)))
      (bvBitEq u u' k :: qS :: Γ') Δ' (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu k)
        · exact Nat.le_of_eq (qSize_bitAt hv k)
        · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu' k))
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩
    have hSzS : qSize qS ≤ 30 := by
      dsimp only [qS, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hSzG : qSize goal ≤ 30 := by
      dsimp only [goal, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu' k) (qSize_bitAt hv k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hQFS : IsQFree qS = true := isQFree_qIff
      (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
      (isQFree_bvLeStepForm (isQFree_bitAt hu k) (isQFree_bitAt hv k)
        (ch.wire_atom k (Nat.le_of_lt hk)).1)
    exact ((g0StarBCutPolyGen 30 hQFS hSzS dS
      (g0StarBCutPolyGen 7 (isQFree_bvBitEq hu hu' k) (Nat.le_of_eq (qSize_bvBitEq hu hu' k)) dEqU
        (dFin.castHeadR rfl))).dropRPoly hSzG).mono
      (polyCost_mono (by omega) Γ' Δ')

/-- Transfer a `LeChain Γ u v N PStep` on the right argument along reversed `bvBitEq v v' k ∈ Γ`. -/
def LeChain.transferBvEqR_rev {W₁ W₂ W₄ N PStep : Nat} {Γ : List QForm}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {v' : BitVecQ W₄}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hv' : BitVecAtom v')
    (ch : LeChain Γ u v N PStep)
    (hV : ∀ k < Nat.max W₂ W₄, bvBitEq v v' k ∈ Γ) :
    LeChain Γ u v' N (PStep + 3500) where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base := fun Γ' Δ' hSub => (ch.base Γ' Δ' hSub).mono (polyCost_mono (by omega) _ _)
  step := fun k hk Γ' Δ' hSub => by
    let goal := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v' k) (ch.wire k))
    let qS := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire k))
    let dS := ch.step k hk Γ' (goal :: Δ') hSub
    let dEqV := g0StarB_bvBitEq_any hv hv' (qS :: Γ') (goal :: Δ')
      (fun j hj => List.mem_cons_of_mem _ (hSub _ (hV j hj))) k
    let dFin := g0StarBRuleR (k := 5)
      ![ch.wire (k + 1), bitAt u k, bitAt v k, ch.wire k, bitAt v' k]
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
        · exact isQFree_bitAt hu k
        · exact isQFree_bitAt hv k
        · exact (ch.wire_atom k (Nat.le_of_lt hk)).1
        · exact isQFree_bitAt hv' k)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 2) (.var 4)]
      (BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 4) (.var 3)))
      (bvBitEq v v' k :: qS :: Γ') Δ' (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu k)
        · exact Nat.le_of_eq (qSize_bitAt hv k)
        · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hv' k))
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩
    have hSzS : qSize qS ≤ 30 := by
      dsimp only [qS, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hSzG : qSize goal ≤ 30 := by
      dsimp only [goal, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv' k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hQFS : IsQFree qS = true := isQFree_qIff
      (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
      (isQFree_bvLeStepForm (isQFree_bitAt hu k) (isQFree_bitAt hv k)
        (ch.wire_atom k (Nat.le_of_lt hk)).1)
    exact ((g0StarBCutPolyGen 30 hQFS hSzS dS
      (g0StarBCutPolyGen 7 (isQFree_bvBitEq hv hv' k) (Nat.le_of_eq (qSize_bvBitEq hv hv' k)) dEqV
        (dFin.castHeadR rfl))).dropRPoly hSzG).mono
      (polyCost_mono (by omega) Γ' Δ')

/-- Lift a `GStarBounded 0` derivation to `GStarBounded 1` with identical size. -/
private def lift01 {Γ Δ : List QForm} {B : Nat} (d : GStarBounded 0 Γ Δ B) : GStarBounded 1 Γ Δ B :=
  ⟨gStarMonoRank (Nat.zero_le 1) d.proof, by rw [gStar_mono_rank]; exact d.size_le⟩

/-- `polyCost` extension bound returning `polyCost P₂ Γ Δ` directly. -/
private theorem polyCost_ext_le {P₁ P₂ K Q : Nat} (Γ Δ E₁ E₂ : List QForm)
    (hLen : E₁.length + E₂.length ≤ K) (hQ : qListSize E₁ + qListSize E₂ ≤ Q)
    (hPK : P₁ + K ≤ P₂) (hPQ : P₁ + Q ≤ P₂) :
    polyCost P₁ (E₁ ++ Γ) (E₂ ++ Δ) ≤ polyCost P₂ Γ Δ :=
  Nat.le_trans (polyCost_ext Γ Δ E₁ E₂ hLen hQ hPK hPQ)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Re-associate `B` into `0 + B` on a `GStarBounded` budget. -/
private def toZeroAdd' {r : Nat} {Γ Δ : List QForm} {B : Nat} (d : GStarBounded r Γ Δ B) :
    GStarBounded r Γ Δ (0 + B) :=
  d.mono (Nat.le_of_eq (Nat.zero_add B).symm)

/-- Simplify `0 + B` back to `B` on a `GStarBounded` budget. -/
private def ofZeroAdd' {r : Nat} {Γ Δ : List QForm} {B : Nat} (d : GStarBounded r Γ Δ (0 + B)) :
    GStarBounded r Γ Δ B :=
  d.mono (Nat.le_of_eq (Nat.zero_add B))

/-- Pure `Nat` upper bound on `(atomCircuitPoly (ctx := 2) (.var 0) (.var 1)).eval M'`. -/
private theorem atomCircuitPoly_vars_le (M' : Nat) :
    (atomCircuitPoly (ctx := 2) (.var 0) (.var 1)).eval M' ≤ 12 * M' + 20 := by
  change 12 * (M' + 1) ^ 1 ≤ 12 * M' + 20
  rw [Nat.pow_one]; omega

/-- Pure `Nat` helper for `g1StarB_mid_le_t_of_hi` inner body budget. -/
private theorem mid_le_t_inner_arith (W M' c1Sz c1Pack tCongr : Nat)
    (hW : W ≤ M') (hc1 : c1Pack + c1Sz ≤ 1200 * M' + 2000) :
    tCongr + ((W + 1) * (16000 + 2000 * W + 8000) + 16000 + 3000 * W + 10000 +
      ((W + 1) * (16000 + 16000 + 12500 + 7100) + 16000 + 16000 + 12500 + 7100 + 1502) + 1 + 5) +
      8 * W + 3 + 11 * c1Sz + 10 + c1Pack + 4 ≤
      tCongr + 3000 * ((M' + 1) * (M' + 1)) + 120000 * M' + 200000 := by
  have h1 : (W + 1) * (16000 + 2000 * W + 8000) ≤ (M' + 1) * (2000 * (M' + 1) + 24000) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h1e : (M' + 1) * (2000 * (M' + 1) + 24000) =
      2000 * ((M' + 1) * (M' + 1)) + 24000 * (M' + 1) := by
    rw [Nat.mul_add, Nat.mul_left_comm (M' + 1) 2000 (M' + 1), Nat.mul_comm (M' + 1) 24000]
  have h1' : (W + 1) * (16000 + 2000 * W + 8000) ≤
      2000 * ((M' + 1) * (M' + 1)) + 24000 * (M' + 1) := Nat.le_trans h1 (Nat.le_of_eq h1e)
  have h2 : (W + 1) * (16000 + 16000 + 12500 + 7100) ≤ 51600 * (M' + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 51600 (by omega)
  have h3 : 11 * c1Sz + c1Pack ≤ 11 * (1200 * M' + 2000) := by omega
  have h4 : 2000 * ((M' + 1) * (M' + 1)) ≤ 3000 * ((M' + 1) * (M' + 1)) :=
    Nat.mul_le_mul_right _ (by decide)
  omega

/-- Pure `Nat` helper for `g1StarB_mid_le_t_of_hi` outer `unpackSigmaL` budget. -/
private theorem mid_le_t_outer_arith (pProv pDual cSz cPack : Nat)
    (hc : cPack + cSz ≤ 2 * pDual) :
    pProv + 11 * cSz + 10 + cPack + 2 ≤ pProv + 40 * pDual + 100 := by
  omega

/-- Polynomial envelope for the inner body of `g1StarB_mid_le_t_of_hi`. -/
def midLeTOfHiBodyPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  (((termCongrPoly t).add ((PolyBound.const 3000).mul (PolyBound.id.mul PolyBound.id))).add
    ((PolyBound.const 120000).mul PolyBound.id)).add (PolyBound.const 200000)

/-- Pure `PolyBound` comparison helper for `g1StarB_mid_le_t_of_hi` (keeps `GStarBounded` out of `omega`). -/
private theorem mid_le_t_body_poly_le {ctx : Nat} (t : PV1Term false ctx)
    (W M' c1Sz c1Pack : Nat) (hW : W ≤ M') (hc1 : c1Pack + c1Sz ≤ 1200 * M' + 2000) :
    (termCongrPoly t).eval M' + ((W + 1) * (16000 + 2000 * W + 8000) + 16000 + 3000 * W + 10000 +
      ((W + 1) * (16000 + 16000 + 12500 + 7100) + 16000 + 16000 + 12500 + 7100 + 1502) + 1 + 5) +
      8 * W + 3 + 11 * c1Sz + 10 + c1Pack + 4 ≤
      (midLeTOfHiBodyPoly t).eval M' := by
  have ha1 := PolyBound.le_eval_add (termCongrPoly t)
    ((PolyBound.const 3000).mul (PolyBound.id.mul PolyBound.id)) M'
  have ha2 := PolyBound.le_eval_add
    ((termCongrPoly t).add ((PolyBound.const 3000).mul (PolyBound.id.mul PolyBound.id)))
    ((PolyBound.const 120000).mul PolyBound.id) M'
  have ha3 := PolyBound.le_eval_add
    (((termCongrPoly t).add ((PolyBound.const 3000).mul (PolyBound.id.mul PolyBound.id))).add
      ((PolyBound.const 120000).mul PolyBound.id)) (PolyBound.const 200000) M'
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_mul, PolyBound.eval_id] at ha1
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha2
  rw [PolyBound.eval_const] at ha3
  have hIn := mid_le_t_inner_arith W M' c1Sz c1Pack ((termCongrPoly t).eval M') hW hc1
  dsimp only [midLeTOfHiBodyPoly] at ha3 ⊢; omega

/-- Polynomial envelope for `g1StarB_mid_le_t_of_hi`. -/
def midLeTOfHiPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  ((proveLePoly (midLeTOfHiBodyPoly t) (.var 0) (t.rename Fin.succ)).add
    ((PolyBound.const 40).mul (atomDualPoly (.var 0) (t.rename Fin.succ)))).add (PolyBound.const 100)

/-- **Guard Transfer for Binary Doubling (`g1StarB_mid_le_t_of_hi`):**
Given `bvSuccBit (trunc q (W - (k + 1))) (trunc q₁ (W - (k + 1))) j ∈ Γ` for all
`j < W - (k + 1) + 1`, proves `(shiftVec (k + 1) q₁ ≤ t) :: Γ ⊢ (shiftVec k (consBit .top q) ≤ t) :: Δ`
in `G_1^*` with uniform polynomial budget `(midLeTOfHiPoly t).eval M'`. -/
def g1StarB_mid_le_t_of_hi {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M' : Nat} (hM' : maxBitBound m ≤ M') (t : PV1Term false ctx)
    {W k : Nat} (hW : W = termWidth m t) (hWLe : W ≤ M') (hkW : k + 1 ≤ W)
    (q q₁ : BitVecQ W) (hq : BitVecAtom q) (hq₁ : BitVecAtom q₁)
    {Γ Δ : List QForm}
    (hSucc : ∀ j < (W - (k + 1)) + 1,
      bvSuccBit (truncBitVec q (W - (k + 1))) (truncBitVec q₁ (W - (k + 1))) j ∈ Γ) :
    GStarBounded 1
      (translateLePol true (consBounds W m) (consBitVec (shiftVec (k + 1) q₁) env)
        (.var 0) (t.rename Fin.succ) :: Γ)
      (translateLePol true (consBounds W m) (consBitVec (shiftVec k (consBit .top q)) env)
        (.var 0) (t.rename Fin.succ) :: Δ)
      (polyCost ((midLeTOfHiPoly t).eval M')
        (translateLePol true (consBounds W m) (consBitVec (shiftVec (k + 1) q₁) env)
          (.var 0) (t.rename Fin.succ) :: Γ)
        (translateLePol true (consBounds W m) (consBitVec (shiftVec k (consBit .top q)) env)
          (.var 0) (t.rename Fin.succ) :: Δ)) := by
  let mid := shiftVec k (consBit .top q)
  let hi := shiftVec (k + 1) q₁
  have hmid : BitVecAtom mid := bitVecAtom_shiftVec k (bitVecAtom_consBit rfl rfl hq)
  have hhi : BitVecAtom hi := bitVecAtom_shiftVec (k + 1) hq₁
  let mW := consBounds W m
  let envMid := consBitVec mid env
  let envHi := consBitVec hi env
  have hAMid : ∀ i, BitVecAtom (envMid i) := bitVecAtom_consBitVec hmid hA
  have hAHi : ∀ i, BitVecAtom (envHi i) := bitVecAtom_consBitVec hhi hA
  have hMW : maxBitBound mW ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le W m) (Nat.max_le.mpr ⟨hWLe, hM'⟩)
  let cHi := (compileLeCircuit mW envHi (.var 0) (t.rename Fin.succ)).1
  let outHi := (compileLeCircuit mW envHi (.var 0) (t.rename Fin.succ)).2
  have hSpHi := compileLeCircuit_spec (fun _ => false) mW envHi
    (fun i => bitVecQFree_of_atom (hAHi i)) (.var 0) (t.rename Fin.succ)
  let midLe := translateLePol true mW envMid (.var 0) (t.rename Fin.succ)
  let bHi := freshBase cHi Γ (midLe :: Δ)
  let Γ1 := QForm.fvar (bHi + outHi) :: (circuitDefList cHi bHi ++ Γ)
  have hSub01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  have hDefHi1 : ∀ φ ∈ circuitDefList cHi bHi, φ ∈ Γ1 :=
    fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hOutHi1 : QForm.fvar (bHi + outHi) ∈ Γ1 := List.mem_cons_self
  let dBody1 := g1StarB_proveLeR_g1 envMid hAMid hMW (.var 0) (t.rename Fin.succ)
    (midLeTOfHiBodyPoly t) Γ1 Δ
    (fun bMid {Γ2 Δ'} hSub12 hDefMid => by
      let m2 : Fin 2 → Nat := fun _ => W
      let env2 : ∀ i : Fin 2, BitVecQ (m2 i) := ![mid, hi]
      have hA2 : ∀ i : Fin 2, BitVecAtom (env2 i) := fun i => by
        fin_cases i; exact hmid; exact hhi
      let c1 := (compileLeCircuit m2 env2 (.var 0) (.var 1)).1
      have hSp1 := compileLeCircuit_spec (fun _ => false) m2 env2
        (fun i => bitVecQFree_of_atom (hA2 i)) (.var 0) (.var 1)
      let outMid := (compileLeCircuit mW envMid (.var 0) (t.rename Fin.succ)).2
      let b1 := freshBase c1 Γ2 (.fvar (bMid + outMid) :: Δ')
      let Γ3 := circuitDefList c1 b1 ++ Γ2
      have hSub23 : ∀ a ∈ Γ2, a ∈ Γ3 := fun _ h => List.mem_append_right _ h
      have hDef1 : ∀ φ ∈ circuitDefList c1 b1, φ ∈ Γ3 := fun _ h => List.mem_append_left _ h
      have hWren : termWidth mW (t.rename Fin.succ) = W := by
        rw [termWidth_rename]; exact hW.symm
      have hNW : Nat.max (termWidth mW (.var 0)) (termWidth mW (t.rename Fin.succ)) ≤ W := by
        change Nat.max W (termWidth mW (t.rename Fin.succ)) ≤ W
        rw [hWren]; exact Nat.max_le.mpr ⟨Nat.le_refl W, Nat.le_refl W⟩
      have hN1 : Nat.max (termWidth m2 (.var 0)) (termWidth m2 (.var 1)) ≤ W :=
        Nat.max_le.mpr ⟨Nat.le_refl W, Nat.le_refl W⟩
      let r1Hi := compileTerm QCircuit.empty mW envHi (.var 0)
      let r2Hi := compileTerm r1Hi.circuit mW envHi (t.rename Fin.succ)
      let rLeHi := addBvLeFlex r2Hi.circuit r1Hi.wires r2Hi.wires
        (fun j => Nat.lt_of_lt_of_le (r1Hi.lt j) (r1Hi.circuit.size_le_of_extends r2Hi.ext)) r2Hi.lt
      have e2Hi : r2Hi.circuit.Extends cHi := r2Hi.circuit.extends_of_logicExtends rLeHi.ext
      have e1Hi : r1Hi.circuit.Extends cHi := r1Hi.circuit.extends_trans r2Hi.ext e2Hi
      let r1Mid := compileTerm QCircuit.empty mW envMid (.var 0)
      let r2Mid := compileTerm r1Mid.circuit mW envMid (t.rename Fin.succ)
      let rLeMid := addBvLeFlex r2Mid.circuit r1Mid.wires r2Mid.wires
        (fun j => Nat.lt_of_lt_of_le (r1Mid.lt j) (r1Mid.circuit.size_le_of_extends r2Mid.ext)) r2Mid.lt
      have e2Mid : r2Mid.circuit.Extends (compileLeCircuit mW envMid (.var 0) (t.rename Fin.succ)).1 :=
        r2Mid.circuit.extends_of_logicExtends rLeMid.ext
      have e1Mid : r1Mid.circuit.Extends (compileLeCircuit mW envMid (.var 0) (t.rename Fin.succ)).1 :=
        r1Mid.circuit.extends_trans r2Mid.ext e2Mid
      let r1C1 := compileTerm QCircuit.empty m2 env2 (.var 0)
      let r2C1 := compileTerm r1C1.circuit m2 env2 (.var 1)
      let rLeC1 := addBvLeFlex r2C1.circuit r1C1.wires r2C1.wires
        (fun j => Nat.lt_of_lt_of_le (r1C1.lt j) (r1C1.circuit.size_le_of_extends r2C1.ext)) r2C1.lt
      have e2C1 : r2C1.circuit.Extends c1 := r2C1.circuit.extends_of_logicExtends rLeC1.ext
      have e1C1 : r1C1.circuit.Extends c1 := r1C1.circuit.extends_trans r2C1.ext e2C1
      let tHi := circuitBitVec bHi r2Hi.wires
      let tMid := circuitBitVec bMid r2Mid.wires
      have htHi : BitVecAtom tHi := bitVecAtom_circuitBitVec bHi _
      have htMid : BitVecAtom tMid := bitVecAtom_circuitBitVec bMid _
      let Γ4 := bvEqList tHi tMid ++ Γ3
      have hSub34 : ∀ a ∈ Γ3, a ∈ Γ4 := fun _ h => List.mem_append_right _ h
      have hDefHi4 : ∀ φ ∈ circuitDefList cHi bHi, φ ∈ Γ4 :=
        fun _ h => hSub34 _ (hSub23 _ (hSub12 _ (hDefHi1 _ h)))
      have hDefMid4 : ∀ φ ∈ circuitDefList (compileLeCircuit mW envMid (.var 0) (t.rename Fin.succ)).1 bMid,
          φ ∈ Γ4 := fun _ h => hSub34 _ (hSub23 _ (hDefMid _ h))
      have hDef14 : ∀ φ ∈ circuitDefList c1 b1, φ ∈ Γ4 := fun _ h => hSub34 _ (hDef1 _ h)
      let ch1 := (((leChain_compileLe m2 env2 (.var 0) (.var 1) W hN1 b1 Γ4 hDef14).transferBvEqL_rev
        (bitVecAtom_circuitBitVec b1 r1C1.wires) (bitVecAtom_circuitBitVec b1 r2C1.wires) hmid
        (mem_bvBitEq_addInputVec mid e1C1 hDef14)).transferBvEqR_rev
        hmid (bitVecAtom_circuitBitVec b1 r2C1.wires) hhi
        (mem_bvBitEq_addInputVec hi e2C1 hDef14)).monoP (by decide : 9000 + 3500 + 3500 ≤ 16000)
      let ch2 := (((leChain_compileLe mW envHi (.var 0) (t.rename Fin.succ) W hNW bHi Γ4 hDefHi4).transferBvEqL_rev
        (bitVecAtom_circuitBitVec bHi r1Hi.wires) htHi hhi
        (mem_bvBitEq_addInputVec hi e1Hi hDefHi4)).transferBvEqR_rev
        hhi htHi htMid
        (fun j hj => List.mem_append_left _ (mem_accumList_of_lt _ hj))).monoP
        (by decide : 9000 + 3500 + 3500 ≤ 16000)
      let ch3 := ((leChain_compileLe mW envMid (.var 0) (t.rename Fin.succ) W hNW bMid Γ4 hDefMid4).transferBvEqL_rev
        (bitVecAtom_circuitBitVec bMid r1Mid.wires) htMid hmid
        (mem_bvBitEq_addInputVec mid e1Mid hDefMid4)).monoP (by decide : 9000 + 3500 ≤ 12500)
      have hTop2 : ch2.wire W = .fvar (bHi + outHi) :=
        leChain_compileLe_wire_top mW envHi (.var 0) (t.rename Fin.succ) W hNW bHi Γ4 hDefHi4
      have hTop3 : ch3.wire W = .fvar (bMid + outMid) :=
        leChain_compileLe_wire_top mW envMid (.var 0) (t.rename Fin.succ) W hNW bMid Γ4 hDefMid4
      let dMidHi := g0StarB_mid_le_hi hkW (Nat.le_refl W) hq hq₁ (Δ := ch3.wire W :: Δ') ch1
        (fun j hj => hSub34 _ (hSub23 _ (hSub12 _ (hSub01 _ (hSucc j hj)))))
      let dTr := g0StarB_leTrans hmid hhi htMid (Δ := ch3.wire W :: Δ') ch1 ch2 ch3
      let dTrL : GStarBounded 0 (ch1.wire W :: Γ4)
          (.imp (.and (ch1.wire W) (ch2.wire W)) (ch3.wire W) :: ch3.wire W :: Δ')
          (polyCost ((W + 1) * (16000 + 16000 + 12500 + 7100) +
            16000 + 16000 + 12500 + 7100 + 2) (ch1.wire W :: Γ4) (ch3.wire W :: Δ')) :=
        ⟨.weakenL (ch1.wire W) dTr.proof, by
          change seqSize (ch1.wire W :: Γ4) _ + gStarSize dTr.proof ≤ _
          have hS : seqSize (ch1.wire W :: Γ4)
              (.imp (.and (ch1.wire W) (ch2.wire W)) (ch3.wire W) :: ch3.wire W :: Δ') ≤
              seqSize (ch1.wire W :: Γ4) (ch3.wire W :: Δ') + 5 := by
            have h1 := (ch1.wire_atom W (Nat.le_refl W)).2
            have h2 := (ch2.wire_atom W (Nat.le_refl W)).2
            have h3 := (ch3.wire_atom W (Nat.le_refl W)).2
            simp only [seqSize, qListSize, qSize, h1, h2, h3]; omega
          have hP := Nat.le_trans dTr.size_le (polyCost_mono_consL _ Γ4 (ch3.wire W :: Δ') (ch1.wire W))
          have hP2 : polyCost ((W + 1) * (16000 + 16000 + 12500 + 7100) +
              16000 + 16000 + 12500 + 7100) (ch1.wire W :: Γ4) (ch3.wire W :: Δ') +
              polyCost 2 (ch1.wire W :: Γ4) (ch3.wire W :: Δ') ≤
              polyCost ((W + 1) * (16000 + 16000 + 12500 + 7100) +
                16000 + 16000 + 12500 + 7100 + 2) (ch1.wire W :: Γ4) (ch3.wire W :: Δ') :=
            polyCost_add_self _ _
          have hS2 : seqSize (ch1.wire W :: Γ4) (ch3.wire W :: Δ') + 5 ≤
              polyCost 2 (ch1.wire W :: Γ4) (ch3.wire W :: Δ') := by
            dsimp only [polyCost]
            have hq : 1 ≤ ((ch1.wire W :: Γ4).length + (ch3.wire W :: Δ').length + 2 + 20) ^ 2 :=
              one_le_sq_add20 _
            have hmul := Nat.mul_le_mul_left 2 hq
            have h2 : seqSize (ch1.wire W :: Γ4) (ch3.wire W :: Δ') + 5 ≤
                seqSize (ch1.wire W :: Γ4) (ch3.wire W :: Δ') + 2 + 20 := by omega
            exact Nat.le_trans h2 (Nat.le_mul_of_pos_left _ (by omega))
          exact Nat.le_trans (Nat.add_le_add hS hP)
            (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _))
              (Nat.le_trans (Nat.add_le_add_left hS2 _) hP2))⟩
      let dMp := (g0StarB_mp_and_local (ch1.wire W) (ch2.wire W) (ch3.wire W)
        (ch1.wire_atom W (Nat.le_refl W)).1 (ch1.wire_atom W (Nat.le_refl W)).2
        (ch2.wire_atom W (Nat.le_refl W)).1 (ch2.wire_atom W (Nat.le_refl W)).2
        (ch3.wire_atom W (Nat.le_refl W)).1 (ch3.wire_atom W (Nat.le_refl W)).2
        List.mem_cons_self
        (List.mem_cons_of_mem _ (by rw [hTop2]; exact hSub34 _ (hSub23 _ (hSub12 _ hOutHi1))))
        dTrL).mono (polyCost_mono_consR _ (ch1.wire W :: Γ4) Δ' (ch3.wire W))
      let dCut1 := toZeroAdd' ((g0StarBCutPolyGen 1 (ch1.wire_atom W (Nat.le_refl W)).1
        (Nat.le_of_eq (ch1.wire_atom W (Nat.le_refl W)).2) dMidHi dMp).castHeadR hTop3)
      let r2HiRaw := compileTerm r1Hi.circuit m env t
      let r2MidRaw := compileTerm r1Mid.circuit m env t
      have hSpRenHi := compileTerm_rename Fin.succ mW envHi t r1Hi.circuit
      have hSpRenMid := compileTerm_rename Fin.succ mW envMid t r1Mid.circuit
      have e2HiRaw : r2HiRaw.circuit.Extends cHi := hSpRenHi.1 ▸ e2Hi
      have e2MidRaw : r2MidRaw.circuit.Extends (compileLeCircuit mW envMid (.var 0) (t.rename Fin.succ)).1 :=
        hSpRenMid.1 ▸ e2Mid
      have hEqList : bvEqList tHi tMid =
          bvEqList (circuitBitVec bHi r2HiRaw.wires) (circuitBitVec bMid r2MidRaw.wires) :=
        bvEqList_congr_bitAt (by rw [hWren, hW])
          (fun j => bitAt_compileTerm_rename_succ hi env t r1Hi.circuit bHi j)
          (fun j => bitAt_compileTerm_rename_succ mid env t r1Mid.circuit bMid j)
      let dSeq := ofZeroAdd' (g0StarB_seq_bvEq htHi htMid
        (fun B dB => by
          rw [hEqList] at dB
          exact g0StarB_compileTerm_sameEnv_congr t env hA M' hM' e2HiRaw e2MidRaw B
            (fun φ hφ => hSub23 _ (hSub12 _ (hDefHi1 φ hφ)))
            (fun φ hφ => hSub23 _ (hDefMid φ hφ)) dB) dCut1)
      have hMaxW : Nat.max (termWidth mW (t.rename Fin.succ)) (termWidth mW (t.rename Fin.succ)) = W := by
        rw [hWren]; exact Nat.max_self W
      let PSeq := (termCongrPoly t).eval M' +
        ((W + 1) * (16000 + 2000 * W + 8000) + 16000 + 3000 * W + 10000 +
          ((W + 1) * (16000 + 16000 + 12500 + 7100) + 16000 + 16000 + 12500 + 7100 + 1502) +
          1 + 5) + 8 * W + 3
      let dDrop3 : GStarBounded 0 Γ3 (.fvar (bMid + outMid) :: Δ') (polyCost PSeq Γ3 Δ') :=
        (dSeq.dropRPoly (R := .fvar (bMid + outMid)) (Rsz := 1) (Nat.le_refl 1)).mono
          (polyCost_mono (by dsimp only [PSeq]; rw [hMaxW]) Γ3 Δ')
      let dElim := g1StarB_elimCircuitDef_auto c1 Γ2 (.fvar (bMid + outMid) :: Δ')
        (polyCost PSeq Γ3 (.fvar (bMid + outMid) :: Δ')) hSp1.2.2.1
        ((lift01 dDrop3).mono (polyCost_mono_consR PSeq Γ3 Δ' (.fvar (bMid + outMid))))
      have hMl1 : c1.maxLeafSize ≤ 1 := by
        have hAt := envMaxQSize_of_atom m2 env2 hA2
        exact Nat.le_trans hSp1.2.2.2.2.1 hAt
      have hC1Sz : c1.size ≤ 12 * M' + 20 := by
        have h1 := hSp1.2.1
        have hM2 : maxBitBound m2 ≤ M' :=
          Nat.max_le.mpr ⟨hWLe, Nat.max_le.mpr ⟨hWLe, Nat.zero_le M'⟩⟩
        have h2 := Nat.le_trans h1 (PolyBound.eval_mono (atomCircuitPoly (ctx := 2) (.var 0) (.var 1)) hM2)
        exact Nat.le_trans h2 (atomCircuitPoly_vars_le M')
      have hC1Pack : circuitPackBudget c1 + c1.size ≤ 1200 * M' + 2000 := by
        dsimp only [circuitPackBudget]
        have h1 : (c1.size + 1) * (12 * c1.maxLeafSize + 80) ≤ (12 * M' + 21) * 92 :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      refine dElim.mono ?_
      have hDef1Sz : qListSize (circuitDefList c1 b1) ≤ 11 * c1.size := by
        have hDef := qListSize_circuitDefListAux_le b1 c1.gatesRev
        have hMl : c1.gatesRev.length * (2 * c1.maxLeafSize + 9) ≤ c1.gatesRev.length * 11 :=
          Nat.mul_le_mul_left _ (by omega)
        dsimp only [circuitDefList, QCircuit.size] at hDef hMl ⊢
        rw [Nat.mul_comm 11]; exact Nat.le_trans hDef hMl
      have hP3 := polyCost_ext_le
        (P₁ := PSeq) (P₂ := PSeq + 11 * c1.size + 10)
        (K := c1.size) (Q := 11 * c1.size) Γ2 (.fvar (bMid + outMid) :: Δ')
        (circuitDefList c1 b1) []
        (by
          dsimp only [circuitDefList, QCircuit.size]
          rw [circuitDefListAux_length]; simp only [List.length_nil]; omega)
        (by simp only [qListSize]; omega)
        (by omega) (by omega)
      simp only [List.nil_append] at hP3
      have hAdd := polyCost_add_self
        (P₁ := PSeq + 11 * c1.size + 10) (P₂ := circuitPackBudget c1)
        Γ2 (.fvar (bMid + outMid) :: Δ')
      have hBodyLe := mid_le_t_body_poly_le t W M' c1.size (circuitPackBudget c1) hWLe hC1Pack
      have hDrLe : PSeq + 11 * c1.size + 10 + circuitPackBudget c1 + 1 ≤
          (midLeTOfHiBodyPoly t).eval M' :=
        Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _) hBodyLe
      have hDr := polyCost_ext_le
        (P₁ := PSeq + 11 * c1.size + 10 + circuitPackBudget c1)
        (P₂ := (midLeTOfHiBodyPoly t).eval M') (K := 1) (Q := 1) Γ2 Δ' [] [.fvar (bMid + outMid)]
        (by simp) (by simp [qListSize, qSize]) hDrLe hDrLe
      simp only [List.nil_append, List.cons_append] at hDr
      exact Nat.le_trans (Nat.add_le_add_right hP3 _) (Nat.le_trans hAdd hDr))
  let PProv := (proveLePoly (midLeTOfHiBodyPoly t) (.var 0) (t.rename Fin.succ)).eval M'
  let dUnp := g1StarB_unpackSigmaL_auto cHi outHi Γ (midLe :: Δ)
    (polyCost PProv Γ1 Δ) hSpHi.1 hSpHi.2.2.1 dBody1
  have hMlHi : cHi.maxLeafSize ≤ 1 := Nat.le_trans hSpHi.2.2.2.2.1 (envMaxQSize_of_atom mW envHi hAHi)
  have hPackHi : circuitPackBudget cHi + cHi.size ≤ 2 * (atomDualPoly (.var 0) (t.rename Fin.succ)).eval M' :=
    circuitPack_plus_size_le cHi (atomCircuitPoly (.var 0) (t.rename Fin.succ)) M'
      (Nat.le_trans hSpHi.2.1 (PolyBound.eval_mono _ hMW)) hMlHi
  refine dUnp.mono ?_
  have hDefHiSz : qListSize (circuitDefList cHi bHi) ≤ 11 * cHi.size := by
    have hDef := qListSize_circuitDefListAux_le bHi cHi.gatesRev
    have hMl : cHi.gatesRev.length * (2 * cHi.maxLeafSize + 9) ≤ cHi.gatesRev.length * 11 :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [circuitDefList, QCircuit.size] at hDef hMl ⊢
    rw [Nat.mul_comm 11]; exact Nat.le_trans hDef hMl
  have hP1 := polyCost_ext_le
    (P₁ := PProv) (P₂ := PProv + 11 * cHi.size + 10)
    (K := cHi.size + 1) (Q := 11 * cHi.size + 1) Γ (midLe :: Δ)
    (.fvar (bHi + outHi) :: circuitDefList cHi bHi) []
    (by
      dsimp only [circuitDefList, QCircuit.size]
      simp only [List.length_cons, List.length_nil, circuitDefListAux_length]; omega)
    (by simp only [qListSize, qSize]; omega)
    (by omega) (by omega)
  have hP1' : polyCost PProv Γ1 Δ ≤ polyCost (PProv + 11 * cHi.size + 10) Γ (midLe :: Δ) := by
    simp only [List.cons_append, List.nil_append] at hP1
    exact Nat.le_trans (polyCost_mono_consR PProv Γ1 Δ midLe) hP1
  have hAdd := polyCost_add_self (P₁ := PProv + 11 * cHi.size + 10) (P₂ := circuitPackBudget cHi)
    Γ (midLe :: Δ)
  have hOut : PProv + 11 * cHi.size + 10 + circuitPackBudget cHi ≤ (midLeTOfHiPoly t).eval M' := by
    have ha1 := PolyBound.le_eval_add
      (proveLePoly (midLeTOfHiBodyPoly t) (.var 0) (t.rename Fin.succ))
      ((PolyBound.const 40).mul (atomDualPoly (.var 0) (t.rename Fin.succ))) M'
    have ha2 := PolyBound.le_eval_add
      ((proveLePoly (midLeTOfHiBodyPoly t) (.var 0) (t.rename Fin.succ)).add
        ((PolyBound.const 40).mul (atomDualPoly (.var 0) (t.rename Fin.succ))))
      (PolyBound.const 100) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
    rw [PolyBound.eval_const] at ha2
    have hM := mid_le_t_outer_arith PProv
      ((atomDualPoly (.var 0) (t.rename Fin.succ)).eval M') cHi.size (circuitPackBudget cHi) hPackHi
    dsimp only [midLeTOfHiPoly, PProv] at ha2 hM ⊢; omega
  exact Nat.le_trans (Nat.add_le_add_right hP1' _)
    (Nat.le_trans hAdd (Nat.le_trans (polyCost_mono hOut Γ (midLe :: Δ))
      (polyCost_mono_consL _ Γ (midLe :: Δ) _)))

/-- Polynomial envelope for the inner body of `g1StarB_hiPref_le_t`. -/
def hiPrefLeTBodyPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  ((termCongrPoly t).add ((PolyBound.const 20000).mul PolyBound.id)).add (PolyBound.const 40000)

/-- Polynomial envelope for `g1StarB_hiPref_le_t`. -/
def hiPrefLeTPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  proveLePoly (hiPrefLeTBodyPoly t) (.var 0) (t.rename Fin.succ)

/-- **Prefix-Walk Guard Lemma (`g1StarB_hiPref_le_t`):**
For `rT := compileTerm QCircuit.empty m env t`, `tV := circuitBitVec bT rT.wires`, and `k < W`,
given `tV ⟨k, hkW⟩ ∈ Γ` and `circuitDefList rT.circuit bT ⊆ Γ`, proves
`translateLePol true (consBounds W m) (consBitVec hiPref env) (.var 0) (t.rename Fin.succ)` in `G_1^*`. -/
def g1StarB_hiPref_le_t {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M' : Nat} (hM' : maxBitBound m ≤ M') (t : PV1Term false ctx)
    (bT : Nat) {k : Nat} (hkW : k < termWidth m t) (hWLe : termWidth m t ≤ M')
    {Γ Δ : List QForm}
    (hDefT : ∀ φ ∈ circuitDefList (compileTerm QCircuit.empty m env t).circuit bT, φ ∈ Γ)
    (hBit : circuitBitVec bT (compileTerm QCircuit.empty m env t).wires ⟨k, hkW⟩ ∈ Γ) :
    GStarBounded 1 Γ
      (translateLePol true (consBounds (termWidth m t) m)
        (consBitVec (shiftVec k (consBit .top (shiftDown (k + 1)
          (circuitBitVec bT (compileTerm QCircuit.empty m env t).wires)))) env)
        (.var 0) (t.rename Fin.succ) :: Δ)
      (polyCost ((hiPrefLeTPoly t).eval M') Γ Δ) := by
  let W := termWidth m t
  let rT := compileTerm QCircuit.empty m env t
  let tV := circuitBitVec bT rT.wires
  have htV : BitVecAtom tV := bitVecAtom_circuitBitVec bT _
  let hiPref := shiftVec k (consBit .top (shiftDown (k + 1) tV))
  have hHiP : BitVecAtom hiPref :=
    bitVecAtom_shiftVec k (bitVecAtom_consBit rfl rfl (bitVecAtom_shiftDown (k + 1) htV))
  let mW := consBounds W m
  let envP := consBitVec hiPref env
  have hAP : ∀ i, BitVecAtom (envP i) := bitVecAtom_consBitVec hHiP hA
  have hMW : maxBitBound mW ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le W m) (Nat.max_le.mpr ⟨hWLe, hM'⟩)
  exact g1StarB_proveLeR envP hAP hMW (.var 0) (t.rename Fin.succ) (hiPrefLeTBodyPoly t) Γ Δ
    (fun bP {Γ' Δ'} hSub hDefP => by
      have hWren : termWidth mW (t.rename Fin.succ) = W := termWidth_rename Fin.succ mW t
      have hNW : Nat.max (termWidth mW (.var 0)) (termWidth mW (t.rename Fin.succ)) ≤ W := by
        change Nat.max W (termWidth mW (t.rename Fin.succ)) ≤ W
        rw [hWren]; exact Nat.max_le.mpr ⟨Nat.le_refl W, Nat.le_refl W⟩
      let r1P := compileTerm QCircuit.empty mW envP (.var 0)
      let r2P := compileTerm r1P.circuit mW envP (t.rename Fin.succ)
      let rLeP := addBvLeFlex r2P.circuit r1P.wires r2P.wires
        (fun j => Nat.lt_of_lt_of_le (r1P.lt j) (r1P.circuit.size_le_of_extends r2P.ext)) r2P.lt
      have e2P : r2P.circuit.Extends (compileLeCircuit mW envP (.var 0) (t.rename Fin.succ)).1 :=
        r2P.circuit.extends_of_logicExtends rLeP.ext
      have e1P : r1P.circuit.Extends (compileLeCircuit mW envP (.var 0) (t.rename Fin.succ)).1 :=
        r1P.circuit.extends_trans r2P.ext e2P
      let tP := circuitBitVec bP r2P.wires
      have htP : BitVecAtom tP := bitVecAtom_circuitBitVec bP _
      let Γ2 := bvEqList tP tV ++ Γ'
      have hSub12 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ h
      have hDefP2 : ∀ φ ∈ circuitDefList (compileLeCircuit mW envP (.var 0) (t.rename Fin.succ)).1 bP,
          φ ∈ Γ2 := fun _ h => hSub12 _ (hDefP _ h)
      let ch := ((leChain_compileLe mW envP (.var 0) (t.rename Fin.succ) W hNW bP Γ2 hDefP2).transferBvEqL_rev
        (bitVecAtom_circuitBitVec bP r1P.wires) htP hHiP
        (mem_bvBitEq_addInputVec hiPref e1P hDefP2)).transferBvEqR_rev
        hHiP htP htV
        (fun j hj => List.mem_append_left _ (mem_accumList_of_lt _ hj))
      have hTop : ch.wire W = .fvar (bP + (compileLeCircuit mW envP (.var 0) (t.rename Fin.succ)).2) :=
        leChain_compileLe_wire_top mW envP (.var 0) (t.rename Fin.succ) W hNW bP Γ2 hDefP2
      let dLe := (toZeroAdd' ((g0StarB_le_hiPref_tV hkW (Nat.le_refl W) htV (Δ := Δ') ch
        (hSub12 _ (hSub _ hBit))).castHeadR hTop)).mono
        (Nat.add_le_add_left
          (polyCost_mono_consR _ Γ2 Δ'
            (.fvar (bP + (compileLeCircuit mW envP (.var 0) (t.rename Fin.succ)).2))) 0)
      let r2PRaw := compileTerm r1P.circuit m env t
      have hSpRen := compileTerm_rename Fin.succ mW envP t r1P.circuit
      have e2PRaw : r2PRaw.circuit.Extends (compileLeCircuit mW envP (.var 0) (t.rename Fin.succ)).1 :=
        hSpRen.1 ▸ e2P
      have hEqList : bvEqList tP tV =
          bvEqList (circuitBitVec bP r2PRaw.wires) tV :=
        bvEqList_congr_bitAt (by rw [hWren])
          (fun j => bitAt_compileTerm_rename_succ hiPref env t r1P.circuit bP j)
          (fun _ => rfl)
      let dSeq := (ofZeroAdd' (g0StarB_seq_bvEq htP htV
        (fun B dB => by
          rw [hEqList] at dB
          exact g0StarB_compileTerm_sameEnv_congr t env hA M' hM' e2PRaw ⟨[], rfl⟩ B
            hDefP (fun φ hφ => hSub _ (hDefT φ hφ)) dB) dLe)).dropRPoly (Nat.le_refl 1)
      refine dSeq.mono (polyCost_mono ?_ Γ' Δ')
      have ha1 := PolyBound.le_eval_add (termCongrPoly t) ((PolyBound.const 20000).mul PolyBound.id) M'
      have ha2 := PolyBound.le_eval_add
        ((termCongrPoly t).add ((PolyBound.const 20000).mul PolyBound.id)) (PolyBound.const 40000) M'
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha1
      rw [PolyBound.eval_const] at ha2
      have hMul : (W + 1) * (16000 + 3500) ≤ 19500 * (M' + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 19500 (by omega)
      have hMaxW : Nat.max (termWidth mW (t.rename Fin.succ)) W = W := by
        rw [hWren]; exact Nat.max_self W
      rw [hMaxW]
      dsimp only [hiPrefLeTBodyPoly] at ha1 ha2 ⊢; omega)

/-- Substituting the identity substitution `PV1Term.var` into any `PV1Term` leaves it unchanged. -/
theorem pv1Term_subst_id {ctx : Nat} : ∀ (t : PV1Term false ctx), t.subst PV1Term.var = t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst]
      congr 1; funext j; exact pv1Term_subst_id (args j)

/-- Substituting `PV1Term.var` into any `BussForm` leaves it unchanged. -/
theorem bussForm_subst_id : ∀ {ctx : Nat} (φ : BussForm ctx), φ.subst PV1Term.var = φ
  | _, .bot | _, .top => rfl
  | _, .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_subst_id t₁) (pv1Term_subst_id t₂)
  | _, .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_subst_id t₁) (pv1Term_subst_id t₂)
  | _, .neg φ => congrArg BussForm.neg (bussForm_subst_id φ)
  | _, .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_id φ) (bussForm_subst_id ψ)
  | _, .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_id φ) (bussForm_subst_id ψ)
  | _, .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_id φ) (bussForm_subst_id ψ)
  | ctx, .exSharp t φ => by
      have hL : liftSubst (PV1Term.var (b := false) (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ _ => rfl
      simp only [BussForm.subst, pv1Term_subst_id, hL, bussForm_subst_id]
  | ctx, .allSharp t φ => by
      have hL : liftSubst (PV1Term.var (b := false) (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ _ => rfl
      simp only [BussForm.subst, pv1Term_subst_id, hL, bussForm_subst_id]
  | ctx, .exB t φ => by
      have hL : liftSubst (PV1Term.var (b := false) (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ _ => rfl
      simp only [BussForm.subst, pv1Term_subst_id, hL, bussForm_subst_id]
  | ctx, .allB t φ => by
      have hL : liftSubst (PV1Term.var (b := false) (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ _ => rfl
      simp only [BussForm.subst, pv1Term_subst_id, hL, bussForm_subst_id]

/-- Pure `Nat` helper for single-bit transitivity cut in `g1StarB_consBitVec_bvEq_equiv`. -/
private theorem consBitVec_cut_arith (PBit : Nat) :
    PBit + 7 + 2 + (400 * 1 + 1000) + 7 + 5 + 7 + 2 ≤ PBit + 1500 := by omega

/-- Pure `Nat` helper for accumulated oracle budget in `g1StarB_consBitVec_bvEq_equiv`. -/
private theorem consBitVec_oracle_arith (PBit W M' : Nat) (hW : W ≤ M') :
    W * (PBit + 1500 + 7 + 2) + (PBit + 1500) + 1 ≤
      (PBit + 1600 + 1) * (M' + 1) + (PBit + 1600 + 1) := by
  have hm : W * (PBit + 1500 + 7 + 2) ≤ (M' + 1) * (PBit + 1600 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_comm (M' + 1)] at hm
  rw [Nat.add_assoc]
  exact Nat.add_le_add hm (by omega)

/-- Polynomial envelope for `g1StarB_consBitVec_bvEq_equiv`. -/
def consBitVecEquivPoly {ctx : Nat} (φ : BussForm (ctx + 1)) (PBit : Nat) : PolyBound :=
  let p0 := ((PolyBound.const (PBit + 1600)).mul PolyBound.id).add (PolyBound.const (PBit + 1600))
  let pO := (p0.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  substEquivPoly (substZeroInPlace (.var 0)) pO φ

/-- **Bit-Vector Congruence in `consBitVec` (`g1StarB_consBitVec_bvEq_equiv`):**
Given two atomic `W`-bit vectors `u₁, u₂` and a uniform `G_0^*` proof of `bvBitEq u₂ u₁ j`
for every `j < W` from `Γ`, derives `Φ(u₁) :: Γ ⊢ Φ(u₂) :: Δ` and `Φ(u₂) :: Γ ⊢ Φ(u₁) :: Δ` in `G_1^*`. -/
def g1StarB_consBitVec_bvEq_equiv {ctx W : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M' : Nat} (hM' : maxBitBound m ≤ M') (hWLe : W ≤ M')
    (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    (u₁ u₂ : BitVecQ W) (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂)
    {Γ Δ : List QForm} (PBit : Nat)
    (hBits : ∀ (j : Nat), j < W → ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (bvBitEq u₂ u₁ j :: Δ') (polyCost PBit Γ' (bvBitEq u₂ u₁ j :: Δ'))) :
    GStarBounded 1
      (translateBussFormPol true (consBounds W m) (consBitVec u₂ env) φ :: Γ)
      (translateBussFormPol true (consBounds W m) (consBitVec u₁ env) φ :: Δ)
      (polyCost ((consBitVecEquivPoly φ PBit).eval M')
        (translateBussFormPol true (consBounds W m) (consBitVec u₂ env) φ :: Γ)
        (translateBussFormPol true (consBounds W m) (consBitVec u₁ env) φ :: Δ)) ×
    GStarBounded 1
      (translateBussFormPol true (consBounds W m) (consBitVec u₁ env) φ :: Γ)
      (translateBussFormPol true (consBounds W m) (consBitVec u₂ env) φ :: Δ)
      (polyCost ((consBitVecEquivPoly φ PBit).eval M')
        (translateBussFormPol true (consBounds W m) (consBitVec u₁ env) φ :: Γ)
        (translateBussFormPol true (consBounds W m) (consBitVec u₂ env) φ :: Δ)) := by
  have hMW : maxBitBound (consBounds W m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le W m) (Nat.max_le.mpr ⟨hWLe, hM'⟩)
  let p0 := ((PolyBound.const (PBit + 1600)).mul PolyBound.id).add (PolyBound.const (PBit + 1600))
  let pO := (p0.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let o : SubstOracle (substZeroInPlace (.var 0)) pO
      (consBounds W m) (consBitVec u₁ env) (consBounds W m) (consBitVec u₂ env) M' Γ :=
    SubstOracle.ofZeroInPlace hA hM' (p₀ := p0) (u := .var 0) (v₁ := u₁) (v₂ := u₂)
      (fun {c' cTot b'} ex' {Γ'' Δ''} B'' hSub hDef dB => by
        let rIn := addInputVec c' u₂
        let wIn := circuitBitVec b' rIn.wires
        have hwIn : BitVecAtom wIn := bitVecAtom_circuitBitVec b' _
        have hMemIn := mem_bvBitEq_addInputVec u₂ ex' hDef
        have hMaxW : Nat.max W W = W := Nat.max_self W
        let dAcc := g0StarBAccumCuts (Γ := Γ'') (Δ := Δ'')
          (bvBitEq wIn u₁) (isQFree_bvBitEq hwIn hu₁) (PBit + 1500) 7 B'' (Nat.max W W)
          (fun j _ => Nat.le_of_eq (qSize_bvBitEq hwIn hu₁ j))
          (fun j hj => by
            have hjW : j < W := hMaxW ▸ hj
            let Γj := accumList (bvBitEq wIn u₁) j ++ Γ''
            have hInJ : bvBitEq wIn u₂ j ∈ Γj := List.mem_append_right _ (hMemIn j hj)
            let dB21 := (hBits j hjW (Γ' := Γj) (Δ' := bvBitEq wIn u₁ j :: Δ'')
              (fun _ h => List.mem_append_right _ (hSub _ h))).dropRPoly (Rsz := 7)
              (Nat.le_of_eq (qSize_bvBitEq hu₂ hu₁ j))
            let dTrans := g0StarBRuleR (k := 3) ![bitAt wIn j, bitAt u₂ j, bitAt u₁ j]
              (fun r => by
                fin_cases r
                · exact isQFree_bitAt hwIn j
                · exact isQFree_bitAt hu₂ j
                · exact isQFree_bitAt hu₁ j)
              [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) (.var 2)]
              (BoolForm.iff (.var 0) (.var 2))
              (bvBitEq u₂ u₁ j :: Γj) Δ'' (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact List.mem_cons_of_mem _ hInJ
                · exact List.mem_cons_self)
              1 (Nat.le_refl 1)
              (fun r => by
                fin_cases r
                · exact Nat.le_of_eq (qSize_bitAt hwIn j)
                · exact Nat.le_of_eq (qSize_bitAt hu₂ j)
                · exact Nat.le_of_eq (qSize_bitAt hu₁ j))
              (by decide) (by decide)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl <;> decide), by decide⟩
            have hGoalEq : (BoolForm.iff (.var 0) (.var 2)).inst ![bitAt wIn j, bitAt u₂ j, bitAt u₁ j] =
                bvBitEq wIn u₁ j := by
              simp only [bvBitEq, BoolForm.iff, BoolForm.inst, qIff,
                Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            exact ((g0StarBCutPolyGen 7 (isQFree_bvBitEq hu₂ hu₁ j)
              (Nat.le_of_eq (qSize_bvBitEq hu₂ hu₁ j)) dB21
              (dTrans.castRPoly (congrArg (· :: Δ'') hGoalEq))).dropRPoly
              (R := bvBitEq wIn u₁ j) (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hwIn hu₁ j))).mono
              (polyCost_mono (consBitVec_cut_arith PBit) _ _)) dB
        refine dAcc.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ'') B'')
        rw [hMaxW]
        have ha1 := PolyBound.le_eval_add ((PolyBound.const (PBit + 1600)).mul PolyBound.id)
          (PolyBound.const (PBit + 1600)) M'
        rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha1
        exact Nat.le_trans (consBitVec_oracle_arith PBit W M' hWLe) ha1)
  have hSubId : φ.subst (substZeroInPlace (.var 0)) = φ := by
    have hEqS : substZeroInPlace (ctx := ctx) (.var 0) = PV1Term.var (b := false) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ _ => rfl
    rw [hEqS]; exact bussForm_subst_id φ
  let res := g1StarB_translate_subst_equiv (substZeroInPlace (.var 0)) pO φ hφ
    (consBitVec u₁ env) (consBitVec u₂ env)
    (bitVecAtom_consBitVec hu₁ hA) (bitVecAtom_consBitVec hu₂ hA) hMW hMW (Γ := Γ) (Δ := Δ) o
  have hEqF := congrArg (translateBussFormPol true (consBounds W m) (consBitVec u₂ env)) hSubId
  exact ⟨(res.1.castHeadL' hEqF).mono (by dsimp only [consBitVecEquivPoly]; rw [hEqF]),
    (res.2.castHeadR' hEqF).mono (by dsimp only [consBitVecEquivPoly]; rw [hEqF])⟩

/-- Pure `Nat` arithmetic helper for `cutQFreeListLAux`. -/
private theorem cutQFreeListL_step_arith {sz0 sz1 sz2 sz3 k pCost sCut S : Nat}
    (hb1 : sz1 ≤ sz0 + pCost) (hb2 : sz2 ≤ sz1 + sCut) (hb3 : sz3 ≤ sz2 + k * S)
    (hStep : pCost + sCut ≤ S) :
    sz3 ≤ sz0 + (k + 1) * S := by
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Helper: structural recursion for `GDAGState.cutQFreeAccumL`. -/
private def cutQFreeAccumLAux {Γ Δ : List QForm} (F : Nat → QForm) (P : Nat)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) :
    ∀ (n : Nat) (st : GDAGState),
      (∀ j < n, IsQFree (F j) = true) →
      (∀ j < n, ∀ (pre : List QForm),
        GStarBounded 0 (pre ++ Γ) (F j :: Δ) (polyCost P (pre ++ Γ) (F j :: Δ))) →
      GDAGHandle st (accumList F n ++ Γ) Δ →
      GDAGStep st Γ Δ (n * (polyCost P (accumList F n ++ Γ) Δ + qListSize (accumList F n) + seqSize Γ Δ + 10))
  | 0, st, _, _, hd =>
      ⟨st, .refl st, hd, by simp only [Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | n + 1, st, hQF, hProve, hd =>
      let hfQF : IsQFree (F n) = true := hQF n (Nat.lt_succ_self n)
      let hRestQF : ∀ j < n, IsQFree (F j) = true := fun j hj => hQF j (Nat.lt_succ_of_lt hj)
      let hRestAll : allSigOrPi 1 (accumList F n) = true := by
        simp only [allSigOrPi, List.all_eq_true]
        intro g hg
        rcases mem_accumList_inv hg with ⟨j, hj, rfl⟩
        exact isSigOrPi1_of_isQFree (hRestQF j hj)
      let hPreΓ : allSigOrPi 1 (accumList F n ++ Γ) = true := allSigOrPi1_append hRestAll hΓ
      let dF := lift01 (hProve n (Nat.lt_succ_self n) (accumList F n))
      let s1 := st.appendGStarB hPreΓ (allSigOrPi1_cons (isSigOrPi1_of_isQFree hfQF) hΔ) dF
      let s2 := s1.state.cutSig1 (F n) hPreΓ hΔ (isSigmaQ_of_isQFree 1 hfQF)
        s1.handle (hd.lift s1.ext)
      let s3 := cutQFreeAccumLAux F P hΓ hΔ n s2.state hRestQF
        (fun j hj => hProve j (Nat.lt_succ_of_lt hj)) s2.handle
      have hStep : polyCost P (accumList F n ++ Γ) (F n :: Δ) + seqSize (accumList F n ++ Γ) Δ ≤
          polyCost P (accumList F (n + 1) ++ Γ) Δ + qListSize (accumList F (n + 1)) + seqSize Γ Δ + 10 := by
        have hPC : polyCost P (accumList F n ++ Γ) (F n :: Δ) ≤
            polyCost P (accumList F (n + 1) ++ Γ) Δ := by
          dsimp only [polyCost]
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_left P (Nat.pow_le_pow_left
              (by simp only [accumList, List.cons_append, List.length_cons, List.length_append]; omega) 2))
            (by simp only [accumList, List.cons_append, seqSize, qListSize, qListSize_append]; omega)
        have hS : seqSize (accumList F n ++ Γ) Δ ≤ qListSize (accumList F (n + 1)) + seqSize Γ Δ := by
          simp only [accumList, seqSize, qListSize, qListSize_append]; omega
        omega
      have hMono : n * (polyCost P (accumList F n ++ Γ) Δ + qListSize (accumList F n) + seqSize Γ Δ + 10) ≤
          n * (polyCost P (accumList F (n + 1) ++ Γ) Δ + qListSize (accumList F (n + 1)) + seqSize Γ Δ + 10) := by
        refine Nat.mul_le_mul_left n ?_
        have hPC : polyCost P (accumList F n ++ Γ) Δ ≤ polyCost P (accumList F (n + 1) ++ Γ) Δ := by
          dsimp only [polyCost]
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_left P (Nat.pow_le_pow_left
              (by simp only [accumList, List.cons_append, List.length_cons, List.length_append]; omega) 2))
            (by simp only [accumList, List.cons_append, seqSize, qListSize, qListSize_append]; omega)
        have hQ : qListSize (accumList F n) ≤ qListSize (accumList F (n + 1)) := by
          simp only [accumList, qListSize]; omega
        omega
      ⟨s3.state, s1.ext.trans (s2.ext.trans s3.ext), s3.handle,
        cutQFreeListL_step_arith s1.size_le s2.size_le (Nat.le_trans s3.size_le (Nat.add_le_add_left hMono _))
          hStep⟩

/-- Cut an entire `accumList F n` prefix of quantifier-free formulas off the LHS of a handle
`accumList F n ++ Γ ⊢ Δ` inside `GDAGState` given an indexed `G_0^*` producer for each `j < n`. -/
def GDAGState.cutQFreeAccumL (st : GDAGState) {Γ Δ : List QForm} (F : Nat → QForm) (P : Nat)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true) (n : Nat)
    (hQF : ∀ j < n, IsQFree (F j) = true)
    (hProve : ∀ j < n, ∀ (pre : List QForm),
      GStarBounded 0 (pre ++ Γ) (F j :: Δ) (polyCost P (pre ++ Γ) (F j :: Δ)))
    (hd : GDAGHandle st (accumList F n ++ Γ) Δ) :
    GDAGStep st Γ Δ (n * (polyCost P (accumList F n ++ Γ) Δ + qListSize (accumList F n) + seqSize Γ Δ + 10)) :=
  cutQFreeAccumLAux F P hΓ hΔ n st hQF hProve hd

/-- Pure `Nat` helper: `P ≤ polyCost P Γ Δ` for all `P, Γ, Δ`. -/
theorem le_polyCost (P : Nat) (Γ Δ : List QForm) : P ≤ polyCost P Γ Δ := by
  dsimp only [polyCost]
  have h1 : 1 ≤ (Γ.length + Δ.length + P + 20) ^ 2 := one_le_sq_add20 _
  have h2 : 1 ≤ seqSize Γ Δ + P + 20 := by omega
  have h3 : P ≤ P * (Γ.length + Δ.length + P + 20) ^ 2 := Nat.le_mul_of_pos_right P h1
  exact Nat.le_trans h3 (Nat.le_mul_of_pos_right _ h2)

/-- Pure `Nat` helper: `polyCost P Γ Δ ≤ P * (S + P + 20) ^ 3` whenever `seqSize Γ Δ ≤ S`. -/
theorem polyCost_le_cube (P S : Nat) {Γ Δ : List QForm} (hS : seqSize Γ Δ ≤ S) :
    polyCost P Γ Δ ≤ P * (S + P + 20) * (S + P + 20) * (S + P + 20) := by
  have hLenΓ := length_le_qListSize Γ
  have hLenΔ := length_le_qListSize Δ
  have hL : Γ.length + Δ.length + P + 20 ≤ S + P + 20 := by simp only [seqSize] at hS; omega
  have hM : seqSize Γ Δ + P + 20 ≤ S + P + 20 := by omega
  dsimp only [polyCost]
  rw [Nat.pow_two, ← Nat.mul_assoc P]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P hL) hL) hM

/-- Polynomial size envelope for a fixed list of `BussForm`s under atomic translation. -/
def bussListSizePoly {ctx : Nat} : List (BussForm ctx) → PolyBound
  | [] => PolyBound.const 1
  | φ :: rest => (formSizePoly φ).add (bussListSizePoly rest)

/-- `qListSize (translateSeqPol true m env fs) ≤ (bussListSizePoly fs).eval M` for atomic `env`. -/
theorem qListSize_translateSeqPol_le_buss {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) :
    ∀ fs : List (BussForm ctx),
      qListSize (translateSeqPol true m env fs) ≤ (bussListSizePoly fs).eval M
  | [] => by simp only [translateSeqPol, List.map_nil, qListSize, Nat.zero_le]
  | φ :: rest => by
      have h1 := qSize_translateBussFormPol_atom true m env hA hM φ
      have h2 := qListSize_translateSeqPol_le_buss env hA hM rest
      have ha := PolyBound.le_eval_add (formSizePoly φ) (bussListSizePoly rest) M
      simp only [translateSeqPol, List.map_cons, qListSize, bussListSizePoly] at h2 ⊢
      omega

/-- Pure `Nat` helper for `weakenAtLAux`. -/
private theorem weakenAtL_step_arith {sz0 sz1 sz2 sz3 k d S S1 S2 : Nat}
    (hb1 : sz1 ≤ sz0 + k * ((d + 1) * S)) (hb2 : sz2 ≤ sz1 + S1) (hb3 : sz3 ≤ sz2 + d * S2)
    (h1 : S1 ≤ S) (h2 : S2 ≤ S) :
    sz3 ≤ sz0 + (k + 1) * ((d + 1) * S) := by
  have hm : d * S2 ≤ d * S := Nat.mul_le_mul_left d h2
  have he1 : (k + 1) * ((d + 1) * S) = k * ((d + 1) * S) + (d + 1) * S := Nat.succ_mul k _
  have he2 : (d + 1) * S = d * S + S := Nat.succ_mul d S
  omega

/-- Helper: structural recursion for `GDAGState.weakenAtL`. -/
private def weakenAtLAux (done post Δ : List QForm)
    (hDone : allSigOrPi 1 done = true) (hPost : allSigOrPi 1 post = true)
    (hΔ : allSigOrPi 1 Δ = true) :
    ∀ (es : List QForm) (st : GDAGState),
      allSigOrPi 1 es = true →
      GDAGHandle st (done ++ post) Δ →
      GDAGStep st (done ++ (es ++ post)) Δ
        (es.length * ((done.length + 1) * (qListSize es + seqSize (done ++ post) Δ)))
  | [], st, _, hd =>
      ⟨st, .refl st, hd, by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]⟩
  | e :: rest, st, hes, hd =>
      let he := allSigOrPi1_head hes
      let hRest := allSigOrPi1_tail hes
      let s1 := weakenAtLAux done post Δ hDone hPost hΔ rest st hRest hd
      let s2 := s1.state.weakenL e he
        (allSigOrPi1_append hDone (allSigOrPi1_append hRest hPost)) hΔ s1.handle
      let s3 := s2.state.bubbleHeadL e done (rest ++ post) Δ he hDone
        (allSigOrPi1_append hRest hPost) hΔ s2.handle
      have hMono : rest.length * ((done.length + 1) * (qListSize rest + seqSize (done ++ post) Δ)) ≤
          rest.length * ((done.length + 1) * (qListSize (e :: rest) + seqSize (done ++ post) Δ)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by simp only [qListSize]; omega))
      have hSeqE : seqSize (e :: (done ++ (rest ++ post))) Δ ≤
          qListSize (e :: rest) + seqSize (done ++ post) Δ := by
        simp only [seqSize, qListSize, qListSize_append]; omega
      ⟨s3.state, s1.ext.trans (s2.ext.trans s3.ext), s3.handle,
        weakenAtL_step_arith (Nat.le_trans s1.size_le (Nat.add_le_add_left hMono _))
          s2.size_le s3.size_le hSeqE hSeqE⟩

/-- Insert a list of formulas `es` after prefix `done` on the LHS of an existing handle
(`done ++ post ↦ done ++ (es ++ post)`) inside `GDAGState`. -/
def GDAGState.weakenAtL (st : GDAGState) (done es post Δ : List QForm)
    (hDone : allSigOrPi 1 done = true) (hes : allSigOrPi 1 es = true)
    (hPost : allSigOrPi 1 post = true) (hΔ : allSigOrPi 1 Δ = true)
    (hd : GDAGHandle st (done ++ post) Δ) :
    GDAGStep st (done ++ (es ++ post)) Δ
      (es.length * ((done.length + 1) * (qListSize es + seqSize (done ++ post) Δ))) :=
  weakenAtLAux done post Δ hDone hPost hΔ es st hes hd

/-- Simultaneous atomic substitution mapping `bvFVars bQ W ↦ u₁` and `bvFVars (bQ + W) W ↦ u₂`
while fixing every free variable outside `[bQ, bQ + 2 * W)`. -/
def pairSubst (bQ W : Nat) (u₁ u₂ : BitVecQ W) : Nat → QForm := fun u =>
  if h1 : bQ ≤ u ∧ u < bQ + W then u₁ ⟨u - bQ, by omega⟩
  else if h2 : bQ + W ≤ u ∧ u < bQ + 2 * W then u₂ ⟨u - (bQ + W), by omega⟩
  else .fvar u

/-- Support variable list `varRange bQ W ++ varRange (bQ + W) W` of `pairSubst`. -/
def pairVars (bQ W : Nat) : List Nat :=
  varRange bQ W ++ varRange (bQ + W) W

/-- `pairVars bQ W` has length `2 * W` and no duplicates. -/
theorem pairVars_spec (bQ W : Nat) :
    (pairVars bQ W).length = 2 * W ∧ (pairVars bQ W).Nodup := by
  refine ⟨by simp only [pairVars, List.length_append, varRange_length]; omega, ?_⟩
  refine List.nodup_append.mpr ⟨nodup_varRange bQ W, nodup_varRange (bQ + W) W, ?_⟩
  intro x hx y hy hEq
  subst hEq
  have h1 := mem_varRange_iff.mp hx
  have h2 := mem_varRange_iff.mp hy
  omega

/-- Every image of `pairSubst bQ W u₁ u₂` is quantifier-free of size `1` when `u₁, u₂` are atomic. -/
theorem pairSubst_atom {bQ W : Nat} {u₁ u₂ : BitVecQ W}
    (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂) (v : Nat) :
    IsQFree (pairSubst bQ W u₁ u₂ v) = true ∧ qSize (pairSubst bQ W u₁ u₂ v) = 1 := by
  dsimp only [pairSubst]
  split
  · exact hu₁ _
  · split
    · exact hu₂ _
    · exact ⟨rfl, rfl⟩

/-- `pairSubst bQ W u₁ u₂` acts as the identity outside `pairVars bQ W`. -/
theorem pairSubst_outside (bQ W : Nat) (u₁ u₂ : BitVecQ W) (u : Nat)
    (hu : u ∉ pairVars bQ W) : pairSubst bQ W u₁ u₂ u = .fvar u := by
  dsimp only [pairSubst]
  have h1 : ¬(bQ ≤ u ∧ u < bQ + W) := fun h =>
    hu (List.mem_append_left _ (mem_varRange_iff.mpr h))
  have h2 : ¬(bQ + W ≤ u ∧ u < bQ + 2 * W) := fun h =>
    hu (List.mem_append_right _ (mem_varRange_iff.mpr ⟨h.1, by omega⟩))
  simp only [h1, h2, ↓reduceDIte]

/-- `pairSubst bQ W u₁ u₂` maps `bvFVars bQ W` pointwise to `u₁`. -/
theorem pairSubst_bvFVars_lo (bQ W : Nat) (u₁ u₂ : BitVecQ W) :
    (fun j => substFVar (pairSubst bQ W u₁ u₂) (bvFVars bQ W j)) = u₁ := by
  funext ⟨j, hj⟩
  dsimp only [bvFVars, substFVar, pairSubst]
  have h1 : bQ ≤ bQ + j ∧ bQ + j < bQ + W := by omega
  simp only [h1, and_self, ↓reduceDIte]
  exact congrArg u₁ (Fin.ext (by dsimp only; omega))

/-- `pairSubst bQ W u₁ u₂` maps `bvFVars (bQ + W) W` pointwise to `u₂`. -/
theorem pairSubst_bvFVars_hi (bQ W : Nat) (u₁ u₂ : BitVecQ W) :
    (fun j => substFVar (pairSubst bQ W u₁ u₂) (bvFVars (bQ + W) W j)) = u₂ := by
  funext ⟨j, hj⟩
  dsimp only [bvFVars, substFVar, pairSubst]
  have h1 : ¬(bQ ≤ bQ + W + j ∧ bQ + W + j < bQ + W) := by omega
  have h2 : bQ + W ≤ bQ + W + j ∧ bQ + W + j < bQ + 2 * W := by omega
  simp only [h1, h2, and_self, ↓reduceDIte]
  exact congrArg u₂ (Fin.ext (by dsimp only; omega))

/-- `pairSubst bQ W u₁ u₂` fixes every formula whose `maxFVarQ` is `≤ bQ`. -/
theorem substFVar_pairSubst_eq_self (bQ W : Nat) (u₁ u₂ : BitVecQ W)
    {φ : QForm} (hLt : maxFVarQ φ ≤ bQ) : substFVar (pairSubst bQ W u₁ u₂) φ = φ := by
  have hEq : substFVar (pairSubst bQ W u₁ u₂) φ = substFVar QForm.fvar φ := by
    apply substFVar_congr
    intro u hu
    have huLt : u < bQ := Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ φ hu) hLt
    exact pairSubst_outside bQ W u₁ u₂ u (fun hMem => by
      rcases List.mem_append.mp hMem with h1 | h2
      · have := (mem_varRange_iff.mp h1).1; omega
      · have := (mem_varRange_iff.mp h2).1; omega)
  rw [hEq, substFVar_id]

/-- `pairSubst bQ W u₁ u₂` fixes every formula list whose `listMaxFVar` is `≤ bQ`. -/
theorem map_substFVar_pairSubst_eq_self (bQ W : Nat) (u₁ u₂ : BitVecQ W)
    {l : List QForm} (hLt : listMaxFVar l ≤ bQ) :
    l.map (substFVar (pairSubst bQ W u₁ u₂)) = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [listMaxFVar] at hLt
      simp only [List.map_cons,
        substFVar_pairSubst_eq_self bQ W u₁ u₂ (Nat.le_trans (Nat.le_max_left _ _) hLt),
        ih (Nat.le_trans (Nat.le_max_right _ _) hLt)]

/-- `pairSubst bQ W u₁ u₂` fixes every bit of `env` when `envMaxFVar m env ≤ bQ`. -/
theorem pairSubst_env_eq_self {ctx bQ W : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (u₁ u₂ : BitVecQ W) (hLt : envMaxFVar m env ≤ bQ) :
    (fun i j => substFVar (pairSubst bQ W u₁ u₂) (env i j)) = env := by
  funext i j
  have hEq : substFVar (pairSubst bQ W u₁ u₂) (env i j) = substFVar QForm.fvar (env i j) := by
    apply substFVar_congr
    intro u hu
    have huLt : u < bQ := Nat.lt_of_lt_of_le (lt_envMaxFVar m env i j hu) hLt
    exact pairSubst_outside bQ W u₁ u₂ u (fun hMem => by
      rcases List.mem_append.mp hMem with h1 | h2
      · have := (mem_varRange_iff.mp h1).1; omega
      · have := (mem_varRange_iff.mp h2).1; omega)
  rw [hEq, substFVar_id]

/-- Bit-level `bvSuccBit` hypothesis prefix at doubling level `k` (`W - k + 1` equations). -/
def indSuccs (bQ W k : Nat) : List QForm :=
  accumList (bvSuccBit (truncBitVec (bvFVars bQ W) (W - k))
    (truncBitVec (bvFVars (bQ + W) W) (W - k))) (W - k + 1)

/-- Guard formula `v ≤ t` inside `consBounds W m`. -/
def indLe {ctx W : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
    (t : PV1Term false ctx) (v : BitVecQ W) : QForm :=
  translateLePol true (consBounds W m) (consBitVec v env) (.var 0) (t.rename Fin.succ)

/-- Induction predicate instance `⟦φ(v)⟧^+` inside `consBounds W m`. -/
def indPhi {ctx W : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
    (φ : BussForm (ctx + 1)) (v : BitVecQ W) : QForm :=
  translateBussFormPol true (consBounds W m) (consBitVec v env) φ

/-- Action of `pairSubst bQ W u₁ u₂` on `indSuccs bQ W k`. -/
theorem map_substFVar_indSuccs (bQ W k : Nat) (u₁ u₂ : BitVecQ W) :
    (indSuccs bQ W k).map (substFVar (pairSubst bQ W u₁ u₂)) =
      accumList (bvSuccBit (truncBitVec u₁ (W - k)) (truncBitVec u₂ (W - k))) (W - k + 1) := by
  have hMap : ∀ (f : Nat → QForm) (n : Nat) (σ : Nat → QForm),
      (accumList f n).map (substFVar σ) = accumList (fun j => substFVar σ (f j)) n := by
    intro f n σ
    induction n with
    | zero => rfl
    | succ r ih =>
        simp only [accumList, List.map_cons, ih]
  dsimp only [indSuccs]
  rw [hMap]
  congr 1; funext j
  rw [substFVar_bvSuccBit, substFVar_truncBitVec, substFVar_truncBitVec,
    pairSubst_bvFVars_lo, pairSubst_bvFVars_hi]

/-- Action of `pairSubst bQ W u₁ u₂` on `indPhi` at `shiftVec k (bvFVars bQ W)`. -/
theorem substFVar_indPhi_lo {ctx bQ W : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (φ : BussForm (ctx + 1)) (k : Nat) (u₁ u₂ : BitVecQ W)
    (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂) (hEnv : envMaxFVar m env ≤ bQ) :
    substFVar (pairSubst bQ W u₁ u₂) (indPhi m env φ (shiftVec k (bvFVars bQ W))) =
      indPhi m env φ (shiftVec k u₁) := by
  dsimp only [indPhi]
  rw [substFVar_translateBussFormPol _ (fun u => (pairSubst_atom hu₁ hu₂ u).1) φ true _ _
    (fun i => bitVecQFree_of_atom
      (bitVecAtom_consBitVec (bitVecAtom_shiftVec k (bitVecAtom_bvFVars bQ W)) hA i))]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
      change (fun j => substFVar (pairSubst bQ W u₁ u₂) (shiftVec k (bvFVars bQ W) j)) =
        shiftVec k u₁
      rw [substFVar_shiftVec, pairSubst_bvFVars_lo]
  | succ r =>
      change (fun j => substFVar (pairSubst bQ W u₁ u₂) (env r j)) = env r
      exact congrFun (pairSubst_env_eq_self env u₁ u₂ hEnv) r

/-- Action of `pairSubst bQ W u₁ u₂` on `indPhi` at `shiftVec k (bvFVars (bQ + W) W)`. -/
theorem substFVar_indPhi_hi {ctx bQ W : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (φ : BussForm (ctx + 1)) (k : Nat) (u₁ u₂ : BitVecQ W)
    (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂) (hEnv : envMaxFVar m env ≤ bQ) :
    substFVar (pairSubst bQ W u₁ u₂) (indPhi m env φ (shiftVec k (bvFVars (bQ + W) W))) =
      indPhi m env φ (shiftVec k u₂) := by
  dsimp only [indPhi]
  rw [substFVar_translateBussFormPol _ (fun u => (pairSubst_atom hu₁ hu₂ u).1) φ true _ _
    (fun i => bitVecQFree_of_atom
      (bitVecAtom_consBitVec (bitVecAtom_shiftVec k (bitVecAtom_bvFVars (bQ + W) W)) hA i))]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
      change (fun j => substFVar (pairSubst bQ W u₁ u₂) (shiftVec k (bvFVars (bQ + W) W) j)) =
        shiftVec k u₂
      rw [substFVar_shiftVec, pairSubst_bvFVars_hi]
  | succ r =>
      change (fun j => substFVar (pairSubst bQ W u₁ u₂) (env r j)) = env r
      exact congrFun (pairSubst_env_eq_self env u₁ u₂ hEnv) r

/-- Action of `pairSubst bQ W u₁ u₂` on `indLe` at `shiftVec k (bvFVars (bQ + W) W)`. -/
theorem substFVar_indLe_hi {ctx bQ W : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (t : PV1Term false ctx) (k : Nat) (u₁ u₂ : BitVecQ W)
    (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂) (hEnv : envMaxFVar m env ≤ bQ) :
    substFVar (pairSubst bQ W u₁ u₂) (indLe m env t (shiftVec k (bvFVars (bQ + W) W))) =
      indLe m env t (shiftVec k u₂) :=
  substFVar_indPhi_hi env hA (.le (.var 0) (t.rename Fin.succ)) k u₁ u₂ hu₁ hu₂ hEnv

/-- Every formula in `accumList (bvSuccBit u y) n` is quantifier-free of size `≤ 16 * n + 30`. -/
theorem bvSuccBit_accum_spec {W₁ W₂ : Nat} {u : BitVecQ W₁} {y : BitVecQ W₂}
    (hu : BitVecAtom u) (hy : BitVecAtom y) (n : Nat) :
    (∀ f ∈ accumList (bvSuccBit u y) n, IsQFree f = true) ∧
    qListSize (accumList (bvSuccBit u y) n) ≤ n * (16 * n + 30) := by
  have hQF : ∀ j, IsQFree (bvSuccBit u y j) = true := fun j => by
    have h1 := isQFree_bitAt hy j
    have h2 := isQFree_bitAt hu j
    have h3 := isQFree_andPrefix hu j
    simp only [bvSuccBit, qIff, qXor, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1.1, ⟨⟨h2.1, h3.1⟩, ⟨h2.1, h3.1⟩⟩⟩, ⟨⟨⟨h2.1, h3.1⟩, ⟨h2.1, h3.1⟩⟩, h1.1⟩⟩,
      ⟨⟨h1.2, ⟨⟨h2.2, h3.2⟩, ⟨h2.2, h3.2⟩⟩⟩, ⟨⟨⟨h2.2, h3.2⟩, ⟨h2.2, h3.2⟩⟩, h1.2⟩⟩⟩
  refine ⟨fun f hf => by
    rcases mem_accumList_inv hf with ⟨j, _, rfl⟩; exact hQF j, ?_⟩
  have hSz : ∀ j < n, qSize (bvSuccBit u y j) ≤ 16 * n + 30 := fun j hj => by
    simp only [bvSuccBit, qIff, qXor, qSize, qSize_bitAt hu j, qSize_bitAt hy j,
      qSize_andPrefix hu j]; omega
  exact qListSize_accumList_le (bvSuccBit u y) (16 * n + 30) n hSz

/-- `allSigOrPi 1` holds for any list of quantifier-free formulas. -/
theorem allSigOrPi1_of_forall_isQFree : ∀ {l : List QForm},
    (∀ f ∈ l, IsQFree f = true) → allSigOrPi 1 l = true
  | [], _ => rfl
  | f :: _rest, h => allSigOrPi1_cons (isSigOrPi1_of_isQFree (h f List.mem_cons_self))
      (allSigOrPi1_of_forall_isQFree fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- Polynomial envelope for `succOracle_of_bvSuccBit` inner bit-equality oracle. -/
def succBitOracleInnerPoly : PolyBound :=
  PolyBound.mk 4000000 4

/-- Full `SubstOracle` polynomial for `succTerm (.var 0) ↦ q₁` from `bvSuccBit q q₁`. -/
def succBitOraclePoly : PolyBound :=
  (succBitOracleInnerPoly.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)

/-- Pure `Nat` helper collapsing `succOracle_of_bvSuccBit` accumulated cuts into `succBitOracleInnerPoly`. -/
private theorem succOracle_arith (W M' : Nat) (hW : W ≤ M') :
    ((32 + (W + 1) + (W + 1) * 7 +
      ((W + 1) * ((W + 2) * (4000 * W + 20000) + 10 + 7 + 2) +
        ((W + 2) * (4000 * W + 20000) + 10) + 1) + 1 + 7 + 20 + 1) +
      (W + 2) + (W + 2) * (16 * (W + 2) + 30)) +
      (W + 1) * (45000 * ((4 + W) * (4 + W) * (4 + W))) ≤
      succBitOracleInnerPoly.eval M' := by
  let U := M' + 1
  have hU1 : 1 ≤ U := by dsimp only [U]; omega
  have hWU : W + 1 ≤ U := by dsimp only [U]; omega
  have h4W : 4 + W ≤ 4 * U := by dsimp only [U]; omega
  have hU2 : U ≤ U * U := Nat.le_mul_of_pos_right U hU1
  have hU3 : U * U ≤ U * U * U := Nat.le_mul_of_pos_right (U * U) hU1
  have hU4 : U * U * U ≤ U * U * U * U := Nat.le_mul_of_pos_right (U * U * U) hU1
  have hPow4 : U ^ 4 = U * U * U * U := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hCube1 : (4 + W) * (4 + W) * (4 + W) ≤ 64 * (U * U * U) := by
    have h2 : (4 + W) * (4 + W) ≤ 16 * (U * U) := by
      have hm := Nat.mul_le_mul h4W h4W
      have hre : 4 * U * (4 * U) = 16 * (U * U) := by
        rw [Nat.mul_assoc 4, Nat.mul_left_comm U 4, ← Nat.mul_assoc 4 4]
      rwa [hre] at hm
    have hm3 := Nat.mul_le_mul h2 h4W
    have hre3 : 16 * (U * U) * (4 * U) = 64 * (U * U * U) := by
      rw [Nat.mul_assoc 16, Nat.mul_left_comm (U * U) 4, ← Nat.mul_assoc 16 4, Nat.mul_assoc U]
    rwa [hre3] at hm3
  have hTerm1 : (W + 1) * (45000 * ((4 + W) * (4 + W) * (4 + W))) ≤
      2880000 * (U * U * U * U) := by
    have hm := Nat.mul_le_mul hWU (Nat.mul_le_mul_left 45000 hCube1)
    have hre : U * (45000 * (64 * (U * U * U))) = 2880000 * (U * U * U * U) := by
      rw [Nat.mul_comm U, ← Nat.mul_assoc 45000, Nat.mul_assoc (45000 * 64),
        Nat.mul_comm (U * U * U) U, Nat.mul_assoc U]
    rwa [hre] at hm
  have hC1 : (W + 2) * (4000 * W + 20000) ≤ 40000 * (U * U) := by
    have hm := Nat.mul_le_mul (by dsimp only [U]; omega : W + 2 ≤ 2 * U)
      (by dsimp only [U]; omega : 4000 * W + 20000 ≤ 20000 * U)
    have hre : 2 * U * (20000 * U) = 40000 * (U * U) := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm U 20000, ← Nat.mul_assoc 2 20000]
    rwa [hre] at hm
  have hC2 : (W + 2) * (16 * (W + 2) + 30) ≤ 140 * (U * U) := by
    have hm := Nat.mul_le_mul (by dsimp only [U]; omega : W + 2 ≤ 2 * U)
      (by dsimp only [U]; omega : 16 * (W + 2) + 30 ≤ 70 * U)
    have hre : 2 * U * (70 * U) = 140 * (U * U) := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm U 70, ← Nat.mul_assoc 2 70]
    rwa [hre] at hm
  have hTerm2 : (W + 1) * ((W + 2) * (4000 * W + 20000) + 10 + 7 + 2) ≤ 41000 * (U * U * U) := by
    have h1 : (W + 2) * (4000 * W + 20000) + 10 + 7 + 2 ≤ 41000 * (U * U) := by
      have h1U : 1 ≤ U * U := Nat.mul_pos hU1 hU1
      have h19 : 10 + 7 + 2 ≤ 1000 * (U * U) := Nat.le_trans (by decide) (Nat.mul_le_mul_left 1000 h1U)
      have hAdd : 40000 * (U * U) + 1000 * (U * U) = 41000 * (U * U) := (Nat.add_mul 40000 1000 _).symm
      rw [← hAdd, Nat.add_assoc, Nat.add_assoc]
      exact Nat.add_le_add hC1 h19
    have hm := Nat.mul_le_mul hWU h1
    have hre : U * (41000 * (U * U)) = 41000 * (U * U * U) := by
      rw [Nat.mul_left_comm U 41000, Nat.mul_assoc U]
    rwa [hre] at hm
  have hU4pos : 1 ≤ U * U * U * U := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hU1 hU1) hU1) hU1
  have hULe4 : U ≤ U * U * U * U := Nat.le_trans hU2 (Nat.le_trans hU3 hU4)
  have hT2 : 41000 * (U * U * U) ≤ 41000 * (U * U * U * U) := Nat.mul_le_mul_left _ hU4
  have hT3 : 40000 * (U * U) ≤ 40000 * (U * U * U * U) :=
    Nat.mul_le_mul_left _ (Nat.le_trans hU3 hU4)
  have hT3b : 140 * (U * U) ≤ 140 * (U * U * U * U) :=
    Nat.mul_le_mul_left _ (Nat.le_trans hU3 hU4)
  have hT4 : 32 + (W + 1) + (W + 1) * 7 + 10 + 1 + 1 + 7 + 20 + 1 + (W + 2) ≤
      100 * (U * U * U * U) := by
    have hLin : 32 + (W + 1) + (W + 1) * 7 + 10 + 1 + 1 + 7 + 20 + 1 + (W + 2) ≤ 100 * U := by
      dsimp only [U]; omega
    exact Nat.le_trans hLin (Nat.mul_le_mul_left 100 hULe4)
  change _ ≤ 4000000 * U ^ 4
  rw [hPow4]
  have hSum : 2880000 * (U * U * U * U) + 41000 * (U * U * U * U) + 40000 * (U * U * U * U) +
      140 * (U * U * U * U) + 100 * (U * U * U * U) ≤ 4000000 * (U * U * U * U) := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  omega

/-- Construct a `SubstOracle` equating `succTerm (.var 0)` (in `consBitVec q env`) with `q₁`
(in `consBitVec q₁ env`) from `accumList (bvSuccBit q q₁) (W + 1) ⊆ Γ`. -/
def succOracle_of_bvSuccBit {ctx W : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M' : Nat} (hM' : maxBitBound m ≤ M') (hWLe : W ≤ M')
    (q q₁ : BitVecQ W) (hq : BitVecAtom q) (hq₁ : BitVecAtom q₁)
    {Γ : List QForm} (hSucc : ∀ j < W + 1, bvSuccBit q q₁ j ∈ Γ) :
    SubstOracle (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly
      (consBounds W m) (consBitVec q₁ env) (consBounds W m) (consBitVec q env) M' Γ :=
  SubstOracle.ofZeroInPlace hA hM' (p₀ := succBitOracleInnerPoly)
    (u := succTerm (.var 0)) (v₁ := q₁) (v₂ := q)
    (fun {c' cTot b'} ex' {Γ'' Δ''} B'' hSub hDef dB => by
      let mW := consBounds W m
      let envQ := consBitVec q env
      let rIn := addInputVec c' q
      let wIn := circuitBitVec b' rIn.wires
      have hwIn : BitVecAtom wIn := bitVecAtom_circuitBitVec b' _
      let rSucc := compileTerm c' mW envQ (succTerm (.var 0))
      let wSucc := circuitBitVec b' rSucc.wires
      have hwSucc : BitVecAtom wSucc := bitVecAtom_circuitBitVec b' _
      have hWSucc : termWidth mW (succTerm (.var 0)) = W + 1 := rfl
      have hMaxW : Nat.max (termWidth mW (succTerm (.var 0))) W = W + 1 := by
        rw [hWSucc]; exact Nat.max_eq_left (Nat.le_succ W)
      have eIn : rIn.circuit.Extends cTot := by
        have hStep : rIn.circuit.Extends rSucc.circuit :=
          rIn.circuit.extends_of_logicExtends
            (compileFunc rIn.circuit succFunc (fun _ => rIn.wires) (fun _ => rIn.lt)).ext
        exact rIn.circuit.extends_trans hStep ex'
      have hMemIn := mem_bvBitEq_addInputVec q eIn hDef
      let ΓS := accumList (bvSuccBit wIn wSucc) (W + 2) ++ Γ''
      let ΓB := bvBitEq wIn q W :: ΓS
      let PStep := (W + 2) * (4000 * W + 20000) + 10
      let PWeaken := 32 + (W + 1) + (W + 1) * 7
      have hEqLen : (bvEqList wSucc q₁).length ≤ W + 1 := by
        dsimp only [bvEqList, bvEqListN]; rw [accumList_length, hMaxW]
      have hEqSz : qListSize (bvEqList wSucc q₁) ≤ (W + 1) * 7 := by
        dsimp only [bvEqList, bvEqListN]; rw [hMaxW]
        exact qListSize_accumList_le _ 7 (W + 1) (fun j _ => Nat.le_of_eq (qSize_bvBitEq hwSucc hq₁ j))
      let dB1 : GStarBounded 0 (bvEqList wSucc q₁ ++ ΓB) Δ'' (B'' + polyCost PWeaken ΓB Δ'') :=
        dB.weakenSubLPolyBase (Γ₁ := Γ'') (Γ₂ := ΓB) (E := bvEqList wSucc q₁)
          (fun a ha => List.mem_cons_of_mem _ (List.mem_append_right _ ha))
          (by dsimp only [ΓB, ΓS]; simp only [List.length_cons, List.length_append]; omega)
          (by dsimp only [ΓB, ΓS]; simp only [qListSize, qListSize_append]; omega)
          hEqLen hEqSz
      let dAcc := g0StarBAccumCuts (Γ := ΓB) (Δ := Δ'')
        (bvBitEq wSucc q₁) (isQFree_bvBitEq hwSucc hq₁)
        PStep 7 (B'' + polyCost PWeaken ΓB Δ'') (Nat.max (termWidth mW (succTerm (.var 0))) W)
        (fun j _ => Nat.le_of_eq (qSize_bvBitEq hwSucc hq₁ j))
        (fun j hj => by
          have hjW1 : j < W + 1 := hMaxW ▸ hj
          let Γj := accumList (bvBitEq wSucc q₁) j ++ ΓB
          have hU : ∀ r ≤ j, bvBitEq wIn q r ∈ Γj := fun r hr => by
            by_cases hrW : r < W
            · exact List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (hMemIn r (Nat.lt_of_lt_of_le hrW (Nat.le_max_left W W)))))
            · have hrEq : r = W := by omega
              subst hrEq
              exact List.mem_append_right _ List.mem_cons_self
          have hS1 : bvSuccBit wIn wSucc j ∈ Γj :=
            List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (mem_accumList_of_lt _ (by omega : j < W + 2))))
          have hS2 : bvSuccBit q q₁ j ∈ Γj :=
            List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (hSub _ (hSucc j hjW1))))
          have dC := (g0StarB_bvSuccBit_congr hwIn hq hwSucc hq₁ j (Γ := Γj) (Δ := Δ'')
            hU hS1 hS2).dropRPoly (R := bvBitEq wSucc q₁ j) (Rsz := 7)
            (Nat.le_of_eq (qSize_bvBitEq hwSucc hq₁ j))
          refine dC.mono (polyCost_mono ?_ Γj Δ'')
          have h1 : (j + 2) * (4000 * j + 20000) ≤ (W + 2) * (4000 * W + 20000) :=
            Nat.mul_le_mul (by omega) (by omega)
          dsimp only [PStep]
          rw [Nat.add_assoc _ 7 2]
          exact Nat.add_le_add h1 (by decide))
        dB1
      let P1 := PWeaken + ((W + 1) * (PStep + 7 + 2) + PStep + 1)
      let dAcc' : GStarBounded 0 ΓB Δ'' (B'' + polyCost P1 ΓB Δ'') :=
        dAcc.mono (by
          rw [hMaxW, Nat.add_assoc]
          exact Nat.add_le_add_left (polyCost_add_self ΓB Δ'') B'')
      have hBotEq : bvBitEq wIn q W = qIff .bot .bot := by
        simp only [bvBitEq, bitAt, Nat.lt_irrefl, ↓reduceDIte]
      let dBot : GStarBounded 0 ΓS (bvBitEq wIn q W :: Δ'') (polyCost 20 ΓS Δ'') :=
        (gStarB_qIff_bot_bot (r := 0) ΓS Δ'').castR (by rw [hBotEq])
      let P2 := P1 + 1 + 7 + 20 + 1
      let dCutBot : GStarBounded 0 ΓS Δ'' (B'' + polyCost P2 ΓS Δ'') :=
        (GStarBounded.cutQFree (bvBitEq wIn q W) (isQFree_bvBitEq hwIn hq W) dBot dAcc').mono (by
          have hSeq : seqSize ΓS Δ'' ≤ polyCost 1 ΓS Δ'' := seqSize_le_polyCost ΓS Δ''
          have hShift : polyCost P1 (bvBitEq wIn q W :: ΓS) Δ'' ≤ polyCost (P1 + 1 + 7) ΓS Δ'' := by
            have h0 := polyCost_ext_le (P₁ := P1) (P₂ := P1 + 1 + 7) (K := 1) (Q := 7)
              ΓS Δ'' [bvBitEq wIn q W] [] (by simp)
              (by simp only [qListSize, qSize_bvBitEq hwIn hq W]; omega)
              (by omega) (by omega)
            simpa only [List.cons_append, List.nil_append] using h0
          have hAdd1 : polyCost 20 ΓS Δ'' + polyCost (P1 + 1 + 7) ΓS Δ'' ≤
              polyCost (P1 + 1 + 7 + 20) ΓS Δ'' := by
            rw [Nat.add_comm]
            exact polyCost_add_self ΓS Δ''
          have hAdd2 : polyCost 1 ΓS Δ'' + polyCost (P1 + 1 + 7 + 20) ΓS Δ'' ≤
              polyCost P2 ΓS Δ'' := by
            rw [Nat.add_comm]
            exact polyCost_add_self ΓS Δ''
          dsimp only [ΓB]
          omega)
      let dSpec := g0StarB_compileSucc_spec rIn.circuit cTot (ws := fun _ => W)
        (fun _ => rIn.wires) (fun _ => rIn.lt) ex' (B'' + polyCost P2 ΓS Δ'') hDef dCutBot
      refine dSpec.mono ?_
      have hSpecSz := (bvSuccBit_accum_spec hwIn hwSucc (W + 2)).2
      have hShiftS : polyCost P2 ΓS Δ'' ≤
          polyCost (P2 + (W + 2) + (W + 2) * (16 * (W + 2) + 30)) Γ'' Δ'' := by
        have h0 := polyCost_ext_le (P₁ := P2)
          (P₂ := P2 + (W + 2) + (W + 2) * (16 * (W + 2) + 30))
          (K := W + 2) (Q := (W + 2) * (16 * (W + 2) + 30))
          Γ'' Δ'' (accumList (bvSuccBit wIn wSucc) (W + 2)) []
          (by simp only [accumList_length, List.length_nil]; omega)
          (by simp only [qListSize]; omega)
          (by omega) (by omega)
        simpa only [List.nil_append] using h0
      rw [Nat.add_assoc]
      refine Nat.add_le_add_left ?_ B''
      have hComb := Nat.le_trans
        (Nat.add_le_add_right hShiftS
          (polyCost ((W + 1) * (45000 * ((4 + W) * (4 + W) * (4 + W)))) Γ'' Δ''))
        (polyCost_add_self Γ'' Δ'')
      refine Nat.le_trans hComb (polyCost_mono ?_ Γ'' Δ'')
      dsimp only [P2, P1, PWeaken, PStep]
      exact succOracle_arith W M' hWLe)

/-! ### Section 2B-2: Uniform `U^5` Step Envelopes, Base, and Binary Doubling Step -/

/-- Fifth power `U^5` used as an atomic linear unit in all DAG doubling and walk step bounds. -/
def up5 (U : Nat) : Nat := U * U * U * U * U

/-- Opaque-state linear step accumulator: chains `b ≤ a + k₁ * U`, `c ≤ b + d`, and `d ≤ k₂ * U`
into `c ≤ a + (k₁ + k₂) * U` without unfolding `a, b, c`. -/
theorem chain_sz {a b c d k₁ k₂ U : Nat}
    (hPrev : b ≤ a + k₁ * U) (hStep : c ≤ b + d) (hBound : d ≤ k₂ * U) :
    c ≤ a + (k₁ + k₂) * U := by
  rw [Nat.add_mul, ← Nat.add_assoc]
  exact Nat.le_trans hStep (Nat.add_le_add hPrev hBound)

/-- Any `x ≤ U` is bounded by `up5 U` whenever `20 ≤ U`. -/
theorem le_up5 {x U : Nat} (hU : 20 ≤ U) (hx : x ≤ U) : x ≤ up5 U := by
  have h1 : 1 ≤ U := by omega
  have h2 : U ≤ U * U := Nat.le_mul_of_pos_right U h1
  have h3 : U * U ≤ U * U * U := Nat.le_mul_of_pos_right _ h1
  have h4 : U * U * U ≤ U * U * U * U := Nat.le_mul_of_pos_right _ h1
  have h5 : U * U * U * U ≤ U * U * U * U * U := Nat.le_mul_of_pos_right _ h1
  exact Nat.le_trans hx (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5)))

/-- `polyCost P Γ Δ ≤ 27 * up5 U` whenever `20 ≤ U`, `P ≤ U`, and `seqSize Γ Δ ≤ U`. -/
theorem polyCost_le_27_up5 {P U : Nat} {Γ Δ : List QForm}
    (hU : 20 ≤ U) (hP : P ≤ U) (hS : seqSize Γ Δ ≤ U) :
    polyCost P Γ Δ ≤ 27 * up5 U := by
  have h1 := polyCost_le_cube P U hS
  have h3U : U + P + 20 ≤ 3 * U := by omega
  have hSq : (U + P + 20) * (U + P + 20) ≤ 9 * (U * U) := by
    have hm := Nat.mul_le_mul h3U h3U
    have hre : 3 * U * (3 * U) = 9 * (U * U) := by
      rw [Nat.mul_assoc 3, Nat.mul_left_comm U 3, ← Nat.mul_assoc 3 3]
    rwa [hre] at hm
  have hCu : (U + P + 20) * (U + P + 20) * (U + P + 20) ≤ 27 * (U * U * U) := by
    have hm := Nat.mul_le_mul hSq h3U
    have hre : 9 * (U * U) * (3 * U) = 27 * (U * U * U) := by
      rw [Nat.mul_assoc 9, Nat.mul_left_comm (U * U) 3, ← Nat.mul_assoc 9 3, Nat.mul_assoc U]
    rwa [hre] at hm
  have hP4 : P * (U + P + 20) * (U + P + 20) * (U + P + 20) ≤ 27 * (U * U * U * U) := by
    have hm := Nat.mul_le_mul hP hCu
    have hL : P * ((U + P + 20) * (U + P + 20) * (U + P + 20)) =
        P * (U + P + 20) * (U + P + 20) * (U + P + 20) := by simp only [Nat.mul_assoc]
    have hR : U * (27 * (U * U * U)) = 27 * (U * U * U * U) := by
      rw [Nat.mul_left_comm U 27]; simp only [Nat.mul_assoc]
    rw [hL, hR] at hm; exact hm
  have h45 : U * U * U * U ≤ up5 U := Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.le_trans h1 (Nat.le_trans hP4 (Nat.mul_le_mul_left 27 h45))

/-- `a * (b * c) ≤ up5 U` whenever `20 ≤ U` and `a, b, c ≤ U`. -/
theorem weakenAtL_le_up5 {a b c U : Nat} (hU : 20 ≤ U)
    (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ U) : a * (b * c) ≤ up5 U := by
  have h1 : 1 ≤ U := by omega
  have hm := Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
  have hRe : U * (U * U) = U * U * U := (Nat.mul_assoc U U U).symm
  rw [hRe] at hm
  have h4 : U * U * U ≤ U * U * U * U := Nat.le_mul_of_pos_right _ h1
  have h5 : U * U * U * U ≤ up5 U := Nat.le_mul_of_pos_right _ h1
  exact Nat.le_trans hm (Nat.le_trans h4 h5)

/-- `cutQFreeAccumL` bound `n * (polyCost P Γ' Δ + s) ≤ 29 * up5 U` when `n, P, seqSize ≤ U`, `s ≤ 2 * U`. -/
theorem cutQFreeListL_le_29_up5 {n P s U : Nat} {Γ' Δ : List QForm}
    (hU : 20 ≤ U) (hn : n ≤ U) (hP : P ≤ U) (hS : seqSize Γ' Δ ≤ U) (hs : s ≤ 2 * U) :
    n * (polyCost P Γ' Δ + s) ≤ 29 * up5 U := by
  have h1 := polyCost_le_cube P U hS
  have h3U : U + P + 20 ≤ 3 * U := by omega
  have hSq : (U + P + 20) * (U + P + 20) ≤ 9 * (U * U) := by
    have hm := Nat.mul_le_mul h3U h3U
    have hre : 3 * U * (3 * U) = 9 * (U * U) := by
      rw [Nat.mul_assoc 3, Nat.mul_left_comm U 3, ← Nat.mul_assoc 3 3]
    rwa [hre] at hm
  have hCu : (U + P + 20) * (U + P + 20) * (U + P + 20) ≤ 27 * (U * U * U) := by
    have hm := Nat.mul_le_mul hSq h3U
    have hre : 9 * (U * U) * (3 * U) = 27 * (U * U * U) := by
      rw [Nat.mul_assoc 9, Nat.mul_left_comm (U * U) 3, ← Nat.mul_assoc 9 3, Nat.mul_assoc U]
    rwa [hre] at hm
  have hPC : polyCost P Γ' Δ ≤ 27 * (U * U * U * U) := by
    have hm := Nat.mul_le_mul hP hCu
    have hL : P * ((U + P + 20) * (U + P + 20) * (U + P + 20)) =
        P * (U + P + 20) * (U + P + 20) * (U + P + 20) := by simp only [Nat.mul_assoc]
    have hR : U * (27 * (U * U * U)) = 27 * (U * U * U * U) := by
      rw [Nat.mul_left_comm U 27]; simp only [Nat.mul_assoc]
    rw [hL, hR] at hm; exact Nat.le_trans h1 hm
  have hU1 : 1 ≤ U := by omega
  have hU14 : U ≤ U * U * U * U :=
    Nat.le_trans (Nat.le_mul_of_pos_right U hU1)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hU1) (Nat.le_mul_of_pos_right _ hU1))
  have hs4 : s ≤ 2 * (U * U * U * U) := Nat.le_trans hs (Nat.mul_le_mul_left 2 hU14)
  have hSum : polyCost P Γ' Δ + s ≤ 29 * (U * U * U * U) := by
    have hAdd : 27 * (U * U * U * U) + 2 * (U * U * U * U) = 29 * (U * U * U * U) :=
      (Nat.add_mul 27 2 _).symm
    rw [← hAdd]; exact Nat.add_le_add hPC hs4
  have hm := Nat.mul_le_mul hn hSum
  have hR : U * (29 * (U * U * U * U)) = 29 * up5 U := by
    dsimp only [up5]; rw [Nat.mul_left_comm U 29]; simp only [Nat.mul_assoc]
  rwa [hR] at hm

/-- `applySubstSimult` on `2 * W` variables adds `≤ 6480 * up5 U` when `20 ≤ U`, `W ≤ U`, `S ≤ U`. -/
theorem applySubstSimult_le_6480_up5 {W S U : Nat} (hU : 20 ≤ U) (hW : W ≤ U) (hS : S ≤ U) :
    2 * (2 * W) * (60 * (S + 30) * (S + 30) * (S + 30)) ≤ 6480 * up5 U := by
  have h3U : S + 30 ≤ 3 * U := by omega
  have hSq : (S + 30) * (S + 30) ≤ 9 * (U * U) := by
    have hm := Nat.mul_le_mul h3U h3U
    have hre : 3 * U * (3 * U) = 9 * (U * U) := by
      rw [Nat.mul_assoc 3, Nat.mul_left_comm U 3, ← Nat.mul_assoc 3 3]
    rwa [hre] at hm
  have hCu : (S + 30) * (S + 30) * (S + 30) ≤ 27 * (U * U * U) := by
    have hm := Nat.mul_le_mul hSq h3U
    have hre : 9 * (U * U) * (3 * U) = 27 * (U * U * U) := by
      rw [Nat.mul_assoc 9, Nat.mul_left_comm (U * U) 3, ← Nat.mul_assoc 9 3, Nat.mul_assoc U]
    rwa [hre] at hm
  have h60 : 60 * (S + 30) * (S + 30) * (S + 30) ≤ 1620 * (U * U * U) := by
    have hm := Nat.mul_le_mul_left 60 hCu
    have hL : 60 * ((S + 30) * (S + 30) * (S + 30)) =
        60 * (S + 30) * (S + 30) * (S + 30) := by simp only [Nat.mul_assoc]
    have hR : 60 * (27 * (U * U * U)) = 1620 * (U * U * U) := by
      rw [← Nat.mul_assoc 60 27]
    rw [hL, hR] at hm; exact hm
  have h4W : 2 * (2 * W) ≤ 4 * U := by omega
  have hm := Nat.mul_le_mul h4W h60
  have hR : 4 * U * (1620 * (U * U * U)) = 6480 * (U * U * U * U) := by
    rw [Nat.mul_assoc 4, Nat.mul_left_comm U 1620, ← Nat.mul_assoc 4 1620]
    change 6480 * (U * (U * U * U)) = 6480 * (U * U * U * U)
    simp only [Nat.mul_assoc]
  rw [hR] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_left 6480 (Nat.le_mul_of_pos_right _ (by omega)))

/-- Substituting `substZeroInPlace u` into `t.rename Fin.succ` leaves `t.rename Fin.succ` unchanged. -/
theorem pv1Term_subst_rename_succ_inPlace {ctx : Nat} (u : PV1Term false (ctx + 1)) :
    ∀ t : PV1Term false ctx, (t.rename Fin.succ).subst (substZeroInPlace u) = t.rename Fin.succ
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1; funext j; exact pv1Term_subst_rename_succ_inPlace u (args j)

/-- Bit lookup of `prefVec v k`: agrees with `bitAt v j` for `j ≥ k` and `.bot` for `j < k`. -/
theorem bitAt_prefVec_eq {W : Nat} (v : BitVecQ W) (k j : Nat) :
    bitAt (prefVec v k) j = if k ≤ j then bitAt v j else .bot := by
  dsimp only [bitAt, prefVec]
  by_cases hj : j < W
  · simp only [hj, ↓reduceDIte]
  · simp only [hj, ↓reduceDIte, ite_self]

/-- Bit lookup of `shiftVec k (consBit .top (shiftDown (k + 1) v))` for `k < W`. -/
theorem bitAt_hiPref_eq {W k : Nat} (hkW : k < W) (v : BitVecQ W) (j : Nat) :
    bitAt (shiftVec k (consBit .top (shiftDown (k + 1) v))) j =
      if j < k then .bot else if j = k then .top else bitAt v j := by
  by_cases h1 : j < k
  · simp only [h1, ↓reduceIte]; exact bitAt_shiftVec_lt k _ h1
  · by_cases h2 : j = k
    · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
      exact bitAt_shiftVec_consBit_eq hkW .top _
    · have hgt : k + 1 + (j - (k + 1)) = j := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [← hgt, bitAt_shiftVec_consBit_gt]
      dsimp only [bitAt, truncBitVec, shiftDown]
      by_cases hj : j < W
      · have hi1 : j - (k + 1) < W - (k + 1) := by omega
        have hi2 : j - (k + 1) < W := by omega
        have hsum : j - (k + 1) + (k + 1) < W := by omega
        simp only [hi1, hi2, hsum, hgt, hj, ↓reduceDIte]
        exact congrArg v (Fin.ext (by dsimp only; omega))
      · have hi1 : ¬(j - (k + 1) < W - (k + 1)) := by omega
        simp only [hi1, hgt, hj, ↓reduceDIte]

/-- Reflexivity `qIff a a` in `G_0^*` for any atomic `a`. -/
def g0StarB_qIff_refl_atom {a : QForm} (haQF : IsQFree a = true) (haSz : qSize a = 1)
    {Γ Δ : List QForm} :
    GStarBounded 0 Γ (qIff a a :: Δ) (polyCost 1400 Γ (qIff a a :: Δ)) :=
  have hEq : (BoolForm.iff (.var 0) (.var 0)).inst ![a] = qIff a a := by
    simp only [BoolForm.iff, BoolForm.inst, qIff, Matrix.cons_val_zero]
  ((g0StarBRuleR (k := 1) ![a] (fun r => by fin_cases r; exact haQF) []
    (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide) (fun _ h => nomatch h)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq haSz)
    (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castRPoly
    (congrArg (· :: Δ) hEq)).mono (polyCost_mono (by decide) _ _)

/-- From `.neg a ∈ Γ`, derive `qIff .bot a` in `G_0^*` for any atomic `a`. -/
def g0StarB_qIff_bot_of_neg {a : QForm} (haQF : IsQFree a = true) (haSz : qSize a = 1)
    {Γ Δ : List QForm} (hNeg : .neg a ∈ Γ) :
    GStarBounded 0 Γ (qIff .bot a :: Δ) (polyCost 1400 Γ (qIff .bot a :: Δ)) :=
  have hEq : (BoolForm.iff .bot (.var 0)).inst ![a] = qIff .bot a := by
    simp only [BoolForm.iff, BoolForm.inst, qIff, Matrix.cons_val_zero]
  ((g0StarBRuleR (k := 1) ![a] (fun r => by fin_cases r; exact haQF) [.neg (.var 0)]
    (BoolForm.iff .bot (.var 0)) Γ Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl; exact hNeg)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq haSz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl; decide), by decide⟩).castRPoly
    (congrArg (· :: Δ) hEq)).mono (polyCost_mono (by decide) _ _)

/-- From `a ∈ Γ`, derive `qIff .top a` in `G_0^*` for any atomic `a`. -/
def g0StarB_qIff_top_of_pos {a : QForm} (haQF : IsQFree a = true) (haSz : qSize a = 1)
    {Γ Δ : List QForm} (hPos : a ∈ Γ) :
    GStarBounded 0 Γ (qIff .top a :: Δ) (polyCost 1400 Γ (qIff .top a :: Δ)) :=
  have hEq : (BoolForm.iff .top (.var 0)).inst ![a] = qIff .top a := by
    simp only [BoolForm.iff, BoolForm.inst, qIff, Matrix.cons_val_zero]
  ((g0StarBRuleR (k := 1) ![a] (fun r => by fin_cases r; exact haQF) [.var 0]
    (BoolForm.iff .top (.var 0)) Γ Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl; exact hPos)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq haSz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl; decide), by decide⟩).castRPoly
    (congrArg (· :: Δ) hEq)).mono (polyCost_mono (by decide) _ _)

/-- Bundled fixed context and uniform `U`-budget invariants for binary-doubling `Σ^b_1-IND`. -/
structure IndCtx where
  ctx : Nat
  m : Fin ctx → Nat
  env : ∀ i : Fin ctx, BitVecQ (m i)
  hA : ∀ i, BitVecAtom (env i)
  M' : Nat
  hM' : maxBitBound m ≤ M'
  φ : BussForm (ctx + 1)
  hφ : IsSigma1b φ = true
  t : PV1Term false ctx
  W : Nat
  hW : W = termWidth m t
  hWLe : W ≤ M'
  bT : Nat
  bQ : Nat
  hEnvQ : envMaxFVar m env ≤ bQ
  Γ' : List QForm
  Δ' : List QForm
  hΓ' : allSigOrPi 1 Γ' = true
  hΔ' : allSigOrPi 1 Δ' = true
  hDefQF : (compileTerm QCircuit.empty m env t).circuit.inputsQFree = true
  Γ1 : List QForm
  hΓ1Def : Γ1 = circuitDefList (compileTerm QCircuit.empty m env t).circuit bT ++ Γ'
  hMaxΓ1 : listMaxFVar Γ1 ≤ bQ
  hMaxΔ' : listMaxFVar Δ' ≤ bQ
  U : Nat
  hU20 : 20 ≤ U
  hWU : W + 1 ≤ U
  hSeqU : seqSize Γ1 Δ' + 2 * ((W + 1) * (16 * (W + 1) + 30)) +
      4 * (formSizePoly φ).eval M' + 3 * (formSizePoly (.le (.var 0) (t.rename Fin.succ))).eval M' +
      2 * (formSizePoly (φ.subst (substZeroInPlace (succTerm (.var 0))))).eval M' +
      2 * (formSizePoly (.le (succTerm (.var 0)) (t.rename Fin.succ))).eval M' + 60 ≤ U
  hSuccStepU : (W + 3) * (3000 * (W + 1) + 12000) ≤ U
  hMidLeU : 2 * (midLeTOfHiPoly t).eval M' + 60 ≤ U
  hHiPrefU : (hiPrefLeTPoly t).eval M' ≤ U
  hConsEqU : (consBitVecEquivPoly φ 1400).eval M' ≤ U
  hLeSubstU : 2 * (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0)))
      succBitOraclePoly (.var 0) (t.rename Fin.succ)).eval M' + 60 ≤ U
  hPhiSubstU : (substEquivPoly (substZeroInPlace (succTerm (.var 0))) succBitOraclePoly φ).eval M' ≤ U

/-- Bit-bound monotonicity `maxBitBound (consBounds ic.W ic.m) ≤ ic.M'`. -/
theorem IndCtx.hMW (ic : IndCtx) : maxBitBound (consBounds ic.W ic.m) ≤ ic.M' :=
  Nat.le_trans (maxBitBound_consBounds_le ic.W ic.m) (Nat.max_le.mpr ⟨ic.hWLe, ic.hM'⟩)

/-- Stronger width margin `4 * (ic.W + 1) + 10 ≤ ic.U` directly implied by `ic.hSeqU`. -/
theorem IndCtx.h4WU (ic : IndCtx) : 4 * (ic.W + 1) + 10 ≤ ic.U := by
  have h1 : (ic.W + 1) * 30 ≤ (ic.W + 1) * (16 * (ic.W + 1) + 30) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 := ic.hSeqU
  omega

/-- Every formula in `ic.Γ1` lies in `Σ^q_1 ∪ Π^q_1`. -/
theorem IndCtx.hAllΓ1 (ic : IndCtx) : allSigOrPi 1 ic.Γ1 = true := by
  rw [ic.hΓ1Def]
  exact allSigOrPi1_append
    (allSigOrPi1_of_forall_isQFree fun f hf =>
      isQFree_mem_circuitDefListAux ic.bT ic.hDefQF f hf) ic.hΓ'

/-- Every atomic instance `indPhi ic.m ic.env ic.φ v` has rank `Σ^q_1`. -/
theorem IndCtx.hSigPhi (ic : IndCtx) {v : BitVecQ ic.W} (hv : BitVecAtom v) :
    IsSigmaQ 1 (indPhi ic.m ic.env ic.φ v) = true :=
  (rank_translateBussFormPol ic.φ (consBounds ic.W ic.m) (consBitVec v ic.env)
    (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec hv ic.hA i))).1 ic.hφ

/-- Every atomic guard `indLe ic.m ic.env ic.t v` has rank `Σ^q_1`. -/
theorem IndCtx.hSigLe (ic : IndCtx) {v : BitVecQ ic.W} (hv : BitVecAtom v) :
    IsSigmaQ 1 (indLe ic.m ic.env ic.t v) = true := by
  dsimp only [indLe]
  exact (rank_translateBussFormPol (.le (.var 0) (ic.t.rename Fin.succ))
    (consBounds ic.W ic.m) (consBitVec v ic.env)
    (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec hv ic.hA i))).1 rfl

/-- Size bound for `indPhi ic.m ic.env ic.φ v` under any atomic `v`. -/
theorem IndCtx.qSize_indPhi (ic : IndCtx) {v : BitVecQ ic.W} (hv : BitVecAtom v) :
    qSize (indPhi ic.m ic.env ic.φ v) ≤ (formSizePoly ic.φ).eval ic.M' :=
  qSize_translateBussFormPol_atom_le true (consBitVec v ic.env) (bitVecAtom_consBitVec hv ic.hA)
    ic.hMW ic.φ

/-- Size bound for `indLe ic.m ic.env ic.t v` under any atomic `v`. -/
theorem IndCtx.qSize_indLe (ic : IndCtx) {v : BitVecQ ic.W} (hv : BitVecAtom v) :
    qSize (indLe ic.m ic.env ic.t v) ≤
      (formSizePoly (.le (.var 0) (ic.t.rename Fin.succ))).eval ic.M' :=
  qSize_translateBussFormPol_atom_le true (consBitVec v ic.env) (bitVecAtom_consBitVec hv ic.hA)
    ic.hMW (.le (.var 0) (ic.t.rename Fin.succ))

/-- Antecedent of the level-`k` binary-doubling induction invariant sequent. -/
def IndCtx.Γk (ic : IndCtx) (k : Nat) : List QForm :=
  indSuccs ic.bQ ic.W k ++
    (indLe ic.m ic.env ic.t (shiftVec k (bvFVars (ic.bQ + ic.W) ic.W)) ::
      indPhi ic.m ic.env ic.φ (shiftVec k (bvFVars ic.bQ ic.W)) :: ic.Γ1)

/-- Succedent of the level-`k` binary-doubling induction invariant sequent. -/
def IndCtx.Δk (ic : IndCtx) (k : Nat) : List QForm :=
  indPhi ic.m ic.env ic.φ (shiftVec k (bvFVars (ic.bQ + ic.W) ic.W)) :: ic.Δ'

/-- Every formula in `ic.Γk k` lies in `Σ^q_1 ∪ Π^q_1`. -/
theorem IndCtx.hAllΓk (ic : IndCtx) (k : Nat) : allSigOrPi 1 (ic.Γk k) = true := by
  have hS := allSigOrPi1_of_forall_isQFree (bvSuccBit_accum_spec
    (bitVecAtom_truncBitVec (bitVecAtom_bvFVars ic.bQ ic.W) (ic.W - k))
    (bitVecAtom_truncBitVec (bitVecAtom_bvFVars (ic.bQ + ic.W) ic.W) (ic.W - k))
    (ic.W - k + 1)).1
  exact allSigOrPi1_append hS
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe (bitVecAtom_shiftVec k (bitVecAtom_bvFVars _ _))))
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi (bitVecAtom_shiftVec k (bitVecAtom_bvFVars _ _))))
        ic.hAllΓ1))

/-- Every formula in `ic.Δk k` lies in `Σ^q_1 ∪ Π^q_1`. -/
theorem IndCtx.hAllΔk (ic : IndCtx) (k : Nat) : allSigOrPi 1 (ic.Δk k) = true :=
  allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi (bitVecAtom_shiftVec k (bitVecAtom_bvFVars _ _))))
    ic.hΔ'

/-- Uniform `qListSize` bound for any `bvSuccBit` accumulator at level `k`. -/
theorem IndCtx.hSuccSz (ic : IndCtx) {u₁ u₂ : BitVecQ ic.W}
    (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂) (k : Nat) :
    qListSize (accumList (bvSuccBit (truncBitVec u₁ (ic.W - k)) (truncBitVec u₂ (ic.W - k)))
      (ic.W - k + 1)) ≤ (ic.W + 1) * (16 * (ic.W + 1) + 30) := by
  have h1 := (bvSuccBit_accum_spec (bitVecAtom_truncBitVec hu₁ (ic.W - k))
    (bitVecAtom_truncBitVec hu₂ (ic.W - k)) (ic.W - k + 1)).2
  exact Nat.le_trans h1 (Nat.mul_le_mul (by omega) (by omega))

/-- Sequent size bound `seqSize (ic.Γk k) (ic.Δk k) ≤ ic.U`. -/
theorem IndCtx.hSeqΓk (ic : IndCtx) (k : Nat) : seqSize (ic.Γk k) (ic.Δk k) ≤ ic.U := by
  have hS := ic.hSuccSz (bitVecAtom_bvFVars ic.bQ ic.W) (bitVecAtom_bvFVars (ic.bQ + ic.W) ic.W) k
  have hLe := ic.qSize_indLe (bitVecAtom_shiftVec k (bitVecAtom_bvFVars (ic.bQ + ic.W) ic.W))
  have hP0 := ic.qSize_indPhi (bitVecAtom_shiftVec k (bitVecAtom_bvFVars ic.bQ ic.W))
  have hP1 := ic.qSize_indPhi (bitVecAtom_shiftVec k (bitVecAtom_bvFVars (ic.bQ + ic.W) ic.W))
  have hU := ic.hSeqU
  simp only [IndCtx.Γk, IndCtx.Δk, indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢
  omega

/-- Level-0 (`k = 0`) base handle for binary-doubling `Σ^b_1-IND` inside `GDAGState`,
translating the single-step induction premise `dStep` across `bvSuccBit q0 q1`. -/
def gDagState_indBase (ic : IndCtx) (st : GDAGState) (PStep : Nat) (hPStep : PStep ≤ ic.U)
    (dStep : GDAGBounded 1
      (translateLePol true (consBounds ic.W ic.m) (consBitVec (bvFVars ic.bQ ic.W) ic.env)
        (succTerm (.var 0)) (ic.t.rename Fin.succ) ::
        indPhi ic.m ic.env ic.φ (bvFVars ic.bQ ic.W) :: ic.Γ')
      (translateBussFormPol true (consBounds ic.W ic.m) (consBitVec (bvFVars ic.bQ ic.W) ic.env)
        (ic.φ.subst (substZeroInPlace (succTerm (.var 0)))) :: ic.Δ')
      (polyCost PStep
        (translateLePol true (consBounds ic.W ic.m) (consBitVec (bvFVars ic.bQ ic.W) ic.env)
          (succTerm (.var 0)) (ic.t.rename Fin.succ) ::
          indPhi ic.m ic.env ic.φ (bvFVars ic.bQ ic.W) :: ic.Γ')
        (translateBussFormPol true (consBounds ic.W ic.m) (consBitVec (bvFVars ic.bQ ic.W) ic.env)
          (ic.φ.subst (substZeroInPlace (succTerm (.var 0)))) :: ic.Δ'))) :
    GDAGStep st (ic.Γk 0) (ic.Δk 0) (15000 * up5 ic.U) := by
  let q0 := bvFVars ic.bQ ic.W
  let q1 := bvFVars (ic.bQ + ic.W) ic.W
  have hq0 : BitVecAtom q0 := bitVecAtom_bvFVars ic.bQ ic.W
  have hq1 : BitVecAtom q1 := bitVecAtom_bvFVars (ic.bQ + ic.W) ic.W
  let leSucc := translateLePol true (consBounds ic.W ic.m) (consBitVec q0 ic.env)
    (succTerm (.var 0)) (ic.t.rename Fin.succ)
  let phiSucc := translateBussFormPol true (consBounds ic.W ic.m) (consBitVec q0 ic.env)
    (ic.φ.subst (substZeroInPlace (succTerm (.var 0))))
  have hSigLeS : IsSigmaQ 1 leSucc = true := by
    dsimp only [leSucc]
    exact (rank_translateBussFormPol (.le (succTerm (.var 0)) (ic.t.rename Fin.succ))
      (consBounds ic.W ic.m) (consBitVec q0 ic.env)
      (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec hq0 ic.hA i))).1 rfl
  have hSigPhiS : IsSigmaQ 1 phiSucc = true :=
    (rank_translateBussFormPol (ic.φ.subst (substZeroInPlace (succTerm (.var 0))))
      (consBounds ic.W ic.m) (consBitVec q0 ic.env)
      (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec hq0 ic.hA i))).1
      ((isSigma1b_subst _ ic.φ).trans ic.hφ)
  have hSzLeS : qSize leSucc ≤
      (formSizePoly (.le (succTerm (.var 0)) (ic.t.rename Fin.succ))).eval ic.M' :=
    qSize_translateBussFormPol_atom_le true (consBitVec q0 ic.env) (bitVecAtom_consBitVec hq0 ic.hA)
      ic.hMW (.le (succTerm (.var 0)) (ic.t.rename Fin.succ))
  have hSzPhiS : qSize phiSucc ≤
      (formSizePoly (ic.φ.subst (substZeroInPlace (succTerm (.var 0))))).eval ic.M' :=
    qSize_translateBussFormPol_atom_le true (consBitVec q0 ic.env) (bitVecAtom_consBitVec hq0 ic.hA)
      ic.hMW (ic.φ.subst (substZeroInPlace (succTerm (.var 0))))
  have hShift0 : shiftVec 0 q0 = q0 := shiftVec_zero q0
  have hShift1 : shiftVec 0 q1 = q1 := shiftVec_zero q1
  have hSucc0 : indSuccs ic.bQ ic.W 0 = accumList (bvSuccBit q0 q1) (ic.W + 1) := by
    dsimp only [indSuccs, q0, q1]
    change accumList (bvSuccBit (truncBitVec q0 ic.W) (truncBitVec q1 ic.W)) (ic.W + 1) = _
    rw [truncBitVec_self q0, truncBitVec_self q1]
  have hΓ0Eq : ic.Γk 0 = indSuccs ic.bQ ic.W 0 ++
      (indLe ic.m ic.env ic.t q1 :: indPhi ic.m ic.env ic.φ q0 :: ic.Γ1) := by
    dsimp only [IndCtx.Γk, q0, q1]; rw [hShift0, hShift1]
  have hΔ0Eq : ic.Δk 0 = indPhi ic.m ic.env ic.φ q1 :: ic.Δ' := by
    dsimp only [IndCtx.Δk, q1]; rw [hShift1]
  have hAllΓ0 : allSigOrPi 1 (ic.Γk 0) = true := ic.hAllΓk 0
  have hAllΔ0 : allSigOrPi 1 (ic.Δk 0) = true := ic.hAllΔk 0
  have hDefAll : allSigOrPi 1 (circuitDefList (compileTerm QCircuit.empty ic.m ic.env ic.t).circuit ic.bT) = true :=
    allSigOrPi1_of_forall_isQFree fun f hf => isQFree_mem_circuitDefListAux ic.bT ic.hDefQF f hf
  have hSuccAll : allSigOrPi 1 (indSuccs ic.bQ ic.W 0) = true :=
    allSigOrPi1_of_forall_isQFree (bvSuccBit_accum_spec
      (bitVecAtom_truncBitVec hq0 _) (bitVecAtom_truncBitVec hq1 _) _).1
  let s1 := st.appendBounded dStep
  let s2 := s1.state.weakenAtL [leSucc] (indSuccs ic.bQ ic.W 0 ++ [indLe ic.m ic.env ic.t q1])
    (indPhi ic.m ic.env ic.φ q0 :: ic.Γ') (phiSucc :: ic.Δ')
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLeS) rfl)
    (allSigOrPi1_append hSuccAll (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hq1)) rfl))
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hq0)) ic.hΓ')
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigPhiS) ic.hΔ') s1.handle
  have hΓMid : [leSucc] ++ ((indSuccs ic.bQ ic.W 0 ++ [indLe ic.m ic.env ic.t q1]) ++
      (indPhi ic.m ic.env ic.φ q0 :: ic.Γ')) =
      (leSucc :: indSuccs ic.bQ ic.W 0 ++ [indLe ic.m ic.env ic.t q1, indPhi ic.m ic.env ic.φ q0]) ++ ic.Γ' := by
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  let hd2 := s2.handle.castL hΓMid
  let s3 := s2.state.weakenAtL
    (leSucc :: indSuccs ic.bQ ic.W 0 ++ [indLe ic.m ic.env ic.t q1, indPhi ic.m ic.env ic.φ q0])
    (circuitDefList (compileTerm QCircuit.empty ic.m ic.env ic.t).circuit ic.bT) ic.Γ'
    (phiSucc :: ic.Δ')
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLeS)
      (allSigOrPi1_append hSuccAll
        (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hq1))
          (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hq0)) rfl))))
    hDefAll ic.hΓ' (allSigOrPi1_cons (isSigOrPi_of_sig' hSigPhiS) ic.hΔ') hd2
  have hΓStep : (leSucc :: indSuccs ic.bQ ic.W 0 ++ [indLe ic.m ic.env ic.t q1, indPhi ic.m ic.env ic.φ q0]) ++
      (circuitDefList (compileTerm QCircuit.empty ic.m ic.env ic.t).circuit ic.bT ++ ic.Γ') =
      leSucc :: ic.Γk 0 := by
    rw [hΓ0Eq, ic.hΓ1Def]; simp only [List.cons_append, List.nil_append, List.append_assoc]
  let hd3 := s3.handle.castL hΓStep
  let s4 := s3.state.weakenR (indPhi ic.m ic.env ic.φ q1) (isSigOrPi_of_sig' (ic.hSigPhi hq1))
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLeS) hAllΓ0)
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigPhiS) ic.hΔ') hd3
  let s5 := s4.state.exchangeR (Δ₁ := []) (indPhi ic.m ic.env ic.φ q1) phiSucc
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLeS) hAllΓ0)
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigPhiS) (hΔ0Eq ▸ hAllΔ0)) s4.handle
  let hdStep : GDAGHandle s5.state (leSucc :: ic.Γk 0) (phiSucc :: ic.Δk 0) :=
    s5.handle.castR (by rw [hΔ0Eq]; exact List.nil_append _)
  let oSucc := succOracle_of_bvSuccBit ic.env ic.hA ic.hM' ic.hWLe q0 q1 hq0 hq1 (Γ := ic.Γk 0)
    (fun j hj => by
      rw [hΓ0Eq, hSucc0]; exact List.mem_append_left _ (mem_accumList_of_lt _ hj))
  have hRenSub : (ic.t.rename Fin.succ).subst (substZeroInPlace (succTerm (.var 0))) =
      ic.t.rename Fin.succ := pv1Term_subst_rename_succ_inPlace _ ic.t
  have hVarSub : (PV1Term.var (b := false) (0 : Fin (ic.ctx + 1))).subst
      (substZeroInPlace (succTerm (.var 0))) = succTerm (.var 0) := rfl
  have hLeMem : indLe ic.m ic.env ic.t q1 ∈ ic.Γk 0 := by
    rw [hΓ0Eq]; exact List.mem_append_right _ List.mem_cons_self
  let dLeRaw := (g1StarB_le_subst_equiv (consBitVec q1 ic.env) (consBitVec q0 ic.env)
    (bitVecAtom_consBitVec hq1 ic.hA) (bitVecAtom_consBitVec hq0 ic.hA) ic.hMW ic.hMW
    (.var 0) (ic.t.rename Fin.succ) (Δ := phiSucc :: ic.Δk 0) oSucc).2
  have hLeEq : translateLePol true (consBounds ic.W ic.m) (consBitVec q0 ic.env)
      ((PV1Term.var (b := false) (0 : Fin (ic.ctx + 1))).subst
        (substZeroInPlace (succTerm (.var 0))))
      ((ic.t.rename Fin.succ).subst (substZeroInPlace (succTerm (.var 0)))) = leSucc := by
    rw [hVarSub, hRenSub]
  let dLeCast : GStarBounded 1 (indLe ic.m ic.env ic.t q1 :: ic.Γk 0) (leSucc :: phiSucc :: ic.Δk 0)
      (polyCost ((leSubstEquivPoly (substZeroInPlace (succTerm (.var 0)))
        succBitOraclePoly (.var 0) (ic.t.rename Fin.succ)).eval ic.M')
        (indLe ic.m ic.env ic.t q1 :: ic.Γk 0) (leSucc :: phiSucc :: ic.Δk 0)) :=
    (dLeRaw.castHeadR' hLeEq).mono (by rw [hLeEq]; exact Nat.le_refl _)
  let dLe := gStarB_absorbHeadL hLeMem dLeCast
  let s6 := s5.state.appendGStarB hAllΓ0
    (allSigOrPi1_cons (isSigOrPi_of_sig' hSigLeS) (allSigOrPi1_cons (isSigOrPi_of_sig' hSigPhiS) hAllΔ0))
    dLe
  let s7 := s6.state.cutSig1 leSucc hAllΓ0 (allSigOrPi1_cons (isSigOrPi_of_sig' hSigPhiS) hAllΔ0)
    hSigLeS s6.handle (hdStep.lift s6.ext)
  let dPhi := (g1StarB_translate_subst_equiv (substZeroInPlace (succTerm (.var 0)))
    succBitOraclePoly ic.φ ic.hφ (consBitVec q1 ic.env) (consBitVec q0 ic.env)
    (bitVecAtom_consBitVec hq1 ic.hA) (bitVecAtom_consBitVec hq0 ic.hA)
    ic.hMW ic.hMW (Γ := ic.Γk 0) (Δ := ic.Δ') oSucc).1
  let dPhi' : GStarBounded 1 (phiSucc :: ic.Γk 0) (ic.Δk 0)
      (polyCost ((substEquivPoly (substZeroInPlace (succTerm (.var 0)))
        succBitOraclePoly ic.φ).eval ic.M') (phiSucc :: ic.Γk 0) (ic.Δk 0)) :=
    (dPhi.castR (by rw [hΔ0Eq]; rfl)).mono (by rw [hΔ0Eq]; exact Nat.le_refl _)
  let s8 := s7.state.appendGStarB (allSigOrPi1_cons (isSigOrPi_of_sig' hSigPhiS) hAllΓ0) hAllΔ0 dPhi'
  let s9 := s8.state.cutSig1 phiSucc hAllΓ0 hAllΔ0 hSigPhiS (s7.handle.lift s8.ext) s8.handle
  have hDefAdd : qListSize (circuitDefList (compileTerm QCircuit.empty ic.m ic.env ic.t).circuit ic.bT) +
      qListSize ic.Γ' = qListSize ic.Γ1 := by
    rw [ic.hΓ1Def, qListSize_append]
  have hDefLen : (circuitDefList (compileTerm QCircuit.empty ic.m ic.env ic.t).circuit ic.bT).length ≤
      ic.U := by
    have hL := length_le_qListSize (circuitDefList (compileTerm QCircuit.empty ic.m ic.env ic.t).circuit ic.bT)
    have hU := ic.hSeqU; simp only [seqSize] at hU; omega
  have hSuccSz0 := ic.hSuccSz hq0 hq1 0
  dsimp only [q0, q1] at hSuccSz0
  have hP0Sz := ic.qSize_indPhi hq0
  have hP1Sz := ic.qSize_indPhi hq1
  have hLe1Sz := ic.qSize_indLe hq1
  have hU := ic.hSeqU
  have h4W := ic.h4WU
  have hb1 : polyCost PStep (leSucc :: indPhi ic.m ic.env ic.φ q0 :: ic.Γ') (phiSucc :: ic.Δ') ≤
      27 * up5 ic.U :=
    polyCost_le_27_up5 ic.hU20 hPStep (by simp only [seqSize, qListSize] at hU ⊢; omega)
  have hb2 : (indSuccs ic.bQ ic.W 0 ++ [indLe ic.m ic.env ic.t q1]).length *
      (([leSucc].length + 1) *
        (qListSize (indSuccs ic.bQ ic.W 0 ++ [indLe ic.m ic.env ic.t q1]) +
          seqSize ([leSucc] ++ (indPhi ic.m ic.env ic.φ q0 :: ic.Γ')) (phiSucc :: ic.Δ'))) ≤
      up5 ic.U :=
    weakenAtL_le_up5 ic.hU20
      (by simp only [indSuccs, List.length_append, accumList_length, List.length_singleton]; omega)
      (by simp only [List.length_singleton]; have := ic.hU20; omega)
      (by simp only [indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hb3 : (circuitDefList (compileTerm QCircuit.empty ic.m ic.env ic.t).circuit ic.bT).length *
      (((leSucc :: indSuccs ic.bQ ic.W 0 ++ [indLe ic.m ic.env ic.t q1, indPhi ic.m ic.env ic.φ q0]).length + 1) *
        (qListSize (circuitDefList (compileTerm QCircuit.empty ic.m ic.env ic.t).circuit ic.bT) +
          seqSize ((leSucc :: indSuccs ic.bQ ic.W 0 ++
              [indLe ic.m ic.env ic.t q1, indPhi ic.m ic.env ic.φ q0]) ++ ic.Γ')
            (phiSucc :: ic.Δ'))) ≤ up5 ic.U :=
    weakenAtL_le_up5 ic.hU20 hDefLen
      (by
        simp only [indSuccs, List.cons_append, List.length_cons, List.length_append,
          accumList_length, List.length_nil]
        omega)
      (by simp only [indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hb4 : seqSize (leSucc :: ic.Γk 0) (indPhi ic.m ic.env ic.φ q1 :: phiSucc :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by rw [hΓ0Eq]; simp only [indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hb5 : seqSize (leSucc :: ic.Γk 0) ([] ++ phiSucc :: indPhi ic.m ic.env ic.φ q1 :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by
      rw [hΓ0Eq]; simp only [List.nil_append, indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hb6 : polyCost (2 * (leSubstEquivPoly (substZeroInPlace (succTerm (.var 0)))
        succBitOraclePoly (.var 0) (ic.t.rename Fin.succ)).eval ic.M' + 60)
      (ic.Γk 0) (leSucc :: phiSucc :: ic.Δk 0) ≤ 27 * up5 ic.U :=
    polyCost_le_27_up5 ic.hU20 ic.hLeSubstU
      (by rw [hΓ0Eq, hΔ0Eq]; simp only [indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hb7 : seqSize (ic.Γk 0) (phiSucc :: ic.Δk 0) ≤ up5 ic.U :=
    le_up5 ic.hU20 (by rw [hΓ0Eq, hΔ0Eq]; simp only [indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hb8 : polyCost ((substEquivPoly (substZeroInPlace (succTerm (.var 0)))
        succBitOraclePoly ic.φ).eval ic.M') (phiSucc :: ic.Γk 0) (ic.Δk 0) ≤ 27 * up5 ic.U :=
    polyCost_le_27_up5 ic.hU20 ic.hPhiSubstU
      (by rw [hΓ0Eq, hΔ0Eq]; simp only [indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hb9 : seqSize (ic.Γk 0) (ic.Δk 0) ≤ up5 ic.U := le_up5 ic.hU20 (ic.hSeqΓk 0)
  have hExt : st.Extends s9.state :=
    s1.ext.trans (s2.ext.trans (s3.ext.trans (s4.ext.trans
      (s5.ext.trans (s6.ext.trans (s7.ext.trans (s8.ext.trans s9.ext)))))))
  refine ⟨s9.state, hExt, s9.handle, ?_⟩
  have h1 : s1.state.size ≤ st.size + 27 * up5 ic.U :=
    Nat.le_trans s1.size_le (Nat.add_le_add_left hb1 st.size)
  have h2 := chain_sz h1 s2.size_le (by simpa only [Nat.one_mul] using hb2 : _ ≤ 1 * up5 ic.U)
  have h3 := chain_sz h2 s3.size_le (by simpa only [Nat.one_mul] using hb3 : _ ≤ 1 * up5 ic.U)
  have h4 := chain_sz h3 s4.size_le (by simpa only [Nat.one_mul] using hb4 : _ ≤ 1 * up5 ic.U)
  have h5 := chain_sz h4 s5.size_le (by simpa only [Nat.one_mul] using hb5 : _ ≤ 1 * up5 ic.U)
  have h6 := chain_sz h5 s6.size_le hb6
  have h7 := chain_sz h6 s7.size_le (by simpa only [Nat.one_mul] using hb7 : _ ≤ 1 * up5 ic.U)
  have h8 := chain_sz h7 s8.size_le hb8
  have h9 := chain_sz h8 s9.size_le (by simpa only [Nat.one_mul] using hb9 : _ ≤ 1 * up5 ic.U)
  exact Nat.le_trans h9 (Nat.add_le_add_left (Nat.mul_le_mul_right (up5 ic.U) (by decide)) st.size)

/-- Binary doubling step (`k ↦ k + 1` for `k + 1 < W`) inside `GDAGState`:
invokes `applySubstSimult` TWICE on the level-`k` handle `hdK` (zero proof-DAG duplication),
discharges the two bit-level successor prefixes via `cutQFreeAccumL` (`botTop` and `topBot`),
bridges `mid ≤ t` from `hi ≤ t` via `g1StarB_mid_le_t_of_hi`, and cuts `indPhi mid`. -/
def gDagState_indDoubleStep (ic : IndCtx) (st : GDAGState) (k : Nat) (hk1 : k + 1 < ic.W)
    (hdK : GDAGHandle st (ic.Γk k) (ic.Δk k)) :
    GDAGStep st (ic.Γk (k + 1)) (ic.Δk (k + 1)) (15000 * up5 ic.U) := by
  let q0 := bvFVars ic.bQ ic.W
  let q1 := bvFVars (ic.bQ + ic.W) ic.W
  have hq0 : BitVecAtom q0 := bitVecAtom_bvFVars ic.bQ ic.W
  have hq1 : BitVecAtom q1 := bitVecAtom_bvFVars (ic.bQ + ic.W) ic.W
  let uLo := consBit .bot q0
  let uMid := consBit .top q0
  let uHi := consBit .bot q1
  have huLo : BitVecAtom uLo := bitVecAtom_consBit rfl rfl hq0
  have huMid : BitVecAtom uMid := bitVecAtom_consBit rfl rfl hq0
  have huHi : BitVecAtom uHi := bitVecAtom_consBit rfl rfl hq1
  let mid := shiftVec k uMid
  let loNext := shiftVec (k + 1) q0
  let hiNext := shiftVec (k + 1) q1
  have hMid : BitVecAtom mid := bitVecAtom_shiftVec k huMid
  have hLoNext : BitVecAtom loNext := bitVecAtom_shiftVec (k + 1) hq0
  have hHiNext : BitVecAtom hiNext := bitVecAtom_shiftVec (k + 1) hq1
  have hShLo : shiftVec k uLo = loNext := shiftVec_consBit_bot k q0
  have hShHi : shiftVec k uHi = hiNext := shiftVec_consBit_bot k q1
  let succsNext := indSuccs ic.bQ ic.W (k + 1)
  let fSucc1 := bvSuccBit (truncBitVec uLo (ic.W - k)) (truncBitVec uMid (ic.W - k))
  let fSucc2 := bvSuccBit (truncBitVec uMid (ic.W - k)) (truncBitVec uHi (ic.W - k))
  let succs1 := accumList fSucc1 (ic.W - k + 1)
  let succs2 := accumList fSucc2 (ic.W - k + 1)
  have hQF1 : ∀ j < ic.W - k + 1, IsQFree (fSucc1 j) = true := fun j hj =>
    (bvSuccBit_accum_spec (bitVecAtom_truncBitVec huLo _) (bitVecAtom_truncBitVec huMid _) _).1 _
      (mem_accumList_of_lt _ hj)
  have hQF2 : ∀ j < ic.W - k + 1, IsQFree (fSucc2 j) = true := fun j hj =>
    (bvSuccBit_accum_spec (bitVecAtom_truncBitVec huMid _) (bitVecAtom_truncBitVec huHi _) _).1 _
      (mem_accumList_of_lt _ hj)
  have hAllS1 : allSigOrPi 1 succs1 = true :=
    allSigOrPi1_of_forall_isQFree
      (bvSuccBit_accum_spec (bitVecAtom_truncBitVec huLo _) (bitVecAtom_truncBitVec huMid _) _).1
  have hAllS2 : allSigOrPi 1 succs2 = true :=
    allSigOrPi1_of_forall_isQFree
      (bvSuccBit_accum_spec (bitVecAtom_truncBitVec huMid _) (bitVecAtom_truncBitVec huHi _) _).1
  have hAllSN : allSigOrPi 1 succsNext = true :=
    allSigOrPi1_of_forall_isQFree (bvSuccBit_accum_spec
      (bitVecAtom_truncBitVec hq0 _) (bitVecAtom_truncBitVec hq1 _) _).1
  have hAllΓN : allSigOrPi 1 (ic.Γk (k + 1)) = true := ic.hAllΓk (k + 1)
  have hAllΔN : allSigOrPi 1 (ic.Δk (k + 1)) = true := ic.hAllΔk (k + 1)
  have hPV := pairVars_spec ic.bQ ic.W
  let PBit := (ic.W + 3) * (3000 * (ic.W + 1) + 12000)
  -- First half: substitute `(q0, q1) ↦ (uLo, uMid)` to get `Γk (k+1) ⊢ indPhi mid :: Δk (k+1)`.
  let sA1 := st.applySubstSimult (pairVars ic.bQ ic.W) (pairSubst ic.bQ ic.W uLo uMid)
    (ic.hAllΓk k) (ic.hAllΔk k) hPV.2 (fun v _ => pairSubst_atom huLo huMid v)
    (fun u hu => pairSubst_outside ic.bQ ic.W uLo uMid u hu) hdK
  have hMapΓA : (ic.Γk k).map (substFVar (pairSubst ic.bQ ic.W uLo uMid)) =
      (succs1 ++ [indLe ic.m ic.env ic.t mid]) ++ (indPhi ic.m ic.env ic.φ loNext :: ic.Γ1) := by
    dsimp only [IndCtx.Γk]
    rw [List.map_append, List.map_cons, List.map_cons,
      map_substFVar_indSuccs, substFVar_indLe_hi ic.env ic.hA ic.t k uLo uMid huLo huMid ic.hEnvQ,
      substFVar_indPhi_lo ic.env ic.hA ic.φ k uLo uMid huLo huMid ic.hEnvQ,
      map_substFVar_pairSubst_eq_self ic.bQ ic.W uLo uMid ic.hMaxΓ1, hShLo]
    simp only [List.append_assoc, List.singleton_append]; rfl
  have hMapΔA : (ic.Δk k).map (substFVar (pairSubst ic.bQ ic.W uLo uMid)) =
      indPhi ic.m ic.env ic.φ mid :: ic.Δ' := by
    dsimp only [IndCtx.Δk]
    rw [List.map_cons, substFVar_indPhi_hi ic.env ic.hA ic.φ k uLo uMid huLo huMid ic.hEnvQ,
      map_substFVar_pairSubst_eq_self ic.bQ ic.W uLo uMid ic.hMaxΔ']
  let hdA1 := (sA1.handle.castL hMapΓA).castR hMapΔA
  let sA2 := sA1.state.weakenAtL (succs1 ++ [indLe ic.m ic.env ic.t mid])
    (succsNext ++ [indLe ic.m ic.env ic.t hiNext])
    (indPhi ic.m ic.env ic.φ loNext :: ic.Γ1) (indPhi ic.m ic.env ic.φ mid :: ic.Δ')
    (allSigOrPi1_append hAllS1 (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hMid)) rfl))
    (allSigOrPi1_append hAllSN (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hHiNext)) rfl))
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hLoNext)) ic.hAllΓ1)
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid)) ic.hΔ') hdA1
  have hΓA2 : (succs1 ++ [indLe ic.m ic.env ic.t mid]) ++
      ((succsNext ++ [indLe ic.m ic.env ic.t hiNext]) ++ (indPhi ic.m ic.env ic.φ loNext :: ic.Γ1)) =
      succs1 ++ (indLe ic.m ic.env ic.t mid :: ic.Γk (k + 1)) := by
    dsimp only [IndCtx.Γk, succsNext, loNext, hiNext, q0, q1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let hdA2 := sA2.handle.castL hΓA2
  let sA3 := sA2.state.cutQFreeAccumL fSucc1 PBit
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hMid)) hAllΓN)
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid)) ic.hΔ') (ic.W - k + 1) hQF1
    (fun j hj pre =>
      (g0StarB_bvSuccBit_botTop (L := ic.W - k) (by omega) (by omega) hq0 j
        (Γ := pre ++ (indLe ic.m ic.env ic.t mid :: ic.Γk (k + 1)))
        (Δ := indPhi ic.m ic.env ic.φ mid :: ic.Δ')).mono
        (polyCost_mono (Nat.mul_le_mul (by omega) (by omega)) _ _))
    hdA2
  have hLeHiMem : indLe ic.m ic.env ic.t hiNext ∈ ic.Γk (k + 1) := by
    dsimp only [IndCtx.Γk, hiNext, q1]; exact List.mem_append_right _ List.mem_cons_self
  let dMidLeRaw := g1StarB_mid_le_t_of_hi ic.env ic.hA ic.hM' ic.t (k := k) ic.hW ic.hWLe (by omega)
    q0 q1 hq0 hq1 (Γ := ic.Γk (k + 1)) (Δ := indPhi ic.m ic.env ic.φ mid :: ic.Δ')
    (fun j hj => by dsimp only [IndCtx.Γk, indSuccs, q0, q1]; exact List.mem_append_left _ (mem_accumList_of_lt _ hj))
  let dMidLe := gStarB_absorbHeadL hLeHiMem dMidLeRaw
  let sA4 := sA3.state.appendGStarB hAllΓN
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hMid))
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid)) ic.hΔ')) dMidLe
  let sA5 := sA4.state.cutSig1 (indLe ic.m ic.env ic.t mid) hAllΓN
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid)) ic.hΔ') (ic.hSigLe hMid)
    sA4.handle (sA3.handle.lift sA4.ext)
  let sA6 := sA5.state.weakenR (indPhi ic.m ic.env ic.φ hiNext) (isSigOrPi_of_sig' (ic.hSigPhi hHiNext))
    hAllΓN (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid)) ic.hΔ') sA5.handle
  let sA7 := sA6.state.exchangeR (Δ₁ := []) (indPhi ic.m ic.env ic.φ hiNext)
    (indPhi ic.m ic.env ic.φ mid) hAllΓN
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid)) hAllΔN) sA6.handle
  let hdLoToMid : GDAGHandle sA7.state (ic.Γk (k + 1)) (indPhi ic.m ic.env ic.φ mid :: ic.Δk (k + 1)) :=
    sA7.handle
  -- Second half: substitute `(q0, q1) ↦ (uMid, uHi)` to get `indPhi mid :: Γk (k+1) ⊢ Δk (k+1)`.
  have hExtA : st.Extends sA7.state :=
    sA1.ext.trans (sA2.ext.trans (sA3.ext.trans (sA4.ext.trans
      (sA5.ext.trans (sA6.ext.trans sA7.ext)))))
  let sB1 := sA7.state.applySubstSimult (pairVars ic.bQ ic.W) (pairSubst ic.bQ ic.W uMid uHi)
    (ic.hAllΓk k) (ic.hAllΔk k) hPV.2 (fun v _ => pairSubst_atom huMid huHi v)
    (fun u hu => pairSubst_outside ic.bQ ic.W uMid uHi u hu) (hdK.lift hExtA)
  have hMapΓB : (ic.Γk k).map (substFVar (pairSubst ic.bQ ic.W uMid uHi)) =
      succs2 ++ (indLe ic.m ic.env ic.t hiNext :: indPhi ic.m ic.env ic.φ mid :: ic.Γ1) := by
    dsimp only [IndCtx.Γk]
    rw [List.map_append, List.map_cons, List.map_cons,
      map_substFVar_indSuccs, substFVar_indLe_hi ic.env ic.hA ic.t k uMid uHi huMid huHi ic.hEnvQ,
      substFVar_indPhi_lo ic.env ic.hA ic.φ k uMid uHi huMid huHi ic.hEnvQ,
      map_substFVar_pairSubst_eq_self ic.bQ ic.W uMid uHi ic.hMaxΓ1, hShHi]
  have hMapΔB : (ic.Δk k).map (substFVar (pairSubst ic.bQ ic.W uMid uHi)) = ic.Δk (k + 1) := by
    dsimp only [IndCtx.Δk]
    rw [List.map_cons, substFVar_indPhi_hi ic.env ic.hA ic.φ k uMid uHi huMid huHi ic.hEnvQ,
      map_substFVar_pairSubst_eq_self ic.bQ ic.W uMid uHi ic.hMaxΔ', hShHi]
  let hdB1 := (sB1.handle.castL hMapΓB).castR hMapΔB
  let sB2 := sB1.state.exchangeL (Γ₁ := succs2) (indLe ic.m ic.env ic.t hiNext)
    (indPhi ic.m ic.env ic.φ mid)
    (allSigOrPi1_append hAllS2
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid))
        (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hHiNext)) ic.hAllΓ1)))
    hAllΔN hdB1
  have hΓB2 : succs2 ++ (indPhi ic.m ic.env ic.φ mid :: indLe ic.m ic.env ic.t hiNext :: ic.Γ1) =
      (succs2 ++ [indPhi ic.m ic.env ic.φ mid]) ++ (indLe ic.m ic.env ic.t hiNext :: ic.Γ1) := by
    simp only [List.append_assoc, List.singleton_append]
  let sB3 := sB2.state.weakenAtL (succs2 ++ [indPhi ic.m ic.env ic.φ mid]) succsNext
    (indLe ic.m ic.env ic.t hiNext :: ic.Γ1) (ic.Δk (k + 1))
    (allSigOrPi1_append hAllS2 (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid)) rfl))
    hAllSN (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hHiNext)) ic.hAllΓ1) hAllΔN
    (sB2.handle.castL hΓB2)
  have hΓB3 : (succs2 ++ [indPhi ic.m ic.env ic.φ mid]) ++
      (succsNext ++ (indLe ic.m ic.env ic.t hiNext :: ic.Γ1)) =
      (succs2 ++ (indPhi ic.m ic.env ic.φ mid :: succsNext ++ [indLe ic.m ic.env ic.t hiNext])) ++
        ic.Γ1 := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let sB4 := sB3.state.weakenAtL
    (succs2 ++ (indPhi ic.m ic.env ic.φ mid :: succsNext ++ [indLe ic.m ic.env ic.t hiNext]))
    [indPhi ic.m ic.env ic.φ loNext] ic.Γ1 (ic.Δk (k + 1))
    (allSigOrPi1_append hAllS2
      (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid))
        (allSigOrPi1_append hAllSN (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigLe hHiNext)) rfl))))
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hLoNext)) rfl)
    ic.hAllΓ1 hAllΔN (sB3.handle.castL hΓB3)
  have hΓB4 : (succs2 ++ (indPhi ic.m ic.env ic.φ mid :: succsNext ++ [indLe ic.m ic.env ic.t hiNext])) ++
      ([indPhi ic.m ic.env ic.φ loNext] ++ ic.Γ1) =
      succs2 ++ (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1)) := by
    dsimp only [IndCtx.Γk, succsNext, loNext, hiNext, q0, q1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let hdB4 := sB4.handle.castL hΓB4
  have hm'Eq : (ic.W - (k + 1)) + 1 = ic.W - k := by omega
  let sB5 := sB4.state.cutQFreeAccumL fSucc2 PBit
    (allSigOrPi1_cons (isSigOrPi_of_sig' (ic.hSigPhi hMid)) hAllΓN) hAllΔN (ic.W - k + 1) hQF2
    (fun j hj pre => by
      have dTB := g0StarB_bvSuccBit_topBot (m' := ic.W - (k + 1)) (by omega) hq0 hq1 j
        (Γ := pre ++ (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1))) (Δ := ic.Δk (k + 1))
        (fun r hr => List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (mem_accumList_of_lt _ (by omega)))))
      have dTB' : GStarBounded 0 (pre ++ (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1)))
          (fSucc2 j :: ic.Δk (k + 1))
          (polyCost ((j + 2) * (3000 * j + 12000))
            (pre ++ (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1)))
            (fSucc2 j :: ic.Δk (k + 1))) := by
        have hEqR : bvSuccBit (truncBitVec (consBit .top q0) (ic.W - (k + 1) + 1))
            (truncBitVec (consBit .bot q1) (ic.W - (k + 1) + 1)) j = fSucc2 j := by
          dsimp only [fSucc2, uMid, uHi]; rw [hm'Eq]
        exact (dTB.castR (congrArg (· :: ic.Δk (k + 1)) hEqR)).mono (by rw [hEqR])
      exact dTB'.mono (polyCost_mono (Nat.mul_le_mul (by omega) (by omega)) _ _))
    hdB4
  have hExtB : sA7.state.Extends sB5.state :=
    sB1.ext.trans (sB2.ext.trans (sB3.ext.trans (sB4.ext.trans sB5.ext)))
  let sC := sB5.state.cutSig1 (indPhi ic.m ic.env ic.φ mid) hAllΓN hAllΔN (ic.hSigPhi hMid)
    (hdLoToMid.lift hExtB) sB5.handle
  -- Uniform `U^5` budget aggregation (every step is `≤ c_i * up5 ic.U`).
  have hSzS1 := ic.hSuccSz huLo huMid k
  have hSzS2 := ic.hSuccSz huMid huHi k
  have hSzSN := ic.hSuccSz hq0 hq1 (k + 1)
  have hP0Sz := ic.qSize_indPhi hLoNext
  have hPMidSz := ic.qSize_indPhi hMid
  have hPHiSz := ic.qSize_indPhi hHiNext
  have hLeMidSz := ic.qSize_indLe hMid
  have hLeHiSz := ic.qSize_indLe hHiNext
  dsimp only [loNext, hiNext, q0, q1] at hP0Sz hPHiSz hLeHiSz hSzSN
  have hU := ic.hSeqU
  have h4W := ic.h4WU
  have hWLeU : ic.W ≤ ic.U := by have := ic.hWU; omega
  have hbA1 : 2 * (pairVars ic.bQ ic.W).length *
      (60 * (seqSize (ic.Γk k) (ic.Δk k) + 30) * (seqSize (ic.Γk k) (ic.Δk k) + 30) *
        (seqSize (ic.Γk k) (ic.Δk k) + 30)) ≤ 6480 * up5 ic.U := by
    rw [hPV.1]; exact applySubstSimult_le_6480_up5 ic.hU20 hWLeU (ic.hSeqΓk k)
  have hbA2 : (succsNext ++ [indLe ic.m ic.env ic.t hiNext]).length *
      (((succs1 ++ [indLe ic.m ic.env ic.t mid]).length + 1) *
        (qListSize (succsNext ++ [indLe ic.m ic.env ic.t hiNext]) +
          seqSize ((succs1 ++ [indLe ic.m ic.env ic.t mid]) ++ (indPhi ic.m ic.env ic.φ loNext :: ic.Γ1))
            (indPhi ic.m ic.env ic.φ mid :: ic.Δ'))) ≤ up5 ic.U :=
    weakenAtL_le_up5 ic.hU20
      (by
        simp only [succsNext, indSuccs, List.length_append, accumList_length, List.length_singleton]
        omega)
      (by simp only [succs1, List.length_append, accumList_length, List.length_singleton]; omega)
      (by
        dsimp only [loNext, hiNext, q0, q1]
        simp only [succsNext, indSuccs, succs1, fSucc1, seqSize, qListSize_append, qListSize] at hU ⊢
        omega)
  have hbA3 : (ic.W - k + 1) *
      (polyCost PBit (succs1 ++ (indLe ic.m ic.env ic.t mid :: ic.Γk (k + 1)))
          (indPhi ic.m ic.env ic.φ mid :: ic.Δ') +
        qListSize succs1 + seqSize (indLe ic.m ic.env ic.t mid :: ic.Γk (k + 1))
          (indPhi ic.m ic.env ic.φ mid :: ic.Δ') + 10) ≤ 29 * up5 ic.U := by
    have hRe : polyCost PBit (succs1 ++ (indLe ic.m ic.env ic.t mid :: ic.Γk (k + 1)))
          (indPhi ic.m ic.env ic.φ mid :: ic.Δ') +
        qListSize succs1 + seqSize (indLe ic.m ic.env ic.t mid :: ic.Γk (k + 1))
          (indPhi ic.m ic.env ic.φ mid :: ic.Δ') + 10 =
        polyCost PBit (succs1 ++ (indLe ic.m ic.env ic.t mid :: ic.Γk (k + 1)))
          (indPhi ic.m ic.env ic.φ mid :: ic.Δ') +
        (qListSize succs1 + seqSize (indLe ic.m ic.env ic.t mid :: ic.Γk (k + 1))
          (indPhi ic.m ic.env ic.φ mid :: ic.Δ') + 10) := by omega
    rw [hRe]
    exact cutQFreeListL_le_29_up5 ic.hU20
      (by have := ic.hWU; omega) ic.hSuccStepU
      (by
        dsimp only [IndCtx.Γk]
        simp only [indSuccs, succs1, fSucc1, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
      (by
        dsimp only [IndCtx.Γk]
        simp only [indSuccs, succs1, fSucc1, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hbA4 : polyCost (2 * (midLeTOfHiPoly ic.t).eval ic.M' + 60)
      (ic.Γk (k + 1)) (indLe ic.m ic.env ic.t mid :: indPhi ic.m ic.env ic.φ mid :: ic.Δ') ≤
      27 * up5 ic.U :=
    polyCost_le_27_up5 ic.hU20 ic.hMidLeU
      (by
        dsimp only [IndCtx.Γk]
        simp only [indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hbA5 : seqSize (ic.Γk (k + 1)) (indPhi ic.m ic.env ic.φ mid :: ic.Δ') ≤ up5 ic.U :=
    le_up5 ic.hU20 (by
      dsimp only [IndCtx.Γk]
      simp only [indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hbA6 : seqSize (ic.Γk (k + 1)) (indPhi ic.m ic.env ic.φ hiNext :: indPhi ic.m ic.env ic.φ mid :: ic.Δ') ≤
      up5 ic.U :=
    le_up5 ic.hU20 (by
      dsimp only [IndCtx.Γk, hiNext, q1]
      simp only [indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hbA7 : seqSize (ic.Γk (k + 1)) ([] ++ indPhi ic.m ic.env ic.φ mid :: indPhi ic.m ic.env ic.φ hiNext :: ic.Δ') ≤
      up5 ic.U :=
    le_up5 ic.hU20 (by
      dsimp only [IndCtx.Γk, hiNext, q1]
      simp only [List.nil_append, indSuccs, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hbB2 : seqSize (succs2 ++ indPhi ic.m ic.env ic.φ mid :: indLe ic.m ic.env ic.t hiNext :: ic.Γ1)
      (ic.Δk (k + 1)) ≤ up5 ic.U :=
    le_up5 ic.hU20 (by
      dsimp only [IndCtx.Δk, hiNext, q1]
      simp only [succs2, fSucc2, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hbB3 : succsNext.length *
      (((succs2 ++ [indPhi ic.m ic.env ic.φ mid]).length + 1) *
        (qListSize succsNext +
          seqSize ((succs2 ++ [indPhi ic.m ic.env ic.φ mid]) ++ (indLe ic.m ic.env ic.t hiNext :: ic.Γ1))
            (ic.Δk (k + 1)))) ≤ up5 ic.U :=
    weakenAtL_le_up5 ic.hU20
      (by simp only [succsNext, indSuccs, accumList_length]; omega)
      (by simp only [succs2, List.length_append, accumList_length, List.length_singleton]; omega)
      (by
        dsimp only [IndCtx.Δk, hiNext, q1]
        simp only [succsNext, indSuccs, succs2, fSucc2, seqSize, qListSize_append, qListSize] at hU ⊢
        omega)
  have hbB4 : [indPhi ic.m ic.env ic.φ loNext].length *
      (((succs2 ++ (indPhi ic.m ic.env ic.φ mid :: succsNext ++ [indLe ic.m ic.env ic.t hiNext])).length + 1) *
        (qListSize [indPhi ic.m ic.env ic.φ loNext] +
          seqSize ((succs2 ++ (indPhi ic.m ic.env ic.φ mid :: succsNext ++ [indLe ic.m ic.env ic.t hiNext])) ++ ic.Γ1)
            (ic.Δk (k + 1)))) ≤ up5 ic.U :=
    weakenAtL_le_up5 ic.hU20
      (by simp only [List.length_singleton]; have := ic.hU20; omega)
      (by
        simp only [succs2, succsNext, indSuccs, List.length_append, List.length_cons,
          accumList_length, List.length_singleton, List.length_nil]
        omega)
      (by
        dsimp only [IndCtx.Δk, loNext, hiNext, q0, q1]
        simp only [succs2, succsNext, indSuccs, fSucc2, seqSize, qListSize_append, qListSize] at hU ⊢
        omega)
  have hbB5 : (ic.W - k + 1) *
      (polyCost PBit (succs2 ++ (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1))) (ic.Δk (k + 1)) +
        qListSize succs2 + seqSize (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1)) (ic.Δk (k + 1)) + 10) ≤
      29 * up5 ic.U := by
    have hRe : polyCost PBit (succs2 ++ (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1))) (ic.Δk (k + 1)) +
        qListSize succs2 + seqSize (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1)) (ic.Δk (k + 1)) + 10 =
        polyCost PBit (succs2 ++ (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1))) (ic.Δk (k + 1)) +
        (qListSize succs2 + seqSize (indPhi ic.m ic.env ic.φ mid :: ic.Γk (k + 1)) (ic.Δk (k + 1)) + 10) := by omega
    rw [hRe]
    exact cutQFreeListL_le_29_up5 ic.hU20
      (by have := ic.hWU; omega) ic.hSuccStepU
      (by
        dsimp only [IndCtx.Γk, IndCtx.Δk]
        simp only [indSuccs, succs2, fSucc2, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
      (by
        dsimp only [IndCtx.Γk, IndCtx.Δk]
        simp only [indSuccs, succs2, fSucc2, seqSize, qListSize_append, qListSize] at hU ⊢; omega)
  have hbC : seqSize (ic.Γk (k + 1)) (ic.Δk (k + 1)) ≤ up5 ic.U :=
    le_up5 ic.hU20 (ic.hSeqΓk (k + 1))
  refine ⟨sC.state, hExtA.trans (hExtB.trans sC.ext), sC.handle, ?_⟩
  have h1 : sA1.state.size ≤ st.size + 6480 * up5 ic.U :=
    Nat.le_trans sA1.size_le (Nat.add_le_add_left hbA1 st.size)
  have h2 := chain_sz h1 sA2.size_le (by simpa only [Nat.one_mul] using hbA2 : _ ≤ 1 * up5 ic.U)
  have h3 := chain_sz h2 sA3.size_le hbA3
  have h4 := chain_sz h3 sA4.size_le hbA4
  have h5 := chain_sz h4 sA5.size_le (by simpa only [Nat.one_mul] using hbA5 : _ ≤ 1 * up5 ic.U)
  have h6 := chain_sz h5 sA6.size_le (by simpa only [Nat.one_mul] using hbA6 : _ ≤ 1 * up5 ic.U)
  have h7 := chain_sz h6 sA7.size_le (by simpa only [Nat.one_mul] using hbA7 : _ ≤ 1 * up5 ic.U)
  have h8 := chain_sz h7 sB1.size_le hbA1
  have h9 := chain_sz h8 sB2.size_le (by simpa only [Nat.one_mul] using hbB2 : _ ≤ 1 * up5 ic.U)
  have h10 := chain_sz h9 sB3.size_le (by simpa only [Nat.one_mul] using hbB3 : _ ≤ 1 * up5 ic.U)
  have h11 := chain_sz h10 sB4.size_le (by simpa only [Nat.one_mul] using hbB4 : _ ≤ 1 * up5 ic.U)
  have h12 := chain_sz h11 sB5.size_le hbB5
  have h13 := chain_sz h12 sC.size_le (by simpa only [Nat.one_mul] using hbC : _ ≤ 1 * up5 ic.U)
  exact Nat.le_trans h13 (Nat.add_le_add_left (Nat.mul_le_mul_right (up5 ic.U) (by decide)) st.size)

end PNP.S12ToG1Star
