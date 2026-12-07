/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Imm87FixedPointAndTCLogicCore
import PNP.Imm87DataComplexityUpperBoundsCore
import PNP.Imm87DataComplexityUpperBoundsTheorems
import PNP.Imm87DescriptiveCaptureTheoremsCore

/-!
# Immerman (1987): Capture Theorems, Order Necessity, and Executable Witnesses

This module completes the formalization of Neil Immerman (1987), *"Languages That Capture
Complexity Classes"*, *SIAM Journal on Computing* **16**(4):760–778 (`doi:10.1137/0216051`):

1. **Four Machine-to-Logic Capture Theorems (`L = FO(DTC)`, `NL = FO(TC)`, `P = FO(LFP)`,
   `PSPACE = FO(PFP)`):**
   - `imm87_L_eq_fodtc` and `imm87_NL_eq_fotc`: encode `O(log n)`-space TM configurations in
     base-4 tuple arithmetic definable in `FO(DTC)`, capturing `L` via `DTC` and `NL` via `TC`.
   - `imm87_P_eq_folfp` (Immerman–Vardi): encode polynomial-time deterministic Turing machine
     tableaux via a single purely positive `LFP` relation over `(tag, time, pos, val)`.
   - `imm87_PSPACE_eq_fopfp`: encode polynomial-space deterministic Turing machine configurations
     via a single iterative `PFP` relation whose halting state is a fixed point.
2. **Descriptive Reformulations of Open Complexity Separations:**
   - `L = NL ↔ FO(DTC) = FO(TC)`, `NL = P ↔ FO(TC) = FO(LFP)`, `P = PSPACE ↔ FO(LFP) = FO(PFP)`,
     `L = P ↔ FO(DTC) = FO(LFP)`, and `L = PSPACE ↔ FO(DTC) = FO(PFP)`.
3. **Unconditional Order-Necessity Sharpness (`EVEN ∉` Unordered `FO(LFP)`):**
   - Over pure equality structures without `<`, every `FO(LFP)` formula is invariant under the
     symmetric group `S_n` and therefore stabilizes on all sufficiently large cardinalities, proving
     `EVEN` (`2 ∣ n`) is undefinable in unordered `FO(LFP)` while `EVEN ∈ FO(DTC)` with order `<`.
4. **Executable `decide`-Checked Witnesses:**
   - Concrete finite witnesses for `DTC` vs `TC` branching, monotone `LFP` convergence, non-monotone
     `PFP` oscillation vs halting, `S_3`-invariance of unordered `FO`, and ordered `EVEN`.
-/

namespace PNP.Imm87OrderNecessitySharpnessAndWitnessTheorem

open PNP.Imm87FixedPointAndTCLogicCore
open PNP.Imm87DataComplexityUpperBoundsCore
open PNP.Imm87DataComplexityUpperBoundsTheorems
open PNP.Imm87DescriptiveCaptureTheoremsCore

/-! ## Section 1: Logarithmic-Space Capture (`L = FO(DTC)` and `NL = FO(TC)`) -/

/-- `FO(DTC)` formula characterizing `lexIdx l = Nat.log2 (n + 1)` on `d`-tuples (`d ≥ 2`). -/
def foDTCIsLog2 {m : Nat} (d : Nat) (l : Fin d → Fin m) : FODTCForm m :=
  let c2 (x : Fin d → Fin m) : Fin d → Fin (m + d + d) := fun i => Fin.castAdd d (Fin.castAdd d (x i))
  let np1_1 : Fin d → Fin (m + d) := fun i => Fin.natAdd m i
  let np1_2 : Fin d → Fin (m + d + d) := fun i => Fin.castAdd d (Fin.natAdd m i)
  let p2_2 : Fin d → Fin (m + d + d) := fun i => Fin.natAdd (m + d) i
  let np1_3 : Fin d → Fin (m + d + d + d) := fun i => Fin.castAdd d (Fin.castAdd d (Fin.natAdd m i))
  let p2_3 : Fin d → Fin (m + d + d + d) := fun i => Fin.castAdd d (Fin.natAdd (m + d) i)
  let p2s_3 : Fin d → Fin (m + d + d + d) := fun i => Fin.natAdd (m + d + d) i
  fodtcExistsK d (.and (foToDTC (foTupleIsNPlus1 d np1_1))
    (fodtcExistsK d (.and (foDTCPow d 2 (c2 l) p2_2)
      (.and (foToDTC (foTupleLe d p2_2 np1_2))
        (fodtcExistsK d (.and (foDTCMulConst d 2 p2_3 p2s_3)
          (foToDTC (foTupleLt d np1_3 p2s_3))))))))

/-- Semantics of `foDTCIsLog2`: holds iff `lexIdx l = Nat.log2 (n + 1)` when `2 * (n + 1) < n ^ d`. -/
theorem evalFODTC_foDTCIsLog2 {n m d : Nat} (hn : 2 ≤ n) (hd : 2 ≤ d) (hbound : 2 * (n + 1) < n ^ d)
    (S : WordStruct n) (env : Fin m → Fin n) (l : Fin d → Fin m) :
    evalFODTC S env (foDTCIsLog2 d l) = true ↔ lexIdx (fun i => env (l i)) = Nat.log2 (n + 1) := by
  have hn0 : 0 < n := by omega
  have hd2 : 2 ≤ n ^ d := by omega
  simp only [foDTCIsLog2, evalFODTC_fodtcExistsK, tupleAny_eq_true, evalFODTC, Bool.and_eq_true,
    evalFODTC_foToFODTC, evalFO_foTupleIsNPlus1 hn _ _ d hd, evalFODTC_foDTCPow hn0 hd2 2 (by omega),
    evalFO_foTupleLe, evalFODTC_foDTCMulConst hn0, evalFO_foTupleLt,
    appendEnv_castAdd, appendEnv_natAdd]
  have hlogLo : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_self_le (Nat.add_one_ne_zero n)
  have hlogHi : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
  constructor
  · rintro ⟨np1, hnp1, p2, hp2, hle, p2s, hp2s, hlt⟩
    have hlo : 2 ^ lexIdx (fun i => env (l i)) ≤ n + 1 := by rw [hp2, ← hnp1]; exact hle
    have hhi : n + 1 < 2 ^ (lexIdx (fun i => env (l i)) + 1) := by
      rw [Nat.pow_succ', hp2, hp2s, ← hnp1]; exact hlt
    by_cases hlt1 : lexIdx (fun i => env (l i)) < Nat.log2 (n + 1)
    · have : 2 ^ (lexIdx (fun i => env (l i)) + 1) ≤ 2 ^ Nat.log2 (n + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · by_cases hlt2 : Nat.log2 (n + 1) < lexIdx (fun i => env (l i))
      · have : 2 ^ (Nat.log2 (n + 1) + 1) ≤ 2 ^ lexIdx (fun i => env (l i)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · omega
  · intro hl
    have hnp1Lt : n + 1 < n ^ d := by omega
    have hp2Lt : 2 ^ Nat.log2 (n + 1) < n ^ d := by omega
    have hp2sLt : 2 * 2 ^ Nat.log2 (n + 1) < n ^ d := by omega
    refine ⟨ofLexIdx n hn0 d (n + 1), lexIdx_ofLexIdx hn0 hnp1Lt,
      ofLexIdx n hn0 d (2 ^ Nat.log2 (n + 1)),
      by rw [hl, lexIdx_ofLexIdx hn0 hp2Lt],
      by rw [lexIdx_ofLexIdx hn0 hp2Lt, lexIdx_ofLexIdx hn0 hnp1Lt]; exact hlogLo,
      ofLexIdx n hn0 d (2 * 2 ^ Nat.log2 (n + 1)),
      by rw [lexIdx_ofLexIdx hn0 hp2Lt, lexIdx_ofLexIdx hn0 hp2sLt],
      by rw [lexIdx_ofLexIdx hn0 hnp1Lt, lexIdx_ofLexIdx hn0 hp2sLt, ← Nat.pow_succ']; exact hlogHi⟩

/-- `FO(DTC)` formula checking `lexIdx p ≤ c * Nat.log2 (n + 1) + c` on `d`-tuples. -/
def foDTCLogSpaceBound {m : Nat} (d c : Nat) (p : Fin d → Fin m) : FODTCForm m :=
  let l1 : Fin d → Fin (m + d) := fun i => Fin.natAdd m i
  let l2 : Fin d → Fin (m + d + d) := fun i => Fin.castAdd d (Fin.natAdd m i)
  let cl2 : Fin d → Fin (m + d + d) := fun i => Fin.natAdd (m + d) i
  let cc3 : Fin d → Fin (m + d + d + d) := fun i => Fin.natAdd (m + d + d) i
  let cl4 : Fin d → Fin (m + d + d + d + d) := fun i => Fin.castAdd d (Fin.castAdd d (Fin.natAdd (m + d) i))
  let cc4 : Fin d → Fin (m + d + d + d + d) := fun i => Fin.castAdd d (Fin.natAdd (m + d + d) i)
  let bd4 : Fin d → Fin (m + d + d + d + d) := fun i => Fin.natAdd (m + d + d + d) i
  let p4 : Fin d → Fin (m + d + d + d + d) :=
    fun i => Fin.castAdd d (Fin.castAdd d (Fin.castAdd d (Fin.castAdd d (p i))))
  fodtcExistsK d (.and (foDTCIsLog2 d l1)
    (fodtcExistsK d (.and (foDTCMulConst d c l2 cl2)
      (fodtcExistsK d (.and (foToDTC (foTupleConst d c cc3))
        (fodtcExistsK d (.and (foDTCAdd d cl4 cc4 bd4) (foToDTC (foTupleLe d p4 bd4)))))))))

/-- Semantics of `foDTCLogSpaceBound`: holds iff `lexIdx p ≤ c * Nat.log2 (n + 1) + c`. -/
theorem evalFODTC_foDTCLogSpaceBound {n m d : Nat} (hn : 2 ≤ n) (hd : 2 ≤ d) (c : Nat)
    (hb1 : 2 * (n + 1) < n ^ d) (hb2 : c * Nat.log2 (n + 1) + c < n ^ d)
    (hb3 : Nat.log2 (n + 1) < n ^ d)
    (S : WordStruct n) (env : Fin m → Fin n) (p : Fin d → Fin m) :
    evalFODTC S env (foDTCLogSpaceBound d c p) = true ↔
      lexIdx (fun i => env (p i)) ≤ c * Nat.log2 (n + 1) + c := by
  have hn0 : 0 < n := by omega
  simp only [foDTCLogSpaceBound, evalFODTC_fodtcExistsK, tupleAny_eq_true, evalFODTC, Bool.and_eq_true,
    evalFODTC_foDTCIsLog2 hn hd hb1, evalFODTC_foDTCMulConst hn0, evalFODTC_foToFODTC,
    evalFO_foTupleConst hn0, evalFODTC_foDTCAdd hn0, evalFO_foTupleLe,
    appendEnv_castAdd, appendEnv_natAdd]
  constructor
  · rintro ⟨l, hl, cl, hcl, cc, hcc, bd, hbd, hle⟩
    rw [hl] at hcl; rw [← hcl, hcc] at hbd; rw [← hbd] at hle; exact hle
  · intro hle
    have hclLt : c * Nat.log2 (n + 1) < n ^ d := by omega
    have hcLt : c < n ^ d := by omega
    refine ⟨ofLexIdx n hn0 d (Nat.log2 (n + 1)), lexIdx_ofLexIdx hn0 hb3,
      ofLexIdx n hn0 d (c * Nat.log2 (n + 1)),
      by rw [lexIdx_ofLexIdx hn0 hb3, lexIdx_ofLexIdx hn0 hclLt],
      ofLexIdx n hn0 d c, lexIdx_ofLexIdx hn0 hcLt,
      ofLexIdx n hn0 d (c * Nat.log2 (n + 1) + c),
      by rw [lexIdx_ofLexIdx hn0 hclLt, lexIdx_ofLexIdx hn0 hcLt, lexIdx_ofLexIdx hn0 hb2],
      by rw [lexIdx_ofLexIdx hn0 hb2]; exact hle⟩

private theorem pow_four_mul_eq (a b : Nat) : 4 ^ (a * b) = (2 ^ b) ^ (2 * a) := by
  calc 4 ^ (a * b) = (2 ^ 2) ^ (a * b) := by rfl
    _ = 2 ^ (2 * (a * b)) := by rw [← Nat.pow_mul]
    _ = 2 ^ (b * (2 * a)) := by congr 1; rw [Nat.mul_comm a b, Nat.mul_left_comm]
    _ = (2 ^ b) ^ (2 * a) := by rw [Nat.pow_mul]

private theorem nat_le_two_pow : ∀ k : Nat, k ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := nat_le_two_pow k
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [Nat.pow_succ']; omega

private theorem nat_le_four_pow : ∀ k : Nat, k ≤ 4 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := nat_le_four_pow k
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    rw [Nat.pow_succ']; omega

private theorem logspace_encoding_bounds {cardQ c n : Nat}
    (hn : max (cardQ + 2) (4 ^ (2 * c + 2) + 4) ≤ n) :
    let D := 2 * c + 2
    let S := c * Nat.log2 (n + 1) + c
    2 ≤ n ∧ cardQ + 2 ≤ n ∧ 2 * (n + 1) < n ^ D ∧ 4 ^ (S + 2) < n ^ D ∧
    S + 2 < n ^ D ∧ Nat.log2 (n + 1) < n ^ D := by
  intro D S
  have hq : cardQ + 2 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have h4 : 4 ^ (2 * c + 2) + 4 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have h4ge : 16 ≤ 4 ^ (2 * c + 2) := by
    have : 4 ^ 2 ≤ 4 ^ (2 * c + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hn20 : 20 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have h2np1 : 2 * (n + 1) < n ^ D := by
    have h1 : n ^ 2 ≤ n ^ D := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 * (n + 1) < n * n := by
      have : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      omega
    rw [Nat.pow_two] at h1; omega
  have hpow4 : 4 ^ (S + 2) < n ^ D := by
    have hlog : 2 ^ Nat.log2 (n + 1) ≤ 2 * n := by
      have := Nat.log2_self_le (Nat.add_one_ne_zero n); omega
    have h1 : 4 ^ (c * Nat.log2 (n + 1)) ≤ (2 * n) ^ (2 * c) := by
      rw [pow_four_mul_eq]; exact Nat.pow_le_pow_left hlog (2 * c)
    have h2 : (2 * n) ^ (2 * c) = 4 ^ c * n ^ (2 * c) := by
      rw [Nat.mul_pow, show 2 ^ (2 * c) = 4 ^ c by rw [Nat.pow_mul]]
    have h3 : 4 ^ (S + 2) = 4 ^ (c * Nat.log2 (n + 1)) * 4 ^ (c + 2) := by
      dsimp only [S]; rw [← Nat.pow_add, show c * Nat.log2 (n + 1) + (c + 2) = c * Nat.log2 (n + 1) + c + 2 by omega]
    have h4mul : 4 ^ (S + 2) ≤ 4 ^ (2 * c + 2) * n ^ (2 * c) := by
      rw [h3]
      calc 4 ^ (c * Nat.log2 (n + 1)) * 4 ^ (c + 2)
          ≤ (4 ^ c * n ^ (2 * c)) * 4 ^ (c + 2) := Nat.mul_le_mul_right _ (h2 ▸ h1)
        _ = (4 ^ c * 4 ^ (c + 2)) * n ^ (2 * c) := by rw [Nat.mul_right_comm]
        _ = 4 ^ (2 * c + 2) * n ^ (2 * c) := by rw [← Nat.pow_add, show c + (c + 2) = 2 * c + 2 by omega]
    have hpos : 0 < n ^ (2 * c) := Nat.pow_pos (by omega)
    have h5 : 4 ^ (2 * c + 2) * n ^ (2 * c) < n * n ^ (2 * c) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h6 : n * n ^ (2 * c) ≤ n ^ D := by
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hSlt : S + 2 < n ^ D := Nat.lt_of_le_of_lt (nat_le_four_pow (S + 2)) hpow4
  have hlogLt : Nat.log2 (n + 1) < n ^ D := by
    have h1 := nat_le_two_pow (Nat.log2 (n + 1))
    have h2 := Nat.log2_self_le (Nat.add_one_ne_zero n)
    omega
  exact ⟨hn2, hq, h2np1, hpow4, hSlt, hlogLt⟩

/-- Width of a logspace TM configuration tuple: `1` state + `D` input head + `t*D` work heads + `t*D` tapes. -/
abbrev cfgWidth (D t : Nat) : Nat := 1 + D + t * D + t * D

/-- State coordinate of a configuration tuple. -/
def cfgState {α : Type} {D t : Nat} (u : Fin (cfgWidth D t) → α) : α :=
  u ⟨0, by unfold cfgWidth; omega⟩

/-- Input-head `D`-tuple slice of a configuration tuple. -/
def cfgInHead {α : Type} {D t : Nat} (u : Fin (cfgWidth D t) → α) : Fin D → α :=
  fun i => u ⟨1 + i.val, by unfold cfgWidth; omega⟩

/-- Work-head `D`-tuple slice for tape `j` of a configuration tuple. -/
def cfgWorkHead {α : Type} (D t : Nat) (u : Fin (cfgWidth D t) → α) (j : Fin t) : Fin D → α :=
  fun i => u ⟨1 + D + j.val * D + i.val, by
    unfold cfgWidth
    have h1 : (j.val + 1) * D ≤ t * D := Nat.mul_le_mul_right D j.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

/-- Work-tape base-4 `D`-tuple slice for tape `j` of a configuration tuple. -/
def cfgWorkTape {α : Type} (D t : Nat) (u : Fin (cfgWidth D t) → α) (j : Fin t) : Fin D → α :=
  fun i => u ⟨1 + D + t * D + j.val * D + i.val, by
    unfold cfgWidth
    have h1 : (j.val + 1) * D ≤ t * D := Nat.mul_le_mul_right D j.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

private theorem cfgTuple_ext {α : Type} {D t : Nat} (hD : 0 < D) {u v : Fin (cfgWidth D t) → α}
    (hs : cfgState u = cfgState v)
    (hi : cfgInHead u = cfgInHead v)
    (hwh : ∀ j : Fin t, cfgWorkHead D t u j = cfgWorkHead D t v j)
    (hwt : ∀ j : Fin t, cfgWorkTape D t u j = cfgWorkTape D t v j) : u = v := by
  funext idx
  by_cases h0 : idx.val = 0
  · have : idx = ⟨0, by unfold cfgWidth; omega⟩ := Fin.ext h0; rw [this]; exact hs
  · by_cases h1 : idx.val < 1 + D
    · have := congrFun hi ⟨idx.val - 1, by omega⟩
      have heq : (⟨1 + (idx.val - 1), by unfold cfgWidth; omega⟩ : Fin (cfgWidth D t)) = idx :=
        Fin.ext (by dsimp; omega)
      simpa [cfgInHead, heq] using this
    · by_cases h2 : idx.val < 1 + D + t * D
      · let off := idx.val - (1 + D)
        have hoff : off < t * D := by omega
        have hjlt : off / D < t := Nat.div_lt_of_lt_mul (Nat.mul_comm t D ▸ hoff)
        have hrlt : off % D < D := Nat.mod_lt off hD
        have := congrFun (hwh ⟨off / D, hjlt⟩) ⟨off % D, hrlt⟩
        have hdm := Nat.div_add_mod off D
        rw [Nat.mul_comm] at hdm
        have heq : (⟨1 + D + (off / D) * D + off % D, by
            unfold cfgWidth
            have hle : (off / D + 1) * D ≤ t * D := Nat.mul_le_mul_right D hjlt
            rw [Nat.add_mul, Nat.one_mul] at hle; omega⟩ : Fin (cfgWidth D t)) = idx :=
          Fin.ext (by dsimp; omega)
        simpa [cfgWorkHead, heq] using this
      · let off := idx.val - (1 + D + t * D)
        have hoff : off < t * D := by have := idx.isLt; unfold cfgWidth at this; omega
        have hjlt : off / D < t := Nat.div_lt_of_lt_mul (Nat.mul_comm t D ▸ hoff)
        have hrlt : off % D < D := Nat.mod_lt off hD
        have := congrFun (hwt ⟨off / D, hjlt⟩) ⟨off % D, hrlt⟩
        have hdm := Nat.div_add_mod off D
        rw [Nat.mul_comm] at hdm
        have heq : (⟨1 + D + t * D + (off / D) * D + off % D, by
            unfold cfgWidth
            have hle : (off / D + 1) * D ≤ t * D := Nat.mul_le_mul_right D hjlt
            rw [Nat.add_mul, Nat.one_mul] at hle; omega⟩ : Fin (cfgWidth D t)) = idx :=
          Fin.ext (by dsimp; omega)
        simpa [cfgWorkTape, heq] using this

/-- Packs components into a configuration tuple of width `cfgWidth D t`. -/
def mkCfgTuple {α : Type} {D t : Nat} (hD : 0 < D) (st : α) (ih : Fin D → α)
    (wh wt : Fin t → Fin D → α) : Fin (cfgWidth D t) → α := fun idx =>
  if idx.val = 0 then st
  else if h1 : idx.val < 1 + D then ih ⟨idx.val - 1, by omega⟩
  else if h2 : idx.val < 1 + D + t * D then
    let off := idx.val - (1 + D)
    wh ⟨off / D, Nat.div_lt_of_lt_mul (Nat.mul_comm t D ▸ (by omega))⟩ ⟨off % D, Nat.mod_lt off hD⟩
  else
    let off := idx.val - (1 + D + t * D)
    wt ⟨off / D, Nat.div_lt_of_lt_mul (Nat.mul_comm t D ▸ (by have := idx.isLt; unfold cfgWidth at this; omega))⟩
      ⟨off % D, Nat.mod_lt off hD⟩

private theorem mkCfgTuple_state {α : Type} {D t : Nat} (hD : 0 < D) (st : α) (ih : Fin D → α)
    (wh wt : Fin t → Fin D → α) : cfgState (mkCfgTuple hD st ih wh wt) = st := by
  simp [cfgState, mkCfgTuple]

private theorem mkCfgTuple_inHead {α : Type} {D t : Nat} (hD : 0 < D) (st : α) (ih : Fin D → α)
    (wh wt : Fin t → Fin D → α) : cfgInHead (mkCfgTuple hD st ih wh wt) = ih := by
  funext i; simp [cfgInHead, mkCfgTuple, i.isLt]

private theorem mkCfgTuple_workHead {α : Type} {D t : Nat} (hD : 0 < D) (st : α) (ih : Fin D → α)
    (wh wt : Fin t → Fin D → α) (j : Fin t) : cfgWorkHead D t (mkCfgTuple hD st ih wh wt) j = wh j := by
  funext i
  have hlt : j.val * D + i.val < t * D := by
    have h1 : (j.val + 1) * D ≤ t * D := Nat.mul_le_mul_right D j.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simp only [cfgWorkHead, mkCfgTuple, show 1 + D + j.val * D + i.val ≠ 0 by omega,
    show ¬(1 + D + j.val * D + i.val < 1 + D) by omega,
    show 1 + D + j.val * D + i.val < 1 + D + t * D by omega, ↓reduceIte, ↓reduceDIte]
  have hsub : 1 + D + j.val * D + i.val - (1 + D) = i.val + j.val * D := by omega
  have hdiv : (i.val + j.val * D) / D = j.val := by
    rw [Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod : (i.val + j.val * D) % D = i.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hj : (⟨(1 + D + j.val * D + i.val - (1 + D)) / D,
      Nat.div_lt_of_lt_mul (Nat.mul_comm t D ▸ (by omega))⟩ : Fin t) = j :=
    Fin.ext (by dsimp; rw [hsub, hdiv])
  have hi : (⟨(1 + D + j.val * D + i.val - (1 + D)) % D, Nat.mod_lt _ hD⟩ : Fin D) = i :=
    Fin.ext (by dsimp; rw [hsub, hmod])
  rw [hj, hi]

private theorem mkCfgTuple_workTape {α : Type} {D t : Nat} (hD : 0 < D) (st : α) (ih : Fin D → α)
    (wh wt : Fin t → Fin D → α) (j : Fin t) : cfgWorkTape D t (mkCfgTuple hD st ih wh wt) j = wt j := by
  funext i
  simp only [cfgWorkTape, mkCfgTuple, show 1 + D + t * D + j.val * D + i.val ≠ 0 by omega,
    show ¬(1 + D + t * D + j.val * D + i.val < 1 + D) by omega,
    show ¬(1 + D + t * D + j.val * D + i.val < 1 + D + t * D) by omega, ↓reduceIte, ↓reduceDIte]
  have hsub : 1 + D + t * D + j.val * D + i.val - (1 + D + t * D) = i.val + j.val * D := by omega
  have hdiv : (i.val + j.val * D) / D = j.val := by
    rw [Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod : (i.val + j.val * D) % D = i.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hj : (⟨(1 + D + t * D + j.val * D + i.val - (1 + D + t * D)) / D,
      Nat.div_lt_of_lt_mul (Nat.mul_comm t D ▸ (by
        have h1 : (j.val + 1) * D ≤ t * D := Nat.mul_le_mul_right D j.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega))⟩ : Fin t) = j :=
    Fin.ext (by dsimp; rw [hsub, hdiv])
  have hi : (⟨(1 + D + t * D + j.val * D + i.val - (1 + D + t * D)) % D, Nat.mod_lt _ hD⟩ : Fin D) = i :=
    Fin.ext (by dsimp; rw [hsub, hmod])
  rw [hj, hi]

/-- `FO(<)` formula recognizing the initial configuration tuple. -/
def foIsStartCfg {m : Nat} (D t startCode : Nat) (s : Fin (cfgWidth D t) → Fin m) : FOForm m :=
  .and (foIsConst startCode (cfgState s))
    (.and (foTupleZero D (cfgInHead s))
      (.and (foAndList ((List.finRange t).map (fun j => foTupleZero D (cfgWorkHead D t s j))))
        (foAndList ((List.finRange t).map (fun j => foTupleConst D 1 (cfgWorkTape D t s j))))))

/-- `FO(<)` formula recognizing the unique canonical accepting sink tuple (`state = cardQ`). -/
def foIsAcceptCfg {m : Nat} (D t cardQ : Nat) (v : Fin (cfgWidth D t) → Fin m) : FOForm m :=
  .and (foIsConst cardQ (cfgState v))
    (.and (foTupleZero D (cfgInHead v))
      (.and (foAndList ((List.finRange t).map (fun j => foTupleZero D (cfgWorkHead D t v j))))
        (foAndList ((List.finRange t).map (fun j => foTupleZero D (cfgWorkTape D t v j))))))

/-- Encodes a logspace `TMConfig Q t` as a `cfgWidth (2 * c + 2) t`-tuple over `Fin n`. -/
def encodeLogCfg {Q : Type} (hQ : FinStates Q) {t n : Nat} (c : Nat)
    (hn : max (hQ.card + 2) (4 ^ (2 * c + 2) + 4) ≤ n) (cfg : TMConfig Q t) :
    Tuple n (cfgWidth (2 * c + 2) t) :=
  let hb := logspace_encoding_bounds hn
  let hn0 : 0 < n := by have := hb.1; omega
  let D := 2 * c + 2
  let S := c * Nat.log2 (n + 1) + c
  mkCfgTuple (by omega)
    ⟨(hQ.toFin cfg.state).val, Nat.lt_of_lt_of_le (hQ.toFin cfg.state).isLt (by have := hb.2.1; omega)⟩
    (ofLexIdx n hn0 D cfg.inHead)
    (fun j => ofLexIdx n hn0 D (cfg.workHead j))
    (fun j => ofLexIdx n hn0 D (tapeToNat (cfg.workTape j) S))

/-- Canonical accepting sink tuple for a logspace TM (`state = cardQ`, all other entries `0`). -/
def acceptLogCfg (cardQ t c n : Nat) (hn : max (cardQ + 2) (4 ^ (2 * c + 2) + 4) ≤ n) :
    Tuple n (cfgWidth (2 * c + 2) t) :=
  let hb := logspace_encoding_bounds hn
  let hn0 : 0 < n := by have := hb.1; omega
  let D := 2 * c + 2
  mkCfgTuple (by omega) ⟨cardQ, by have := hb.2.1; omega⟩
    (ofLexIdx n hn0 D 0) (fun _ => ofLexIdx n hn0 D 0) (fun _ => ofLexIdx n hn0 D 0)

/-- Single-step configuration transition formula in `FO(DTC)` over ambient context `m`, binding
source tuple `u` and target tuple `v` in `m + K + K`. -/
def tmStepFormAt (m : Nat) {Q : Type} (hQ : FinStates Q) {t : Nat} (M : NTM Q t) (c : Nat) :
    FODTCForm (m + cfgWidth (2 * c + 2) t + cfgWidth (2 * c + 2) t) :=
  let D := 2 * c + 2
  let K := cfgWidth D t
  let uVar : Fin K → Fin (m + K + K) := fun i => Fin.castAdd K (Fin.natAdd m i)
  let vVar : Fin K → Fin (m + K + K) := fun i => Fin.natAdd (m + K) i
  .and
    (fodtcAndList ((List.finRange t).map (fun j => foDTCLogSpaceBound D c (cfgWorkHead D t uVar j))))
    (fodtcOrList ((List.finRange hQ.card).flatMap fun qFin =>
      allInputSyms.flatMap fun a =>
        (allTapeSymTuples t).flatMap fun syms =>
          (M.delta (hQ.ofFin qFin) a syms).map fun out =>
            match out with
            | .halt false => .ff
            | .halt true =>
              .and (foToDTC (foIsConst qFin.val (cfgState uVar)))
                (.and (foToDTC (foReadInput D (cfgInHead uVar) a))
                  (.and (fodtcAndList ((List.finRange t).map fun j =>
                          foDTCReadCell D (cfgWorkHead D t uVar j) (cfgWorkTape D t uVar j) (syms j)))
                    (foToDTC (foIsAcceptCfg D t hQ.card vVar))))
            | .cont q' inDir workAct =>
              .and (foToDTC (foIsConst qFin.val (cfgState uVar)))
                (.and (foToDTC (foReadInput D (cfgInHead uVar) a))
                  (.and (fodtcAndList ((List.finRange t).map fun j =>
                          foDTCReadCell D (cfgWorkHead D t uVar j) (cfgWorkTape D t uVar j) (syms j)))
                    (.and (foToDTC (foIsConst (hQ.toFin q').val (cfgState vVar)))
                      (.and (foToDTC (foMoveInHead D inDir (cfgInHead uVar) (cfgInHead vVar)))
                        (.and (fodtcAndList ((List.finRange t).map fun j =>
                                foToDTC (foMoveWorkHead D (workAct j).2
                                  (cfgWorkHead D t uVar j) (cfgWorkHead D t vVar j))))
                          (fodtcAndList ((List.finRange t).map fun j =>
                            foDTCWriteCell D (cfgWorkHead D t uVar j)
                              (cfgWorkTape D t uVar j) (cfgWorkTape D t vVar j)
                              (syms j) (workAct j).1)))))))))

private theorem detEdge_of_func {n k : Nat} {E : Tuple n k → Tuple n k → Bool}
    (hdet : ∀ u v₁ v₂, E u v₁ = true → E u v₂ = true → v₁ = v₂) (u v : Tuple n k) :
    detEdge E u v = E u v := by
  apply Bool.eq_iff_iff.mpr; rw [detEdge_eq_true]
  exact ⟨fun h => h.1, fun h => ⟨h, fun w hw => hdet u w v hw h⟩⟩

private theorem eval_foIsAcceptCfg {m cardQ t c : Nat} (w : List Bool)
    (hn : max (cardQ + 2) (4 ^ (2 * c + 2) + 4) ≤ w.length)
    (env : Fin m → Fin w.length) (vVar : Fin (cfgWidth (2 * c + 2) t) → Fin m) :
    evalFO (WordStruct.ofList w) env (foIsAcceptCfg (2 * c + 2) t cardQ vVar) = true ↔
      (fun i => env (vVar i)) = acceptLogCfg cardQ t c w.length hn := by
  obtain ⟨hn2, _, h2np1, _, _, _⟩ := logspace_encoding_bounds hn
  have hn0 : 0 < w.length := by omega
  simp only [foIsAcceptCfg, evalFO, Bool.and_eq_true, evalFO_foIsConst, evalFO_foTupleZero,
    evalFO_foAndList, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · rintro ⟨hst, hih, hwh, hwt⟩
    apply cfgTuple_ext (by omega)
    · have h1 : cfgState (acceptLogCfg cardQ t c w.length hn) =
          ⟨cardQ, by have := (logspace_encoding_bounds hn).2.1; omega⟩ := by
        unfold acceptLogCfg; exact mkCfgTuple_state _ _ _ _ _
      exact Fin.ext (by rw [h1]; exact hst)
    · have h1 : cfgInHead (acceptLogCfg cardQ t c w.length hn) = ofLexIdx w.length hn0 (2 * c + 2) 0 := by
        unfold acceptLogCfg; exact mkCfgTuple_inHead _ _ _ _ _
      rw [h1]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn0 (by omega)]; exact hih)
    · intro j
      have h1 : cfgWorkHead (2 * c + 2) t (acceptLogCfg cardQ t c w.length hn) j =
          ofLexIdx w.length hn0 (2 * c + 2) 0 := by
        unfold acceptLogCfg; exact mkCfgTuple_workHead _ _ _ _ _ j
      rw [h1]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn0 (by omega)]; exact hwh j)
    · intro j
      have h1 : cfgWorkTape (2 * c + 2) t (acceptLogCfg cardQ t c w.length hn) j =
          ofLexIdx w.length hn0 (2 * c + 2) 0 := by
        unfold acceptLogCfg; exact mkCfgTuple_workTape _ _ _ _ _ j
      rw [h1]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn0 (by omega)]; exact hwt j)
  · intro hv
    have hst : cfgState (fun i => env (vVar i)) =
        ⟨cardQ, by have := (logspace_encoding_bounds hn).2.1; omega⟩ := by
      rw [hv]; unfold acceptLogCfg; exact mkCfgTuple_state _ _ _ _ _
    have hih : cfgInHead (fun i => env (vVar i)) = ofLexIdx w.length hn0 (2 * c + 2) 0 := by
      rw [hv]; unfold acceptLogCfg; exact mkCfgTuple_inHead _ _ _ _ _
    have hwh : ∀ j, cfgWorkHead (2 * c + 2) t (fun i => env (vVar i)) j =
        ofLexIdx w.length hn0 (2 * c + 2) 0 := fun j => by
      rw [hv]; unfold acceptLogCfg; exact mkCfgTuple_workHead _ _ _ _ _ j
    have hwt : ∀ j, cfgWorkTape (2 * c + 2) t (fun i => env (vVar i)) j =
        ofLexIdx w.length hn0 (2 * c + 2) 0 := fun j => by
      rw [hv]; unfold acceptLogCfg; exact mkCfgTuple_workTape _ _ _ _ _ j
    refine ⟨by simpa [cfgState] using congrArg Fin.val hst,
      by change lexIdx (cfgInHead (fun i => env (vVar i))) = 0; rw [hih, lexIdx_ofLexIdx hn0 (by omega)],
      fun j => by
        change lexIdx (cfgWorkHead (2 * c + 2) t (fun i => env (vVar i)) j) = 0
        rw [hwh j, lexIdx_ofLexIdx hn0 (by omega)],
      fun j => by
        change lexIdx (cfgWorkTape (2 * c + 2) t (fun i => env (vVar i)) j) = 0
        rw [hwt j, lexIdx_ofLexIdx hn0 (by omega)]⟩

private theorem eval_foIsStartCfg {m : Nat} {Q : Type} (hQ : FinStates Q) {t : Nat} (q₀ : Q) (c : Nat)
    (w : List Bool) (hn : max (hQ.card + 2) (4 ^ (2 * c + 2) + 4) ≤ w.length)
    (env : Fin m → Fin w.length) (sVar : Fin (cfgWidth (2 * c + 2) t) → Fin m) :
    evalFO (WordStruct.ofList w) env (foIsStartCfg (2 * c + 2) t (hQ.toFin q₀).val sVar) = true ↔
      (fun i => env (sVar i)) = encodeLogCfg hQ c hn (initConfig q₀ t) := by
  obtain ⟨hn2, _, h2np1, _, _, _⟩ := logspace_encoding_bounds hn
  have hn0 : 0 < w.length := by omega
  simp only [foIsStartCfg, evalFO, Bool.and_eq_true, evalFO_foIsConst, evalFO_foTupleZero,
    evalFO_foTupleConst hn0, evalFO_foAndList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · rintro ⟨hst, hih, hwh, hwt⟩
    apply cfgTuple_ext (by omega)
    · have h1 : cfgState (encodeLogCfg hQ c hn (initConfig q₀ t)) =
          ⟨(hQ.toFin q₀).val, Nat.lt_of_lt_of_le (hQ.toFin q₀).isLt
            (by have := (logspace_encoding_bounds hn).2.1; omega)⟩ := by
        unfold encodeLogCfg; exact mkCfgTuple_state _ _ _ _ _
      exact Fin.ext (by rw [h1]; exact hst)
    · have h1 : cfgInHead (encodeLogCfg hQ c hn (initConfig q₀ t)) =
          ofLexIdx w.length hn0 (2 * c + 2) 0 := by
        unfold encodeLogCfg; exact mkCfgTuple_inHead _ _ _ _ _
      rw [h1]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn0 (by omega)]; exact hih)
    · intro j
      have h1 : cfgWorkHead (2 * c + 2) t (encodeLogCfg hQ c hn (initConfig q₀ t)) j =
          ofLexIdx w.length hn0 (2 * c + 2) 0 := by
        unfold encodeLogCfg; exact mkCfgTuple_workHead _ _ _ _ _ j
      rw [h1]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn0 (by omega)]; exact hwh j)
    · intro j
      have h1 : cfgWorkTape (2 * c + 2) t (encodeLogCfg hQ c hn (initConfig q₀ t)) j =
          ofLexIdx w.length hn0 (2 * c + 2) 1 := by
        unfold encodeLogCfg; simp only [mkCfgTuple_workTape, initConfig, tapeToNat_init]
      rw [h1]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn0 (by omega)]; exact hwt j)
  · intro hs
    have hst : cfgState (fun i => env (sVar i)) =
        ⟨(hQ.toFin q₀).val, Nat.lt_of_lt_of_le (hQ.toFin q₀).isLt
          (by have := (logspace_encoding_bounds hn).2.1; omega)⟩ := by
      rw [hs]; unfold encodeLogCfg; exact mkCfgTuple_state _ _ _ _ _
    have hih : cfgInHead (fun i => env (sVar i)) = ofLexIdx w.length hn0 (2 * c + 2) 0 := by
      rw [hs]; unfold encodeLogCfg; exact mkCfgTuple_inHead _ _ _ _ _
    have hwh : ∀ j, cfgWorkHead (2 * c + 2) t (fun i => env (sVar i)) j =
        ofLexIdx w.length hn0 (2 * c + 2) 0 := fun j => by
      rw [hs]; unfold encodeLogCfg; exact mkCfgTuple_workHead _ _ _ _ _ j
    have hwt : ∀ j, cfgWorkTape (2 * c + 2) t (fun i => env (sVar i)) j =
        ofLexIdx w.length hn0 (2 * c + 2) 1 := fun j => by
      rw [hs]; unfold encodeLogCfg; simp only [mkCfgTuple_workTape, initConfig, tapeToNat_init]
    refine ⟨by simpa [cfgState] using congrArg Fin.val hst,
      by change lexIdx (cfgInHead (fun i => env (sVar i))) = 0; rw [hih, lexIdx_ofLexIdx hn0 (by omega)],
      fun j => by
        change lexIdx (cfgWorkHead (2 * c + 2) t (fun i => env (sVar i)) j) = 0
        rw [hwh j, lexIdx_ofLexIdx hn0 (by omega)],
      fun j => by
        change lexIdx (cfgWorkTape (2 * c + 2) t (fun i => env (sVar i)) j) = 1
        rw [hwt j, lexIdx_ofLexIdx hn0 (by omega)]⟩

private theorem eval_tmStepFormAt_iff (m : Nat) {Q : Type} (hQ : FinStates Q) {t : Nat}
    (M : NTM Q t) (c : Nat) (w : List Bool)
    (hn : max (hQ.card + 2) (4 ^ (2 * c + 2) + 4) ≤ w.length)
    (env : Fin m → Fin w.length) (u v : Tuple w.length (cfgWidth (2 * c + 2) t)) :
    evalFODTC (WordStruct.ofList w) (appendEnv (appendEnv env u) v) (tmStepFormAt m hQ M c) = true ↔
      (∀ j : Fin t, lexIdx (cfgWorkHead (2 * c + 2) t u j) ≤ c * Nat.log2 (w.length + 1) + c) ∧
      ∃ (qFin : Fin hQ.card) (a : InputSym) (syms : Fin t → TapeSym),
        (cfgState u).val = qFin.val ∧
        readInput w (lexIdx (cfgInHead u)) = a ∧
        (∀ j : Fin t, (lexIdx (cfgWorkTape (2 * c + 2) t u j) /
            4 ^ lexIdx (cfgWorkHead (2 * c + 2) t u j)) % 4 = tapeSymB4 (syms j)) ∧
        ((StepOutcome.halt true ∈ M.delta (hQ.ofFin qFin) a syms ∧
            v = acceptLogCfg hQ.card t c w.length hn) ∨
         (∃ q' inDir workAct, StepOutcome.cont q' inDir workAct ∈ M.delta (hQ.ofFin qFin) a syms ∧
            (cfgState v).val = (hQ.toFin q').val ∧
            lexIdx (cfgInHead v) = moveInHead w.length (lexIdx (cfgInHead u)) inDir ∧
            (∀ j : Fin t, lexIdx (cfgWorkHead (2 * c + 2) t v j) =
              moveWorkHead (lexIdx (cfgWorkHead (2 * c + 2) t u j)) (workAct j).2) ∧
            (∀ j : Fin t,
              lexIdx (cfgWorkTape (2 * c + 2) t v j) +
                tapeSymB4 (syms j) * 4 ^ lexIdx (cfgWorkHead (2 * c + 2) t u j) =
              lexIdx (cfgWorkTape (2 * c + 2) t u j) +
                tapeSymB4 (workAct j).1 * 4 ^ lexIdx (cfgWorkHead (2 * c + 2) t u j) ∧
              lexIdx (cfgWorkTape (2 * c + 2) t u j) +
                tapeSymB4 (workAct j).1 * 4 ^ lexIdx (cfgWorkHead (2 * c + 2) t u j) <
                w.length ^ (2 * c + 2)))) := by
  obtain ⟨hn2, _, h2np1, hpow4, hS2, hlogLt⟩ := logspace_encoding_bounds hn
  have hn0 : 0 < w.length := by omega
  have hD1 : 1 ≤ 2 * c + 2 := by omega
  have hD2 : 2 ≤ 2 * c + 2 := by omega
  have hD4 : 4 ≤ w.length ^ (2 * c + 2) := by omega
  have hSlt : c * Nat.log2 (w.length + 1) + c < w.length ^ (2 * c + 2) := by omega
  have huApp : ∀ (idx : Nat) (h : idx < cfgWidth (2 * c + 2) t),
      appendEnv (appendEnv env u) v ⟨m + idx, by omega⟩ = u ⟨idx, h⟩ := fun idx h => by
    have := appendEnv_castAdd (appendEnv env u) v ⟨m + idx, by omega⟩
    have h2 := appendEnv_natAdd env u ⟨idx, h⟩
    exact this.trans h2
  have huApp0 : appendEnv (appendEnv env u) v ⟨m, by unfold cfgWidth; omega⟩ = cfgState u := by
    simpa [cfgState, Nat.add_zero] using huApp 0 (by unfold cfgWidth; omega)
  have huIH : (fun i : Fin (2 * c + 2) =>
      appendEnv (appendEnv env u) v (cfgInHead (fun k => Fin.castAdd (cfgWidth (2 * c + 2) t) (Fin.natAdd m k)) i)) =
      cfgInHead u := funext fun i => by
    simpa [cfgInHead] using huApp (1 + i.val) (by unfold cfgWidth; omega)
  have huWH : ∀ j : Fin t, (fun i : Fin (2 * c + 2) =>
      appendEnv (appendEnv env u) v (cfgWorkHead (2 * c + 2) t
        (fun k => Fin.castAdd (cfgWidth (2 * c + 2) t) (Fin.natAdd m k)) j i)) =
      cfgWorkHead (2 * c + 2) t u j := fun j => funext fun i => by
    have hlt : 1 + (2 * c + 2) + j.val * (2 * c + 2) + i.val < cfgWidth (2 * c + 2) t := by
      unfold cfgWidth
      have h1 : (j.val + 1) * (2 * c + 2) ≤ t * (2 * c + 2) := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    simpa [cfgWorkHead] using huApp _ hlt
  have huWT : ∀ j : Fin t, (fun i : Fin (2 * c + 2) =>
      appendEnv (appendEnv env u) v (cfgWorkTape (2 * c + 2) t
        (fun k => Fin.castAdd (cfgWidth (2 * c + 2) t) (Fin.natAdd m k)) j i)) =
      cfgWorkTape (2 * c + 2) t u j := fun j => funext fun i => by
    have hlt : 1 + (2 * c + 2) + t * (2 * c + 2) + j.val * (2 * c + 2) + i.val < cfgWidth (2 * c + 2) t := by
      unfold cfgWidth
      have h1 : (j.val + 1) * (2 * c + 2) ≤ t * (2 * c + 2) := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    simpa [cfgWorkTape] using huApp _ hlt
  have hvApp : ∀ (idx : Nat) (h : idx < cfgWidth (2 * c + 2) t),
      appendEnv (appendEnv env u) v ⟨m + cfgWidth (2 * c + 2) t + idx, by omega⟩ = v ⟨idx, h⟩ :=
    fun idx h => appendEnv_natAdd (appendEnv env u) v ⟨idx, h⟩
  have hvApp0 : appendEnv (appendEnv env u) v ⟨m + cfgWidth (2 * c + 2) t, by unfold cfgWidth; omega⟩ =
      cfgState v := by
    simpa [cfgState, Nat.add_zero] using hvApp 0 (by unfold cfgWidth; omega)
  have hvIH : (fun i : Fin (2 * c + 2) =>
      appendEnv (appendEnv env u) v (cfgInHead (fun k => Fin.natAdd (m + cfgWidth (2 * c + 2) t) k) i)) =
      cfgInHead v := funext fun i => by
    simpa [cfgInHead] using hvApp (1 + i.val) (by unfold cfgWidth; omega)
  have hvWH : ∀ j : Fin t, (fun i : Fin (2 * c + 2) =>
      appendEnv (appendEnv env u) v (cfgWorkHead (2 * c + 2) t
        (fun k => Fin.natAdd (m + cfgWidth (2 * c + 2) t) k) j i)) =
      cfgWorkHead (2 * c + 2) t v j := fun j => funext fun i => by
    have hlt : 1 + (2 * c + 2) + j.val * (2 * c + 2) + i.val < cfgWidth (2 * c + 2) t := by
      unfold cfgWidth
      have h1 : (j.val + 1) * (2 * c + 2) ≤ t * (2 * c + 2) := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    simpa [cfgWorkHead] using hvApp _ hlt
  have hvWT : ∀ j : Fin t, (fun i : Fin (2 * c + 2) =>
      appendEnv (appendEnv env u) v (cfgWorkTape (2 * c + 2) t
        (fun k => Fin.natAdd (m + cfgWidth (2 * c + 2) t) k) j i)) =
      cfgWorkTape (2 * c + 2) t v j := fun j => funext fun i => by
    have hlt : 1 + (2 * c + 2) + t * (2 * c + 2) + j.val * (2 * c + 2) + i.val < cfgWidth (2 * c + 2) t := by
      unfold cfgWidth
      have h1 : (j.val + 1) * (2 * c + 2) ≤ t * (2 * c + 2) := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    simpa [cfgWorkTape] using hvApp _ hlt
  have hAcc : evalFO (WordStruct.ofList w) (appendEnv (appendEnv env u) v)
      (foIsAcceptCfg (2 * c + 2) t hQ.card (fun i => Fin.natAdd (m + cfgWidth (2 * c + 2) t) i)) = true ↔
      v = acceptLogCfg hQ.card t c w.length hn := by
    have hvF : (fun i : Fin (cfgWidth (2 * c + 2) t) =>
        appendEnv (appendEnv env u) v (Fin.natAdd (m + cfgWidth (2 * c + 2) t) i)) = v :=
      funext fun i => appendEnv_natAdd (appendEnv env u) v i
    simpa [hvF] using eval_foIsAcceptCfg w hn (appendEnv (appendEnv env u) v)
      (fun i => Fin.natAdd (m + cfgWidth (2 * c + 2) t) i)
  simp only [tmStepFormAt, evalFODTC, Bool.and_eq_true, evalFODTC_fodtcAndList, evalFODTC_fodtcOrList,
    List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨hSp, _, ⟨qFin, a, _, syms, _, out, hout, rfl⟩, hEval⟩
    have hSp' : ∀ j : Fin t, lexIdx (cfgWorkHead (2 * c + 2) t u j) ≤ c * Nat.log2 (w.length + 1) + c :=
      fun j => by
        have hj := hSp _ ⟨j, rfl⟩
        have := (evalFODTC_foDTCLogSpaceBound hn2 hD2 c h2np1 hSlt hlogLt _ _ _).mp hj
        rwa [huWH j] at this
    refine ⟨hSp', qFin, a, syms, ?_⟩
    cases out with
    | halt b =>
      cases b with
      | false => simp [evalFODTC] at hEval
      | true =>
        simp only [evalFODTC, Bool.and_eq_true, evalFODTC_foToFODTC, evalFO_foIsConst,
          evalFO_foReadInput w hn0 hD1, evalFODTC_fodtcAndList, List.mem_map,
          List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
          evalFODTC_foDTCReadCell hn0 hD4] at hEval
        obtain ⟨hq, ha, hsyms, hacc⟩ := hEval
        refine ⟨by simpa [cfgState, huApp0] using hq, by rwa [huIH] at ha,
          fun j => by have hj := hsyms j; rwa [huWH j, huWT j] at hj,
          Or.inl ⟨hout, hAcc.mp hacc⟩⟩
    | cont q' inDir workAct =>
      simp only [evalFODTC, Bool.and_eq_true, evalFODTC_foToFODTC, evalFO_foIsConst,
        evalFO_foReadInput w hn0 hD1, evalFODTC_fodtcAndList, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        evalFODTC_foDTCReadCell hn0 hD4, evalFO_foMoveInHead w hn0 hD1,
        evalFO_foMoveWorkHead] at hEval
      obtain ⟨hq, ha, hsyms, hq', hih, hwh, hwt⟩ := hEval
      refine ⟨by simpa [cfgState, huApp0] using hq, by rwa [huIH] at ha,
        fun j => by have hj := hsyms j; rwa [huWH j, huWT j] at hj,
        Or.inr ⟨q', inDir, workAct, hout,
          by simpa [cfgState, hvApp0] using hq',
          by rwa [huIH, hvIH] at hih,
          fun j => by have hj := hwh j; rwa [huWH j, hvWH j] at hj,
          fun j => by
            have hpw : 4 ^ lexIdx (cfgWorkHead (2 * c + 2) t u j) < w.length ^ (2 * c + 2) := by
              have h1 : 4 ^ lexIdx (cfgWorkHead (2 * c + 2) t u j) ≤
                  4 ^ (c * Nat.log2 (w.length + 1) + c + 2) :=
                Nat.pow_le_pow_right (by decide) (by have := hSp' j; omega)
              omega
            have hw := (evalFODTC_foDTCWriteCell hn0 (by omega) _ _ _ _ _ _ _
              (by rwa [huWH j])).mp (hwt j)
            rwa [huWH j, huWT j, hvWT j] at hw⟩⟩
  · rintro ⟨hSp', qFin, a, syms, hq, ha, hsyms, hbr⟩
    refine ⟨fun φ hφ => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := hφ
      exact (evalFODTC_foDTCLogSpaceBound hn2 hD2 c h2np1 hSlt hlogLt _ _ _).mpr
        (by rw [huWH j]; exact hSp' j)
    · rcases hbr with ⟨hout, hv⟩ | ⟨q', inDir, workAct, hout, hq', hih, hwh, hwt⟩
      · refine ⟨_, ⟨qFin, a, mem_allInputSyms a, syms, mem_allTapeSymTuples syms,
          .halt true, hout, rfl⟩, ?_⟩
        simp only [evalFODTC, Bool.and_eq_true, evalFODTC_foToFODTC, evalFO_foIsConst,
          evalFO_foReadInput w hn0 hD1, evalFODTC_fodtcAndList, List.mem_map,
          List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
          evalFODTC_foDTCReadCell hn0 hD4]
        exact ⟨by simpa [cfgState, huApp0] using hq, by rw [huIH]; exact ha,
          fun j => by rw [huWH j, huWT j]; exact hsyms j, hAcc.mpr hv⟩
      · refine ⟨_, ⟨qFin, a, mem_allInputSyms a, syms, mem_allTapeSymTuples syms,
          .cont q' inDir workAct, hout, rfl⟩, ?_⟩
        simp only [evalFODTC, Bool.and_eq_true, evalFODTC_foToFODTC, evalFO_foIsConst,
          evalFO_foReadInput w hn0 hD1, evalFODTC_fodtcAndList, List.mem_map,
          List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
          evalFODTC_foDTCReadCell hn0 hD4, evalFO_foMoveInHead w hn0 hD1,
          evalFO_foMoveWorkHead]
        refine ⟨by simpa [cfgState, huApp0] using hq, by rw [huIH]; exact ha,
          fun j => by rw [huWH j, huWT j]; exact hsyms j,
          by simpa [cfgState, hvApp0] using hq',
          by rw [huIH, hvIH]; exact hih,
          fun j => by rw [huWH j, hvWH j]; exact hwh j, fun j => ?_⟩
        have hpw : 4 ^ lexIdx (cfgWorkHead (2 * c + 2) t u j) < w.length ^ (2 * c + 2) := by
          have h1 : 4 ^ lexIdx (cfgWorkHead (2 * c + 2) t u j) ≤
              4 ^ (c * Nat.log2 (w.length + 1) + c + 2) :=
            Nat.pow_le_pow_right (by decide) (by have := hSp' j; omega)
          omega
        exact (evalFODTC_foDTCWriteCell hn0 (by omega) _ _ _ _ _ _ _
          (by rw [huWH j]; exact hpw)).mpr
          (by rw [huWH j, huWT j, hvWT j]; exact hwt j)

private theorem tmStepFormAt_dtm_det (m : Nat) {Q : Type} (hQ : FinStates Q) {t : Nat}
    (M : DTM Q t) (c : Nat) (w : List Bool)
    (hn : max (hQ.card + 2) (4 ^ (2 * c + 2) + 4) ≤ w.length)
    (env : Fin m → Fin w.length) (u v₁ v₂ : Tuple w.length (cfgWidth (2 * c + 2) t))
    (h1 : evalFODTC (WordStruct.ofList w) (appendEnv (appendEnv env u) v₁)
      (tmStepFormAt m hQ M.toNTM c) = true)
    (h2 : evalFODTC (WordStruct.ofList w) (appendEnv (appendEnv env u) v₂)
      (tmStepFormAt m hQ M.toNTM c) = true) : v₁ = v₂ := by
  obtain ⟨_, q1, a1, s1, hq1, ha1, hs1, hbr1⟩ := (eval_tmStepFormAt_iff m hQ M.toNTM c w hn env u v₁).mp h1
  obtain ⟨_, q2, a2, s2, hq2, ha2, hs2, hbr2⟩ := (eval_tmStepFormAt_iff m hQ M.toNTM c w hn env u v₂).mp h2
  have hqq : q1 = q2 := Fin.ext (by omega)
  have haa : a1 = a2 := ha1.symm.trans ha2
  have hss : s1 = s2 := funext fun j => tapeSymB4_inj ((hs1 j).symm.trans (hs2 j))
  subst hqq haa hss
  rcases hbr1 with ⟨hm1, hv1⟩ | ⟨q1', d1, w1, hm1, hs1', hi1', hwh1', hwt1'⟩ <;>
    rcases hbr2 with ⟨hm2, hv2⟩ | ⟨q2', d2, w2, hm2, hs2', hi2', hwh2', hwt2'⟩
  · exact hv1.trans hv2.symm
  · simp only [DTM.toNTM, List.mem_singleton] at hm1 hm2; rw [← hm1] at hm2; cases hm2
  · simp only [DTM.toNTM, List.mem_singleton] at hm1 hm2; rw [← hm1] at hm2; cases hm2
  · simp only [DTM.toNTM, List.mem_singleton] at hm1 hm2
    have heq : StepOutcome.cont q1' d1 w1 = StepOutcome.cont q2' d2 w2 := hm1.trans hm2.symm
    cases heq
    apply cfgTuple_ext (by omega)
    · exact Fin.ext (by omega)
    · exact lexIdx_injective (hi1'.trans hi2'.symm)
    · intro j; exact lexIdx_injective ((hwh1' j).trans (hwh2' j).symm)
    · intro j
      have h1e := (hwt1' j).1; have h2e := (hwt2' j).1
      exact lexIdx_injective (by omega)

private theorem tmStepFormAt_complete (m : Nat) {Q : Type} (hQ : FinStates Q) {t : Nat}
    (M : NTM Q t) (c : Nat) (w : List Bool)
    (hn : max (hQ.card + 2) (4 ^ (2 * c + 2) + 4) ≤ w.length) (env : Fin m → Fin w.length)
    {steps : Nat} {cfg cfgEnd : TMConfig Q t}
    (hExec : M.Exec w (c * Nat.log2 (w.length + 1) + c) steps cfg cfgEnd true)
    (hIn : cfg.inHead ≤ w.length + 1) :
    Reach (fun u v => evalFODTC (WordStruct.ofList w) (appendEnv (appendEnv env u) v)
        (tmStepFormAt m hQ M c) = true)
      (encodeLogCfg hQ c hn cfg) (acceptLogCfg hQ.card t c w.length hn) := by
  obtain ⟨hn2, _, h2np1, hpow4, hS2, _⟩ := logspace_encoding_bounds hn
  have hn0 : 0 < w.length := by omega
  generalize hbEq : true = b at hExec
  induction hExec with
  | @halt cfg b hS hδ =>
    subst hbEq
    have hstep : evalFODTC (WordStruct.ofList w)
        (appendEnv (appendEnv env (encodeLogCfg hQ c hn cfg))
          (acceptLogCfg hQ.card t c w.length hn)) (tmStepFormAt m hQ M c) = true := by
      rw [eval_tmStepFormAt_iff m hQ M c w hn]
      have hih : lexIdx (cfgInHead (encodeLogCfg hQ c hn cfg)) = cfg.inHead := by
        simp only [encodeLogCfg, mkCfgTuple_inHead]; exact lexIdx_ofLexIdx hn0 (by omega)
      have hwh : ∀ j, lexIdx (cfgWorkHead (2 * c + 2) t (encodeLogCfg hQ c hn cfg) j) =
          cfg.workHead j := fun j => by
        simp only [encodeLogCfg, mkCfgTuple_workHead]
        exact lexIdx_ofLexIdx hn0 (by have := hS j; omega)
      have hwt : ∀ j, lexIdx (cfgWorkTape (2 * c + 2) t (encodeLogCfg hQ c hn cfg) j) =
          tapeToNat (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c) := fun j => by
        simp only [encodeLogCfg, mkCfgTuple_workTape]
        have := tapeToNat_lt (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c)
        have h4 : 4 ^ (c * Nat.log2 (w.length + 1) + c + 1) ≤
            4 ^ (c * Nat.log2 (w.length + 1) + c + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact lexIdx_ofLexIdx hn0 (by omega)
      refine ⟨fun j => by rw [hwh j]; exact hS j, hQ.toFin cfg.state, readInput w cfg.inHead,
        fun j => cfg.workTape j (cfg.workHead j),
        by simp [encodeLogCfg, mkCfgTuple_state], by rw [hih],
        fun j => by
          rw [hwt j, hwh j]
          exact tapeToNat_cell (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c) (cfg.workHead j) (hS j),
        Or.inl ⟨by simpa [hQ.left_inv] using hδ, rfl⟩⟩
    exact .step hstep (.refl _)
  | @step k cfg cfgEnd q' inDir workAct b hS hδ hrest ih =>
    subst hbEq
    have hIn' : (applyStep w cfg q' inDir workAct).inHead ≤ w.length + 1 :=
      moveInHead_le w.length cfg.inHead inDir hIn
    have hstep : evalFODTC (WordStruct.ofList w)
        (appendEnv (appendEnv env (encodeLogCfg hQ c hn cfg))
          (encodeLogCfg hQ c hn (applyStep w cfg q' inDir workAct))) (tmStepFormAt m hQ M c) = true := by
      rw [eval_tmStepFormAt_iff m hQ M c w hn]
      have hih : lexIdx (cfgInHead (encodeLogCfg hQ c hn cfg)) = cfg.inHead := by
        simp only [encodeLogCfg, mkCfgTuple_inHead]; exact lexIdx_ofLexIdx hn0 (by omega)
      have hwh : ∀ j, lexIdx (cfgWorkHead (2 * c + 2) t (encodeLogCfg hQ c hn cfg) j) =
          cfg.workHead j := fun j => by
        simp only [encodeLogCfg, mkCfgTuple_workHead]
        exact lexIdx_ofLexIdx hn0 (by have := hS j; omega)
      have hwt : ∀ j, lexIdx (cfgWorkTape (2 * c + 2) t (encodeLogCfg hQ c hn cfg) j) =
          tapeToNat (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c) := fun j => by
        simp only [encodeLogCfg, mkCfgTuple_workTape]
        have := tapeToNat_lt (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c)
        have h4 : 4 ^ (c * Nat.log2 (w.length + 1) + c + 1) ≤
            4 ^ (c * Nat.log2 (w.length + 1) + c + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact lexIdx_ofLexIdx hn0 (by omega)
      have hih' : lexIdx (cfgInHead (encodeLogCfg hQ c hn (applyStep w cfg q' inDir workAct))) =
          moveInHead w.length cfg.inHead inDir := by
        simp only [encodeLogCfg, mkCfgTuple_inHead, applyStep]
        exact lexIdx_ofLexIdx hn0 (by simp [applyStep] at hIn'; omega)
      have hwh' : ∀ j, lexIdx (cfgWorkHead (2 * c + 2) t
            (encodeLogCfg hQ c hn (applyStep w cfg q' inDir workAct)) j) =
          moveWorkHead (cfg.workHead j) (workAct j).2 := fun j => by
        simp only [encodeLogCfg, mkCfgTuple_workHead, applyStep]
        have hle : moveWorkHead (cfg.workHead j) (workAct j).2 ≤
            c * Nat.log2 (w.length + 1) + c + 1 := by
          have := hS j; cases (workAct j).2 <;> simp [moveWorkHead] <;> omega
        exact lexIdx_ofLexIdx hn0 (by omega)
      have hwt' : ∀ j, lexIdx (cfgWorkTape (2 * c + 2) t
            (encodeLogCfg hQ c hn (applyStep w cfg q' inDir workAct)) j) =
          tapeToNat (writeCell (cfg.workTape j) (cfg.workHead j) (workAct j).1)
            (c * Nat.log2 (w.length + 1) + c) := fun j => by
        simp only [encodeLogCfg, mkCfgTuple_workTape, applyStep]
        have := tapeToNat_lt (writeCell (cfg.workTape j) (cfg.workHead j) (workAct j).1)
          (c * Nat.log2 (w.length + 1) + c)
        have h4 : 4 ^ (c * Nat.log2 (w.length + 1) + c + 1) ≤
            4 ^ (c * Nat.log2 (w.length + 1) + c + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact lexIdx_ofLexIdx hn0 (by omega)
      refine ⟨fun j => by rw [hwh j]; exact hS j, hQ.toFin cfg.state, readInput w cfg.inHead,
        fun j => cfg.workTape j (cfg.workHead j),
        by simp [encodeLogCfg, mkCfgTuple_state], by rw [hih],
        fun j => by
          rw [hwt j, hwh j]
          exact tapeToNat_cell (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c) (cfg.workHead j) (hS j),
        Or.inr ⟨q', inDir, workAct, by simpa [hQ.left_inv] using hδ,
          by simp [encodeLogCfg, mkCfgTuple_state, applyStep],
          by rw [hih, hih'],
          fun j => by rw [hwh j, hwh' j],
          fun j => by
            rw [hwt j, hwt' j, hwh j]
            refine ⟨tapeToNat_writeCell (cfg.workTape j) (cfg.workHead j) (workAct j).1
              (c * Nat.log2 (w.length + 1) + c) (hS j), ?_⟩
            have ht1 := tapeToNat_lt (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c)
            have hpow : 4 ^ cfg.workHead j ≤ 4 ^ (c * Nat.log2 (w.length + 1) + c) :=
              Nat.pow_le_pow_right (by decide) (hS j)
            have hb4 : tapeSymB4 (workAct j).1 ≤ 3 := by have := tapeSymB4_lt (workAct j).1; omega
            have hm : tapeSymB4 (workAct j).1 * 4 ^ cfg.workHead j ≤
                3 * 4 ^ (c * Nat.log2 (w.length + 1) + c) := Nat.mul_le_mul hb4 hpow
            have hp1 : 4 ^ (c * Nat.log2 (w.length + 1) + c + 1) =
                4 * 4 ^ (c * Nat.log2 (w.length + 1) + c) := by rw [Nat.pow_succ']
            have hp2 : 4 ^ (c * Nat.log2 (w.length + 1) + c + 2) =
                4 * 4 ^ (c * Nat.log2 (w.length + 1) + c + 1) := by rw [Nat.pow_succ']
            omega⟩⟩
    exact .step hstep (ih hIn' rfl)

private theorem tmStepFormAt_sound (m : Nat) {Q : Type} (hQ : FinStates Q) {t : Nat}
    (M : NTM Q t) (c : Nat) (w : List Bool)
    (hn : max (hQ.card + 2) (4 ^ (2 * c + 2) + 4) ≤ w.length) (env : Fin m → Fin w.length)
    {u v : Tuple w.length (cfgWidth (2 * c + 2) t)}
    (hr : Reach (fun x y => evalFODTC (WordStruct.ofList w) (appendEnv (appendEnv env x) y)
        (tmStepFormAt m hQ M c) = true) u v)
    (hv : v = acceptLogCfg hQ.card t c w.length hn) :
    ∀ (cfg : TMConfig Q t),
      u = encodeLogCfg hQ c hn cfg →
      cfg.inHead ≤ w.length + 1 →
      (∀ j, cfg.workHead j ≤ c * Nat.log2 (w.length + 1) + c + 1) →
      ∃ steps c_end, M.Exec w (c * Nat.log2 (w.length + 1) + c) steps cfg c_end true := by
  obtain ⟨hn2, _, h2np1, hpow4, hS2, _⟩ := logspace_encoding_bounds hn
  have hn0 : 0 < w.length := by omega
  induction hr with
  | refl =>
    intro cfg hu _ _
    have hst := congrArg (fun x => (cfgState x).val) (hu.symm.trans hv)
    simp only [encodeLogCfg, acceptLogCfg, mkCfgTuple_state] at hst
    have := (hQ.toFin cfg.state).isLt
    omega
  | @step u y z hxy hyz ih =>
    intro cfg hu hIn hWhB
    subst hu
    obtain ⟨hSp, qFin, a, syms, hq, ha, hsyms, hbr⟩ :=
      (eval_tmStepFormAt_iff m hQ M c w hn env (encodeLogCfg hQ c hn cfg) y).mp hxy
    have hih : lexIdx (cfgInHead (encodeLogCfg hQ c hn cfg)) = cfg.inHead := by
      simp only [encodeLogCfg, mkCfgTuple_inHead]; exact lexIdx_ofLexIdx hn0 (by omega)
    have hwh : ∀ j, lexIdx (cfgWorkHead (2 * c + 2) t (encodeLogCfg hQ c hn cfg) j) =
        cfg.workHead j := fun j => by
      simp only [encodeLogCfg, mkCfgTuple_workHead]
      exact lexIdx_ofLexIdx hn0 (by have := hWhB j; omega)
    have hwt : ∀ j, lexIdx (cfgWorkTape (2 * c + 2) t (encodeLogCfg hQ c hn cfg) j) =
        tapeToNat (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c) := fun j => by
      simp only [encodeLogCfg, mkCfgTuple_workTape]
      have := tapeToNat_lt (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c)
      have h4 : 4 ^ (c * Nat.log2 (w.length + 1) + c + 1) ≤
          4 ^ (c * Nat.log2 (w.length + 1) + c + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lexIdx_ofLexIdx hn0 (by omega)
    have hS : ∀ j, cfg.workHead j ≤ c * Nat.log2 (w.length + 1) + c := fun j => by
      rw [← hwh j]; exact hSp j
    have hqEq : hQ.ofFin qFin = cfg.state := by
      simp only [encodeLogCfg, mkCfgTuple_state] at hq
      have : qFin = hQ.toFin cfg.state := Fin.ext hq.symm
      rw [this, hQ.left_inv]
    have haEq : a = readInput w cfg.inHead := by rw [← ha, hih]
    have hsEq : syms = fun j => cfg.workTape j (cfg.workHead j) := funext fun j => by
      have hj := hsyms j
      rw [hwt j, hwh j, tapeToNat_cell (cfg.workTape j) (c * Nat.log2 (w.length + 1) + c)
        (cfg.workHead j) (hS j)] at hj
      exact (tapeSymB4_inj hj).symm
    subst haEq hsEq
    rw [hqEq] at hbr
    rcases hbr with ⟨hδ, _⟩ | ⟨q', inDir, workAct, hδ, hq', hih', hwh', hwt'⟩
    · exact ⟨0, cfg, .halt hS hδ⟩
    · let cfg' := applyStep w cfg q' inDir workAct
      have hIn' : cfg'.inHead ≤ w.length + 1 := moveInHead_le w.length cfg.inHead inDir hIn
      have hWhB' : ∀ j, cfg'.workHead j ≤ c * Nat.log2 (w.length + 1) + c + 1 := fun j => by
        have := hS j; simp only [cfg', applyStep, moveWorkHead]
        cases hd : (workAct j).2 <;> dsimp <;> omega
      have hy : y = encodeLogCfg hQ c hn cfg' := by
        apply cfgTuple_ext (by omega)
        · exact Fin.ext (by simp [encodeLogCfg, mkCfgTuple_state, cfg', applyStep, hq'])
        · rw [encodeLogCfg, mkCfgTuple_inHead]
          apply lexIdx_injective
          have hInLt : cfg'.inHead < w.length ^ (2 * c + 2) := by omega
          rw [hih', hih, lexIdx_ofLexIdx hn0 hInLt]; rfl
        · intro j; rw [encodeLogCfg, mkCfgTuple_workHead]
          apply lexIdx_injective
          have hWhLt : cfg'.workHead j < w.length ^ (2 * c + 2) := by have := hWhB' j; omega
          rw [hwh' j, hwh j, lexIdx_ofLexIdx hn0 hWhLt]; rfl
        · intro j; rw [encodeLogCfg, mkCfgTuple_workTape]
          apply lexIdx_injective
          have htlt := tapeToNat_lt (cfg'.workTape j) (c * Nat.log2 (w.length + 1) + c)
          have h4 : 4 ^ (c * Nat.log2 (w.length + 1) + c + 1) ≤
              4 ^ (c * Nat.log2 (w.length + 1) + c + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [lexIdx_ofLexIdx hn0 (by omega)]
          have h1 := (hwt' j).1
          rw [hwt j, hwh j] at h1
          have h2 := tapeToNat_writeCell (cfg.workTape j) (cfg.workHead j) (workAct j).1
            (c * Nat.log2 (w.length + 1) + c) (hS j)
          exact Nat.add_right_cancel (h1.trans h2.symm)
      obtain ⟨st, c_end, hEx⟩ := ih hv cfg' hy hIn' hWhB'
      exact ⟨st + 1, c_end, .step hS hδ hEx⟩

/-- **`L ⊆ FO(DTC)` (Immerman 1987):** every deterministic logarithmic-space language is definable
in `FO(DTC)` over ordered binary word structures. -/
theorem imm87_L_subset_fodtc {L : Lang} (h : InL L) : InFODTC L := by
  obtain ⟨Q, hQ, t, M, c, hM⟩ := h
  let D := 2 * c + 2
  let K := cfgWidth D t
  let N₀ := max (hQ.card + 2) (4 ^ (2 * c + 2) + 4)
  let sVar : Fin K → Fin (0 + K + K) := fun i => Fin.castAdd K (Fin.natAdd 0 i)
  let tVar : Fin K → Fin (0 + K + K) := fun i => Fin.natAdd (0 + K) i
  let bigForm : FODTCForm 0 :=
    fodtcExistsK K (fodtcExistsK K
      (.and (foToDTC (foIsStartCfg D t (hQ.toFin M.start).val sVar))
        (.and (foToDTC (foIsAcceptCfg D t hQ.card tVar))
          (.dtc K (tmStepFormAt (0 + K + K) hQ M.toNTM c) sVar tVar))))
  refine ⟨.or (foToDTC (smallWordsForm L N₀)) (.and (foToDTC (sizeAtLeastForm N₀)) bigForm), fun w => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [evalFODTC, Bool.or_eq_true, Bool.and_eq_true, evalFODTC_foToFODTC,
    evalFO_smallWordsForm, evalFO_sizeAtLeastForm]
  by_cases hlen : w.length < N₀
  · have hge : ¬(N₀ ≤ w.length) := by omega
    simp [hlen, hge]
  · have hn : N₀ ≤ w.length := by omega
    simp only [hlen, false_and, hn, true_and, false_or, bigForm, evalFODTC_fodtcExistsK,
      tupleAny_eq_true, evalFODTC, Bool.and_eq_true, evalFODTC_foToFODTC, dtcReach_eq_true]
    obtain ⟨steps, c_end, hEx⟩ := hM w
    constructor
    · rintro ⟨s, t', hs, ht', hreach⟩
      have hsp : (fun i => appendEnv (appendEnv Fin.elim0 s) t' (sVar i)) = s :=
        funext fun i => by simp only [sVar]; rw [appendEnv_castAdd, appendEnv_natAdd]
      have htp : (fun i => appendEnv (appendEnv Fin.elim0 s) t' (tVar i)) = t' :=
        funext fun i => by simp only [tVar]; rw [appendEnv_natAdd]
      have hs' : s = encodeLogCfg hQ c hn (initConfig M.start t) :=
        hsp.symm.trans ((eval_foIsStartCfg hQ M.start c w hn _ sVar).mp hs)
      have ht'' : t' = acceptLogCfg hQ.card t c w.length hn :=
        htp.symm.trans ((eval_foIsAcceptCfg w hn _ tVar).mp ht')
      rw [hsp, htp] at hreach
      have hDet : detEdge (fun u v => evalFODTC (WordStruct.ofList w)
          (appendEnv (appendEnv (appendEnv (appendEnv Fin.elim0 s) t') u) v)
          (tmStepFormAt (0 + K + K) hQ M.toNTM c)) =
          (fun u v => evalFODTC (WordStruct.ofList w)
            (appendEnv (appendEnv (appendEnv (appendEnv Fin.elim0 s) t') u) v)
            (tmStepFormAt (0 + K + K) hQ M.toNTM c)) :=
        funext fun x => funext fun y => detEdge_of_func (tmStepFormAt_dtm_det (0 + K + K) hQ M c w hn _) x y
      rw [hDet] at hreach
      obtain ⟨st', c_end', hExN⟩ := tmStepFormAt_sound (0 + K + K) hQ M.toNTM c w hn _ hreach ht''
        (initConfig M.start t) hs' (Nat.zero_le _) (fun _ => Nat.zero_le _)
      exact (DTM.exec_deterministic hEx ((M.toNTM_exec_iff w _ st' _ c_end' true).mp hExN)).2.2
    · intro hLw
      rw [hLw] at hEx
      let s0 := encodeLogCfg hQ c hn (initConfig M.start t)
      let t0 := acceptLogCfg hQ.card t c w.length hn
      have hsp : (fun i => appendEnv (appendEnv Fin.elim0 s0) t0 (sVar i)) = s0 :=
        funext fun i => by simp only [sVar]; rw [appendEnv_castAdd, appendEnv_natAdd]
      have htp : (fun i => appendEnv (appendEnv Fin.elim0 s0) t0 (tVar i)) = t0 :=
        funext fun i => by simp only [tVar]; rw [appendEnv_natAdd]
      refine ⟨s0, t0, (eval_foIsStartCfg hQ M.start c w hn _ sVar).mpr hsp,
        (eval_foIsAcceptCfg w hn _ tVar).mpr htp, ?_⟩
      rw [hsp, htp]
      have hDet : detEdge (fun u v => evalFODTC (WordStruct.ofList w)
          (appendEnv (appendEnv (appendEnv (appendEnv Fin.elim0 s0) t0) u) v)
          (tmStepFormAt (0 + K + K) hQ M.toNTM c)) =
          (fun u v => evalFODTC (WordStruct.ofList w)
            (appendEnv (appendEnv (appendEnv (appendEnv Fin.elim0 s0) t0) u) v)
            (tmStepFormAt (0 + K + K) hQ M.toNTM c)) :=
        funext fun x => funext fun y => detEdge_of_func (tmStepFormAt_dtm_det (0 + K + K) hQ M c w hn _) x y
      rw [hDet]
      exact tmStepFormAt_complete (0 + K + K) hQ M.toNTM c w hn _
        ((M.toNTM_exec_iff w _ steps _ c_end true).mpr hEx) (Nat.zero_le _)

/-- Binds `k` existential variables in `FOTCForm`. -/
def fotcExistsK : ∀ (k : Nat) {m : Nat}, FOTCForm (m + k) → FOTCForm m
  | 0, _, φ => φ
  | k + 1, _, φ => fotcExistsK k (.ex φ)

/-- Semantics of `fotcExistsK`. -/
theorem evalFOTC_fotcExistsK {n : Nat} (S : WordStruct n) :
    ∀ (k : Nat) {m : Nat} (env : Fin m → Fin n) (φ : FOTCForm (m + k)),
      evalFOTC S env (fotcExistsK k φ) = tupleAny n k (fun u => evalFOTC S (appendEnv env u) φ)
  | 0, _, env, φ => by
    have : appendEnv env (fun i : Fin 0 => i.elim0) = env := funext (fun i => by simp [appendEnv])
    simp [fotcExistsK, tupleAny, this]
  | k + 1, m, env, φ => by
    simp only [fotcExistsK, evalFOTC_fotcExistsK S k, evalFOTC]
    apply Bool.eq_iff_iff.mpr; simp only [tupleAny_eq_true, finAny_eq_true]
    constructor
    · rintro ⟨u, v, h⟩
      refine ⟨fun i => if hi : i.val < k then u ⟨i.val, hi⟩ else v, ?_⟩
      have heq : appendEnv env (fun i : Fin (k + 1) => if hi : i.val < k then u ⟨i.val, hi⟩ else v) =
          snocEnv (appendEnv env u) v := by
        funext i; unfold appendEnv snocEnv
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp [h1, h2, show i.val - m < k by omega]
          · simp [h1, h2, show ¬(i.val - m < k) by omega]
      rwa [heq]
    · rintro ⟨u, h⟩
      refine ⟨fun i => u i.castSucc, u (Fin.last k), ?_⟩
      have heq : snocEnv (appendEnv env (fun i => u i.castSucc)) (u (Fin.last k)) = appendEnv env u := by
        funext i; unfold snocEnv appendEnv
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp [h1, h2]
          · have hi : i.val - m = k := by have := i.isLt; omega
            simp [h1, h2]; congr 1; exact Fin.ext hi.symm
      rwa [heq]

/-- **`NL ⊆ FO(TC)` (Immerman 1987):** every nondeterministic logarithmic-space language is
definable in `FO(TC)` over ordered binary word structures. -/
theorem imm87_NL_subset_fotc {L : Lang} (h : InNL L) : InFOTC L := by
  obtain ⟨Q, hQ, t, M, c, hM⟩ := h
  let D := 2 * c + 2
  let K := cfgWidth D t
  let N₀ := max (hQ.card + 2) (4 ^ (2 * c + 2) + 4)
  let sVar : Fin K → Fin (0 + K + K) := fun i => Fin.castAdd K (Fin.natAdd 0 i)
  let tVar : Fin K → Fin (0 + K + K) := fun i => Fin.natAdd (0 + K) i
  let bigForm : FOTCForm 0 :=
    fotcExistsK K (fotcExistsK K
      (.and (foToTC (foIsStartCfg D t (hQ.toFin M.start).val sVar))
        (.and (foToTC (foIsAcceptCfg D t hQ.card tVar))
          (.tc K (fodtcToFOTC (tmStepFormAt (0 + K + K) hQ M c)) sVar tVar))))
  refine ⟨.or (foToTC (smallWordsForm L N₀)) (.and (foToTC (sizeAtLeastForm N₀)) bigForm), fun w => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [evalFOTC, Bool.or_eq_true, Bool.and_eq_true, evalFOTC_foToTC,
    evalFO_smallWordsForm, evalFO_sizeAtLeastForm]
  by_cases hlen : w.length < N₀
  · have hge : ¬(N₀ ≤ w.length) := by omega
    simp [hlen, hge]
  · have hn : N₀ ≤ w.length := by omega
    simp only [hlen, false_and, hn, true_and, false_or, bigForm, evalFOTC_fotcExistsK,
      tupleAny_eq_true, evalFOTC, Bool.and_eq_true, evalFOTC_foToTC, evalFOTC_fodtcToFOTC,
      tcReach_eq_true]
    rw [hM w]
    constructor
    · rintro ⟨s, t', hs, ht', hreach⟩
      have hsp : (fun i => appendEnv (appendEnv Fin.elim0 s) t' (sVar i)) = s :=
        funext fun i => by simp only [sVar]; rw [appendEnv_castAdd, appendEnv_natAdd]
      have htp : (fun i => appendEnv (appendEnv Fin.elim0 s) t' (tVar i)) = t' :=
        funext fun i => by simp only [tVar]; rw [appendEnv_natAdd]
      have hs' : s = encodeLogCfg hQ c hn (initConfig M.start t) :=
        hsp.symm.trans ((eval_foIsStartCfg hQ M.start c w hn _ sVar).mp hs)
      have ht'' : t' = acceptLogCfg hQ.card t c w.length hn :=
        htp.symm.trans ((eval_foIsAcceptCfg w hn _ tVar).mp ht')
      rw [hsp, htp] at hreach
      exact tmStepFormAt_sound (0 + K + K) hQ M c w hn _ hreach ht''
        (initConfig M.start t) hs' (Nat.zero_le _) (fun _ => Nat.zero_le _)
    · rintro ⟨steps, c_end, hEx⟩
      let s0 := encodeLogCfg hQ c hn (initConfig M.start t)
      let t0 := acceptLogCfg hQ.card t c w.length hn
      have hsp : (fun i => appendEnv (appendEnv Fin.elim0 s0) t0 (sVar i)) = s0 :=
        funext fun i => by simp only [sVar]; rw [appendEnv_castAdd, appendEnv_natAdd]
      have htp : (fun i => appendEnv (appendEnv Fin.elim0 s0) t0 (tVar i)) = t0 :=
        funext fun i => by simp only [tVar]; rw [appendEnv_natAdd]
      refine ⟨s0, t0, (eval_foIsStartCfg hQ M.start c w hn _ sVar).mpr hsp,
        (eval_foIsAcceptCfg w hn _ tVar).mpr htp, ?_⟩
      rw [hsp, htp]
      exact tmStepFormAt_complete (0 + K + K) hQ M c w hn _ hEx (Nat.zero_le _)

/-- **`L = FO(DTC)` (Immerman 1987, Theorem 3.3):** deterministic logarithmic space equals
first-order logic with deterministic transitive closure on ordered binary word structures. -/
theorem imm87_L_eq_fodtc (L : Lang) : InL L ↔ InFODTC L :=
  ⟨imm87_L_subset_fodtc, imm87_fodtc_subset_L⟩

/-- **`NL = FO(TC)` (Immerman 1987, Theorem 3.3):** nondeterministic logarithmic space equals
first-order logic with transitive closure on ordered binary word structures. -/
theorem imm87_NL_eq_fotc (L : Lang) : InNL L ↔ InFOTC L :=
  ⟨imm87_NL_subset_fotc, imm87_fotc_subset_NL⟩

/-! ## Section 2: Polynomial-Time (`P = FO(LFP)`) and Polynomial-Space (`PSPACE = FO(PFP)`) Capture -/

/-- Conjunction of a list of `FPForm ar m` formulas. -/
def fpAndList {ar : List Nat} {m : Nat} : List (FPForm ar m) → FPForm ar m
  | [] => .tt
  | φ :: rest => .and φ (fpAndList rest)

/-- Disjunction of a list of `FPForm ar m` formulas. -/
def fpOrList {ar : List Nat} {m : Nat} : List (FPForm ar m) → FPForm ar m
  | [] => .ff
  | φ :: rest => .or φ (fpOrList rest)

/-- `evalLFP` semantics of `fpAndList`. -/
theorem evalLFP_fpAndList {n m : Nat} {ar : List Nat} (S : WordStruct n) (ρ : RelEnv n ar)
    (env : Fin m → Fin n) :
    ∀ (fs : List (FPForm ar m)),
      evalLFP S ρ env (fpAndList fs) = true ↔ ∀ φ ∈ fs, evalLFP S ρ env φ = true
  | [] => by simp [fpAndList, evalLFP]
  | φ :: rest => by
    simp only [fpAndList, evalLFP, Bool.and_eq_true, evalLFP_fpAndList S ρ env rest, List.mem_cons]
    exact ⟨fun ⟨h1, h2⟩ ψ h => h.elim (fun he => he ▸ h1) (h2 ψ),
      fun h => ⟨h φ (Or.inl rfl), fun ψ hm => h ψ (Or.inr hm)⟩⟩

/-- `evalPFP` semantics of `fpAndList`. -/
theorem evalPFP_fpAndList {n m : Nat} {ar : List Nat} (S : WordStruct n) (ρ : RelEnv n ar)
    (env : Fin m → Fin n) :
    ∀ (fs : List (FPForm ar m)),
      evalPFP S ρ env (fpAndList fs) = true ↔ ∀ φ ∈ fs, evalPFP S ρ env φ = true
  | [] => by simp [fpAndList, evalPFP]
  | φ :: rest => by
    simp only [fpAndList, evalPFP, Bool.and_eq_true, evalPFP_fpAndList S ρ env rest, List.mem_cons]
    exact ⟨fun ⟨h1, h2⟩ ψ h => h.elim (fun he => he ▸ h1) (h2 ψ),
      fun h => ⟨h φ (Or.inl rfl), fun ψ hm => h ψ (Or.inr hm)⟩⟩

/-- `evalLFP` semantics of `fpOrList`. -/
theorem evalLFP_fpOrList {n m : Nat} {ar : List Nat} (S : WordStruct n) (ρ : RelEnv n ar)
    (env : Fin m → Fin n) :
    ∀ (fs : List (FPForm ar m)),
      evalLFP S ρ env (fpOrList fs) = true ↔ ∃ φ ∈ fs, evalLFP S ρ env φ = true
  | [] => by simp [fpOrList, evalLFP]
  | φ :: rest => by
    simp only [fpOrList, evalLFP, Bool.or_eq_true, evalLFP_fpOrList S ρ env rest, List.mem_cons]
    exact ⟨fun h => h.elim (fun h1 => ⟨φ, Or.inl rfl, h1⟩) (fun ⟨ψ, hm, h2⟩ => ⟨ψ, Or.inr hm, h2⟩),
      fun ⟨ψ, h, h2⟩ => h.elim (fun he => Or.inl (he ▸ h2)) (fun hm => Or.inr ⟨ψ, hm, h2⟩)⟩

/-- `evalPFP` semantics of `fpOrList`. -/
theorem evalPFP_fpOrList {n m : Nat} {ar : List Nat} (S : WordStruct n) (ρ : RelEnv n ar)
    (env : Fin m → Fin n) :
    ∀ (fs : List (FPForm ar m)),
      evalPFP S ρ env (fpOrList fs) = true ↔ ∃ φ ∈ fs, evalPFP S ρ env φ = true
  | [] => by simp [fpOrList, evalPFP]
  | φ :: rest => by
    simp only [fpOrList, evalPFP, Bool.or_eq_true, evalPFP_fpOrList S ρ env rest, List.mem_cons]
    exact ⟨fun h => h.elim (fun h1 => ⟨φ, Or.inl rfl, h1⟩) (fun ⟨ψ, hm, h2⟩ => ⟨ψ, Or.inr hm, h2⟩),
      fun ⟨ψ, h, h2⟩ => h.elim (fun he => Or.inl (he ▸ h2)) (fun hm => Or.inr ⟨ψ, hm, h2⟩)⟩

/-- `evalPFP` semantics of `fpExistsK`. -/
theorem evalPFP_fpExistsK {n : Nat} (S : WordStruct n) {ar : List Nat} (ρ : RelEnv n ar) :
    ∀ (k : Nat) {m : Nat} (env : Fin m → Fin n) (φ : FPForm ar (m + k)),
      evalPFP S ρ env (fpExistsK k φ) = tupleAny n k (fun u => evalPFP S ρ (appendEnv env u) φ)
  | 0, _, env, φ => by
    have : appendEnv env (fun i : Fin 0 => i.elim0) = env := funext (fun i => by simp [appendEnv])
    simp [fpExistsK, tupleAny, this]
  | k + 1, m, env, φ => by
    simp only [fpExistsK, evalPFP_fpExistsK S ρ k, evalPFP]
    apply Bool.eq_iff_iff.mpr; simp only [tupleAny_eq_true, finAny_eq_true]
    constructor
    · rintro ⟨u, v, h⟩
      refine ⟨fun i => if hi : i.val < k then u ⟨i.val, hi⟩ else v, ?_⟩
      have heq : appendEnv env (fun i : Fin (k + 1) => if hi : i.val < k then u ⟨i.val, hi⟩ else v) =
          snocEnv (appendEnv env u) v := by
        funext i; unfold appendEnv snocEnv
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp [h1, h2, show i.val - m < k by omega]
          · simp [h1, h2, show ¬(i.val - m < k) by omega]
      rwa [heq]
    · rintro ⟨u, h⟩
      refine ⟨fun i => u i.castSucc, u (Fin.last k), ?_⟩
      have heq : snocEnv (appendEnv env (fun i => u i.castSucc)) (u (Fin.last k)) = appendEnv env u := by
        funext i; unfold snocEnv appendEnv
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp [h1, h2]
          · have hi : i.val - m = k := by have := i.isLt; omega
            simp [h1, h2]; congr 1; exact Fin.ext hi.symm
      rwa [heq]

private theorem posIn_fpAndList {ar : List Nat} {m : Nat} (idx : Fin ar.length) :
    ∀ (fs : List (FPForm ar m)), (∀ φ ∈ fs, PosIn idx φ = true) → PosIn idx (fpAndList fs) = true
  | [], _ => rfl
  | φ :: rest, h => by
    simp [fpAndList, PosIn, h φ List.mem_cons_self,
      posIn_fpAndList idx rest (fun ψ hm => h ψ (List.mem_cons_of_mem _ hm))]

private theorem isPosLFP_fpAndList {ar : List Nat} {m : Nat} :
    ∀ (fs : List (FPForm ar m)), (∀ φ ∈ fs, IsPosLFP φ = true) → IsPosLFP (fpAndList fs) = true
  | [], _ => rfl
  | φ :: rest, h => by
    simp [fpAndList, IsPosLFP, h φ List.mem_cons_self,
      isPosLFP_fpAndList rest (fun ψ hm => h ψ (List.mem_cons_of_mem _ hm))]

private theorem posIn_fpOrList {ar : List Nat} {m : Nat} (idx : Fin ar.length) :
    ∀ (fs : List (FPForm ar m)), (∀ φ ∈ fs, PosIn idx φ = true) → PosIn idx (fpOrList fs) = true
  | [], _ => rfl
  | φ :: rest, h => by
    simp [fpOrList, PosIn, h φ List.mem_cons_self,
      posIn_fpOrList idx rest (fun ψ hm => h ψ (List.mem_cons_of_mem _ hm))]

private theorem isPosLFP_fpOrList {ar : List Nat} {m : Nat} :
    ∀ (fs : List (FPForm ar m)), (∀ φ ∈ fs, IsPosLFP φ = true) → IsPosLFP (fpOrList fs) = true
  | [], _ => rfl
  | φ :: rest, h => by
    simp [fpOrList, IsPosLFP, h φ List.mem_cons_self,
      isPosLFP_fpOrList rest (fun ψ hm => h ψ (List.mem_cons_of_mem _ hm))]

private theorem posIn_fpExistsK {ar : List Nat} (idx : Fin ar.length) :
    ∀ (k : Nat) {m : Nat} (φ : FPForm ar (m + k)), PosIn idx φ = true → PosIn idx (fpExistsK k φ) = true
  | 0, _, _, h => h
  | k + 1, _, φ, h => posIn_fpExistsK idx k (.ex φ) h

private theorem isPosLFP_fpExistsK {ar : List Nat} :
    ∀ (k : Nat) {m : Nat} (φ : FPForm ar (m + k)), IsPosLFP φ = true → IsPosLFP (fpExistsK k φ) = true
  | 0, _, _, h => h
  | k + 1, _, φ, h => isPosLFP_fpExistsK k (.ex φ) h

/-- Deterministic execution trace `dtmTrace M w τ`: active configuration `.inl c` or halted output
`.inr b` after `τ` steps of `M` on `w`. -/
def dtmTrace {Q : Type} {t : Nat} (M : DTM Q t) (w : List Bool) : Nat → Sum (TMConfig Q t) Bool
  | 0 => .inl (initConfig M.start t)
  | τ + 1 =>
    match dtmTrace M w τ with
    | .inr b => .inr b
    | .inl c =>
      match M.delta c.state (readInput w c.inHead) (fun j => c.workTape j (c.workHead j)) with
      | .halt b => .inr b
      | .cont q' inDir workAct => .inl (applyStep w c q' inDir workAct)

private theorem dtmTrace_bounds {Q : Type} {t : Nat} (M : DTM Q t) (w : List Bool) :
    ∀ (τ : Nat) (c : TMConfig Q t), dtmTrace M w τ = .inl c →
      c.inHead ≤ w.length + 1 ∧ ∀ j : Fin t, c.workHead j ≤ τ
  | 0, c, h => by
    simp only [dtmTrace, Sum.inl.injEq] at h; subst h
    exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | τ + 1, c, h => by
    simp only [dtmTrace] at h
    cases hp : dtmTrace M w τ with
    | inr _ => rw [hp] at h; cases h
    | inl c0 =>
      rw [hp] at h; dsimp only at h
      obtain ⟨hIn0, hWh0⟩ := dtmTrace_bounds M w τ c0 hp
      cases hd : M.delta c0.state (readInput w c0.inHead) (fun j => c0.workTape j (c0.workHead j)) with
      | halt _ => rw [hd] at h; cases h
      | cont q' inDir workAct =>
        rw [hd] at h; cases h
        refine ⟨moveInHead_le w.length c0.inHead inDir hIn0, fun j => ?_⟩
        simp only [applyStep, moveWorkHead]
        have := hWh0 j; cases hdir : (workAct j).2 <;> dsimp <;> omega

private theorem dtmTrace_halted_mono {Q : Type} {t : Nat} (M : DTM Q t) (w : List Bool) {τ : Nat} {b : Bool}
    (h : dtmTrace M w τ = .inr b) : ∀ r, dtmTrace M w (τ + r) = .inr b
  | 0 => h
  | r + 1 => by
    show (match dtmTrace M w (τ + r) with | Sum.inr b => Sum.inr b | Sum.inl _ => _) = Sum.inr b
    rw [dtmTrace_halted_mono M w h r]

private theorem dtmTrace_unique_halt {Q : Type} {t : Nat} (M : DTM Q t) (w : List Bool)
    {τ₁ τ₂ : Nat} {b₁ b₂ : Bool} (h1 : dtmTrace M w τ₁ = .inr b₁) (h2 : dtmTrace M w τ₂ = .inr b₂) :
    b₁ = b₂ := by
  by_cases hle : τ₁ ≤ τ₂
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
    have := (dtmTrace_halted_mono M w h1 r).symm.trans h2
    exact Sum.inr.inj this
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show τ₂ ≤ τ₁ by omega)
    rw [hr] at h1
    have := (dtmTrace_halted_mono M w h2 r).symm.trans h1
    exact (Sum.inr.inj this).symm

private theorem dtmTrace_of_exec_from {Q : Type} {t : Nat} (M : DTM Q t) (w : List Bool) {S steps : Nat}
    {c c_end : TMConfig Q t} {b : Bool} (hExec : M.Exec w S steps c c_end b) :
    ∀ τ, dtmTrace M w τ = .inl c → dtmTrace M w (τ + steps + 1) = .inr b := by
  induction hExec with
  | @halt c b _ hδ =>
    intro τ hτ
    show (match dtmTrace M w (τ + 0) with | Sum.inr b => Sum.inr b | Sum.inl _ => _) = Sum.inr b
    simp only [Nat.add_zero, hτ, hδ]
  | @step k c c_end q' inDir workAct b _ hδ _ ih =>
    intro τ hτ
    have hnext : dtmTrace M w (τ + 1) = .inl (applyStep w c q' inDir workAct) := by
      simp only [dtmTrace, hτ, hδ]
    have hres := ih (τ + 1) hnext
    rwa [show τ + 1 + k + 1 = τ + (k + 1) + 1 by omega] at hres

private theorem poly_encoding_bounds {cardQ t c k n : Nat}
    (hn : max (max (cardQ + 4) (3 + 2 * t + 4)) (max 4 (2 * c * 2 ^ k + 2 * c + 4)) ≤ n) :
    let D := k + 2
    4 ≤ n ∧ cardQ + 4 ≤ n ∧ 3 + 2 * t + 4 ≤ n ∧ n + 1 < n ^ D ∧ c * (n + 1) ^ k + c + 2 < n ^ D := by
  intro D
  have hq : cardQ + 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have ht : 3 + 2 * t + 4 ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h4 : 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hc : 2 * c * 2 ^ k + 2 * c + 4 ≤ n :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hnp1 : n + 1 < n ^ D := by
    have h1 : n ^ 2 ≤ n ^ D := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * n ≤ n * n := Nat.mul_le_mul_right n h4
    rw [Nat.pow_two] at h1; omega
  have hpoly : c * (n + 1) ^ k + c + 2 < n ^ D := by
    have h1 : (n + 1) ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : (2 * n) ^ k = 2 ^ k * n ^ k := Nat.mul_pow 2 n k
    have h3 : c * (n + 1) ^ k ≤ (c * 2 ^ k) * n ^ k := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (h2 ▸ h1)
    have hnk : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
    have h4' : c + 2 ≤ (c + 2) * n ^ k := Nat.le_mul_of_pos_right _ hnk
    have hsum : c * (n + 1) ^ k + c + 2 ≤ (c * 2 ^ k + (c + 2)) * n ^ k := by
      rw [Nat.add_mul]; omega
    have hc' : c * 2 ^ k + (c + 2) < n := by
      have : 2 * c * 2 ^ k = 2 * (c * 2 ^ k) := Nat.mul_assoc 2 c (2 ^ k)
      omega
    have hlt : (c * 2 ^ k + (c + 2)) * n ^ k < n * n ^ k :=
      Nat.mul_lt_mul_of_pos_right hc' hnk
    have hpow : n * n ^ k ≤ n ^ D := by
      rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨h4, hq, ht, hnp1, hpoly⟩

/-- Width of a polynomial-time tableau relation tuple `(tag, tm, pos, val)`. -/
abbrev pArity (D : Nat) : Nat := 1 + D + D + 1

/-- Tag coordinate of a `pArity D` tuple. -/
def pTag {α : Type} {D : Nat} (u : Fin (pArity D) → α) : α := u ⟨0, by unfold pArity; omega⟩

/-- Time `D`-tuple slice of a `pArity D` tuple. -/
def pTm {α : Type} {D : Nat} (u : Fin (pArity D) → α) : Fin D → α :=
  fun i => u ⟨1 + i.val, by unfold pArity; omega⟩

/-- Position `D`-tuple slice of a `pArity D` tuple. -/
def pPos {α : Type} {D : Nat} (u : Fin (pArity D) → α) : Fin D → α :=
  fun i => u ⟨1 + D + i.val, by unfold pArity; omega⟩

/-- Value coordinate of a `pArity D` tuple. -/
def pVal {α : Type} {D : Nat} (u : Fin (pArity D) → α) : α :=
  u ⟨1 + D + D, by unfold pArity; omega⟩

/-- Packs `(tag, tm, pos, val)` into a `pArity D` tuple. -/
def packP {α : Type} {D : Nat} (tg : α) (tm pos : Fin D → α) (vl : α) : Fin (pArity D) → α :=
  fun idx =>
    if h0 : idx.val = 0 then tg
    else if h1 : idx.val < 1 + D then tm ⟨idx.val - 1, by omega⟩
    else if h2 : idx.val < 1 + D + D then pos ⟨idx.val - (1 + D), by omega⟩
    else vl

private theorem packP_tag {α : Type} {D : Nat} (tg : α) (tm pos : Fin D → α) (vl : α) :
    pTag (packP tg tm pos vl) = tg := by simp [pTag, packP]

private theorem packP_tm {α : Type} {D : Nat} (tg : α) (tm pos : Fin D → α) (vl : α) :
    pTm (packP tg tm pos vl) = tm := funext fun i => by simp [pTm, packP, i.isLt]

private theorem packP_pos {α : Type} {D : Nat} (tg : α) (tm pos : Fin D → α) (vl : α) :
    pPos (packP tg tm pos vl) = pos := funext fun i => by
  simp [pPos, packP, show ¬(1 + D + i.val < 1 + D) by omega, i.isLt]

private theorem packP_val {α : Type} {D : Nat} (tg : α) (tm pos : Fin D → α) (vl : α) :
    pVal (packP tg tm pos vl) = vl := by
  simp [pVal, packP, show ¬(1 + D + D < 1 + D) by omega]

private theorem pTuple_ext {α : Type} {D : Nat} {u v : Fin (pArity D) → α}
    (h1 : pTag u = pTag v) (h2 : pTm u = pTm v) (h3 : pPos u = pPos v) (h4 : pVal u = pVal v) :
    u = v := by
  funext idx
  by_cases c0 : idx.val = 0
  · have : idx = ⟨0, by unfold pArity; omega⟩ := Fin.ext c0; rw [this]; exact h1
  · by_cases c1 : idx.val < 1 + D
    · have heq : (⟨1 + (idx.val - 1), by unfold pArity; omega⟩ : Fin (pArity D)) = idx :=
        Fin.ext (by dsimp; omega)
      simpa [pTm, heq] using congrFun h2 ⟨idx.val - 1, by omega⟩
    · by_cases c2 : idx.val < 1 + D + D
      · have heq : (⟨1 + D + (idx.val - (1 + D)), by unfold pArity; omega⟩ : Fin (pArity D)) = idx :=
          Fin.ext (by dsimp; omega)
        simpa [pPos, heq] using congrFun h3 ⟨idx.val - (1 + D), by omega⟩
      · have : idx = ⟨1 + D + D, by unfold pArity; omega⟩ :=
          Fin.ext (by have := idx.isLt; unfold pArity at this; dsimp; omega)
        rw [this]; exact h4

private theorem map_packP {α β : Type} {D : Nat} (f : α → β) (tg : α) (tm pos : Fin D → α) (vl : α) :
    (fun i => f (packP tg tm pos vl i)) =
      packP (f tg) (fun i => f (tm i)) (fun i => f (pos i)) (f vl) :=
  pTuple_ext (by simp [pTag, packP])
    (funext fun i => by simp [pTm, packP, i.isLt])
    (funext fun i => by simp [pPos, packP, show ¬(1 + D + i.val < 1 + D) by omega, i.isLt])
    (by simp [pVal, packP, show ¬(1 + D + D < 1 + D) by omega])

private def pRelConst {m : Nat} (D tgC vlC : Nat) (tm : Fin D → Fin m) : FPForm [pArity D] m :=
  let tg : Fin (m + 1 + 1 + D) := Fin.castAdd D (Fin.last m).castSucc
  let vl : Fin (m + 1 + 1 + D) := Fin.castAdd D (Fin.last (m + 1))
  let zp : Fin D → Fin (m + 1 + 1 + D) := fun i => Fin.natAdd (m + 1 + 1) i
  let tm' : Fin D → Fin (m + 1 + 1 + D) := fun i => Fin.castAdd D (tm i).castSucc.castSucc
  .ex (.ex (fpExistsK D (.and (foToFP (foIsConst tgC tg))
    (.and (foToFP (foIsConst vlC vl))
      (.and (foToFP (foTupleZero D zp)) (.rel ⟨0, Nat.zero_lt_succ 0⟩ (packP tg tm' zp vl)))))))

private def pRelAtPos {m : Nat} (D tgC : Nat) (tm pos : Fin D → Fin m) (vl : Fin m) :
    FPForm [pArity D] m :=
  let tg : Fin (m + 1) := Fin.last m
  .ex (.and (foToFP (foIsConst tgC tg))
    (.rel ⟨0, Nat.zero_lt_succ 0⟩ (packP tg (fun i => (tm i).castSucc) (fun i => (pos i).castSucc) vl.castSucc)))

private def pRelPosConst {m : Nat} (D tgC vlC : Nat) (tm pos : Fin D → Fin m) : FPForm [pArity D] m :=
  let tg : Fin (m + 1 + 1) := (Fin.last m).castSucc
  let vl : Fin (m + 1 + 1) := Fin.last (m + 1)
  .ex (.ex (.and (foToFP (foIsConst tgC tg))
    (.and (foToFP (foIsConst vlC vl))
      (.rel ⟨0, Nat.zero_lt_succ 0⟩
        (packP tg (fun i => (tm i).castSucc.castSucc) (fun i => (pos i).castSucc.castSucc) vl)))))

private def pRelHaltVar {m : Nat} (D : Nat) (tm : Fin D → Fin m) (vl : Fin m) : FPForm [pArity D] m :=
  let tg : Fin (m + 1 + D) := Fin.castAdd D (Fin.last m)
  let zp : Fin D → Fin (m + 1 + D) := fun i => Fin.natAdd (m + 1) i
  .ex (fpExistsK D (.and (foToFP (foIsConst 2 tg))
    (.and (foToFP (foTupleZero D zp))
      (.rel ⟨0, Nat.zero_lt_succ 0⟩
        (packP tg (fun i => Fin.castAdd D (tm i).castSucc) zp (Fin.castAdd D vl.castSucc))))))

private theorem evalLFP_pRelConst {n m D tgC vlC : Nat} (hn : 0 < n) (htg : tgC < n) (hvl : vlC < n)
    (S : WordStruct n) (R : Rel n (pArity D)) (env : Fin m → Fin n) (tm : Fin D → Fin m) :
    evalLFP S (.cons R .nil) env (pRelConst D tgC vlC tm) = true ↔
      R (packP ⟨tgC, htg⟩ (fun i => env (tm i)) (ofLexIdx n hn D 0) ⟨vlC, hvl⟩) = true := by
  simp only [pRelConst, evalLFP, finAny_eq_true, evalLFP_fpExistsK, tupleAny_eq_true,
    Bool.and_eq_true, evalLFP_foToFP, evalFO_foIsConst, evalFO_foTupleZero, RelEnv.get_zero]
  constructor
  · rintro ⟨tg, vl, zp, h1, h2, h3, hR⟩
    erw [map_packP (appendEnv (snocEnv (snocEnv env tg) vl) zp)] at hR
    simp only [appendEnv_castAdd, appendEnv_natAdd, snocEnv_castSucc, snocEnv_last] at h1 h2 h3 hR
    have htg' : tg = ⟨tgC, htg⟩ := Fin.ext h1
    have hvl' : vl = ⟨vlC, hvl⟩ := Fin.ext h2
    have hzp' : zp = ofLexIdx n hn D 0 := lexIdx_injective (by
      rw [lexIdx_ofLexIdx hn (Nat.pow_pos hn)]; exact h3)
    simpa [htg', hvl', hzp'] using hR
  · intro hR
    refine ⟨⟨tgC, htg⟩, ⟨vlC, hvl⟩, ofLexIdx n hn D 0, ?_, ?_, ?_, ?_⟩
    · simp [appendEnv_castAdd, snocEnv_castSucc, snocEnv_last]
    · simp [appendEnv_castAdd, snocEnv_last]
    · simpa [appendEnv_natAdd] using lexIdx_ofLexIdx hn (Nat.pow_pos hn)
    · erw [map_packP (appendEnv (snocEnv (snocEnv env ⟨tgC, htg⟩) ⟨vlC, hvl⟩) (ofLexIdx n hn D 0))]
      simpa [appendEnv_castAdd, appendEnv_natAdd, snocEnv_castSucc, snocEnv_last] using hR

private theorem evalLFP_pRelAtPos {n m D tgC : Nat} (htg : tgC < n) (S : WordStruct n)
    (R : Rel n (pArity D)) (env : Fin m → Fin n) (tm pos : Fin D → Fin m) (vl : Fin m) :
    evalLFP S (.cons R .nil) env (pRelAtPos D tgC tm pos vl) = true ↔
      R (packP ⟨tgC, htg⟩ (fun i => env (tm i)) (fun i => env (pos i)) (env vl)) = true := by
  simp only [pRelAtPos, evalLFP, finAny_eq_true, Bool.and_eq_true, evalLFP_foToFP,
    evalFO_foIsConst, snocEnv_last, RelEnv.get_zero]
  constructor
  · rintro ⟨tg, h1, hR⟩
    erw [map_packP (snocEnv env tg)] at hR
    have htg' : tg = ⟨tgC, htg⟩ := Fin.ext h1
    simpa [snocEnv_castSucc, snocEnv_last, htg'] using hR
  · intro hR
    refine ⟨⟨tgC, htg⟩, rfl, ?_⟩
    erw [map_packP (snocEnv env ⟨tgC, htg⟩)]; simpa [snocEnv_castSucc, snocEnv_last] using hR

private theorem evalLFP_pRelPosConst {n m D tgC vlC : Nat} (htg : tgC < n) (hvl : vlC < n)
    (S : WordStruct n) (R : Rel n (pArity D)) (env : Fin m → Fin n) (tm pos : Fin D → Fin m) :
    evalLFP S (.cons R .nil) env (pRelPosConst D tgC vlC tm pos) = true ↔
      R (packP ⟨tgC, htg⟩ (fun i => env (tm i)) (fun i => env (pos i)) ⟨vlC, hvl⟩) = true := by
  simp only [pRelPosConst, evalLFP, finAny_eq_true, Bool.and_eq_true, evalLFP_foToFP,
    evalFO_foIsConst, snocEnv_castSucc, snocEnv_last, RelEnv.get_zero]
  constructor
  · rintro ⟨tg, vl, h1, h2, hR⟩
    erw [map_packP (snocEnv (snocEnv env tg) vl)] at hR
    have htg' : tg = ⟨tgC, htg⟩ := Fin.ext h1
    have hvl' : vl = ⟨vlC, hvl⟩ := Fin.ext h2
    simpa [snocEnv_castSucc, snocEnv_last, htg', hvl'] using hR
  · intro hR
    refine ⟨⟨tgC, htg⟩, ⟨vlC, hvl⟩, rfl, rfl, ?_⟩
    erw [map_packP (snocEnv (snocEnv env ⟨tgC, htg⟩) ⟨vlC, hvl⟩)]
    simpa [snocEnv_castSucc, snocEnv_last] using hR

private theorem evalLFP_pRelHaltVar {n m D : Nat} (hn : 2 < n) (S : WordStruct n)
    (R : Rel n (pArity D)) (env : Fin m → Fin n) (tm : Fin D → Fin m) (vl : Fin m) :
    evalLFP S (.cons R .nil) env (pRelHaltVar D tm vl) = true ↔
      R (packP ⟨2, hn⟩ (fun i => env (tm i)) (ofLexIdx n (by omega) D 0) (env vl)) = true := by
  have hn0 : 0 < n := by omega
  simp only [pRelHaltVar, evalLFP, finAny_eq_true, evalLFP_fpExistsK, tupleAny_eq_true,
    Bool.and_eq_true, evalLFP_foToFP, evalFO_foIsConst, evalFO_foTupleZero, RelEnv.get_zero]
  constructor
  · rintro ⟨tg, zp, h1, h2, hR⟩
    erw [map_packP (appendEnv (snocEnv env tg) zp)] at hR
    simp only [appendEnv_castAdd, appendEnv_natAdd, snocEnv_castSucc, snocEnv_last] at h1 h2 hR
    have htg' : tg = ⟨2, hn⟩ := Fin.ext h1
    have hzp' : zp = ofLexIdx n hn0 D 0 := lexIdx_injective (by
      rw [lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)]; exact h2)
    simpa [htg', hzp'] using hR
  · intro hR
    refine ⟨⟨2, hn⟩, ofLexIdx n hn0 D 0, ?_, ?_, ?_⟩
    · simp [appendEnv_castAdd, snocEnv_last]
    · simpa [appendEnv_natAdd] using lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)
    · erw [map_packP (appendEnv (snocEnv env ⟨2, hn⟩) (ofLexIdx n hn0 D 0))]
      simpa [appendEnv_castAdd, appendEnv_natAdd, snocEnv_castSucc, snocEnv_last] using hR

/-- Purely positive `FO(LFP)` inductive body defining the polynomial-time deterministic Turing
machine tableau `ExactTrace(tag, tm, pos, val)`. -/
def pTableauBody {Q : Type} (hQ : FinStates Q) {t : Nat} (M : DTM Q t) (D m : Nat) :
    FPForm [pArity D] (m + pArity D) :=
  let uVar : Fin (pArity D) → Fin (m + pArity D) := fun i => Fin.natAdd m i
  let tg := pTag uVar
  let tm := pTm uVar
  let pos := pPos uVar
  let vl := pVal uVar
  let baseClause : FPForm [pArity D] (m + pArity D) :=
    foToFP (.and (foTupleZero D tm)
      (.or (.and (foIsConst 0 tg) (.and (foTupleZero D pos) (foIsConst (hQ.toFin M.start).val vl)))
        (.or (.and (foIsConst 1 tg) (.and (foTupleZero D pos) (foIsConst 0 vl)))
          (.or (foOrList ((List.finRange t).map fun j =>
                  .and (foIsConst (3 + j.val) tg) (.and (foTupleZero D pos) (foIsConst 0 vl))))
            (foOrList ((List.finRange t).map fun j =>
              .and (foIsConst (3 + t + j.val) tg)
                (.or (.and (foTupleZero D pos) (foIsConst TapeSym.bos.encode vl))
                  (.and (.not (foTupleZero D pos)) (foIsConst TapeSym.blank.encode vl)))))))))
  let m1 := m + pArity D
  let tg1 : Fin (m1 + D) := Fin.castAdd D tg
  let tm1 : Fin D → Fin (m1 + D) := fun i => Fin.castAdd D (tm i)
  let pos1 : Fin D → Fin (m1 + D) := fun i => Fin.castAdd D (pos i)
  let vl1 : Fin (m1 + D) := Fin.castAdd D vl
  let tm' : Fin D → Fin (m1 + D) := fun i => Fin.natAdd m1 i
  let ih2 : Fin D → Fin (m1 + D + D) := fun i => Fin.natAdd (m1 + D) i
  let liftD (x : Fin D → Fin (m1 + D)) : Fin D → Fin (m1 + D + D) := fun i => Fin.castAdd D (x i)
  let haltProp : FPForm [pArity D] (m1 + D) :=
    .and (foToFP (.and (foIsConst 2 tg1) (foTupleZero D pos1))) (pRelHaltVar D tm' vl1)
  let activeClauses : FPForm [pArity D] (m1 + D) :=
    fpOrList ((List.finRange hQ.card).flatMap fun qFin =>
      allInputSyms.flatMap fun a =>
        (allTapeSymTuples t).map fun syms =>
          let guard : FPForm [pArity D] (m1 + D) :=
            .and (pRelConst D 0 qFin.val tm')
              (.and (fpExistsK D (.and (pRelPosConst D 1 0 (liftD tm') ih2)
                      (foToFP (foReadInput D ih2 a))))
                (fpAndList ((List.finRange t).map fun j =>
                  fpExistsK D (.and (pRelPosConst D (3 + j.val) 0 (liftD tm') ih2)
                    (pRelPosConst D (3 + t + j.val) (syms j).encode (liftD tm') ih2)))))
          let effect : FPForm [pArity D] (m1 + D) :=
            match M.delta (hQ.ofFin qFin) a syms with
            | .halt b =>
              foToFP (.and (foIsConst 2 tg1) (.and (foTupleZero D pos1)
                (foIsConst (if b then 1 else 0) vl1)))
            | .cont q' inDir workAct =>
              .or (foToFP (.and (foIsConst 0 tg1) (.and (foTupleZero D pos1)
                    (foIsConst (hQ.toFin q').val vl1))))
                (.or (.and (foToFP (.and (foIsConst 1 tg1) (foIsConst 0 vl1)))
                      (fpExistsK D (.and (pRelPosConst D 1 0 (liftD tm') ih2)
                        (foToFP (foMoveInHead D inDir ih2 (liftD pos1))))))
                  (.or (fpOrList ((List.finRange t).map fun j =>
                          .and (foToFP (.and (foIsConst (3 + j.val) tg1) (foIsConst 0 vl1)))
                            (fpExistsK D (.and (pRelPosConst D (3 + j.val) 0 (liftD tm') ih2)
                              (foToFP (foMoveWorkHead D (workAct j).2 ih2 (liftD pos1)))))))
                    (fpOrList ((List.finRange t).map fun j =>
                      .and (foToFP (foIsConst (3 + t + j.val) tg1))
                        (fpExistsK D (.and (pRelPosConst D (3 + j.val) 0 (liftD tm') ih2)
                          (.or (foToFP (.and (foTupleEq D (liftD pos1) ih2)
                                (foIsConst (workAct j).1.encode (Fin.castAdd D vl1))))
                            (.and (foToFP (.not (foTupleEq D (liftD pos1) ih2)))
                              (pRelAtPos D (3 + t + j.val) (liftD tm') (liftD pos1)
                                (Fin.castAdd D vl1))))))))))
          .and guard effect)
  .or baseClause (fpExistsK D (.and (foToFP (foTupleSucc D tm' tm1)) (.or haltProp activeClauses)))

private theorem pTableauBody_pos {Q : Type} (hQ : FinStates Q) {t : Nat} (M : DTM Q t) (D m : Nat) :
    PosIn (ar := [pArity D]) 0 (pTableauBody hQ M D m) = true ∧
    IsPosLFP (pTableauBody hQ M D m) = true := by
  have hF : ∀ {m : Nat} (φ : FOForm m),
      PosIn (ar := [pArity D]) 0 (foToFP φ) = true ∧
      IsPosLFP (foToFP (ar := [pArity D]) φ) = true := fun φ =>
    ⟨((foToFP_pos (ar := [pArity D]) φ).1 0).1, (foToFP_pos (ar := [pArity D]) φ).2⟩
  have hRC : ∀ {m : Nat} (tgC vlC : Nat) (tm : Fin D → Fin m),
      PosIn (ar := [pArity D]) 0 (pRelConst D tgC vlC tm) = true ∧
      IsPosLFP (pRelConst D tgC vlC tm) = true := fun tgC vlC tm => by
    constructor
    · simp only [pRelConst, PosIn]
      exact posIn_fpExistsK _ D _ (by simp [PosIn, (hF _).1])
    · simp only [pRelConst, IsPosLFP]
      exact isPosLFP_fpExistsK D _ (by simp [IsPosLFP, (hF _).2])
  have hRP : ∀ {m : Nat} (tgC vlC : Nat) (tm pos : Fin D → Fin m),
      PosIn (ar := [pArity D]) 0 (pRelPosConst D tgC vlC tm pos) = true ∧
      IsPosLFP (pRelPosConst D tgC vlC tm pos) = true := fun tgC vlC tm pos => by
    constructor <;> simp [pRelPosConst, PosIn, IsPosLFP, (hF _).1, (hF _).2]
  have hRA : ∀ {m : Nat} (tgC : Nat) (tm pos : Fin D → Fin m) (vl : Fin m),
      PosIn (ar := [pArity D]) 0 (pRelAtPos D tgC tm pos vl) = true ∧
      IsPosLFP (pRelAtPos D tgC tm pos vl) = true := fun tgC tm pos vl => by
    constructor <;> simp [pRelAtPos, PosIn, IsPosLFP, (hF _).1, (hF _).2]
  have hRH : ∀ {m : Nat} (tm : Fin D → Fin m) (vl : Fin m),
      PosIn (ar := [pArity D]) 0 (pRelHaltVar D tm vl) = true ∧
      IsPosLFP (pRelHaltVar D tm vl) = true := fun tm vl => by
    constructor
    · simp only [pRelHaltVar, PosIn]
      exact posIn_fpExistsK _ D _ (by simp [PosIn, (hF _).1])
    · simp only [pRelHaltVar, IsPosLFP]
      exact isPosLFP_fpExistsK D _ (by simp [IsPosLFP, (hF _).2])
  unfold pTableauBody
  constructor
  · simp only [PosIn, (hF _).1, Bool.true_and]
    apply posIn_fpExistsK
    simp only [PosIn, (hF _).1, (hRH _ _).1, Bool.true_and]
    apply posIn_fpOrList; intro φ hφ
    simp only [List.mem_flatMap, List.mem_map] at hφ
    obtain ⟨qFin, _, a, _, syms, _, rfl⟩ := hφ
    simp only [PosIn, (hRC _ _ _).1, Bool.true_and, Bool.and_eq_true]
    refine ⟨⟨posIn_fpExistsK _ D _ (by simp [PosIn, (hRP _ _ _ _).1, (hF _).1]),
      posIn_fpAndList _ _ (fun ψ hψ => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
        exact posIn_fpExistsK _ D _ (by simp [PosIn, (hRP _ _ _ _).1]))⟩, ?_⟩
    cases M.delta (hQ.ofFin qFin) a syms with
    | halt b => exact (hF _).1
    | cont q' inDir workAct =>
      simp only [PosIn, (hF _).1, Bool.true_and, Bool.and_eq_true]
      refine ⟨posIn_fpExistsK _ D _ (by simp [PosIn, (hRP _ _ _ _).1, (hF _).1]),
        posIn_fpOrList _ _ (fun ψ hψ => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
          simp only [PosIn, (hF _).1, Bool.true_and]
          exact posIn_fpExistsK _ D _ (by simp [PosIn, (hRP _ _ _ _).1, (hF _).1])),
        posIn_fpOrList _ _ (fun ψ hψ => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
          simp only [PosIn, (hF _).1, Bool.true_and]
          exact posIn_fpExistsK _ D _ (by simp [PosIn, (hRP _ _ _ _).1, (hF _).1, (hRA _ _ _ _).1]))⟩
  · simp only [IsPosLFP, (hF _).2, Bool.true_and]
    apply isPosLFP_fpExistsK
    simp only [IsPosLFP, (hF _).2, (hRH _ _).2, Bool.true_and]
    apply isPosLFP_fpOrList; intro φ hφ
    simp only [List.mem_flatMap, List.mem_map] at hφ
    obtain ⟨qFin, _, a, _, syms, _, rfl⟩ := hφ
    simp only [IsPosLFP, (hRC _ _ _).2, Bool.true_and, Bool.and_eq_true]
    refine ⟨⟨isPosLFP_fpExistsK D _ (by simp [IsPosLFP, (hRP _ _ _ _).2, (hF _).2]),
      isPosLFP_fpAndList _ (fun ψ hψ => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
        exact isPosLFP_fpExistsK D _ (by simp [IsPosLFP, (hRP _ _ _ _).2]))⟩, ?_⟩
    cases M.delta (hQ.ofFin qFin) a syms with
    | halt b => exact (hF _).2
    | cont q' inDir workAct =>
      simp only [IsPosLFP, (hF _).2, Bool.true_and, Bool.and_eq_true]
      refine ⟨isPosLFP_fpExistsK D _ (by simp [IsPosLFP, (hRP _ _ _ _).2, (hF _).2]),
        isPosLFP_fpOrList _ (fun ψ hψ => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
          simp only [IsPosLFP, (hF _).2, Bool.true_and]
          exact isPosLFP_fpExistsK D _ (by simp [IsPosLFP, (hRP _ _ _ _).2, (hF _).2])),
        isPosLFP_fpOrList _ (fun ψ hψ => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
          simp only [IsPosLFP, (hF _).2, Bool.true_and]
          exact isPosLFP_fpExistsK D _ (by simp [IsPosLFP, (hRP _ _ _ _).2, (hF _).2, (hRA _ _ _ _).2]))⟩

/-- Exact deterministic tableau relation `ExactTrace(tag, tm, pos, val)` for `dtmTrace M w`. -/
def exactTraceRel {Q : Type} (hQ : FinStates Q) {t : Nat} (M : DTM Q t) (w : List Bool) (D : Nat) :
    Rel w.length (pArity D) := fun u =>
  match dtmTrace M w (lexIdx (pTm u)) with
  | .inr b => decide ((pTag u).val = 2 ∧ lexIdx (pPos u) = 0 ∧ (pVal u).val = (if b then 1 else 0))
  | .inl c =>
    if (pTag u).val = 0 then decide (lexIdx (pPos u) = 0 ∧ (pVal u).val = (hQ.toFin c.state).val)
    else if (pTag u).val = 1 then decide (lexIdx (pPos u) = c.inHead ∧ (pVal u).val = 0)
    else if h1 : 3 ≤ (pTag u).val ∧ (pTag u).val < 3 + t then
      decide (lexIdx (pPos u) = c.workHead ⟨(pTag u).val - 3, by omega⟩ ∧ (pVal u).val = 0)
    else if h2 : 3 + t ≤ (pTag u).val ∧ (pTag u).val < 3 + t + t then
      decide ((pVal u).val = (c.workTape ⟨(pTag u).val - (3 + t), by omega⟩ (lexIdx (pPos u))).encode)
    else false

/-- **`P ⊆ FO(LFP)` (Immerman–Vardi Theorem, 1987):** every deterministic polynomial-time language
is definable by a positive `FO(LFP)` sentence over ordered binary word structures. -/
theorem imm87_P_subset_folfp {L : Lang} (h : InP L) : InFOLFP L := by
  obtain ⟨Q, hQ, t, M, c, k, hM⟩ := h
  let D := k + 2
  let N₀ := max (max (hQ.card + 4) (3 + 2 * t + 4)) (max 4 (2 * c * 2 ^ k + 2 * c + 4))
  let body := pTableauBody hQ M D (0 + pArity D)
  let bigForm : FPForm [] 0 :=
    fpExistsK (pArity D)
      (.and (foToFP (.and (foIsConst 2 (pTag (fun i => Fin.natAdd 0 i)))
        (.and (foTupleZero D (pPos (fun i => Fin.natAdd 0 i)))
          (foIsConst 1 (pVal (fun i => Fin.natAdd 0 i))))))
        (.fp (pArity D) body (fun i => Fin.natAdd 0 i)))
  let sentence : FPForm [] 0 :=
    .or (foToFP (smallWordsForm L N₀)) (.and (foToFP (sizeAtLeastForm N₀)) bigForm)
  have hPos : IsPosLFP sentence = true := by
    simp only [sentence, bigForm, IsPosLFP, (foToFP_pos _).2, Bool.true_and]
    apply isPosLFP_fpExistsK
    have hbp := pTableauBody_pos hQ M D (0 + pArity D)
    simp only [IsPosLFP, (foToFP_pos _).2, Bool.true_and]
    exact Bool.and_eq_true_iff.mpr ⟨hbp.1, hbp.2⟩
  refine ⟨sentence, hPos, fun w => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [sentence, evalLFP, Bool.or_eq_true, Bool.and_eq_true, evalLFP_foToFP,
    evalFO_smallWordsForm, evalFO_sizeAtLeastForm]
  by_cases hlen : w.length < N₀
  · have hge : ¬(N₀ ≤ w.length) := by omega
    simp [hlen, hge]
  · have hn : N₀ ≤ w.length := by omega
    obtain ⟨h4, hqN, htN, hnp1', hpoly'⟩ := poly_encoding_bounds hn
    have hnp1 : w.length + 1 < w.length ^ D := hnp1'
    have hpoly : c * (w.length + 1) ^ k + c + 2 < w.length ^ D := hpoly'
    have hn0 : 0 < w.length := by omega
    have hD1 : 1 ≤ D := by omega
    simp only [hlen, false_and, hn, true_and, false_or, bigForm, evalLFP_fpExistsK, tupleAny_eq_true,
      evalLFP, Bool.and_eq_true, evalLFP_foToFP, evalFO, evalFO_foIsConst, evalFO_foTupleZero]
    let S := WordStruct.ofList w
    let env0 : Fin (0 + pArity D) → Fin w.length := fun _ => ⟨0, hn0⟩
    let F : Rel w.length (pArity D) → Rel w.length (pArity D) :=
      fun R u => evalLFP S (.cons R .nil) (appendEnv env0 u) body
    have hMono : MonoOp F :=
      evalLFP_body_mono S .nil env0 body (pTableauBody_pos hQ M D (0 + pArity D)).1
        (pTableauBody_pos hQ M D (0 + pArity D)).2
    let E := exactTraceRel hQ M w D
    have hApp0 : ∀ (e0 : Fin (0 + pArity D) → Fin w.length) (u : Tuple w.length (pArity D))
        (i : Fin (pArity D)), appendEnv e0 u (Fin.natAdd (0 + pArity D) i) = u i :=
      fun e0 u i => appendEnv_natAdd e0 u i
    have hAppU0 : ∀ (u : Tuple w.length (pArity D)) (i : Fin (pArity D)),
        appendEnv Fin.elim0 u (Fin.natAdd 0 i) = u i := fun u i => appendEnv_natAdd Fin.elim0 u i
    have h1lt : 1 < w.length := by omega
    have h2lt : 2 < w.length := by omega
    have hqLt : ∀ qFin : Fin hQ.card, qFin.val < w.length := fun qFin => by have := qFin.isLt; omega
    have h3j : ∀ j : Fin t, 3 + j.val < w.length := fun j => by have := j.isLt; omega
    have h3tj : ∀ j : Fin t, 3 + t + j.val < w.length := fun j => by have := j.isLt; omega
    have hsymLt : ∀ s : TapeSym, s.encode < w.length := fun s => by cases s <;> simp [TapeSym.encode] <;> omega
    -- Characterize one step of `body` cleanly for any ambient environment `e0`.
    have hF_iff_any : ∀ (e0 : Fin (0 + pArity D) → Fin w.length)
        (R : Rel w.length (pArity D)) (u : Tuple w.length (pArity D)),
        evalLFP S (.cons R .nil) (appendEnv e0 u) body = true ↔
        (lexIdx (pTm u) = 0 ∧
          (((pTag u).val = 0 ∧ lexIdx (pPos u) = 0 ∧ (pVal u).val = (hQ.toFin M.start).val) ∨
           ((pTag u).val = 1 ∧ lexIdx (pPos u) = 0 ∧ (pVal u).val = 0) ∨
           (∃ j : Fin t, (pTag u).val = 3 + j.val ∧ lexIdx (pPos u) = 0 ∧ (pVal u).val = 0) ∨
           (∃ j : Fin t, (pTag u).val = 3 + t + j.val ∧
             ((lexIdx (pPos u) = 0 ∧ (pVal u).val = TapeSym.bos.encode) ∨
              (lexIdx (pPos u) ≠ 0 ∧ (pVal u).val = TapeSym.blank.encode))))) ∨
        (∃ tm' : Tuple w.length D, lexIdx (pTm u) = lexIdx tm' + 1 ∧
          (((pTag u).val = 2 ∧ lexIdx (pPos u) = 0 ∧
              R (packP ⟨2, h2lt⟩ tm' (ofLexIdx w.length hn0 D 0) (pVal u)) = true) ∨
           (∃ (qFin : Fin hQ.card) (a : InputSym) (syms : Fin t → TapeSym),
              R (packP ⟨0, hn0⟩ tm' (ofLexIdx w.length hn0 D 0) ⟨qFin.val, hqLt qFin⟩) = true ∧
              (∃ ih : Tuple w.length D, R (packP ⟨1, h1lt⟩ tm' ih ⟨0, hn0⟩) = true ∧
                readInput w (lexIdx ih) = a) ∧
              (∀ j : Fin t, ∃ wh : Tuple w.length D,
                R (packP ⟨3 + j.val, h3j j⟩ tm' wh ⟨0, hn0⟩) = true ∧
                R (packP ⟨3 + t + j.val, h3tj j⟩ tm' wh ⟨(syms j).encode, hsymLt (syms j)⟩) = true) ∧
              match M.delta (hQ.ofFin qFin) a syms with
              | .halt b => (pTag u).val = 2 ∧ lexIdx (pPos u) = 0 ∧ (pVal u).val = (if b then 1 else 0)
              | .cont q' inDir workAct =>
                ((pTag u).val = 0 ∧ lexIdx (pPos u) = 0 ∧ (pVal u).val = (hQ.toFin q').val) ∨
                ((pTag u).val = 1 ∧ (pVal u).val = 0 ∧
                  ∃ ih : Tuple w.length D, R (packP ⟨1, h1lt⟩ tm' ih ⟨0, hn0⟩) = true ∧
                    lexIdx (pPos u) = moveInHead w.length (lexIdx ih) inDir) ∨
                (∃ j : Fin t, (pTag u).val = 3 + j.val ∧ (pVal u).val = 0 ∧
                  ∃ wh : Tuple w.length D,
                    R (packP ⟨3 + j.val, h3j j⟩ tm' wh ⟨0, hn0⟩) = true ∧
                    lexIdx (pPos u) = moveWorkHead (lexIdx wh) (workAct j).2) ∨
                (∃ j : Fin t, (pTag u).val = 3 + t + j.val ∧
                  ∃ wh : Tuple w.length D,
                    R (packP ⟨3 + j.val, h3j j⟩ tm' wh ⟨0, hn0⟩) = true ∧
                    ((pPos u = wh ∧ (pVal u).val = (workAct j).1.encode) ∨
                     (pPos u ≠ wh ∧
                       R (packP ⟨3 + t + j.val, h3tj j⟩ tm' (pPos u) (pVal u)) = true)))))) := by
      intro e0 R u
      have hTagU : appendEnv e0 u (pTag (fun i => Fin.natAdd (0 + pArity D) i)) = pTag u := hApp0 e0 u _
      have hTmU : (fun i => appendEnv e0 u (pTm (fun k => Fin.natAdd (0 + pArity D) k) i)) = pTm u :=
        funext fun i => hApp0 e0 u _
      have hPosU : (fun i => appendEnv e0 u (pPos (fun k => Fin.natAdd (0 + pArity D) k) i)) = pPos u :=
        funext fun i => hApp0 e0 u _
      have hValU : appendEnv e0 u (pVal (fun i => Fin.natAdd (0 + pArity D) i)) = pVal u := hApp0 e0 u _
      simp only [body, pTableauBody, evalLFP, Bool.or_eq_true, Bool.and_eq_true, evalLFP_foToFP,
        evalLFP_fpExistsK, tupleAny_eq_true, evalFO, evalFO_foTupleZero, evalFO_foIsConst,
        evalFO_foOrList, evalFO_foTupleSucc, List.mem_map, List.mem_finRange, true_and,
        ne_eq, evalLFP_fpOrList, List.mem_flatMap,
        appendEnv_castAdd, appendEnv_natAdd, hTagU, hTmU, hPosU, hValU]
      apply or_congr
      · constructor
        · rintro ⟨ht0, hrest⟩
          refine ⟨ht0, ?_⟩
          rcases hrest with h0 | h1 | ⟨_, ⟨j, rfl⟩, hj⟩ | ⟨_, ⟨j, rfl⟩, hj⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl ⟨j, by
              simpa [evalFO, evalFO_foIsConst, evalFO_foTupleZero, hTagU, hPosU, hValU] using hj⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨j, by
              simpa [evalFO, evalFO_foIsConst, evalFO_foTupleZero, Bool.not_eq_true',
                Bool.eq_false_iff, hTagU, hPosU, hValU] using hj⟩))
        · rintro ⟨ht0, hrest⟩
          refine ⟨ht0, ?_⟩
          rcases hrest with h0 | h1 | ⟨j, hj⟩ | ⟨j, hj⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl ⟨_, ⟨j, rfl⟩, by
              simpa [evalFO, evalFO_foIsConst, evalFO_foTupleZero, hTagU, hPosU, hValU] using hj⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨j, rfl⟩, by
              simpa [evalFO, evalFO_foIsConst, evalFO_foTupleZero, Bool.not_eq_true',
                Bool.eq_false_iff, hTagU, hPosU, hValU] using hj⟩))
      · refine exists_congr fun tm' => and_congr Iff.rfl ?_
        apply or_congr
        · rw [evalLFP_pRelHaltVar (by omega)]
          simp [appendEnv_castAdd, appendEnv_natAdd, hValU, and_assoc]
        · constructor
          · rintro ⟨_, ⟨qFin, a, _, syms, _, rfl⟩, hGE⟩
            simp only [evalLFP, Bool.and_eq_true] at hGE
            obtain ⟨hG, hEf⟩ := hGE
            refine ⟨qFin, a, syms, ?_, ?_, ?_, ?_⟩
            · have hq := (evalLFP_pRelConst hn0 (by omega) (by have := qFin.isLt; omega) S R _ _).mp hG.1
              simpa [appendEnv_natAdd] using hq
            · obtain ⟨ih, hih⟩ := (tupleAny_eq_true _ _ _).mp (by simpa [evalLFP_fpExistsK] using hG.2.1)
              simp only [evalLFP, Bool.and_eq_true] at hih
              have h1 := (evalLFP_pRelPosConst (by omega) (by omega) S R _ _ _).mp hih.1
              have h2 := (evalFO_foReadInput w hn0 hD1 _ _ _).mp (by simpa [evalLFP_foToFP] using hih.2)
              exact ⟨ih, by simpa [appendEnv_castAdd, appendEnv_natAdd] using h1, by simpa [appendEnv_natAdd] using h2⟩
            · intro j
              have hj := (evalLFP_fpAndList _ _ _ _).mp hG.2.2 _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
              obtain ⟨wh, hwh⟩ := (tupleAny_eq_true _ _ _).mp (by simpa [evalLFP_fpExistsK] using hj)
              simp only [evalLFP, Bool.and_eq_true] at hwh
              have h1 := (evalLFP_pRelPosConst (by have := j.isLt; omega) (by omega) S R _ _ _).mp hwh.1
              have h2 := (evalLFP_pRelPosConst (by have := j.isLt; omega)
                (by cases syms j <;> simp [TapeSym.encode] <;> omega) S R _ _ _).mp hwh.2
              exact ⟨wh, by simpa [appendEnv_castAdd, appendEnv_natAdd] using h1,
                by simpa [appendEnv_castAdd, appendEnv_natAdd] using h2⟩
            · cases hd : M.delta (hQ.ofFin qFin) a syms with
              | halt b =>
                rw [hd] at hEf
                simpa [evalLFP_foToFP, evalFO, evalFO_foIsConst, evalFO_foTupleZero,
                  appendEnv_castAdd, hTagU, hPosU, hValU] using hEf
              | cont q' inDir workAct =>
                rw [hd] at hEf
                simp only [evalLFP, Bool.or_eq_true, Bool.and_eq_true, evalLFP_foToFP, evalFO,
                  evalFO_foIsConst, evalFO_foTupleZero, evalLFP_fpExistsK, tupleAny_eq_true,
                  evalLFP_fpOrList, List.mem_map, List.mem_finRange, true_and,
                  appendEnv_castAdd, hTagU, hPosU, hValU] at hEf
                rcases hEf with h0 | ⟨⟨ht1, hv0⟩, ih, hih1, hih2⟩ | ⟨_, ⟨j, rfl⟩, hj⟩ | ⟨_, ⟨j, rfl⟩, hj⟩
                · exact Or.inl h0
                · refine Or.inr (Or.inl ⟨ht1, hv0, ih, ?_, ?_⟩)
                  · simpa [appendEnv_castAdd, appendEnv_natAdd] using
                      (evalLFP_pRelPosConst (by omega) (by omega) S R _ _ _).mp hih1
                  · simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU] using
                      (evalFO_foMoveInHead w hn0 hD1 _ _ _ _).mp hih2
                · simp only [evalLFP, Bool.and_eq_true, evalLFP_foToFP, evalFO, evalFO_foIsConst,
                    evalLFP_fpExistsK, tupleAny_eq_true, appendEnv_castAdd, hTagU, hValU] at hj
                  obtain ⟨⟨htj, hv0⟩, wh, hwh1, hwh2⟩ := hj
                  refine Or.inr (Or.inr (Or.inl ⟨j, htj, hv0, wh, ?_, ?_⟩))
                  · simpa [appendEnv_castAdd, appendEnv_natAdd] using
                      (evalLFP_pRelPosConst (by have := j.isLt; omega) (by omega) S R _ _ _).mp hwh1
                  · simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU] using
                      (evalFO_foMoveWorkHead S _ D _ _ _).mp hwh2
                · simp only [evalLFP, Bool.and_eq_true, evalLFP_foToFP, evalFO, evalFO_foIsConst,
                    evalLFP_fpExistsK, tupleAny_eq_true, appendEnv_castAdd, hTagU] at hj
                  obtain ⟨htj, wh, hwh1, hwh2⟩ := hj
                  refine Or.inr (Or.inr (Or.inr ⟨j, htj, wh, ?_, ?_⟩))
                  · simpa [appendEnv_castAdd, appendEnv_natAdd] using
                      (evalLFP_pRelPosConst (by have := j.isLt; omega) (by omega) S R _ _ _).mp hwh1
                  · simp only [Bool.or_eq_true, Bool.and_eq_true,
                      evalFO_foTupleEq, evalFO_foIsConst, Bool.not_eq_true', Bool.eq_false_iff,
                      ne_eq, appendEnv_castAdd, appendEnv_natAdd, hPosU, hValU] at hwh2
                    rcases hwh2 with ⟨heq, hv⟩ | ⟨hne, hR'⟩
                    · exact Or.inl ⟨heq, hv⟩
                    · exact Or.inr ⟨hne, by simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU, hValU] using
                        (evalLFP_pRelAtPos (by have := j.isLt; omega) S R _ _ _ _).mp hR'⟩
          · rintro ⟨qFin, a, syms, hq, ⟨ih, hih1, hih2⟩, hwhs, hEf⟩
            refine ⟨_, ⟨qFin, a, mem_allInputSyms a, syms, mem_allTapeSymTuples syms, rfl⟩, ?_⟩
            simp only [evalLFP, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · refine ⟨(evalLFP_pRelConst hn0 (by omega) (by have := qFin.isLt; omega) S R _ _).mpr
                  (by simpa [appendEnv_natAdd] using hq),
                (by
                  simp only [evalLFP_fpExistsK, tupleAny_eq_true, evalLFP, Bool.and_eq_true, evalLFP_foToFP]
                  exact ⟨ih, (evalLFP_pRelPosConst (by omega) (by omega) S R _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd] using hih1),
                    (evalFO_foReadInput w hn0 hD1 _ _ _).mpr (by simpa [appendEnv_natAdd] using hih2)⟩),
                (evalLFP_fpAndList _ _ _ _).mpr fun ψ hψ => by
                  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
                  obtain ⟨wh, hw1, hw2⟩ := hwhs j
                  simp only [evalLFP_fpExistsK, tupleAny_eq_true, evalLFP, Bool.and_eq_true]
                  exact ⟨wh, (evalLFP_pRelPosConst (by have := j.isLt; omega) (by omega) S R _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd] using hw1),
                    (evalLFP_pRelPosConst (by have := j.isLt; omega)
                      (by cases syms j <;> simp [TapeSym.encode] <;> omega) S R _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd] using hw2)⟩⟩
            · cases hd : M.delta (hQ.ofFin qFin) a syms with
              | halt b =>
                rw [hd] at hEf
                simpa [evalLFP_foToFP, evalFO, evalFO_foIsConst, evalFO_foTupleZero,
                  appendEnv_castAdd, hTagU, hPosU, hValU] using hEf
              | cont q' inDir workAct =>
                rw [hd] at hEf
                simp only [evalLFP, Bool.or_eq_true, Bool.and_eq_true, evalLFP_foToFP, evalFO,
                  evalFO_foIsConst, evalFO_foTupleZero, evalLFP_fpExistsK, tupleAny_eq_true,
                  evalLFP_fpOrList, List.mem_map, List.mem_finRange, true_and,
                  appendEnv_castAdd, hTagU, hPosU, hValU]
                rcases hEf with h0 | ⟨ht1, hv0, ih', hih1', hih2'⟩ | ⟨j, htj, hv0, wh, hwh1, hwh2⟩ |
                    ⟨j, htj, wh, hwh1, hwh2⟩
                · exact Or.inl h0
                · refine Or.inr (Or.inl ⟨⟨ht1, hv0⟩, ih',
                    (evalLFP_pRelPosConst (by omega) (by omega) S R _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd] using hih1'),
                    (evalFO_foMoveInHead w hn0 hD1 _ _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU] using hih2')⟩)
                · refine Or.inr (Or.inr (Or.inl ⟨_, ⟨j, rfl⟩, ?_⟩))
                  simp only [evalLFP, Bool.and_eq_true, evalLFP_foToFP, evalFO, evalFO_foIsConst,
                    evalLFP_fpExistsK, tupleAny_eq_true, appendEnv_castAdd, hTagU, hValU]
                  exact ⟨⟨htj, hv0⟩, wh,
                    (evalLFP_pRelPosConst (by have := j.isLt; omega) (by omega) S R _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd] using hwh1),
                    (evalFO_foMoveWorkHead S _ D _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU] using hwh2)⟩
                · refine Or.inr (Or.inr (Or.inr ⟨_, ⟨j, rfl⟩, ?_⟩))
                  simp only [evalLFP, Bool.and_eq_true, evalLFP_foToFP, evalFO, evalFO_foIsConst,
                    evalLFP_fpExistsK, tupleAny_eq_true, appendEnv_castAdd, hTagU]
                  refine ⟨htj, wh,
                    (evalLFP_pRelPosConst (by have := j.isLt; omega) (by omega) S R _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd] using hwh1), ?_⟩
                  simp only [Bool.or_eq_true, Bool.and_eq_true,
                    evalFO_foTupleEq, evalFO_foIsConst, Bool.not_eq_true', Bool.eq_false_iff,
                    ne_eq, appendEnv_castAdd, appendEnv_natAdd, hPosU, hValU]
                  rcases hwh2 with ⟨heq, hv⟩ | ⟨hne, hR'⟩
                  · exact Or.inl ⟨heq, hv⟩
                  · exact Or.inr ⟨hne, (evalLFP_pRelAtPos (by have := j.isLt; omega) S R _ _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU, hValU] using hR')⟩
    have hF_iff := hF_iff_any env0
    have hOpEq : ∀ e0, (fun R v => evalLFP S (.cons R .nil) (appendEnv e0 v) body) = F := fun e0 =>
      funext fun R => funext fun v => Bool.eq_iff_iff.mpr ((hF_iff_any e0 R v).trans (hF_iff_any env0 R v).symm)
    -- Soundness: `F E ⊆ E`, hence `lfpFixpoint F ⊆ E`.
    have hSound : RelLe (lfpFixpoint F) E := by
      apply lfpFixpoint_least hMono
      intro u hu
      rcases (hF_iff E u).mp hu with ⟨ht0, hbase⟩ | ⟨tm', htsucc, hstep⟩
      · simp only [E, exactTraceRel, ht0, dtmTrace, initConfig]
        rcases hbase with ⟨h0, hp0, hv⟩ | ⟨h1, hp0, hv⟩ | ⟨j, hj, hp0, hv⟩ | ⟨j, hj, hbr⟩
        · simp [h0, hp0, hv]
        · simp [h1, hp0, hv]
        · have hj1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
          simp [hj, hj1, show 3 + j.val ≠ 1 by omega, hp0, hv]
        · have hj1 : ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) := by omega
          have hj2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t := ⟨by omega, by have := j.isLt; omega⟩
          simp only [hj, show 3 + t + j.val ≠ 0 by omega, show 3 + t + j.val ≠ 1 by omega,
            hj1, hj2, and_self, ↓reduceIte, ↓reduceDIte]
          rcases hbr with ⟨hp0, hv⟩ | ⟨hpne, hv⟩
          · simp [hp0, hv]
          · simp [hpne, hv]
      · simp only [E, exactTraceRel, htsucc, dtmTrace]
        rcases hstep with ⟨ht2, hp0, hR⟩ | ⟨qFin, a, syms, hq, ⟨ih, hih, ha⟩, hwhs, hEf⟩
        · simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val] at hR
          cases htr : dtmTrace M w (lexIdx tm') with
          | inl _ => rw [htr] at hR; simp [show ¬(3 + t ≤ 2) by omega] at hR
          | inr b =>
            rw [htr] at hR; dsimp only; simp only [decide_eq_true_eq] at hR
            simp [ht2, hp0, hR.2.2]
        · simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val] at hq
          cases htr : dtmTrace M w (lexIdx tm') with
          | inr _ => rw [htr] at hq; simp at hq
          | inl c0 =>
            rw [htr] at hq; dsimp only; simp only [↓reduceIte, decide_eq_true_eq] at hq
            have hqEq : hQ.ofFin qFin = c0.state := by
              have : qFin = hQ.toFin c0.state := Fin.ext hq.2
              rw [this, hQ.left_inv]
            simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htr] at hih
            simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, decide_eq_true_eq] at hih
            have haEq : a = readInput w c0.inHead := by rw [← ha, hih.1]
            have hsymsEq : syms = fun j => c0.workTape j (c0.workHead j) := funext fun j => by
              obtain ⟨wh, hw1, hw2⟩ := hwhs j
              simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htr] at hw1 hw2
              have hc1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
              have hc2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t := ⟨by omega, by have := j.isLt; omega⟩
              simp only [show 3 + j.val ≠ 0 by omega, show 3 + j.val ≠ 1 by omega, hc1, and_self, ↓reduceIte,
                ↓reduceDIte, decide_eq_true_eq] at hw1
              simp only [show 3 + t + j.val ≠ 0 by omega, show 3 + t + j.val ≠ 1 by omega,
                show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega, hc2, and_self, ↓reduceIte,
                ↓reduceDIte, decide_eq_true_eq] at hw2
              have hidx1 : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
              have hidx2 : (⟨3 + t + j.val - (3 + t), by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
              rw [hidx1] at hw1; rw [hidx2, hw1.1] at hw2
              have hdec := congrArg TapeSym.decode hw2
              simpa using hdec
            rw [hqEq, haEq, hsymsEq] at hEf
            cases hd : M.delta c0.state (readInput w c0.inHead) (fun j => c0.workTape j (c0.workHead j)) with
            | halt b =>
              rw [hd] at hEf; dsimp only; simp [hEf]
            | cont q' inDir workAct =>
              rw [hd] at hEf; dsimp only
              rcases hEf with ⟨ht0, hp0, hv⟩ | ⟨ht1, hv0, ih', hih', hmv⟩ |
                  ⟨j, htj, hv0, wh, hwh1, hmv⟩ | ⟨j, htj, wh, hwh1, hbr⟩
              · simp [applyStep, ht0, hp0, hv]
              · simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htr,
                  show (1 : Nat) ≠ 0 by decide, ↓reduceIte, decide_eq_true_eq] at hih'
                simp [applyStep, ht1, hv0, hmv, hih'.1]
              · simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htr] at hwh1
                have hc1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
                simp only [show 3 + j.val ≠ 0 by omega, show 3 + j.val ≠ 1 by omega, hc1, and_self, ↓reduceIte,
                  ↓reduceDIte, decide_eq_true_eq] at hwh1
                have hidx1 : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
                rw [hidx1] at hwh1
                simp [applyStep, htj, hc1, show 3 + j.val ≠ 1 by omega, hv0, hmv, hwh1.1]
              · simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htr] at hwh1
                have hc1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
                have hc2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t := ⟨by omega, by have := j.isLt; omega⟩
                simp only [show 3 + j.val ≠ 0 by omega, show 3 + j.val ≠ 1 by omega, hc1, and_self, ↓reduceIte,
                  ↓reduceDIte, decide_eq_true_eq] at hwh1
                have hidx1 : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
                have hidx2 : (⟨3 + t + j.val - (3 + t), by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
                rw [hidx1] at hwh1
                simp only [htj, show 3 + t + j.val ≠ 0 by omega, show 3 + t + j.val ≠ 1 by omega,
                  show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega, hc2, and_self, ↓reduceIte,
                  ↓reduceDIte, decide_eq_true_eq, hidx2, applyStep, writeCell]
                rcases hbr with ⟨heq, hv⟩ | ⟨hne, hR'⟩
                · rw [heq, hwh1.1]; simp [hv]
                · have hneIdx : lexIdx (pPos u) ≠ c0.workHead j := fun hEq =>
                    hne (lexIdx_injective (hEq.trans hwh1.1.symm))
                  simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htr,
                    show 3 + t + j.val ≠ 0 by omega, show 3 + t + j.val ≠ 1 by omega,
                    show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega, hc2, and_self, ↓reduceIte,
                    ↓reduceDIte, decide_eq_true_eq, hidx2] at hR'
                  simp [hneIdx, hR']
    -- Completeness: by induction on `τ < w.length ^ D`, every tuple in `E` at time `τ` is in `lfpFixpoint F`.
    have hComp : ∀ τ < w.length ^ D, ∀ u, lexIdx (pTm u) = τ → E u = true → lfpFixpoint F u = true := by
      intro τ
      induction τ with
      | zero =>
        intro _ u htu hEu
        rw [← lfpFixpoint_isFixpoint hMono, hF_iff]
        left; refine ⟨htu, ?_⟩
        simp only [E, exactTraceRel, htu, dtmTrace, initConfig] at hEu
        by_cases c0 : (pTag u).val = 0
        · simp only [c0, ↓reduceIte, decide_eq_true_eq] at hEu; exact Or.inl ⟨c0, hEu.1, hEu.2⟩
        · simp only [c0, ↓reduceIte] at hEu
          by_cases c1 : (pTag u).val = 1
          · simp only [c1, ↓reduceIte, decide_eq_true_eq] at hEu; exact Or.inr (Or.inl ⟨c1, hEu.1, hEu.2⟩)
          · simp only [c1, ↓reduceIte] at hEu
            by_cases c3 : 3 ≤ (pTag u).val ∧ (pTag u).val < 3 + t
            · simp only [c3, and_self, ↓reduceDIte, decide_eq_true_eq] at hEu
              exact Or.inr (Or.inr (Or.inl ⟨⟨(pTag u).val - 3, by omega⟩, by dsimp; omega, hEu.1, hEu.2⟩))
            · simp only [c3, ↓reduceDIte] at hEu
              by_cases c4 : 3 + t ≤ (pTag u).val ∧ (pTag u).val < 3 + t + t
              · simp only [c4, and_self, ↓reduceDIte, decide_eq_true_eq] at hEu
                refine Or.inr (Or.inr (Or.inr ⟨⟨(pTag u).val - (3 + t), by omega⟩, by dsimp; omega, ?_⟩))
                by_cases hp0 : lexIdx (pPos u) = 0
                · rw [hp0] at hEu; exact Or.inl ⟨hp0, by simpa using hEu⟩
                · simp only [hp0, ↓reduceIte] at hEu; exact Or.inr ⟨hp0, hEu⟩
              · simp only [c4, ↓reduceDIte] at hEu; cases hEu
      | succ τ' ih =>
        intro hτlt u htu hEu
        rw [← lfpFixpoint_isFixpoint hMono, hF_iff]
        right
        let tm' := ofLexIdx w.length hn0 D τ'
        have htm' : lexIdx tm' = τ' := lexIdx_ofLexIdx hn0 (by omega)
        refine ⟨tm', by rw [htu, htm'], ?_⟩
        simp only [E, exactTraceRel, htu, dtmTrace] at hEu
        cases htr : dtmTrace M w τ' with
        | inr b =>
          rw [htr] at hEu; simp only [decide_eq_true_eq] at hEu
          left
          refine ⟨hEu.1, hEu.2.1, ih (by omega) _ (by rw [packP_tm, htm']) ?_⟩
          simp [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htm', htr,
            lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0), hEu.2.2]
        | inl c0 =>
          rw [htr] at hEu; dsimp only at hEu
          right
          obtain ⟨hIn0, hWh0⟩ := dtmTrace_bounds M w τ' c0 htr
          have hIHin : lfpFixpoint F (packP ⟨1, by omega⟩ tm' (ofLexIdx w.length hn0 D c0.inHead)
              ⟨0, by omega⟩) = true :=
            ih (by omega) _ (by rw [packP_tm, htm']) (by
              simp [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htm', htr,
                lexIdx_ofLexIdx hn0 (by omega : c0.inHead < w.length ^ D)])
          have hWHin : ∀ j : Fin t, lfpFixpoint F (packP ⟨3 + j.val, by have := j.isLt; omega⟩ tm'
              (ofLexIdx w.length hn0 D (c0.workHead j)) ⟨0, by omega⟩) = true := fun j =>
            ih (by omega) _ (by rw [packP_tm, htm']) (by
              have hc1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
              simp [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htm', htr,
                show 3 + j.val ≠ 1 by omega, hc1,
                lexIdx_ofLexIdx hn0 (by have := hWh0 j; omega : c0.workHead j < w.length ^ D)])
          refine ⟨hQ.toFin c0.state, readInput w c0.inHead, fun j => c0.workTape j (c0.workHead j),
            ih (by omega) _ (by rw [packP_tm, htm']) (by
              simp [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htm', htr,
                lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)]),
            ⟨ofLexIdx w.length hn0 D c0.inHead, hIHin, by rw [lexIdx_ofLexIdx hn0 (by omega)]⟩,
            fun j => ⟨ofLexIdx w.length hn0 D (c0.workHead j), hWHin j,
              ih (by omega) _ (by rw [packP_tm, htm']) (by
                have hc2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t := ⟨by omega, by have := j.isLt; omega⟩
                simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htm', htr,
                  show 3 + t + j.val ≠ 0 by omega, show 3 + t + j.val ≠ 1 by omega,
                  show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega, hc2, and_self, ↓reduceIte,
                  ↓reduceDIte, decide_eq_true_eq]
                have hidx : (⟨3 + t + j.val - (3 + t), by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
                rw [hidx, lexIdx_ofLexIdx hn0 (by have := hWh0 j; omega)])⟩, ?_⟩
          rw [hQ.left_inv]
          cases hd : M.delta c0.state (readInput w c0.inHead) (fun j => c0.workTape j (c0.workHead j)) with
          | halt b =>
            rw [hd] at hEu; simp only [decide_eq_true_eq] at hEu; exact hEu
          | cont q' inDir workAct =>
            rw [hd] at hEu
            by_cases c0t : (pTag u).val = 0
            · simp only [c0t, ↓reduceIte, applyStep] at hEu; have hEu := of_decide_eq_true hEu
              exact Or.inl ⟨c0t, hEu.1, hEu.2⟩
            · simp only [c0t, ↓reduceIte] at hEu
              by_cases c1t : (pTag u).val = 1
              · simp only [c1t, ↓reduceIte, applyStep] at hEu; have hEu := of_decide_eq_true hEu
                exact Or.inr (Or.inl ⟨c1t, hEu.2, ofLexIdx w.length hn0 D c0.inHead, hIHin,
                  by rw [lexIdx_ofLexIdx hn0 (by omega)]; exact hEu.1⟩)
              · simp only [c1t, ↓reduceIte] at hEu
                by_cases c3t : 3 ≤ (pTag u).val ∧ (pTag u).val < 3 + t
                · simp only [c3t, and_self, ↓reduceDIte, applyStep] at hEu; have hEu := of_decide_eq_true hEu
                  let j : Fin t := ⟨(pTag u).val - 3, by omega⟩
                  exact Or.inr (Or.inr (Or.inl ⟨j, by dsimp [j]; omega, hEu.2,
                    ofLexIdx w.length hn0 D (c0.workHead j), hWHin j,
                    by rw [lexIdx_ofLexIdx hn0 (by have := hWh0 j; omega)]; exact hEu.1⟩))
                · simp only [c3t, ↓reduceDIte] at hEu
                  by_cases c4t : 3 + t ≤ (pTag u).val ∧ (pTag u).val < 3 + t + t
                  · simp only [c4t, and_self, ↓reduceDIte, applyStep, writeCell] at hEu
                    have hEu := of_decide_eq_true hEu
                    let j : Fin t := ⟨(pTag u).val - (3 + t), by omega⟩
                    refine Or.inr (Or.inr (Or.inr ⟨j, by dsimp [j]; omega,
                      ofLexIdx w.length hn0 D (c0.workHead j), hWHin j, ?_⟩))
                    by_cases hpeq : pPos u = ofLexIdx w.length hn0 D (c0.workHead j)
                    · have hpeq' : lexIdx (pPos u) = c0.workHead j := by
                        rw [hpeq, lexIdx_ofLexIdx hn0 (by have := hWh0 j; omega)]
                      simp only [hpeq', j, ↓reduceIte] at hEu
                      exact Or.inl ⟨hpeq, hEu⟩
                    · have hpne' : lexIdx (pPos u) ≠ c0.workHead j := fun he =>
                        hpeq (lexIdx_injective (he.trans (lexIdx_ofLexIdx hn0 (by have := hWh0 j; omega)).symm))
                      simp only [hpne', j, ↓reduceIte] at hEu
                      refine Or.inr ⟨hpeq, ih (by omega) _ (by rw [packP_tm, htm']) ?_⟩
                      have hc2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t :=
                        ⟨by omega, by have := j.isLt; omega⟩
                      simp only [E, exactTraceRel, packP_tag, packP_tm, packP_pos, packP_val, htm', htr,
                        show 3 + t + j.val ≠ 0 by omega, show 3 + t + j.val ≠ 1 by omega,
                        show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega, hc2, and_self, ↓reduceIte,
                        ↓reduceDIte, decide_eq_true_eq]
                      have hidx : (⟨3 + t + j.val - (3 + t), by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
                      rw [hidx]; exact hEu
                  · simp only [c4t, ↓reduceDIte] at hEu; cases hEu
    obtain ⟨steps, c_end, hSteps, hExec⟩ := hM w
    have hHalt : dtmTrace M w (steps + 1) = .inr (L w) := by
      simpa using dtmTrace_of_exec_from M w hExec 0 rfl
    constructor
    · rintro ⟨u, ⟨ht2, hp0, hv1⟩, hLfp⟩
      rw [hOpEq] at hLfp
      have huE : E u = true := hSound u (by simpa [appendEnv] using hLfp)
      have ht2' : (pTag u).val = 2 := by simpa [pTag, appendEnv] using ht2
      have hv1' : (pVal u).val = 1 := by simpa [pVal, appendEnv] using hv1
      simp only [E, exactTraceRel] at huE
      cases htr : dtmTrace M w (lexIdx (pTm u)) with
      | inl _ => rw [htr] at huE; simp [ht2', show ¬(3 + t ≤ 2) by omega] at huE
      | inr b =>
        rw [htr] at huE; simp only [decide_eq_true_eq] at huE
        have hbEq : b = L w := dtmTrace_unique_halt M w htr hHalt
        have hbTrue : b = true := by cases b <;> simp [hv1'] at huE <;> rfl
        exact hbEq.symm.trans hbTrue
    · intro hLw
      rw [hLw] at hHalt
      let u0 := packP ⟨2, by omega⟩ (ofLexIdx w.length hn0 D (steps + 1)) (ofLexIdx w.length hn0 D 0)
        ⟨1, by omega⟩
      have hu0E : E u0 = true := by
        simp [E, exactTraceRel, u0, packP_tag, packP_tm, packP_pos, packP_val,
          lexIdx_ofLexIdx hn0 (by omega : steps + 1 < w.length ^ D), hHalt,
          lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)]
      have hu0Lfp : lfpFixpoint F u0 = true :=
        hComp (steps + 1) (by omega) u0
          (by simp [u0, packP_tm, lexIdx_ofLexIdx hn0 (by omega : steps + 1 < w.length ^ D)]) hu0E
      have hU0Eq : (fun i => appendEnv Fin.elim0 u0 (Fin.natAdd 0 i)) = u0 := funext (hAppU0 u0)
      have hU0Pos : (fun i => appendEnv Fin.elim0 u0 (pPos (fun k => Fin.natAdd 0 k) i)) =
          ofLexIdx w.length hn0 D 0 := funext fun i => by
        rw [pPos, hAppU0]; exact congrFun (packP_pos _ _ _ _) i
      refine ⟨u0, ⟨by rw [pTag, hAppU0]; simp [u0, packP],
          by rw [hU0Pos]; exact lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0),
          by rw [pVal, hAppU0]; simp [u0, packP, show ¬(1 + D + D < 1 + D) by omega]⟩, ?_⟩
      rw [hOpEq, hU0Eq]; exact hu0Lfp

/-- **`P = FO(LFP)` (Immerman–Vardi Theorem, 1987):** deterministic polynomial time equals
positive least fixed-point logic on ordered binary word structures. -/
theorem imm87_P_eq_folfp (L : Lang) : InP L ↔ InFOLFP L :=
  ⟨imm87_P_subset_folfp, imm87_folfp_subset_P⟩

/-- Width of a polynomial-space configuration relation tuple `(tag, pos, val)`. -/
abbrev psArity (D : Nat) : Nat := 1 + D + 1

/-- Tag coordinate of a `psArity D` tuple. -/
def psTag {α : Type} {D : Nat} (u : Fin (psArity D) → α) : α := u ⟨0, by unfold psArity; omega⟩

/-- Position `D`-tuple slice of a `psArity D` tuple. -/
def psPos {α : Type} {D : Nat} (u : Fin (psArity D) → α) : Fin D → α :=
  fun i => u ⟨1 + i.val, by unfold psArity; omega⟩

/-- Value coordinate of a `psArity D` tuple. -/
def psVal {α : Type} {D : Nat} (u : Fin (psArity D) → α) : α := u ⟨1 + D, by unfold psArity; omega⟩

/-- Packs `(tag, pos, val)` into a `psArity D` tuple. -/
def packPS {α : Type} {D : Nat} (tg : α) (pos : Fin D → α) (vl : α) : Fin (psArity D) → α :=
  fun idx =>
    if h0 : idx.val = 0 then tg
    else if h1 : idx.val < 1 + D then pos ⟨idx.val - 1, by omega⟩
    else vl

private theorem packPS_tag {α : Type} {D : Nat} (tg : α) (pos : Fin D → α) (vl : α) :
    psTag (packPS tg pos vl) = tg := by simp [psTag, packPS]

private theorem packPS_pos {α : Type} {D : Nat} (tg : α) (pos : Fin D → α) (vl : α) :
    psPos (packPS tg pos vl) = pos := funext fun i => by simp [psPos, packPS, i.isLt]

private theorem packPS_val {α : Type} {D : Nat} (tg : α) (pos : Fin D → α) (vl : α) :
    psVal (packPS tg pos vl) = vl := by simp [psVal, packPS]

private theorem psTuple_ext {α : Type} {D : Nat} {u v : Fin (psArity D) → α}
    (h1 : psTag u = psTag v) (h2 : psPos u = psPos v) (h3 : psVal u = psVal v) : u = v := by
  funext idx
  by_cases c0 : idx.val = 0
  · have : idx = ⟨0, by unfold psArity; omega⟩ := Fin.ext c0; rw [this]; exact h1
  · by_cases c1 : idx.val < 1 + D
    · have heq : (⟨1 + (idx.val - 1), by unfold psArity; omega⟩ : Fin (psArity D)) = idx :=
        Fin.ext (by dsimp; omega)
      simpa [psPos, heq] using congrFun h2 ⟨idx.val - 1, by omega⟩
    · have : idx = ⟨1 + D, by unfold psArity; omega⟩ :=
        Fin.ext (by have := idx.isLt; unfold psArity at this; dsimp; omega)
      rw [this]; exact h3

private theorem map_packPS {α β : Type} {D : Nat} (f : α → β) (tg : α) (pos : Fin D → α) (vl : α) :
    (fun i => f (packPS tg pos vl i)) = packPS (f tg) (fun i => f (pos i)) (f vl) :=
  psTuple_ext (by simp [psTag, packPS])
    (funext fun i => by simp [psPos, packPS, i.isLt])
    (by simp [psVal, packPS])

private def psRelConst {m : Nat} (D tgC vlC : Nat) : FPForm [psArity D] m :=
  let tg : Fin (m + 1 + 1 + D) := Fin.castAdd D (Fin.last m).castSucc
  let vl : Fin (m + 1 + 1 + D) := Fin.castAdd D (Fin.last (m + 1))
  let zp : Fin D → Fin (m + 1 + 1 + D) := fun i => Fin.natAdd (m + 1 + 1) i
  .ex (.ex (fpExistsK D (.and (foToFP (foIsConst tgC tg))
    (.and (foToFP (foIsConst vlC vl))
      (.and (foToFP (foTupleZero D zp)) (.rel ⟨0, Nat.zero_lt_succ 0⟩ (packPS tg zp vl)))))))

private def psRelAtPos {m : Nat} (D tgC : Nat) (pos : Fin D → Fin m) (vl : Fin m) :
    FPForm [psArity D] m :=
  .ex (.and (foToFP (foIsConst tgC (Fin.last m)))
    (.rel ⟨0, Nat.zero_lt_succ 0⟩ (packPS (Fin.last m) (fun i => (pos i).castSucc) vl.castSucc)))

private def psRelPosConst {m : Nat} (D tgC vlC : Nat) (pos : Fin D → Fin m) : FPForm [psArity D] m :=
  .ex (.ex (.and (foToFP (foIsConst tgC (Fin.last m).castSucc))
    (.and (foToFP (foIsConst vlC (Fin.last (m + 1))))
      (.rel ⟨0, Nat.zero_lt_succ 0⟩
        (packPS (Fin.last m).castSucc (fun i => (pos i).castSucc.castSucc) (Fin.last (m + 1)))))))

private def psRelHaltVar {m : Nat} (D : Nat) (vl : Fin m) : FPForm [psArity D] m :=
  let tg : Fin (m + 1 + D) := Fin.castAdd D (Fin.last m)
  let zp : Fin D → Fin (m + 1 + D) := fun i => Fin.natAdd (m + 1) i
  .ex (fpExistsK D (.and (foToFP (foIsConst 2 tg))
    (.and (foToFP (foTupleZero D zp))
      (.rel ⟨0, Nat.zero_lt_succ 0⟩ (packPS tg zp (Fin.castAdd D vl.castSucc))))))

private theorem evalPFP_psRelConst {n m D tgC vlC : Nat} (hn : 0 < n) (htg : tgC < n) (hvl : vlC < n)
    (S : WordStruct n) (R : Rel n (psArity D)) (env : Fin m → Fin n) :
    evalPFP S (.cons R .nil) env (psRelConst D tgC vlC) = true ↔
      R (packPS ⟨tgC, htg⟩ (ofLexIdx n hn D 0) ⟨vlC, hvl⟩) = true := by
  simp only [psRelConst, evalPFP, finAny_eq_true, evalPFP_fpExistsK, tupleAny_eq_true,
    Bool.and_eq_true, evalPFP_foToFP, evalFO_foIsConst, evalFO_foTupleZero, RelEnv.get_zero]
  constructor
  · rintro ⟨tg, vl, zp, h1, h2, h3, hR⟩
    erw [map_packPS (appendEnv (snocEnv (snocEnv env tg) vl) zp)] at hR
    simp only [appendEnv_castAdd, appendEnv_natAdd, snocEnv_castSucc, snocEnv_last] at h1 h2 h3 hR
    have htg' : tg = ⟨tgC, htg⟩ := Fin.ext h1
    have hvl' : vl = ⟨vlC, hvl⟩ := Fin.ext h2
    have hzp' : zp = ofLexIdx n hn D 0 := lexIdx_injective (by
      rw [lexIdx_ofLexIdx hn (Nat.pow_pos hn)]; exact h3)
    simpa [htg', hvl', hzp'] using hR
  · intro hR
    refine ⟨⟨tgC, htg⟩, ⟨vlC, hvl⟩, ofLexIdx n hn D 0, ?_, ?_, ?_, ?_⟩
    · simp [appendEnv_castAdd, snocEnv_castSucc, snocEnv_last]
    · simp [appendEnv_castAdd, snocEnv_last]
    · simpa [appendEnv_natAdd] using lexIdx_ofLexIdx hn (Nat.pow_pos hn)
    · erw [map_packPS (appendEnv (snocEnv (snocEnv env ⟨tgC, htg⟩) ⟨vlC, hvl⟩) (ofLexIdx n hn D 0))]
      simpa [appendEnv_castAdd, appendEnv_natAdd, snocEnv_castSucc, snocEnv_last] using hR

private theorem evalPFP_psRelAtPos {n m D tgC : Nat} (htg : tgC < n) (S : WordStruct n)
    (R : Rel n (psArity D)) (env : Fin m → Fin n) (pos : Fin D → Fin m) (vl : Fin m) :
    evalPFP S (.cons R .nil) env (psRelAtPos D tgC pos vl) = true ↔
      R (packPS ⟨tgC, htg⟩ (fun i => env (pos i)) (env vl)) = true := by
  simp only [psRelAtPos, evalPFP, finAny_eq_true, Bool.and_eq_true, evalPFP_foToFP,
    evalFO_foIsConst, snocEnv_last, RelEnv.get_zero]
  constructor
  · rintro ⟨tg, h1, hR⟩
    erw [map_packPS (snocEnv env tg)] at hR
    have htg' : tg = ⟨tgC, htg⟩ := Fin.ext h1
    simpa [snocEnv_castSucc, snocEnv_last, htg'] using hR
  · intro hR
    refine ⟨⟨tgC, htg⟩, rfl, ?_⟩
    erw [map_packPS (snocEnv env ⟨tgC, htg⟩)]; simpa [snocEnv_castSucc, snocEnv_last] using hR

private theorem evalPFP_psRelPosConst {n m D tgC vlC : Nat} (htg : tgC < n) (hvl : vlC < n)
    (S : WordStruct n) (R : Rel n (psArity D)) (env : Fin m → Fin n) (pos : Fin D → Fin m) :
    evalPFP S (.cons R .nil) env (psRelPosConst D tgC vlC pos) = true ↔
      R (packPS ⟨tgC, htg⟩ (fun i => env (pos i)) ⟨vlC, hvl⟩) = true := by
  simp only [psRelPosConst, evalPFP, finAny_eq_true, Bool.and_eq_true, evalPFP_foToFP,
    evalFO_foIsConst, snocEnv_castSucc, snocEnv_last, RelEnv.get_zero]
  constructor
  · rintro ⟨tg, vl, h1, h2, hR⟩
    erw [map_packPS (snocEnv (snocEnv env tg) vl)] at hR
    have htg' : tg = ⟨tgC, htg⟩ := Fin.ext h1
    have hvl' : vl = ⟨vlC, hvl⟩ := Fin.ext h2
    simpa [snocEnv_castSucc, snocEnv_last, htg', hvl'] using hR
  · intro hR
    refine ⟨⟨tgC, htg⟩, ⟨vlC, hvl⟩, rfl, rfl, ?_⟩
    erw [map_packPS (snocEnv (snocEnv env ⟨tgC, htg⟩) ⟨vlC, hvl⟩)]
    simpa [snocEnv_castSucc, snocEnv_last] using hR

private theorem evalPFP_psRelHaltVar {n m D : Nat} (hn : 2 < n) (S : WordStruct n)
    (R : Rel n (psArity D)) (env : Fin m → Fin n) (vl : Fin m) :
    evalPFP S (.cons R .nil) env (psRelHaltVar D vl) = true ↔
      R (packPS ⟨2, hn⟩ (ofLexIdx n (by omega) D 0) (env vl)) = true := by
  have hn0 : 0 < n := by omega
  simp only [psRelHaltVar, evalPFP, finAny_eq_true, evalPFP_fpExistsK, tupleAny_eq_true,
    Bool.and_eq_true, evalPFP_foToFP, evalFO_foIsConst, evalFO_foTupleZero, RelEnv.get_zero]
  constructor
  · rintro ⟨tg, zp, h1, h2, hR⟩
    erw [map_packPS (appendEnv (snocEnv env tg) zp)] at hR
    simp only [appendEnv_castAdd, appendEnv_natAdd, snocEnv_castSucc, snocEnv_last] at h1 h2 hR
    have htg' : tg = ⟨2, hn⟩ := Fin.ext h1
    have hzp' : zp = ofLexIdx n hn0 D 0 := lexIdx_injective (by
      rw [lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)]; exact h2)
    simpa [htg', hzp'] using hR
  · intro hR
    refine ⟨⟨2, hn⟩, ofLexIdx n hn0 D 0, ?_, ?_, ?_⟩
    · simp [appendEnv_castAdd, snocEnv_last]
    · simpa [appendEnv_natAdd] using lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)
    · erw [map_packPS (appendEnv (snocEnv env ⟨2, hn⟩) (ofLexIdx n hn0 D 0))]
      simpa [appendEnv_castAdd, appendEnv_natAdd, snocEnv_castSucc, snocEnv_last] using hR

/-- Configuration relation `cfgPSRel` encoding either an active `TMConfig` or a halted bit. -/
def cfgPSRel {Q : Type} (hQ : FinStates Q) {t : Nat} (n D : Nat) :
    Sum (TMConfig Q t) Bool → Rel n (psArity D)
  | .inr b, u => decide ((psTag u).val = 2 ∧ lexIdx (psPos u) = 0 ∧ (psVal u).val = (if b then 1 else 0))
  | .inl c, u =>
    if (psTag u).val = 0 then decide (lexIdx (psPos u) = 0 ∧ (psVal u).val = (hQ.toFin c.state).val)
    else if (psTag u).val = 1 then decide (lexIdx (psPos u) = c.inHead ∧ (psVal u).val = 0)
    else if h1 : 3 ≤ (psTag u).val ∧ (psTag u).val < 3 + t then
      decide (lexIdx (psPos u) = c.workHead ⟨(psTag u).val - 3, by omega⟩ ∧ (psVal u).val = 0)
    else if h2 : 3 + t ≤ (psTag u).val ∧ (psTag u).val < 3 + t + t then
      decide ((psVal u).val = (c.workTape ⟨(psTag u).val - (3 + t), by omega⟩ (lexIdx (psPos u))).encode)
    else false

/-- `FO(PFP)` update operator body stepping a polynomial-space TM configuration until halting. -/
def pspaceBody {Q : Type} (hQ : FinStates Q) {t : Nat} (M : DTM Q t) (D m : Nat) :
    FPForm [psArity D] (m + psArity D) :=
  let m0 := m + psArity D
  let uVar : Fin (psArity D) → Fin m0 := fun i => Fin.natAdd m i
  let tg := psTag uVar
  let pos := psPos uVar
  let vl := psVal uVar
  let isEmptyR : FPForm [psArity D] m0 :=
    .not (fpExistsK (psArity D) (.rel ⟨0, Nat.zero_lt_succ 0⟩ (fun i => Fin.natAdd m0 i)))
  let initClause : FPForm [psArity D] m0 :=
    .and isEmptyR (foToFP
      (.or (.and (foIsConst 0 tg) (.and (foTupleZero D pos) (foIsConst (hQ.toFin M.start).val vl)))
        (.or (.and (foIsConst 1 tg) (.and (foTupleZero D pos) (foIsConst 0 vl)))
          (.or (foOrList ((List.finRange t).map fun j =>
                  .and (foIsConst (3 + j.val) tg) (.and (foTupleZero D pos) (foIsConst 0 vl))))
            (foOrList ((List.finRange t).map fun j =>
              .and (foIsConst (3 + t + j.val) tg)
                (.or (.and (foTupleZero D pos) (foIsConst TapeSym.bos.encode vl))
                  (.and (.not (foTupleZero D pos)) (foIsConst TapeSym.blank.encode vl)))))))))
  let haltClause : FPForm [psArity D] m0 :=
    .and (foToFP (.and (foIsConst 2 tg) (foTupleZero D pos))) (psRelHaltVar D vl)
  let ih1 : Fin D → Fin (m0 + D) := fun i => Fin.natAdd m0 i
  let pos1 : Fin D → Fin (m0 + D) := fun i => Fin.castAdd D (pos i)
  let stepClauses : FPForm [psArity D] m0 :=
    fpOrList ((List.finRange hQ.card).flatMap fun qFin =>
      allInputSyms.flatMap fun a =>
        (allTapeSymTuples t).map fun syms =>
          let guard : FPForm [psArity D] m0 :=
            .and (psRelConst D 0 qFin.val)
              (.and (fpExistsK D (.and (psRelPosConst D 1 0 ih1) (foToFP (foReadInput D ih1 a))))
                (fpAndList ((List.finRange t).map fun j =>
                  fpExistsK D (.and (psRelPosConst D (3 + j.val) 0 ih1)
                    (psRelPosConst D (3 + t + j.val) (syms j).encode ih1)))))
          let effect : FPForm [psArity D] m0 :=
            match M.delta (hQ.ofFin qFin) a syms with
            | .halt b =>
              foToFP (.and (foIsConst 2 tg) (.and (foTupleZero D pos)
                (foIsConst (if b then 1 else 0) vl)))
            | .cont q' inDir workAct =>
              .or (foToFP (.and (foIsConst 0 tg) (.and (foTupleZero D pos)
                    (foIsConst (hQ.toFin q').val vl))))
                (.or (.and (foToFP (.and (foIsConst 1 tg) (foIsConst 0 vl)))
                      (fpExistsK D (.and (psRelPosConst D 1 0 ih1)
                        (foToFP (foMoveInHead D inDir ih1 pos1)))))
                  (.or (fpOrList ((List.finRange t).map fun j =>
                          .and (foToFP (.and (foIsConst (3 + j.val) tg) (foIsConst 0 vl)))
                            (fpExistsK D (.and (psRelPosConst D (3 + j.val) 0 ih1)
                              (foToFP (foMoveWorkHead D (workAct j).2 ih1 pos1))))))
                    (fpOrList ((List.finRange t).map fun j =>
                      .and (foToFP (foIsConst (3 + t + j.val) tg))
                        (fpExistsK D (.and (psRelPosConst D (3 + j.val) 0 ih1)
                          (.or (foToFP (.and (foTupleEq D pos1 ih1)
                                (foIsConst (workAct j).1.encode (Fin.castAdd D vl))))
                            (.and (foToFP (.not (foTupleEq D pos1 ih1)))
                              (psRelAtPos D (3 + t + j.val) pos1 (Fin.castAdd D vl))))))))))
          .and guard effect)
  .or initClause (.or haltClause stepClauses)

/-- **`PSPACE ⊆ FO(PFP)` (Immerman 1987):** every deterministic polynomial-space language is
definable in `FO(PFP)` over ordered binary word structures. -/
theorem imm87_PSPACE_subset_fopfp {L : Lang} (h : InPSPACE L) : InFOPFP L := by
  obtain ⟨Q, hQ, t, M, c, k, hM⟩ := h
  let D := k + 2
  let N₀ := max (max (hQ.card + 4) (3 + 2 * t + 4)) (max 4 (2 * c * 2 ^ k + 2 * c + 4))
  let body := pspaceBody hQ M D (0 + psArity D)
  let bigForm : FPForm [] 0 :=
    fpExistsK (psArity D)
      (.and (foToFP (.and (foIsConst 2 (psTag (fun i => Fin.natAdd 0 i)))
        (.and (foTupleZero D (psPos (fun i => Fin.natAdd 0 i)))
          (foIsConst 1 (psVal (fun i => Fin.natAdd 0 i))))))
        (.fp (psArity D) body (fun i => Fin.natAdd 0 i)))
  refine ⟨.or (foToFP (smallWordsForm L N₀)) (.and (foToFP (sizeAtLeastForm N₀)) bigForm), fun w => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [evalPFP, Bool.or_eq_true, Bool.and_eq_true, evalPFP_foToFP,
    evalFO_smallWordsForm, evalFO_sizeAtLeastForm]
  by_cases hlen : w.length < N₀
  · have hge : ¬(N₀ ≤ w.length) := by omega
    simp [hlen, hge]
  · have hn : N₀ ≤ w.length := by omega
    obtain ⟨h4, hqN, htN, hnp1', hpoly'⟩ := poly_encoding_bounds hn
    have hnp1 : w.length + 1 < w.length ^ D := hnp1'
    have hpoly : c * (w.length + 1) ^ k + c + 2 < w.length ^ D := hpoly'
    have hn0 : 0 < w.length := by omega
    have hD1 : 1 ≤ D := by omega
    simp only [hlen, false_and, hn, true_and, false_or, bigForm, evalPFP_fpExistsK, tupleAny_eq_true,
      evalPFP, Bool.and_eq_true, evalPFP_foToFP, evalFO, evalFO_foIsConst, evalFO_foTupleZero]
    let S := WordStruct.ofList w
    let env0 : Fin (0 + psArity D) → Fin w.length := fun _ => ⟨0, hn0⟩
    let F : Rel w.length (psArity D) → Rel w.length (psArity D) :=
      fun R u => evalPFP S (.cons R .nil) (appendEnv env0 u) body
    have hApp0 : ∀ (e0 : Fin (0 + psArity D) → Fin w.length) (u : Tuple w.length (psArity D))
        (i : Fin (psArity D)), appendEnv e0 u (Fin.natAdd (0 + psArity D) i) = u i :=
      fun e0 u i => appendEnv_natAdd e0 u i
    have hAppU0 : ∀ (u : Tuple w.length (psArity D)) (i : Fin (psArity D)),
        appendEnv Fin.elim0 u (Fin.natAdd 0 i) = u i := fun u i => appendEnv_natAdd Fin.elim0 u i
    have hF_iff_any : ∀ (e0 : Fin (0 + psArity D) → Fin w.length)
        (R : Rel w.length (psArity D)) (u : Tuple w.length (psArity D)),
        evalPFP S (.cons R .nil) (appendEnv e0 u) body = true ↔
        ((∀ x, R x = false) ∧
          (((psTag u).val = 0 ∧ lexIdx (psPos u) = 0 ∧ (psVal u).val = (hQ.toFin M.start).val) ∨
           ((psTag u).val = 1 ∧ lexIdx (psPos u) = 0 ∧ (psVal u).val = 0) ∨
           (∃ j : Fin t, (psTag u).val = 3 + j.val ∧ lexIdx (psPos u) = 0 ∧ (psVal u).val = 0) ∨
           (∃ j : Fin t, (psTag u).val = 3 + t + j.val ∧
             ((lexIdx (psPos u) = 0 ∧ (psVal u).val = TapeSym.bos.encode) ∨
              (lexIdx (psPos u) ≠ 0 ∧ (psVal u).val = TapeSym.blank.encode))))) ∨
        ((psTag u).val = 2 ∧ lexIdx (psPos u) = 0 ∧
          R (packPS ⟨2, by omega⟩ (ofLexIdx w.length hn0 D 0) (psVal u)) = true) ∨
        (∃ (qFin : Fin hQ.card) (a : InputSym) (syms : Fin t → TapeSym),
          R (packPS ⟨0, by omega⟩ (ofLexIdx w.length hn0 D 0) ⟨qFin.val, by have := qFin.isLt; omega⟩) = true ∧
          (∃ ih : Tuple w.length D, R (packPS ⟨1, by omega⟩ ih ⟨0, by omega⟩) = true ∧
            readInput w (lexIdx ih) = a) ∧
          (∀ j : Fin t, ∃ wh : Tuple w.length D,
            R (packPS ⟨3 + j.val, by have := j.isLt; omega⟩ wh ⟨0, by omega⟩) = true ∧
            R (packPS ⟨3 + t + j.val, by have := j.isLt; omega⟩ wh
              ⟨(syms j).encode, by cases syms j <;> simp [TapeSym.encode] <;> omega⟩) = true) ∧
          match M.delta (hQ.ofFin qFin) a syms with
          | .halt b => (psTag u).val = 2 ∧ lexIdx (psPos u) = 0 ∧ (psVal u).val = (if b then 1 else 0)
          | .cont q' inDir workAct =>
            ((psTag u).val = 0 ∧ lexIdx (psPos u) = 0 ∧ (psVal u).val = (hQ.toFin q').val) ∨
            ((psTag u).val = 1 ∧ (psVal u).val = 0 ∧
              ∃ ih : Tuple w.length D, R (packPS ⟨1, by omega⟩ ih ⟨0, by omega⟩) = true ∧
                lexIdx (psPos u) = moveInHead w.length (lexIdx ih) inDir) ∨
            (∃ j : Fin t, (psTag u).val = 3 + j.val ∧ (psVal u).val = 0 ∧
              ∃ wh : Tuple w.length D,
                R (packPS ⟨3 + j.val, by have := j.isLt; omega⟩ wh ⟨0, by omega⟩) = true ∧
                lexIdx (psPos u) = moveWorkHead (lexIdx wh) (workAct j).2) ∨
            (∃ j : Fin t, (psTag u).val = 3 + t + j.val ∧
              ∃ wh : Tuple w.length D,
                R (packPS ⟨3 + j.val, by have := j.isLt; omega⟩ wh ⟨0, by omega⟩) = true ∧
                ((psPos u = wh ∧ (psVal u).val = (workAct j).1.encode) ∨
                 (psPos u ≠ wh ∧
                   R (packPS ⟨3 + t + j.val, by have := j.isLt; omega⟩ (psPos u) (psVal u)) = true)))) := by
      intro e0 R u
      have hTagU : appendEnv e0 u (psTag (fun i => Fin.natAdd (0 + psArity D) i)) = psTag u := hApp0 e0 u _
      have hPosU : (fun i => appendEnv e0 u (psPos (fun k => Fin.natAdd (0 + psArity D) k) i)) = psPos u :=
        funext fun i => hApp0 e0 u _
      have hValU : appendEnv e0 u (psVal (fun i => Fin.natAdd (0 + psArity D) i)) = psVal u := hApp0 e0 u _
      simp only [body, pspaceBody, evalPFP, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, evalPFP_fpExistsK, tupleAny_eq_true, evalPFP_foToFP, evalFO,
        evalFO_foIsConst, evalFO_foTupleZero, evalFO_foOrList, evalPFP_fpOrList,
        List.mem_map, List.mem_flatMap, List.mem_finRange, true_and, RelEnv.get_zero,
        appendEnv_natAdd, hTagU, hPosU, hValU]
      apply or_congr
      · apply and_congr
        · constructor
          · intro hne x hx; exact hne ⟨x, hx⟩
          · rintro hall ⟨x, hx⟩; exact hall x hx
        · constructor
          · intro hrest
            rcases hrest with h0 | h1 | ⟨_, ⟨j, rfl⟩, hj⟩ | ⟨_, ⟨j, rfl⟩, hj⟩
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl ⟨j, by
                simpa [evalFO, evalFO_foIsConst, evalFO_foTupleZero, hTagU, hPosU, hValU] using hj⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨j, by
                simpa [evalFO, evalFO_foIsConst, evalFO_foTupleZero, Bool.not_eq_true',
                  Bool.eq_false_iff, hTagU, hPosU, hValU] using hj⟩))
          · intro hrest
            rcases hrest with h0 | h1 | ⟨j, hj⟩ | ⟨j, hj⟩
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl ⟨_, ⟨j, rfl⟩, by
                simpa [evalFO, evalFO_foIsConst, evalFO_foTupleZero, hTagU, hPosU, hValU] using hj⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨j, rfl⟩, by
                simpa [evalFO, evalFO_foIsConst, evalFO_foTupleZero, Bool.not_eq_true',
                  Bool.eq_false_iff, hTagU, hPosU, hValU] using hj⟩))
      · apply or_congr
        · rw [evalPFP_psRelHaltVar (by omega)]; simp [hValU, and_assoc]
        · constructor
          · rintro ⟨_, ⟨qFin, a, _, syms, _, rfl⟩, hGE⟩
            simp only [evalPFP, Bool.and_eq_true] at hGE
            obtain ⟨hG, hEf⟩ := hGE
            refine ⟨qFin, a, syms,
              (evalPFP_psRelConst hn0 (by omega) (by have := qFin.isLt; omega) S R _).mp hG.1, ?_, ?_, ?_⟩
            · obtain ⟨ih, hih⟩ := (tupleAny_eq_true _ _ _).mp (by simpa [evalPFP_fpExistsK] using hG.2.1)
              simp only [evalPFP, Bool.and_eq_true] at hih
              have h1 := (evalPFP_psRelPosConst (by omega) (by omega) S R _ _).mp hih.1
              have h2 := (evalFO_foReadInput w hn0 hD1 _ _ _).mp (by simpa [evalPFP_foToFP] using hih.2)
              exact ⟨ih, by simpa [appendEnv_natAdd] using h1, by simpa [appendEnv_natAdd] using h2⟩
            · intro j
              have hj := (evalPFP_fpAndList _ _ _ _).mp hG.2.2 _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
              obtain ⟨wh, hwh⟩ := (tupleAny_eq_true _ _ _).mp (by simpa [evalPFP_fpExistsK] using hj)
              simp only [evalPFP, Bool.and_eq_true] at hwh
              have h1 := (evalPFP_psRelPosConst (by have := j.isLt; omega) (by omega) S R _ _).mp hwh.1
              have h2 := (evalPFP_psRelPosConst (by have := j.isLt; omega)
                (by cases syms j <;> simp [TapeSym.encode] <;> omega) S R _ _).mp hwh.2
              exact ⟨wh, by simpa [appendEnv_natAdd] using h1, by simpa [appendEnv_natAdd] using h2⟩
            · cases hd : M.delta (hQ.ofFin qFin) a syms with
              | halt b =>
                rw [hd] at hEf
                simpa [evalPFP_foToFP, evalFO, evalFO_foIsConst, evalFO_foTupleZero, hTagU, hPosU, hValU] using hEf
              | cont q' inDir workAct =>
                rw [hd] at hEf
                simp only [evalPFP, Bool.or_eq_true, Bool.and_eq_true, evalPFP_foToFP, evalFO,
                  evalFO_foIsConst, evalFO_foTupleZero, evalPFP_fpExistsK, tupleAny_eq_true,
                  evalPFP_fpOrList, List.mem_map, List.mem_finRange, true_and, hTagU, hPosU, hValU] at hEf
                rcases hEf with h0 | ⟨⟨ht1, hv0⟩, ih, hih1, hih2⟩ | ⟨_, ⟨j, rfl⟩, hj⟩ | ⟨_, ⟨j, rfl⟩, hj⟩
                · exact Or.inl h0
                · refine Or.inr (Or.inl ⟨ht1, hv0, ih,
                    by simpa [appendEnv_natAdd] using (evalPFP_psRelPosConst (by omega) (by omega) S R _ _).mp hih1,
                    by simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU] using
                      (evalFO_foMoveInHead w hn0 hD1 _ _ _ _).mp hih2⟩)
                · simp only [evalPFP, Bool.and_eq_true, evalPFP_foToFP, evalFO, evalFO_foIsConst,
                    evalPFP_fpExistsK, tupleAny_eq_true, hTagU, hValU] at hj
                  obtain ⟨⟨htj, hv0⟩, wh, hwh1, hwh2⟩ := hj
                  refine Or.inr (Or.inr (Or.inl ⟨j, htj, hv0, wh,
                    by simpa [appendEnv_natAdd] using
                      (evalPFP_psRelPosConst (by have := j.isLt; omega) (by omega) S R _ _).mp hwh1,
                    by simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU] using
                      (evalFO_foMoveWorkHead S _ D _ _ _).mp hwh2⟩))
                · simp only [evalPFP, Bool.and_eq_true, evalPFP_foToFP, evalFO, evalFO_foIsConst,
                    evalPFP_fpExistsK, tupleAny_eq_true, hTagU] at hj
                  obtain ⟨htj, wh, hwh1, hwh2⟩ := hj
                  refine Or.inr (Or.inr (Or.inr ⟨j, htj, wh,
                    by simpa [appendEnv_natAdd] using
                      (evalPFP_psRelPosConst (by have := j.isLt; omega) (by omega) S R _ _).mp hwh1, ?_⟩))
                  simp only [Bool.or_eq_true, Bool.and_eq_true,
                    evalFO_foTupleEq, evalFO_foIsConst, Bool.not_eq_true', Bool.eq_false_iff,
                    ne_eq, appendEnv_castAdd, appendEnv_natAdd, hPosU, hValU] at hwh2
                  rcases hwh2 with ⟨heq, hv⟩ | ⟨hne, hR'⟩
                  · exact Or.inl ⟨heq, hv⟩
                  · exact Or.inr ⟨hne, by simpa [appendEnv_castAdd, hPosU, hValU] using
                      (evalPFP_psRelAtPos (by have := j.isLt; omega) S R _ _ _).mp hR'⟩
          · rintro ⟨qFin, a, syms, hq, ⟨ih, hih1, hih2⟩, hwhs, hEf⟩
            refine ⟨_, ⟨qFin, a, mem_allInputSyms a, syms, mem_allTapeSymTuples syms, rfl⟩, ?_⟩
            simp only [evalPFP, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · refine ⟨(evalPFP_psRelConst hn0 (by omega) (by have := qFin.isLt; omega) S R _).mpr hq,
                (by
                  simp only [evalPFP_fpExistsK, tupleAny_eq_true, evalPFP, Bool.and_eq_true, evalPFP_foToFP]
                  exact ⟨ih, (evalPFP_psRelPosConst (by omega) (by omega) S R _ _).mpr
                      (by simpa [appendEnv_natAdd] using hih1),
                    (evalFO_foReadInput w hn0 hD1 _ _ _).mpr (by simpa [appendEnv_natAdd] using hih2)⟩),
                (evalPFP_fpAndList _ _ _ _).mpr fun ψ hψ => by
                  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
                  obtain ⟨wh, hw1, hw2⟩ := hwhs j
                  simp only [evalPFP_fpExistsK, tupleAny_eq_true, evalPFP, Bool.and_eq_true]
                  exact ⟨wh, (evalPFP_psRelPosConst (by have := j.isLt; omega) (by omega) S R _ _).mpr
                      (by simpa [appendEnv_natAdd] using hw1),
                    (evalPFP_psRelPosConst (by have := j.isLt; omega)
                      (by cases syms j <;> simp [TapeSym.encode] <;> omega) S R _ _).mpr
                      (by simpa [appendEnv_natAdd] using hw2)⟩⟩
            · cases hd : M.delta (hQ.ofFin qFin) a syms with
              | halt b =>
                rw [hd] at hEf
                simpa [evalPFP_foToFP, evalFO, evalFO_foIsConst, evalFO_foTupleZero, hTagU, hPosU, hValU] using hEf
              | cont q' inDir workAct =>
                rw [hd] at hEf
                simp only [evalPFP, Bool.or_eq_true, Bool.and_eq_true, evalPFP_foToFP, evalFO,
                  evalFO_foIsConst, evalFO_foTupleZero, evalPFP_fpExistsK, tupleAny_eq_true,
                  evalPFP_fpOrList, List.mem_map, List.mem_finRange, true_and, hTagU, hPosU, hValU]
                rcases hEf with h0 | ⟨ht1, hv0, ih', hih1', hih2'⟩ | ⟨j, htj, hv0, wh, hwh1, hwh2⟩ |
                    ⟨j, htj, wh, hwh1, hwh2⟩
                · exact Or.inl h0
                · refine Or.inr (Or.inl ⟨⟨ht1, hv0⟩, ih',
                    (evalPFP_psRelPosConst (by omega) (by omega) S R _ _).mpr
                      (by simpa [appendEnv_natAdd] using hih1'),
                    (evalFO_foMoveInHead w hn0 hD1 _ _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU] using hih2')⟩)
                · refine Or.inr (Or.inr (Or.inl ⟨_, ⟨j, rfl⟩, ?_⟩))
                  simp only [evalPFP, Bool.and_eq_true, evalPFP_foToFP, evalFO, evalFO_foIsConst,
                    evalPFP_fpExistsK, tupleAny_eq_true, hTagU, hValU]
                  exact ⟨⟨htj, hv0⟩, wh,
                    (evalPFP_psRelPosConst (by have := j.isLt; omega) (by omega) S R _ _).mpr
                      (by simpa [appendEnv_natAdd] using hwh1),
                    (evalFO_foMoveWorkHead S _ D _ _ _).mpr
                      (by simpa [appendEnv_castAdd, appendEnv_natAdd, hPosU] using hwh2)⟩
                · refine Or.inr (Or.inr (Or.inr ⟨_, ⟨j, rfl⟩, ?_⟩))
                  simp only [evalPFP, Bool.and_eq_true, evalPFP_foToFP, evalFO, evalFO_foIsConst,
                    evalPFP_fpExistsK, tupleAny_eq_true, hTagU]
                  refine ⟨htj, wh,
                    (evalPFP_psRelPosConst (by have := j.isLt; omega) (by omega) S R _ _).mpr
                      (by simpa [appendEnv_natAdd] using hwh1), ?_⟩
                  simp only [Bool.or_eq_true, Bool.and_eq_true,
                    evalFO_foTupleEq, evalFO_foIsConst, Bool.not_eq_true', Bool.eq_false_iff,
                    ne_eq, appendEnv_castAdd, appendEnv_natAdd, hPosU, hValU]
                  rcases hwh2 with ⟨heq, hv⟩ | ⟨hne, hR'⟩
                  · exact Or.inl ⟨heq, hv⟩
                  · exact Or.inr ⟨hne, (evalPFP_psRelAtPos (by have := j.isLt; omega) S R _ _ _).mpr
                      (by simpa [appendEnv_castAdd, hPosU, hValU] using hR')⟩
    have hF_iff := hF_iff_any env0
    have hOpEq : ∀ e0, (fun R v => evalPFP S (.cons R .nil) (appendEnv e0 v) body) = F := fun e0 =>
      funext fun R => funext fun v => Bool.eq_iff_iff.mpr ((hF_iff_any e0 R v).trans (hF_iff_any env0 R v).symm)
    have hStep0 : F (fun _ => false) = cfgPSRel hQ w.length D (.inl (initConfig M.start t)) := by
      funext u; apply Bool.eq_iff_iff.mpr; rw [hF_iff]
      simp only [Bool.false_eq_true, and_false, false_and, exists_false, or_false, implies_true,
        true_and, cfgPSRel, initConfig]
      constructor
      · rintro (⟨h0, hp0, hv⟩ | ⟨h1, hp0, hv⟩ | ⟨j, hj, hp0, hv⟩ | ⟨j, hj, hbr⟩)
        · simp [h0, hp0, hv]
        · simp [h1, hp0, hv]
        · have hc1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
          simp [hj, hc1, show 3 + j.val ≠ 1 by omega, hp0, hv]
        · have hc2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t := ⟨by omega, by have := j.isLt; omega⟩
          simp only [hj, show 3 + t + j.val ≠ 0 by omega, show 3 + t + j.val ≠ 1 by omega,
            show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega, hc2, and_self, ↓reduceIte, ↓reduceDIte]
          rcases hbr with ⟨hp0, hv⟩ | ⟨hpne, hv⟩
          · simp [hp0, hv]
          · simp [hpne, hv]
      · intro hC
        by_cases c0 : (psTag u).val = 0
        · simp only [c0, ↓reduceIte] at hC; have hC := of_decide_eq_true hC; exact Or.inl ⟨c0, hC.1, hC.2⟩
        · simp only [c0, ↓reduceIte] at hC
          by_cases c1 : (psTag u).val = 1
          · simp only [c1, ↓reduceIte] at hC; have hC := of_decide_eq_true hC; exact Or.inr (Or.inl ⟨c1, hC.1, hC.2⟩)
          · simp only [c1, ↓reduceIte] at hC
            by_cases c3 : 3 ≤ (psTag u).val ∧ (psTag u).val < 3 + t
            · simp only [c3, and_self, ↓reduceDIte] at hC; have hC := of_decide_eq_true hC
              exact Or.inr (Or.inr (Or.inl ⟨⟨(psTag u).val - 3, by omega⟩, by dsimp; omega, hC.1, hC.2⟩))
            · simp only [c3, ↓reduceDIte] at hC
              by_cases c4 : 3 + t ≤ (psTag u).val ∧ (psTag u).val < 3 + t + t
              · simp only [c4, and_self, ↓reduceDIte] at hC; have hC := of_decide_eq_true hC
                refine Or.inr (Or.inr (Or.inr ⟨⟨(psTag u).val - (3 + t), by omega⟩, by dsimp; omega, ?_⟩))
                by_cases hp0 : lexIdx (psPos u) = 0
                · rw [hp0] at hC; exact Or.inl ⟨hp0, by simpa using hC⟩
                · simp only [hp0, ↓reduceIte] at hC; exact Or.inr ⟨hp0, hC⟩
              · simp only [c4, ↓reduceDIte] at hC; cases hC
    have hFixHalt : ∀ b : Bool,
        F (cfgPSRel (t := t) hQ w.length D (.inr b)) = cfgPSRel (t := t) hQ w.length D (.inr b) := by
      intro b; funext u; apply Bool.eq_iff_iff.mpr; rw [hF_iff]
      have hNonEmpty : ¬(∀ x, cfgPSRel (t := t) hQ w.length D (.inr b) x = false) := fun hall => by
        have hx := hall (packPS ⟨2, by omega⟩ (ofLexIdx w.length hn0 D 0)
          ⟨if b then 1 else 0, by cases b <;> dsimp <;> omega⟩)
        simp [cfgPSRel, packPS_tag, packPS_pos, packPS_val, lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)] at hx
      simp only [hNonEmpty, false_and, false_or]
      simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val,
        lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0), decide_eq_true_eq]
      constructor
      · rintro (⟨h2, hp0, _, _, hv⟩ | ⟨qFin, _, _, hq, _⟩)
        · exact ⟨h2, hp0, hv⟩
        · simp at hq
      · rintro ⟨h2, hp0, hv⟩
        exact Or.inl ⟨h2, hp0, trivial, trivial, hv⟩
    have hStepActive : ∀ (cfg : TMConfig Q t),
        cfg.inHead ≤ w.length + 1 →
        (∀ j, cfg.workHead j ≤ c * (w.length + 1) ^ k + c) →
        F (cfgPSRel hQ w.length D (.inl cfg)) =
          match M.delta cfg.state (readInput w cfg.inHead) (fun j => cfg.workTape j (cfg.workHead j)) with
          | .halt b => cfgPSRel (t := t) hQ w.length D (.inr b)
          | .cont q' inDir workAct => cfgPSRel hQ w.length D (.inl (applyStep w cfg q' inDir workAct)) := by
      intro cfg hIn hSp
      have hNonEmpty : ¬(∀ x, cfgPSRel hQ w.length D (.inl cfg) x = false) := fun hall => by
        have hx := hall (packPS ⟨0, by omega⟩ (ofLexIdx w.length hn0 D 0)
          ⟨(hQ.toFin cfg.state).val, by have := (hQ.toFin cfg.state).isLt; omega⟩)
        simp [cfgPSRel, packPS_tag, packPS_pos, packPS_val, lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)] at hx
      have hNoHalt : ∀ v, cfgPSRel hQ w.length D (.inl cfg)
          (packPS ⟨2, by omega⟩ (ofLexIdx w.length hn0 D 0) v) = false := fun _ => by
        simp [cfgPSRel, packPS_tag, show ¬(3 + t ≤ 2) by omega]
      funext u; apply Bool.eq_iff_iff.mpr; rw [hF_iff]
      simp only [hNonEmpty, false_and, false_or, hNoHalt, Bool.false_eq_true, and_false]
      constructor
      · rintro ⟨qFin, a, syms, hq, ⟨ih, hih, ha⟩, hwhs, hEf⟩
        simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val, ↓reduceIte, decide_eq_true_eq] at hq
        have hqEq : hQ.ofFin qFin = cfg.state := by
          have : qFin = hQ.toFin cfg.state := Fin.ext hq.2
          rw [this, hQ.left_inv]
        simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val, show (1 : Nat) ≠ 0 by decide,
          ↓reduceIte, decide_eq_true_eq] at hih
        have haEq : a = readInput w cfg.inHead := by rw [← ha, hih.1]
        have hsEq : syms = fun j => cfg.workTape j (cfg.workHead j) := funext fun j => by
          obtain ⟨wh, hw1, hw2⟩ := hwhs j
          have hc1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
          have hc2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t := ⟨by omega, by have := j.isLt; omega⟩
          simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val, show 3 + j.val ≠ 0 by omega,
            show 3 + j.val ≠ 1 by omega, hc1, and_self, ↓reduceIte, ↓reduceDIte, decide_eq_true_eq] at hw1
          simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val, show 3 + t + j.val ≠ 0 by omega,
            show 3 + t + j.val ≠ 1 by omega, show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega,
            hc2, and_self, ↓reduceIte, ↓reduceDIte, decide_eq_true_eq] at hw2
          have hidx1 : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨3 + t + j.val - (3 + t), by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
          rw [hidx1] at hw1; rw [hidx2, hw1.1] at hw2
          simpa using congrArg TapeSym.decode hw2
        rw [hqEq, haEq, hsEq] at hEf
        cases hd : M.delta cfg.state (readInput w cfg.inHead) (fun j => cfg.workTape j (cfg.workHead j)) with
        | halt b => rw [hd] at hEf; simp [cfgPSRel, hEf]
        | cont q' inDir workAct =>
          rw [hd] at hEf
          rcases hEf with ⟨ht0, hp0, hv⟩ | ⟨ht1, hv0, ih', hih', hmv⟩ |
              ⟨j, htj, hv0, wh, hwh1, hmv⟩ | ⟨j, htj, wh, hwh1, hbr⟩
          · simp [cfgPSRel, applyStep, ht0, hp0, hv]
          · simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val, show (1 : Nat) ≠ 0 by decide,
              ↓reduceIte, decide_eq_true_eq] at hih'
            simp [cfgPSRel, applyStep, ht1, hv0, hmv, hih'.1]
          · have hc1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
            simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val, show 3 + j.val ≠ 0 by omega,
              show 3 + j.val ≠ 1 by omega, hc1, and_self, ↓reduceIte, ↓reduceDIte, decide_eq_true_eq] at hwh1
            have hidx1 : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
            rw [hidx1] at hwh1
            simp [cfgPSRel, applyStep, htj, hc1, show 3 + j.val ≠ 1 by omega, hv0, hmv, hwh1.1]
          · have hc1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
            have hc2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t := ⟨by omega, by have := j.isLt; omega⟩
            simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val, show 3 + j.val ≠ 0 by omega,
              show 3 + j.val ≠ 1 by omega, hc1, and_self, ↓reduceIte, ↓reduceDIte, decide_eq_true_eq] at hwh1
            have hidx1 : (⟨3 + j.val - 3, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
            have hidx2 : (⟨3 + t + j.val - (3 + t), by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
            rw [hidx1] at hwh1
            simp only [cfgPSRel, htj, show 3 + t + j.val ≠ 0 by omega, show 3 + t + j.val ≠ 1 by omega,
              show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega, hc2, and_self, ↓reduceIte,
              ↓reduceDIte, decide_eq_true_eq, hidx2, applyStep, writeCell]
            rcases hbr with ⟨heq, hv⟩ | ⟨hne, hR'⟩
            · rw [heq, hwh1.1]; simp [hv]
            · have hneIdx : lexIdx (psPos u) ≠ cfg.workHead j := fun hEq =>
                hne (lexIdx_injective (hEq.trans hwh1.1.symm))
              simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val, show 3 + t + j.val ≠ 0 by omega,
                show 3 + t + j.val ≠ 1 by omega, show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega,
                hc2, and_self, ↓reduceIte, ↓reduceDIte, decide_eq_true_eq, hidx2] at hR'
              simp [hneIdx, hR']
      · intro hTarget
        have hIHin : cfgPSRel hQ w.length D (.inl cfg)
            (packPS ⟨1, by omega⟩ (ofLexIdx w.length hn0 D cfg.inHead) ⟨0, by omega⟩) = true := by
          simp [cfgPSRel, packPS_tag, packPS_pos, packPS_val,
            lexIdx_ofLexIdx hn0 (by omega : cfg.inHead < w.length ^ D)]
        have hWHin : ∀ j : Fin t, cfgPSRel hQ w.length D (.inl cfg)
            (packPS ⟨3 + j.val, by have := j.isLt; omega⟩ (ofLexIdx w.length hn0 D (cfg.workHead j))
              ⟨0, by omega⟩) = true := fun j => by
          have hc1 : 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + t := ⟨by omega, by have := j.isLt; omega⟩
          simp [cfgPSRel, packPS_tag, packPS_pos, packPS_val, show 3 + j.val ≠ 1 by omega, hc1,
            lexIdx_ofLexIdx hn0 (by have := hSp j; omega : cfg.workHead j < w.length ^ D)]
        refine ⟨hQ.toFin cfg.state, readInput w cfg.inHead, fun j => cfg.workTape j (cfg.workHead j),
          by simp [cfgPSRel, packPS_tag, packPS_pos, packPS_val, lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)],
          ⟨ofLexIdx w.length hn0 D cfg.inHead, hIHin, by rw [lexIdx_ofLexIdx hn0 (by omega)]⟩,
          fun j => ⟨ofLexIdx w.length hn0 D (cfg.workHead j), hWHin j, by
            have hc2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t := ⟨by omega, by have := j.isLt; omega⟩
            simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val, show 3 + t + j.val ≠ 0 by omega,
              show 3 + t + j.val ≠ 1 by omega, show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega,
              hc2, and_self, ↓reduceIte, ↓reduceDIte, decide_eq_true_eq]
            have hidx : (⟨3 + t + j.val - (3 + t), by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
            rw [hidx, lexIdx_ofLexIdx hn0 (by have := hSp j; omega)]⟩, ?_⟩
        rw [hQ.left_inv]
        cases hd : M.delta cfg.state (readInput w cfg.inHead) (fun j => cfg.workTape j (cfg.workHead j)) with
        | halt b =>
          rw [hd] at hTarget; simp only [cfgPSRel, decide_eq_true_eq] at hTarget; exact hTarget
        | cont q' inDir workAct =>
          rw [hd] at hTarget
          simp only [cfgPSRel, applyStep] at hTarget
          by_cases c0t : (psTag u).val = 0
          · simp only [c0t, ↓reduceIte] at hTarget; have hTarget := of_decide_eq_true hTarget
            exact Or.inl ⟨c0t, hTarget.1, hTarget.2⟩
          · simp only [c0t, ↓reduceIte] at hTarget
            by_cases c1t : (psTag u).val = 1
            · simp only [c1t, ↓reduceIte] at hTarget; have hTarget := of_decide_eq_true hTarget
              exact Or.inr (Or.inl ⟨c1t, hTarget.2, ofLexIdx w.length hn0 D cfg.inHead, hIHin,
                by rw [lexIdx_ofLexIdx hn0 (by omega)]; exact hTarget.1⟩)
            · simp only [c1t, ↓reduceIte] at hTarget
              by_cases c3t : 3 ≤ (psTag u).val ∧ (psTag u).val < 3 + t
              · simp only [c3t, and_self, ↓reduceDIte] at hTarget; have hTarget := of_decide_eq_true hTarget
                let j : Fin t := ⟨(psTag u).val - 3, by omega⟩
                exact Or.inr (Or.inr (Or.inl ⟨j, by dsimp [j]; omega, hTarget.2,
                  ofLexIdx w.length hn0 D (cfg.workHead j), hWHin j,
                  by rw [lexIdx_ofLexIdx hn0 (by have := hSp j; omega)]; exact hTarget.1⟩))
              · simp only [c3t, ↓reduceDIte] at hTarget
                by_cases c4t : 3 + t ≤ (psTag u).val ∧ (psTag u).val < 3 + t + t
                · simp only [c4t, and_self, ↓reduceDIte, writeCell] at hTarget
                  have hTarget := of_decide_eq_true hTarget
                  let j : Fin t := ⟨(psTag u).val - (3 + t), by omega⟩
                  refine Or.inr (Or.inr (Or.inr ⟨j, by dsimp [j]; omega,
                    ofLexIdx w.length hn0 D (cfg.workHead j), hWHin j, ?_⟩))
                  by_cases hpeq : psPos u = ofLexIdx w.length hn0 D (cfg.workHead j)
                  · have hpeq' : lexIdx (psPos u) = cfg.workHead j := by
                      rw [hpeq, lexIdx_ofLexIdx hn0 (by have := hSp j; omega)]
                    simp only [hpeq', j, ↓reduceIte] at hTarget
                    exact Or.inl ⟨hpeq, hTarget⟩
                  · have hpne' : lexIdx (psPos u) ≠ cfg.workHead j := fun he =>
                      hpeq (lexIdx_injective (he.trans (lexIdx_ofLexIdx hn0 (by have := hSp j; omega)).symm))
                    simp only [hpne', j, ↓reduceIte] at hTarget
                    refine Or.inr ⟨hpeq, ?_⟩
                    have hc2 : 3 + t ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t + t := ⟨by omega, by have := j.isLt; omega⟩
                    simp only [cfgPSRel, packPS_tag, packPS_pos, packPS_val,
                      show 3 + t + j.val ≠ 0 by omega, show 3 + t + j.val ≠ 1 by omega,
                      show ¬(3 ≤ 3 + t + j.val ∧ 3 + t + j.val < 3 + t) by omega, hc2, and_self, ↓reduceIte,
                      ↓reduceDIte, decide_eq_true_eq]
                    have hidx : (⟨3 + t + j.val - (3 + t), by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
                    rw [hidx]; exact hTarget
                · simp only [c4t, ↓reduceDIte] at hTarget; cases hTarget
    have hExecIter : ∀ {steps : Nat} {cfg c_end : TMConfig Q t} {b : Bool},
        M.Exec w (c * (w.length + 1) ^ k + c) steps cfg c_end b →
        cfg.inHead ≤ w.length + 1 →
        ∀ τ, iterOp F τ = cfgPSRel hQ w.length D (.inl cfg) →
          iterOp F (τ + steps + 1) = cfgPSRel (t := t) hQ w.length D (.inr b) := by
      intro steps cfg c_end b hExec
      induction hExec with
      | @halt cfg b hS hδ =>
        intro hIn τ hτ
        show F (iterOp F (τ + 0)) = cfgPSRel (t := t) hQ w.length D (.inr b)
        rw [Nat.add_zero, hτ, hStepActive cfg hIn hS, hδ]
      | @step st cfg c_end q' inDir workAct b hS hδ _ ih =>
        intro hIn τ hτ
        have hnext : iterOp F (τ + 1) = cfgPSRel hQ w.length D (.inl (applyStep w cfg q' inDir workAct)) := by
          show F (iterOp F τ) = _
          rw [hτ, hStepActive cfg hIn hS, hδ]
        have hres := ih (moveInHead_le w.length cfg.inHead inDir hIn) (τ + 1) hnext
        rwa [show τ + 1 + st + 1 = τ + (st + 1) + 1 by omega] at hres
    obtain ⟨steps, c_end, hExec⟩ := hM w
    have hAt : iterOp F (1 + steps + 1) = cfgPSRel (t := t) hQ w.length D (.inr (L w)) :=
      hExecIter hExec (Nat.zero_le _) 1 hStep0
    have hPfp : pfpFixpoint F = cfgPSRel (t := t) hQ w.length D (.inr (L w)) := by
      rw [pfpFixpoint_eq_of_fixpoint (t := 1 + steps + 1) (by rw [hAt, hFixHalt]), hAt]
    constructor
    · rintro ⟨u, ⟨ht2, hp0, hv1⟩, hP⟩
      rw [hOpEq] at hP
      have hP' : cfgPSRel (t := t) hQ w.length D (.inr (L w)) u = true := by
        rw [← hPfp]; simpa [appendEnv] using hP
      have hv1' : (psVal u).val = 1 := by simpa [psVal, appendEnv] using hv1
      simp only [cfgPSRel, decide_eq_true_eq] at hP'
      cases hLw : L w with
      | true => rfl
      | false => rw [hLw] at hP'; simp [hv1'] at hP'
    · intro hLw
      let u0 := packPS ⟨2, by omega⟩ (ofLexIdx w.length hn0 D 0) ⟨1, by omega⟩
      have hU0Eq : (fun i => appendEnv Fin.elim0 u0 (Fin.natAdd 0 i)) = u0 := funext (hAppU0 u0)
      have hU0Pos : (fun i => appendEnv Fin.elim0 u0 (psPos (fun k => Fin.natAdd 0 k) i)) =
          ofLexIdx w.length hn0 D 0 := funext fun i => by
        rw [psPos, hAppU0]; exact congrFun (packPS_pos _ _ _) i
      refine ⟨u0, ⟨by rw [psTag, hAppU0]; simp [u0, packPS],
          by rw [hU0Pos]; exact lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0),
          by rw [psVal, hAppU0]; simp [u0, packPS]⟩, ?_⟩
      rw [hOpEq, hU0Eq]
      rw [hPfp, hLw]
      simp [cfgPSRel, u0, packPS_tag, packPS_pos, packPS_val, lexIdx_ofLexIdx hn0 (Nat.pow_pos hn0)]

/-- **`PSPACE = FO(PFP)` (Immerman 1987):** deterministic polynomial space equals partial
fixed-point logic on ordered binary word structures. -/
theorem imm87_PSPACE_eq_fopfp (L : Lang) : InPSPACE L ↔ InFOPFP L :=
  ⟨imm87_PSPACE_subset_fopfp, imm87_fopfp_subset_PSPACE⟩

/-! ## Section 3: Descriptive Reformulations of Open Complexity Separations -/

/-- **Descriptive Reformulation of `L = NL`:** `L = NL` holds iff `FO(DTC)` and `FO(TC)` define
the exact same class of binary languages on ordered structures. -/
theorem imm87_L_eq_NL_iff :
    (∀ L : Lang, InL L ↔ InNL L) ↔ (∀ L : Lang, InFODTC L ↔ InFOTC L) :=
  ⟨fun h L => (imm87_L_eq_fodtc L).symm.trans ((h L).trans (imm87_NL_eq_fotc L)),
   fun h L => (imm87_L_eq_fodtc L).trans ((h L).trans (imm87_NL_eq_fotc L).symm)⟩

/-- **Descriptive Reformulation of `NL = P`:** `NL = P` holds iff `FO(TC)` and `FO(LFP)` define
the exact same class of binary languages on ordered structures. -/
theorem imm87_NL_eq_P_iff :
    (∀ L : Lang, InNL L ↔ InP L) ↔ (∀ L : Lang, InFOTC L ↔ InFOLFP L) :=
  ⟨fun h L => (imm87_NL_eq_fotc L).symm.trans ((h L).trans (imm87_P_eq_folfp L)),
   fun h L => (imm87_NL_eq_fotc L).trans ((h L).trans (imm87_P_eq_folfp L).symm)⟩

/-- **Descriptive Reformulation of `P = PSPACE`:** `P = PSPACE` holds iff `FO(LFP)` and `FO(PFP)`
define the exact same class of binary languages on ordered structures. -/
theorem imm87_P_eq_PSPACE_iff :
    (∀ L : Lang, InP L ↔ InPSPACE L) ↔ (∀ L : Lang, InFOLFP L ↔ InFOPFP L) :=
  ⟨fun h L => (imm87_P_eq_folfp L).symm.trans ((h L).trans (imm87_PSPACE_eq_fopfp L)),
   fun h L => (imm87_P_eq_folfp L).trans ((h L).trans (imm87_PSPACE_eq_fopfp L).symm)⟩

/-- **Descriptive Reformulation of `L = P`:** `L = P` holds iff `FO(DTC)` equals `FO(LFP)`. -/
theorem imm87_L_eq_P_iff :
    (∀ L : Lang, InL L ↔ InP L) ↔ (∀ L : Lang, InFODTC L ↔ InFOLFP L) :=
  ⟨fun h L => (imm87_L_eq_fodtc L).symm.trans ((h L).trans (imm87_P_eq_folfp L)),
   fun h L => (imm87_L_eq_fodtc L).trans ((h L).trans (imm87_P_eq_folfp L).symm)⟩

/-- **Descriptive Reformulation of `L = PSPACE`:** `L = PSPACE` holds iff `FO(DTC)` equals `FO(PFP)`. -/
theorem imm87_L_eq_PSPACE_iff :
    (∀ L : Lang, InL L ↔ InPSPACE L) ↔ (∀ L : Lang, InFODTC L ↔ InFOPFP L) :=
  ⟨fun h L => (imm87_L_eq_fodtc L).symm.trans ((h L).trans (imm87_PSPACE_eq_fopfp L)),
   fun h L => (imm87_L_eq_fodtc L).trans ((h L).trans (imm87_PSPACE_eq_fopfp L).symm)⟩

/-! ## Section 4: Order Necessity (`EVEN ∉` Unordered `FO(LFP)`), Ordered Contrast & Concrete Witnesses -/

/-- Unordered fixed-point logic formulas `UnordFPForm ar m` over pure sets (equality `=` and bound
relation variables only; no linear order `<` and no input predicate). -/
inductive UnordFPForm : List Nat → Nat → Type where
  | tt {ar : List Nat} {m : Nat} : UnordFPForm ar m
  | ff {ar : List Nat} {m : Nat} : UnordFPForm ar m
  | eq {ar : List Nat} {m : Nat} (x y : Fin m) : UnordFPForm ar m
  | rel {ar : List Nat} {m : Nat} (idx : Fin ar.length) (args : Fin ar[idx.val] → Fin m) :
      UnordFPForm ar m
  | not {ar : List Nat} {m : Nat} (φ : UnordFPForm ar m) : UnordFPForm ar m
  | and {ar : List Nat} {m : Nat} (φ ψ : UnordFPForm ar m) : UnordFPForm ar m
  | or {ar : List Nat} {m : Nat} (φ ψ : UnordFPForm ar m) : UnordFPForm ar m
  | ex {ar : List Nat} {m : Nat} (φ : UnordFPForm ar (m + 1)) : UnordFPForm ar m
  | all {ar : List Nat} {m : Nat} (φ : UnordFPForm ar (m + 1)) : UnordFPForm ar m
  | fp {ar : List Nat} {m : Nat} (k : Nat) (body : UnordFPForm (k :: ar) (m + k))
      (args : Fin k → Fin m) : UnordFPForm ar m

/-- Embeds an unordered `UnordFPForm` into `FPForm` (producing a formula free of `<` and `input`). -/
def UnordFPForm.toFPForm : ∀ {ar : List Nat} {m : Nat}, UnordFPForm ar m → FPForm ar m
  | _, _, .tt => .tt
  | _, _, .ff => .ff
  | _, _, .eq x y => .eq x y
  | _, _, .rel idx args => .rel idx args
  | _, _, .not φ => .not φ.toFPForm
  | _, _, .and φ ψ => .and φ.toFPForm ψ.toFPForm
  | _, _, .or φ ψ => .or φ.toFPForm ψ.toFPForm
  | _, _, .ex φ => .ex φ.toFPForm
  | _, _, .all φ => .all φ.toFPForm
  | _, _, .fp k body args => .fp k body.toFPForm args

/-- Syntactic positivity predicate for unordered `FO(LFP)` formulas. -/
def IsPosUnordLFP {ar : List Nat} {m : Nat} (φ : UnordFPForm ar m) : Bool :=
  IsPosLFP φ.toFPForm

/-- Evaluates an unordered `FO(LFP)` formula over the pure finite set `Fin n` (no linear order). -/
def evalUnordLFP (n : Nat) :
    ∀ {ar : List Nat} {m : Nat}, RelEnv n ar → (Fin m → Fin n) → UnordFPForm ar m → Bool
  | _, _, _, _, .tt => true
  | _, _, _, _, .ff => false
  | _, _, _, env, .eq x y => decide (env x = env y)
  | _, _, ρ, env, .rel idx args => ρ.get idx (fun i => env (args i))
  | _, _, ρ, env, .not φ => !evalUnordLFP n ρ env φ
  | _, _, ρ, env, .and φ ψ => evalUnordLFP n ρ env φ && evalUnordLFP n ρ env ψ
  | _, _, ρ, env, .or φ ψ => evalUnordLFP n ρ env φ || evalUnordLFP n ρ env ψ
  | _, _, ρ, env, .ex φ => finAny (fun a => evalUnordLFP n ρ (snocEnv env a) φ)
  | _, _, ρ, env, .all φ => finAll (fun a => evalUnordLFP n ρ (snocEnv env a) φ)
  | _, _, ρ, env, .fp k body args =>
      let F : Rel n k → Rel n k := fun R u => evalUnordLFP n (.cons R ρ) (appendEnv env u) body
      lfpFixpoint F (fun i => env (args i))

private theorem evalUnordLFP_eq_evalLFP {n : Nat} (S : WordStruct n) :
    ∀ {ar : List Nat} {m : Nat} (ρ : RelEnv n ar) (env : Fin m → Fin n) (φ : UnordFPForm ar m),
      evalUnordLFP n ρ env φ = evalLFP S ρ env φ.toFPForm
  | _, _, _, _, .tt => rfl
  | _, _, _, _, .ff => rfl
  | _, _, _, _, .eq _ _ => rfl
  | _, _, _, _, .rel _ _ => rfl
  | _, _, ρ, env, .not φ => congrArg (!·) (evalUnordLFP_eq_evalLFP S ρ env φ)
  | _, _, ρ, env, .and φ ψ => by
      simp [evalUnordLFP, UnordFPForm.toFPForm, evalLFP,
        evalUnordLFP_eq_evalLFP S ρ env φ, evalUnordLFP_eq_evalLFP S ρ env ψ]
  | _, _, ρ, env, .or φ ψ => by
      simp [evalUnordLFP, UnordFPForm.toFPForm, evalLFP,
        evalUnordLFP_eq_evalLFP S ρ env φ, evalUnordLFP_eq_evalLFP S ρ env ψ]
  | _, _, ρ, env, .ex φ => by
      simp only [evalUnordLFP, UnordFPForm.toFPForm, evalLFP]
      exact congrArg finAny (funext fun a => evalUnordLFP_eq_evalLFP S ρ (snocEnv env a) φ)
  | _, _, ρ, env, .all φ => by
      simp only [evalUnordLFP, UnordFPForm.toFPForm, evalLFP]
      exact congrArg finAll (funext fun a => evalUnordLFP_eq_evalLFP S ρ (snocEnv env a) φ)
  | _, _, ρ, env, .fp k body args => by
      simp only [evalUnordLFP, UnordFPForm.toFPForm, evalLFP]
      have hF : (fun R u => evalUnordLFP n (.cons R ρ) (appendEnv env u) body) =
          (fun R u => evalLFP S (.cons R ρ) (appendEnv env u) body.toFPForm) :=
        funext fun R => funext fun u => evalUnordLFP_eq_evalLFP S (.cons R ρ) (appendEnv env u) body
      rw [hF]

private theorem evalUnordLFP_body_mono {n k : Nat} {ar : List Nat} {m : Nat}
    (ρ : RelEnv n ar) (env : Fin m → Fin n) (body : UnordFPForm (k :: ar) (m + k))
    (hpos0 : PosIn (ar := k :: ar) ⟨0, Nat.zero_lt_succ _⟩ body.toFPForm = true)
    (hpos : IsPosUnordLFP body = true) :
    MonoOp (fun R u => evalUnordLFP n (.cons R ρ) (appendEnv env u) body) := by
  let S : WordStruct n := { bit := fun _ => false }
  have hF : (fun R u => evalUnordLFP n (.cons R ρ) (appendEnv env u) body) =
      (fun R u => evalLFP S (.cons R ρ) (appendEnv env u) body.toFPForm) :=
    funext fun R => funext fun u => evalUnordLFP_eq_evalLFP S (.cons R ρ) (appendEnv env u) body
  rw [hF]; exact evalLFP_body_mono S ρ env body.toFPForm hpos0 hpos

/-- Explicit bijection (`S_n` permutation) on `Fin n` witnessing automorphisms of pure finite sets. -/
structure FinPerm (n : Nat) where
  -- Forward bijection `Fin n → Fin n`.
  toFun : Fin n → Fin n
  -- Inverse bijection `Fin n → Fin n`.
  invFun : Fin n → Fin n
  -- Left inverse identity `invFun (toFun x) = x`.
  left_inv : ∀ x, invFun (toFun x) = x
  -- Right inverse identity `toFun (invFun x) = x`.
  right_inv : ∀ x, toFun (invFun x) = x

private theorem FinPerm.inj {n : Nat} (π : FinPerm n) {x y : Fin n} (h : π.toFun x = π.toFun y) :
    x = y := by have := congrArg π.invFun h; rwa [π.left_inv, π.left_inv] at this

private theorem swap_invol {n : Nat} (a b x : Fin n) :
    (let f := fun y => if y = a then b else if y = b then a else y; f (f x) = x) := by
  dsimp only
  by_cases h1 : x = a
  · subst h1; by_cases h2 : b = x <;> simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Transposition swapping two elements `a, b : Fin n`. -/
def FinPerm.swap {n : Nat} (a b : Fin n) : FinPerm n where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := swap_invol a b x
  right_inv x := swap_invol a b x

/-- Action of a `FinPerm n` on a `k`-ary relation `Rel n k` by pushing tuples forward along `π`. -/
def mapPermRel {n k : Nat} (π : FinPerm n) (R : Rel n k) : Rel n k :=
  fun u => R (fun i => π.invFun (u i))

/-- Action of a `FinPerm n` on a relation environment `RelEnv n ar`. -/
def mapPermRelEnv {n : Nat} (π : FinPerm n) : ∀ {ar : List Nat}, RelEnv n ar → RelEnv n ar
  | [], .nil => .nil
  | _ :: _, .cons R rest => .cons (mapPermRel π R) (mapPermRelEnv π rest)

private theorem get_mapPermRelEnv {n : Nat} (π : FinPerm n) :
    ∀ {ar : List Nat} (ρ : RelEnv n ar) (idx : Fin ar.length),
      (mapPermRelEnv π ρ).get idx = mapPermRel π (ρ.get idx)
  | [], .nil, idx => idx.elim0
  | _ :: _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, .cons _ rest, ⟨j + 1, hj⟩ => get_mapPermRelEnv π rest ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem snocEnv_mapPerm_fwd {n m : Nat} (π : FinPerm n) (env : Fin m → Fin n) (a : Fin n) :
    snocEnv (fun i => π.toFun (env i)) (π.toFun a) = fun i => π.toFun (snocEnv env a i) :=
  funext fun i => Fin.lastCases (by simp [snocEnv_last]) (fun j => by simp [snocEnv_castSucc]) i

private theorem snocEnv_mapPerm_inv {n m : Nat} (π : FinPerm n) (env : Fin m → Fin n) (a : Fin n) :
    snocEnv (fun i => π.toFun (env i)) a = fun i => π.toFun (snocEnv env (π.invFun a) i) :=
  funext fun i => Fin.lastCases (by simp [snocEnv_last, π.right_inv]) (fun j => by simp [snocEnv_castSucc]) i

/-- **`S_n`-Automorphism Invariance of Unordered `FO(LFP)`:** every permutation `π ∈ S_n` of the
domain `Fin n` preserves evaluation of every unordered `UnordFPForm`. -/
theorem evalUnordLFP_perm {n : Nat} (π : FinPerm n) :
    ∀ {ar : List Nat} {m : Nat} (ρ : RelEnv n ar) (env : Fin m → Fin n) (φ : UnordFPForm ar m),
      evalUnordLFP n (mapPermRelEnv π ρ) (fun i => π.toFun (env i)) φ = evalUnordLFP n ρ env φ
  | _, _, _, _, .tt => rfl
  | _, _, _, _, .ff => rfl
  | _, _, _, env, .eq x y =>
      Bool.eq_iff_iff.mpr (by simp only [evalUnordLFP, decide_eq_true_eq]; exact ⟨π.inj, congrArg π.toFun⟩)
  | _, _, ρ, env, .rel idx args => by
      simp only [evalUnordLFP, get_mapPermRelEnv, mapPermRel, π.left_inv]
  | _, _, ρ, env, .not φ => congrArg (!·) (evalUnordLFP_perm π ρ env φ)
  | _, _, ρ, env, .and φ ψ => by
      simp [evalUnordLFP, evalUnordLFP_perm π ρ env φ, evalUnordLFP_perm π ρ env ψ]
  | _, _, ρ, env, .or φ ψ => by
      simp [evalUnordLFP, evalUnordLFP_perm π ρ env φ, evalUnordLFP_perm π ρ env ψ]
  | _, _, ρ, env, .ex φ => by
      apply Bool.eq_iff_iff.mpr; simp only [evalUnordLFP, finAny_eq_true]
      exact ⟨fun ⟨a, ha⟩ => ⟨π.invFun a, by rwa [snocEnv_mapPerm_inv, evalUnordLFP_perm π] at ha⟩,
             fun ⟨a, ha⟩ => ⟨π.toFun a, by rw [snocEnv_mapPerm_fwd, evalUnordLFP_perm π]; exact ha⟩⟩
  | _, _, ρ, env, .all φ => by
      apply Bool.eq_iff_iff.mpr; simp only [evalUnordLFP, finAll_eq_true]
      exact ⟨fun hall a => by have ha := hall (π.toFun a); rwa [snocEnv_mapPerm_fwd, evalUnordLFP_perm π] at ha,
             fun hall a => by rw [snocEnv_mapPerm_inv, evalUnordLFP_perm π]; exact hall (π.invFun a)⟩
  | _, _, ρ, env, .fp k body args => by
      simp only [evalUnordLFP]
      let F : Rel n k → Rel n k := fun R u => evalUnordLFP n (.cons R ρ) (appendEnv env u) body
      let Fπ : Rel n k → Rel n k :=
        fun R u => evalUnordLFP n (.cons R (mapPermRelEnv π ρ)) (appendEnv (fun i => π.toFun (env i)) u) body
      have hStep : ∀ R, Fπ (mapPermRel π R) = mapPermRel π (F R) := fun R => funext fun u => by
        have happ : appendEnv (fun i => π.toFun (env i)) u =
            fun i => π.toFun (appendEnv env (fun j => π.invFun (u j)) i) := funext fun i =>
          Fin.addCases (fun j => by simp [appendEnv_castAdd])
            (fun j => by simp [appendEnv_natAdd, π.right_inv]) i
        show evalUnordLFP n (mapPermRelEnv π (.cons R ρ)) (appendEnv (fun i => π.toFun (env i)) u) body =
            evalUnordLFP n (.cons R ρ) (appendEnv env (fun j => π.invFun (u j))) body
        rw [happ, evalUnordLFP_perm π]
      have hIter : ∀ t, iterOp Fπ t = mapPermRel π (iterOp F t) := fun t => by
        induction t with
        | zero => rfl
        | succ t ih => show Fπ (iterOp Fπ t) = mapPermRel π (F (iterOp F t)); rw [ih, hStep]
      show iterOp Fπ (n ^ k) (fun i => π.toFun (env (args i))) = iterOp F (n ^ k) (fun i => env (args i))
      rw [hIter]; simp [mapPermRel, π.left_inv]

/-- Equality-type agreement between two `m`-tuples over possibly distinct finite domains `Fin n₁`
and `Fin n₂`. -/
def SameEqPat {n₁ n₂ m : Nat} (u : Fin m → Fin n₁) (v : Fin m → Fin n₂) : Prop :=
  ∀ i j : Fin m, u i = u j ↔ v i = v j

/-- Variable-binding depth of an unordered `UnordFPForm`, bounding the number of simultaneously
active variables needed for equality-type invariance across cardinalities. -/
def unordVarDepth : ∀ {ar : List Nat} {m : Nat}, UnordFPForm ar m → Nat
  | _, _, .tt => 0
  | _, _, .ff => 0
  | _, _, .eq _ _ => 0
  | _, _, .rel _ _ => 0
  | _, _, .not φ => unordVarDepth φ
  | _, _, .and φ ψ => max (unordVarDepth φ) (unordVarDepth ψ)
  | _, _, .or φ ψ => max (unordVarDepth φ) (unordVarDepth ψ)
  | _, _, .ex φ => unordVarDepth φ + 1
  | _, _, .all φ => unordVarDepth φ + 1
  | _, _, .fp k body _ => unordVarDepth body + k

private def RelEnvSameEqPat {n₁ n₂ m : Nat} (u : Fin m → Fin n₁) (v : Fin m → Fin n₂) :
    ∀ {ar : List Nat}, RelEnv n₁ ar → RelEnv n₂ ar → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons R₁ r₁, .cons R₂ r₂ =>
      (∀ x y, SameEqPat (appendEnv u x) (appendEnv v y) → R₁ x = R₂ y) ∧
      RelEnvSameEqPat u v r₁ r₂

private theorem RelEnvSameEqPat_get {n₁ n₂ m : Nat} {u : Fin m → Fin n₁} {v : Fin m → Fin n₂} :
    ∀ {ar : List Nat} {ρ₁ : RelEnv n₁ ar} {ρ₂ : RelEnv n₂ ar},
      RelEnvSameEqPat u v ρ₁ ρ₂ →
      ∀ (idx : Fin ar.length) (x : Tuple n₁ ar[idx.val]) (y : Tuple n₂ ar[idx.val]),
        SameEqPat (appendEnv u x) (appendEnv v y) → ρ₁.get idx x = ρ₂.get idx y
  | [], .nil, .nil, _, idx, _, _, _ => idx.elim0
  | _ :: _, .cons _ _, .cons _ _, h, ⟨0, _⟩, x, y, hpat => h.1 x y hpat
  | _ :: _, .cons _ _, .cons _ _, h, ⟨j + 1, hj⟩, x, y, hpat =>
      RelEnvSameEqPat_get h.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x y hpat

private theorem sameEqPat_snoc_drop {n₁ n₂ m k : Nat} {u : Fin m → Fin n₁} {v : Fin m → Fin n₂}
    {a : Fin n₁} {b : Fin n₂} {x : Tuple n₁ k} {y : Tuple n₂ k}
    (h : SameEqPat (appendEnv (snocEnv u a) x) (appendEnv (snocEnv v b) y)) :
    SameEqPat (appendEnv u x) (appendEnv v y) := by
  intro i j
  let lift : Fin (m + k) → Fin (m + 1 + k) :=
    Fin.addCases (fun p => Fin.castAdd k p.castSucc) (fun q => Fin.natAdd (m + 1) q)
  have h1 : ∀ p, appendEnv (snocEnv u a) x (lift p) = appendEnv u x p := fun p => by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) p
    · simp [lift, appendEnv_castAdd, snocEnv_castSucc]
    · simp [lift, appendEnv_natAdd]
  have h2 : ∀ p, appendEnv (snocEnv v b) y (lift p) = appendEnv v y p := fun p => by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) p
    · simp [lift, appendEnv_castAdd, snocEnv_castSucc]
    · simp [lift, appendEnv_natAdd]
  simpa [h1, h2] using h (lift i) (lift j)

private theorem sameEqPat_append_drop {n₁ n₂ m k₁ k₂ : Nat} {u : Fin m → Fin n₁} {v : Fin m → Fin n₂}
    {x₁ : Tuple n₁ k₁} {y₁ : Tuple n₂ k₁} {x₂ : Tuple n₁ k₂} {y₂ : Tuple n₂ k₂}
    (h : SameEqPat (appendEnv (appendEnv u x₁) x₂) (appendEnv (appendEnv v y₁) y₂)) :
    SameEqPat (appendEnv u x₂) (appendEnv v y₂) := by
  intro i j
  let lift : Fin (m + k₂) → Fin (m + k₁ + k₂) :=
    Fin.addCases (fun p => Fin.castAdd k₂ (Fin.castAdd k₁ p)) (fun q => Fin.natAdd (m + k₁) q)
  have h1 : ∀ p, appendEnv (appendEnv u x₁) x₂ (lift p) = appendEnv u x₂ p := fun p => by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) p
    · simp [lift, appendEnv_castAdd]
    · simp [lift, appendEnv_natAdd]
  have h2 : ∀ p, appendEnv (appendEnv v y₁) y₂ (lift p) = appendEnv v y₂ p := fun p => by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) p
    · simp [lift, appendEnv_castAdd]
    · simp [lift, appendEnv_natAdd]
  simpa [h1, h2] using h (lift i) (lift j)

private theorem RelEnvSameEqPat_snoc {n₁ n₂ m : Nat} {u : Fin m → Fin n₁} {v : Fin m → Fin n₂}
    {a : Fin n₁} {b : Fin n₂} :
    ∀ {ar : List Nat} {ρ₁ : RelEnv n₁ ar} {ρ₂ : RelEnv n₂ ar},
      RelEnvSameEqPat u v ρ₁ ρ₂ → RelEnvSameEqPat (snocEnv u a) (snocEnv v b) ρ₁ ρ₂
  | [], .nil, .nil, _ => trivial
  | _ :: _, .cons _ _, .cons _ _, h =>
      ⟨fun _ _ hpat => h.1 _ _ (sameEqPat_snoc_drop hpat), RelEnvSameEqPat_snoc h.2⟩

private theorem RelEnvSameEqPat_append {n₁ n₂ m k : Nat} {u : Fin m → Fin n₁} {v : Fin m → Fin n₂}
    {x : Tuple n₁ k} {y : Tuple n₂ k} :
    ∀ {ar : List Nat} {ρ₁ : RelEnv n₁ ar} {ρ₂ : RelEnv n₂ ar},
      RelEnvSameEqPat u v ρ₁ ρ₂ → RelEnvSameEqPat (appendEnv u x) (appendEnv v y) ρ₁ ρ₂
  | [], .nil, .nil, _ => trivial
  | _ :: _, .cons _ _, .cons _ _, h =>
      ⟨fun _ _ hpat => h.1 _ _ (sameEqPat_append_drop hpat), RelEnvSameEqPat_append h.2⟩

private theorem sameEqPat_reindex {n₁ n₂ m k : Nat} {u : Fin m → Fin n₁} {v : Fin m → Fin n₂}
    (h : SameEqPat u v) (args : Fin k → Fin m) :
    SameEqPat (appendEnv u (fun i => u (args i))) (appendEnv v (fun i => v (args i))) := by
  intro i j
  let g : Fin (m + k) → Fin m := Fin.addCases id args
  have h1 : ∀ p, appendEnv u (fun r => u (args r)) p = u (g p) := fun p => by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) p
    · simp [g, appendEnv_castAdd]
    · simp [g, appendEnv_natAdd]
  have h2 : ∀ p, appendEnv v (fun r => v (args r)) p = v (g p) := fun p => by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) p
    · simp [g, appendEnv_castAdd]
    · simp [g, appendEnv_natAdd]
  simpa [h1, h2] using h (g i) (g j)

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hnd' := List.nodup_cons.mp hnd
      have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun heq => by subst heq; exact hnd'.1 hx)).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have hih := nodup_subset_length_le t (l₂.erase a) hnd'.2 hsub'
      have her : (l₂.erase a).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]; omega

private theorem exists_fresh_fin {m n : Nat} (hmn : m < n) (v : Fin m → Fin n) :
    ∃ b : Fin n, ∀ i : Fin m, v i ≠ b := by
  apply Classical.byContradiction; intro hnone
  have hsub : ∀ b ∈ List.finRange n, b ∈ (List.finRange m).map v := fun b _ => by
    have hex : ∃ i : Fin m, v i = b := Classical.byContradiction fun hno =>
      hnone ⟨b, fun i hi => hno ⟨i, hi⟩⟩
    obtain ⟨i, rfl⟩ := hex
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hle := nodup_subset_length_le (List.finRange n) ((List.finRange m).map v)
    (List.nodup_finRange n) hsub
  simp only [List.length_finRange, List.length_map] at hle
  omega

private theorem sameEqPat_extend {n₁ n₂ m : Nat} (hm : m < n₂)
    {u : Fin m → Fin n₁} {v : Fin m → Fin n₂} (huv : SameEqPat u v) (a : Fin n₁) :
    ∃ b : Fin n₂, SameEqPat (snocEnv u a) (snocEnv v b) := by
  by_cases hex : ∃ i : Fin m, u i = a
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨v i₀, fun p q => ?_⟩
    refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
    · simp [snocEnv_last]
    · simp only [snocEnv_last, snocEnv_castSucc, ← hi₀]; exact huv i₀ q'
    · simp only [snocEnv_last, snocEnv_castSucc, ← hi₀]; exact huv p' i₀
    · simp only [snocEnv_castSucc]; exact huv p' q'
  · obtain ⟨b, hb⟩ := exists_fresh_fin hm v
    refine ⟨b, fun p q => ?_⟩
    refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
    · simp [snocEnv_last]
    · simp only [snocEnv_last, snocEnv_castSucc]
      exact ⟨fun h => absurd h.symm (fun h' => hex ⟨q', h'⟩), fun h => absurd h.symm (hb q')⟩
    · simp only [snocEnv_last, snocEnv_castSucc]
      exact ⟨fun h => absurd h (fun h' => hex ⟨p', h'⟩), fun h => absurd h (hb p')⟩
    · simp only [snocEnv_castSucc]; exact huv p' q'

/-- **Uniform Equality-Type Invariance of Positive Unordered `FO(LFP)`:** whenever two pure finite
sets `Fin n₁`, `Fin n₂` both have size at least `m + unordVarDepth φ`, any positive unordered
`FO(LFP)` formula `φ` agrees on all pairs of tuples and relation environments sharing the same
equality pattern. -/
theorem evalUnordLFP_eqPat_inv :
    ∀ {ar : List Nat} {m : Nat} (φ : UnordFPForm ar m),
      IsPosUnordLFP φ = true →
      ∀ {n₁ n₂ : Nat}, m + unordVarDepth φ ≤ n₁ → m + unordVarDepth φ ≤ n₂ →
        ∀ {ρ₁ : RelEnv n₁ ar} {ρ₂ : RelEnv n₂ ar} {u : Fin m → Fin n₁} {v : Fin m → Fin n₂},
          SameEqPat u v → RelEnvSameEqPat u v ρ₁ ρ₂ →
          evalUnordLFP n₁ ρ₁ u φ = evalUnordLFP n₂ ρ₂ v φ
  | _, _, .tt, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .ff, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .eq x y, _, _, _, _, _, _, _, _, _, huv, _ =>
      Bool.eq_iff_iff.mpr (by simp only [evalUnordLFP, decide_eq_true_eq]; exact huv x y)
  | _, _, .rel idx args, _, _, _, _, _, _, _, _, _, huv, hρ =>
      RelEnvSameEqPat_get hρ idx _ _ (sameEqPat_reindex huv args)
  | _, _, .not φ, hpos, _, _, hn₁, hn₂, _, _, _, _, huv, hρ =>
      congrArg (!·) (evalUnordLFP_eqPat_inv φ hpos hn₁ hn₂ huv hρ)
  | _, _, .and φ ψ, hpos, _, _, hn₁, hn₂, _, _, _, _, huv, hρ => by
      simp only [IsPosUnordLFP, UnordFPForm.toFPForm, IsPosLFP, Bool.and_eq_true] at hpos
      simp only [unordVarDepth] at hn₁ hn₂
      rw [evalUnordLFP, evalUnordLFP,
        evalUnordLFP_eqPat_inv φ hpos.1 (by omega) (by omega) huv hρ,
        evalUnordLFP_eqPat_inv ψ hpos.2 (by omega) (by omega) huv hρ]
  | _, _, .or φ ψ, hpos, _, _, hn₁, hn₂, _, _, _, _, huv, hρ => by
      simp only [IsPosUnordLFP, UnordFPForm.toFPForm, IsPosLFP, Bool.and_eq_true] at hpos
      simp only [unordVarDepth] at hn₁ hn₂
      rw [evalUnordLFP, evalUnordLFP,
        evalUnordLFP_eqPat_inv φ hpos.1 (by omega) (by omega) huv hρ,
        evalUnordLFP_eqPat_inv ψ hpos.2 (by omega) (by omega) huv hρ]
  | _, _, .ex φ, hpos, _, _, hn₁, hn₂, _, _, u, v, huv, hρ => by
      simp only [unordVarDepth] at hn₁ hn₂
      apply Bool.eq_iff_iff.mpr
      simp only [evalUnordLFP, finAny_eq_true]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨b, hab⟩ := sameEqPat_extend (by omega) huv a
        refine ⟨b, ?_⟩
        rw [← evalUnordLFP_eqPat_inv φ hpos (by omega) (by omega) hab (RelEnvSameEqPat_snoc hρ)]
        exact ha
      · rintro ⟨b, hb⟩
        have hvu : SameEqPat v u := fun i j => (huv i j).symm
        obtain ⟨a, hba⟩ := sameEqPat_extend (by omega) hvu b
        have hab : SameEqPat (snocEnv u a) (snocEnv v b) := fun i j => (hba i j).symm
        refine ⟨a, ?_⟩
        rw [evalUnordLFP_eqPat_inv φ hpos (by omega) (by omega) hab (RelEnvSameEqPat_snoc hρ)]
        exact hb
  | _, _, .all φ, hpos, _, _, hn₁, hn₂, _, _, u, v, huv, hρ => by
      simp only [unordVarDepth] at hn₁ hn₂
      apply Bool.eq_iff_iff.mpr
      simp only [evalUnordLFP, finAll_eq_true]
      constructor
      · intro hall b
        have hvu : SameEqPat v u := fun i j => (huv i j).symm
        obtain ⟨a, hba⟩ := sameEqPat_extend (by omega) hvu b
        have hab : SameEqPat (snocEnv u a) (snocEnv v b) := fun i j => (hba i j).symm
        rw [← evalUnordLFP_eqPat_inv φ hpos (by omega) (by omega) hab (RelEnvSameEqPat_snoc hρ)]
        exact hall a
      · intro hall a
        obtain ⟨b, hab⟩ := sameEqPat_extend (by omega) huv a
        rw [evalUnordLFP_eqPat_inv φ hpos (by omega) (by omega) hab (RelEnvSameEqPat_snoc hρ)]
        exact hall b
  | _, _, .fp k body args, hpos, n₁, n₂, hn₁, hn₂, ρ₁, ρ₂, u, v, huv, hρ => by
      simp only [IsPosUnordLFP, UnordFPForm.toFPForm, IsPosLFP, Bool.and_eq_true] at hpos
      simp only [unordVarDepth] at hn₁ hn₂
      let F₁ : Rel n₁ k → Rel n₁ k := fun R x => evalUnordLFP n₁ (.cons R ρ₁) (appendEnv u x) body
      let F₂ : Rel n₂ k → Rel n₂ k := fun R y => evalUnordLFP n₂ (.cons R ρ₂) (appendEnv v y) body
      have hMono₁ : MonoOp F₁ := evalUnordLFP_body_mono ρ₁ u body hpos.1 hpos.2
      have hMono₂ : MonoOp F₂ := evalUnordLFP_body_mono ρ₂ v body hpos.1 hpos.2
      have hStage : ∀ t (x : Tuple n₁ k) (y : Tuple n₂ k),
          SameEqPat (appendEnv u x) (appendEnv v y) → iterOp F₁ t x = iterOp F₂ t y := by
        intro t
        induction t with
        | zero => intro _ _ _; rfl
        | succ t ih =>
          intro x y hxy
          have hρ' : RelEnvSameEqPat (appendEnv u x) (appendEnv v y)
              (.cons (iterOp F₁ t) ρ₁) (.cons (iterOp F₂ t) ρ₂) :=
            ⟨fun x' y' hpat => ih x' y' (sameEqPat_append_drop hpat), RelEnvSameEqPat_append hρ⟩
          exact evalUnordLFP_eqPat_inv body hpos.2 (by omega) (by omega) hxy hρ'
      let T := max (n₁ ^ k) (n₂ ^ k)
      have hEq₁ : iterOp F₁ T = lfpFixpoint F₁ := iterOp_eq_lfp_of_ge hMono₁ (Nat.le_max_left _ _)
      have hEq₂ : iterOp F₂ T = lfpFixpoint F₂ := iterOp_eq_lfp_of_ge hMono₂ (Nat.le_max_right _ _)
      show lfpFixpoint F₁ (fun i => u (args i)) = lfpFixpoint F₂ (fun i => v (args i))
      rw [← hEq₁, ← hEq₂]
      exact hStage T _ _ (sameEqPat_reindex huv args)

/-- **Order Necessity (`EVEN ∉` Unordered `FO(LFP)`, Immerman 1987 / Chandra–Harel 1982):** no
positive unordered `FO(LFP)` sentence over pure finite sets can decide cardinality parity
`n % 2 = 0`, establishing that the built-in linear order `<` in `P = FO(LFP)` is strictly
necessary. -/
theorem imm87_even_not_in_unord_folfp :
    ¬ ∃ φ : UnordFPForm [] 0, IsPosUnordLFP φ = true ∧
        ∀ n : Nat, evalUnordLFP n .nil Fin.elim0 φ = decide (n % 2 = 0) := by
  rintro ⟨φ, hpos, hdec⟩
  let N := unordVarDepth φ
  let n₁ := 2 * N
  let n₂ := 2 * N + 1
  have heq : evalUnordLFP n₁ .nil Fin.elim0 φ = evalUnordLFP n₂ .nil Fin.elim0 φ :=
    evalUnordLFP_eqPat_inv φ hpos (by omega) (by omega) (fun i => i.elim0) trivial
  rw [hdec n₁, hdec n₂] at heq
  have h1 : decide (n₁ % 2 = 0) = true := by simp [n₁]
  have h2 : decide (n₂ % 2 = 0) = false := by simp [n₂]
  rw [h1, h2] at heq
  cases heq

private def evenStepFO : FOForm (3 + 1 + 1) :=
  .ex (.and (foIsSucc ⟨3, by decide⟩ ⟨5, by decide⟩) (foIsSucc ⟨5, by decide⟩ ⟨4, by decide⟩))

/-- Explicit ordered `FO(DTC)` sentence deciding binary-word length parity `EVEN` via deterministic
`+2` successor steps from `min` to `max - 1`. -/
def evenFODTC : FODTCForm 0 :=
  .or (.all .ff)
    (.ex (.ex (.ex
      (.and (foToDTC (foIsMin ⟨0, by decide⟩))
        (.and (foToDTC (foIsMax ⟨1, by decide⟩))
          (.and (foToDTC (foIsSucc ⟨2, by decide⟩ ⟨1, by decide⟩))
            (.dtc 1 (foToDTC evenStepFO) (fun _ => ⟨0, by decide⟩) (fun _ => ⟨2, by decide⟩))))))))

private theorem reach_step2_iff {n : Nat} {a b : Fin n} :
    Reach (fun x y : Tuple n 1 => (x 0).val + 2 = (y 0).val) (fun _ => a) (fun _ => b) ↔
      a.val ≤ b.val ∧ (b.val - a.val) % 2 = 0 := by
  constructor
  · intro hr
    generalize hs : (fun _ : Fin 1 => a) = s at hr
    generalize ht : (fun _ : Fin 1 => b) = t at hr
    induction hr generalizing a b with
    | refl _ =>
      have : a = b := congrFun (hs.trans ht.symm) 0
      subst this; exact ⟨Nat.le_refl _, by simp⟩
    | @step x y z hxy _ ih =>
      have hx : x 0 = a := congrFun hs.symm 0
      have hy : y = fun _ => y 0 := funext fun i => by
        have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
      obtain ⟨hle, hmod⟩ := ih hy.symm ht
      rw [hx] at hxy
      exact ⟨by omega, by omega⟩
  · rintro ⟨hle, hmod⟩
    obtain ⟨k, hk⟩ : ∃ k, b.val = a.val + 2 * k := ⟨(b.val - a.val) / 2, by omega⟩
    induction k generalizing a with
    | zero => have : a = b := Fin.ext (by omega); subst this; exact Reach.refl _
    | succ k ih =>
      let mid : Fin n := ⟨a.val + 2, by have := b.isLt; omega⟩
      exact Reach.step (by dsimp [mid]) (ih (a := mid) (by dsimp [mid]; omega) (by dsimp [mid]; omega)
        (by dsimp [mid]; omega))

/-- **Ordered Sharpness Contrast (`EVEN ∈ FO(DTC)`):** with the built-in linear order `<`, parity
`w.length % 2 = 0` is already definable in the weakest logic `FO(DTC)` (hence in `L ⊆ NL ⊆ P`). -/
theorem imm87_even_in_ordered_fodtc :
    InFODTC (fun w : List Bool => decide (w.length % 2 = 0)) := by
  refine ⟨evenFODTC, fun w => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [evenFODTC, evalFODTC, Bool.or_eq_true, finAll_eq_true, finAny_eq_true,
    Bool.and_eq_true, foToDTC, evalFODTC_foToFODTC, evalFO_foIsMin, evalFO_foIsMax, evalFO_foIsSucc,
    dtcReach_eq_true, decide_eq_true_eq]
  cases w with
  | nil => exact ⟨fun _ => rfl, fun _ => Or.inl fun a => a.elim0⟩
  | cons b bs =>
    have hNoEmpty : ¬(∀ a : Fin (bs.length + 1), false = true) :=
      fun h => Bool.noConfusion (h ⟨0, Nat.zero_lt_succ bs.length⟩)
    simp only [List.length_cons]
    simp only [hNoEmpty, false_or]
    have hEdge : ∀ (e : Fin (0 + 1 + 1 + 1) → Fin (b :: bs).length) (u v : Tuple (b :: bs).length 1),
        (evalFO (WordStruct.ofList (b :: bs)) (appendEnv (appendEnv e u) v) evenStepFO = true) ↔
          (u 0).val + 2 = (v 0).val := fun e u v => by
      simp only [evenStepFO, evalFO, finAny_eq_true, Bool.and_eq_true, evalFO_foIsSucc]
      have h3 : ∀ z, snocEnv (appendEnv (appendEnv e u) v) z ⟨3, by decide⟩ = u 0 := fun _ => rfl
      have h4 : ∀ z, snocEnv (appendEnv (appendEnv e u) v) z ⟨4, by decide⟩ = v 0 := fun _ => rfl
      have h5 : ∀ z, snocEnv (appendEnv (appendEnv e u) v) z ⟨5, by decide⟩ = z := fun _ => rfl
      simp only [h3, h4, h5]
      exact ⟨fun ⟨_, h1, h2⟩ => by omega,
             fun h => ⟨⟨(u 0).val + 1, by have := (v 0).isLt; omega⟩, rfl, by dsimp; omega⟩⟩
    have hDetEq : ∀ (e : Fin (0 + 1 + 1 + 1) → Fin (b :: bs).length),
        (fun x y : Tuple (b :: bs).length 1 =>
          detEdge (fun x' y' =>
            evalFO (WordStruct.ofList (b :: bs)) (appendEnv (appendEnv e x') y') evenStepFO) x y = true) =
        (fun x y : Tuple (b :: bs).length 1 => (x 0).val + 2 = (y 0).val) := fun e =>
      funext fun u => funext fun v => propext <| by
        rw [detEdge_eq_true, hEdge]
        refine ⟨And.left, fun huv => ⟨huv, fun v' hv' => funext fun i => ?_⟩⟩
        rw [hEdge] at hv'
        have hi : i = 0 := Fin.ext (by omega); subst hi; exact Fin.ext (by omega)
    constructor
    · rintro ⟨x0, x1, x2, h0, h1, h2, hreach⟩
      erw [hDetEq (snocEnv (snocEnv (snocEnv Fin.elim0 x0) x1) x2)] at hreach
      have hx0 : snocEnv (snocEnv (snocEnv Fin.elim0 x0) x1) x2 ⟨0, by decide⟩ = x0 := rfl
      have hx1 : snocEnv (snocEnv (snocEnv Fin.elim0 x0) x1) x2 ⟨1, by decide⟩ = x1 := rfl
      have hx2 : snocEnv (snocEnv (snocEnv Fin.elim0 x0) x1) x2 ⟨2, by decide⟩ = x2 := rfl
      rw [hx0] at h0 hreach; rw [hx1] at h1 h2; rw [hx2] at h2 hreach
      obtain ⟨_, hmod⟩ := reach_step2_iff.mp hreach; omega
    · intro hmod
      have hm1 : 0 < bs.length := by omega
      let x0 : Fin (b :: bs).length := ⟨0, Nat.zero_lt_succ bs.length⟩
      let x1 : Fin (b :: bs).length := ⟨bs.length, Nat.lt_succ_self bs.length⟩
      let x2 : Fin (b :: bs).length := ⟨bs.length - 1, by simp; omega⟩
      refine ⟨x0, x1, x2, rfl, rfl, by show x2.val + 1 = x1.val; dsimp [x1, x2]; omega, ?_⟩
      erw [hDetEq (snocEnv (snocEnv (snocEnv Fin.elim0 x0) x1) x2)]
      exact (reach_step2_iff (a := x0) (b := x2)).mpr ⟨Nat.zero_le _, by dsimp [x0, x2]; omega⟩

/-! ### Executable Concrete Witnesses (`decide`-Checked) -/

/-- **Witness 1 (`DTC` vs `TC` branching separation on `Fin 4`):** at a branching vertex `0 → {1, 2}`
with `1 → 3`, non-deterministic `tcReach` reaches `3` from `0`, while deterministic `dtcReach`
refuses to leave the non-deterministic branch. -/
theorem imm87_witness_dtc_vs_tc_branching :
    let E : Tuple 4 1 → Tuple 4 1 → Bool := fun u v =>
      ((u 0).val == 0 && ((v 0).val == 1 || (v 0).val == 2)) ||
      ((u 0).val == 1 && (v 0).val == 3)
    tcReach E (fun _ => ⟨0, by decide⟩) (fun _ => ⟨3, by decide⟩) = true ∧
    dtcReach E (fun _ => ⟨0, by decide⟩) (fun _ => ⟨3, by decide⟩) = false := by
  decide

/-- **Witness 2 (`LFP` monotone stage convergence on `Fin 4`):** a monotone unary operator propagates
along `0 → 1 → 2 → 3` stage by stage and stabilizes at `lfpFixpoint F` within `4` steps. -/
theorem imm87_witness_lfp_stage_convergence :
    let F : Rel 4 1 → Rel 4 1 := fun R u =>
      ((u 0).val == 0) ||
      (if h : 0 < (u 0).val then R (fun _ => ⟨(u 0).val - 1, by omega⟩) else false)
    iterOp F 1 (fun _ => ⟨0, by decide⟩) = true ∧
    iterOp F 1 (fun _ => ⟨1, by decide⟩) = false ∧
    iterOp F 2 (fun _ => ⟨1, by decide⟩) = true ∧
    lfpFixpoint F (fun _ => ⟨3, by decide⟩) = true ∧
    F (lfpFixpoint F) (fun _ => ⟨3, by decide⟩) = true := by
  decide

/-- **Witness 3 (`PFP` non-monotone oscillation vs halting convergence on `Fin 2`):** a toggling
operator never stabilizes so `pfpFixpoint` returns the empty relation, whereas a non-monotone
halting operator stabilizes to `{0}` at stage 2. -/
theorem imm87_witness_pfp_oscillation_vs_halting :
    let F_osc : Rel 2 1 → Rel 2 1 := fun R u => !R u
    let F_halt : Rel 2 1 → Rel 2 1 := fun R u =>
      if R (fun _ => ⟨0, by decide⟩) then ((u 0).val == 0) else true
    pfpFixpoint F_osc (fun _ => ⟨0, by decide⟩) = false ∧
    pfpFixpoint F_halt (fun _ => ⟨0, by decide⟩) = true ∧
    pfpFixpoint F_halt (fun _ => ⟨1, by decide⟩) = false := by
  decide

/-- **Witness 4 (`S_3`-automorphism invariance of unordered `FO` on `Fin 3`):** swapping `0 ↔ 1`
leaves the unordered formula `∃ x, x ≠ y` invariant on `Fin 3`. -/
theorem imm87_witness_unord_s3_invariance :
    let φ : UnordFPForm [] 1 := .ex (.not (.eq ⟨0, by decide⟩ ⟨1, by decide⟩))
    let π := FinPerm.swap (⟨0, by decide⟩ : Fin 3) ⟨1, by decide⟩
    let env : Fin 1 → Fin 3 := fun _ => ⟨0, by decide⟩
    evalUnordLFP 3 .nil (fun i => π.toFun (env i)) φ = evalUnordLFP 3 .nil env φ ∧
    evalUnordLFP 3 .nil env φ = true := by
  decide

/-- **Witness 5 (Ordered `EVEN ∈ FO(DTC)` on concrete words of lengths `0, 1, 2, 3`):** `evenFODTC`
accepts `[]` and `[false, true]` while rejecting `[false]` and `[false, true, false]`. -/
theorem imm87_witness_ordered_even_fodtc :
    evalFODTC (WordStruct.ofList []) Fin.elim0 evenFODTC = true ∧
    evalFODTC (WordStruct.ofList [false]) Fin.elim0 evenFODTC = false ∧
    evalFODTC (WordStruct.ofList [false, true]) Fin.elim0 evenFODTC = true ∧
    evalFODTC (WordStruct.ofList [false, true, false]) Fin.elim0 evenFODTC = false := by
  decide

end PNP.Imm87OrderNecessitySharpnessAndWitnessTheorem
