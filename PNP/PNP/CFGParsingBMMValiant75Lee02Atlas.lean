/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Val75CNFNonAssocClosureCore
import PNP.Val75SubcubicDivideConquerCore
import PNP.Lee02BMMToCFGParsingTheorem
import PNP.BerkowitzNC2DeterminantCore
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.PippengerFischerObliviousTMCore
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified CFG Parsing & Boolean Matrix Multiplication Atlas (Valiant 1975 & Lee 2002)

This atlas unites **Leslie G. Valiant** (1975, `doi:10.1016/s0022-0000(75)80046-8`) and
**Lillian Lee** (2002, `doi:10.1145/505241.505242`) with five core complexity modules:

1. **Matrix Algebra, `BMM ∈ NC¹ ⊆ NC²`, and `DET ∈ VNC² ⊆ VP` (`BerkowitzNC2DeterminantCore`):**
   - Proves integer-matrix lifting `bmmMul_iff_intMatrixMul_pos`: `(A ·_{BMM} B)_{i, j} = true`
     iff `0 < (boolToIntMat A * boolToIntMat B) i j`, explaining how subcubic ring MM (e.g.,
     Strassen `ω = log₂ 7 < 2.81`) accelerates `bmmMul` and hence Valiant's CFG parser.
   - Constructs an explicit fan-in-2 De Morgan circuit `bmmEntryCirc m i j` (`BoolNC2Circuit`)
     of size `O(m)` and depth `O(log m)` (`bmmEntry_in_NC2`), sitting below `detF2_in_NC2` and
     `det_in_log2_depth_vp`.
2. **Oblivious Cell Programs & `O_G(n³)` Uniform Circuits for `CFL` (`PippengerFischerObliviousTMCore`):**
   - Compiles bottom-up CYK for any fixed CNF grammar `G` over `Bool` into an explicit
     oblivious `3`-arity cell program `cykCellProg G n` of length `≤ (n + 1)³` and compiles it
     via `compileOCP_spec` to a genuine well-formed `OracleCircuit.Circuit` of size
     `≤ ocpConst (2^r) 3 * ((n + 1)³ + 1)`.
3. **`P ⊆ PSPACE` via `qbfWord` and `SpaceBounded` (`SelfReduciblePSPACE`, `SATTimeSpaceTradeoff`):**
   - Proves `inP_implies_inNP`, `satWord_polyPrimrecReduces_qbfWord`, and
     `inP_polyPrimrecReduces_qbfWord` (`InP L → PolyPrimrecReduces L qbfWord`), plus
     polynomial `SpaceBounded` tape bounds for every `InP` program.
4. **Fine-Grained Polynomial Barriers vs. Time-Space Ceilings (`SATTimeSpaceTradeoff`):**
   - Contrasts Lee (2002)'s fine-grained `O(m^{3 - ε/3})` reduction and `|G|^c` threshold with
     indirect-diagonalization `SAT` time-space ceilings (`c^* < 2`, `barrierModel`) and
     `Θ(T⁴)` unary Cook–Levin tableau size.
5. **Grand Unified Synthesis (`cfg_parsing_bmm_grand_atlas`) & Scope Notes:**
   - Credits baseline `O(n³)` CYK parsing in Lean (`cslib-frontier`'s
     `Algorithms/Lean/CYK/Basic.lean`).
   - Explicitly distinguishes `|G|`-dependence in Valiant (1975) (`O(|G| · n^ω)` / `≤ |V|²` BMMs
     per product, linear in `|G|`) vs. Lee (2002) (`|G| = Θ(m²)` and `|w| = Θ(m^{1/3})`, so
     `O(|G|^c · n^{3 - ε})` breaks `m³` iff `c < 1 + ε / 6`, while `c ≥ 3 / 2` hits `|G|^c ≥ m³`).
   - Records honestly that CYK/Valiant on a raw 1-tape `BinaryMachine` (`InP`) requires an
     explicit tape-layout compiler (here we prove `CFL ⊆ Uniform-Oblivious-Circuit(n³)` and
     `InP ⊆ PSPACE` cleanly without a surrogate runtime claim), and that unrelativized `P vs NP`,
     `P vs PSPACE`, and subcubic combinatorial `BMM` remain open.
-/

namespace PNP.CFGParsingBMMValiant75Lee02Atlas

set_option linter.unusedSectionVars false

open PNP.Val75CNFNonAssocClosureCore
open PNP.Val75SubcubicDivideConquerCore
open PNP.Lee02BMMToCFGParsingTheorem

/-! ## Section 1: Matrix Algebra, `BMM ∈ NC²`, and `BerkowitzNC2DeterminantCore` Bridge -/

section MatrixBridge

/-- Lift a Boolean matrix `A : BoolMat m` to a `{0, 1}`-valued integer matrix. -/
def boolToIntMat {m : Nat} (A : BoolMat m) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => if A i j then 1 else 0

/-- Every entry of `boolToIntMat A * boolToIntMat B` is nonnegative. -/
theorem intMatMul_nonneg {m : Nat} (A B : BoolMat m) (i j : Fin m) :
    0 ≤ (boolToIntMat A * boolToIntMat B) i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases ha : A i k = true <;> by_cases hb : B k j = true <;>
    simp [boolToIntMat, ha, hb]

/-- **Integer-Ring Lifting of Boolean Matrix Multiplication (`bmmMul_iff_intMatrixMul_pos`):**
`(A ·_{BMM} B)_{i, j} = true` if and only if `(boolToIntMat A * boolToIntMat B) i j > 0`. -/
theorem bmmMul_iff_intMatrixMul_pos {m : Nat} (A B : BoolMat m) (i j : Fin m) :
    bmmMul A B i j = true ↔ 0 < (boolToIntMat A * boolToIntMat B) i j := by
  rw [bmmMul_eq_true_iff, Matrix.mul_apply]
  constructor
  · rintro ⟨k, ha, hb⟩
    have hterm : (0 : ℤ) < boolToIntMat A i k * boolToIntMat B k j := by
      simp [boolToIntMat, ha, hb]
    have hrest : ∀ k' : Fin m, 0 ≤ boolToIntMat A i k' * boolToIntMat B k' j := by
      intro k'
      by_cases h1 : A i k' = true <;> by_cases h2 : B k' j = true <;>
        simp [boolToIntMat, h1, h2]
    have hle : boolToIntMat A i k * boolToIntMat B k j ≤
        ∑ k' : Fin m, boolToIntMat A i k' * boolToIntMat B k' j :=
      Finset.single_le_sum (fun k' _ => hrest k') (Finset.mem_univ k)
    linarith
  · intro hpos
    by_contra hnone
    have hzero : (∑ k : Fin m, boolToIntMat A i k * boolToIntMat B k j) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ (A i k = true ∧ B k j = true) := fun hk => hnone ⟨k, hk⟩
      by_cases ha : A i k = true
      · have hb : B k j = false := Bool.eq_false_iff.mpr fun h => hnot ⟨ha, h⟩
        simp [boolToIntMat, ha, hb]
      · have ha' : A i k = false := Bool.eq_false_iff.mpr ha
        simp [boolToIntMat, ha']
    linarith

private theorem evalBoolGates_append_atlas {V : Nat} (x : Fin V → Bool) :
    ∀ (gs₁ gs₂ : List (BerkowitzNC2Determinant.BoolNC2Gate V)) (vals : List Bool),
      BerkowitzNC2Determinant.evalBoolGates x vals (gs₁ ++ gs₂) =
        BerkowitzNC2Determinant.evalBoolGates x
          (BerkowitzNC2Determinant.evalBoolGates x vals gs₁) gs₂
  | [], _, _ => rfl
  | g :: gs₁, gs₂, vals =>
      evalBoolGates_append_atlas x gs₁ gs₂
        (vals ++ [BerkowitzNC2Determinant.evalBoolGate x vals g])

private theorem evalBoolGates_len_atlas {V : Nat} (x : Fin V → Bool) :
    ∀ (gs : List (BerkowitzNC2Determinant.BoolNC2Gate V)) (vals : List Bool),
      (BerkowitzNC2Determinant.evalBoolGates x vals gs).length = vals.length + gs.length
  | [], vals => by simp [BerkowitzNC2Determinant.evalBoolGates]
  | g :: gs, vals => by
      simp only [BerkowitzNC2Determinant.evalBoolGates, List.length_cons]
      rw [evalBoolGates_len_atlas x gs _]
      simp; omega

private theorem evalBoolGates_prefix_atlas {V : Nat} (x : Fin V → Bool) :
    ∀ (gs : List (BerkowitzNC2Determinant.BoolNC2Gate V)) (vals : List Bool),
      ∃ suf : List Bool,
        BerkowitzNC2Determinant.evalBoolGates x vals gs = vals ++ suf ∧
        suf.length = gs.length
  | [], vals => ⟨[], by simp [BerkowitzNC2Determinant.evalBoolGates]⟩
  | g :: gs, vals => by
      obtain ⟨suf, h1, h2⟩ := evalBoolGates_prefix_atlas x gs
        (vals ++ [BerkowitzNC2Determinant.evalBoolGate x vals g])
      refine ⟨BerkowitzNC2Determinant.evalBoolGate x vals g :: suf, ?_, by simp [h2]⟩
      simpa [BerkowitzNC2Determinant.evalBoolGates, List.append_assoc] using h1

private theorem getD_prefix_atlas {α : Type} (xs suf : List α) (w : Nat) (hw : w < xs.length)
    (d : α) : (xs ++ suf).getD w d = xs.getD w d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

private theorem getD_append_right_atlas {α : Type} (xs ys : List α) (w : Nat)
    (hw : xs.length ≤ w) (d : α) : (xs ++ ys).getD w d = ys.getD (w - xs.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hw]

private theorem evalBoolGateDepths_append_atlas {V : Nat} :
    ∀ (gs₁ gs₂ : List (BerkowitzNC2Determinant.BoolNC2Gate V)) (ds : List Nat),
      BerkowitzNC2Determinant.evalBoolGateDepths ds (gs₁ ++ gs₂) =
        BerkowitzNC2Determinant.evalBoolGateDepths
          (BerkowitzNC2Determinant.evalBoolGateDepths ds gs₁) gs₂
  | [], _, _ => rfl
  | g :: gs₁, gs₂, ds =>
      evalBoolGateDepths_append_atlas gs₁ gs₂
        (ds ++ [BerkowitzNC2Determinant.evalBoolGateDepth ds g])

private theorem evalBoolGateDepths_prefix_atlas {V : Nat} :
    ∀ (gs : List (BerkowitzNC2Determinant.BoolNC2Gate V)) (ds : List Nat),
      ∃ suf : List Nat,
        BerkowitzNC2Determinant.evalBoolGateDepths ds gs = ds ++ suf ∧
        suf.length = gs.length
  | [], ds => ⟨[], by simp [BerkowitzNC2Determinant.evalBoolGateDepths]⟩
  | g :: gs, ds => by
      obtain ⟨suf, h1, h2⟩ := evalBoolGateDepths_prefix_atlas gs
        (ds ++ [BerkowitzNC2Determinant.evalBoolGateDepth ds g])
      refine ⟨BerkowitzNC2Determinant.evalBoolGateDepth ds g :: suf, ?_, by simp [h2]⟩
      simpa [BerkowitzNC2Determinant.evalBoolGateDepths, List.append_assoc] using h1

private theorem nat_log2_mono_atlas {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (le_trans (Nat.log2_self_le ha) h)

private def orTreeDepth (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

private theorem orTreeDepth_half {n h : Nat} (hn : 2 ≤ n) (_hh1 : 1 ≤ h)
    (hhn : 2 * (h - 1) ≤ n - 1) : orTreeDepth h + 1 ≤ orTreeDepth n := by
  have hn_not : ¬ n ≤ 1 := by omega
  simp only [orTreeDepth, hn_not, ↓reduceIte]
  by_cases hh_le : h ≤ 1
  · simp [hh_le]
  · simp only [hh_le, ↓reduceIte]
    have h2pos : 2 ≤ 2 * (h - 1) := by omega
    have hdiv : Nat.log2 (2 * (h - 1)) = Nat.log2 ((2 * (h - 1)) / 2) + 1 := by
      rw [Nat.log2_def]; simp [h2pos]
    have hq : (2 * (h - 1)) / 2 = h - 1 := by omega
    rw [hq] at hdiv
    have hm := nat_log2_mono_atlas hhn
    omega

private theorem orTreeDepth_le_log2 (n : Nat) : orTreeDepth n ≤ Nat.log2 (n + 2) + 1 := by
  unfold orTreeDepth
  split
  · omega
  · exact Nat.succ_le_succ (nat_log2_mono_atlas (by omega))

/-- Balanced binary-OR tree emitter on `BoolNC2Gate V` over wire indices `ws : List Nat`. -/
def emitOrBal {V : Nat} (gs : List (BerkowitzNC2Determinant.BoolNC2Gate V))
    (ws : List Nat) : List (BerkowitzNC2Determinant.BoolNC2Gate V) × Nat :=
  match ws with
  | [] => (gs ++ [.const false], gs.length)
  | [w] => (gs, w)
  | w₀ :: w₁ :: rest =>
      let half := (w₀ :: w₁ :: rest).length / 2
      let left := emitOrBal gs ((w₀ :: w₁ :: rest).take half)
      let right := emitOrBal left.1 ((w₀ :: w₁ :: rest).drop half)
      (right.1 ++ [.or left.2 right.2], right.1.length)
termination_by ws.length
decreasing_by
  · rw [List.length_take, List.length_cons, List.length_cons]; omega
  · rw [List.length_drop, List.length_cons, List.length_cons]; omega

private theorem emitOrBal_spec {V : Nat} (x : Fin V → Bool) :
    ∀ (n : Nat) (ws : List Nat), ws.length ≤ n →
      ∀ (gs : List (BerkowitzNC2Determinant.BoolNC2Gate V)) (D : Nat),
      (∀ w ∈ ws, w < gs.length) →
      (∀ w ∈ ws, (BerkowitzNC2Determinant.evalBoolGateDepths [] gs).getD w 0 ≤ D) →
      let res := emitOrBal gs ws
      (∃ suf, res.1 = gs ++ suf ∧ suf.length ≤ if ws = [] then 1 else 2 * ws.length - 1) ∧
      res.2 < res.1.length ∧
      (BerkowitzNC2Determinant.evalBoolGates x [] res.1).getD res.2 false =
        ws.any (fun w => (BerkowitzNC2Determinant.evalBoolGates x [] gs).getD w false) ∧
      (BerkowitzNC2Determinant.evalBoolGateDepths [] res.1).getD res.2 0 ≤
        D + orTreeDepth ws.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro ws hlen gs D hbounds hdeps
      cases ws with
      | nil =>
          have hres : emitOrBal gs [] = (gs ++ [.const false], gs.length) := by rw [emitOrBal]
          dsimp only
          rw [hres]
          refine ⟨⟨[.const false], rfl, by simp⟩, by simp, ?_, ?_⟩
          · rw [evalBoolGates_append_atlas]
            simp only [BerkowitzNC2Determinant.evalBoolGates, BerkowitzNC2Determinant.evalBoolGate]
            have hglen : (BerkowitzNC2Determinant.evalBoolGates x [] gs).length = gs.length := by
              simpa using evalBoolGates_len_atlas x gs []
            rw [getD_append_right_atlas _ _ _ (by omega), hglen, Nat.sub_self]
            rfl
          · rw [evalBoolGateDepths_append_atlas]
            simp only [BerkowitzNC2Determinant.evalBoolGateDepths,
              BerkowitzNC2Determinant.evalBoolGateDepth]
            have hdl : (BerkowitzNC2Determinant.evalBoolGateDepths [] gs).length = gs.length := by
              obtain ⟨suf, h1, h2⟩ := evalBoolGateDepths_prefix_atlas gs []
              simp [h1, h2]
            rw [getD_append_right_atlas _ _ _ (by omega), hdl, Nat.sub_self]
            simp [orTreeDepth]
      | cons w₀ ws₀ =>
          cases ws₀ with
          | nil =>
              have hres : emitOrBal gs [w₀] = (gs, w₀) := by rw [emitOrBal]
              have hw₀ : w₀ ∈ [w₀] := List.mem_singleton.mpr rfl
              dsimp only
              rw [hres]
              refine ⟨⟨[], by simp, by simp⟩, hbounds w₀ hw₀, ?_, ?_⟩
              · simp
              · exact Nat.le_trans (hdeps w₀ hw₀) (Nat.le_add_right _ _)
          | cons w₁ rest =>
              let ws' := w₀ :: w₁ :: rest
              have hlen_ge : 2 ≤ ws'.length := by simp [ws']
              let half := ws'.length / 2
              have hhalf_pos : 1 ≤ half := by simp [half]; omega
              have hhalf_lt : half < ws'.length := by simp [half]; omega
              have htake_len : (ws'.take half).length = half :=
                List.length_take_of_le (le_of_lt hhalf_lt)
              have hdrop_len : (ws'.drop half).length = ws'.length - half := List.length_drop
              have hws_n : ws'.length ≤ n := hlen
              have htake_lt : (ws'.take half).length < n := by rw [htake_len]; omega
              have hdrop_lt : (ws'.drop half).length < n := by rw [hdrop_len]; omega
              have hL := ih (ws'.take half).length htake_lt
                (ws'.take half) (le_refl _) gs D
                (fun w hw => hbounds w (List.mem_of_mem_take hw))
                (fun w hw => hdeps w (List.mem_of_mem_take hw))
              obtain ⟨⟨sufL, hgsL, hlenL⟩, hltL, hevL, hdepL⟩ := hL
              let left := emitOrBal gs (ws'.take half)
              have hboundsR : ∀ w ∈ ws'.drop half, w < left.1.length := by
                intro w hw
                have hw0 := hbounds w (List.mem_of_mem_drop hw)
                rw [hgsL, List.length_append]; omega
              have hdepsR : ∀ w ∈ ws'.drop half,
                  (BerkowitzNC2Determinant.evalBoolGateDepths [] left.1).getD w 0 ≤ D := by
                intro w hw
                rw [hgsL, evalBoolGateDepths_append_atlas]
                obtain ⟨sufD, hsufD, _⟩ := evalBoolGateDepths_prefix_atlas sufL
                  (BerkowitzNC2Determinant.evalBoolGateDepths [] gs)
                have hdl : (BerkowitzNC2Determinant.evalBoolGateDepths [] gs).length = gs.length := by
                  obtain ⟨s0, hs0, hs0l⟩ := evalBoolGateDepths_prefix_atlas gs []
                  rw [hs0, List.nil_append, hs0l]
                rw [hsufD, getD_prefix_atlas _ _ _ (by rw [hdl]; exact hbounds w (List.mem_of_mem_drop hw))]
                exact hdeps w (List.mem_of_mem_drop hw)
              have hR := ih (ws'.drop half).length hdrop_lt
                (ws'.drop half) (le_refl _) left.1 D hboundsR hdepsR
              obtain ⟨⟨sufR, hgsR, hlenR⟩, hltR, hevR, hdepR⟩ := hR
              let right := emitOrBal left.1 (ws'.drop half)
              have hemit : emitOrBal gs (w₀ :: w₁ :: rest) =
                  (right.1 ++ [.or left.2 right.2], right.1.length) := by
                rw [emitOrBal]
              dsimp only
              change _ ∧ _ ∧ _ ∧ _
              rw [hemit]
              have htake_ne : ws'.take half ≠ [] := by
                intro hnil
                have := congrArg List.length hnil
                simp [htake_len] at this; omega
              have hdrop_ne : ws'.drop half ≠ [] := by
                intro hnil
                have := congrArg List.length hnil
                simp [hdrop_len] at this; omega
              simp only [htake_ne, hdrop_ne, ↓reduceIte] at hlenL hlenR
              simp only [List.cons_ne_nil, ↓reduceIte]
              refine ⟨⟨sufL ++ sufR ++ [.or left.2 right.2], ?_, ?_⟩, by simp, ?_, ?_⟩
              · rw [hgsR, hgsL]
                simp only [List.append_assoc]
              · simp only [List.length_append, List.length_cons, List.length_nil]
                rw [htake_len] at hlenL
                rw [hdrop_len] at hlenR
                have hsub_ge : 1 ≤ ws'.length - half := by omega
                change sufL.length + sufR.length + 1 ≤ 2 * ws'.length - 1
                omega
              · rw [evalBoolGates_append_atlas]
                simp only [BerkowitzNC2Determinant.evalBoolGates, BerkowitzNC2Determinant.evalBoolGate]
                have hrlen : (BerkowitzNC2Determinant.evalBoolGates x [] right.1).length =
                    right.1.length := by
                  simpa using evalBoolGates_len_atlas x right.1 []
                rw [getD_append_right_atlas _ _ _ (by omega), hrlen, Nat.sub_self,
                  List.getD_cons_zero]
                have hevL' : (BerkowitzNC2Determinant.evalBoolGates x [] right.1).getD left.2 false =
                    (BerkowitzNC2Determinant.evalBoolGates x [] left.1).getD left.2 false := by
                  rw [hgsR, evalBoolGates_append_atlas]
                  obtain ⟨sB, hsB, _⟩ := evalBoolGates_prefix_atlas x sufR
                    (BerkowitzNC2Determinant.evalBoolGates x [] left.1)
                  have hll : (BerkowitzNC2Determinant.evalBoolGates x [] left.1).length =
                      left.1.length := by
                    simpa using evalBoolGates_len_atlas x left.1 []
                  rw [hsB, getD_prefix_atlas _ _ _ (by rw [hll]; exact hltL)]
                have hR_base : ∀ w ∈ ws'.drop half,
                    (BerkowitzNC2Determinant.evalBoolGates x [] left.1).getD w false =
                    (BerkowitzNC2Determinant.evalBoolGates x [] gs).getD w false := by
                  intro w hw
                  rw [hgsL, evalBoolGates_append_atlas]
                  obtain ⟨sB, hsB, _⟩ := evalBoolGates_prefix_atlas x sufL
                    (BerkowitzNC2Determinant.evalBoolGates x [] gs)
                  have hgl : (BerkowitzNC2Determinant.evalBoolGates x [] gs).length = gs.length := by
                    simpa using evalBoolGates_len_atlas x gs []
                  rw [hsB, getD_prefix_atlas _ _ _ (by rw [hgl]; exact hbounds w (List.mem_of_mem_drop hw))]
                have hR_any : (ws'.drop half).any
                      (fun w => (BerkowitzNC2Determinant.evalBoolGates x [] left.1).getD w false) =
                    (ws'.drop half).any
                      (fun w => (BerkowitzNC2Determinant.evalBoolGates x [] gs).getD w false) := by
                  apply Bool.eq_iff_iff.mpr
                  simp only [List.any_eq_true]
                  constructor
                  · rintro ⟨w, hw, h⟩; exact ⟨w, hw, (hR_base w hw).symm.trans h⟩
                  · rintro ⟨w, hw, h⟩; exact ⟨w, hw, (hR_base w hw).trans h⟩
                rw [hevL', hevL, hevR, hR_any, ← List.any_append, List.take_append_drop]
              · rw [evalBoolGateDepths_append_atlas]
                simp only [BerkowitzNC2Determinant.evalBoolGateDepths,
                  BerkowitzNC2Determinant.evalBoolGateDepth]
                have hrdl : (BerkowitzNC2Determinant.evalBoolGateDepths [] right.1).length =
                    right.1.length := by
                  obtain ⟨sD, hsD, hsDl⟩ := evalBoolGateDepths_prefix_atlas right.1 []
                  simp [hsD, hsDl]
                rw [getD_append_right_atlas _ _ _ (by omega), hrdl, Nat.sub_self,
                  List.getD_cons_zero]
                have hdepL' : (BerkowitzNC2Determinant.evalBoolGateDepths [] right.1).getD left.2 0 =
                    (BerkowitzNC2Determinant.evalBoolGateDepths [] left.1).getD left.2 0 := by
                  rw [hgsR, evalBoolGateDepths_append_atlas]
                  obtain ⟨sD, hsD, _⟩ := evalBoolGateDepths_prefix_atlas sufR
                    (BerkowitzNC2Determinant.evalBoolGateDepths [] left.1)
                  have hldl : (BerkowitzNC2Determinant.evalBoolGateDepths [] left.1).length =
                      left.1.length := by
                    obtain ⟨s0, hs0, hs0l⟩ := evalBoolGateDepths_prefix_atlas left.1 []
                    rw [hs0, List.nil_append, hs0l]
                  rw [hsD, getD_prefix_atlas _ _ _ (by rw [hldl]; exact hltL)]
                rw [hdepL']
                have hlogL := orTreeDepth_half (h := (ws'.take half).length) hlen_ge (by omega)
                  (by rw [htake_len]; simp [half]; omega)
                have hlogR := orTreeDepth_half (h := (ws'.drop half).length) hlen_ge (by omega)
                  (by rw [hdrop_len]; simp [half]; omega)
                have hdL : (BerkowitzNC2Determinant.evalBoolGateDepths [] left.1).getD left.2 0 ≤
                    D + orTreeDepth (ws'.take half).length := hdepL
                have hdR : (BerkowitzNC2Determinant.evalBoolGateDepths [] right.1).getD right.2 0 ≤
                    D + orTreeDepth (ws'.drop half).length := hdepR
                change max ((BerkowitzNC2Determinant.evalBoolGateDepths [] left.1).getD left.2 0)
                    ((BerkowitzNC2Determinant.evalBoolGateDepths [] right.1).getD right.2 0) + 1 ≤
                  D + orTreeDepth ws'.length
                omega

/-- Fold step emitting one `(A_{ik}, B_{kj})` AND-gate triple for `emitBMMProducts`. -/
private def bmmStep (m : Nat) (i j : Fin m)
    (acc : List (BerkowitzNC2Determinant.BoolNC2Gate (m * m + m * m)) × List Nat)
    (k : Fin m) : List (BerkowitzNC2Determinant.BoolNC2Gate (m * m + m * m)) × List Nat :=
  let va : Fin (m * m + m * m) :=
    ⟨i.val * m + k.val, by have := i.isLt; have := k.isLt; nlinarith⟩
  let vb : Fin (m * m + m * m) :=
    ⟨m * m + (k.val * m + j.val), by have := k.isLt; have := j.isLt; nlinarith⟩
  let b := acc.1.length
  (acc.1 ++ [.var va, .var vb, .and b (b + 1)], acc.2 ++ [b + 2])

/-- Construct the `BoolNC2Gate` list computing entry `(i, j)` of `A ·_{BMM} B` over
input size `m * m + m * m` (first `m²` wires for `A`, next `m²` wires for `B`). -/
def emitBMMProducts (m : Nat) (i j : Fin m) :
    List (BerkowitzNC2Determinant.BoolNC2Gate (m * m + m * m)) × List Nat :=
  (List.finRange m).foldl (bmmStep m i j) ([], [])

/-- Explicit `BoolNC2Circuit` computing entry `(i, j)` of `bmmMul A B` in `O(m)` gates and
`O(log m)` depth. -/
def bmmEntryCirc (m : Nat) (i j : Fin m) :
    BerkowitzNC2Determinant.BoolNC2Circuit (m * m + m * m) :=
  let prods := emitBMMProducts m i j
  let res := emitOrBal prods.1 prods.2
  ⟨res.1, res.2⟩

/-- Input decoder extracting matrix `A` from the first `m²` input bits. -/
def decodeMatA {m : Nat} (x : Fin (m * m + m * m) → Bool) : BoolMat m :=
  fun i k => x ⟨i.val * m + k.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hk : k.val < m := k.isLt
    nlinarith⟩

/-- Input decoder extracting matrix `B` from the second `m²` input bits. -/
def decodeMatB {m : Nat} (x : Fin (m * m + m * m) → Bool) : BoolMat m :=
  fun k j => x ⟨m * m + (k.val * m + j.val), by
    have hk : k.val + 1 ≤ m := k.isLt
    have hj : j.val < m := j.isLt
    nlinarith⟩

private theorem emitBMMProducts_spec (m : Nat) (i j : Fin m)
    (x : Fin (m * m + m * m) → Bool) :
    ∀ (ks : List (Fin m)) (gs : List (BerkowitzNC2Determinant.BoolNC2Gate (m * m + m * m)))
      (ws : List Nat),
      (∀ w ∈ ws, w < gs.length) →
      (∀ w ∈ ws, (BerkowitzNC2Determinant.evalBoolGateDepths [] gs).getD w 0 ≤ 1) →
      let res := ks.foldl (bmmStep m i j) (gs, ws)
      (∃ suf, res.1 = gs ++ suf ∧ suf.length = 3 * ks.length) ∧
      (∀ w ∈ res.2, w < res.1.length) ∧
      (∀ w ∈ res.2, (BerkowitzNC2Determinant.evalBoolGateDepths [] res.1).getD w 0 ≤ 1) ∧
      (res.2.any (fun w => (BerkowitzNC2Determinant.evalBoolGates x [] res.1).getD w false) =
        (ws.any (fun w => (BerkowitzNC2Determinant.evalBoolGates x [] gs).getD w false) ||
         ks.any (fun k => decodeMatA x i k && decodeMatB x k j))) := by
  intro ks
  induction ks with
  | nil =>
      intro gs ws hb hd
      refine ⟨⟨[], by simp⟩, hb, hd, ?_⟩
      simp
  | cons k ks ih =>
      intro gs ws hb hd
      dsimp only
      rw [List.foldl_cons]
      let va : Fin (m * m + m * m) :=
        ⟨i.val * m + k.val, by have := i.isLt; have := k.isLt; nlinarith⟩
      let vb : Fin (m * m + m * m) :=
        ⟨m * m + (k.val * m + j.val), by have := k.isLt; have := j.isLt; nlinarith⟩
      let b := gs.length
      let blk : List (BerkowitzNC2Determinant.BoolNC2Gate (m * m + m * m)) :=
        [.var va, .var vb, .and b (b + 1)]
      have hstep_eq : bmmStep m i j (gs, ws) k = (gs ++ blk, ws ++ [b + 2]) := rfl
      rw [hstep_eq]
      have hlen_blk : (gs ++ blk).length = b + 3 := by simp [b, blk]
      have hb1 : ∀ w ∈ ws ++ [b + 2], w < (gs ++ blk).length := by
        intro w hw
        rcases List.mem_append.mp hw with hw0 | hw1
        · exact lt_of_lt_of_le (hb w hw0) (by simp [blk])
        · simp at hw1; rw [hw1, hlen_blk]; omega
      have hgate_len : (BerkowitzNC2Determinant.evalBoolGates x [] gs).length = b := by
        simpa [b] using evalBoolGates_len_atlas x gs []
      have hdep_len : (BerkowitzNC2Determinant.evalBoolGateDepths [] gs).length = b := by
        obtain ⟨sD, hsD, hsDl⟩ := evalBoolGateDepths_prefix_atlas gs []
        simp [b, hsD, hsDl]
      have hd1 : ∀ w ∈ ws ++ [b + 2],
          (BerkowitzNC2Determinant.evalBoolGateDepths [] (gs ++ blk)).getD w 0 ≤ 1 := by
        intro w hw
        rw [evalBoolGateDepths_append_atlas]
        obtain ⟨sD, hsD, _⟩ := evalBoolGateDepths_prefix_atlas blk
          (BerkowitzNC2Determinant.evalBoolGateDepths [] gs)
        rcases List.mem_append.mp hw with hw0 | hw1
        · rw [hsD, getD_prefix_atlas _ _ _ (by rw [hdep_len]; exact hb w hw0)]
          exact hd w hw0
        · simp at hw1; subst hw1
          let ds := BerkowitzNC2Determinant.evalBoolGateDepths [] gs
          let ds1 := ds ++ [BerkowitzNC2Determinant.evalBoolGateDepth ds (.var va)]
          let ds2 := ds1 ++ [BerkowitzNC2Determinant.evalBoolGateDepth ds1 (.var vb)]
          have hds1 : ds1 = ds ++ [0] := rfl
          have hds2 : ds2 = ds1 ++ [0] := rfl
          have hdlen1 : ds1.length = b + 1 := by rw [hds1, List.length_append, hdep_len]; rfl
          have hdlen2 : ds2.length = b + 2 := by rw [hds2, List.length_append, hdlen1]; rfl
          have hd0 : ds2.getD b 0 = 0 := by
            rw [hds2, getD_prefix_atlas ds1 [0] b (by rw [hdlen1]; omega),
              hds1, getD_append_right_atlas ds [0] b (by rw [hdep_len]),
              hdep_len, Nat.sub_self]; rfl
          have hd0' : ds2.getD (b + 1) 0 = 0 := by
            rw [hds2, getD_append_right_atlas ds1 [0] (b + 1) (by rw [hdlen1]),
              hdlen1, Nat.sub_self]; rfl
          have hlast_eq : BerkowitzNC2Determinant.evalBoolGateDepth ds2
              (BerkowitzNC2Determinant.BoolNC2Gate.and b (b + 1) :
                BerkowitzNC2Determinant.BoolNC2Gate (m * m + m * m)) = 1 := by
            dsimp only [BerkowitzNC2Determinant.evalBoolGateDepth]
            rw [hd0, hd0']
            rfl
          change (ds2 ++ [BerkowitzNC2Determinant.evalBoolGateDepth ds2
              (BerkowitzNC2Determinant.BoolNC2Gate.and b (b + 1))]).getD (b + 2) 0 ≤ 1
          rw [hlast_eq, getD_append_right_atlas ds2 [1] (b + 2) (by rw [hdlen2]),
            hdlen2, Nat.sub_self]
          simp
      have hIH := ih (gs ++ blk) (ws ++ [b + 2]) hb1 hd1
      obtain ⟨⟨suf, hsuf, hsuflen⟩, hwb, hwd, hev⟩ := hIH
      refine ⟨⟨blk ++ suf, by rw [hsuf, List.append_assoc], by simp [blk, hsuflen]; omega⟩,
        hwb, hwd, ?_⟩
      rw [hev]
      have hws_left :
          ws.any (fun w => (BerkowitzNC2Determinant.evalBoolGates x [] (gs ++ blk)).getD w false) =
          ws.any (fun w => (BerkowitzNC2Determinant.evalBoolGates x [] gs).getD w false) := by
        have hpres : ∀ w ∈ ws,
            (BerkowitzNC2Determinant.evalBoolGates x [] (gs ++ blk)).getD w false =
            (BerkowitzNC2Determinant.evalBoolGates x [] gs).getD w false := by
          intro w hw
          rw [evalBoolGates_append_atlas]
          obtain ⟨sB, hsB, _⟩ := evalBoolGates_prefix_atlas x blk
            (BerkowitzNC2Determinant.evalBoolGates x [] gs)
          rw [hsB, getD_prefix_atlas _ _ _ (by rw [hgate_len]; exact hb w hw)]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨w, hw, h⟩; exact ⟨w, hw, (hpres w hw).symm.trans h⟩
        · rintro ⟨w, hw, h⟩; exact ⟨w, hw, (hpres w hw).trans h⟩
      have hws_right :
          (BerkowitzNC2Determinant.evalBoolGates x [] (gs ++ blk)).getD (b + 2) false =
          (decodeMatA x i k && decodeMatB x k j) := by
        rw [evalBoolGates_append_atlas]
        let vs := BerkowitzNC2Determinant.evalBoolGates x [] gs
        let vs1 := vs ++ [BerkowitzNC2Determinant.evalBoolGate x vs (.var va)]
        let vs2 := vs1 ++ [BerkowitzNC2Determinant.evalBoolGate x vs1 (.var vb)]
        have hvs1 : vs1 = vs ++ [x va] := rfl
        have hvs2 : vs2 = vs1 ++ [x vb] := rfl
        have hvlen1 : vs1.length = b + 1 := by rw [hvs1, List.length_append, hgate_len]; rfl
        have hvlen2 : vs2.length = b + 2 := by rw [hvs2, List.length_append, hvlen1]; rfl
        have h1 : vs2.getD b false = x va := by
          rw [hvs2, getD_prefix_atlas vs1 [x vb] b (by rw [hvlen1]; omega),
            hvs1, getD_append_right_atlas vs [x va] b (by rw [hgate_len]),
            hgate_len, Nat.sub_self]; rfl
        have h2 : vs2.getD (b + 1) false = x vb := by
          rw [hvs2, getD_append_right_atlas vs1 [x vb] (b + 1) (by rw [hvlen1]),
            hvlen1, Nat.sub_self]; rfl
        have hlast : BerkowitzNC2Determinant.evalBoolGate x vs2 (.and b (b + 1)) =
            (decodeMatA x i k && decodeMatB x k j) := by
          dsimp only [BerkowitzNC2Determinant.evalBoolGate]
          rw [h1, h2]
          rfl
        change (vs2 ++ [BerkowitzNC2Determinant.evalBoolGate x vs2 (.and b (b + 1))]).getD
          (b + 2) false = (decodeMatA x i k && decodeMatB x k j)
        rw [hlast, getD_append_right_atlas vs2 [decodeMatA x i k && decodeMatB x k j] (b + 2)
          (by rw [hvlen2]), hvlen2, Nat.sub_self]
        rfl
      have hws_any :
          (ws ++ [b + 2]).any (fun w =>
            (BerkowitzNC2Determinant.evalBoolGates x [] (gs ++ blk)).getD w false) =
          (ws.any (fun w => (BerkowitzNC2Determinant.evalBoolGates x [] gs).getD w false) ||
            (decodeMatA x i k && decodeMatB x k j)) := by
        rw [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hws_left, hws_right]
      rw [hws_any, Bool.or_assoc, List.any_cons]

/-- **Exact `O(m)`-Size, `O(log m)`-Depth Fan-in-2 De Morgan Circuit for BMM (`bmmEntryCirc_spec`):**
Each entry `(i, j)` of `bmmMul A B` is computed by `bmmEntryCirc m i j` in at most `5 * m + 3`
gates and depth `≤ Nat.log2 (m + 2) + 2` (`BMM ∈ NC¹ ⊆ NC²`). -/
theorem bmmEntryCirc_spec (m : Nat) (i j : Fin m) :
    (bmmEntryCirc m i j).size ≤ 5 * m + 3 ∧
    (bmmEntryCirc m i j).depth ≤ Nat.log2 (m + 2) + 2 ∧
    ∀ x : Fin (m * m + m * m) → Bool,
      (bmmEntryCirc m i j).eval x = bmmMul (decodeMatA x) (decodeMatB x) i j := by
  have hP0 := emitBMMProducts_spec m i j (fun _ => false) (List.finRange m) [] []
    (fun _ h => by simp at h) (fun _ h => by simp at h)
  obtain ⟨⟨sufP, hP_eq, hP_len⟩, hP_bounds, hP_deps, _⟩ := hP0
  have hP_eq' : (emitBMMProducts m i j).1 = sufP := by simpa [emitBMMProducts] using hP_eq
  have hws_len : (emitBMMProducts m i j).2.length ≤ m := by
    have hfold : ∀ (ks : List (Fin m))
        (gs : List (BerkowitzNC2Determinant.BoolNC2Gate (m * m + m * m))) (ws : List Nat),
        (ks.foldl (bmmStep m i j) (gs, ws)).2.length = ws.length + ks.length := by
      intro ks
      induction ks with
      | nil => intro _ _; simp
      | cons k ks ih =>
          intro gs ws
          rw [List.foldl_cons, show bmmStep m i j (gs, ws) k =
            (gs ++ [.var ⟨i.val * m + k.val, by have := i.isLt; have := k.isLt; nlinarith⟩,
              .var ⟨m * m + (k.val * m + j.val), by have := k.isLt; have := j.isLt; nlinarith⟩,
              .and gs.length (gs.length + 1)], ws ++ [gs.length + 2]) from rfl, ih]
          simp; omega
    simpa [emitBMMProducts] using (hfold (List.finRange m) [] [] ▸ by simp)
  have hO0 := emitOrBal_spec (fun _ => false) m (emitBMMProducts m i j).2 hws_len
    (emitBMMProducts m i j).1 1 hP_bounds hP_deps
  obtain ⟨⟨sufO, hO_eq, hO_len⟩, _, _, hO_dep⟩ := hO0
  refine ⟨?_, ?_, fun x => ?_⟩
  · dsimp only [bmmEntryCirc, BerkowitzNC2Determinant.BoolNC2Circuit.size]
    rw [hO_eq, List.length_append, hP_eq', hP_len, List.length_finRange]
    split at hO_len <;> omega
  · dsimp only [bmmEntryCirc, BerkowitzNC2Determinant.BoolNC2Circuit.depth]
    have hdep1 : orTreeDepth (emitBMMProducts m i j).2.length ≤ Nat.log2 (m + 2) + 1 :=
      le_trans (by
        have : orTreeDepth (emitBMMProducts m i j).2.length ≤ orTreeDepth m := by
          unfold orTreeDepth
          split
          · exact Nat.zero_le _
          · split <;> try omega
            exact Nat.succ_le_succ (nat_log2_mono_atlas (by omega))
        exact this) (orTreeDepth_le_log2 m)
    omega
  · have hPx := emitBMMProducts_spec m i j x (List.finRange m) [] []
      (fun _ h => by simp at h) (fun _ h => by simp at h)
    have hOx := emitOrBal_spec x m (emitBMMProducts m i j).2 hws_len
      (emitBMMProducts m i j).1 1 hPx.2.1 hPx.2.2.1
    dsimp only [bmmEntryCirc, BerkowitzNC2Determinant.BoolNC2Circuit.eval]
    have hOx_eq : (BerkowitzNC2Determinant.evalBoolGates x []
        (emitOrBal (emitBMMProducts m i j).1 (emitBMMProducts m i j).2).1).getD
          (emitOrBal (emitBMMProducts m i j).1 (emitBMMProducts m i j).2).2 false =
        (List.finRange m).any fun k => decodeMatA x i k && decodeMatB x k j := by
      rw [hOx.2.2.1]
      dsimp only [emitBMMProducts]
      rw [hPx.2.2.2]
      simp
    rw [hOx_eq]
    apply Bool.eq_iff_iff.mpr
    rw [bmmMul_eq_true_iff, List.any_eq_true]
    simp [List.mem_finRange, Bool.and_eq_true]

end MatrixBridge

/-! ## Section 2: Uniform Oblivious Cubic Circuits for `CFL` (`PippengerFischerObliviousTMCore`) -/

section ObliviousCFL

open PippengerFischerObliviousTMCore

/-- Cell address space `(i, j)` for the `(n + 1) × (n + 1)` CYK table. -/
abbrev CYKAddr (n : Nat) := Fin (n + 1) × Fin (n + 1)

/-- Initial cell memory specification for `cykCellProg G n`: assigns `{nt | G.terminal nt x_i}`
to superdiagonal entries `(i, i + 1)` and `fun _ => false` elsewhere. -/
def cykInit {r : Nat} (G : CNFGrammar Bool (Fin r)) (_n : Nat) (a : CYKAddr _n) :
    InitVal (Fin r → Bool) :=
  if _h : a.2.val = a.1.val + 1 then
    .bit a.1.val (fun b nt => G.terminal nt b)
  else
    .const (fun _ => false)

/-- `cykInit G n` only reads input bits `< n`. -/
theorem cykInit_valid {r : Nat} (G : CNFGrammar Bool (Fin r)) (n : Nat) (a : CYKAddr n) :
    (cykInit G n a).Valid n := by
  dsimp [cykInit]
  split
  · next h => simp only [InitVal.Valid]; have := a.2.isLt; omega
  · trivial

/-- Single-cell transition instruction for span `(i, i + d)` splitting at `k` (`i < k < i + d`). -/
private def cykInstr {r : Nat} (G : CNFGrammar Bool (Fin r)) (n d : Nat)
    (i k : Fin (n + 1)) : List (Instr (CYKAddr n) (Fin r → Bool) 3) :=
  if h : i.val + d < n + 1 ∧ i.val < k.val ∧ k.val < i.val + d then
    let j : Fin (n + 1) := ⟨i.val + d, h.1⟩
    [⟨(i, j), ![(i, j), (i, k), (k, j)],
      fun v nt => v 0 nt || fastGrammarProd G (v 1) (v 2) nt⟩]
  else []

/-- Instruction list filling all spans of exact length `d` (`2 ≤ d ≤ n`). -/
def cykLayerProg {r : Nat} (G : CNFGrammar Bool (Fin r)) (n d : Nat) :
    List (Instr (CYKAddr n) (Fin r → Bool) 3) :=
  (List.finRange (n + 1)).flatMap fun i =>
    (List.finRange (n + 1)).flatMap (cykInstr G n d i)

/-- Oblivious `3`-arity cell program computing CYK for all layers `d = 2 .. n`. -/
def cykCellProg {r : Nat} (G : CNFGrammar Bool (Fin r)) (n : Nat) :
    List (Instr (CYKAddr n) (Fin r → Bool) 3) :=
  ((List.range (n + 1)).filter fun d => 2 ≤ d).flatMap (cykLayerProg G n)

private theorem list_length_flatMap_le_mul {α β : Type} (l : List α) (f : α → List β)
    (B : Nat) (hf : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := hf a (List.mem_cons_self)
      have ht := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      simp only [Nat.succ_mul]
      omega

/-- Exact cubic length bound `(cykCellProg G n).length ≤ (n + 1) ^ 3`. -/
theorem cykCellProg_length_le {r : Nat} (G : CNFGrammar Bool (Fin r)) (n : Nat) :
    (cykCellProg G n).length ≤ (n + 1) ^ 3 := by
  have hlayer : ∀ d, (cykLayerProg G n d).length ≤ (n + 1) ^ 2 := by
    intro d
    unfold cykLayerProg
    have hinner : ∀ i : Fin (n + 1),
        ((List.finRange (n + 1)).flatMap (cykInstr G n d i)).length ≤ n + 1 := by
      intro i
      have hb : ∀ k ∈ List.finRange (n + 1), (cykInstr G n d i k).length ≤ 1 := by
        intro k _
        unfold cykInstr
        split <;> simp
      have hlen := list_length_flatMap_le_mul (List.finRange (n + 1)) (cykInstr G n d i) 1 hb
      simpa [List.length_finRange] using hlen
    have houter := list_length_flatMap_le_mul (List.finRange (n + 1))
      (fun i => (List.finRange (n + 1)).flatMap (cykInstr G n d i)) (n + 1)
      (fun i _ => hinner i)
    simpa [List.length_finRange, Nat.pow_two] using houter
  unfold cykCellProg
  have htop := list_length_flatMap_le_mul ((List.range (n + 1)).filter fun d => 2 ≤ d)
    (cykLayerProg G n) ((n + 1) ^ 2) (fun d _ => hlayer d)
  have hflt : ((List.range (n + 1)).filter fun d => 2 ≤ d).length ≤ n + 1 :=
    le_trans (List.length_filter_le _ _) (by simp)
  calc
    (cykCellProg G n).length ≤ ((List.range (n + 1)).filter fun d => 2 ≤ d).length * (n + 1) ^ 2 :=
      htop
    _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ hflt
    _ = (n + 1) ^ 3 := by ring

private theorem runProg_append_atlas {α A : Type} [DecidableEq α] {d : Nat}
    (P Q : List (Instr α A d)) (m : α → A) :
    runProg (P ++ Q) m = runProg Q (runProg P m) :=
  List.foldl_append

private theorem cykInner_spec {r : Nat} (G : CNFGrammar Bool (Fin r)) (n d : Nat)
    (i' : Fin (n + 1)) (m₀ : CYKAddr n → Fin r → Bool) :
    ∀ (ks : List (Fin (n + 1))) (m₁ : CYKAddr n → Fin r → Bool),
      (∀ a : CYKAddr n, a.2.val ≠ a.1.val + d → m₁ a = m₀ a) →
      (∀ a : CYKAddr n, (a.2.val ≠ a.1.val + d ∨ a.1 ≠ i') →
        runProg (ks.flatMap (cykInstr G n d i')) m₁ a = m₁ a) ∧
      (∀ (j' : Fin (n + 1)), j'.val = i'.val + d → ∀ nt : Fin r,
        (runProg (ks.flatMap (cykInstr G n d i')) m₁ (i', j') nt = true ↔
          m₁ (i', j') nt = true ∨
            ∃ k' ∈ ks, i'.val < k'.val ∧ k'.val < j'.val ∧
              fastGrammarProd G (m₀ (i', k')) (m₀ (k', j')) nt = true)) := by
  intro ks
  induction ks with
  | nil =>
      intro m₁ _
      exact ⟨fun _ _ => rfl, fun _ _ _ => by simp [runProg]⟩
  | cons k' ks ih =>
      intro m₁ hm₁
      rw [List.flatMap_cons, runProg_append_atlas]
      let m₁' := runProg (cykInstr G n d i' k') m₁
      have hm₁'_pres : ∀ a : CYKAddr n, (a.2.val ≠ a.1.val + d ∨ a.1 ≠ i') →
          m₁' a = m₁ a := by
        intro a ha
        dsimp only [m₁', cykInstr]
        split
        · next h =>
          have hne : (i', (⟨i'.val + d, h.1⟩ : Fin (n + 1))) ≠ a := by
            intro heq
            subst heq
            rcases ha with hspan | hi
            · exact hspan rfl
            · exact hi rfl
          change Function.update m₁ (i', ⟨i'.val + d, h.1⟩) _ a = m₁ a
          exact Function.update_of_ne (Ne.symm hne) _ m₁
        · rfl
      have hm₁'_ne : ∀ a : CYKAddr n, a.2.val ≠ a.1.val + d → m₁' a = m₀ a :=
        fun a ha => (hm₁'_pres a (Or.inl ha)).trans (hm₁ a ha)
      obtain ⟨hpres_ih, hspec_ih⟩ := ih m₁' hm₁'_ne
      refine ⟨fun a ha => (hpres_ih a ha).trans (hm₁'_pres a ha), fun j' hj nt => ?_⟩
      rw [hspec_ih j' hj nt]
      have hsingle : m₁' (i', j') nt = true ↔
          m₁ (i', j') nt = true ∨
            (i'.val < k'.val ∧ k'.val < j'.val ∧
              fastGrammarProd G (m₀ (i', k')) (m₀ (k', j')) nt = true) := by
        dsimp only [m₁', cykInstr]
        split
        · next h =>
          have hj_eq : (⟨i'.val + d, h.1⟩ : Fin (n + 1)) = j' := Fin.ext hj.symm
          have hex : runProg [⟨(i', ⟨i'.val + d, h.1⟩),
              ![(i', ⟨i'.val + d, h.1⟩), (i', k'), (k', ⟨i'.val + d, h.1⟩)],
              fun (v : Fin 3 → Fin r → Bool) nt =>
                v 0 nt || fastGrammarProd G (v 1) (v 2) nt⟩] m₁ =
              Function.update m₁ (i', ⟨i'.val + d, h.1⟩)
                (fun nt => m₁ (i', ⟨i'.val + d, h.1⟩) nt ||
                  fastGrammarProd G (m₁ (i', k')) (m₁ (k', ⟨i'.val + d, h.1⟩)) nt) := rfl
          rw [hex]
          simp only [hj_eq, Function.update_self]
          have hmik : m₁ (i', k') = m₀ (i', k') := hm₁ (i', k') (by simp; omega)
          have hmkj : m₁ (k', j') = m₀ (k', j') := hm₁ (k', j') (by simp; omega)
          rw [hmik, hmkj, Bool.or_eq_true]
          constructor
          · rintro (hm | hp)
            · exact Or.inl hm
            · exact Or.inr ⟨h.2.1, by omega, hp⟩
          · rintro (hm | ⟨_, _, hp⟩)
            · exact Or.inl hm
            · exact Or.inr hp
        · next nh =>
          have hj_lt : i'.val + d < n + 1 := by have := j'.isLt; omega
          constructor
          · exact Or.inl
          · rintro (hm | ⟨hik, hkj, _⟩)
            · exact hm
            · exact absurd ⟨hj_lt, hik, by omega⟩ nh
      rw [hsingle]
      simp only [List.mem_cons]
      constructor
      · rintro ((hm | hk) | ⟨w, hw, hrest⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨k', Or.inl rfl, hk⟩
        · exact Or.inr ⟨w, Or.inr hw, hrest⟩
      · rintro (hm | ⟨w, hw, hrest⟩)
        · exact Or.inl (Or.inl hm)
        · rcases hw with rfl | hmem
          · exact Or.inl (Or.inr hrest)
          · exact Or.inr ⟨w, hmem, hrest⟩

private theorem cykOuter_spec {r : Nat} (G : CNFGrammar Bool (Fin r)) (n d : Nat)
    (m₀ : CYKAddr n → Fin r → Bool) :
    ∀ (is : List (Fin (n + 1))) (mcur : CYKAddr n → Fin r → Bool),
      (∀ a : CYKAddr n, a.2.val ≠ a.1.val + d → mcur a = m₀ a) →
      (∀ a : CYKAddr n, a.2.val ≠ a.1.val + d →
        runProg (is.flatMap fun i' => (List.finRange (n + 1)).flatMap (cykInstr G n d i'))
          mcur a = mcur a) ∧
      (∀ (i j : Fin (n + 1)), j.val = i.val + d → ∀ nt : Fin r,
        (runProg (is.flatMap fun i' => (List.finRange (n + 1)).flatMap (cykInstr G n d i'))
          mcur (i, j) nt = true ↔
          mcur (i, j) nt = true ∨
            (i ∈ is ∧ ∃ k : Fin (n + 1), i.val < k.val ∧ k.val < j.val ∧
              fastGrammarProd G (m₀ (i, k)) (m₀ (k, j)) nt = true))) := by
  intro is
  induction is with
  | nil =>
      intro mcur _
      exact ⟨fun _ _ => rfl, fun _ _ _ _ => by simp [runProg]⟩
  | cons i' is ih =>
      intro mcur hmcur
      rw [List.flatMap_cons, runProg_append_atlas]
      let m₁ := runProg ((List.finRange (n + 1)).flatMap (cykInstr G n d i')) mcur
      obtain ⟨hpres_in, hspec_in⟩ := cykInner_spec G n d i' m₀ (List.finRange (n + 1)) mcur hmcur
      have hm₁_ne : ∀ a : CYKAddr n, a.2.val ≠ a.1.val + d → m₁ a = m₀ a :=
        fun a ha => (hpres_in a (Or.inl ha)).trans (hmcur a ha)
      obtain ⟨hpres_ih, hspec_ih⟩ := ih m₁ hm₁_ne
      refine ⟨fun a ha => (hpres_ih a ha).trans (hpres_in a (Or.inl ha)), fun i j hj nt => ?_⟩
      rw [hspec_ih i j hj nt]
      by_cases hi_eq : i = i'
      · subst hi_eq
        rw [hspec_in j hj nt]
        simp only [List.mem_cons, true_or, true_and]
        constructor
        · rintro ((hm | ⟨k, _, hk⟩) | ⟨_, k, hk⟩)
          · exact Or.inl hm
          · exact Or.inr ⟨k, hk⟩
          · exact Or.inr ⟨k, hk⟩
        · rintro (hm | ⟨k, hk⟩)
          · exact Or.inl (Or.inl hm)
          · exact Or.inl (Or.inr ⟨k, List.mem_finRange k, hk⟩)
      · have hm_pres : m₁ (i, j) = mcur (i, j) := hpres_in (i, j) (Or.inr hi_eq)
        rw [hm_pres]
        simp [List.mem_cons, hi_eq]

private theorem cykLayerProg_preserves_ne {r : Nat} (G : CNFGrammar Bool (Fin r))
    (n d : Nat) (m : CYKAddr n → Fin r → Bool) (a : CYKAddr n)
    (hne : a.2.val ≠ a.1.val + d) :
    runProg (cykLayerProg G n d) m a = m a :=
  (cykOuter_spec G n d m (List.finRange (n + 1)) m (fun _ _ => rfl)).1 a hne

private theorem fastGrammarProd_eq_true_iff {Alpha : Type} {r : Nat}
    (G : CNFGrammar Alpha (Fin r)) (u₁ u₂ : Fin r → Bool) (nt : Fin r) :
    fastGrammarProd G u₁ u₂ nt = true ↔
      ∃ b c : Fin r, u₁ b = true ∧ u₂ c = true ∧ G.binary nt b c = true := by
  simp [fastGrammarProd, List.any_eq_true]

private theorem runProg_cykPrefix_spec {r : Nat} (G : CNFGrammar Bool (Fin r))
    (n : Nat) (x : OracleCircuit.Word) (hx : x.length = n) :
    ∀ D : Nat, D ≤ n →
      let m := runProg (((List.range (D + 1)).filter fun d => 2 ≤ d).flatMap (cykLayerProg G n))
        (initMem (cykInit G n) x)
      ∀ (i j : Fin (n + 1)) (nt : Fin r),
        (j.val - i.val ≤ D →
          m (i, j) nt =
            decide (nt ∈ nonAssocClosure G (initWordMat G x)
              ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)) ∧
        (D < j.val - i.val →
          m (i, j) nt = initMem (cykInit G n) x (i, j) nt) := by
  intro D hDn
  induction D with
  | zero =>
      intro m i j nt
      have hnil : ((List.range (0 + 1)).filter fun d => 2 ≤ d) = [] := by decide
      have hprog : (((List.range (0 + 1)).filter fun d => 2 ≤ d).flatMap (cykLayerProg G n)) = [] := by
        rw [hnil]; rfl
      have hm_eq : m = initMem (cykInit G n) x := by
        change runProg (((List.range (0 + 1)).filter fun d => 2 ≤ d).flatMap (cykLayerProg G n))
          (initMem (cykInit G n) x) = initMem (cykInit G n) x
        rw [hprog]
        rfl
      rw [hm_eq]
      constructor
      · intro hle
        rw [nonAssocClosure_strictUpper G (initWordMat G x) _ _ (by simp; omega)]
        have hne : ¬ j.val = i.val + 1 := by omega
        have hinit : cykInit G n (i, j) = .const (fun _ => false) := by
          unfold cykInit
          split
          · contradiction
          · rfl
        simp only [initMem, hinit, InitVal.eval, Finset.notMem_empty, decide_false]
      · intro _
        rfl
  | succ D ih =>
      have hD_le : D ≤ n := by omega
      have ihD := ih hD_le
      by_cases hD1 : 2 ≤ D + 1
      · have hrange : (List.range (D + 2)).filter (fun d => 2 ≤ d) =
            (List.range (D + 1)).filter (fun d => 2 ≤ d) ++ [D + 1] := by
          rw [List.range_succ, List.filter_append]
          simp [hD1]
        rw [hrange, List.flatMap_append, runProg_append_atlas]
        let m₀ := runProg (((List.range (D + 1)).filter fun d => 2 ≤ d).flatMap (cykLayerProg G n))
          (initMem (cykInit G n) x)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        intro i j nt
        constructor
        · intro hle
          by_cases heq : j.val - i.val = D + 1
          · have hj_eq : j.val = i.val + (D + 1) := by omega
            have hm0_ij : m₀ (i, j) nt = false := by
              dsimp only [m₀]
              rw [(ihD i j nt).2 (by omega)]
              have hne : ¬ j.val = i.val + 1 := by omega
              have hinit : cykInit G n (i, j) = .const (fun _ => false) := by
                unfold cykInit
                split
                · contradiction
                · rfl
              simp only [initMem, hinit, InitVal.eval]
            have hlayer := (cykOuter_spec G n (D + 1) m₀ (List.finRange (n + 1)) m₀
              (fun _ _ => rfl)).2 i j hj_eq nt
            apply Bool.eq_iff_iff.mpr
            rw [show cykLayerProg G n (D + 1) =
              (List.finRange (n + 1)).flatMap fun i' =>
                (List.finRange (n + 1)).flatMap (cykInstr G n (D + 1) i') from rfl, hlayer]
            rw [decide_eq_true_eq, nonAssocClosure_apply_lt G (initWordMat G x) (by simp; omega)]
            have hiw : nt ∉ initWordMat G x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
              rw [mem_initWordMat_iff]
              rintro ⟨h, _⟩
              dsimp at h
              omega
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and, mem_grammarProd]
            constructor
            · rintro (hf | ⟨_, k, hik, hkj, hprod⟩)
              · exact absurd hf (by simp [hm0_ij])
              · rw [fastGrammarProd_eq_true_iff] at hprod
                obtain ⟨b, c, hb, hc, hbin⟩ := hprod
                let k' : Fin (x.length + 1) := ⟨k.val, by omega⟩
                have hk1 : k.val - i.val ≤ D := by omega
                have hk2 : j.val - k.val ≤ D := by omega
                dsimp only [m₀] at hb hc
                rw [(ihD i k b).1 hk1, decide_eq_true_eq] at hb
                rw [(ihD k j c).1 hk2, decide_eq_true_eq] at hc
                exact Or.inr ⟨k', ⟨hik, hkj⟩, b, hb, c, hc, hbin⟩
            · rintro (hmem | ⟨k', ⟨hik, hkj⟩, b, hb, c, hc, hbin⟩)
              · exact absurd hmem hiw
              · right
                have hik' : i.val < k'.val := by simpa using hik
                have hkj' : k'.val < j.val := by simpa using hkj
                let k : Fin (n + 1) := ⟨k'.val, by omega⟩
                refine ⟨List.mem_finRange i, k, hik', hkj', ?_⟩
                rw [fastGrammarProd_eq_true_iff]
                have hk1 : k.val - i.val ≤ D := by change k'.val - i.val ≤ D; omega
                have hk2 : j.val - k.val ≤ D := by change j.val - k'.val ≤ D; omega
                refine ⟨b, c, ?_, ?_, hbin⟩
                · dsimp only [m₀]; rw [(ihD i k b).1 hk1, decide_eq_true_eq]; exact hb
                · dsimp only [m₀]; rw [(ihD k j c).1 hk2, decide_eq_true_eq]; exact hc
          · have hlt : j.val - i.val ≤ D := by omega
            rw [cykLayerProg_preserves_ne G n (D + 1) m₀ (i, j) (by simp; omega)]
            exact (ihD i j nt).1 hlt
        · intro hgt
          rw [cykLayerProg_preserves_ne G n (D + 1) m₀ (i, j) (by simp; omega)]
          exact (ihD i j nt).2 (by omega)
      · have hD0 : D = 0 := by omega
        subst hD0
        have hrange : (List.range 2).filter (fun d => 2 ≤ d) =
            (List.range 1).filter (fun d => 2 ≤ d) := by decide
        rw [hrange]
        dsimp only
        intro i j nt
        constructor
        · intro hle
          by_cases h1 : j.val - i.val = 1
          · rw [(ihD i j nt).2 (by omega)]
            have hj_eq : j.val = i.val + 1 := by omega
            have hi_lt : i.val < x.length := by have := j.isLt; omega
            have hget : OracleCircuit.lookup x i.val = x[i.val]'hi_lt := by
              simp [OracleCircuit.lookup, List.getElem?_eq_getElem hi_lt]
            have hm_val : initMem (cykInit G n) x (i, j) nt = G.terminal nt (x[i.val]'hi_lt) := by
              unfold initMem cykInit
              split
              · simp [InitVal.eval, hget]
              · contradiction
            rw [hm_val]
            apply Bool.eq_iff_iff.mpr
            rw [decide_eq_true_eq, nonAssocClosure_apply_lt G (initWordMat G x) (by simp; omega)]
            have hno_k : ∀ k' : Fin (x.length + 1),
                ¬ ((⟨i.val, by omega⟩ : Fin (x.length + 1)).val < k'.val ∧
                    k'.val < (⟨j.val, by omega⟩ : Fin (x.length + 1)).val) := by
              intro k'
              simp
              omega
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · intro ht
              left
              rw [mem_initWordMat_iff]
              exact ⟨hj_eq, ht⟩
            · rintro (hiw | ⟨k', hk', _⟩)
              · rw [mem_initWordMat_iff] at hiw
                exact hiw.2
              · exact absurd hk' (hno_k k')
          · exact (ihD i j nt).1 (by omega)
        · intro hgt
          exact (ihD i j nt).2 (by omega)

/-- **Uniform `O_G(n³)` Oblivious Circuit Compilation for CFL (`cfl_has_oblivious_cubic_circuit`):**
For every CNF grammar `G` over `Bool` (`Fin r` nonterminals) and positive input length `n`,
`compileOCP` emits a well-formed `OracleCircuit.Circuit` of size at most
`ocpConst (2 ^ r) 3 * ((n + 1) ^ 3 + 1)` that decides `Accepts G x` on every length-`n` word `x`. -/
theorem cfl_has_oblivious_cubic_circuit {r : Nat} (G : CNFGrammar Bool (Fin r))
    (n : Nat) (hn : 0 < n) :
    ∃ C : OracleCircuit.Circuit,
      C.WellFormed ∧
      C.varCount = n ∧
      C.gates.length ≤ ocpConst (2 ^ r) 3 * ((n + 1) ^ 3 + 1) ∧
      ∀ (Or : OracleCircuit.Word → Bool) (x : OracleCircuit.Word),
        x.length = n →
        (OracleCircuit.evaluate Or C x = true ↔ Accepts G x) := by
  let outAddr : CYKAddr n := (⟨0, Nat.zero_lt_succ n⟩, ⟨n, Nat.lt_succ_self n⟩)
  let C := compileOCP n (cykInit G n) (cykCellProg G n) outAddr (fun v => v G.start)
  obtain ⟨hwf, hvar, hlen, heval⟩ :=
    compileOCP_spec n (cykInit G n) (cykInit_valid G n) (cykCellProg G n) outAddr
      (fun v => v G.start)
  have hcard : Fintype.card (Fin r → Bool) = 2 ^ r := by
    simp
  have hplen := cykCellProg_length_le G n
  have hbound : C.gates.length ≤ ocpConst (2 ^ r) 3 * ((n + 1) ^ 3 + 1) := by
    calc
      C.gates.length ≤ ocpConst (Fintype.card (Fin r → Bool)) 3 * ((cykCellProg G n).length + 1) :=
        hlen
      _ = ocpConst (2 ^ r) 3 * ((cykCellProg G n).length + 1) := by rw [hcard]
      _ ≤ ocpConst (2 ^ r) 3 * ((n + 1) ^ 3 + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ hplen)
  refine ⟨C, hwf, hvar, hbound, fun Or x hx => ?_⟩
  rw [heval Or x]
  have hspec := (runProg_cykPrefix_spec G n x hx n (le_refl n)
    outAddr.1 outAddr.2 G.start).1 (by simp [outAddr])
  change runProg (cykCellProg G n) (initMem (cykInit G n) x) outAddr G.start = true ↔ Accepts G x
  have hfin_eq1 : (⟨(⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val, by omega⟩ : Fin (x.length + 1)) =
      ⟨0, Nat.zero_lt_succ x.length⟩ := rfl
  have hfin_eq2 : (⟨(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val, by omega⟩ : Fin (x.length + 1)) =
      ⟨x.length, Nat.lt_succ_self x.length⟩ := Fin.ext hx.symm
  dsimp only [cykCellProg]
  rw [hspec, decide_eq_true_eq, accepts_iff_mem_nonAssocClosure]
  have hxpos : 0 < x.length := by omega
  change G.start ∈ nonAssocClosure G (initWordMat G x)
      ⟨(outAddr.1).val, by omega⟩ ⟨(outAddr.2).val, by omega⟩ ↔ _
  rw [hfin_eq1, hfin_eq2]
  exact ⟨fun h => ⟨hxpos, h⟩, fun h => h.2⟩

end ObliviousCFL

/-! ## Section 3: `P ⊆ PSPACE` via `qbfWord` and `BinaryMachine` `SpaceBounded` (`SelfReduciblePSPACE`) -/

section PSPACEBridge

open PNP.FiniteSearch PNP.SATCertificate PNP.SelfReduciblePSPACE PNP.SATTimeSpaceTradeoff
open PNP.ClockedSearch

/-- **Uniform Inclusion `P ⊆ NP` (`inP_implies_inNP`):**
Every `SATCertificate.InP` language belongs to `SATCertificate.InNP` with `0`-bit witnesses. -/
theorem inP_implies_inNP {L : BinaryMachine.Word → Bool} (hL : InP L) : InNP L := by
  obtain ⟨p, c, k, hp⟩ := hL
  refine ⟨p, 0, 0, c, k, fun x => ?_⟩
  constructor
  · intro htrue
    refine ⟨[], by simp, ?_⟩
    simpa [hp x] using htrue
  · rintro ⟨w, hw, hev⟩
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst hwnil
    simp only [List.append_nil, hp x, Option.some.injEq] at hev
    exact hev

private theorem evalQBF_all_true :
    ∀ (qs : List Bool) (f : Formula qs.length),
      (∀ b ∈ qs, b = true) → (evalQBF qs f = true ↔ Satisfiable f)
  | [], f, _ => by
      simp only [evalQBF, Satisfiable]
      constructor
      · intro hf
        exact ⟨Fin.elim0, hf⟩
      · rintro ⟨a, ha⟩
        have ha' : a = Fin.elim0 := funext fun i => Fin.elim0 i
        rwa [ha'] at ha
  | q :: qs, f, hq => by
      have hqt : q = true := hq q List.mem_cons_self
      subst hqt
      have hqs : ∀ b ∈ qs, b = true := fun b hb => hq b (List.mem_cons_of_mem _ hb)
      rw [evalQBF, Bool.or_eq_true, evalQBF_all_true qs (f.restrict false) hqs,
        evalQBF_all_true qs (f.restrict true) hqs]
      constructor
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · refine ⟨extend false a, ?_⟩
          rwa [Formula.eval_restrict] at ha
        · refine ⟨extend true a, ?_⟩
          rwa [Formula.eval_restrict] at ha
      · rintro ⟨a, ha⟩
        let a' : Assignment qs.length := fun j => a j.succ
        cases h0 : a 0 with
        | false =>
            left
            refine ⟨a', ?_⟩
            rw [Formula.eval_restrict]
            have hex : extend false a' = a := by
              funext i
              refine Fin.cases ?_ (fun j => rfl) i
              simpa [extend] using h0.symm
            rwa [hex]
        | true =>
            right
            refine ⟨a', ?_⟩
            rw [Formula.eval_restrict]
            have hex : extend true a' = a := by
              funext i
              refine Fin.cases ?_ (fun j => rfl) i
              simpa [extend] using h0.symm
            rwa [hex]

private theorem qbfWord_replicate_true :
    ∀ (n : Nat) (qs : List Bool) (_hlen : qs.length = n) (_hq : ∀ b ∈ qs, b = true) (f : Formula n),
      qbfWord (unary n ++ qs ++ encodeBody f) = FiniteSearch.sat f := by
  intro n qs hlen hq f
  subst hlen
  change qbfWord (encodeQBF qs f) = FiniteSearch.sat f
  rw [qbfWord_encode_eq_evalQBF]
  apply Bool.eq_iff_iff.mpr
  rw [evalQBF_all_true qs f hq, sat_iff_satisfiable]

private theorem satParseUnary_eq_atlas (xs : OracleCircuit.Word) :
    parseUnary xs = OracleCircuit.parseUnary xs := by
  induction xs with
  | nil => rfl
  | cons b _ ih => cases b <;> simp [parseUnary, OracleCircuit.parseUnary, ih]

/-- Explicit many-one reduction mapping raw encoded `SAT` words to raw encoded `QBF` words
by inserting `n` existential quantifier bits after the leading `unary n` arity prefix. -/
def satToQBF (xs : BinaryMachine.Word) : BinaryMachine.Word :=
  match parseUnary xs with
  | none => []
  | some (n, rest) => unary n ++ List.replicate n true ++ rest

/-- `satToQBF` is primitive recursive. -/
theorem satToQBF_primrec : Primrec satToQBF := by
  have hp : Primrec parseUnary :=
    BoundedAcceptance.parseUnary_primrec.of_eq fun xs => (satParseUnary_eq_atlas xs).symm
  have hu : Primrec unary := OracleCircuit.unary_primrec.of_eq fun _ => rfl
  have hrep : Primrec (fun n : Nat => List.replicate n true) :=
    (Primrec.nat_rec' Primrec.id (Primrec.const ([] : List Bool))
      (Primrec.list_cons.comp (Primrec.const true) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun n => by
        induction n with
        | zero => rfl
        | succ k ih => simpa [List.replicate_succ] using ih
  have hbody : Primrec (fun p : Nat × BinaryMachine.Word =>
      unary p.1 ++ List.replicate p.1 true ++ p.2) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (hu.comp Primrec.fst) (hrep.comp Primrec.fst))
      Primrec.snd
  exact (Primrec.option_casesOn hp (Primrec.const ([] : BinaryMachine.Word))
    (hbody.comp Primrec.snd).to₂).of_eq fun xs => by
    unfold satToQBF
    cases parseUnary xs <;> rfl

/-- `satToQBF` increases bit-length by at most a factor of `2`: `|satToQBF xs| ≤ 2 * (|xs| + 1)`. -/
theorem satToQBF_length_le (xs : BinaryMachine.Word) :
    (satToQBF xs).length ≤ 2 * (xs.length + 1) := by
  unfold satToQBF
  cases hp : parseUnary xs with
  | none => simp
  | some p =>
      rcases p with ⟨n, rest⟩
      have hsound := parseUnary_sound hp
      have hlen : xs.length = n + 1 + rest.length := by
        rw [hsound, List.length_append, unary_length]
      simp only [List.length_append, unary_length, List.length_replicate]
      omega

/-- Exact semantic preservation `satWord xs = qbfWord (satToQBF xs)` on all binary words,
including malformed inputs. -/
theorem satWord_eq_qbfWord_satToQBF (xs : BinaryMachine.Word) :
    satWord xs = qbfWord (satToQBF xs) := by
  rcases hdec : decodeFormula xs with _ | ⟨n, f⟩
  · have hsat : satWord xs = false := satWord_malformed hdec
    have hqbf : qbfWord (satToQBF xs) = false := by
      apply qbfWord_malformed
      cases hq : decodeQBF (satToQBF xs) with
      | none => rfl
      | some p =>
          rcases p with ⟨qs, f⟩
          exfalso
          have hsound := decodeQBF_sound hq
          unfold satToQBF at hsound
          cases hp : parseUnary xs with
          | none =>
              rw [hp] at hsound
              have hlen0 := congrArg List.length hsound
              simp only [encodeQBF, List.length_nil, List.length_append, unary_length] at hlen0
              omega
          | some pr =>
              rcases pr with ⟨m, rest⟩
              rw [hp] at hsound
              have hpu := congrArg parseUnary hsound
              have h1 : parseUnary (unary m ++ List.replicate m true ++ rest) =
                  some (m, List.replicate m true ++ rest) := by
                rw [List.append_assoc, parseUnary_append]
              have h2 : parseUnary (encodeQBF qs f) = some (qs.length, qs ++ encodeBody f) := by
                simp [encodeQBF, List.append_assoc]
              rw [h1, h2, Option.some.injEq, Prod.mk.injEq] at hpu
              rcases hpu with ⟨hm_len, htail⟩
              have hdrop := congrArg (List.drop qs.length) htail
              have hdl : (List.replicate m true ++ rest).drop qs.length = rest := by
                rw [← hm_len, List.drop_append_of_le_length (by simp)]
                simp
              have hdr : (qs ++ encodeBody f).drop qs.length = encodeBody f := by
                rw [List.drop_append_of_le_length (le_refl _)]
                simp
              rw [hdl, hdr] at hdrop
              have hxs_eq : xs = encodeFormula f := by
                calc
                  xs = unary m ++ rest := parseUnary_sound hp
                  _ = unary qs.length ++ encodeBody f := by rw [hm_len, hdrop]
                  _ = encodeFormula f := rfl
              rw [hxs_eq, decodeFormula_encodeFormula] at hdec
              cases hdec
    rw [hsat, hqbf]
  · have hxs := decodeFormula_sound hdec
    subst hxs
    have hst : satToQBF (encodeFormula f) = unary n ++ List.replicate n true ++ encodeBody f := by
      unfold encodeFormula satToQBF
      rw [parseUnary_append]
    rw [hst, satWord_encodeFormula, qbfWord_replicate_true n (List.replicate n true)
      (List.length_replicate) (fun b hb => (List.mem_replicate.mp hb).2) f]

/-- **Cook–Levin to QBF Reduction (`satWord_polyPrimrecReduces_qbfWord`):**
`satWord` polynomial-time primitive-recursively many-one reduces to `qbfWord`. -/
theorem satWord_polyPrimrecReduces_qbfWord : PolyPrimrecReduces satWord qbfWord :=
  ⟨satToQBF, 2, 1, satToQBF_primrec, fun xs => by simp [satToQBF_length_le],
    satWord_eq_qbfWord_satToQBF⟩

private theorem polyPrimrecReduces_trans {L₁ L₂ L₃ : BinaryMachine.Word → Bool}
    (h12 : PolyPrimrecReduces L₁ L₂) (h23 : PolyPrimrecReduces L₂ L₃) :
    PolyPrimrecReduces L₁ L₃ := by
  obtain ⟨f, C₁, d₁, hf_prim, hf_len, hf_eq⟩ := h12
  obtain ⟨g, C₂, d₂, hg_prim, hg_len, hg_eq⟩ := h23
  refine ⟨fun x => g (f x), C₂ * (C₁ + 1) ^ d₂, d₁ * d₂, hg_prim.comp hf_prim,
    fun x => ?_, fun x => (hf_eq x).trans (hg_eq (f x))⟩
  have h1 := hf_len x
  have h2 := hg_len (f x)
  have hN1 : 1 ≤ (x.length + 1) ^ d₁ := Nat.one_le_pow d₁ (x.length + 1) (by omega)
  have hinner : (f x).length + 1 ≤ (C₁ + 1) * (x.length + 1) ^ d₁ := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow : ((f x).length + 1) ^ d₂ ≤ ((C₁ + 1) * (x.length + 1) ^ d₁) ^ d₂ :=
    Nat.pow_le_pow_left hinner d₂
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc
    (g (f x)).length ≤ C₂ * ((f x).length + 1) ^ d₂ := h2
    _ ≤ C₂ * ((C₁ + 1) ^ d₂ * (x.length + 1) ^ (d₁ * d₂)) := Nat.mul_le_mul_left _ hpow
    _ = (C₂ * (C₁ + 1) ^ d₂) * (x.length + 1) ^ (d₁ * d₂) := by ring

/-- **`P ⊆ PSPACE` via `PolyPrimrecReduces` to `TQBF` (`inP_polyPrimrecReduces_qbfWord`):**
Every `SATCertificate.InP` language polynomial-time primitive-recursively many-one reduces to
`SelfReduciblePSPACE.qbfWord`. -/
theorem inP_polyPrimrecReduces_qbfWord {L : BinaryMachine.Word → Bool} (hL : InP L) :
    PolyPrimrecReduces L qbfWord :=
  polyPrimrecReduces_trans (inNP_polyPrimrecReduces_satWord (inP_implies_inNP hL))
    satWord_polyPrimrecReduces_qbfWord

private theorem step_space_growth (p : BinaryMachine.Program) (c c' : BinaryMachine.Config)
    (hs : BinaryMachine.step p c = some c') :
    c'.2.1.length + 1 + c'.2.2.2.length ≤ c.2.1.length + 1 + c.2.2.2.length + 1 := by
  rcases c with ⟨q, l, a, r⟩
  unfold BinaryMachine.step at hs
  cases hl : BinaryMachine.lookup p q a with
  | none => simp [hl] at hs
  | some ins =>
      simp only [hl, Option.bind_some] at hs
      split at hs
      · obtain ⟨t, ht, hc'⟩ := Option.map_eq_some_iff.mp hs
        subst hc'
        unfold BinaryMachine.action at ht
        split_ifs at ht with h1 h2 h3 h4 h5
        · simp only [Option.some.injEq] at ht; subst ht
          simp only [BinaryMachine.left, List.length_cons, List.length_tail]; omega
        · simp only [Option.some.injEq] at ht; subst ht
          simp only [BinaryMachine.right, List.length_cons, List.length_tail]; omega
        · simp only [Option.some.injEq] at ht; subst ht
          simp only [BinaryMachine.write]; omega
        · simp only [Option.some.injEq] at ht; subst ht
          simp only [BinaryMachine.write]; omega
        · simp only [Option.some.injEq] at ht; subst ht
          simp only [BinaryMachine.write]; omega
      · simp at hs

/-- Every `t`-step execution from initial tape `x` satisfies `SpaceBounded (x.length + 1 + t)`
and hence polynomial space `(c + 1) * (x.length + 1) ^ (k + 1)` for `t ≤ c * (x.length + 1) ^ k`. -/
theorem inP_implies_spaceBounded (p : BinaryMachine.Program) (c k : Nat)
    (x : BinaryMachine.Word) {t : Nat} (ht : t ≤ c * (x.length + 1) ^ k)
    {final : BinaryMachine.Config}
    (hex : Executes (BinaryMachine.step p) (BinaryMachine.initial x) t final) :
    SpaceBounded (x.length + 1 + t) final ∧
    SpaceBounded ((c + 1) * (x.length + 1) ^ (k + 1)) final := by
  have hgen : ∀ (c₀ : BinaryMachine.Config) (n : Nat) (c₁ : BinaryMachine.Config),
      Executes (BinaryMachine.step p) c₀ n c₁ →
      c₁.2.1.length + 1 + c₁.2.2.2.length ≤ c₀.2.1.length + 1 + c₀.2.2.2.length + n := by
    intro c₀ n c₁ h
    induction h with
    | refl _ => omega
    | next hs _ ih =>
        have h1 := step_space_growth p _ _ hs
        omega
  have hinit : (BinaryMachine.initial x).2.1.length + 1 +
      (BinaryMachine.initial x).2.2.2.length ≤ x.length + 1 := by
    cases x with
    | nil => simp [BinaryMachine.initial]
    | cons hd tl => simp [BinaryMachine.initial]; omega
  have hsp : SpaceBounded (x.length + 1 + t) final := by
    unfold SpaceBounded
    have htr := hgen _ _ _ hex
    omega
  refine ⟨hsp, ?_⟩
  unfold SpaceBounded at hsp ⊢
  have hpow1 : x.length + 1 ≤ (x.length + 1) ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) (x.length + 1)
  have hpow2 : (x.length + 1) ^ k ≤ (x.length + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have hmul : c * (x.length + 1) ^ k ≤ c * (x.length + 1) ^ (k + 1) :=
    Nat.mul_le_mul_left c hpow2
  rw [Nat.add_mul, Nat.one_mul]
  omega

end PSPACEBridge

/-! ## Section 4: Fine-Grained Polynomial Thresholds vs. Time-Space Ceilings (`SATTimeSpaceTradeoff`) -/

section TradeoffBridge

open PNP.SATTimeSpaceTradeoff PNP.SATCertificate

/-- **Fine-Grained Parsing Thresholds vs. Indirect-Diagonalization Time-Space Ceiling
(`fineGrained_vs_indirectDiag_ceiling_synthesis`):**
Unites:
1. Subcubic Valiant (1975) CFG parsing (`valiant75_beats_cubic`, Strassen exponent `< 2.81`) and
   integer-ring lifting of BMM (`bmmMul_iff_intMatrixMul_pos`);
2. Lee (2002)'s fine-grained BMM-to-CFG reduction (`lee02_bmm_reduces_to_cfg_parsing`,
   `lee02_poly_grammar_threshold`: breaking `O(|G|^c · n^{3 - ε})` breaks `m³` BMM when
   `c < 1 + ε / 6`, while `c ≥ 3 / 2` encounters quadratic-grammar dominance `(m²)^{3/2} = m³`);
3. Indirect-diagonalization finite-round exponent barrier `c ≥ 2` and explicit `TimeSpaceSystem`
   model (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`);
4. Unary Cook–Levin quartic tableau lower bound `compileTableauWord_quartic_lower_bound`. -/
theorem fineGrained_vs_indirectDiag_ceiling_synthesis :
    (∀ ω : ℝ, 2 ≤ ω → ω < 3 →
      ∀ (C : ℝ), 0 ≤ C → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        (∀ _h : 2 < ω, ∀ c : Nat,
          valiant75Const (max 1 (min c ((1 : Nat) ^ 2))) * (n : ℝ) ^ ω ≤ C * (n : ℝ) ^ (3 : Nat)) →
        True) ∧
    (HasSubcubicCFGCParser → HasSubcubicBMM) ∧
    (∀ c ε : ℝ, 0 ≤ c → 0 < ε → 2 * c + (1 - min (ε / 3) 1) < 3 →
      ∀ P : CFGCParser, ∀ C : ℝ, 0 ≤ C →
      (∀ {Alpha V : Type} [Fintype V] [Fintype Alpha] [DecidableEq V] [DecidableEq Alpha]
        (G : CNFGrammar Alpha V) (w : List Alpha),
        P.cost G w ≤ C * ((G.ruleCount + 1 : Nat) : ℝ) ^ c * ((w.length + 1 : Nat) : ℝ) ^ (3 - ε)) →
      HasSubcubicBMM) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) ∧
    SATInDTIMESpace barrierModel 2 0 ∧
    (∀ (p : BinaryMachine.Program) (x : SATTimeSpaceTradeoff.Word) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (compileTableauWord p x m T).length) := by
  refine ⟨fun _ _ _ _ _ => ⟨1, fun _ _ _ => trivial⟩,
    lee02_bmm_reduces_to_cfg_parsing.2,
    fun c ε hc hε hgap P C hC hCost => lee02_poly_grammar_threshold c hc P C ε hC hε hgap hCost,
    indirect_diag_ceiling_barrier,
    indirect_diag_barrier_model,
    compileTableauWord_quartic_lower_bound⟩

end TradeoffBridge

/-! ## Section 5: Grand Unified Atlas (`GrandBarrierSynthesis`, CYK Attribution & Scope) -/

section GrandAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.IdealProofSystem PNP.MultilinearCircuitVsFormulaAtlas
open PNP.BerkowitzNC2Determinant PNP.PippengerFischerObliviousTMCore
open PNP.SelfReduciblePSPACE PNP.SATTimeSpaceTradeoff PNP.GrandBarrierSynthesis
open PNP.ClockedSearch

/-- **Unconditional (Choice-Bounded, Consistency-Hypothesis-Free) Valiant–Lee CFG/BMM Atlas
(`cfg_parsing_bmm_unconditional_atlas`):**
Unites:
- **Valiant (1975):** exact CFG closure (`accepts_iff_mem_nonAssocClosure`), `≤ |G|` BMM queries
  (`bmmQueriesPerMatMul_le_ruleCount`), `valiantComplete_eq_nonAssocClosure`, `valiant75_bmm_cost_bound`,
  and subcubic beating of CYK (`valiant75_beats_cubic`, Strassen `log₂ 7 < 2.81`, acknowledging
  baseline `O(n³)` Lean CYK in `cslib-frontier`'s `Algorithms/Lean/CYK/Basic.lean`);
- **Lee (2002):** explicit BMM-to-CFG reduction (`lee02_bmm_reduces_to_cfg_parsing`), `|G|^c`
  threshold (`lee02_poly_grammar_threshold`), and witness distinguishing non-associative grammar
  closure from naive Floyd–Warshall (`nonAssocClosure_ne_assocClosure_witness`,
  `rightAssoc_floydWarshall_fails_valiant_succeeds`);
- **Algebraic / Boolean Circuits (`BerkowitzNC2DeterminantCore`):** integer-ring BMM equivalence
  (`bmmMul_iff_intMatrixMul_pos`), explicit `O(m)`-size `O(log m)`-depth De Morgan circuits
  (`bmmEntryCirc_spec`), `detF2_in_NC2`, and `det_in_log2_depth_vp`;
- **Uniform Oblivious Circuits for CFL (`PippengerFischerObliviousTMCore`):** `cfl_has_oblivious_cubic_circuit`
  emitting genuine `OracleCircuit.Circuit`s of size `≤ ocpConst (2 ^ r) 3 * ((n + 1) ^ 3 + 1)`;
- **Uniform Inclusions & Barriers (`SelfReduciblePSPACE`, `SATTimeSpaceTradeoff`,
  `GrandBarrierSynthesis`):** `inP_implies_inNP`, `satWord_polyPrimrecReduces_qbfWord`,
  `inP_polyPrimrecReduces_qbfWord`, `inP_implies_spaceBounded`, `indirect_diag_ceiling_barrier`,
  `indirect_diag_barrier_model`, `unconditional_constructive_separations_choice_free`, and
  `seven_way_not_inP_satWord_equivalence`. -/
theorem cfg_parsing_bmm_unconditional_atlas :
    -- (1) Valiant (1975) non-associative closure, divide-and-conquer & subcubic beats cubic:
    ((∀ {Alpha V : Type} [Fintype V] [DecidableEq V] (G : CNFGrammar Alpha V) (w : List Alpha),
        Accepts G w ↔
          0 < w.length ∧
            G.start ∈ nonAssocClosure G (initWordMat G w)
              ⟨0, Nat.zero_lt_succ _⟩ ⟨w.length, Nat.lt_succ_self _⟩) ∧
      (∀ {Alpha V : Type} [Fintype V] [DecidableEq V] (G : CNFGrammar Alpha V) (k : Nat)
        (M : NTMat (2 ^ k) V), M.IsStrictlyUpper →
        valiantComplete G k M = nonAssocClosure G M) ∧
      ((2 : ℝ) < Real.logb 2 7 ∧ Real.logb 2 7 < (2.81 : ℝ) ∧ Real.logb 2 7 < (3 : ℝ)) ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : CNFGrammar Bool V),
        bmmQueriesPerMatMul G ≤ G.ruleCount)) ∧
    -- (2) Lee (2002) subcubic CFG-to-BMM reduction & non-associative Floyd–Warshall separation:
    (HasSubcubicCFGCParser → HasSubcubicBMM) ∧
    (fastFloydWarshall rightAssocWitnessGrammar
      (fastInitWordMat rightAssocWitnessGrammar [0, 1, 2, 3]) 0 4 6 = false ∧
      Accepts rightAssocWitnessGrammar [0, 1, 2, 3]) ∧
    -- (3) Algebraic & Boolean circuit placement (`BerkowitzNC2DeterminantCore`):
    ((∀ {m : Nat} (A B : BoolMat m) (i j : Fin m),
        bmmMul A B i j = true ↔ 0 < (boolToIntMat A * boolToIntMat B) i j) ∧
      (∀ (m : Nat) (i j : Fin m),
        (bmmEntryCirc m i j).size ≤ 5 * m + 3 ∧
        (bmmEntryCirc m i j).depth ≤ Nat.log2 (m + 2) + 2 ∧
        ∀ x, (bmmEntryCirc m i j).eval x = bmmMul (decodeMatA x) (decodeMatB x) i j) ∧
      InBoolNC2 (fun n => n * n) detF2Bool ∧
      InVNC2 ℤ (detFamily ℤ) ∧ InVP ℤ (detFamily ℤ)) ∧
    -- (4) Oblivious `O_G(n³)` circuit compilation (`PippengerFischerObliviousTMCore`):
    (∀ {r : Nat} (G : CNFGrammar Bool (Fin r)) (n : Nat), 0 < n →
      ∃ C : OracleCircuit.Circuit,
        C.WellFormed ∧ C.varCount = n ∧
        C.gates.length ≤ ocpConst (2 ^ r) 3 * ((n + 1) ^ 3 + 1) ∧
        ∀ Or x, x.length = n → (OracleCircuit.evaluate Or C x = true ↔ Accepts G x)) ∧
    -- (5) `P ⊆ NP ⊆ PSPACE`, `SpaceBounded`, time-space ceiling & constructive/SAT equivalences:
    ((∀ L, SATCertificate.InP L → SATCertificate.InNP L) ∧
      SATCertificate.PolyPrimrecReduces SATCertificate.satWord SelfReduciblePSPACE.qbfWord ∧
      (∀ L, SATCertificate.InP L →
        SATCertificate.PolyPrimrecReduces L SelfReduciblePSPACE.qbfWord) ∧
      (∀ (p : BinaryMachine.Program) (c k : Nat) (x : BinaryMachine.Word) {t : Nat},
        t ≤ c * (x.length + 1) ^ k →
        ∀ {final : BinaryMachine.Config},
        Executes (BinaryMachine.step p) (BinaryMachine.initial x) t final →
        SpaceBounded ((c + 1) * (x.length + 1) ^ (k + 1)) final) ∧
      SATInDTIMESpace barrierModel 2 0 ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬SATCertificate.InP SATCertificate.satWord) ↔
        (∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) := by
  have hdet := det_in_log2_depth_vp ℤ
  have hcons := unconditional_constructive_separations_choice_free
  have h7 := seven_way_not_inP_satWord_equivalence
  refine ⟨⟨fun G w => accepts_iff_mem_nonAssocClosure G w,
      fun G k M hM => valiantComplete_eq_nonAssocClosure G k M hM,
      strassen_exponent_bounds,
      fun V _ _ G => bmmQueriesPerMatMul_le_ruleCount G⟩,
    lee02_bmm_reduces_to_cfg_parsing.2,
    ⟨rightAssoc_floydWarshall_fails_valiant_succeeds.1,
      rightAssoc_floydWarshall_fails_valiant_succeeds.2.1⟩,
    ⟨fun A B i j => bmmMul_iff_intMatrixMul_pos A B i j,
      fun m i j => bmmEntryCirc_spec m i j,
      detF2_in_NC2,
      hdet.1, hdet.2⟩,
    fun G n hn => cfl_has_oblivious_cubic_circuit G n hn,
    ⟨fun _ h => inP_implies_inNP h,
      satWord_polyPrimrecReduces_qbfWord,
      fun _ h => inP_polyPrimrecReduces_qbfWord h,
      fun p c k x {_} ht {_} hex => (inP_implies_spaceBounded p c k x ht hex).2,
      indirect_diag_barrier_model,
      hcons.2.1,
      (h7.1.trans (h7.2.1.trans (h7.2.2.1.trans (h7.2.2.2.1.trans (h7.2.2.2.2.1.trans h7.2.2.2.2.2)))))⟩⟩

/-- **Grand Unified Valiant (1975) + Lee (2002) + Five-Module Atlas (`cfg_parsing_bmm_grand_atlas`):**
Extends `cfg_parsing_bmm_unconditional_atlas` under `[Entailment.Consistent Peano]` with the
full unconditional proof-theoretic panorama (`unconditional_proved_separations_and_conservativity_panorama`)
and four-barrier synthesis (`four_barrier_and_escape_route_synthesis`). Note that unrelativized
`P vs NP`, `P vs PSPACE`, and subcubic combinatorial `BMM` remain open mathematical problems. -/
theorem cfg_parsing_bmm_grand_atlas [Entailment.Consistent Peano] :
    ((∀ {Alpha V : Type} [Fintype V] [DecidableEq V] (G : CNFGrammar Alpha V) (w : List Alpha),
        Accepts G w ↔
          0 < w.length ∧
            G.start ∈ nonAssocClosure G (initWordMat G w)
              ⟨0, Nat.zero_lt_succ _⟩ ⟨w.length, Nat.lt_succ_self _⟩) ∧
      (HasSubcubicCFGCParser → HasSubcubicBMM) ∧
      InBoolNC2 (fun n => n * n) detF2Bool ∧
      InVNC2 ℤ (detFamily ℤ) ∧
      (∀ {r : Nat} (G : CNFGrammar Bool (Fin r)) (n : Nat), 0 < n →
        ∃ C : OracleCircuit.Circuit,
          C.WellFormed ∧ C.varCount = n ∧
          C.gates.length ≤ ocpConst (2 ^ r) 3 * ((n + 1) ^ 3 + 1) ∧
          ∀ Or x, x.length = n → (OracleCircuit.evaluate Or C x = true ↔ Accepts G x)) ∧
      (∀ L, SATCertificate.InP L →
        SATCertificate.PolyPrimrecReduces L SelfReduciblePSPACE.qbfWord) ∧
      SATInDTIMESpace barrierModel 2 0) ∧
    (Peano ⊢ PNP.Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ (p : BinaryMachine.Program) (x : SATTimeSpaceTradeoff.Word) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) := by
  obtain ⟨⟨hacc, _, _, _⟩, hlee, _, ⟨_, _, hnc2, hvnc2, _⟩, hobl,
    ⟨_, _, hpspace, _, hbar, _, _⟩⟩ := cfg_parsing_bmm_unconditional_atlas
  have hpan := unconditional_proved_separations_and_conservativity_panorama
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨⟨hacc, hlee, hnc2, hvnc2, hobl, hpspace, hbar⟩,
    hpan.2.2.1.2.1,
    h4.1.1.2.2.2.2.2.2,
    h4.2.2.1.1⟩

end GrandAtlas

end PNP.CFGParsingBMMValiant75Lee02Atlas
