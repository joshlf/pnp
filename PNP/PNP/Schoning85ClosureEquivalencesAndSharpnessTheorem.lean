/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Schoning85NPInterCoNPCharacterizationCore

/-!
# Schöning (1985): Completeness, Universal `NP` Helper, Turing Closure, Equivalences, & Sharpness

This module completes Uwe Schöning's (1985, *Theor. Comput. Sci.* 40:57–66,
`doi:10.1016/0304-3975(85)90158-6`) theory of robust oracle machines and helping:

1. **Prefix-Witness Self-Checking Robust Machines (Flagship Theorems 1B & 2B):**
   - `schoning85_np_inter_conp_subset_phelp`, `schoning85_np_subset_p1help`,
   - `schoning85_union_phelp_eq_np_inter_conp`, `schoning85_union_p1help_eq_np`.
2. **Universal `NP` Helper Oracle (`U_NP ∈ InNP`):**
   - `schoning85_phelp_universal_np_eq_np_inter_conp` and `schoning85_p1help_universal_np_eq_np`.
3. **Flagship Theorem 3 (`P_help(H)` Closure under `≤_T^p`, Boolean Ops, & Transitivity):**
   - `schoning85_phelp_closed_turing`, `inPHelp_union`, `inPHelp_inter`, `inPHelp_symmDiff`,
     `inPHelp_trans`.
4. **Exact Structural Equivalences & Sharpness Theorems:**
   - `schoning85_p_eq_np_inter_conp_iff_no_helping`, `schoning85_p_eq_np_iff_no_1helping`,
     `schoning85_np_eq_conp_iff_help_eq_1help`,
   - `nonrobust_escapes_while_robust_bounded`, `lying_oracle_forces_fallback_steps`,
   - Exhaustive kernel-checked `decide` witnesses over all truth-table oracles.
-/

namespace Schoning85

private theorem getD_set_self' {l : List Word} {r : Nat} {w : Word} (hr : r < l.length) :
    (l.set r w).getD r [] = w := by
  simp [List.getD_eq_getElem?_getD, hr]

private theorem getD_set_ne' {l : List Word} {r₁ r₂ : Nat} {w : Word} (hne : r₁ ≠ r₂) :
    (l.set r₁ w).getD r₂ [] = l.getD r₂ [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem regs_eq_of_getD' {l₁ l₂ : List Word} (hlen : l₁.length = l₂.length)
    (hget : ∀ i, l₁.getD i [] = l₂.getD i []) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h := hget i
  simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using h

private theorem getD_set_ite (l : List Word) (r i : Nat) (w : Word) :
    (l.set r w).getD i [] = if i = r ∧ r < l.length then w else l.getD i [] := by
  by_cases hir : i = r
  · subst hir
    by_cases hr : i < l.length
    · rw [getD_set_self' hr]; simp [hr]
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hr)]; simp [hr]
  · rw [getD_set_ne' (Ne.symm hir)]; simp [hir]

/-! ### Section 3: Flagship Theorems 1B & 2B — Self-Checking Robust Machines & Exact Completeness -/

/-- Relocate a query-free instruction block by `off`, clamping out-of-range jumps to `rejPC`
    and guarding register indices `> numRegs`. -/
def shiftPCInstr (numRegs off len rejPC : Nat) : Instr → Instr
  | .halt b => .halt b
  | .jump n => .jump (if n < len then off + n else rejPC)
  | .push r b n =>
    let tgt := if n < len then off + n else rejPC
    if r ≤ numRegs then .push r b tgt else .jump tgt
  | .popBranch r e f t =>
    let te := if e < len then off + e else rejPC
    let tf := if f < len then off + f else rejPC
    let tt := if t < len then off + t else rejPC
    if r ≤ numRegs then .popBranch r te tf tt else .jump te
  | .query r f t =>
    .query r (if f < len then off + f else rejPC) (if t < len then off + t else rejPC)

/-- Three-way oracle dispatcher for `composeOracle`:
    `false :: q` queries the real oracle `A` on `q`;
    `true :: false :: z` runs query-free verifier `V_yes` on `z`;
    `true :: true :: z` runs query-free verifier `V_no` on `z`. -/
def dispatchOracle (V_yes V_no : OracleMachine) : OracleMachine where
  numRegs := max V_yes.numRegs V_no.numRegs
  code :=
    let pcY := if 0 < V_yes.code.length then 5 else 3
    let pcN := if 0 < V_no.code.length then 5 + V_yes.code.length else 3
    [.popBranch 0 3 1 2, .query 0 3 4, .popBranch 0 3 pcY pcN, .halt false, .halt true] ++
      V_yes.code.map (shiftPCInstr V_yes.numRegs 5 V_yes.code.length 3) ++
      V_no.code.map (shiftPCInstr V_no.numRegs (5 + V_yes.code.length) V_no.code.length 3)

private theorem shiftPC_sim (V C : OracleMachine) (hqf : QueryFree V) (off rejPC : Nat)
    (hrej : C.code[rejPC]? = some (.halt false))
    (hslice : CodeSlice C off (V.code.map (shiftPCInstr V.numRegs off V.code.length rejPC)))
    (A : Word → Bool) :
    ∀ t pc regsV regsC ans tr,
      regsV.length = V.numRegs + 1 →
      V.numRegs + 1 ≤ regsC.length →
      (∀ r ≤ V.numRegs, regsC.getD r [] = regsV.getD r []) →
      runFrom V (fun _ => false) t ⟨pc, regsV, []⟩ = some (ans, tr) →
      runFrom C A t ⟨if pc < V.code.length then off + pc else rejPC, regsC, []⟩ = some (ans, []) := by
  intro t; induction t with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro pc regsV regsC ans tr hlenV hlenC hag hrun
    by_cases hpc : pc < V.code.length
    · simp only [hpc, ↓reduceIte]
      have hgetC : C.code[off + pc]? = some (shiftPCInstr V.numRegs off V.code.length rejPC V.code[pc]) := by
        simpa [hpc] using hslice pc (by simpa using hpc)
      simp only [runFrom, stepConfig, List.getElem?_eq_getElem hpc] at hrun
      cases hinstr : V.code[pc] with
      | halt b =>
        rw [hinstr] at hrun; dsimp only at hrun; injection hrun with hp
        have hb : b = ans := (Prod.mk.inj hp).1; subst hb
        simp [runFrom, stepConfig, hgetC, hinstr, shiftPCInstr]
      | jump n =>
        rw [hinstr] at hrun; dsimp only at hrun
        rw [runFrom, stepConfig, hgetC, hinstr]; dsimp only [shiftPCInstr]
        exact ih n regsV regsC ans tr hlenV hlenC hag hrun
      | push r bv n =>
        rw [hinstr] at hrun; dsimp only at hrun
        rw [runFrom, stepConfig, hgetC, hinstr]; dsimp only [shiftPCInstr]
        by_cases hrm : r ≤ V.numRegs
        · simp only [hrm, ↓reduceIte]; rw [hag r hrm]
          refine ih n (regsV.set r (bv :: regsV.getD r [])) (regsC.set r (bv :: regsV.getD r []))
            ans tr (by simp [hlenV]) (by simp [hlenC]) (fun i hi => ?_) hrun
          by_cases hir : i = r
          · subst hir; rw [getD_set_self' (by omega), getD_set_self' (by omega)]
          · rw [getD_set_ne' (Ne.symm hir), getD_set_ne' (Ne.symm hir)]; exact hag i hi
        · simp only [hrm, ↓reduceIte]
          rw [List.set_eq_of_length_le (by omega)] at hrun
          exact ih n regsV regsC ans tr hlenV hlenC hag hrun
      | popBranch r e f t =>
        rw [hinstr] at hrun; dsimp only at hrun
        rw [runFrom, stepConfig, hgetC, hinstr]; dsimp only [shiftPCInstr]
        by_cases hrm : r ≤ V.numRegs
        · simp only [hrm, ↓reduceIte]; rw [hag r hrm]
          cases hrg : regsV.getD r [] with
          | nil =>
            rw [hrg] at hrun; exact ih e regsV regsC ans tr hlenV hlenC hag hrun
          | cons bv restR =>
            rw [hrg] at hrun
            have hag' : ∀ i ≤ V.numRegs,
              (regsC.set r restR).getD i [] = (regsV.set r restR).getD i [] := fun i hi => by
              by_cases hir : i = r
              · subst hir; rw [getD_set_self' (by omega), getD_set_self' (by omega)]
              · rw [getD_set_ne' (Ne.symm hir), getD_set_ne' (Ne.symm hir)]; exact hag i hi
            cases bv
            · exact ih f (regsV.set r restR) (regsC.set r restR) ans tr (by simp [hlenV]) (by simp [hlenC]) hag' hrun
            · exact ih t (regsV.set r restR) (regsC.set r restR) ans tr (by simp [hlenV]) (by simp [hlenC]) hag' hrun
        · simp only [hrm, ↓reduceIte]
          have hnil : regsV.getD r [] = [] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : regsV.length ≤ r)]
          rw [hnil] at hrun; exact ih e regsV regsC ans tr hlenV hlenC hag hrun
      | query r f t =>
        have hmem : V.code[pc] ∈ V.code := List.getElem_mem hpc
        have hf := hqf _ hmem; rw [hinstr] at hf; exact False.elim hf
    · simp only [hpc, ↓reduceIte]
      simp only [runFrom, stepConfig, List.getElem?_eq_none (Nat.le_of_not_lt hpc)] at hrun
      injection hrun with hp
      have hf : false = ans := (Prod.mk.inj hp).1; subst hf
      simp [runFrom, stepConfig, hrej]

/-- Semantic oracle function realized by `dispatchOracle` given clocked verifiers `V_yes` and `V_no`. -/
noncomputable def dispatchFun (V_yes V_no : OracleMachine) (cY dY cN dN : Nat)
    (A : Word → Bool) : Word → Bool
  | false :: q => A q
  | true :: false :: z =>
    @decide (AcceptsIn V_yes (fun _ => false) z (polyBound cY dY z.length) true) (Classical.dec _)
  | true :: true :: z =>
    @decide (AcceptsIn V_no (fun _ => false) z (polyBound cN dN z.length) true) (Classical.dec _)
  | _ => false

private theorem dispatchOracle_spec {V_yes V_no : OracleMachine} {cY dY cN dN : Nat}
    (hqfY : QueryFree V_yes) (hqfN : QueryFree V_no)
    (hTotY : ∀ z, ∃ b, AcceptsIn V_yes (fun _ => false) z (polyBound cY dY z.length) b)
    (hTotN : ∀ z, ∃ b, AcceptsIn V_no (fun _ => false) z (polyBound cN dN z.length) b) :
    ∃ cD dD, ∀ (A : Word → Bool) (q : Word),
      AcceptsIn (dispatchOracle V_yes V_no) A q (polyBound cD dD q.length)
        (dispatchFun V_yes V_no cY dY cN dN A q) := by
  obtain ⟨c1, d1, h1⟩ := polyBound_add_exists cY dY cN dN
  obtain ⟨cD, dD, hD⟩ := polyBound_add_exists c1 d1 5 0
  let C := dispatchOracle V_yes V_no
  have hs := codeSlice_self C
  have hs' : CodeSlice C 0
      ([.popBranch 0 3 1 2, .query 0 3 4, .popBranch 0 3
        (if 0 < V_yes.code.length then 5 else 3) (if 0 < V_no.code.length then 5 + V_yes.code.length else 3),
        .halt false, .halt true] ++
      V_yes.code.map (shiftPCInstr V_yes.numRegs 5 V_yes.code.length 3) ++
      V_no.code.map (shiftPCInstr V_no.numRegs (5 + V_yes.code.length) V_no.code.length 3)) := hs
  have h0 := hs'.left.left 0 (by simp); have h1c := hs'.left.left 1 (by simp)
  have h2c := hs'.left.left 2 (by simp); have h3c := hs'.left.left 3 (by simp)
  have h4c := hs'.left.left 4 (by simp)
  simp only [Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1c h2c h3c h4c
  have hsY : CodeSlice C 5 (V_yes.code.map (shiftPCInstr V_yes.numRegs 5 V_yes.code.length 3)) := by
    have h := hs'.left.right; simpa using h
  have hsN : CodeSlice C (5 + V_yes.code.length)
      (V_no.code.map (shiftPCInstr V_no.numRegs (5 + V_yes.code.length) V_no.code.length 3)) := by
    have h := hs'.right
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at h
    rwa [show 0 + (0 + 1 + 1 + 1 + 1 + 1 + V_yes.code.length) = 5 + V_yes.code.length by omega] at h
  have hagree_init : ∀ (V : OracleMachine) (b : Bool) (z : Word), V.numRegs ≤ C.numRegs →
      ∀ r ≤ V.numRegs, (((initConfig C (true :: b :: z)).regs.set 0 (b :: z)).set 0 z).getD r [] =
        (initConfig V z).regs.getD r [] := by
    intro V b z hle r hr; cases r with
    | zero => simp [initConfig]
    | succ m =>
      rw [getD_set_ne' (by omega), getD_set_ne' (by omega)]
      simp only [initConfig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      have hm : m < V.numRegs := by omega
      have hmc : m < C.numRegs := by omega
      simp [hm, hmc]
  refine ⟨cD, dD, fun A q => ?_⟩
  have h5 : 5 ≤ polyBound 5 0 q.length := by unfold polyBound; simp
  have hD' : polyBound cY dY q.length + polyBound cN dN q.length + 5 ≤ polyBound cD dD q.length := by
    have := h1 q.length; have := hD q.length; omega
  match q with
  | [] =>
    refine ⟨[], runWithTrace_mono C A [] (by omega : 2 ≤ _) ?_⟩
    change runFrom C A 2 (initConfig C []) = some (false, [])
    simp [runFrom, stepConfig, initConfig, h0, h3c]
  | false :: rest =>
    refine ⟨[(rest, A rest)], runWithTrace_mono C A (false :: rest) (by omega : 3 ≤ _) ?_⟩
    change runFrom C A 3 (initConfig C (false :: rest)) = some (A rest, [(rest, A rest)])
    cases hA : A rest <;> simp [runFrom, stepConfig, initConfig, h0, h1c, h3c, h4c, hA]
  | [true] =>
    refine ⟨[], runWithTrace_mono C A [true] (by omega : 3 ≤ _) ?_⟩
    change runFrom C A 3 (initConfig C [true]) = some (false, [])
    simp [runFrom, stepConfig, initConfig, h0, h2c, h3c]
  | true :: false :: z =>
    obtain ⟨b, tr, hrun⟩ := hTotY z
    have hbEq : b = dispatchFun V_yes V_no cY dY cN dN A (true :: false :: z) := by
      simp only [dispatchFun]; by_cases hacc : AcceptsIn V_yes (fun _ => false) z (polyBound cY dY z.length) true
      · simp only [hacc, decide_true]; obtain ⟨tr', h'⟩ := hacc
        exact (Prod.mk.inj (runWithTrace_unique V_yes (fun _ => false) z hrun h')).1
      · simp only [hacc, decide_false]; cases b
        · rfl
        · exact False.elim (hacc ⟨tr, hrun⟩)
    rw [← hbEq]
    have hsim := shiftPC_sim V_yes C hqfY 5 3 h3c hsY A (polyBound cY dY z.length) 0
      (initConfig V_yes z).regs (((initConfig C (true :: false :: z)).regs.set 0 (false :: z)).set 0 z)
      b tr (by simp [initConfig]) (by simp [initConfig, C, dispatchOracle])
      (hagree_init V_yes false z (by simp [C, dispatchOracle])) hrun
    have hstep0 : stepConfig C A (initConfig C (true :: false :: z)) =
        .running ⟨2, (initConfig C (true :: false :: z)).regs.set 0 (false :: z), []⟩ := by
      simp [stepConfig, initConfig, h0]
    have hstep1 : stepConfig C A ⟨2, (initConfig C (true :: false :: z)).regs.set 0 (false :: z), []⟩ =
        .running ⟨if 0 < V_yes.code.length then 5 else 3,
          ((initConfig C (true :: false :: z)).regs.set 0 (false :: z)).set 0 z, []⟩ := by
      simp [stepConfig, initConfig, h2c]
    have htot : runWithTrace C A (true :: false :: z) (polyBound cY dY z.length + 2) = some (b, []) := by
      simp only [runWithTrace, runFrom, hstep0, hstep1]; exact hsim
    have hmono : polyBound cY dY z.length + 2 ≤ polyBound cD dD (true :: false :: z).length := by
      have := polyBound_mono cY dY (show z.length ≤ (true :: false :: z).length by simp; omega); omega
    exact ⟨[], runWithTrace_mono C A _ hmono htot⟩
  | true :: true :: z =>
    obtain ⟨b, tr, hrun⟩ := hTotN z
    have hbEq : b = dispatchFun V_yes V_no cY dY cN dN A (true :: true :: z) := by
      simp only [dispatchFun]; by_cases hacc : AcceptsIn V_no (fun _ => false) z (polyBound cN dN z.length) true
      · simp only [hacc, decide_true]; obtain ⟨tr', h'⟩ := hacc
        exact (Prod.mk.inj (runWithTrace_unique V_no (fun _ => false) z hrun h')).1
      · simp only [hacc, decide_false]; cases b
        · rfl
        · exact False.elim (hacc ⟨tr, hrun⟩)
    rw [← hbEq]
    have hsim := shiftPC_sim V_no C hqfN (5 + V_yes.code.length) 3 h3c hsN A (polyBound cN dN z.length) 0
      (initConfig V_no z).regs (((initConfig C (true :: true :: z)).regs.set 0 (true :: z)).set 0 z)
      b tr (by simp [initConfig]) (by simp [initConfig, C, dispatchOracle])
      (hagree_init V_no true z (by simp [C, dispatchOracle])) hrun
    have hstep0 : stepConfig C A (initConfig C (true :: true :: z)) =
        .running ⟨2, (initConfig C (true :: true :: z)).regs.set 0 (true :: z), []⟩ := by
      simp [stepConfig, initConfig, h0]
    have hstep1 : stepConfig C A ⟨2, (initConfig C (true :: true :: z)).regs.set 0 (true :: z), []⟩ =
        .running ⟨if 0 < V_no.code.length then 5 + V_yes.code.length else 3,
          ((initConfig C (true :: true :: z)).regs.set 0 (true :: z)).set 0 z, []⟩ := by
      simp [stepConfig, initConfig, h2c]
    have htot : runWithTrace C A (true :: true :: z) (polyBound cN dN z.length + 2) = some (b, []) := by
      simp only [runWithTrace, runFrom, hstep0, hstep1]; exact hsim
    have hmono : polyBound cN dN z.length + 2 ≤ polyBound cD dD (true :: true :: z).length := by
      have := polyBound_mono cN dN (show z.length ≤ (true :: true :: z).length by simp; omega); omega
    exact ⟨[], runWithTrace_mono C A _ hmono htot⟩

/-- Shortlex successor on bitstrings (LSB-first): bijectively enumerates every word of length `≤ m`
    starting from `[]` in `2^(m + 1) - 1` steps. -/
def nextWord : Word → Word
  | [] => [false]
  | false :: tl => true :: tl
  | true :: tl => false :: nextWord tl

/-- LSB-first binary value of a bitstring. -/
def binVal : Word → Nat
  | [] => 0
  | b :: tl => (if b then 1 else 0) + 2 * binVal tl

/-- Bijective shortlex index of a bitstring (`wordIndex [] = 0`, `wordIndex (nextWord w) = wordIndex w + 1`). -/
def wordIndex (w : Word) : Nat := (2 ^ w.length - 1) + binVal w

private theorem binVal_lt (w : Word) : binVal w < 2 ^ w.length := by
  induction w with
  | nil => simp [binVal]
  | cons b tl ih => cases b <;> simp [binVal, Nat.pow_succ] <;> omega

/-- Every call to `nextWord` increments `wordIndex` by exactly `1`. -/
theorem wordIndex_nextWord (w : Word) : wordIndex (nextWord w) = wordIndex w + 1 := by
  induction w with
  | nil => rfl
  | cons b tl ih =>
    cases b
    · simp [wordIndex, nextWord, binVal]; omega
    · simp only [wordIndex, nextWord, binVal, List.length_cons, Nat.pow_succ,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      have h1 : 1 ≤ 2 ^ tl.length := Nat.one_le_pow _ 2 (by omega)
      have h2 : 1 ≤ 2 ^ (nextWord tl).length := Nat.one_le_pow _ 2 (by omega)
      omega

/-- `wordIndex` is injective on `Word`. -/
theorem wordIndex_inj {a b : Word} (h : wordIndex a = wordIndex b) : a = b := by
  have hlen : a.length = b.length := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := binVal_lt a; have h2 : 2 ^ (a.length + 1) ≤ 2 ^ b.length := Nat.pow_le_pow_right (by omega) hlt
      have h3 : 1 ≤ 2 ^ a.length := Nat.one_le_pow _ 2 (by omega)
      unfold wordIndex at h; rw [Nat.pow_succ] at h2; omega
    · have h1 := binVal_lt b; have h2 : 2 ^ (b.length + 1) ≤ 2 ^ a.length := Nat.pow_le_pow_right (by omega) hlt
      have h3 : 1 ≤ 2 ^ b.length := Nat.one_le_pow _ 2 (by omega)
      unfold wordIndex at h; rw [Nat.pow_succ] at h2; omega
  have hbv : binVal a = binVal b := by unfold wordIndex at h; rw [hlen] at h; omega
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons ba ta iha =>
    cases b with
    | nil => simp at hlen
    | cons bb tb =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases ba <;> cases bb <;> simp [binVal] at hbv
      · exact congrArg (false :: ·) (iha (by unfold wordIndex; rw [hlen, hbv]) hlen hbv)
      · omega
      · omega
      · exact congrArg (true :: ·) (iha (by unfold wordIndex; rw [hlen, hbv]) hlen hbv)

private theorem nextWord_length (w : Word) :
    (nextWord w).length = if w.all (· == true) then w.length + 1 else w.length := by
  induction w with
  | nil => rfl
  | cons b tl ih =>
    cases b
    · simp [nextWord]
    · simp only [nextWord, List.length_cons, List.all_cons, beq_self_eq_true, Bool.true_and, ih]
      split <;> omega

/-- Check current witness `rW` (reg `1`) against both `V_yes` and `V_no` via `dispatchOracle`;
    assumes `rDone` (reg `4`) and `rOut` (reg `5`) are empty, and clears `rQ` (reg `3`) and `rT1` (reg `6`). -/
def checkBothProg : Prog :=
  .seq (copyAppend 1 3 6)
    (.seq (encWordProg 0 3 6)
      (.seq (.push 3 false)
        (.seq (.push 3 true)
          (.seq
            (.query 3
              (.seq (.popBranch 3 .skip .skip .skip)
                (.seq (.popBranch 3 .skip .skip .skip)
                  (.seq (.push 3 true)
                    (.seq (.push 3 true)
                      (.query 3 .skip (.push 4 true))))))
              (.seq (.push 4 true) (.push 5 true)))
            (clearReg 3)))))

/-- Advance `rW` (reg `1`) to `nextWord rW`, decrementing `rClk` (reg `2`) by `1` iff `rW` was all `true`s. -/
def nextWordProg : Prog :=
  .seq (.push 7 true)
    (.seq
      (.whileNonEmpty 7
        (.popBranch 1
          (.seq (clearReg 7) (.seq (.push 1 false) (.popBranch 2 .skip .skip .skip)))
          (.seq (clearReg 7) (.push 1 true))
          (.push 6 false)))
      (revMove 6 1))

/-- Full self-checking robust driver `Prog`:
    Phase 1 reconstructs a candidate witness in `polyBound c d |x|` suffix-extension queries,
    self-checking at every step; Phase 2 runs deterministic `nextWordProg` fallback only if
    Phase 1 failed to certify a valid witness. -/
def selfCheckProg (c d : Nat) : Prog :=
  .seq checkBothProg
    (.seq (polyUnaryProg c d 0 2 6 7 8 9 10)
      (.seq
        (.whileNonEmpty 2
          (.seq (.popBranch 2 .skip .skip .skip)
            (.popBranch 4
              (.seq (.push 1 true)
                (.seq (copyAppend 1 3 6)
                  (.seq (encWordProg 0 3 6)
                    (.seq (.push 3 false)
                      (.seq (.query 3 (.seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) .skip)
                        (.seq (clearReg 3) checkBothProg))))))
              (.push 4 true) (.push 4 true))))
        (.popBranch 4
          (.seq (clearReg 1)
            (.seq (polyUnaryProg c d 0 2 6 7 8 9 10)
              (.seq (.push 2 true)
                (.whileNonEmpty 2
                  (.seq (.popBranch 4 checkBothProg (.push 4 true) (.push 4 true))
                    nextWordProg)))))
          (.push 4 true) (.push 4 true))))

/-- Standalone driver `OracleMachine` for `selfCheckProg` (accepts iff reg `5` is non-empty). -/
def selfCheckDriver (c d : Nat) : OracleMachine :=
  progToMachine 11 5 (selfCheckProg c d)

/-- **Self-Checking Robust Oracle Machine** for `(V_yes, V_no)` with witness bound `polyBound c d`:
    composes `selfCheckDriver c d` with `dispatchOracle` over clocked `V_yes` and `V_no`. -/
def selfCheckMachine (V_yes V_no : OracleMachine) (c d : Nat) : OracleMachine :=
  composeOracle (selfCheckDriver c d) (dispatchOracle (clockedMachine V_yes c d) (clockedMachine V_no c d))

/-- Trivially rejecting query-free verifier (used as `V_no` for one-sided helping `P_{1-help}`). -/
def neverAcceptMachine : OracleMachine := ⟨0, [.halt false]⟩

/-- `neverAcceptMachine` is query-free. -/
theorem neverAcceptMachine_queryFree : QueryFree neverAcceptMachine := by
  intro instr h; simp [neverAcceptMachine] at h; subst h; trivial

/-- `neverAcceptMachine` always halts with `false` in `1` step. -/
theorem neverAcceptMachine_run (A : Word → Bool) (z : Word) (t : Nat) (ht : 1 ≤ t) :
    runWithTrace neverAcceptMachine A z t = some (false, []) :=
  runWithTrace_mono neverAcceptMachine A z ht (by simp [runWithTrace, runFrom, stepConfig, initConfig,
    neverAcceptMachine])

private theorem checkBothProg_exec (D : Word → Bool) (regs : List Word)
    (hlen : regs.length = 12) (h3 : regs.getD 3 [] = []) (h4 : regs.getD 4 [] = [])
    (h5 : regs.getD 5 [] = []) (h6 : regs.getD 6 [] = []) :
    let x := regs.getD 0 []; let w := regs.getD 1 []
    let y := D (true :: false :: encPair x w); let n := D (true :: true :: encPair x w)
    ∃ t tr, t ≤ 40 * x.length + 28 * w.length + 40 ∧
      ProgExec D checkBothProg regs
        ((regs.set 4 (if y || n then [true] else [])).set 5 (if y then [true] else [])) t tr := by
  set x := regs.getD 0 []; set w := regs.getD 1 []
  set y := D (true :: false :: encPair x w); set n := D (true :: true :: encPair x w)
  have hcopy := copyAppend_exec D 1 3 6 (by omega) (by omega) (by omega) regs (by omega) (by omega) (by omega) h6
  rw [h3, List.append_nil] at hcopy
  let r1 := regs.set 3 w
  have henc := encWordProg_exec D 0 3 6 (by omega) (by omega) (by omega) r1
    (by simp [r1, hlen]) (by simp [r1, hlen]) (by simp [r1, hlen]) (by dsimp only [r1]; rw [getD_set_ne' (by omega),
      h6])
  rw [show r1.getD 0 [] = x by dsimp only [r1]; rw [getD_set_ne' (by omega)],
    show r1.getD 3 [] = w from getD_set_self' (by omega)] at henc
  let r2 := r1.set 3 (encPair x w); let r3 := r2.set 3 (false :: encPair x w);
    let r4 := r3.set 3 (true :: false :: encPair x w)
  have hp1 : ProgExec D (.push 3 false) r2 r3 1 [] := by
    have h := ProgExec.push (A := D) 3 false r2; rwa [getD_set_self' (by simp [r1, hlen])] at h
  have hp2 : ProgExec D (.push 3 true) r3 r4 1 [] := by
    have h := ProgExec.push (A := D) 3 true r3; rwa [getD_set_self' (by simp [r2, r1, hlen])] at h
  have h34 : r4.getD 3 [] = true :: false :: encPair x w := getD_set_self' (by simp [r3, r2, r1, hlen])
  have h44 : r4.getD 4 [] = [] := by
    dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
      getD_set_ne' (by omega), h4]
  have h54 : r4.getD 5 [] = [] := by
    dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
      getD_set_ne' (by omega), h5]
  have hq : ∃ tQ trQ r5, tQ ≤ 10 ∧ r5.length = 12 ∧ (r5.getD 3 []).length = 2 * x.length + 4 + w.length ∧
      r5.set 3 [] = (regs.set 4 (if y || n then [true] else [])).set 5 (if y then [true] else []) ∧
      ProgExec D (.query 3 (.seq (.popBranch 3 .skip .skip .skip) (.seq (.popBranch 3 .skip .skip .skip)
        (.seq (.push 3 true) (.seq (.push 3 true) (.query 3 .skip (.push 4 true))))))
        (.seq (.push 4 true) (.push 5 true))) r4 r5 tQ trQ := by
    cases hy : y
    · let r4a := r4.set 3 (false :: encPair x w); let r4b := r4a.set 3 (encPair x w)
      let r4c := r4b.set 3 (true :: encPair x w); let r4d := r4c.set 3 (true :: true :: encPair x w)
      have hp3 : ProgExec D (.popBranch 3 .skip .skip .skip) r4 r4a 2 [] :=
        ProgExec.popTrue h34 (ProgExec.skip r4a)
      have hp4 : ProgExec D (.popBranch 3 .skip .skip .skip) r4a r4b 2 [] :=
        ProgExec.popFalse (getD_set_self' (by simp [r4, r3, r2, r1, hlen])) (ProgExec.skip r4b)
      have hp5 : ProgExec D (.push 3 true) r4b r4c 1 [] := by
        have h := ProgExec.push (A := D) 3 true r4b; rwa [getD_set_self' (by simp [r4a, r4, r3, r2, r1, hlen])] at h
      have hp6 : ProgExec D (.push 3 true) r4c r4d 1 [] := by
        have h := ProgExec.push (A := D) 3 true r4c; rwa [getD_set_self' (by simp [r4b, r4a, r4, r3, r2, r1,
          hlen])] at h
      have h3d : r4d.getD 3 [] = true :: true :: encPair x w := getD_set_self' (by simp [r4c, r4b, r4a, r4, r3, r2,
        r1, hlen])
      have h4d : r4d.getD 4 [] = [] := by
        dsimp only [r4d, r4c, r4b, r4a]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
          getD_set_ne' (by omega), getD_set_ne' (by omega), h44]
      have hDy : D (r4.getD 3 []) = false := by rw [h34]; exact hy
      have hDn : D (r4d.getD 3 []) = n := by rw [h3d]
      cases hn : n
      · have hq2 := ProgExec.query (A := D) (r := 3) (f := .skip) (t := .push 4 true)
          (by rw [hDn, hn]; exact ProgExec.skip r4d)
        have hq1 := ProgExec.query (A := D) (r := 3)
          (f := .seq (.popBranch 3 .skip .skip .skip) (.seq (.popBranch 3 .skip .skip .skip)
            (.seq (.push 3 true) (.seq (.push 3 true) (.query 3 .skip (.push 4 true))))))
          (t := .seq (.push 4 true) (.push 5 true))
          (by rw [hDy]; exact ProgExec.seq hp3 (ProgExec.seq hp4 (ProgExec.seq hp5 (ProgExec.seq hp6 hq2))))
        refine ⟨_, _, r4d, by omega, by simp [r4d, r4c, r4b, r4a, r4, r3, r2, r1, hlen],
          by rw [h3d]; simp [encPair_length]; omega, ?_, hq1⟩
        refine regs_eq_of_getD' (by simp [r4d, r4c, r4b, r4a, r4, r3, r2, r1, hlen]) fun i => ?_
        simp only [r4d, r4c, r4b, r4a, r4, r3, r2, r1, getD_set_ite, List.length_set, hlen, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h5i : i = 5
        · subst h5i; simp only [show (5 : Nat) ≠ 3 by omega, show (5 : Nat) < 12 by omega, and_self, false_and,
          ↓reduceIte, h5]
        · by_cases h4i : i = 4
          · subst h4i; simp only [show (4 : Nat) ≠ 3 by omega, show (4 : Nat) ≠ 5 by omega,
            show (4 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h4]
          · by_cases h3i : i = 3
            · subst h3i; simp only [show (3 : Nat) ≠ 4 by omega, show (3 : Nat) ≠ 5 by omega,
              show (3 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h3]
            · simp only [h5i, h4i, h3i, false_and, ↓reduceIte]
      · let r4e := r4d.set 4 [true]
        have hp7 : ProgExec D (.push 4 true) r4d r4e 1 [] := by
          have h := ProgExec.push (A := D) 4 true r4d; rwa [h4d] at h
        have hq2 := ProgExec.query (A := D) (r := 3) (f := .skip) (t := .push 4 true)
          (by rw [hDn, hn]; exact hp7)
        have hq1 := ProgExec.query (A := D) (r := 3)
          (f := .seq (.popBranch 3 .skip .skip .skip) (.seq (.popBranch 3 .skip .skip .skip)
            (.seq (.push 3 true) (.seq (.push 3 true) (.query 3 .skip (.push 4 true))))))
          (t := .seq (.push 4 true) (.push 5 true))
          (by rw [hDy]; exact ProgExec.seq hp3 (ProgExec.seq hp4 (ProgExec.seq hp5 (ProgExec.seq hp6 hq2))))
        refine ⟨_, _, r4e, by omega, by simp [r4e, r4d, r4c, r4b, r4a, r4, r3, r2, r1, hlen],
          by dsimp only [r4e]; rw [getD_set_ne' (by omega), h3d]; simp [encPair_length]; omega, ?_, hq1⟩
        refine regs_eq_of_getD' (by simp [r4e, r4d, r4c, r4b, r4a, r4, r3, r2, r1, hlen]) fun i => ?_
        simp only [r4e, r4d, r4c, r4b, r4a, r4, r3, r2, r1, getD_set_ite, List.length_set, hlen, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h5i : i = 5
        · subst h5i; simp only [show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega,
          show (5 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h5]
        · by_cases h4i : i = 4
          · subst h4i; simp only [show (4 : Nat) ≠ 3 by omega, show (4 : Nat) ≠ 5 by omega,
            show (4 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte]
          · by_cases h3i : i = 3
            · subst h3i; simp only [show (3 : Nat) ≠ 4 by omega, show (3 : Nat) ≠ 5 by omega,
              show (3 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h3]
            · simp only [h5i, h4i, h3i, false_and, ↓reduceIte]
    · let r4a := r4.set 4 [true]; let r4b := r4a.set 5 [true]
      have hp3 : ProgExec D (.push 4 true) r4 r4a 1 [] := by
        have h := ProgExec.push (A := D) 4 true r4; rwa [h44] at h
      have hp4 : ProgExec D (.push 5 true) r4a r4b 1 [] := by
        have h := ProgExec.push (A := D) 5 true r4a
        rwa [show r4a.getD 5 [] = [] by dsimp only [r4a]; rw [getD_set_ne' (by omega), h54]] at h
      have hq1 := ProgExec.query (A := D) (r := 3)
        (f := .seq (.popBranch 3 .skip .skip .skip) (.seq (.popBranch 3 .skip .skip .skip)
          (.seq (.push 3 true) (.seq (.push 3 true) (.query 3 .skip (.push 4 true))))))
        (t := .seq (.push 4 true) (.push 5 true))
        (by rw [h34, show D (true :: false :: encPair x w) = true from hy]; exact ProgExec.seq hp3 hp4)
      refine ⟨_, _, r4b, by omega, by simp [r4b, r4a, r4, r3, r2, r1, hlen],
        by dsimp only [r4b, r4a]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
          h34]; simp [encPair_length]; omega, ?_, hq1⟩
      refine regs_eq_of_getD' (by simp [r4b, r4a, r4, r3, r2, r1, hlen]) fun i => ?_
      simp only [r4b, r4a, r4, r3, r2, r1, getD_set_ite, List.length_set, hlen, Bool.true_or, ↓reduceIte]
      by_cases h5i : i = 5
      · subst h5i; simp only [show (5 : Nat) ≠ 3 by omega, show (5 : Nat) < 12 by omega, and_self, false_and,
        ↓reduceIte]
      · by_cases h4i : i = 4
        · subst h4i; simp only [show (4 : Nat) ≠ 3 by omega, show (4 : Nat) ≠ 5 by omega,
          show (4 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte]
        · by_cases h3i : i = 3
          · subst h3i; simp only [show (3 : Nat) ≠ 4 by omega, show (3 : Nat) ≠ 5 by omega,
            show (3 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h3]
          · simp only [h5i, h4i, h3i, false_and, ↓reduceIte]
  obtain ⟨tQ, trQ, r5, htQ, hr5len, hr53, hr5clr, hqExec⟩ := hq
  have hclr := clearReg_exec D 3 r5 (by omega); rw [hr5clr] at hclr
  exact ⟨(9 * w.length + 2) + ((10 * x.length + 4) + (1 + (1 + (tQ + (4 * (r5.getD 3 []).length + 1))))),
    _, by omega,
      ProgExec.seq hcopy (ProgExec.seq henc (ProgExec.seq hp1 (ProgExec.seq hp2 (ProgExec.seq hqExec hclr))))⟩

private theorem nextWordProg_loop_exec (D : Word → Bool) :
    ∀ (w acc clk : Word) (regs : List Word),
      regs.length = 12 → regs.getD 1 [] = w → regs.getD 2 [] = clk →
      regs.getD 6 [] = acc → regs.getD 7 [] = [true] →
      ∃ t, t ≤ 5 * w.length + 12 ∧
        ProgExec D (.whileNonEmpty 7 (.popBranch 1
          (.seq (clearReg 7) (.seq (.push 1 false) (.popBranch 2 .skip .skip .skip)))
          (.seq (clearReg 7) (.push 1 true)) (.push 6 false)))
          regs
          ((((regs.set 1 (if w.all (· == true) then [false] else
              match w.dropWhile (· == true) with | false :: tl => true :: tl | _ => [])).set
            2 (if w.all (· == true) then clk.tail else clk)).set
            6 (List.replicate (w.takeWhile (· == true)).length false ++ acc)).set 7 [])
          t [] := by
  intro w; induction w with
  | nil =>
    intro acc clk regs hlen h1 h2 h6 h7
    have hclr := clearReg_exec D 7 regs (by omega); rw [h7] at hclr
    let r1 := regs.set 7 []; let r2 := r1.set 1 [false]
    have hp : ProgExec D (.push 1 false) r1 r2 1 [] := by
      have h := ProgExec.push (A := D) 1 false r1
      rwa [show r1.getD 1 [] = [] by dsimp only [r1]; rw [getD_set_ne' (by omega), h1]] at h
    have h22 : r2.getD 2 [] = clk := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h2]
    have hpop : ∃ tP, tP ≤ 2 ∧ ProgExec D (.popBranch 2 .skip .skip .skip) r2 (r2.set 2 clk.tail) tP [] := by
      cases clk with
      | nil =>
        have hset : r2.set 2 [] = r2 := by
          refine regs_eq_of_getD' (by simp) fun i => ?_
          by_cases hi : i = 2
          · subst hi; rw [getD_set_self' (by simp [r2, r1, hlen]), h22]
          · rw [getD_set_ne' (Ne.symm hi)]
        exact ⟨2, le_refl _, by rw [List.tail_nil, hset]; exact ProgExec.popEmpty h22 (ProgExec.skip r2)⟩
      | cons b tl =>
        cases b
        · exact ⟨2, le_refl _, ProgExec.popFalse h22 (ProgExec.skip _)⟩
        · exact ⟨2, le_refl _, ProgExec.popTrue h22 (ProgExec.skip _)⟩
    obtain ⟨tP, htP, hpopE⟩ := hpop
    have hfin : r2.set 2 clk.tail = ((((regs.set 1 [false]).set 2 clk.tail).set 6 acc).set 7 []) := by
      refine regs_eq_of_getD' (by simp [r2, r1, hlen]) fun i => ?_
      simp only [r2, r1, getD_set_ite, List.length_set, hlen]
      by_cases h7i : i = 7
      · subst h7i; simp only [show (7 : Nat) ≠ 2 by omega, show (7 : Nat) ≠ 1 by omega, show (7 : Nat) < 12 by omega,
        and_self, false_and, ↓reduceIte]
      · by_cases h6i : i = 6
        · subst h6i; simp only [show (6 : Nat) ≠ 7 by omega, show (6 : Nat) ≠ 2 by omega,
          show (6 : Nat) ≠ 1 by omega, show (6 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h6]
        · by_cases h2i : i = 2
          · subst h2i; simp only [show (2 : Nat) ≠ 7 by omega, show (2 : Nat) ≠ 6 by omega,
            show (2 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte]
          · by_cases h1i : i = 1
            · subst h1i; simp only [show (1 : Nat) ≠ 7 by omega, show (1 : Nat) ≠ 6 by omega,
              show (1 : Nat) ≠ 2 by omega, show (1 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte]
            · simp only [h7i, h6i, h2i, h1i, false_and, ↓reduceIte]
    refine ⟨(5 + (1 + tP) + 1) + 1 + 2, by simp; omega, ?_⟩
    simp only [List.all_nil, ↓reduceIte, List.takeWhile_nil, List.length_nil, List.replicate_zero, List.nil_append]
    rw [← hfin]
    exact ProgExec.whileStep (by omega) h7
      (ProgExec.popEmpty h1 (ProgExec.seq hclr (ProgExec.seq hp hpopE)))
      (ProgExec.whileEmpty (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_self' (by omega)]))
  | cons b tl ih =>
    intro acc clk regs hlen h1 h2 h6 h7
    cases b
    · let r1 := regs.set 1 tl
      have hclr := clearReg_exec D 7 r1 (by simp [r1, hlen])
      rw [show r1.getD 7 [] = [true] by dsimp only [r1]; rw [getD_set_ne' (by omega), h7]] at hclr
      let r2 := r1.set 7 []; let r3 := r2.set 1 (true :: tl)
      have hp : ProgExec D (.push 1 true) r2 r3 1 [] := by
        have h := ProgExec.push (A := D) 1 true r2
        rwa [show r2.getD 1 [] = tl by dsimp only [r2, r1]; rw [getD_set_ne' (by omega),
          getD_set_self' (by omega)]] at h
      have hfin : r3 = ((((regs.set 1 (true :: tl)).set 2 clk).set 6 acc).set 7 []) := by
        refine regs_eq_of_getD' (by simp [r3, r2, r1, hlen]) fun i => ?_
        simp only [r3, r2, r1, getD_set_ite, List.length_set, hlen]
        by_cases h7i : i = 7
        · subst h7i; simp only [show (7 : Nat) ≠ 1 by omega, show (7 : Nat) < 12 by omega, and_self, false_and,
          ↓reduceIte]
        · by_cases h6i : i = 6
          · subst h6i; simp only [show (6 : Nat) ≠ 7 by omega, show (6 : Nat) ≠ 1 by omega,
            show (6 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h6]
          · by_cases h2i : i = 2
            · subst h2i; simp only [show (2 : Nat) ≠ 7 by omega, show (2 : Nat) ≠ 6 by omega,
              show (2 : Nat) ≠ 1 by omega, show (2 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h2]
            · by_cases h1i : i = 1
              · subst h1i; simp only [show (1 : Nat) ≠ 7 by omega, show (1 : Nat) ≠ 6 by omega,
                show (1 : Nat) ≠ 2 by omega, show (1 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte]
              · simp only [h7i, h6i, h2i, h1i, false_and, ↓reduceIte]
      refine ⟨(5 + 1 + 1) + 1 + 2, by simp only [List.length_cons]; omega, ?_⟩
      simp only [List.all_cons, List.dropWhile_cons, List.takeWhile_cons, show (false == true) = false from rfl,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.replicate_zero, List.nil_append]
      rw [← hfin]
      exact ProgExec.whileStep (by omega) h7 (ProgExec.popFalse h1 (ProgExec.seq hclr hp))
        (ProgExec.whileEmpty (by dsimp only [r3, r2]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r1,
          hlen])]))
    · let r1 := regs.set 1 tl; let r2 := r1.set 6 (false :: acc)
      have hp : ProgExec D (.push 6 false) r1 r2 1 [] := by
        have h := ProgExec.push (A := D) 6 false r1
        rwa [show r1.getD 6 [] = acc by dsimp only [r1]; rw [getD_set_ne' (by omega), h6]] at h
      obtain ⟨tR, htR, hrec⟩ := ih (false :: acc) clk r2 (by simp [r2, r1, hlen])
        (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)])
        (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h2])
        (getD_set_self' (by simp [r1, hlen]))
        (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h7])
      have hrep : List.replicate (tl.takeWhile (· == true)).length false ++ (false :: acc) =
          List.replicate ((true :: tl).takeWhile (· == true)).length false ++ acc := by
        simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
          List.replicate_succ', List.append_assoc, List.singleton_append]
      have hfin : ((((r2.set 1 (if tl.all (· == true) then [false] else
          match tl.dropWhile (· == true) with | false :: tl' => true :: tl' | _ => [])).set
          2 (if tl.all (· == true) then clk.tail else clk)).set
          6 (List.replicate (tl.takeWhile (· == true)).length false ++ (false :: acc))).set 7 []) =
        ((((regs.set 1 (if (true :: tl).all (· == true) then [false] else
          match (true :: tl).dropWhile (· == true) with | false :: tl' => true :: tl' | _ => [])).set
          2 (if (true :: tl).all (· == true) then clk.tail else clk)).set
          6 (List.replicate ((true :: tl).takeWhile (· == true)).length false ++ acc)).set 7 []) := by
        refine regs_eq_of_getD' (by simp [r2, r1, hlen]) fun i => ?_
        simp only [r2, r1, getD_set_ite, List.length_set, hlen, List.all_cons, beq_self_eq_true,
          Bool.true_and, List.dropWhile_cons, ↓reduceIte, hrep]
        by_cases h7i : i = 7
        · subst h7i; simp only [show (7 : Nat) < 12 by omega, and_self, ↓reduceIte]
        · by_cases h6i : i = 6
          · subst h6i; simp only [show (6 : Nat) ≠ 7 by omega, show (6 : Nat) < 12 by omega, and_self, false_and,
            ↓reduceIte]
          · by_cases h2i : i = 2
            · subst h2i; simp only [show (2 : Nat) ≠ 7 by omega, show (2 : Nat) ≠ 6 by omega,
              show (2 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte]
            · by_cases h1i : i = 1
              · subst h1i; simp only [show (1 : Nat) ≠ 7 by omega, show (1 : Nat) ≠ 6 by omega,
                show (1 : Nat) ≠ 2 by omega, show (1 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte]
              · simp only [h7i, h6i, h2i, h1i, false_and, ↓reduceIte]
      rw [hfin] at hrec; exact ⟨(1 + 1) + tR + 2, by simp; omega,
        ProgExec.whileStep (by omega) h7 (ProgExec.popTrue h1 hp) hrec⟩

private theorem nextWord_split (w : Word) :
    List.replicate (w.takeWhile (· == true)).length false ++
      (if w.all (· == true) then [false] else
        match w.dropWhile (· == true) with | false :: tl => true :: tl | _ => []) = nextWord w := by
  induction w with
  | nil => rfl
  | cons b tl ih =>
    cases b
    · simp [nextWord]
    · simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        List.replicate_succ, List.cons_append, List.all_cons, Bool.true_and, List.dropWhile_cons, nextWord, ih]

private theorem nextWordProg_exec (D : Word → Bool) (regs : List Word)
    (hlen : regs.length = 12) (h6 : regs.getD 6 [] = []) (h7 : regs.getD 7 [] = []) :
    let w := regs.getD 1 []; let clk := regs.getD 2 []
    ∃ t, t ≤ 10 * w.length + 18 ∧
      ProgExec D nextWordProg regs
        ((regs.set 1 (nextWord w)).set 2 (if w.all (· == true) then clk.tail else clk)) t [] := by
  set w := regs.getD 1 []; set clk := regs.getD 2 []
  let r1 := regs.set 7 [true]
  have hp1 : ProgExec D (.push 7 true) regs r1 1 [] := by
    have h := ProgExec.push (A := D) 7 true regs; rwa [h7] at h
  obtain ⟨tL, htL, hloop⟩ := nextWordProg_loop_exec D w [] clk r1 (by simp [r1, hlen])
    (by dsimp only [r1]; rw [getD_set_ne' (by omega)]) (by dsimp only [r1]; rw [getD_set_ne' (by omega)])
    (by dsimp only [r1]; rw [getD_set_ne' (by omega), h6]) (getD_set_self' (by omega))
  let r2 := ((((r1.set 1 (if w.all (· == true) then [false] else
      match w.dropWhile (· == true) with | false :: tl => true :: tl | _ => [])).set
    2 (if w.all (· == true) then clk.tail else clk)).set
    6 (List.replicate (w.takeWhile (· == true)).length false ++ [])).set 7 [])
  have hrev := revMove_exec D 6 1 (by omega) r2 (by simp [r2, r1, hlen]) (by simp [r2, r1, hlen])
  have h62 : r2.getD 6 [] = List.replicate (w.takeWhile (· == true)).length false := by
    dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r1, hlen]), List.append_nil]
  have h12 : r2.getD 1 [] = (if w.all (· == true) then [false] else
      match w.dropWhile (· == true) with | false :: tl => true :: tl | _ => []) := by
    dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
      getD_set_self' (by simp [r1, hlen])]
  have hfin : (r2.set 6 []).set 1 ((r2.getD 6 []).reverse ++ r2.getD 1 []) =
      (regs.set 1 (nextWord w)).set 2 (if w.all (· == true) then clk.tail else clk) := by
    rw [h62, h12, List.reverse_replicate, nextWord_split]
    refine regs_eq_of_getD' (by simp [r2, r1, hlen]) fun i => ?_
    simp only [r2, r1, getD_set_ite, List.length_set, hlen]
    by_cases h1i : i = 1
    · subst h1i; simp only [show (1 : Nat) ≠ 2 by omega, show (1 : Nat) < 12 by omega, and_self, false_and,
      ↓reduceIte]
    · by_cases h2i : i = 2
      · subst h2i; simp only [show (2 : Nat) ≠ 1 by omega, show (2 : Nat) ≠ 6 by omega, show (2 : Nat) ≠ 7 by omega,
        show (2 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte]
      · by_cases h6i : i = 6
        · subst h6i; simp only [show (6 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 2 by omega,
          show (6 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h6]
        · by_cases h7i : i = 7
          · subst h7i; simp only [show (7 : Nat) ≠ 1 by omega, show (7 : Nat) ≠ 2 by omega,
            show (7 : Nat) ≠ 6 by omega, show (7 : Nat) < 12 by omega, and_self, false_and, ↓reduceIte, h7]
          · simp only [h1i, h2i, h6i, h7i, false_and, ↓reduceIte]
  rw [hfin] at hrev
  have htw : (w.takeWhile (· == true)).length ≤ w.length := by
    induction w with
    | nil => simp
    | cons b tl ih =>
      cases b
      · simp
      · simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]; omega
  refine ⟨1 + (tL + (4 * (r2.getD 6 []).length + 1)), ?_, ProgExec.seq hp1 (ProgExec.seq hloop hrev)⟩
  rw [h62, List.length_replicate]; omega

/-- Two-sided suffix-witness helper oracle for `(V_yes, V_no)` with bound `polyBound c d`:
    returns `true` on `encPair x suf` iff some extension `pre ++ suf` of length `≤ polyBound c d |x|`
    is accepted by `V_yes` or `V_no` on `encPair x (pre ++ suf)`. -/
noncomputable def prefixOracleTwo (V_yes V_no : OracleMachine) (c d : Nat) (q : Word) : Bool :=
  match decPair q with
  | some (x, suf) =>
    @decide (∃ pre : Word, (pre ++ suf).length ≤ polyBound c d x.length ∧
      (AcceptsIn V_yes (fun _ => false) (encPair x (pre ++ suf)) (polyBound c d x.length) true ∨
       AcceptsIn V_no (fun _ => false) (encPair x (pre ++ suf)) (polyBound c d x.length) true))
      (Classical.dec _)
  | none => false

/-- One-sided suffix-witness helper oracle for `V_yes` (specializes `prefixOracleTwo` with `neverAcceptMachine`). -/
noncomputable def prefixOracleOne (V_yes : OracleMachine) (c d : Nat) : Word → Bool :=
  prefixOracleTwo V_yes neverAcceptMachine c d

private def ValidWit (D : Word → Bool) (x w : Word) : Prop :=
  D (true :: false :: encPair x w) = true ∨ D (true :: true :: encPair x w) = true

private def ResSound (D : Word → Bool) (x : Word) (regs : List Word) : Prop :=
  (regs.getD 4 [] = [] ∧ regs.getD 5 [] = []) ∨
  (regs.getD 4 [] = [true] ∧
    ((regs.getD 5 [] = [true] ∧ D (true :: false :: encPair x (regs.getD 1 [])) = true) ∨
     (regs.getD 5 [] = [] ∧ D (true :: true :: encPair x (regs.getD 1 [])) = true)))

private def ResSoundAny (D : Word → Bool) (x : Word) (m : Nat) (regs : List Word) : Prop :=
  (regs.getD 4 [] = [] ∧ regs.getD 5 [] = []) ∨
  (regs.getD 4 [] = [true] ∧
    ((regs.getD 5 [] = [true] ∧ ∃ w, w.length ≤ m ∧ D (true :: false :: encPair x w) = true) ∨
     (regs.getD 5 [] = [] ∧ ∃ w, w.length ≤ m ∧ D (true :: true :: encPair x w) = true)))

private theorem resSoundAny_checkBoth (D : Word → Bool) (x w : Word) (m : Nat) (hw : w.length ≤ m)
    (regs : List Word) (hlen : regs.length = 12) :
    ResSoundAny D x m
      ((regs.set 4 (if D (true :: false :: encPair x w) || D (true :: true :: encPair x w) then [true] else [])).set
        5 (if D (true :: false :: encPair x w) then [true] else [])) := by
  unfold ResSoundAny
  rw [getD_set_ne' (by omega), getD_set_self' (by omega), getD_set_self' (by simp [hlen])]
  cases hy : D (true :: false :: encPair x w)
  · cases hn : D (true :: true :: encPair x w)
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, Or.inr ⟨rfl, w, hw, hn⟩⟩
  · right; exact ⟨rfl, Or.inl ⟨rfl, w, hw, hy⟩⟩

private theorem phase1_exec (D : Word → Bool) (m : Nat) :
    ∀ (k : Nat) (regs : List Word),
      let x := regs.getD 0 []; let w := regs.getD 1 []
      regs.length = 12 → (regs.getD 2 []).length = k → w.length + k ≤ m →
      (regs.getD 4 [] = [] → w.length + k = m) →
      regs.getD 3 [] = [] → regs.getD 6 [] = [] →
      ResSoundAny D x m regs →
      (regs.getD 4 [] = [] → ¬ ValidWit D x w) →
      ∃ t tr regs',
        t ≤ k * (80 * x.length + 56 * (m + 1) + 95) + 1 ∧
        regs'.length = 12 ∧ regs'.getD 0 [] = x ∧ regs'.getD 2 [] = [] ∧
        regs'.getD 3 [] = [] ∧ regs'.getD 6 [] = [] ∧
        (∀ r, 7 ≤ r → r < 12 → regs'.getD r [] = regs.getD r []) ∧
        ResSoundAny D x m regs' ∧
        ((∀ suf, D (false :: encPair x suf) = true ↔
            ∃ pre, (pre ++ suf).length ≤ m ∧ ValidWit D x (pre ++ suf)) →
          (regs.getD 4 [] = [true] ∨ ∃ pre, (pre ++ w).length ≤ m ∧ ValidWit D x (pre ++ w)) →
          regs'.getD 4 [] = [true]) ∧
        ProgExec D (.whileNonEmpty 2 (.seq (.popBranch 2 .skip .skip .skip)
          (.popBranch 4 (.seq (.push 1 true) (.seq (copyAppend 1 3 6) (.seq (encWordProg 0 3 6)
            (.seq (.push 3 false) (.seq (.query 3 (.seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) .skip)
              (.seq (clearReg 3) checkBothProg)))))) (.push 4 true) (.push 4 true)))) regs regs' t tr := by
  intro k; induction k with
  | zero =>
    intro regs x w hlen hclk hwm hwmE h3 h6 hsound hnot
    have h2 : regs.getD 2 [] = [] := List.eq_nil_of_length_eq_zero hclk
    refine ⟨1, [], regs, by simp, hlen, rfl, h2, h3, h6, fun _ _ _ => rfl, hsound, ?_, ProgExec.whileEmpty h2⟩
    intro _ hpre; rcases hpre with h4 | ⟨pre, hlenP, hval⟩
    · exact h4
    · rcases hsound with ⟨h4e, _⟩ | ⟨h4t, _⟩
      · have hwm0 := hwmE h4e
        have hpreNil : pre = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_append] at hlenP; omega)
        subst hpreNil; simp only [List.nil_append] at hval
        exact False.elim (hnot h4e hval)
      · exact h4t
  | succ k ih =>
    intro regs x w hlen hclk hwm hwmE h3 h6 hsound hnot
    cases h2 : regs.getD 2 [] with
    | nil => rw [h2] at hclk; simp at hclk
    | cons bClk restClk =>
      rw [h2, List.length_cons] at hclk
      let r1 := regs.set 2 restClk
      have hpop : ProgExec D (.popBranch 2 .skip .skip .skip) regs r1 2 [] := by
        cases bClk
        · exact ProgExec.popFalse h2 (ProgExec.skip r1)
        · exact ProgExec.popTrue h2 (ProgExec.skip r1)
      have hr1len : r1.length = 12 := by simp [r1, hlen]
      rcases hsound with ⟨h4e, h5e⟩ | ⟨h4t, h5s⟩
      · have h41 : r1.getD 4 [] = [] := by dsimp only [r1]; rw [getD_set_ne' (by omega), h4e]
        have h11 : r1.getD 1 [] = w := by dsimp only [r1]; rw [getD_set_ne' (by omega)]
        let r2 := r1.set 1 (true :: w)
        have hpT : ProgExec D (.push 1 true) r1 r2 1 [] := by
          have h := ProgExec.push (A := D) 1 true r1; rwa [h11] at h
        have hcopy := copyAppend_exec D 1 3 6 (by omega) (by omega) (by omega) r2 (by simp [r2, hr1len])
          (by simp [r2, hr1len]) (by simp [r2, hr1len])
          (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h6])
        have h12 : r2.getD 1 [] = true :: w := getD_set_self' (by omega)
        have h32 : r2.getD 3 [] = [] := by
          dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h3]
        rw [h12, h32, List.append_nil] at hcopy
        let r3 := r2.set 3 (true :: w)
        have henc := encWordProg_exec D 0 3 6 (by omega) (by omega) (by omega) r3
          (by simp [r3, r2, hr1len]) (by simp [r3, r2, hr1len]) (by simp [r3, r2, hr1len])
          (by dsimp only [r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            h6])
        have h03 : r3.getD 0 [] = x := by
          dsimp only [r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega)]
        have h33 : r3.getD 3 [] = true :: w := getD_set_self' (by simp [r2, hr1len])
        rw [h03, h33] at henc
        let r4 := r3.set 3 (encPair x (true :: w)); let r5 := r4.set 3 (false :: encPair x (true :: w))
        have hpF : ProgExec D (.push 3 false) r4 r5 1 [] := by
          have h := ProgExec.push (A := D) 3 false r4; rwa [getD_set_self' (by simp [r3, r2, hr1len])] at h
        have h35 : r5.getD 3 [] = false :: encPair x (true :: w) := getD_set_self' (by simp [r4, r3, r2, hr1len])
        set bNext := D (false :: encPair x (true :: w))
        let wNext := bNext :: w
        let r6 := r5.set 1 wNext
        have hqStep : ∃ tQ trQ, tQ ≤ 5 ∧
            ProgExec D (.query 3 (.seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) .skip) r5 r6 tQ trQ := by
          have h15 : r5.getD 1 [] = true :: w := by
            dsimp only [r5, r4, r3]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
              h12]
          cases hb : bNext
          · let r5a := r5.set 1 w
            have hp1 : ProgExec D (.popBranch 1 .skip .skip .skip) r5 r5a 2 [] :=
              ProgExec.popTrue h15 (ProgExec.skip r5a)
            have hp2 : ProgExec D (.push 1 false) r5a r6 1 [] := by
              have h := ProgExec.push (A := D) 1 false r5a
              have h15a : r5a.getD 1 [] = w := getD_set_self' (by simp [r5, r4, r3, r2, hr1len])
              have hset : r5a.set 1 (false :: w) = r6 := by
                refine regs_eq_of_getD' (by simp [r5a, r6]) fun i => ?_
                by_cases hi : i = 1
                · subst hi; rw [getD_set_self' (by simp [r5a, r5, r4, r3, r2, hr1len]), getD_set_self' (by simp [r5,
                  r4, r3, r2, hr1len])]; simp [wNext, hb]
                · rw [getD_set_ne' (Ne.symm hi), getD_set_ne' (Ne.symm hi), getD_set_ne' (Ne.symm hi)]
              rw [h15a, hset] at h; exact h
            have hq := ProgExec.query (A := D) (r := 3) (f := .seq (.popBranch 1 .skip .skip .skip) (.push 1 false))
              (t := .skip) (by rw [h35,
                show D (false :: encPair x (true :: w)) = false from hb]; exact ProgExec.seq hp1 hp2)
            exact ⟨_, _, by omega, hq⟩
          · have hset : r6 = r5 := by
              refine regs_eq_of_getD' (by simp [r6]) fun i => ?_
              by_cases hi : i = 1
              · subst hi; rw [getD_set_self' (by simp [r5, r4, r3, r2, hr1len]), h15]; simp [wNext, hb]
              · rw [getD_set_ne' (Ne.symm hi)]
            have hq := ProgExec.query (A := D) (r := 3) (f := .seq (.popBranch 1 .skip .skip .skip) (.push 1 false))
              (t := .skip) (by rw [h35,
                show D (false :: encPair x (true :: w)) = true from hb]; exact ProgExec.skip r5)
            rw [hset]; exact ⟨_, _, by omega, hq⟩
        obtain ⟨tQ, trQ, htQ, hqExec⟩ := hqStep
        have hclr := clearReg_exec D 3 r6 (by simp [r6, r5, r4, r3, r2, hr1len])
        have h36 : r6.getD 3 [] = false :: encPair x (true :: w) := by
          dsimp only [r6]; rw [getD_set_ne' (by omega), h35]
        let r7 := r6.set 3 []
        have hchk := checkBothProg_exec D r7 (by simp [r7, r6, r5, r4, r3, r2, hr1len])
          (getD_set_self' (by simp [r6, r5, r4, r3, r2, hr1len]))
          (by dsimp only [r7, r6, r5, r4, r3, r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), h41])
          (by dsimp only [r7, r6, r5, r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), h5e])
          (by dsimp only [r7, r6, r5, r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), h6])
        have h07 : r7.getD 0 [] = x := by
          dsimp only [r7, r6, r5, r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega)]
        have h17 : r7.getD 1 [] = wNext := by
          dsimp only [r7, r6]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r5, r4, r3, r2, hr1len])]
        dsimp only at hchk; rw [h07, h17] at hchk
        obtain ⟨tC, trC, htC, hchkExec⟩ := hchk
        let r8 := (r7.set 4 (if D (true :: false :: encPair x wNext) || D
          (true :: true :: encPair x wNext) then [true] else [])).set
          5 (if D (true :: false :: encPair x wNext) then [true] else [])
        have h08 : r8.getD 0 [] = x := by dsimp only [r8]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h07]
        have h18 : r8.getD 1 [] = wNext := by
          dsimp only [r8]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h17]
        have h28 : r8.getD 2 [] = restClk := by
          dsimp only [r8, r7, r6, r5, r4, r3, r2, r1]
          rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
              getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
                getD_set_self' (by omega)]
        have hsound8 : ResSoundAny D x m r8 :=
          resSoundAny_checkBoth D x wNext m (by simp [wNext]; omega) r7 (by simp [r7, r6, r5, r4, r3, r2, hr1len])
        have hnot8 : r8.getD 4 [] = [] → ¬ ValidWit D x wNext := by
          intro h48 hval
          have h4e' : (if D (true :: false :: encPair x wNext) || D
            (true :: true :: encPair x wNext) then [true] else []) = [] := by
            dsimp only [r8] at h48; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r7, r6, r5, r4, r3, r2,
              hr1len])] at h48; exact h48
          rcases hval with h | h <;> simp [h] at h4e'
        obtain ⟨tR, trR, regs', htR, hlen', h0', h2', h3', h6', h7', hsound', hcomp', hrec⟩ :=
          ih r8 (by simp [r8, r7, r6, r5, r4, r3, r2, hr1len]) (by rw [h28]; omega)
            (by rw [h18]; simp [wNext]; omega) (fun _ => by rw [h18]; have := hwmE h4e; simp [wNext]; omega)
            (by dsimp only [r8, r7]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
              getD_set_self' (by simp [r6, r5, r4, r3, r2, hr1len])])
            (by dsimp only [r8, r7, r6, r5, r4, r3, r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
              getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
              getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), h6])
            (by rwa [h08]) (by rw [h08, h18]; exact hnot8)
        rw [h08] at h0' hsound' hcomp' htR; rw [h18] at hcomp'
        refine ⟨_, _, regs', ?_, hlen', h0', h2', h3', h6', fun r hr1 hr2 => ?_, hsound', ?_,
          ProgExec.whileStep (by omega) h2
            (ProgExec.seq hpop (ProgExec.popEmpty h41 (ProgExec.seq hpT (ProgExec.seq hcopy
              (ProgExec.seq henc (ProgExec.seq hpF (ProgExec.seq hqExec (ProgExec.seq hclr hchkExec)))))))) hrec⟩
        · rw [h36]; simp only [List.length_cons, encPair_length, wNext] at htC ⊢
          rw [Nat.add_mul, Nat.one_mul]; omega
        · rw [h7' r hr1 hr2]; dsimp only [r8, r7, r6, r5, r4, r3, r2, r1]
          rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
              getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
                getD_set_ne' (by omega)]
        · intro hOr hPre; apply hcomp' hOr
          rcases hPre with h4f | ⟨pre, hlenP, hvalP⟩
          · rw [h4e] at h4f; cases h4f
          · right
            cases hbn : bNext
            · have hne : pre ≠ [] := by intro hp; subst hp; exact hnot h4e (by simpa using hvalP)
              have hsplit := List.dropLast_append_getLast hne
              rw [← hsplit, List.append_assoc, List.singleton_append] at hvalP hlenP
              cases hlb : pre.getLast hne
              · rw [hlb] at hvalP hlenP
                exact ⟨pre.dropLast, by simpa [wNext, hbn] using hlenP, by simpa [wNext, hbn] using hvalP⟩
              · rw [hlb] at hvalP hlenP
                have htr := (hOr (true :: w)).mpr ⟨pre.dropLast, hlenP, hvalP⟩
                rw [show D (false :: encPair x (true :: w)) = bNext from rfl, hbn] at htr; cases htr
            · obtain ⟨pre', hlen', hval'⟩ := (hOr (true :: w)).mp (by simpa [bNext] using hbn)
              exact ⟨pre', by simpa [wNext, hbn] using hlen', by simpa [wNext, hbn] using hval'⟩
      · have h41 : r1.getD 4 [] = [true] := by dsimp only [r1]; rw [getD_set_ne' (by omega), h4t]
        let r1a := r1.set 4 []
        have hp4 : ProgExec D (.push 4 true) r1a r1 1 [] := by
          have h := ProgExec.push (A := D) 4 true r1a
          have hset : r1a.set 4 [true] = r1 := by
            refine regs_eq_of_getD' (by simp [r1a]) fun i => ?_
            by_cases hi : i = 4
            · subst hi; rw [getD_set_self' (by simp [r1a, hr1len]), h41]
            · rw [getD_set_ne' (Ne.symm hi), getD_set_ne' (Ne.symm hi)]
          rw [getD_set_self' (by omega), hset] at h; exact h
        have h01 : r1.getD 0 [] = x := by dsimp only [r1]; rw [getD_set_ne' (by omega)]
        have h11 : r1.getD 1 [] = w := by dsimp only [r1]; rw [getD_set_ne' (by omega)]
        have hsound1 : ResSoundAny D x m r1 := Or.inr ⟨h41,
          by dsimp only [r1]; rw [getD_set_ne' (by omega)]; exact h5s⟩
        obtain ⟨tR, trR, regs', htR, hlen', h0', h2', h3', h6', h7', hsound', hcomp', hrec⟩ :=
          ih r1 hr1len (by dsimp only [r1]; rw [getD_set_self' (by omega)]; omega) (by rw [h11]; omega)
            (by rw [h41]; intro h; cases h)
            (by dsimp only [r1]; rw [getD_set_ne' (by omega), h3]) (by dsimp only [r1]; rw [getD_set_ne' (by omega),
              h6])
            (by rwa [h01]) (by rw [h41]; intro h; cases h)
        rw [h01] at h0' hsound' hcomp' htR
        refine ⟨_, _, regs', by rw [Nat.add_mul, Nat.one_mul]; omega, hlen', h0', h2', h3', h6',
          fun r hr1 hr2 => by rw [h7' r hr1 hr2]; dsimp only [r1]; rw [getD_set_ne' (by omega)],
          hsound', fun hOr _ => hcomp' hOr (Or.inl h41),
          ProgExec.whileStep (by omega) h2 (ProgExec.seq hpop (ProgExec.popTrue h41 hp4)) hrec⟩

private theorem phase2_exec (D : Word → Bool) (m : Nat) :
    ∀ (fuel : Nat) (regs : List Word),
      let x := regs.getD 0 []; let w := regs.getD 1 []
      regs.length = 12 → w.length + (regs.getD 2 []).length = m + 1 →
      2 ^ (m + 1) - 1 - wordIndex w = fuel →
      regs.getD 3 [] = [] → regs.getD 6 [] = [] → regs.getD 7 [] = [] →
      ResSoundAny D x m regs →
      ∃ t tr regs',
        regs'.length = 12 ∧ regs'.getD 0 [] = x ∧ ResSoundAny D x m regs' ∧
        (regs.getD 4 [] = [true] → regs'.getD 4 [] = [true]) ∧
        (∀ w', w'.length ≤ m → wordIndex w ≤ wordIndex w' → ValidWit D x w' → regs'.getD 4 [] = [true]) ∧
        ProgExec D (.whileNonEmpty 2 (.seq (.popBranch 4 checkBothProg (.push 4 true) (.push 4 true)) nextWordProg))
          regs regs' t tr := by
  intro fuel; induction fuel with
  | zero =>
    intro regs x w hlen hwc hfuel h3 h6 h7 hsound
    have hge : 2 ^ (m + 1) - 1 ≤ wordIndex w := by omega
    have hgt : m < w.length := by
      by_contra hle; have hle' : w.length ≤ m := Nat.le_of_not_lt hle
      have hbv := binVal_lt w
      have hpow : 2 ^ w.length ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hle'
      have hpow1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ 2 (by omega)
      unfold wordIndex at hge; omega
    have h2 : regs.getD 2 [] = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨1, [], regs, hlen, rfl, hsound, fun h => h, fun w' hw' hwi _ => ?_, ProgExec.whileEmpty h2⟩
    have hbv := binVal_lt w'; have hpow : 2 ^ w'.length ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hw'
    have hpow1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have h1 : 1 ≤ 2 ^ w'.length := Nat.one_le_pow _ 2 (by omega)
    unfold wordIndex at hwi hge; omega
  | succ f ih =>
    intro regs x w hlen hwc hfuel h3 h6 h7 hsound
    have hwlt : w.length ≤ m := by
      by_contra hgt; have hge : m + 1 ≤ w.length := Nat.lt_of_not_ge hgt
      have hpow : 2 ^ (m + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hge
      unfold wordIndex at hfuel; omega
    cases h2 : regs.getD 2 [] with
    | nil => rw [h2] at hwc; simp at hwc; omega
    | cons bClk restClk =>
      have hchkStep : ∃ t1 tr1 r1, r1.length = 12 ∧ r1.getD 0 [] = x ∧ r1.getD 1 [] = w ∧
          r1.getD 2 [] = bClk :: restClk ∧ r1.getD 3 [] = [] ∧ r1.getD 6 [] = [] ∧ r1.getD 7 [] = [] ∧
          ResSoundAny D x m r1 ∧ (regs.getD 4 [] = [true] → r1.getD 4 [] = [true]) ∧
          (ValidWit D x w → r1.getD 4 [] = [true]) ∧
          ProgExec D (.popBranch 4 checkBothProg (.push 4 true) (.push 4 true)) regs r1 t1 tr1 := by
        rcases hsound with ⟨h4e, h5e⟩ | ⟨h4t, h5s⟩
        · obtain ⟨tC, trC, _, hchk⟩ := checkBothProg_exec D regs hlen h3 h4e h5e h6
          let r1 := (regs.set 4 (if D (true :: false :: encPair x w) || D
            (true :: true :: encPair x w) then [true] else [])).set
            5 (if D (true :: false :: encPair x w) then [true] else [])
          refine ⟨_, _, r1, by simp [r1, hlen],
            by dsimp only [r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega)],
            by dsimp only [r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega)],
            by dsimp only [r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h2],
            by dsimp only [r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h3],
            by dsimp only [r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h6],
            by dsimp only [r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h7],
            resSoundAny_checkBoth D x w m hwlt regs hlen,
            (by rw [h4e]; intro h; cases h), fun hval => by
              dsimp only [r1]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)]
              rcases hval with h | h <;> simp [h], ProgExec.popEmpty h4e hchk⟩
        · let r1a := regs.set 4 []
          have hp4 : ProgExec D (.push 4 true) r1a regs 1 [] := by
            have h := ProgExec.push (A := D) 4 true r1a
            have hset : r1a.set 4 [true] = regs := by
              refine regs_eq_of_getD' (by simp [r1a]) fun i => ?_
              by_cases hi : i = 4
              · subst hi; rw [getD_set_self' (by simp [r1a, hlen]), h4t]
              · rw [getD_set_ne' (Ne.symm hi), getD_set_ne' (Ne.symm hi)]
            rw [getD_set_self' (by omega), hset] at h; exact h
          exact ⟨2, [], regs, hlen, rfl, rfl, h2, h3, h6, h7, Or.inr ⟨h4t, h5s⟩, fun _ => h4t, fun _ => h4t,
            ProgExec.popTrue h4t hp4⟩
      obtain ⟨t1, tr1, r1, hr1len, h01, h11, h21, h31, h61, h71, hsound1, hpres1, hval1, hchkE⟩ := hchkStep
      obtain ⟨tN, _, hnxtE⟩ := nextWordProg_exec D r1 hr1len h61 h71
      rw [h11, h21] at hnxtE
      let r2 := (r1.set 1 (nextWord w)).set 2 (if w.all (· == true) then restClk else bClk :: restClk)
      have h02 : r2.getD 0 [] = x := by dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h01]
      have h12 : r2.getD 1 [] = nextWord w := by
        dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)]
      have h22 : r2.getD 2 [] = if w.all (· == true) then restClk else bClk :: restClk :=
        getD_set_self' (by simp [hr1len])
      have h42 : r2.getD 4 [] = r1.getD 4 [] := by
        dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega)]
      have hwc2 : (nextWord w).length + (r2.getD 2 []).length = m + 1 := by
        rw [nextWord_length, h22]; rw [h2, List.length_cons] at hwc
        cases w.all (· == true) <;> simp <;> omega
      have hsound2 : ResSoundAny D x m r2 := by
        rcases hsound1 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · left; exact ⟨by rw [h42, h4], by dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h5]⟩
        · right
          refine ⟨by rw [h42, h4], ?_⟩
          dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega)]; exact h5
      obtain ⟨tR, trR, regs', hlen', h0', hsound', hpresR, hcov', hrec⟩ := ih r2 (by simp [r2, hr1len])
        (by rw [h12]; exact hwc2) (by rw [h12, wordIndex_nextWord]; omega)
        (by dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h31])
        (by dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h61])
        (by dsimp only [r2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h71]) (by rwa [h02])
      rw [h02] at h0' hsound' hcov'; rw [h12, wordIndex_nextWord] at hcov'; rw [h42] at hpresR
      refine ⟨_, _, regs', hlen', h0', hsound', fun h4t => hpresR (hpres1 h4t), fun w' hw' hwi hvw => ?_,
        ProgExec.whileStep (by omega) h2 (ProgExec.seq hchkE hnxtE) hrec⟩
      by_cases heq : wordIndex w' = wordIndex w
      · have hwEq : w' = w := wordIndex_inj heq
        subst hwEq; exact hpresR (hval1 hvw)
      · exact hcov' w' hw' (by omega) hvw

private theorem selfCheckDriver_exec (c d : Nat) :
    ∃ cP dP, ∀ (D : Word → Bool) (x : Word),
      let m := polyBound c d x.length
      (∃ t rFin tr, rFin.length = 12 ∧ ResSoundAny D x m rFin ∧
        (∀ w, w.length ≤ m → ValidWit D x w → rFin.getD 4 [] = [true]) ∧
        ProgExec D (selfCheckProg c d) (initConfig (selfCheckDriver c d) x).regs rFin t tr) ∧
      ((∀ suf, D (false :: encPair x suf) = true ↔ ∃ pre, (pre ++ suf).length ≤ m ∧ ValidWit D x (pre ++ suf)) →
        (∃ w, w.length ≤ m ∧ ValidWit D x w) →
        ∃ t rFin tr, t ≤ polyBound cP dP x.length ∧ rFin.length = 12 ∧ ResSoundAny D x m rFin ∧
          rFin.getD 4 [] = [true] ∧
          ProgExec D (selfCheckProg c d) (initConfig (selfCheckDriver c d) x).regs rFin t tr) := by
  obtain ⟨cI, dI, hI⟩ := polyUnaryProg_exec (fun _ => false) c d 0 2 6 7 8 9 10
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨c1, d1, h1⟩ := polyBound_add_exists 80 1 (56 * c + 151) d
  obtain ⟨c2, d2, h2⟩ := polyBound_mul_exists c d c1 d1
  obtain ⟨c3, d3, h3⟩ := polyBound_add_exists cI dI (c2 + 50) d2
  obtain ⟨cP, dP, hP⟩ := polyBound_add_exists c3 d3 40 1
  refine ⟨cP, dP, fun D x => ?_⟩
  set m := polyBound c d x.length
  let r0 := (initConfig (selfCheckDriver c d) x).regs
  have hr0len : r0.length = 12 := by simp [r0, initConfig, selfCheckDriver, progToMachine]
  have hr0_0 : r0.getD 0 [] = x := by simp [r0, initConfig]
  have hr0_z : ∀ r, 1 ≤ r → r0.getD r [] = [] := fun r hr => by
    cases r with
    | zero => omega
    | succ k =>
      have h0eq : r0 = x :: List.replicate 11 [] := rfl
      rw [h0eq, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      by_cases hk : k < 11
      · rw [List.getElem?_replicate]; simp [hk]
      · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
  obtain ⟨tC0, trC0, htC0, hchk0⟩ := checkBothProg_exec D r0 hr0len (hr0_z 3 (by omega))
    (hr0_z 4 (by omega)) (hr0_z 5 (by omega)) (hr0_z 6 (by omega))
  rw [hr0_0, hr0_z 1 (by omega)] at htC0 hchk0
  let r1 := (r0.set 4 (if D (true :: false :: encPair x []) || D
    (true :: true :: encPair x []) then [true] else [])).set
    5 (if D (true :: false :: encPair x []) then [true] else [])
  have hr1len : r1.length = 12 := by simp [r1, hr0len]
  have hr1_0 : r1.getD 0 [] = x := by dsimp only [r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr0_0]
  have hr1_z : ∀ r, 1 ≤ r → r ≠ 4 → r ≠ 5 → r1.getD r [] = [] := fun r hr h4 h5 => by
    dsimp only [r1]; rw [getD_set_ne' (Ne.symm h5), getD_set_ne' (Ne.symm h4), hr0_z r hr]
  have hind : ∀ {p : Prog} {a b : List Word} {t : Nat} {tr : Trace}, p.IsQueryFree →
      ProgExec (fun _ => false) p a b t tr → ProgExec D p a b t tr := by
    intro p a b t tr hqfP hE; induction hE with
    | skip r => exact ProgExec.skip r
    | push r bv rs => exact ProgExec.push r bv rs
    | seq _ _ ih1 ih2 => exact ProgExec.seq (ih1 hqfP.1) (ih2 hqfP.2)
    | popEmpty h _ ih => exact ProgExec.popEmpty h (ih hqfP.1)
    | popFalse h _ ih => exact ProgExec.popFalse h (ih hqfP.2.1)
    | popTrue h _ ih => exact ProgExec.popTrue h (ih hqfP.2.2)
    | whileEmpty h => exact ProgExec.whileEmpty h
    | whileStep h1 h2 _ _ ih1 ih2 => exact ProgExec.whileStep h1 h2 (ih1 hqfP) (ih2 hqfP)
    | query _ _ => exact False.elim hqfP
  have hqfU := polyUnaryProg_queryFree c d 0 2 6 7 8 9 10
  obtain ⟨wClk, tU, hwClk, htU, hexU0⟩ := hI r1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (hr1_z 2 (by omega) (by omega) (by omega)) (hr1_z 6 (by omega) (by omega) (by omega))
    (hr1_z 7 (by omega) (by omega) (by omega)) (hr1_z 8 (by omega) (by omega) (by omega))
    (hr1_z 9 (by omega) (by omega) (by omega)) (hr1_z 10 (by omega) (by omega) (by omega))
  rw [hr1_0] at hwClk htU
  have hexU : ProgExec D (polyUnaryProg c d 0 2 6 7 8 9 10) r1 (r1.set 2 wClk) tU [] := hind hqfU hexU0
  let r2 := r1.set 2 wClk
  have hr2len : r2.length = 12 := by simp [r2, hr1len]
  have hr2_0 : r2.getD 0 [] = x := by dsimp only [r2]; rw [getD_set_ne' (by omega), hr1_0]
  have hr2_1 : r2.getD 1 [] = [] := by
    dsimp only [r2]; rw [getD_set_ne' (by omega), hr1_z 1 (by omega) (by omega) (by omega)]
  have hr2_sound : ResSoundAny D x m r2 := by
    have hs1 := resSoundAny_checkBoth D x [] m (by simp) r0 hr0len
    rcases hs1 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · left; exact ⟨by dsimp only [r2]; rw [getD_set_ne' (by omega), h4],
      by dsimp only [r2]; rw [getD_set_ne' (by omega), h5]⟩
    · right; exact ⟨by dsimp only [r2]; rw [getD_set_ne' (by omega), h4],
      by dsimp only [r2]; rw [getD_set_ne' (by omega)]; exact h5⟩
  have hr2_not : r2.getD 4 [] = [] → ¬ ValidWit D x [] := fun h4 hval => by
    dsimp only [r2, r1] at h4; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_self' (by omega)] at h4
    rcases hval with h | h <;> simp [h] at h4
  obtain ⟨tP1, trP1, r3, htP1, hr3len, hr3_0, hr3_2, hr3_3, hr3_6, hr3_7, hr3_sound, hr3_comp, hexP1⟩ :=
    phase1_exec D m m r2 hr2len (by dsimp only [r2]; rw [getD_set_self' (by omega), hwClk])
      (by rw [hr2_1]; simp) (fun _ => by rw [hr2_1]; simp)
      (by dsimp only [r2]; rw [getD_set_ne' (by omega), hr1_z 3 (by omega) (by omega) (by omega)])
      (by dsimp only [r2]; rw [getD_set_ne' (by omega), hr1_z 6 (by omega) (by omega) (by omega)])
      (by rwa [hr2_0]) (by rw [hr2_0, hr2_1]; exact hr2_not)
  rw [hr2_0] at hr3_0 hr3_sound hr3_comp htP1; rw [hr2_1] at hr3_comp
  constructor
  · rcases hr3_sound with ⟨h4e, h5e⟩ | ⟨h4t, h5s⟩
    · have hclr1 := clearReg_exec D 1 r3 (by omega)
      let r4 := r3.set 1 []
      have hr4len : r4.length = 12 := by simp [r4, hr3len]
      have hr4_0 : r4.getD 0 [] = x := by dsimp only [r4]; rw [getD_set_ne' (by omega), hr3_0]
      have hr4_z : ∀ r, 7 ≤ r → r < 12 → r4.getD r [] = [] := fun r h7 h12 => by
        dsimp only [r4]; rw [getD_set_ne' (by omega), hr3_7 r h7 h12]; dsimp only [r2]
        rw [getD_set_ne' (by omega), hr1_z r (by omega) (by omega) (by omega)]
      obtain ⟨wClk2, tU2, hwClk2, _, hexU20⟩ := hI r4 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by dsimp only [r4]; rw [getD_set_ne' (by omega), hr3_2])
        (by dsimp only [r4]; rw [getD_set_ne' (by omega), hr3_6])
        (hr4_z 7 (by omega) (by omega)) (hr4_z 8 (by omega) (by omega))
        (hr4_z 9 (by omega) (by omega)) (hr4_z 10 (by omega) (by omega))
      rw [hr4_0] at hwClk2
      have hexU2 := hind hqfU hexU20
      let r5 := r4.set 2 wClk2; let r6 := r5.set 2 (true :: wClk2)
      have hp2 : ProgExec D (.push 2 true) r5 r6 1 [] := by
        have h := ProgExec.push (A := D) 2 true r5; rwa [getD_set_self' (by omega)] at h
      have hr6_0 : r6.getD 0 [] = x := by
        dsimp only [r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr4_0]
      have hr6_1 : r6.getD 1 [] = [] := by
        dsimp only [r6, r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_self' (by omega)]
      have hr6_sound : ResSoundAny D x m r6 := Or.inl
        ⟨by dsimp only [r6, r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
          h4e],
         by dsimp only [r6, r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
           h5e]⟩
      obtain ⟨tP2, trP2, rFin, hlenF, _, hsoundF, _, hcovF, hexP2⟩ :=
        phase2_exec D m (2 ^ (m + 1) - 1) r6 (by simp [r6, r5, hr4len])
          (by rw [hr6_1]; dsimp only [r6]; rw [getD_set_self' (by simp [r5, hr4len])]; simp [hwClk2, m])
          (by rw [hr6_1]; simp [wordIndex, binVal])
          (by dsimp only [r6, r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            hr3_3])
          (by dsimp only [r6, r5, r4]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            hr3_6])
          (by dsimp only [r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            hr4_z 7 (by omega) (by omega)])
          (by rwa [hr6_0])
      rw [hr6_0] at hsoundF hcovF; rw [hr6_1] at hcovF
      exact ⟨_, rFin, _, hlenF, hsoundF, fun w hw hvw => hcovF w hw (by simp [wordIndex, binVal]) hvw,
        ProgExec.seq hchk0 (ProgExec.seq hexU (ProgExec.seq hexP1
          (ProgExec.popEmpty h4e (ProgExec.seq hclr1 (ProgExec.seq hexU2 (ProgExec.seq hp2 hexP2))))))⟩
    · let r3a := r3.set 4 []
      have hp4 : ProgExec D (.push 4 true) r3a r3 1 [] := by
        have h := ProgExec.push (A := D) 4 true r3a
        have hset : r3a.set 4 [true] = r3 := by
          refine regs_eq_of_getD' (by simp [r3a]) fun i => ?_
          by_cases hi : i = 4
          · subst hi; rw [getD_set_self' (by simp [r3a, hr3len]), h4t]
          · rw [getD_set_ne' (Ne.symm hi), getD_set_ne' (Ne.symm hi)]
        rw [getD_set_self' (by omega), hset] at h; exact h
      exact ⟨_, r3, _, hr3len, Or.inr ⟨h4t, h5s⟩, fun _ _ _ => h4t,
        ProgExec.seq hchk0 (ProgExec.seq hexU (ProgExec.seq hexP1 (ProgExec.popTrue h4t hp4)))⟩
  · intro hOr ⟨w, hw, hvw⟩
    have h4t : r3.getD 4 [] = [true] := hr3_comp hOr (Or.inr ⟨w, by simpa using hw, by simpa using hvw⟩)
    let r3a := r3.set 4 []
    have hp4 : ProgExec D (.push 4 true) r3a r3 1 [] := by
      have h := ProgExec.push (A := D) 4 true r3a
      have hset : r3a.set 4 [true] = r3 := by
        refine regs_eq_of_getD' (by simp [r3a]) fun i => ?_
        by_cases hi : i = 4
        · subst hi; rw [getD_set_self' (by simp [r3a, hr3len]), h4t]
        · rw [getD_set_ne' (Ne.symm hi), getD_set_ne' (Ne.symm hi)]
      rw [getD_set_self' (by omega), hset] at h; exact h
    have htime : tC0 + (tU + (tP1 + (1 + 1))) ≤ polyBound cP dP x.length := by
      set n := x.length
      have hlin1 : 80 * n + 56 * (m + 1) + 95 ≤ polyBound c1 d1 n := by
        have h80 : 80 * n ≤ polyBound 80 1 n := by unfold polyBound; simp; omega
        have h56 : 56 * (m + 1) + 95 ≤ polyBound (56 * c + 151) d n := by
          dsimp only [m]; unfold polyBound; have := Nat.one_le_pow d (n + 1) (Nat.succ_pos _); nlinarith
        have := h1 n; omega
      have hprod : m * (80 * n + 56 * (m + 1) + 95) ≤ polyBound c2 d2 n :=
        Nat.le_trans (Nat.mul_le_mul_left m hlin1) (h2 n)
      have h3' : polyBound cI dI n + polyBound c2 d2 n + 50 ≤ polyBound c3 d3 n := by
        have h250 : polyBound c2 d2 n + 50 ≤ polyBound (c2 + 50) d2 n := by
          unfold polyBound; have := Nat.one_le_pow d2 (n + 1) (Nat.succ_pos _); nlinarith
        have := h3 n; omega
      have h40 : 40 * n ≤ polyBound 40 1 n := by unfold polyBound; simp; omega
      have := hP n; simp only [List.length_nil] at htC0; omega
    exact ⟨tC0 + (tU + (tP1 + (1 + 1))), r3, _, htime, hr3len, hr3_sound, h4t,
      ProgExec.seq hchk0 (ProgExec.seq hexU (ProgExec.seq hexP1 (ProgExec.popTrue h4t hp4)))⟩

/-- Unified robustness and polynomial helping specification for `selfCheckMachine V_yes V_no c d`:
    (1) `IsRobust (selfCheckMachine V_yes V_no c d) L` whenever `V_yes` characterizes `L` and `V_no`
    is sound for `!L`; (2) runs in polynomial time under `prefixOracleTwo V_yes V_no c d` on every
    input `x` possessing a verified `V_yes` or `V_no` witness of length `≤ polyBound c d |x|`. -/
theorem selfCheckMachine_spec {V_yes V_no : OracleMachine} {c d : Nat} {L : Word → Bool}
    (hqfY : QueryFree V_yes) (hqfN : QueryFree V_no)
    (hTotYes : ∀ x w, w.length ≤ polyBound c d x.length →
      ∃ b, AcceptsIn V_yes (fun _ => false) (encPair x w) (polyBound c d x.length) b)
    (hTotNo : ∀ x w, w.length ≤ polyBound c d x.length →
      ∃ b, AcceptsIn V_no (fun _ => false) (encPair x w) (polyBound c d x.length) b)
    (hYes : ∀ x, L x = true ↔ ∃ w, w.length ≤ polyBound c d x.length ∧
      AcceptsIn V_yes (fun _ => false) (encPair x w) (polyBound c d x.length) true)
    (hNoSound : ∀ x w, w.length ≤ polyBound c d x.length →
      AcceptsIn V_no (fun _ => false) (encPair x w) (polyBound c d x.length) true → L x = false) :
    IsRobust (selfCheckMachine V_yes V_no c d) L ∧
    ∃ cF dF, ∀ x,
      (L x = true ∨ ∃ w, w.length ≤ polyBound c d x.length ∧
        AcceptsIn V_no (fun _ => false) (encPair x w) (polyBound c d x.length) true) →
      AcceptsIn (selfCheckMachine V_yes V_no c d) (prefixOracleTwo V_yes V_no c d) x
        (polyBound cF dF x.length) (L x) := by
  let VY := clockedMachine V_yes c d; let VN := clockedMachine V_no c d
  obtain ⟨cY, dY, hTotY, hSimY⟩ := clockedMachine_spec V_yes c d
  obtain ⟨cN, dN, hTotN, hSimN⟩ := clockedMachine_spec V_no c d
  obtain ⟨cD, dD, hDisp⟩ := dispatchOracle_spec (clockedMachine_queryFree hqfY c d)
    (clockedMachine_queryFree hqfN c d)
    (fun z => by obtain ⟨b, tr, h⟩ := hTotY (fun _ => false) z; exact ⟨b, tr, h⟩)
    (fun z => by obtain ⟨b, tr, h⟩ := hTotN (fun _ => false) z; exact ⟨b, tr, h⟩)
  obtain ⟨cP, dP, hDrv⟩ := selfCheckDriver_exec c d
  have hYiff : ∀ x w, w.length ≤ polyBound c d x.length →
      (AcceptsIn VY (fun _ => false) (encPair x w) (polyBound cY dY (encPair x w).length) true ↔
       AcceptsIn V_yes (fun _ => false) (encPair x w) (polyBound c d x.length) true) := by
    intro x w hw
    have hxle : x.length ≤ (encPair x w).length := by simp [encPair_length]; omega
    obtain ⟨b, tr, hb⟩ := hTotYes x w hw
    have hVY := hSimY (fun _ => false) (encPair x w) b tr
      (runWithTrace_mono V_yes (fun _ => false) (encPair x w) (polyBound_mono c d hxle) hb)
    constructor
    · rintro ⟨tr', h'⟩
      have hbT : b = true := (Prod.mk.inj (runWithTrace_unique VY (fun _ => false) (encPair x w) hVY h')).1
      subst hbT; exact ⟨tr, hb⟩
    · rintro ⟨tr', h'⟩
      have hbT : b = true := (Prod.mk.inj (runWithTrace_unique V_yes (fun _ => false) (encPair x w) hb h')).1
      subst hbT; exact ⟨tr, hVY⟩
  have hNiff : ∀ x w, w.length ≤ polyBound c d x.length →
      (AcceptsIn VN (fun _ => false) (encPair x w) (polyBound cN dN (encPair x w).length) true ↔
       AcceptsIn V_no (fun _ => false) (encPair x w) (polyBound c d x.length) true) := by
    intro x w hw
    have hxle : x.length ≤ (encPair x w).length := by simp [encPair_length]; omega
    obtain ⟨b, tr, hb⟩ := hTotNo x w hw
    have hVN := hSimN (fun _ => false) (encPair x w) b tr
      (runWithTrace_mono V_no (fun _ => false) (encPair x w) (polyBound_mono c d hxle) hb)
    constructor
    · rintro ⟨tr', h'⟩
      have hbT : b = true := (Prod.mk.inj (runWithTrace_unique VN (fun _ => false) (encPair x w) hVN h')).1
      subst hbT; exact ⟨tr, hb⟩
    · rintro ⟨tr', h'⟩
      have hbT : b = true := (Prod.mk.inj (runWithTrace_unique V_no (fun _ => false) (encPair x w) hb h')).1
      subst hbT; exact ⟨tr, hVN⟩
  have hDY : ∀ A x w, w.length ≤ polyBound c d x.length →
      (dispatchFun VY VN cY dY cN dN A (true :: false :: encPair x w) = true ↔
       AcceptsIn V_yes (fun _ => false) (encPair x w) (polyBound c d x.length) true) := fun A x w hw => by
    simp only [dispatchFun, decide_eq_true_eq]; exact hYiff x w hw
  have hDN : ∀ A x w, w.length ≤ polyBound c d x.length →
      (dispatchFun VY VN cY dY cN dN A (true :: true :: encPair x w) = true ↔
       AcceptsIn V_no (fun _ => false) (encPair x w) (polyBound c d x.length) true) := fun A x w hw => by
    simp only [dispatchFun, decide_eq_true_eq]; exact hNiff x w hw
  have hResEq : ∀ (A : Word → Bool) (x : Word) (rFin : List Word),
      ResSoundAny (dispatchFun VY VN cY dY cN dN A) x (polyBound c d x.length) rFin →
      (L x = true → rFin.getD 4 [] = [true]) →
      (!(rFin.getD 5 []).isEmpty) = L x := by
    intro A x rFin hsound hL4
    cases hLx : L x
    · rcases hsound with ⟨_, h5⟩ | ⟨_, ⟨h5, w, hw, hy⟩ | ⟨h5, _⟩⟩
      · rw [h5]; rfl
      · have hacc := (hDY A x w hw).mp hy
        have hLt : L x = true := (hYes x).mpr ⟨w, hw, hacc⟩
        rw [hLx] at hLt; cases hLt
      · rw [h5]; rfl
    · have h4t := hL4 hLx
      rcases hsound with ⟨h4e, _⟩ | ⟨_, ⟨h5, _⟩ | ⟨_, w, hw, hn⟩⟩
      · rw [h4t] at h4e; cases h4e
      · rw [h5]; rfl
      · have hLf := hNoSound x w hw ((hDN A x w hw).mp hn)
        rw [hLx] at hLf; cases hLf
  have hDrv_to_comp : ∀ (A : Word → Bool) (x : Word) (t : Nat) (rFin : List Word) (tr : Trace),
      ProgExec (dispatchFun VY VN cY dY cN dN A) (selfCheckProg c d)
        (initConfig (selfCheckDriver c d) x).regs rFin t tr →
      (!(rFin.getD 5 []).isEmpty) = L x →
      AcceptsIn (selfCheckMachine V_yes V_no c d) A x
        ((t + 2) * (18 * (x.length + (t + 2)) + 5 * polyBound cD dD (x.length + (t + 2)) +
          2 * (dispatchOracle VY VN).numRegs + 20) + 1) (L x) := by
    intro A x t rFin tr hex hEq
    have hrunDrv : AcceptsIn (selfCheckDriver c d) (dispatchFun VY VN cY dY cN dN A) x (t + 2) (L x) := by
      refine ⟨tr.reverse, ?_⟩
      have h := progToMachine_runWithTrace (numRegs := 11) (outReg := 5) hex
      rwa [hEq] at h
    exact composeOracle_sim (selfCheckDriver c d) (dispatchOracle VY VN) A
      (dispatchFun VY VN cY dY cN dN A) (polyBound cD dD) (fun _ _ h => polyBound_mono cD dD h)
      (fun q => ⟨polyBound cD dD q.length, le_refl _, hDisp A q⟩) x hrunDrv
  constructor
  · intro A x
    obtain ⟨⟨t, rFin, tr, _, hsound, hcov, hex⟩, _⟩ := hDrv (dispatchFun VY VN cY dY cN dN A) x
    have hL4 : L x = true → rFin.getD 4 [] = [true] := fun hLx => by
      obtain ⟨w, hw, hacc⟩ := (hYes x).mp hLx
      exact hcov w hw (Or.inl ((hDY A x w hw).mpr hacc))
    exact ⟨_, hDrv_to_comp A x t rFin tr hex (hResEq A x rFin hsound hL4)⟩
  · obtain ⟨cP2, dP2, hP2⟩ := polyBound_add_exists cP dP 2 0
    obtain ⟨cF, dF, hPoly⟩ := composeOracle_poly_bound cP2 dP2 cD dD (dispatchOracle VY VN).numRegs
    refine ⟨cF, dF, fun x hWit => ?_⟩
    let H := prefixOracleTwo V_yes V_no c d
    let D := dispatchFun VY VN cY dY cN dN H
    have hOr : ∀ suf, D (false :: encPair x suf) = true ↔
        ∃ pre, (pre ++ suf).length ≤ polyBound c d x.length ∧ ValidWit D x (pre ++ suf) := by
      intro suf; simp only [D, dispatchFun, H, prefixOracleTwo, decPair_encPair, decide_eq_true_eq]
      constructor
      · rintro ⟨pre, hlen, hacc⟩; refine ⟨pre, hlen, ?_⟩
        rcases hacc with hy | hn
        · exact Or.inl ((hDY H x _ hlen).mpr hy)
        · exact Or.inr ((hDN H x _ hlen).mpr hn)
      · rintro ⟨pre, hlen, hval⟩; refine ⟨pre, hlen, ?_⟩
        rcases hval with hy | hn
        · exact Or.inl ((hDY H x _ hlen).mp hy)
        · exact Or.inr ((hDN H x _ hlen).mp hn)
    have hexW : ∃ w, w.length ≤ polyBound c d x.length ∧ ValidWit D x w := by
      rcases hWit with hLx | ⟨w, hw, hacc⟩
      · obtain ⟨w, hw, hacc⟩ := (hYes x).mp hLx; exact ⟨w, hw, Or.inl ((hDY H x w hw).mpr hacc)⟩
      · exact ⟨w, hw, Or.inr ((hDN H x w hw).mpr hacc)⟩
    obtain ⟨_, hfast⟩ := hDrv D x
    obtain ⟨t, rFin, tr, ht, _, hsound, h4t, hex⟩ := hfast hOr hexW
    have h2le : 2 ≤ polyBound 2 0 x.length := by unfold polyBound; simp
    have ht2 : t + 2 ≤ polyBound cP2 dP2 x.length := by have := hP2 x.length; omega
    have hrunDrv : AcceptsIn (selfCheckDriver c d) D x (polyBound cP2 dP2 x.length) (L x) := by
      refine ⟨tr.reverse, runWithTrace_mono _ D x ht2 ?_⟩
      have h := progToMachine_runWithTrace (numRegs := 11) (outReg := 5) hex
      rwa [hResEq H x rFin hsound (fun _ => h4t)] at h
    obtain ⟨trOut, hOut⟩ := composeOracle_sim (selfCheckDriver c d) (dispatchOracle VY VN) H D
      (polyBound cD dD) (fun _ _ h => polyBound_mono cD dD h)
      (fun q => ⟨polyBound cD dD q.length, le_refl _, hDisp H q⟩) x hrunDrv
    exact ⟨trOut, runWithTrace_mono _ H x (hPoly x.length) hOut⟩

private def boundedSplitProg (rIn rClk rRem rRev : Nat) : Prog :=
  .whileNonEmpty rClk
    (.seq (.popBranch rClk .skip .skip .skip)
      (.popBranch rIn (.push rRem true) (.push rRev false) (.push rRev true)))

private theorem boundedSplitProg_queryFree (rIn rClk rRem rRev : Nat) :
    (boundedSplitProg rIn rClk rRem rRev).IsQueryFree := by
  simp [boundedSplitProg, Prog.IsQueryFree]

private theorem boundedSplitProg_exec (A : Word → Bool) (rIn rClk rRem rRev : Nat)
    (h1 : rIn ≠ rClk) (h2 : rIn ≠ rRem) (h3 : rIn ≠ rRev)
    (h4 : rClk ≠ rRem) (h5 : rClk ≠ rRev) (h6 : rRem ≠ rRev) :
    ∀ (k : Nat) (regs : List Word),
      rIn < regs.length → rClk < regs.length → rRem < regs.length → rRev < regs.length →
      (regs.getD rClk []).length = k →
      ∃ t regs', t ≤ 6 * k + 1 ∧ regs'.length = regs.length ∧
        regs'.getD rClk [] = [] ∧
        (if (regs.getD rIn []).length ≤ k then
          regs'.getD rIn [] = [] ∧
          regs'.getD rRev [] = (regs.getD rIn []).reverse ++ regs.getD rRev [] ∧
          (regs'.getD rRem []).length = (regs.getD rRem []).length + (k - (regs.getD rIn []).length)
        else regs'.getD rIn [] ≠ []) ∧
        (∀ r, r ≠ rIn → r ≠ rClk → r ≠ rRem → r ≠ rRev → regs'.getD r [] = regs.getD r []) ∧
        ProgExec A (boundedSplitProg rIn rClk rRem rRev) regs regs' t [] := by
  intro k; induction k with
  | zero =>
    intro regs _ _ _ _ hC
    have hCn : regs.getD rClk [] = [] := List.eq_nil_of_length_eq_zero hC
    refine ⟨1, regs, by simp, rfl, hCn, ?_, fun _ _ _ _ _ => rfl, ProgExec.whileEmpty hCn⟩
    split_ifs with hle
    · have hIn : regs.getD rIn [] = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hIn]; simp
    · intro hIn; rw [hIn] at hle; simp at hle
  | succ k ih =>
    intro regs hIlt hClt hMlt hVlt hClen
    cases hC : regs.getD rClk [] with
    | nil => rw [hC] at hClen; simp at hClen
    | cons bc tc =>
      have htc : tc.length = k := by rw [hC] at hClen; simp at hClen; omega
      let r1 := regs.set rClk tc
      have hpC : ProgExec A (.popBranch rClk .skip .skip .skip) regs r1 2 [] := by
        cases bc
        · exact ProgExec.popFalse hC (ProgExec.skip _)
        · exact ProgExec.popTrue hC (ProgExec.skip _)
      cases hI : regs.getD rIn [] with
      | nil =>
        have hI1 : r1.getD rIn [] = [] := by dsimp only [r1]; rw [getD_set_ne' h1.symm, hI]
        let r2 := r1.set rRem (true :: regs.getD rRem [])
        have hpI : ProgExec A (.popBranch rIn (.push rRem true) (.push rRev false) (.push rRev true)) r1 r2 2 [] := by
          have h := ProgExec.push (A := A) rRem true r1
          rw [show r1.getD rRem [] = regs.getD rRem [] by dsimp only [r1]; rw [getD_set_ne' h4]] at h
          exact ProgExec.popEmpty hI1 h
        obtain ⟨tR, regs', htR, hlen', hC', hRes', hOth', hexR⟩ :=
          ih r2 (by simp [r2, r1, hIlt]) (by simp [r2, r1, hClt]) (by simp [r2, r1, hMlt]) (by simp [r2, r1, hVlt])
            (by dsimp only [r2, r1]; rw [getD_set_ne' h4.symm, getD_set_self' hClt]; exact htc)
        have hr2I : r2.getD rIn [] = [] := by dsimp only [r2]; rw [getD_set_ne' h2.symm, hI1]
        have hr2V : r2.getD rRev [] = regs.getD rRev [] := by
          dsimp only [r2, r1]; rw [getD_set_ne' h6, getD_set_ne' h5]
        have hr2M : r2.getD rRem [] = true :: regs.getD rRem [] := by
          dsimp only [r2]; rw [getD_set_self' (by simp [r1, hMlt])]
        rw [hr2I, hr2V, hr2M] at hRes'; simp only [List.length_nil, Nat.zero_le, ↓reduceIte,
          List.reverse_nil, List.nil_append, List.length_cons, Nat.sub_zero] at hRes'
        refine ⟨_, regs', by omega, by simp [hlen', r2, r1], hC', ?_, fun r hri hrc hrm hrv => ?_,
          ProgExec.whileStep hClt hC (ProgExec.seq hpC hpI) hexR⟩
        · simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.reverse_nil, List.nil_append, Nat.sub_zero]
          exact ⟨hRes'.1, hRes'.2.1, by omega⟩
        · rw [hOth' r hri hrc hrm hrv]; dsimp only [r2, r1]
          rw [getD_set_ne' hrm.symm, getD_set_ne' hrc.symm]
      | cons bi ti =>
        have hI1 : r1.getD rIn [] = bi :: ti := by dsimp only [r1]; rw [getD_set_ne' h1.symm, hI]
        let r1a := r1.set rIn ti
        let r2 := r1a.set rRev (bi :: regs.getD rRev [])
        have hpI : ProgExec A (.popBranch rIn (.push rRem true) (.push rRev false) (.push rRev true)) r1 r2 2 [] := by
          have hr1aV : r1a.getD rRev [] = regs.getD rRev [] := by
            dsimp only [r1a, r1]; rw [getD_set_ne' h3, getD_set_ne' h5]
          cases bi
          · have h := ProgExec.push (A := A) rRev false r1a; rw [hr1aV] at h; exact ProgExec.popFalse hI1 h
          · have h := ProgExec.push (A := A) rRev true r1a; rw [hr1aV] at h; exact ProgExec.popTrue hI1 h
        obtain ⟨tR, regs', htR, hlen', hC', hRes', hOth', hexR⟩ :=
          ih r2 (by simp [r2, r1a, r1, hIlt]) (by simp [r2, r1a, r1, hClt])
            (by simp [r2, r1a, r1, hMlt]) (by simp [r2, r1a, r1, hVlt])
            (by dsimp only [r2, r1a, r1]; rw [getD_set_ne' h5.symm, getD_set_ne' h1, getD_set_self' hClt]; exact htc)
        have hr2I : r2.getD rIn [] = ti := by
          dsimp only [r2, r1a]; rw [getD_set_ne' h3.symm, getD_set_self' (by simp [r1, hIlt])]
        have hr2V : r2.getD rRev [] = bi :: regs.getD rRev [] := by
          dsimp only [r2]; rw [getD_set_self' (by simp [r1a, r1, hVlt])]
        have hr2M : r2.getD rRem [] = regs.getD rRem [] := by
          dsimp only [r2, r1a, r1]; rw [getD_set_ne' h6.symm, getD_set_ne' h2, getD_set_ne' h4]
        rw [hr2I, hr2V, hr2M] at hRes'
        refine ⟨_, regs', by omega, by simp [hlen', r2, r1a, r1], hC', ?_, fun r hri hrc hrm hrv => ?_,
          ProgExec.whileStep hClt hC (ProgExec.seq hpC hpI) hexR⟩
        · simp only [List.length_cons, Nat.succ_le_succ_iff, List.reverse_cons, List.append_assoc,
            List.singleton_append, Nat.succ_sub_succ_eq_sub]; exact hRes'
        · rw [hOth' r hri hrc hrm hrv]; dsimp only [r2, r1a, r1]
          rw [getD_set_ne' hrv.symm, getD_set_ne' hri.symm, getD_set_ne' hrc.symm]

private def lenLeProg (rW rClk rFlag : Nat) : Prog :=
  .whileNonEmpty rW (.seq (.popBranch rW .skip .skip .skip) (.popBranch rClk (clearReg rFlag) .skip .skip))

private theorem lenLeProg_queryFree (rW rClk rFlag : Nat) : (lenLeProg rW rClk rFlag).IsQueryFree := by
  simp [lenLeProg, clearReg, Prog.IsQueryFree]

private theorem lenLeProg_exec (A : Word → Bool) (rW rClk rFlag : Nat)
    (hWC : rW ≠ rClk) (hWF : rW ≠ rFlag) (hCF : rClk ≠ rFlag) :
    ∀ (k : Nat) (regs : List Word),
      rW < regs.length → rClk < regs.length → rFlag < regs.length →
      (regs.getD rW []).length = k → (regs.getD rFlag [] = [true] ∨ regs.getD rFlag [] = []) →
      ∃ t regs', t ≤ 10 * k + 1 ∧ regs'.length = regs.length ∧
        regs'.getD rW [] = [] ∧ (regs'.getD rClk []).length ≤ (regs.getD rClk []).length ∧
        regs'.getD rFlag [] =
          (if k ≤ (regs.getD rClk []).length ∧ regs.getD rFlag [] = [true] then [true] else []) ∧
        (∀ r, r ≠ rW → r ≠ rClk → r ≠ rFlag → regs'.getD r [] = regs.getD r []) ∧
        ProgExec A (lenLeProg rW rClk rFlag) regs regs' t [] := by
  intro k; induction k with
  | zero =>
    intro regs _ _ _ hW hF
    have hWn : regs.getD rW [] = [] := List.eq_nil_of_length_eq_zero hW
    refine ⟨1, regs, by simp, rfl, hWn, le_refl _, ?_, fun _ _ _ _ => rfl, ProgExec.whileEmpty hWn⟩
    rcases hF with hF | hF <;> rw [hF] <;> simp
  | succ k ih =>
    intro regs hWlt hClt hFlt hWlen hF
    cases hW : regs.getD rW [] with
    | nil => rw [hW] at hWlen; simp at hWlen
    | cons bw tw =>
      have htw : tw.length = k := by rw [hW] at hWlen; simp at hWlen; omega
      let r1 := regs.set rW tw
      have hpW : ProgExec A (.popBranch rW .skip .skip .skip) regs r1 2 [] := by
        cases bw
        · exact ProgExec.popFalse hW (ProgExec.skip _)
        · exact ProgExec.popTrue hW (ProgExec.skip _)
      cases hC : regs.getD rClk [] with
      | nil =>
        have hC1 : r1.getD rClk [] = [] := by dsimp only [r1]; rw [getD_set_ne' hWC, hC]
        have hF1 : r1.getD rFlag [] = regs.getD rFlag [] := by dsimp only [r1]; rw [getD_set_ne' hWF]
        have hclr := clearReg_exec A rFlag r1 (by simp [r1, hFlt])
        let r2 := r1.set rFlag []
        have hFlen : (r1.getD rFlag []).length ≤ 1 := by rw [hF1]; rcases hF with h | h <;> rw [h] <;> simp
        obtain ⟨tR, regs', htR, hlen', hW', hCle', hF', hOth', hexR⟩ :=
          ih r2 (by simp [r2, r1, hWlt]) (by simp [r2, r1, hClt]) (by simp [r2, r1, hFlt])
            (by dsimp only [r2, r1]; rw [getD_set_ne' hWF.symm, getD_set_self' hWlt]; exact htw)
            (Or.inr (by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hFlt])]))
        have hr2C : r2.getD rClk [] = [] := by dsimp only [r2]; rw [getD_set_ne' hCF.symm, hC1]
        rw [hr2C] at hCle'
        refine ⟨_, regs', by omega, by simp [hlen', r2, r1], hW', hCle', ?_, fun r hrW hrC hrF => ?_,
          ProgExec.whileStep hWlt hW (ProgExec.seq hpW (ProgExec.popEmpty hC1 hclr)) hexR⟩
        · rw [hF']; dsimp only [r2]; rw [getD_set_self' (by simp [r1, hFlt])]; simp
        · rw [hOth' r hrW hrC hrF]; dsimp only [r2, r1]
          rw [getD_set_ne' hrF.symm, getD_set_ne' hrW.symm]
      | cons bc tc =>
        have hC1 : r1.getD rClk [] = bc :: tc := by dsimp only [r1]; rw [getD_set_ne' hWC, hC]
        let r2 := r1.set rClk tc
        have hpC : ProgExec A (.popBranch rClk (clearReg rFlag) .skip .skip) r1 r2 2 [] := by
          cases bc
          · exact ProgExec.popFalse hC1 (ProgExec.skip _)
          · exact ProgExec.popTrue hC1 (ProgExec.skip _)
        have hF2 : r2.getD rFlag [] = regs.getD rFlag [] := by
          dsimp only [r2, r1]; rw [getD_set_ne' hCF, getD_set_ne' hWF]
        obtain ⟨tR, regs', htR, hlen', hW', hCle', hF', hOth', hexR⟩ :=
          ih r2 (by simp [r2, r1, hWlt]) (by simp [r2, r1, hClt]) (by simp [r2, r1, hFlt])
            (by dsimp only [r2, r1]; rw [getD_set_ne' hWC.symm, getD_set_self' hWlt]; exact htw)
            (by rw [hF2]; exact hF)
        have hr2C : r2.getD rClk [] = tc := by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hClt])]
        rw [hr2C] at hCle' hF'
        refine ⟨_, regs', by omega, by simp [hlen', r2, r1], hW',
          by simp only [List.length_cons]; omega, ?_, fun r hrW hrC hrF => ?_,
          ProgExec.whileStep hWlt hW (ProgExec.seq hpW hpC) hexR⟩
        · rw [hF', hF2]; simp
        · rw [hOth' r hrW hrC hrF]; dsimp only [r2, r1]
          rw [getD_set_ne' hrC.symm, getD_set_ne' hrW.symm]

private theorem shiftPC_sim_start (V C : OracleMachine) (hqf : QueryFree V) (off rejPC : Nat)
    (hrej : C.code[rejPC]? = some (.halt false))
    (hoffH : C.code[off + V.code.length]? = some (.halt false))
    (hslice : CodeSlice C off (V.code.map (shiftPCInstr V.numRegs off V.code.length rejPC)))
    (A : Word → Bool) {t : Nat} {x : Word} {regsC : List Word} {ans : Bool} {tr : Trace}
    (hlenC : V.numRegs + 1 ≤ regsC.length)
    (hag : ∀ r ≤ V.numRegs, regsC.getD r [] = (initConfig V x).regs.getD r [])
    (hrun : runWithTrace V (fun _ => false) x t = some (ans, tr)) :
    runFrom C A t ⟨off, regsC, []⟩ = some (ans, []) := by
  have hsim := shiftPC_sim V C hqf off rejPC hrej hslice A t 0 (initConfig V x).regs regsC ans tr
    (by simp [initConfig]) hlenC hag hrun
  by_cases hlen : 0 < V.code.length
  · simpa [hlen] using hsim
  · have hzero : V.code.length = 0 := by omega
    rw [hzero, Nat.add_zero] at hoffH
    cases t with
    | zero => simp [runWithTrace, runFrom] at hrun
    | succ k =>
      have hV0 : V.code[0]? = none := List.getElem?_eq_none (by omega)
      simp only [runWithTrace, runFrom, stepConfig, initConfig, hV0] at hrun
      have hans : ans = false := (Prod.mk.inj (Option.some.inj hrun)).1.symm
      subst hans
      simp [runFrom, stepConfig, hoffH]

private def prefixPrepCore (c d : Nat) : Prog :=
  .seq (decWordProg 1 2 11 10 9)
    (.popBranch 11 .skip .skip
      (.seq (polyUnaryProg c d 2 4 6 7 8 9 10)
        (.seq (boundedSplitProg 0 4 5 6)
          (.popBranch 0
            (.seq (copyAppend 1 3 10)
              (.seq (revMove 6 3)
                (.seq (.push 11 true)
                  (.seq (lenLeProg 1 5 11)
                    (.popBranch 11 .skip .skip
                      (.seq (copyAppend 3 0 10)
                        (.seq (encWordProg 2 0 10)
                          (.seq (clearReg 2)
                            (.seq (clearReg 3)
                              (.seq (clearReg 5) (.push 11 true)))))))))))
            .skip .skip))))

private def prefixPrepProg2 (c d : Nat) : Prog :=
  .seq (decWordProg 0 1 11 10 9)
    (.popBranch 11 .skip .skip
      (.popBranch 0 .skip (prefixPrepCore c d) (.seq (.push 12 true) (prefixPrepCore c d))))

private theorem prefixPrepProg2_queryFree (c d : Nat) : (prefixPrepProg2 c d).IsQueryFree := by
  have hcore : (prefixPrepCore c d).IsQueryFree := by
    refine ⟨decWordProg_queryFree .., trivial, trivial, polyUnaryProg_queryFree ..,
      boundedSplitProg_queryFree .., ⟨copyAppend_queryFree .., revMove_queryFree .., trivial,
        lenLeProg_queryFree .., trivial, trivial, copyAppend_queryFree .., encWordProg_queryFree ..,
        clearReg_queryFree .., clearReg_queryFree .., clearReg_queryFree .., trivial⟩, trivial, trivial⟩
  exact ⟨decWordProg_queryFree .., trivial, trivial, trivial, hcore, trivial, hcore⟩

/-- Query-free NP verifier for `prefixOracleTwo V_yes V_no c d`: runs `prefixPrepProg2` in time
    depending solely on `z.length`, then dispatches directly to shifted `V_yes` or `V_no`. -/
def prefixVerifMachine (V_yes V_no : OracleMachine) (c d : Nat) : OracleMachine where
  numRegs := max 12 (max V_yes.numRegs V_no.numRegs)
  code :=
    let pLen := progCodeLen (prefixPrepProg2 c d)
    let prep := compileProg (prefixPrepProg2 c d) 0 pLen
    let offY := pLen + 2
    let offN := pLen + 2 + V_yes.code.length + 1
    let rejPC := pLen + 2 + V_yes.code.length + 1 + V_no.code.length + 1
    prep ++
      [.popBranch 11 rejPC rejPC (pLen + 1), .popBranch 12 offY offY offN] ++
      (V_yes.code.map (shiftPCInstr V_yes.numRegs offY V_yes.code.length rejPC)) ++ [.halt false] ++
      (V_no.code.map (shiftPCInstr V_no.numRegs offN V_no.code.length rejPC)) ++ [.halt false, .halt false]

private theorem prefixVerifMachine_queryFree {V_yes V_no : OracleMachine} {c d : Nat}
    (hqfY : QueryFree V_yes) (hqfN : QueryFree V_no) :
    QueryFree (prefixVerifMachine V_yes V_no c d) := by
  intro instr hmem
  unfold prefixVerifMachine at hmem
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hmem
  rcases hmem with ((((h | h) | h) | h) | h) | h
  · exact compileProg_queryFree (prefixPrepProg2_queryFree c d) 0 _ instr h
  · rcases h with rfl | rfl <;> trivial
  · rcases h with ⟨j, hj, rfl⟩
    have hq := hqfY j hj
    cases j with
    | push r _ _ => dsimp only [shiftPCInstr]; by_cases h : r ≤ V_yes.numRegs <;> simp [h]
    | popBranch r _ _ _ => dsimp only [shiftPCInstr]; by_cases h : r ≤ V_yes.numRegs <;> simp [h]
    | query _ _ _ => exact hq
    | _ => trivial
  · subst h; trivial
  · rcases h with ⟨j, hj, rfl⟩
    have hq := hqfN j hj
    cases j with
    | push r _ _ => dsimp only [shiftPCInstr]; by_cases h : r ≤ V_no.numRegs <;> simp [h]
    | popBranch r _ _ _ => dsimp only [shiftPCInstr]; by_cases h : r ≤ V_no.numRegs <;> simp [h]
    | query _ _ _ => exact hq
    | _ => trivial
  · rcases h with rfl | rfl <;> trivial

private theorem prefixPrepCore_exec (c d : Nat) :
    ∃ cC dC, ∀ (regs : List Word) (z pre : Word) (side : Bool),
      13 ≤ regs.length → regs.getD 0 [] = pre → regs.getD 1 [] = z →
      (∀ r, 2 ≤ r → r < 12 → regs.getD r [] = []) →
      regs.getD 12 [] = (if side then [true] else []) →
      (∀ r, 13 ≤ r → regs.getD r [] = []) →
      ∃ t rFin, t ≤ polyBound cC dC z.length ∧ rFin.length = regs.length ∧
        (match decPair z with
         | some (x, suf) =>
           if (pre ++ suf).length ≤ polyBound c d x.length then
             rFin.getD 0 [] = encPair x (pre ++ suf) ∧
             rFin.getD 11 [] = [true] ∧
             rFin.getD 12 [] = (if side then [true] else []) ∧
             (∀ r, 1 ≤ r → r ≠ 11 → r ≠ 12 → rFin.getD r [] = [])
           else rFin.getD 11 [] = []
         | none => rFin.getD 11 [] = []) ∧
        ProgExec (fun _ => false) (prefixPrepCore c d) regs rFin t [] := by
  obtain ⟨cU, dU, hU⟩ := polyUnaryProg_exec (fun _ => false) c d 2 4 6 7 8 9 10
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨c1, d1, h1⟩ := polyBound_add_exists cU dU (50 * c + 120) (max d 1)
  refine ⟨c1, d1, fun regs z pre side hlen h0 h1r hz h12 hhi => ?_⟩
  have hDec := decWordProg_exec (fun _ => false) 1 2 11 10 9 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) regs
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hz 2 (by omega) (by omega)) (hz 11 (by omega) (by omega)) (hz 10 (by omega) (by omega))
    (hz 9 (by omega) (by omega))
  rw [h1r] at hDec
  have hlin : ∀ n, 50 * polyBound c d n + 50 * n + 70 ≤ polyBound (50 * c + 120) (max d 1) n := fun n => by
    unfold polyBound
    have hp1 : n + 1 ≤ (n + 1) ^ max d 1 := Nat.le_pow (by omega)
    have hpd : (n + 1) ^ d ≤ (n + 1) ^ max d 1 := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
    have hp0 : 1 ≤ (n + 1) ^ max d 1 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  cases hdz : decPair z with
  | none =>
    simp only [hdz] at hDec ⊢
    obtain ⟨tD, r1, htD, hr1len, h11e, _, _, _, hexD⟩ := hDec
    exact ⟨tD + 2, r1, by have := h1 z.length; have := hlin z.length; omega, hr1len, h11e,
      ProgExec.seq hexD (ProgExec.popEmpty h11e (ProgExec.skip r1))⟩
  | some xsuf =>
    rcases xsuf with ⟨x, suf⟩
    simp only [hdz] at hDec ⊢
    obtain ⟨tD, htD, hexD⟩ := hDec
    have hzeq : z = encPair x suf := (decPair_eq_some_iff z x suf).mp hdz
    have hxle : x.length ≤ z.length := by rw [hzeq, encPair_length]; omega
    have hsufle : suf.length ≤ z.length := by rw [hzeq, encPair_length]; omega
    let r1 := ((regs.set 1 suf).set 2 x).set 11 [true]
    have hr1_11 : r1.getD 11 [] = [true] := by dsimp only [r1]; rw [getD_set_self' (by simp; omega)]
    let r2 := r1.set 11 []
    have hr2len : r2.length = regs.length := by simp [r2, r1]
    have hr2_0 : r2.getD 0 [] = pre := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_ne' (by omega), h0]
    have hr2_1 : r2.getD 1 [] = suf := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_self' (by omega)]
    have hr2_2 : r2.getD 2 [] = x := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_self' (by simp; omega)]
    have hr2_z : ∀ r, 3 ≤ r → r < 12 → r2.getD r [] = [] := fun r h3 h12lt => by
      dsimp only [r2, r1]
      by_cases h11 : r = 11
      · subst h11; rw [getD_set_self' (by simp; omega)]
      · rw [getD_set_ne' (Ne.symm h11), getD_set_ne' (Ne.symm h11), getD_set_ne' (by omega),
          getD_set_ne' (by omega), hz r (by omega) h12lt]
    have hr2_12 : r2.getD 12 [] = (if side then [true] else []) := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_ne' (by omega), h12]
    have hr2_hi : ∀ r, 13 ≤ r → r2.getD r [] = [] := fun r hr => by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_ne' (by omega), hhi r hr]
    obtain ⟨wClk, tU, hwClk, htU, hexU⟩ := hU r2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (hr2_z 4 (by omega) (by omega)) (hr2_z 6 (by omega) (by omega))
      (hr2_z 7 (by omega) (by omega)) (hr2_z 8 (by omega) (by omega)) (hr2_z 9 (by omega) (by omega))
      (hr2_z 10 (by omega) (by omega))
    rw [hr2_2] at hwClk htU
    let r3 := r2.set 4 wClk
    obtain ⟨tSp, r4, htSp, hr4len, hr4_4, hr4_res, hr4_oth, hexSp⟩ :=
      boundedSplitProg_exec (fun _ => false) 0 4 5 6 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (polyBound c d x.length) r3
        (by simp [r3, hr2len]; omega) (by simp [r3, hr2len]; omega)
        (by simp [r3, hr2len]; omega) (by simp [r3, hr2len]; omega)
        (by dsimp only [r3]; rw [getD_set_self' (by omega)]; exact hwClk)
    have hr3_0 : r3.getD 0 [] = pre := by dsimp only [r3]; rw [getD_set_ne' (by omega), hr2_0]
    have hr3_5 : r3.getD 5 [] = [] := by dsimp only [r3]; rw [getD_set_ne' (by omega), hr2_z 5 (by omega) (by omega)]
    have hr3_6 : r3.getD 6 [] = [] := by dsimp only [r3]; rw [getD_set_ne' (by omega), hr2_z 6 (by omega) (by omega)]
    rw [hr3_0, hr3_5, hr3_6] at hr4_res
    have htU_z : tU ≤ polyBound cU dU z.length := Nat.le_trans htU (polyBound_mono cU dU hxle)
    have hm_z : polyBound c d x.length ≤ polyBound c d z.length := polyBound_mono c d hxle
    have hr4len' : r4.length = regs.length := by rw [hr4len]; simp [r3, hr2len]
    by_cases hpre : pre.length ≤ polyBound c d x.length
    · simp only [hpre, ↓reduceIte, List.append_nil, List.length_nil, Nat.zero_add] at hr4_res
      obtain ⟨hr4_0, hr4_6, hr4_5len⟩ := hr4_res
      have hr4_1 : r4.getD 1 [] = suf := by
        rw [hr4_oth 1 (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]; rw [getD_set_ne' (by omega),
          hr2_1]
      have hr4_2 : r4.getD 2 [] = x := by
        rw [hr4_oth 2 (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]; rw [getD_set_ne' (by omega),
          hr2_2]
      have hr4_3 : r4.getD 3 [] = [] := by
        rw [hr4_oth 3 (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]
        rw [getD_set_ne' (by omega), hr2_z 3 (by omega) (by omega)]
      have hr4_z7 : ∀ r, 7 ≤ r → r < 12 → r4.getD r [] = [] := fun r h7 h12lt => by
        rw [hr4_oth r (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]
        rw [getD_set_ne' (by omega), hr2_z r (by omega) h12lt]
      have hr4_12 : r4.getD 12 [] = (if side then [true] else []) := by
        rw [hr4_oth 12 (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]; rw [getD_set_ne' (by omega),
          hr2_12]
      have hr4_hi : ∀ r, 13 ≤ r → r4.getD r [] = [] := fun r hr => by
        rw [hr4_oth r (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]; rw [getD_set_ne' (by omega),
          hr2_hi r hr]
      have hcp1 := copyAppend_exec (fun _ => false) 1 3 10 (by omega) (by omega) (by omega) r4
        (by omega) (by omega) (by omega) (hr4_z7 10 (by omega) (by omega))
      rw [hr4_1, hr4_3, List.append_nil] at hcp1
      let r5 := r4.set 3 suf
      have hmv := revMove_exec (fun _ => false) 6 3 (by omega) r5
        (by simp [r5, hr4len']; omega) (by simp [r5, hr4len']; omega)
      rw [show r5.getD 6 [] = pre.reverse by dsimp only [r5]; rw [getD_set_ne' (by omega), hr4_6],
        show r5.getD 3 [] = suf by dsimp only [r5]; rw [getD_set_self' (by omega)], List.reverse_reverse] at hmv
      let w := pre ++ suf
      let r6 := (r5.set 6 []).set 3 w; let r7 := r6.set 11 [true]
      have hp11 : ProgExec (fun _ => false) (.push 11 true) r6 r7 1 [] := by
        have h := ProgExec.push (A := fun _ => false) 11 true r6
        have h11e : r6.getD 11 [] = [] := by
          dsimp only [r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            hr4_z7 11 (by omega) (by omega)]
        rwa [h11e] at h
      obtain ⟨tL, r8, htL, hr8len, hr8_1, hr8_5le, hr8_11, hr8_oth, hexL⟩ :=
        lenLeProg_exec (fun _ => false) 1 5 11 (by omega) (by omega) (by omega) suf.length r7
          (by simp [r7, r6, r5, hr4len']; omega) (by simp [r7, r6, r5, hr4len']; omega)
          (by simp [r7, r6, r5, hr4len']; omega)
          (by dsimp only [r7, r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), hr4_1])
          (Or.inl (by dsimp only [r7]; rw [getD_set_self' (by simp [r6, r5, hr4len']; omega)]))
      have hr7_5 : r7.getD 5 [] = r4.getD 5 [] := by
        dsimp only [r7, r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
          getD_set_ne' (by omega), getD_set_ne' (by omega)]
      have hr7_11 : r7.getD 11 [] = [true] := by
        dsimp only [r7]; rw [getD_set_self' (by simp [r6, r5, hr4len']; omega)]
      rw [hr7_5, hr4_5len] at hr8_5le; rw [hr7_5, hr4_5len, hr7_11] at hr8_11; simp only [and_true] at hr8_11
      have hiffW : suf.length ≤ polyBound c d x.length - pre.length ↔ w.length ≤ polyBound c d x.length := by
        simp [w]; omega
      by_cases hleW : w.length ≤ polyBound c d x.length
      · have hleS : suf.length ≤ polyBound c d x.length - pre.length := hiffW.mpr hleW
        simp only [hleS, ↓reduceIte] at hr8_11
        let r9 := r8.set 11 []
        have hr9len : r9.length = regs.length := by simp [r9, hr8len, r7, r6, r5, hr4len']
        have hr9_0 : r9.getD 0 [] = [] := by
          dsimp only [r9]; rw [getD_set_ne' (by omega), hr8_oth 0 (by omega) (by omega) (by omega)]
          dsimp only [r7, r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), hr4_0]
        have hr9_2 : r9.getD 2 [] = x := by
          dsimp only [r9]; rw [getD_set_ne' (by omega), hr8_oth 2 (by omega) (by omega) (by omega)]
          dsimp only [r7, r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), hr4_2]
        have hr9_3 : r9.getD 3 [] = w := by
          dsimp only [r9]; rw [getD_set_ne' (by omega), hr8_oth 3 (by omega) (by omega) (by omega)]
          dsimp only [r7, r6]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r5, hr4len']; omega)]
        have hr9_10 : r9.getD 10 [] = [] := by
          dsimp only [r9]; rw [getD_set_ne' (by omega), hr8_oth 10 (by omega) (by omega) (by omega)]
          dsimp only [r7, r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), hr4_z7 10 (by omega) (by omega)]
        have hcp2 := copyAppend_exec (fun _ => false) 3 0 10 (by omega) (by omega) (by omega) r9
          (by omega) (by omega) (by omega) hr9_10
        rw [hr9_3, hr9_0, List.append_nil] at hcp2
        let r10 := r9.set 0 w
        have henc := encWordProg_exec (fun _ => false) 2 0 10 (by omega) (by omega) (by omega) r10
          (by simp [r10, hr9len]; omega) (by simp [r10, hr9len]; omega) (by simp [r10, hr9len]; omega)
          (by dsimp only [r10]; rw [getD_set_ne' (by omega), hr9_10])
        rw [show r10.getD 2 [] = x by dsimp only [r10]; rw [getD_set_ne' (by omega), hr9_2],
          show r10.getD 0 [] = w by dsimp only [r10]; rw [getD_set_self' (by omega)]] at henc
        let r11 := r10.set 0 (encPair x w)
        have hclr2 := clearReg_exec (fun _ => false) 2 r11 (by simp [r11, r10, hr9len]; omega)
        rw [show r11.getD 2 [] = x by dsimp only [r11, r10]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
          hr9_2]] at hclr2
        let r12 := r11.set 2 []
        have hclr3 := clearReg_exec (fun _ => false) 3 r12 (by simp [r12, r11, r10, hr9len]; omega)
        rw [show r12.getD 3 [] = w by
          dsimp only [r12, r11, r10]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            hr9_3]] at hclr3
        let r13 := r12.set 3 []
        have hclr5 := clearReg_exec (fun _ => false) 5 r13 (by simp [r13, r12, r11, r10, hr9len]; omega)
        have hr13_5len : (r13.getD 5 []).length ≤ polyBound c d x.length := by
          have h5eq : r13.getD 5 [] = r8.getD 5 [] := by
            dsimp only [r13, r12, r11, r10, r9]
            rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
              getD_set_ne' (by omega), getD_set_ne' (by omega)]
          rw [h5eq]; omega
        let r14 := r13.set 5 []; let rFin := r14.set 11 [true]
        have hp11b : ProgExec (fun _ => false) (.push 11 true) r14 rFin 1 [] := by
          have h := ProgExec.push (A := fun _ => false) 11 true r14
          have h11e : r14.getD 11 [] = [] := by
            dsimp only [r14, r13, r12, r11, r10, r9]
            rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
              getD_set_ne' (by omega), getD_set_ne' (by omega),
              getD_set_self' (by simp [hr8len, r7, r6, r5, hr4len']; omega)]
          rwa [h11e] at h
        have hex : ProgExec (fun _ => false) (prefixPrepCore c d) regs rFin _ [] :=
          ProgExec.seq hexD (ProgExec.popTrue hr1_11 (ProgExec.seq hexU (ProgExec.seq hexSp
            (ProgExec.popEmpty hr4_0 (ProgExec.seq hcp1 (ProgExec.seq hmv (ProgExec.seq hp11
              (ProgExec.seq hexL (ProgExec.popTrue hr8_11 (ProgExec.seq hcp2 (ProgExec.seq henc
                (ProgExec.seq hclr2 (ProgExec.seq hclr3 (ProgExec.seq hclr5 hp11b))))))))))))))
        refine ⟨_, rFin, ?_, by simp [rFin, r14, r13, r12, r11, r10, hr9len], ?_, hex⟩
        · have := h1 z.length; have := hlin z.length
          simp only [w, List.length_append, List.length_reverse] at hleW ⊢; omega
        dsimp only [w] at hleW; simp only [hleW, ↓reduceIte]
        refine ⟨?_, ?_, ?_, fun r hr1 h11 h12ne => ?_⟩
        · dsimp only [rFin, r14, r13, r12, r11]
          rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_self' (by simp [r10, hr9len]; omega)]
        · dsimp only [rFin]; rw [getD_set_self' (by simp [r14, r13, r12, r11, r10, hr9len]; omega)]
        · dsimp only [rFin, r14, r13, r12, r11, r10, r9]
          rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), hr8_oth 12 (by omega) (by omega) (by omega)]
          dsimp only [r7, r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), hr4_12]
        · dsimp only [rFin, r14, r13, r12, r11, r10, r9]
          rw [getD_set_ne' h11.symm]
          by_cases h5 : r = 5
          · subst h5; rw [getD_set_self' (by simp [hr8len, r7, r6, r5, hr4len']; omega)]
          · rw [getD_set_ne' (Ne.symm h5)]
            by_cases h3 : r = 3
            · subst h3; rw [getD_set_self' (by simp [hr8len, r7, r6, r5, hr4len']; omega)]
            · rw [getD_set_ne' (Ne.symm h3)]
              by_cases h2 : r = 2
              · subst h2; rw [getD_set_self' (by simp [hr8len, r7, r6, r5, hr4len']; omega)]
              · rw [getD_set_ne' (Ne.symm h2), getD_set_ne' (by omega), getD_set_ne' (by omega),
                  getD_set_ne' h11.symm]
                by_cases h1eq : r = 1
                · subst h1eq; exact hr8_1
                · rw [hr8_oth r h1eq h5 h11]; dsimp only [r7, r6, r5]
                  rw [getD_set_ne' h11.symm, getD_set_ne' (Ne.symm h3)]
                  by_cases h6 : r = 6
                  · subst h6; rw [getD_set_self' (by simp [hr4len']; omega)]
                  · rw [getD_set_ne' (Ne.symm h6), getD_set_ne' (Ne.symm h3)]
                    by_cases h4 : r = 4
                    · subst h4; exact hr4_4
                    · by_cases hlt12 : r < 12
                      · exact hr4_z7 r (by omega) hlt12
                      · exact hr4_hi r (by omega)
      · have hleS : ¬ suf.length ≤ polyBound c d x.length - pre.length := mt hiffW.mp hleW
        simp only [hleS, ↓reduceIte] at hr8_11
        have hex : ProgExec (fun _ => false) (prefixPrepCore c d) regs r8 _ [] :=
          ProgExec.seq hexD (ProgExec.popTrue hr1_11 (ProgExec.seq hexU (ProgExec.seq hexSp
            (ProgExec.popEmpty hr4_0 (ProgExec.seq hcp1 (ProgExec.seq hmv (ProgExec.seq hp11
              (ProgExec.seq hexL (ProgExec.popEmpty hr8_11 (ProgExec.skip r8))))))))))
        refine ⟨_, r8, by have := h1 z.length; have := hlin z.length; simp only [List.length_reverse]; omega,
          by simp [hr8len, r7, r6, r5, hr4len'], ?_, hex⟩
        dsimp only [w] at hleW; simp only [hleW, ↓reduceIte]; exact hr8_11
    · simp only [hpre, ↓reduceIte] at hr4_res
      have hleW : ¬ (pre ++ suf).length ≤ polyBound c d x.length := by simp; omega
      have hr4_11 : r4.getD 11 [] = [] := by
        rw [hr4_oth 11 (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]
        rw [getD_set_ne' (by omega), hr2_z 11 (by omega) (by omega)]
      cases h0ne : r4.getD 0 [] with
      | nil => exact False.elim (hr4_res h0ne)
      | cons b0 t0 =>
        have hex : ProgExec (fun _ => false) (prefixPrepCore c d) regs (r4.set 0 t0) _ [] :=
          ProgExec.seq hexD (ProgExec.popTrue hr1_11 (ProgExec.seq hexU (ProgExec.seq hexSp
            (match b0, h0ne with
             | false, h0 => ProgExec.popFalse h0 (ProgExec.skip _)
             | true, h0 => ProgExec.popTrue h0 (ProgExec.skip _)))))
        refine ⟨_, r4.set 0 t0, by have := h1 z.length; have := hlin z.length; omega,
          by simp [hr4len'], ?_, hex⟩
        simp only [hleW, ↓reduceIte]; rw [getD_set_ne' (by omega)]; exact hr4_11

/-- The two-sided suffix-witness helper oracle `prefixOracleTwo V_yes V_no c d` lies in `InNP`
    whenever `V_yes` and `V_no` are query-free and total on polynomial-length witnesses. -/
theorem prefixOracleTwo_in_np {V_yes V_no : OracleMachine} {c d : Nat}
    (hqfY : QueryFree V_yes) (hqfN : QueryFree V_no)
    (hTotYes : ∀ x w, w.length ≤ polyBound c d x.length →
      ∃ b, AcceptsIn V_yes (fun _ => false) (encPair x w) (polyBound c d x.length) b)
    (hTotNo : ∀ x w, w.length ≤ polyBound c d x.length →
      ∃ b, AcceptsIn V_no (fun _ => false) (encPair x w) (polyBound c d x.length) b) :
    InNP (prefixOracleTwo V_yes V_no c d) := by
  let M := prefixVerifMachine V_yes V_no c d
  obtain ⟨cC, dC, hCore⟩ := prefixPrepCore_exec c d
  obtain ⟨c1, d1, h1⟩ := polyBound_add_exists cC dC c d
  obtain ⟨cAll, dAll, hAll⟩ := polyBound_add_exists c1 d1 20 1
  have hqfM : QueryFree M := prefixVerifMachine_queryFree hqfY hqfN
  let pLen := progCodeLen (prefixPrepProg2 c d)
  let prep := compileProg (prefixPrepProg2 c d) 0 pLen
  have hprepLen : prep.length = pLen := compileProg_length (prefixPrepProg2 c d) 0 pLen
  let offY := pLen + 2
  let offN := pLen + 2 + V_yes.code.length + 1
  let rejPC := pLen + 2 + V_yes.code.length + 1 + V_no.code.length + 1
  have hslice : CodeSlice M 0 prep := by
    intro i hi; dsimp only [M, prefixVerifMachine, prep, pLen]
    rw [Nat.zero_add, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hfetchP0 : M.code[pLen]? = some (.popBranch 11 rejPC rejPC (pLen + 1)) := by
    dsimp only [M, prefixVerifMachine, offY, offN, rejPC]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [hprepLen]), hprepLen, Nat.sub_self]; rfl
  have hfetchP1 : M.code[pLen + 1]? = some (.popBranch 12 offY offY offN) := by
    dsimp only [M, prefixVerifMachine, offY, offN, rejPC]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [hprepLen]; omega), hprepLen, Nat.add_sub_cancel_left]; rfl
  have hsliceY : CodeSlice M offY (V_yes.code.map (shiftPCInstr V_yes.numRegs offY V_yes.code.length rejPC)) := by
    intro i hi
    let pfx := prep ++ [Instr.popBranch 11 rejPC rejPC (pLen + 1), .popBranch 12 offY offY offN]
    have hL : pfx.length = offY := by simp [pfx, offY, hprepLen]
    have hMeq : M.code = pfx ++ (V_yes.code.map (shiftPCInstr V_yes.numRegs offY V_yes.code.length rejPC) ++
        [.halt false] ++ V_no.code.map (shiftPCInstr V_no.numRegs offN V_no.code.length rejPC) ++
        [.halt false, .halt false]) := by
      dsimp only [M, prefixVerifMachine, pfx, prep, pLen, offY, offN, rejPC]; simp [List.append_assoc]
    rw [hMeq, List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left,
      List.append_assoc, List.append_assoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hoffYH : M.code[offY + V_yes.code.length]? = some (.halt false) := by
    let pfx := prep ++ [Instr.popBranch 11 rejPC rejPC (pLen + 1), .popBranch 12 offY offY offN] ++
      V_yes.code.map (shiftPCInstr V_yes.numRegs offY V_yes.code.length rejPC)
    have hL : pfx.length = offY + V_yes.code.length := by simp [pfx, offY, hprepLen]; try omega
    have hMeq : M.code = pfx ++ ([Instr.halt false] ++
        V_no.code.map (shiftPCInstr V_no.numRegs offN V_no.code.length rejPC) ++ [.halt false, .halt false]) := by
      dsimp only [M, prefixVerifMachine, pfx, prep, pLen, offY, offN, rejPC]; simp [List.append_assoc]
    rw [hMeq, List.getElem?_append_right (by omega), hL, Nat.sub_self]; rfl
  have hsliceN : CodeSlice M offN (V_no.code.map (shiftPCInstr V_no.numRegs offN V_no.code.length rejPC)) := by
    intro i hi
    let pfx := prep ++ [Instr.popBranch 11 rejPC rejPC (pLen + 1), .popBranch 12 offY offY offN] ++
      V_yes.code.map (shiftPCInstr V_yes.numRegs offY V_yes.code.length rejPC) ++ [.halt false]
    have hL : pfx.length = offN := by simp [pfx, offN, hprepLen]; try omega
    have hMeq : M.code = pfx ++ (V_no.code.map (shiftPCInstr V_no.numRegs offN V_no.code.length rejPC) ++
        [.halt false, .halt false]) := by
      dsimp only [M, prefixVerifMachine, pfx, prep, pLen, offY, offN, rejPC]; simp [List.append_assoc]
    rw [hMeq, List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hoffNH : M.code[offN + V_no.code.length]? = some (.halt false) := by
    let pfx := prep ++ [Instr.popBranch 11 rejPC rejPC (pLen + 1), .popBranch 12 offY offY offN] ++
      V_yes.code.map (shiftPCInstr V_yes.numRegs offY V_yes.code.length rejPC) ++ [.halt false] ++
      V_no.code.map (shiftPCInstr V_no.numRegs offN V_no.code.length rejPC)
    have hL : pfx.length = offN + V_no.code.length := by simp [pfx, offN, hprepLen]; try omega
    have hMeq : M.code = pfx ++ [.halt false, .halt false] := by
      dsimp only [M, prefixVerifMachine, pfx, prep, pLen, offY, offN, rejPC]
    rw [hMeq, List.getElem?_append_right (by omega), hL, Nat.sub_self]; rfl
  have hfetchRej : M.code[rejPC]? = some (.halt false) := by
    let pfx := prep ++ [Instr.popBranch 11 rejPC rejPC (pLen + 1), .popBranch 12 offY offY offN] ++
      V_yes.code.map (shiftPCInstr V_yes.numRegs offY V_yes.code.length rejPC) ++ [.halt false] ++
      V_no.code.map (shiftPCInstr V_no.numRegs offN V_no.code.length rejPC) ++ [.halt false]
    have hL : pfx.length = rejPC := by simp [pfx, rejPC, hprepLen]; try omega
    have hMeq : M.code = pfx ++ [.halt false] := by
      dsimp only [M, prefixVerifMachine, pfx, prep, pLen, offY, offN, rejPC]; simp [List.append_assoc]
    rw [hMeq, List.getElem?_append_right (by omega), hL, Nat.sub_self]; rfl
  have hrunM : ∀ (z wit : Word),
      ∃ b : Bool, AcceptsIn M (fun _ => false) (encPair z wit) (polyBound cAll dAll z.length) b ∧
        (b = true ↔ match wit, decPair z with
          | side :: pre, some (x, suf) =>
            (pre ++ suf).length ≤ polyBound c d x.length ∧
            (if !side then AcceptsIn V_yes (fun _ => false) (encPair x (pre ++ suf)) (polyBound c d x.length) true
             else AcceptsIn V_no (fun _ => false) (encPair x (pre ++ suf)) (polyBound c d x.length) true)
          | _, _ => False) := by
    intro z wit
    let r0 := (initConfig M (encPair z wit)).regs
    have hKge : 12 ≤ M.numRegs := Nat.le_max_left _ _
    have hr0len : r0.length = M.numRegs + 1 := by simp [r0, initConfig]
    have hr0_0 : r0.getD 0 [] = encPair z wit := by simp [r0, initConfig]
    have hr0_z : ∀ r, 1 ≤ r → r0.getD r [] = [] := fun r hr => by
      cases r with
      | zero => omega
      | succ k =>
        have h0eq : r0 = encPair z wit :: List.replicate M.numRegs [] := rfl
        rw [h0eq, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hk : k < M.numRegs
        · rw [List.getElem?_replicate]; simp [hk]
        · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
    have hDec1 := decWordProg_exec (fun _ => false) 0 1 11 10 9 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) r0
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (hr0_z 1 (by omega)) (hr0_z 11 (by omega)) (hr0_z 10 (by omega)) (hr0_z 9 (by omega))
    rw [hr0_0, decPair_encPair] at hDec1
    obtain ⟨tD1, htD1, hexD1⟩ := hDec1
    let r1 := ((r0.set 0 wit).set 1 z).set 11 [true]
    have hr1_11 : r1.getD 11 [] = [true] := by dsimp only [r1]; rw [getD_set_self' (by simp [hr0len]; omega)]
    let r2 := r1.set 11 []
    have hr2len : r2.length = M.numRegs + 1 := by simp [r2, r1, hr0len]
    have hr2_0 : r2.getD 0 [] = wit := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_self' (by omega)]
    have hr2_1 : r2.getD 1 [] = z := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_self' (by simp [hr0len]; omega)]
    have hr2_z : ∀ r, 2 ≤ r → r2.getD r [] = [] := fun r hr => by
      dsimp only [r2, r1]
      by_cases h11 : r = 11
      · subst h11; rw [getD_set_self' (by simp [hr0len]; omega)]
      · rw [getD_set_ne' (Ne.symm h11), getD_set_ne' (Ne.symm h11), getD_set_ne' (by omega),
          getD_set_ne' (by omega), hr0_z r (by omega)]
    have h20 : 20 * z.length + 20 ≤ polyBound 20 1 z.length := by unfold polyBound; simp
    have hAll_b : polyBound cC dC z.length + polyBound c d z.length + 20 * z.length + 20 ≤
        polyBound cAll dAll z.length := by
      have := h1 z.length; have := hAll z.length; omega
    have hrejRun : ∀ (rFin : List Word) (t : Nat), rFin.getD 11 [] = [] →
        t + 2 ≤ polyBound cAll dAll z.length →
        ProgExec (fun _ => false) (prefixPrepProg2 c d) r0 rFin t [] →
        AcceptsIn M (fun _ => false) (encPair z wit) (polyBound cAll dAll z.length) false := by
      intro rFin t h11e htm hex
      have hsim : Reaches M (fun _ => false) (initConfig M (encPair z wit)) ⟨pLen, rFin, []⟩ t :=
        compileProg_sound hslice hex
      refine ⟨[], runWithTrace_mono M (fun _ => false) (encPair z wit) htm ?_⟩
      refine hsim.runFrom_of_runFrom ?_
      rw [runFrom, stepConfig, hfetchP0]; dsimp only; rw [h11e]; dsimp only
      rw [runFrom, stepConfig, hfetchRej]; rfl
    cases wit with
    | nil =>
      refine ⟨false, hrejRun r2 (tD1 + (1 + 1 + 1)) (hr2_z 11 (by omega)) (by omega)
        (ProgExec.seq hexD1 (ProgExec.popTrue hr1_11 (ProgExec.popEmpty hr2_0 (ProgExec.skip r2)))), by simp⟩
    | cons side pre =>
      let r2a := r2.set 0 pre
      let r3 := if side then r2a.set 12 [true] else r2a
      have hr3len : r3.length = M.numRegs + 1 := by dsimp only [r3]; split <;> simp [r2a, hr2len]
      have hr3_0 : r3.getD 0 [] = pre := by
        dsimp only [r3, r2a]; split
        · rw [getD_set_ne' (by omega), getD_set_self' (by omega)]
        · rw [getD_set_self' (by omega)]
      have hr3_1 : r3.getD 1 [] = z := by
        dsimp only [r3, r2a]; split
        · rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr2_1]
        · rw [getD_set_ne' (by omega), hr2_1]
      have hr3_z : ∀ r, 2 ≤ r → r < 12 → r3.getD r [] = [] := fun r h2 h12lt => by
        dsimp only [r3, r2a]; split
        · rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr2_z r h2]
        · rw [getD_set_ne' (by omega), hr2_z r h2]
      have hr3_12 : r3.getD 12 [] = (if side then [true] else []) := by
        dsimp only [r3, r2a]; cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [getD_set_ne' (by omega), hr2_z 12 (by omega)]
        · simp only [↓reduceIte]; rw [getD_set_self' (by simp [hr2len]; omega)]
      have hr3_hi : ∀ r, 13 ≤ r → r3.getD r [] = [] := fun r hr => by
        dsimp only [r3, r2a]; split
        · rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr2_z r (by omega)]
        · rw [getD_set_ne' (by omega), hr2_z r (by omega)]
      obtain ⟨tC, rFin, htC, hrFlen, hRes, hexC⟩ := hCore r3 z pre side (by omega) hr3_0 hr3_1 hr3_z hr3_12 hr3_hi
      have hexAll : ∃ tA, tA ≤ tD1 + tC + 3 ∧ ProgExec (fun _ => false) (prefixPrepProg2 c d) r0 rFin tA [] := by
        cases side
        · exact ⟨tD1 + (tC + 1 + 1), by omega,
            ProgExec.seq hexD1 (ProgExec.popTrue hr1_11 (ProgExec.popFalse hr2_0 hexC))⟩
        · have hp12 : ProgExec (fun _ => false) (.push 12 true) r2a (r2a.set 12 [true]) 1 [] := by
            have h := ProgExec.push (A := fun _ => false) 12 true r2a
            have h12e : r2a.getD 12 [] = [] := by dsimp only [r2a]; rw [getD_set_ne' (by omega), hr2_z 12 (by omega)]
            rwa [h12e] at h
          exact ⟨tD1 + (1 + tC + 1 + 1), by omega,
            ProgExec.seq hexD1 (ProgExec.popTrue hr1_11 (ProgExec.popTrue hr2_0 (ProgExec.seq hp12 hexC)))⟩
      obtain ⟨tA, htA, hexP⟩ := hexAll
      cases hdz : decPair z with
      | none =>
        simp only [hdz] at hRes ⊢
        exact ⟨false, hrejRun rFin tA hRes (by omega) hexP, by simp⟩
      | some xsuf =>
        rcases xsuf with ⟨x, suf⟩
        simp only [hdz] at hRes ⊢
        by_cases hle : (pre ++ suf).length ≤ polyBound c d x.length
        · simp only [hle, ↓reduceIte] at hRes
          obtain ⟨hF0, hF11, hF12, hFz⟩ := hRes
          have hzeq : z = encPair x suf := (decPair_eq_some_iff z x suf).mp hdz
          have hxle : x.length ≤ z.length := by rw [hzeq, encPair_length]; omega
          have hmle : polyBound c d x.length ≤ polyBound c d z.length := polyBound_mono c d hxle
          have hsimP : Reaches M (fun _ => false) (initConfig M (encPair z (side :: pre))) ⟨pLen, rFin, []⟩ tA :=
            compileProg_sound hslice hexP
          let rA := rFin.set 11 []
          let rB := if side then rA.set 12 [] else rA
          have hrBag : ∀ (V : OracleMachine) (r : Nat), r ≤ V.numRegs →
              rB.getD r [] = (initConfig V (encPair x (pre ++ suf))).regs.getD r [] := by
            intro V r _
            cases r with
            | zero =>
              dsimp only [rB, rA]; split
              · rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hF0]; rfl
              · rw [getD_set_ne' (by omega), hF0]; rfl
            | succ j =>
              have hrhs : (initConfig V (encPair x (pre ++ suf))).regs.getD (j + 1) [] = [] := by
                dsimp only [initConfig]; rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
                by_cases hj : j < V.numRegs
                · rw [List.getElem?_replicate]; simp [hj]
                · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
              rw [hrhs]
              by_cases h12i : j + 1 = 12
              · rw [h12i]; dsimp only [rB, rA]; cases side
                · simp only [Bool.false_eq_true, ↓reduceIte] at hF12 ⊢
                  rw [getD_set_ne' (by omega), hF12]
                · simp only [↓reduceIte]; rw [getD_set_self' (by simp [hrFlen, hr3len]; omega)]
              · by_cases h11i : j + 1 = 11
                · rw [h11i]; dsimp only [rB, rA]; split
                  · rw [getD_set_ne' (by omega), getD_set_self' (by simp [hrFlen, hr3len]; omega)]
                  · rw [getD_set_self' (by simp [hrFlen, hr3len]; omega)]
                · dsimp only [rB, rA]; split
                  · rw [getD_set_ne' (Ne.symm h12i), getD_set_ne' (Ne.symm h11i), hFz (j + 1) (by omega) h11i h12i]
                  · rw [getD_set_ne' (Ne.symm h11i), hFz (j + 1) (by omega) h11i h12i]
          have hrBlen : rB.length = M.numRegs + 1 := by dsimp only [rB, rA]; split <;> simp [hrFlen, hr3len]
          cases side with
          | false =>
            obtain ⟨b, tr, hb⟩ := hTotYes x (pre ++ suf) hle
            have hYle : V_yes.numRegs ≤ M.numRegs :=
              show V_yes.numRegs ≤ max 12 (max V_yes.numRegs V_no.numRegs) from
                le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
            have hsimY := shiftPC_sim_start V_yes M hqfY offY rejPC hfetchRej hoffYH hsliceY (fun _ => false)
              (by omega) (hrBag V_yes) hb
            have haccM : AcceptsIn M (fun _ => false) (encPair z (false :: pre)) (polyBound cAll dAll z.length) b :=
              by
              have hrunF : runWithTrace M (fun _ => false) (encPair z (false :: pre))
                  (tA + (polyBound c d x.length + 2)) = some (b, []) := by
                refine hsimP.runFrom_of_runFrom ?_
                rw [show polyBound c d x.length + 2 = (polyBound c d x.length + 1) + 1 by omega]
                rw [runFrom, stepConfig, hfetchP0]; dsimp only; rw [hF11]; dsimp only
                rw [runFrom, stepConfig, hfetchP1]; dsimp only
                have hrA12 : rA.getD 12 [] = [] := by
                  dsimp only [rA]; rw [getD_set_ne' (by omega), hF12]; rfl
                rw [hrA12]; dsimp only
                exact hsimY
              exact ⟨[], runWithTrace_mono M (fun _ => false) (encPair z (false :: pre)) (by omega) hrunF⟩
            refine ⟨b, haccM, ?_⟩
            simp only [Bool.not_false, ↓reduceIte]
            constructor
            · intro hbt; subst hbt; exact ⟨hle, tr, hb⟩
            · rintro ⟨_, tr', h'⟩
              exact (Prod.mk.inj (runWithTrace_unique V_yes (fun _ => false) (encPair x (pre ++ suf)) hb h')).1
          | true =>
            obtain ⟨b, tr, hb⟩ := hTotNo x (pre ++ suf) hle
            have hNle : V_no.numRegs ≤ M.numRegs :=
              show V_no.numRegs ≤ max 12 (max V_yes.numRegs V_no.numRegs) from
                le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            have hsimN := shiftPC_sim_start V_no M hqfN offN rejPC hfetchRej hoffNH hsliceN (fun _ => false)
              (by omega) (hrBag V_no) hb
            have haccM : AcceptsIn M (fun _ => false) (encPair z (true :: pre)) (polyBound cAll dAll z.length) b := by
              have hrunF : runWithTrace M (fun _ => false) (encPair z (true :: pre))
                  (tA + (polyBound c d x.length + 2)) = some (b, []) := by
                refine hsimP.runFrom_of_runFrom ?_
                rw [show polyBound c d x.length + 2 = (polyBound c d x.length + 1) + 1 by omega]
                rw [runFrom, stepConfig, hfetchP0]; dsimp only; rw [hF11]; dsimp only
                rw [runFrom, stepConfig, hfetchP1]; dsimp only
                have hrA12 : rA.getD 12 [] = [true] := by
                  dsimp only [rA]; rw [getD_set_ne' (by omega), hF12]; rfl
                rw [hrA12]; dsimp only
                exact hsimN
              exact ⟨[], runWithTrace_mono M (fun _ => false) (encPair z (true :: pre)) (by omega) hrunF⟩
            refine ⟨b, haccM, ?_⟩
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro hbt; subst hbt; exact ⟨hle, tr, hb⟩
            · rintro ⟨_, tr', h'⟩
              exact (Prod.mk.inj (runWithTrace_unique V_no (fun _ => false) (encPair x (pre ++ suf)) hb h')).1
        · simp only [hle, ↓reduceIte] at hRes
          exact ⟨false, hrejRun rFin tA hRes (by omega) hexP,
            ⟨fun h => Bool.noConfusion h, fun ⟨h, _⟩ => False.elim (hle h)⟩⟩
  refine ⟨M, cAll, dAll, hqfM, fun z wit _ => ?_, fun z => ?_⟩
  · obtain ⟨b, hacc, _⟩ := hrunM z wit; exact ⟨b, hacc⟩
  · constructor
    · intro hP; unfold prefixOracleTwo at hP
      cases hdz : decPair z with
      | none => simp [hdz] at hP
      | some xsuf =>
        rcases xsuf with ⟨x, suf⟩
        simp only [hdz, decide_eq_true_eq] at hP
        obtain ⟨pre, hle, hacc⟩ := hP
        have hzeq : z = encPair x suf := (decPair_eq_some_iff z x suf).mp hdz
        have hxle : x.length ≤ z.length := by rw [hzeq, encPair_length]; omega
        have hpreLen : pre.length + 1 ≤ polyBound cAll dAll z.length := by
          have := polyBound_mono c d hxle
          have := h1 z.length; have := hAll z.length
          have h20 : 20 ≤ polyBound 20 1 z.length := by unfold polyBound; simp
          simp only [List.length_append] at hle; omega
        rcases hacc with hy | hn
        · obtain ⟨b, haccM, hiff⟩ := hrunM z (false :: pre)
          have hbt : b = true := hiff.mpr (by rw [hdz]; exact ⟨hle, hy⟩)
          subst hbt; exact ⟨false :: pre, hpreLen, haccM⟩
        · obtain ⟨b, haccM, hiff⟩ := hrunM z (true :: pre)
          have hbt : b = true := hiff.mpr (by rw [hdz]; exact ⟨hle, hn⟩)
          subst hbt; exact ⟨true :: pre, hpreLen, haccM⟩
    · rintro ⟨wit, _, haccM⟩
      obtain ⟨b, haccB, hiff⟩ := hrunM z wit
      have hbt : b = true := by
        obtain ⟨t1, h1'⟩ := haccM; obtain ⟨t2, h2'⟩ := haccB
        exact (Prod.mk.inj (runWithTrace_unique M (fun _ => false) (encPair z wit) h2' h1')).1
      have hSpec := hiff.mp hbt
      cases wit with
      | nil => exact False.elim hSpec
      | cons side pre =>
        unfold prefixOracleTwo
        cases hdz : decPair z with
        | none => simp [hdz] at hSpec
        | some xsuf =>
          rcases xsuf with ⟨x, suf⟩
          simp only [hdz, decide_eq_true_eq] at hSpec ⊢
          rcases hSpec with ⟨hle, hV⟩
          refine ⟨pre, hle, ?_⟩
          cases side <;> simp at hV
          · exact Or.inl hV
          · exact Or.inr hV

private def guardLenProg (c d : Nat) : Prog :=
  .seq (decWordProg 0 1 11 10 9)
    (.popBranch 11 .skip .skip
      (.seq (polyUnaryProg c d 1 2 6 7 8 9 10)
        (.seq (boundedSplitProg 0 2 3 4)
          (.popBranch 0
            (.seq (revMove 4 0)
              (.seq (encWordProg 1 0 10)
                (.seq (clearReg 1) (.seq (clearReg 3) (.push 11 true)))))
            .skip .skip))))

private theorem guardLenProg_queryFree (c d : Nat) : (guardLenProg c d).IsQueryFree := by
  exact ⟨decWordProg_queryFree .., trivial, trivial, polyUnaryProg_queryFree ..,
    boundedSplitProg_queryFree .., ⟨revMove_queryFree .., encWordProg_queryFree ..,
      clearReg_queryFree .., clearReg_queryFree .., trivial⟩, trivial, trivial⟩

private def guardLenMachine (V : OracleMachine) (c d : Nat) : OracleMachine where
  numRegs := max 11 V.numRegs
  code :=
    let pLen := progCodeLen (guardLenProg c d)
    let prep := compileProg (guardLenProg c d) 0 pLen
    let offV := pLen + 1
    let rejPC := offV + V.code.length + 1
    prep ++ [.popBranch 11 rejPC rejPC offV] ++
      (V.code.map (shiftPCInstr V.numRegs offV V.code.length rejPC)) ++ [.halt false, .halt false]

private theorem guardLenMachine_queryFree {V : OracleMachine} (hqf : QueryFree V) (c d : Nat) :
    QueryFree (guardLenMachine V c d) := by
  intro instr hmem
  unfold guardLenMachine at hmem
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hmem
  rcases hmem with ((h | h) | h) | h
  · exact compileProg_queryFree (guardLenProg_queryFree c d) 0 _ instr h
  · subst h; trivial
  · rcases h with ⟨j, hj, rfl⟩
    have hq := hqf j hj
    cases j with
    | push r _ _ => dsimp only [shiftPCInstr]; by_cases h : r ≤ V.numRegs <;> simp [h]
    | popBranch r _ _ _ => dsimp only [shiftPCInstr]; by_cases h : r ≤ V.numRegs <;> simp [h]
    | query _ _ _ => exact hq
    | _ => trivial
  · rcases h with rfl | rfl <;> trivial

private theorem inNP_normalize {L : Word → Bool} (hL : InNP L) :
    ∃ V c d, QueryFree V ∧
      (∀ x w, ∃ b, AcceptsIn V (fun _ => false) (encPair x w) (polyBound c d x.length) b) ∧
      (∀ x w, AcceptsIn V (fun _ => false) (encPair x w) (polyBound c d x.length) true → L x = true) ∧
      (∀ x, L x = true → ∃ w, w.length ≤ polyBound c d x.length ∧
        AcceptsIn V (fun _ => false) (encPair x w) (polyBound c d x.length) true) := by
  obtain ⟨V, c0, d0, hqfV, hTot, hIff⟩ := hL
  let M := guardLenMachine V c0 d0
  obtain ⟨cU, dU, hU⟩ := polyUnaryProg_exec (fun _ => false) c0 d0 1 2 6 7 8 9 10
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨c1, d1, h1⟩ := polyBound_add_exists cU dU (30 * c0 + 60) (max d0 1)
  obtain ⟨c, d, hcd⟩ := polyBound_add_exists c1 d1 c0 d0
  let pLen := progCodeLen (guardLenProg c0 d0)
  let prep := compileProg (guardLenProg c0 d0) 0 pLen
  have hprepLen : prep.length = pLen := compileProg_length (guardLenProg c0 d0) 0 pLen
  let offV := pLen + 1
  let rejPC := offV + V.code.length + 1
  have hslice : CodeSlice M 0 prep := by
    intro i hi; dsimp only [M, guardLenMachine, prep, pLen]
    rw [Nat.zero_add, List.append_assoc, List.append_assoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hfetchP : M.code[pLen]? = some (.popBranch 11 rejPC rejPC offV) := by
    dsimp only [M, guardLenMachine, offV, rejPC]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by rw [hprepLen]), hprepLen,
      Nat.sub_self]; rfl
  have hsliceV : CodeSlice M offV (V.code.map (shiftPCInstr V.numRegs offV V.code.length rejPC)) := by
    intro i hi
    let pfx := prep ++ [Instr.popBranch 11 rejPC rejPC offV]
    have hL : pfx.length = offV := by simp [pfx, offV, hprepLen]
    have hMeq : M.code = pfx ++ (V.code.map (shiftPCInstr V.numRegs offV V.code.length rejPC) ++
        [.halt false, .halt false]) := by
      dsimp only [M, guardLenMachine, pfx, prep, pLen, offV, rejPC]; simp [List.append_assoc]
    rw [hMeq, List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hoffVH : M.code[offV + V.code.length]? = some (.halt false) := by
    let pfx := prep ++ [Instr.popBranch 11 rejPC rejPC offV] ++
      V.code.map (shiftPCInstr V.numRegs offV V.code.length rejPC)
    have hL : pfx.length = offV + V.code.length := by simp [pfx, offV, hprepLen]; try omega
    have hMeq : M.code = pfx ++ [.halt false, .halt false] := by
      dsimp only [M, guardLenMachine, pfx, prep, pLen, offV, rejPC]
    rw [hMeq, List.getElem?_append_right (by omega), hL, Nat.sub_self]; rfl
  have hfetchRej : M.code[rejPC]? = some (.halt false) := by
    let pfx := prep ++ [Instr.popBranch 11 rejPC rejPC offV] ++
      V.code.map (shiftPCInstr V.numRegs offV V.code.length rejPC) ++ [.halt false]
    have hL : pfx.length = rejPC := by simp [pfx, rejPC, offV, hprepLen]; try omega
    have hMeq : M.code = pfx ++ [.halt false] := by
      dsimp only [M, guardLenMachine, pfx, prep, pLen, offV, rejPC]; simp [List.append_assoc]
    rw [hMeq, List.getElem?_append_right (by omega), hL, Nat.sub_self]; rfl
  have hlin : ∀ n, 30 * polyBound c0 d0 n + 30 * n + 30 ≤ polyBound (30 * c0 + 60) (max d0 1) n := fun n => by
    unfold polyBound
    have hp1 : n + 1 ≤ (n + 1) ^ max d0 1 := Nat.le_pow (by omega)
    have hpd : (n + 1) ^ d0 ≤ (n + 1) ^ max d0 1 := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
    have hp0 : 1 ≤ (n + 1) ^ max d0 1 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have hrun : ∀ x w,
      ∃ b, AcceptsIn M (fun _ => false) (encPair x w) (polyBound c d x.length) b ∧
        (b = true ↔ w.length ≤ polyBound c0 d0 x.length ∧
          AcceptsIn V (fun _ => false) (encPair x w) (polyBound c0 d0 x.length) true) := by
    intro x w
    let r0 := (initConfig M (encPair x w)).regs
    have hKge : 11 ≤ M.numRegs := show 11 ≤ max 11 V.numRegs from Nat.le_max_left _ _
    have hr0len : r0.length = M.numRegs + 1 := by simp [r0, initConfig]
    have hr0_0 : r0.getD 0 [] = encPair x w := by simp [r0, initConfig]
    have hr0_z : ∀ r, 1 ≤ r → r0.getD r [] = [] := fun r hr => by
      cases r with
      | zero => omega
      | succ k =>
        have h0eq : r0 = encPair x w :: List.replicate M.numRegs [] := rfl
        rw [h0eq, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hk : k < M.numRegs
        · rw [List.getElem?_replicate]; simp [hk]
        · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
    have hDec := decWordProg_exec (fun _ => false) 0 1 11 10 9 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) r0
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (hr0_z 1 (by omega)) (hr0_z 11 (by omega)) (hr0_z 10 (by omega)) (hr0_z 9 (by omega))
    rw [hr0_0, decPair_encPair] at hDec
    obtain ⟨tD, htD, hexD⟩ := hDec
    let r1 := ((r0.set 0 w).set 1 x).set 11 [true]
    have hr1_11 : r1.getD 11 [] = [true] := by dsimp only [r1]; rw [getD_set_self' (by simp [hr0len]; omega)]
    let r2 := r1.set 11 []
    have hr2len : r2.length = M.numRegs + 1 := by simp [r2, r1, hr0len]
    have hr2_0 : r2.getD 0 [] = w := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_self' (by omega)]
    have hr2_1 : r2.getD 1 [] = x := by
      dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_self' (by simp [hr0len]; omega)]
    have hr2_z : ∀ r, 2 ≤ r → r2.getD r [] = [] := fun r hr => by
      dsimp only [r2, r1]
      by_cases h11 : r = 11
      · subst h11; rw [getD_set_self' (by simp [hr0len]; omega)]
      · rw [getD_set_ne' (Ne.symm h11), getD_set_ne' (Ne.symm h11), getD_set_ne' (by omega),
          getD_set_ne' (by omega), hr0_z r (by omega)]
    obtain ⟨wClk, tU, hwClk, htU, hexU⟩ := hU r2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (hr2_z 2 (by omega)) (hr2_z 6 (by omega)) (hr2_z 7 (by omega))
      (hr2_z 8 (by omega)) (hr2_z 9 (by omega)) (hr2_z 10 (by omega))
    rw [hr2_1] at hwClk htU
    let r3 := r2.set 2 wClk
    obtain ⟨tSp, r4, htSp, hr4len, hr4_2, hr4_res, hr4_oth, hexSp⟩ :=
      boundedSplitProg_exec (fun _ => false) 0 2 3 4 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (polyBound c0 d0 x.length) r3
        (by simp [r3, hr2len]) (by simp [r3, hr2len]; omega)
        (by simp [r3, hr2len]; omega) (by simp [r3, hr2len]; omega)
        (by dsimp only [r3]; rw [getD_set_self' (by omega)]; exact hwClk)
    have hr3_0 : r3.getD 0 [] = w := by dsimp only [r3]; rw [getD_set_ne' (by omega), hr2_0]
    have hr3_3 : r3.getD 3 [] = [] := by dsimp only [r3]; rw [getD_set_ne' (by omega), hr2_z 3 (by omega)]
    have hr3_4 : r3.getD 4 [] = [] := by dsimp only [r3]; rw [getD_set_ne' (by omega), hr2_z 4 (by omega)]
    rw [hr3_0, hr3_3, hr3_4] at hr4_res
    by_cases hwle : w.length ≤ polyBound c0 d0 x.length
    · simp only [hwle, ↓reduceIte, List.append_nil, List.length_nil, Nat.zero_add] at hr4_res
      obtain ⟨hr4_0, hr4_4, hr4_3len⟩ := hr4_res
      have hr4_1 : r4.getD 1 [] = x := by
        rw [hr4_oth 1 (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]; rw [getD_set_ne' (by omega),
          hr2_1]
      have hr4_z5 : ∀ r, 5 ≤ r → r4.getD r [] = [] := fun r hr => by
        rw [hr4_oth r (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]
        rw [getD_set_ne' (by omega), hr2_z r (by omega)]
      have hmv := revMove_exec (fun _ => false) 4 0 (by omega) r4
        (by rw [hr4len]; simp [r3, hr2len]; omega) (by rw [hr4len]; simp [r3, hr2len])
      rw [hr4_4, hr4_0, List.reverse_reverse, List.append_nil] at hmv
      let r5 := (r4.set 4 []).set 0 w
      have henc := encWordProg_exec (fun _ => false) 1 0 10 (by omega) (by omega) (by omega) r5
        (by simp [r5, hr4len, r3, hr2len]; omega) (by simp [r5, hr4len, r3, hr2len])
        (by simp [r5, hr4len, r3, hr2len]; omega)
        (by dsimp only [r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr4_z5 10 (by omega)])
      rw [show r5.getD 1 [] = x by dsimp only [r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr4_1],
        show r5.getD 0 [] = w by dsimp only [r5]; rw [getD_set_self' (by simp [hr4len, r3, hr2len])]] at henc
      let r6 := r5.set 0 (encPair x w)
      have hclr1 := clearReg_exec (fun _ => false) 1 r6 (by simp [r6, r5, hr4len, r3, hr2len]; omega)
      rw [show r6.getD 1 [] = x by dsimp only [r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_ne' (by omega), hr4_1]] at hclr1
      let r7 := r6.set 1 []
      have hclr3 := clearReg_exec (fun _ => false) 3 r7 (by simp [r7, r6, r5, hr4len, r3, hr2len]; omega)
      have hr7_3 : r7.getD 3 [] = r4.getD 3 [] := by
        dsimp only [r7, r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
          getD_set_ne' (by omega), getD_set_ne' (by omega)]
      rw [hr7_3] at hclr3
      let r8 := r7.set 3 []; let rFin := r8.set 11 [true]
      have hp11 : ProgExec (fun _ => false) (.push 11 true) r8 rFin 1 [] := by
        have h := ProgExec.push (A := fun _ => false) 11 true r8
        have h11e : r8.getD 11 [] = [] := by
          dsimp only [r8, r7, r6, r5]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega), hr4_z5 11 (by omega)]
        rwa [h11e] at h
      have hexP : ProgExec (fun _ => false) (guardLenProg c0 d0) r0 rFin _ [] :=
        ProgExec.seq hexD (ProgExec.popTrue hr1_11 (ProgExec.seq hexU (ProgExec.seq hexSp
          (ProgExec.popEmpty hr4_0 (ProgExec.seq hmv (ProgExec.seq henc
            (ProgExec.seq hclr1 (ProgExec.seq hclr3 hp11))))))))
      have hsimP : Reaches M (fun _ => false) (initConfig M (encPair x w)) ⟨pLen, rFin, []⟩ _ :=
        compileProg_sound hslice hexP
      obtain ⟨b, tr, hb⟩ := hTot x w hwle
      have hVle : V.numRegs ≤ M.numRegs := show V.numRegs ≤ max 11 V.numRegs from Nat.le_max_right _ _
      have hrAag : ∀ r ≤ V.numRegs, (rFin.set 11 []).getD r [] = (initConfig V (encPair x w)).regs.getD r [] := by
        intro r _
        cases r with
        | zero =>
          dsimp only [rFin, r8, r7, r6]
          rw [getD_set_ne' (by omega), getD_set_ne' (by omega), getD_set_ne' (by omega),
            getD_set_ne' (by omega), getD_set_self' (by dsimp only [r5]; simp [hr4len, r3, hr2len])]; rfl
        | succ j =>
          have hrhs : (initConfig V (encPair x w)).regs.getD (j + 1) [] = [] := by
            dsimp only [initConfig]; rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            by_cases hj : j < V.numRegs
            · rw [List.getElem?_replicate]; simp [hj]
            · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
          rw [hrhs]
          by_cases h11 : j + 1 = 11
          · rw [h11, getD_set_self' (by simp [rFin, r8, r7, r6, r5, hr4len, r3, hr2len]; omega)]
          · dsimp only [rFin, r8, r7, r6, r5]
            rw [getD_set_ne' (Ne.symm h11), getD_set_ne' (Ne.symm h11)]
            by_cases h3 : j + 1 = 3
            · rw [h3, getD_set_self' (by simp [hr4len, r3, hr2len]; omega)]
            · rw [getD_set_ne' (Ne.symm h3)]
              by_cases h1eq : j + 1 = 1
              · rw [h1eq, getD_set_self' (by simp [hr4len, r3, hr2len]; omega)]
              · rw [getD_set_ne' (Ne.symm h1eq), getD_set_ne' (by omega), getD_set_ne' (by omega)]
                by_cases h4 : j + 1 = 4
                · rw [h4, getD_set_self' (by simp [hr4len, r3, hr2len]; omega)]
                · rw [getD_set_ne' (Ne.symm h4)]
                  by_cases h2 : j + 1 = 2
                  · rw [h2]; exact hr4_2
                  · exact hr4_z5 (j + 1) (by omega)
      have hsimV := shiftPC_sim_start V M hqfV offV rejPC hfetchRej hoffVH hsliceV (fun _ => false)
        (by simp [rFin, r8, r7, r6, r5, hr4len, r3, hr2len]; omega) hrAag hb
      have haccM : AcceptsIn M (fun _ => false) (encPair x w) (polyBound c d x.length) b := by
        have hrunF := hsimP.runFrom_of_runFrom (t₂ := polyBound c0 d0 x.length + 1) (res := (b, [])) (by
          rw [runFrom, stepConfig, hfetchP]; dsimp only
          have h11t : rFin.getD 11 [] = [true] := by
            dsimp only [rFin]; rw [getD_set_self' (by simp [r8, r7, r6, r5, hr4len, r3, hr2len]; omega)]
          rw [h11t]; dsimp only; exact hsimV)
        refine ⟨[], runWithTrace_mono M (fun _ => false) (encPair x w) ?_ hrunF⟩
        have := h1 x.length; have := hcd x.length; have := hlin x.length
        simp only [List.length_reverse]; omega
      refine ⟨b, haccM, ?_⟩
      constructor
      · intro hbt; subst hbt; exact ⟨hwle, tr, hb⟩
      · rintro ⟨_, tr', h'⟩
        exact (Prod.mk.inj (runWithTrace_unique V (fun _ => false) (encPair x w) hb h')).1
    · simp only [hwle, ↓reduceIte] at hr4_res
      have hr4_11 : r4.getD 11 [] = [] := by
        rw [hr4_oth 11 (by omega) (by omega) (by omega) (by omega)]; dsimp only [r3]
        rw [getD_set_ne' (by omega), hr2_z 11 (by omega)]
      cases h0ne : r4.getD 0 [] with
      | nil => exact False.elim (hr4_res h0ne)
      | cons b0 t0 =>
        have hexP : ProgExec (fun _ => false) (guardLenProg c0 d0) r0 (r4.set 0 t0) _ [] :=
          ProgExec.seq hexD (ProgExec.popTrue hr1_11 (ProgExec.seq hexU (ProgExec.seq hexSp
            (match b0, h0ne with
             | false, h0 => ProgExec.popFalse h0 (ProgExec.skip _)
             | true, h0 => ProgExec.popTrue h0 (ProgExec.skip _)))))
        have hsimP : Reaches M (fun _ => false) (initConfig M (encPair x w)) ⟨pLen, r4.set 0 t0, []⟩ _ :=
          compileProg_sound hslice hexP
        have haccM : AcceptsIn M (fun _ => false) (encPair x w) (polyBound c d x.length) false := by
          have hrunF := hsimP.runFrom_of_runFrom (t₂ := 2) (res := (false, [])) (by
            rw [runFrom, stepConfig, hfetchP]; dsimp only; rw [getD_set_ne' (by omega), hr4_11]; dsimp only
            rw [runFrom, stepConfig, hfetchRej]; rfl)
          exact ⟨[], runWithTrace_mono M (fun _ => false) (encPair x w)
            (by have := h1 x.length; have := hcd x.length; have := hlin x.length; omega) hrunF⟩
        exact ⟨false, haccM, by simp [hwle]⟩
  refine ⟨M, c, d, guardLenMachine_queryFree hqfV c0 d0, fun x w => ?_, fun x w hacc => ?_, fun x hLx => ?_⟩
  · obtain ⟨b, hacc, _⟩ := hrun x w; exact ⟨b, hacc⟩
  · obtain ⟨b, haccB, hiff⟩ := hrun x w
    have hbt : b = true := by
      obtain ⟨t1, h1'⟩ := hacc; obtain ⟨t2, h2'⟩ := haccB
      exact (Prod.mk.inj (runWithTrace_unique M (fun _ => false) (encPair x w) h2' h1')).1
    exact (hIff x).mpr ⟨w, hiff.mp hbt⟩
  · obtain ⟨w, hw, haccV⟩ := (hIff x).mp hLx
    obtain ⟨b, haccM, hiff⟩ := hrun x w
    have hbt : b = true := hiff.mpr ⟨hw, haccV⟩
    subst hbt
    exact ⟨w, le_trans hw (by have := hcd x.length; omega), haccM⟩

/-- **Flagship Theorem 1B (`NP ∩ co-NP ⊆ ⋃_H P_help(H)` with explicit `H ∈ InNP`):**
    Every language in `NP ∩ co-NP` is robustly helped in two-sided polynomial time by its
    explicit suffix-witness prefix oracle `prefixOracleTwo V_yes V_no c d ∈ InNP`. -/
theorem schoning85_np_inter_conp_subset_phelp {L : Word → Bool}
    (hL : InNP L ∧ InCoNP L) : ∃ H, InNP H ∧ InPHelp H L := by
  obtain ⟨V_yes, c1, d1, hqfY, hTot1, hSnd1, hCmp1⟩ := inNP_normalize hL.1
  obtain ⟨V_no, c2, d2, hqfN, hTot2, hSnd2, hCmp2⟩ := inNP_normalize hL.2
  obtain ⟨c, d, hcd⟩ := polyBound_add_exists c1 d1 c2 d2
  have h1le : ∀ n, polyBound c1 d1 n ≤ polyBound c d n := fun n => by have := hcd n; omega
  have h2le : ∀ n, polyBound c2 d2 n ≤ polyBound c d n := fun n => by have := hcd n; omega
  have hTotYes : ∀ x w, w.length ≤ polyBound c d x.length →
      ∃ b, AcceptsIn V_yes (fun _ => false) (encPair x w) (polyBound c d x.length) b := fun x w _ => by
    obtain ⟨b, tr, h⟩ := hTot1 x w
    exact ⟨b, tr, runWithTrace_mono V_yes (fun _ => false) (encPair x w) (h1le x.length) h⟩
  have hTotNo : ∀ x w, w.length ≤ polyBound c d x.length →
      ∃ b, AcceptsIn V_no (fun _ => false) (encPair x w) (polyBound c d x.length) b := fun x w _ => by
    obtain ⟨b, tr, h⟩ := hTot2 x w
    exact ⟨b, tr, runWithTrace_mono V_no (fun _ => false) (encPair x w) (h2le x.length) h⟩
  have hYes : ∀ x, L x = true ↔ ∃ w, w.length ≤ polyBound c d x.length ∧
      AcceptsIn V_yes (fun _ => false) (encPair x w) (polyBound c d x.length) true := fun x => by
    constructor
    · intro hLx; obtain ⟨w, hw, tr, h⟩ := hCmp1 x hLx
      exact ⟨w, le_trans hw (h1le x.length), tr,
        runWithTrace_mono V_yes (fun _ => false) (encPair x w) (h1le x.length) h⟩
    · rintro ⟨w, _, tr, h⟩
      obtain ⟨b, tr', h'⟩ := hTot1 x w
      have hbt : b = true := (Prod.mk.inj (runWithTrace_unique V_yes (fun _ => false) (encPair x w) h' h)).1
      subst hbt; exact hSnd1 x w ⟨tr', h'⟩
  have hNoSound : ∀ x w, w.length ≤ polyBound c d x.length →
      AcceptsIn V_no (fun _ => false) (encPair x w) (polyBound c d x.length) true → L x = false := by
    intro x w _ ⟨tr, h⟩
    obtain ⟨b, tr', h'⟩ := hTot2 x w
    have hbt : b = true := (Prod.mk.inj (runWithTrace_unique V_no (fun _ => false) (encPair x w) h' h)).1
    subst hbt
    have hnot : (!L x) = true := hSnd2 x w ⟨tr', h'⟩
    cases hLx : L x <;> simp [hLx] at hnot ⊢
  obtain ⟨hRob, cF, dF, hFast⟩ := selfCheckMachine_spec hqfY hqfN hTotYes hTotNo hYes hNoSound
  refine ⟨prefixOracleTwo V_yes V_no c d, prefixOracleTwo_in_np hqfY hqfN hTotYes hTotNo,
    selfCheckMachine V_yes V_no c d, cF, dF, hRob, fun x => hFast x ?_⟩
  cases hLx : L x
  · right
    obtain ⟨w, hw, tr, h⟩ := hCmp2 x (by simp [hLx])
    exact ⟨w, le_trans hw (h2le x.length), tr,
      runWithTrace_mono V_no (fun _ => false) (encPair x w) (h2le x.length) h⟩
  · exact Or.inl rfl

/-- **Flagship Theorem 2B (`NP ⊆ ⋃_H P_{1-help}(H)` with explicit `H ∈ InNP`):**
    Every language in `NP` is robustly helped in one-sided polynomial time by its explicit
    prefix-witness oracle `prefixOracleOne V_yes c d ∈ InNP`. -/
theorem schoning85_np_subset_p1help {L : Word → Bool}
    (hL : InNP L) : ∃ H, InNP H ∧ InP1Help H L := by
  obtain ⟨V_yes, c0, d0, hqfY, hTot1, hSnd1, hCmp1⟩ := inNP_normalize hL
  obtain ⟨c, d, hcd⟩ := polyBound_add_exists c0 d0 1 0
  have h0le : ∀ n, polyBound c0 d0 n ≤ polyBound c d n := fun n => by have := hcd n; omega
  have h1le : ∀ n, 1 ≤ polyBound c d n := fun n => by
    have := hcd n; have : 1 ≤ polyBound 1 0 n := by unfold polyBound; simp
    omega
  have hTotYes : ∀ x w, w.length ≤ polyBound c d x.length →
      ∃ b, AcceptsIn V_yes (fun _ => false) (encPair x w) (polyBound c d x.length) b := fun x w _ => by
    obtain ⟨b, tr, h⟩ := hTot1 x w
    exact ⟨b, tr, runWithTrace_mono V_yes (fun _ => false) (encPair x w) (h0le x.length) h⟩
  have hTotNo : ∀ x w, w.length ≤ polyBound c d x.length →
      ∃ b, AcceptsIn neverAcceptMachine (fun _ => false) (encPair x w) (polyBound c d x.length) b := fun x w _ =>
    ⟨false, [], neverAcceptMachine_run (fun _ => false) (encPair x w) (polyBound c d x.length) (h1le x.length)⟩
  have hYes : ∀ x, L x = true ↔ ∃ w, w.length ≤ polyBound c d x.length ∧
      AcceptsIn V_yes (fun _ => false) (encPair x w) (polyBound c d x.length) true := fun x => by
    constructor
    · intro hLx; obtain ⟨w, hw, tr, h⟩ := hCmp1 x hLx
      exact ⟨w, le_trans hw (h0le x.length), tr,
        runWithTrace_mono V_yes (fun _ => false) (encPair x w) (h0le x.length) h⟩
    · rintro ⟨w, _, tr, h⟩
      obtain ⟨b, tr', h'⟩ := hTot1 x w
      have hbt : b = true := (Prod.mk.inj (runWithTrace_unique V_yes (fun _ => false) (encPair x w) h' h)).1
      subst hbt; exact hSnd1 x w ⟨tr', h'⟩
  have hNoSound : ∀ x w, w.length ≤ polyBound c d x.length →
      AcceptsIn neverAcceptMachine (fun _ => false) (encPair x w) (polyBound c d x.length) true → L x = false := by
    intro x w _ ⟨tr, h⟩
    have hfalse := neverAcceptMachine_run (fun _ => false) (encPair x w) 1 (le_refl 1)
    have := (Prod.mk.inj (runWithTrace_unique neverAcceptMachine (fun _ => false) (encPair x w) h hfalse)).1
    cases this
  obtain ⟨hRob, cF, dF, hFast⟩ := selfCheckMachine_spec hqfY neverAcceptMachine_queryFree hTotYes hTotNo hYes hNoSound
  refine ⟨prefixOracleOne V_yes c d, prefixOracleTwo_in_np hqfY neverAcceptMachine_queryFree hTotYes hTotNo,
    selfCheckMachine V_yes neverAcceptMachine c d, cF, dF, hRob, fun x hLx => ?_⟩
  have h := hFast x (Or.inl hLx); rwa [hLx] at h

/-- **Flagship Theorem 1 (Exact Union Characterization of `NP ∩ co-NP`):**
    `(∃ H, InPHelp H L) ↔ InNP L ∧ InCoNP L`. -/
theorem schoning85_union_phelp_eq_np_inter_conp (L : Word → Bool) :
    (∃ H, InPHelp H L) ↔ InNP L ∧ InCoNP L :=
  ⟨fun ⟨_, h⟩ => schoning85_phelp_subset_np_inter_conp h,
   fun h => let ⟨H, _, hP⟩ := schoning85_np_inter_conp_subset_phelp h; ⟨H, hP⟩⟩

/-- **Flagship Theorem 2 (Exact Union Characterization of `NP`):**
    `(∃ H, InP1Help H L) ↔ InNP L`. -/
theorem schoning85_union_p1help_eq_np (L : Word → Bool) :
    (∃ H, InP1Help H L) ↔ InNP L :=
  ⟨fun ⟨_, h⟩ => schoning85_p1help_subset_np h,
   fun h => let ⟨H, _, hP⟩ := schoning85_np_subset_p1help h; ⟨H, hP⟩⟩

/-! ### Section 4: Flagship Theorem 3 — `P_help(H)` Turing Closure, Boolean Closure, & Transitivity -/

private def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | n + 1 => wordsUpTo n ++ (wordsUpTo n).map (false :: ·) ++ (wordsUpTo n).map (true :: ·)

private theorem mem_wordsUpTo : ∀ n (w : Word), w.length ≤ n → w ∈ wordsUpTo n
  | 0, [], _ => by simp [wordsUpTo]
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => by
    simp only [wordsUpTo, List.mem_append]; left; left; exact mem_wordsUpTo n [] (Nat.zero_le n)
  | n + 1, false :: tl, h => by
    simp only [wordsUpTo, List.mem_append, List.mem_map]
    left; right; exact ⟨tl, mem_wordsUpTo n tl (by simp at h; omega), rfl⟩
  | n + 1, true :: tl, h => by
    simp only [wordsUpTo, List.mem_append, List.mem_map]
    right; exact ⟨tl, mem_wordsUpTo n tl (by simp at h; omega), rfl⟩

private theorem wordsUpTo_sub {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    ∀ w ∈ wordsUpTo n₁, w ∈ wordsUpTo n₂ := by
  induction hle with
  | refl => intro _ hw; exact hw
  | @step m _ ih =>
    intro w hw; simp only [wordsUpTo, List.mem_append]; left; left; exact ih w hw

private def maxOver (f : Word → Nat) : List Word → Nat
  | [] => 0
  | w :: ws => max (f w) (maxOver f ws)

private theorem le_maxOver (f : Word → Nat) {l : List Word} {w : Word} (hw : w ∈ l) :
    f w ≤ maxOver f l := by
  induction l with
  | nil => cases hw
  | cons a tl ih =>
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Nat.le_max_left _ _
    · exact le_trans (ih htl) (Nat.le_max_right _ _)

private theorem maxOver_mono (f : Word → Nat) {l₁ l₂ : List Word}
    (hsub : ∀ w ∈ l₁, w ∈ l₂) : maxOver f l₁ ≤ maxOver f l₂ := by
  induction l₁ with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    exact Nat.max_le.mpr
      ⟨le_maxOver f (hsub a (List.mem_cons_self ..)),
       ih (fun w hw => hsub w (List.mem_cons_of_mem _ hw))⟩

/-- **Schöning (1985), Flagship Theorem 3 (`P^{P_help(H)} = P_help(H)`):**
    Two-sided helping `InPHelp H` is closed downward under concrete polynomial-time Turing
    reducibility (`TuringPolyRed`): replacing every `K`-query of a polynomial-time reduction
    by a robust helper machine `M_K^A` preserves both universal robustness and polynomial
    runtime under `H`. -/
theorem schoning85_phelp_closed_turing {H K L : Word → Bool}
    (hK : InPHelp H K) (hRed : TuringPolyRed L K) : InPHelp H L := by
  obtain ⟨M_K, cK, dK, hRobK, hFastK⟩ := hK
  obtain ⟨M_L, cL, dL, hDecL⟩ := hRed
  obtain ⟨cF, dF, hPoly⟩ := composeOracle_poly_bound cL dL cK dK M_K.numRegs
  refine ⟨composeOracle M_L M_K, cF, dF, ?_, ?_⟩
  · intro A x
    let tOf : Word → Nat := fun q => Classical.choose (hRobK A q)
    let bound : Nat → Nat := fun n => maxOver tOf (wordsUpTo n)
    have hmono : ∀ n₁ n₂, n₁ ≤ n₂ → bound n₁ ≤ bound n₂ := fun _ _ hle =>
      maxOver_mono tOf (wordsUpTo_sub hle)
    have hN : ∀ q, ∃ tN, tN ≤ bound q.length ∧ AcceptsIn M_K A q tN (K q) := fun q =>
      ⟨tOf q, le_maxOver tOf (mem_wordsUpTo q.length q (le_refl _)),
        Classical.choose_spec (hRobK A q)⟩
    exact ⟨_, composeOracle_sim M_L M_K A K bound hmono hN x (hDecL x)⟩
  · intro x
    obtain ⟨tr, hOut⟩ := composeOracle_sim M_L M_K H K (polyBound cK dK)
      (fun _ _ h => polyBound_mono cK dK h)
      (fun q => ⟨polyBound cK dK q.length, le_refl _, hFastK q⟩) x (hDecL x)
    exact ⟨tr, runWithTrace_mono _ H x (hPoly x.length) hOut⟩

/-- Transitivity of two-sided helping: if `K ∈ P_help(H)` and `L ∈ P_help(K)`, then
    `L ∈ P_help(H)`. -/
theorem inPHelp_trans {H K L : Word → Bool}
    (hK : InPHelp H K) (hL : InPHelp K L) : InPHelp H L :=
  schoning85_phelp_closed_turing hK (inPHelp_subset_inPOracle K hL)

/-- Tagged disjoint-union language `L₁ ⊕ L₂`: `false :: x ↦ L₁ x`, `true :: x ↦ L₂ x`. -/
def muxOracle (L₁ L₂ : Word → Bool) : Word → Bool
  | false :: x => L₁ x
  | true :: x => L₂ x
  | [] => false

private def shiftPCInstrAll (numRegs off len rejPC : Nat) : Instr → Instr
  | .halt b => .halt b
  | .jump n => .jump (if n < len then off + n else rejPC)
  | .push r b n =>
    let tgt := if n < len then off + n else rejPC
    if r ≤ numRegs then .push r b tgt else .jump tgt
  | .popBranch r e f t =>
    let te := if e < len then off + e else rejPC
    let tf := if f < len then off + f else rejPC
    let tt := if t < len then off + t else rejPC
    if r ≤ numRegs then .popBranch r te tf tt else .jump te
  | .query r f t =>
    .query r (if f < len then off + f else rejPC) (if t < len then off + t else rejPC)

private theorem runFrom_trace_prefix (M : OracleMachine) (A : Word → Bool) :
    ∀ t pc regs tr₀,
      runFrom M A t ⟨pc, regs, tr₀⟩ =
        (runFrom M A t ⟨pc, regs, []⟩).map (fun p => (p.1, tr₀.reverse ++ p.2)) := by
  intro t; induction t with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro pc regs tr₀
    simp only [runFrom, stepConfig]
    cases M.code[pc]? with
    | none => simp
    | some instr =>
      cases instr with
      | halt b => simp
      | jump n => exact ih n regs tr₀
      | push r b n => exact ih n (regs.set r (b :: regs.getD r [])) tr₀
      | popBranch r e f t' =>
        dsimp only
        cases regs.getD r [] with
        | nil => exact ih e regs tr₀
        | cons b tl => cases b <;> [exact ih f (regs.set r tl) tr₀; exact ih t' (regs.set r tl) tr₀]
      | query r f t' =>
        dsimp only
        cases hA : A (regs.getD r [])
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih f regs ((regs.getD r [], false) :: tr₀), ih f regs [(regs.getD r [], false)]]
          cases runFrom M A k ⟨f, regs, []⟩ <;> simp [List.reverse_cons, List.append_assoc]
        · simp only [↓reduceIte]
          rw [ih t' regs ((regs.getD r [], true) :: tr₀), ih t' regs [(regs.getD r [], true)]]
          cases runFrom M A k ⟨t', regs, []⟩ <;> simp [List.reverse_cons, List.append_assoc]

private theorem shiftPCAll_sim (M C : OracleMachine) (off rejPC : Nat)
    (hrej : C.code[rejPC]? = some (.halt false))
    (hslice : CodeSlice C off (M.code.map (shiftPCInstrAll M.numRegs off M.code.length rejPC)))
    (A : Word → Bool) :
    ∀ t pc regsM regsC ans tr,
      regsM.length = M.numRegs + 1 →
      M.numRegs + 1 ≤ regsC.length →
      (∀ r, regsC.getD r [] = regsM.getD r []) →
      runFrom M A t ⟨pc, regsM, []⟩ = some (ans, tr) →
      ∃ trC, runFrom C A t ⟨if pc < M.code.length then off + pc else rejPC, regsC, []⟩ =
        some (ans, trC) := by
  intro t; induction t with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro pc regsM regsC ans tr hlenM hlenC hag hrun
    by_cases hpc : pc < M.code.length
    · simp only [hpc, ↓reduceIte]
      have hgetC : C.code[off + pc]? =
          some (shiftPCInstrAll M.numRegs off M.code.length rejPC M.code[pc]) := by
        simpa [hpc] using hslice pc (by simpa using hpc)
      simp only [runFrom, stepConfig, List.getElem?_eq_getElem hpc] at hrun
      cases hinstr : M.code[pc] with
      | halt b =>
        rw [hinstr] at hrun hgetC; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        exact ⟨[], by simp [runFrom, stepConfig, hgetC, shiftPCInstrAll, hrun.1]⟩
      | jump n =>
        rw [hinstr] at hrun hgetC
        obtain ⟨trC, hC⟩ := ih n regsM regsC ans tr hlenM hlenC hag hrun
        exact ⟨trC, by simp [runFrom, stepConfig, hgetC, shiftPCInstrAll, hC]⟩
      | push r b n =>
        rw [hinstr] at hrun hgetC; dsimp only at hrun
        by_cases hr : r ≤ M.numRegs
        · have hne : ∀ i, (regsC.set r (b :: regsC.getD r [])).getD i [] =
              (regsM.set r (b :: regsM.getD r [])).getD i [] := fun i => by
            by_cases hir : i = r
            · subst hir; rw [getD_set_self' (by omega), getD_set_self' (by omega), hag i]
            · rw [getD_set_ne' (Ne.symm hir), getD_set_ne' (Ne.symm hir), hag i]
          obtain ⟨trC, hC⟩ := ih n _ _ ans tr (by simp [hlenM]) (by simp [hlenC]) hne hrun
          refine ⟨trC, ?_⟩
          rw [runFrom, stepConfig, hgetC]; simp only [shiftPCInstrAll, hr, ↓reduceIte]; exact hC
        · have hnoop : regsM.set r (b :: regsM.getD r []) = regsM :=
            List.set_eq_of_length_le (by omega)
          rw [hnoop] at hrun
          obtain ⟨trC, hC⟩ := ih n regsM regsC ans tr hlenM hlenC hag hrun
          refine ⟨trC, ?_⟩
          rw [runFrom, stepConfig, hgetC]; simp only [shiftPCInstrAll, hr, ↓reduceIte]; exact hC
      | popBranch r e f t' =>
        rw [hinstr] at hrun hgetC; dsimp only at hrun
        by_cases hr : r ≤ M.numRegs
        · cases hw : regsM.getD r [] with
          | nil =>
            rw [hw] at hrun; dsimp only at hrun
            obtain ⟨trC, hC⟩ := ih e regsM regsC ans tr hlenM hlenC hag hrun
            refine ⟨trC, ?_⟩
            rw [runFrom, stepConfig, hgetC]; simp only [shiftPCInstrAll, hr, ↓reduceIte]
            rw [hag r, hw]; exact hC
          | cons bv tl =>
            rw [hw] at hrun
            have hne : ∀ i, (regsC.set r tl).getD i [] = (regsM.set r tl).getD i [] := fun i => by
              by_cases hir : i = r
              · subst hir; rw [getD_set_self' (by omega), getD_set_self' (by omega)]
              · rw [getD_set_ne' (Ne.symm hir), getD_set_ne' (Ne.symm hir), hag i]
            cases bv
            · obtain ⟨trC, hC⟩ := ih f _ _ ans tr (by simp [hlenM]) (by simp [hlenC]) hne hrun
              refine ⟨trC, ?_⟩
              rw [runFrom, stepConfig, hgetC]; simp only [shiftPCInstrAll, hr, ↓reduceIte]
              rw [hag r, hw]; exact hC
            · obtain ⟨trC, hC⟩ := ih t' _ _ ans tr (by simp [hlenM]) (by simp [hlenC]) hne hrun
              refine ⟨trC, ?_⟩
              rw [runFrom, stepConfig, hgetC]; simp only [shiftPCInstrAll, hr, ↓reduceIte]
              rw [hag r, hw]; exact hC
        · have hnil : regsM.getD r [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hnil] at hrun; dsimp only at hrun
          obtain ⟨trC, hC⟩ := ih e regsM regsC ans tr hlenM hlenC hag hrun
          refine ⟨trC, ?_⟩
          rw [runFrom, stepConfig, hgetC]; simp only [shiftPCInstrAll, hr, ↓reduceIte]; exact hC
      | query r f t' =>
        rw [hinstr] at hrun hgetC; dsimp only at hrun
        have htr : ∀ (c : Config) tr0, runFrom M A k { c with traceRev := tr0 } = some (ans, tr) →
            ∃ tr', runFrom M A k { c with traceRev := [] } = some (ans, tr') := by
          intro c tr0 h
          have hp := runFrom_trace_prefix M A k c.pc c.regs tr0
          cases h0 : runFrom M A k { c with traceRev := [] } with
          | none => rw [h0] at hp; simp [hp] at h
          | some res =>
            rcases res with ⟨r1, r2⟩
            rw [h0] at hp; simp only [Option.map_some, hp, Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨r2, by rw [h.1]⟩
        cases hA : A (regsM.getD r []) with
        | false =>
          rw [hA] at hrun
          obtain ⟨tr', hrun'⟩ := htr ⟨f, regsM, []⟩ [(regsM.getD r [], false)] hrun
          obtain ⟨trC, hC⟩ := ih f regsM regsC ans tr' hlenM hlenC hag hrun'
          have hpC := runFrom_trace_prefix C A k (if f < M.code.length then off + f else rejPC)
            regsC [(regsM.getD r [], false)]
          rw [hC] at hpC; dsimp only [Option.map_some] at hpC
          refine ⟨[(regsM.getD r [], false)].reverse ++ trC, ?_⟩
          rw [runFrom, stepConfig, hgetC]; dsimp only [shiftPCInstrAll]
          rw [hag r, hA]; simpa using hpC
        | true =>
          rw [hA] at hrun
          obtain ⟨tr', hrun'⟩ := htr ⟨t', regsM, []⟩ [(regsM.getD r [], true)] hrun
          obtain ⟨trC, hC⟩ := ih t' regsM regsC ans tr' hlenM hlenC hag hrun'
          have hpC := runFrom_trace_prefix C A k (if t' < M.code.length then off + t' else rejPC)
            regsC [(regsM.getD r [], true)]
          rw [hC] at hpC; dsimp only [Option.map_some] at hpC
          refine ⟨[(regsM.getD r [], true)].reverse ++ trC, ?_⟩
          rw [runFrom, stepConfig, hgetC]; dsimp only [shiftPCInstrAll]
          rw [hag r, hA]; simpa using hpC
    · simp only [hpc, ↓reduceIte]
      have hnone : M.code[pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hpc)
      simp only [runFrom, stepConfig, hnone, Option.some.injEq, Prod.mk.injEq] at hrun
      exact ⟨[], by simp [runFrom, stepConfig, hrej, hrun.1]⟩

private def muxMachine (M₁ M₂ : OracleMachine) : OracleMachine where
  numRegs := max M₁.numRegs M₂.numRegs
  code :=
    let off1 := 2
    let off2 := 2 + M₁.code.length + 1
    let rejPC := 2 + M₁.code.length + 1 + M₂.code.length + 1
    [.popBranch 0 1 off1 off2, .halt false] ++
      (M₁.code.map (shiftPCInstrAll M₁.numRegs off1 M₁.code.length rejPC)) ++ [.halt false] ++
      (M₂.code.map (shiftPCInstrAll M₂.numRegs off2 M₂.code.length rejPC)) ++ [.halt false, .halt false]

private theorem inPHelp_mux {H L₁ L₂ : Word → Bool}
    (h1 : InPHelp H L₁) (h2 : InPHelp H L₂) : InPHelp H (muxOracle L₁ L₂) := by
  obtain ⟨M₁, c1, d1, hR1, hF1⟩ := h1
  obtain ⟨M₂, c2, d2, hR2, hF2⟩ := h2
  obtain ⟨cS, dS, hS⟩ := polyBound_add_exists c1 d1 c2 d2
  obtain ⟨c, d, hcd⟩ := polyBound_add_exists cS dS 2 0
  let C := muxMachine M₁ M₂
  let off1 := 2; let off2 := 2 + M₁.code.length + 1
  let rejPC := 2 + M₁.code.length + 1 + M₂.code.length + 1
  have hrej : C.code[rejPC]? = some (.halt false) := by
    let pfx := [Instr.popBranch 0 1 off1 off2, .halt false] ++
      M₁.code.map (shiftPCInstrAll M₁.numRegs off1 M₁.code.length rejPC) ++ [.halt false] ++
      M₂.code.map (shiftPCInstrAll M₂.numRegs off2 M₂.code.length rejPC) ++ [.halt false]
    have hL : pfx.length = rejPC := by simp [pfx, rejPC, off1, off2]; omega
    have hCeq : C.code = pfx ++ [.halt false] := by
      dsimp only [C, muxMachine, pfx, off1, off2, rejPC]; simp [List.append_assoc]
    rw [hCeq, List.getElem?_append_right (by omega), hL, Nat.sub_self]; rfl
  have hslice1 : CodeSlice C off1 (M₁.code.map (shiftPCInstrAll M₁.numRegs off1 M₁.code.length rejPC)) := by
    intro i hi; dsimp only [C, muxMachine, off1, off2, rejPC]
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by simp), show ([Instr.popBranch 0 1 2 (2 + M₁.code.length + 1),
        .halt false] : List Instr).length = 2 from rfl, Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hoff1H : C.code[off1 + M₁.code.length]? = some (.halt false) := by
    let pfx := [Instr.popBranch 0 1 off1 off2, .halt false] ++
      M₁.code.map (shiftPCInstrAll M₁.numRegs off1 M₁.code.length rejPC)
    have hL : pfx.length = off1 + M₁.code.length := by simp [pfx, off1]; omega
    have hCeq : C.code = pfx ++ ([Instr.halt false] ++
      M₂.code.map (shiftPCInstrAll M₂.numRegs off2 M₂.code.length rejPC) ++ [.halt false, .halt false]) := by
      dsimp only [C, muxMachine, pfx, off1, off2, rejPC]; simp [List.append_assoc]
    rw [hCeq, List.getElem?_append_right (by omega), hL, Nat.sub_self]; rfl
  have hslice2 : CodeSlice C off2 (M₂.code.map (shiftPCInstrAll M₂.numRegs off2 M₂.code.length rejPC)) := by
    intro i hi
    let pfx := [Instr.popBranch 0 1 off1 off2, .halt false] ++
      M₁.code.map (shiftPCInstrAll M₁.numRegs off1 M₁.code.length rejPC) ++ [.halt false]
    have hL : pfx.length = off2 := by simp [pfx, off2]; omega
    have hCeq : C.code = pfx ++ (M₂.code.map (shiftPCInstrAll M₂.numRegs off2 M₂.code.length rejPC) ++
      [.halt false, .halt false]) := by
      dsimp only [C, muxMachine, pfx, off1, off2, rejPC]; simp [List.append_assoc]
    rw [hCeq, List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hoff2H : C.code[off2 + M₂.code.length]? = some (.halt false) := by
    let pfx := [Instr.popBranch 0 1 off1 off2, .halt false] ++
      M₁.code.map (shiftPCInstrAll M₁.numRegs off1 M₁.code.length rejPC) ++ [.halt false] ++
      M₂.code.map (shiftPCInstrAll M₂.numRegs off2 M₂.code.length rejPC)
    have hL : pfx.length = off2 + M₂.code.length := by simp [pfx, off2]; omega
    have hCeq : C.code = pfx ++ [.halt false, .halt false] := by
      dsimp only [C, muxMachine, pfx, off1, off2, rejPC]
    rw [hCeq, List.getElem?_append_right (by omega), hL, Nat.sub_self]; rfl
  have hstepStart : ∀ (A : Word → Bool) (x : Word) (b : Bool) (t : Nat) (ans : Bool),
      (if !b then AcceptsIn M₁ A x t ans else AcceptsIn M₂ A x t ans) →
      AcceptsIn C A (b :: x) (t + 1) ans := by
    intro A x b t ans hacc
    have hregsAg : ∀ (M : OracleMachine) (r : Nat),
        (((b :: x) :: List.replicate C.numRegs []).set 0 x).getD r [] = (initConfig M x).regs.getD r [] := by
      intro M r; cases r with
      | zero => simp [initConfig]
      | succ j =>
        rw [List.set_cons_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        dsimp only [initConfig]; rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hj1 : j < C.numRegs <;> by_cases hj2 : j < M.numRegs <;>
          simp [hj1, hj2]
    have h0 : C.code[0]? = some (.popBranch 0 1 off1 off2) := rfl
    cases b with
    | false =>
      obtain ⟨tr, hr⟩ := hacc
      have hsim := shiftPCAll_sim M₁ C off1 rejPC hrej hslice1 A t 0 (initConfig M₁ x).regs
        (((false :: x) :: List.replicate C.numRegs []).set 0 x) ans tr (by simp [initConfig])
        (by dsimp only [C, muxMachine]; simp) (hregsAg M₁) hr
      have hrun1 : ∃ trC, runFrom C A t ⟨off1, ((false :: x) :: List.replicate C.numRegs []).set 0 x, []⟩ =
          some (ans, trC) := by
        by_cases hlen : 0 < M₁.code.length
        · simpa [hlen] using hsim
        · cases t with
          | zero => simp [runWithTrace, runFrom] at hr
          | succ k =>
            have h0M : M₁.code[0]? = none := List.getElem?_eq_none (by omega)
            simp only [runWithTrace, runFrom, stepConfig, initConfig, h0M, Option.some.injEq,
              Prod.mk.injEq] at hr
            have hlen0 : M₁.code.length = 0 := by omega
            rw [hlen0, Nat.add_zero] at hoff1H
            exact ⟨[], by simp [runFrom, stepConfig, hoff1H, hr.1]⟩
      obtain ⟨trC, hC⟩ := hrun1
      refine ⟨trC, ?_⟩
      unfold runWithTrace initConfig; rw [runFrom, stepConfig, h0]; dsimp only
      rw [List.getD_cons_zero]; exact hC
    | true =>
      obtain ⟨tr, hr⟩ := hacc
      have hsim := shiftPCAll_sim M₂ C off2 rejPC hrej hslice2 A t 0 (initConfig M₂ x).regs
        (((true :: x) :: List.replicate C.numRegs []).set 0 x) ans tr (by simp [initConfig])
        (by dsimp only [C, muxMachine]; simp) (hregsAg M₂) hr
      have hrun2 : ∃ trC, runFrom C A t ⟨off2, ((true :: x) :: List.replicate C.numRegs []).set 0 x, []⟩ =
          some (ans, trC) := by
        by_cases hlen : 0 < M₂.code.length
        · simpa [hlen] using hsim
        · cases t with
          | zero => simp [runWithTrace, runFrom] at hr
          | succ k =>
            have h0M : M₂.code[0]? = none := List.getElem?_eq_none (by omega)
            simp only [runWithTrace, runFrom, stepConfig, initConfig, h0M, Option.some.injEq,
              Prod.mk.injEq] at hr
            have hlen0 : M₂.code.length = 0 := by omega
            rw [hlen0, Nat.add_zero] at hoff2H
            exact ⟨[], by simp [runFrom, stepConfig, hoff2H, hr.1]⟩
      obtain ⟨trC, hC⟩ := hrun2
      refine ⟨trC, ?_⟩
      unfold runWithTrace initConfig; rw [runFrom, stepConfig, h0]; dsimp only
      rw [List.getD_cons_zero]; exact hC
  refine ⟨C, c, d, ?_, ?_⟩
  · intro A z; cases z with
    | nil =>
      refine ⟨2, [], ?_⟩
      simp [runWithTrace, runFrom, stepConfig, initConfig, C, muxMachine, muxOracle]
    | cons b x =>
      cases b
      · obtain ⟨t, h⟩ := hR1 A x; exact ⟨t + 1, hstepStart A x false t (L₁ x) h⟩
      · obtain ⟨t, h⟩ := hR2 A x; exact ⟨t + 1, hstepStart A x true t (L₂ x) h⟩
  · intro z
    have h2 : 2 ≤ polyBound 2 0 z.length := by unfold polyBound; simp
    cases z with
    | nil =>
      refine ⟨[],
        runWithTrace_mono C H [] (t₁ := 2) (by have := hcd 0; simp only [List.length_nil] at h2 ⊢; omega) ?_⟩
      simp [runWithTrace, runFrom, stepConfig, initConfig, C, muxMachine, muxOracle]
    | cons b x =>
      have hxle : x.length ≤ (b :: x).length := by simp
      cases b
      · obtain ⟨tr, h⟩ := hstepStart H x false (polyBound c1 d1 x.length) (L₁ x) (hF1 x)
        have htm : polyBound c1 d1 x.length + 1 ≤ polyBound c d (false :: x).length := by
          have := polyBound_mono c1 d1 hxle; have := hS (false :: x).length; have := hcd (false :: x).length; omega
        exact ⟨tr, runWithTrace_mono C H (false :: x) htm h⟩
      · obtain ⟨tr, h⟩ := hstepStart H x true (polyBound c2 d2 x.length) (L₂ x) (hF2 x)
        have htm : polyBound c2 d2 x.length + 1 ≤ polyBound c d (true :: x).length := by
          have := polyBound_mono c2 d2 hxle; have := hS (true :: x).length; have := hcd (true :: x).length; omega
        exact ⟨tr, runWithTrace_mono C H (true :: x) htm h⟩

private theorem boolOp_turingPolyRed (op : Bool → Bool → Bool) (L₁ L₂ : Word → Bool) :
    TuringPolyRed (fun x => op (L₁ x) (L₂ x)) (muxOracle L₁ L₂) := by
  let M : OracleMachine := {
    numRegs := 0
    code := [
      .push 0 false 1,
      .query 0 2 5,
      .popBranch 0 3 3 3,
      .push 0 true 4,
      .query 0 8 9,
      .popBranch 0 6 6 6,
      .push 0 true 7,
      .query 0 10 11,
      .halt (op false false),
      .halt (op false true),
      .halt (op true false),
      .halt (op true true)
    ]
  }
  refine ⟨M, 10, 0, fun x => ?_⟩
  have h10 : 10 ≤ polyBound 10 0 x.length := by unfold polyBound; simp
  cases h1 : L₁ x <;> cases h2 : L₂ x
  · exact ⟨[(false :: x, false), (true :: x, false)], runWithTrace_mono M (muxOracle L₁ L₂) x (t₁ := 6) (by omega)
      (by simp [runWithTrace, runFrom, stepConfig, initConfig, M, muxOracle, h1, h2])⟩
  · exact ⟨[(false :: x, false), (true :: x, true)], runWithTrace_mono M (muxOracle L₁ L₂) x (t₁ := 6) (by omega)
      (by simp [runWithTrace, runFrom, stepConfig, initConfig, M, muxOracle, h1, h2])⟩
  · exact ⟨[(false :: x, true), (true :: x, false)], runWithTrace_mono M (muxOracle L₁ L₂) x (t₁ := 6) (by omega)
      (by simp [runWithTrace, runFrom, stepConfig, initConfig, M, muxOracle, h1, h2])⟩
  · exact ⟨[(false :: x, true), (true :: x, true)], runWithTrace_mono M (muxOracle L₁ L₂) x (t₁ := 6) (by omega)
      (by simp [runWithTrace, runFrom, stepConfig, initConfig, M, muxOracle, h1, h2])⟩

/-- Closure of `InPHelp H` under arbitrary binary Boolean combinations (`∪`, `∩`, `Δ`). -/
theorem inPHelp_boolOp (op : Bool → Bool → Bool) {H L₁ L₂ : Word → Bool}
    (h1 : InPHelp H L₁) (h2 : InPHelp H L₂) :
    InPHelp H (fun x => op (L₁ x) (L₂ x)) :=
  schoning85_phelp_closed_turing (inPHelp_mux h1 h2) (boolOp_turingPolyRed op L₁ L₂)

/-- Closure of `InPHelp H` under union. -/
theorem inPHelp_union {H L₁ L₂ : Word → Bool}
    (h1 : InPHelp H L₁) (h2 : InPHelp H L₂) : InPHelp H (fun x => L₁ x || L₂ x) :=
  inPHelp_boolOp (· || ·) h1 h2

/-- Closure of `InPHelp H` under intersection. -/
theorem inPHelp_inter {H L₁ L₂ : Word → Bool}
    (h1 : InPHelp H L₁) (h2 : InPHelp H L₂) : InPHelp H (fun x => L₁ x && L₂ x) :=
  inPHelp_boolOp (· && ·) h1 h2

/-- Closure of `InPHelp H` under symmetric difference. -/
theorem inPHelp_symmDiff {H L₁ L₂ : Word → Bool}
    (h1 : InPHelp H L₁) (h2 : InPHelp H L₂) : InPHelp H (fun x => xor (L₁ x) (L₂ x)) :=
  inPHelp_boolOp xor h1 h2

/-! ### Section 5: Structural Equivalences, Machine Coding, Sharpness, & `decide` Witnesses -/

/-- **Schöning (1985), Structural Equivalence 1:**
    `P = NP ∩ co-NP` holds if and only if no oracle can ever provide two-sided robust helping
    beyond `P`. -/
theorem schoning85_p_eq_np_inter_conp_iff_no_helping :
    (∀ L, InNP L ∧ InCoNP L → InP L) ↔ (∀ H L, InPHelp H L → InP L) := by
  constructor
  · intro hCollapse H L hHelp
    exact hCollapse L (schoning85_phelp_subset_np_inter_conp hHelp)
  · intro hNoHelp L hNPcoNP
    obtain ⟨H, _, hHelp⟩ := schoning85_np_inter_conp_subset_phelp hNPcoNP
    exact hNoHelp H L hHelp

/-- **Schöning (1985), Structural Equivalence 2:**
    `P = NP` holds if and only if no oracle can ever provide one-sided robust helping beyond `P`. -/
theorem schoning85_p_eq_np_iff_no_1helping :
    (∀ L, InNP L → InP L) ↔ (∀ H L, InP1Help H L → InP L) := by
  constructor
  · intro hCollapse H L hHelp
    exact hCollapse L (schoning85_p1help_subset_np hHelp)
  · intro hNoHelp L hNP
    obtain ⟨H, _, hHelp⟩ := schoning85_np_subset_p1help hNP
    exact hNoHelp H L hHelp

/-- Self-delimiting serialization of a list of words via iterated `encPair`. -/
def encWordList : List Word → Word
  | [] => []
  | w :: ws => encPair w (encWordList ws)

/-- Total inverse of `encWordList` decoding any bitstring into a finite list of words. -/
def decWordList (w : Word) : List Word :=
  match _h : decPair w with
  | some (hd, tl) => hd :: decWordList tl
  | none => []
termination_by w.length
decreasing_by
  have heq := (decPair_eq_some_iff w hd tl).mp _h
  rw [heq, encPair_length]; omega

/-- Round-trip identity `decWordList (encWordList ws) = ws`. -/
theorem decWordList_encWordList (ws : List Word) : decWordList (encWordList ws) = ws := by
  induction ws with
  | nil => simp [encWordList, decWordList, decPair, decPairAux]
  | cons w tl ih =>
    rw [encWordList, decWordList]
    split
    · next hd tl' h =>
      rw [decPair_encPair] at h; cases h; exact congrArg (w :: ·) ih
    · next h => rw [decPair_encPair] at h; cases h

/-- Concrete bitstring serialization of a query-free instruction (queries map to `.halt false`). -/
def encInstr : Instr → Word
  | .halt false => [false, false]
  | .halt true => [false, true]
  | .jump n => true :: false :: List.replicate n true
  | .push r b n =>
    true :: true :: false :: b :: encPair (List.replicate r true) (List.replicate n true)
  | .popBranch r e f t =>
    true :: true :: true ::
      encPair (List.replicate r true)
        (encPair (List.replicate e true)
          (encPair (List.replicate f true) (List.replicate t true)))
  | .query _ _ _ => [false, false]

/-- Total query-free instruction decoder mapping malformed bitstrings to `.halt false`. -/
def decInstr : Word → Instr
  | false :: false :: _ => .halt false
  | false :: true :: _ => .halt true
  | true :: false :: rest => .jump rest.length
  | true :: true :: false :: b :: rest =>
    match decPair rest with
    | some (rw, nw) => .push rw.length b nw.length
    | none => .halt false
  | true :: true :: true :: rest =>
    match decPair rest with
    | some (rw, r1) =>
      match decPair r1 with
      | some (ew, r2) =>
        match decPair r2 with
        | some (fw, tw) => .popBranch rw.length ew.length fw.length tw.length
        | none => .halt false
      | none => .halt false
    | none => .halt false
  | _ => .halt false

/-- Every decoded instruction is query-free. -/
theorem decInstr_queryFree (w : Word) :
    match decInstr w with | .query _ _ _ => False | _ => True := by
  match w with
  | false :: false :: _ => trivial
  | false :: true :: _ => trivial
  | true :: false :: _ => trivial
  | true :: true :: false :: _ :: rest =>
    dsimp only [decInstr]; cases decPair rest with | none => trivial | some _ => trivial
  | true :: true :: true :: rest =>
    dsimp only [decInstr]
    cases decPair rest with
    | none => trivial
    | some p1 =>
      rcases p1 with ⟨rw, r1⟩; dsimp only
      cases decPair r1 with
      | none => trivial
      | some p2 =>
        rcases p2 with ⟨ew, r2⟩; dsimp only
        cases decPair r2 with
        | none => trivial
        | some p3 => rcases p3 with ⟨fw, tw⟩; trivial
  | [] => trivial
  | [b] => cases b <;> trivial
  | [true, true] => trivial
  | [true, true, false] => trivial

/-- Exact round-trip `decInstr (encInstr i) = i` for every query-free instruction `i`. -/
theorem decInstr_encInstr {i : Instr}
    (hqf : match i with | .query _ _ _ => False | _ => True) :
    decInstr (encInstr i) = i := by
  cases i with
  | halt b => cases b <;> rfl
  | jump n => simp [encInstr, decInstr]
  | push r b n => simp [encInstr, decInstr, decPair_encPair]
  | popBranch r e f t => simp [encInstr, decInstr, decPair_encPair]
  | query _ _ _ => exact False.elim hqf

/-- Bitstring serialization of an `OracleMachine`. -/
def encMachine (M : OracleMachine) : Word :=
  encPair (List.replicate M.numRegs true) (encWordList (M.code.map encInstr))

/-- Total query-free `OracleMachine` decoder mapping arbitrary bitstrings to valid machines. -/
def decMachine (codeEnc : Word) : OracleMachine :=
  match decPair codeEnc with
  | some (nrW, codeW) => ⟨nrW.length, (decWordList codeW).map decInstr⟩
  | none => ⟨0, []⟩

/-- Every decoded machine `decMachine codeEnc` is query-free. -/
theorem decMachine_queryFree (codeEnc : Word) : QueryFree (decMachine codeEnc) := by
  intro instr hmem
  unfold decMachine at hmem
  cases h : decPair codeEnc with
  | none => simp [h] at hmem
  | some p =>
    simp only [h, List.mem_map] at hmem
    rcases hmem with ⟨w, _, rfl⟩
    exact decInstr_queryFree w

/-- Exact serialization round-trip `decMachine (encMachine M) = M` for every query-free `M`. -/
theorem decMachine_encMachine {M : OracleMachine} (hqf : QueryFree M) :
    decMachine (encMachine M) = M := by
  cases M with | mk numRegs code =>
  simp only [encMachine, decMachine, decPair_encPair, decWordList_encWordList, List.length_replicate,
    List.map_map, OracleMachine.mk.injEq, true_and]
  have hmap : List.map (decInstr ∘ encInstr) code = List.map id code := by
    refine List.map_congr_left fun i hi => ?_
    exact decInstr_encInstr (hqf i hi)
  simpa using hmap

section
open Classical

/-- Inverse of `wordIndex` (total via classical choice; satisfies `wordOfIndex (wordIndex w) = w`). -/
noncomputable def wordOfIndex (n : Nat) : Word :=
  if h : ∃ w : Word, wordIndex w = n then Classical.choose h else []

private theorem wordOfIndex_wordIndex (w : Word) : wordOfIndex (wordIndex w) = w := by
  have hex : ∃ w' : Word, wordIndex w' = wordIndex w := ⟨w, rfl⟩
  unfold wordOfIndex
  simp only [hex, ↓reduceDIte]
  exact wordIndex_inj (Classical.choose_spec hex)

/-- Explicit diagonal oracle `H_diag` strictly outside `InNP` (diagonalizes over all query-free
    verifiers `V` and polynomial clocks `(c, d)` on unary inputs `List.replicate k true`). -/
noncomputable def diagOutsideNP (x : Word) : Bool :=
  if x.all id then
    let k := x.length
    let p := Nat.unpair k
    let cd := Nat.unpair p.2
    let V := decMachine (wordOfIndex p.1)
    !decide (∃ w : Word, w.length ≤ polyBound cd.1 cd.2 k ∧
      AcceptsIn V (fun _ => false) (encPair x w) (polyBound cd.1 cd.2 k) true)
  else false

/-- **Sharpness Theorem 1 (Robustness Strictly Caps Non-Robust Oracle Power):**
    There exists an explicit oracle `H_diag = diagOutsideNP` such that:
    (1) `¬ InNP H_diag` (so `P^{H_diag} ⊄ NP ∩ co-NP`),
    (2) `InPOracle H_diag H_diag` (non-robust oracle queries trivially compute `H_diag`), yet
    (3) `∀ L, InPHelp H_diag L → InNP L ∧ InCoNP L` (robust helping remains capped inside
    `NP ∩ co-NP`). -/
theorem nonrobust_escapes_while_robust_bounded :
    ∃ H : Word → Bool,
      ¬ InNP H ∧ InPOracle H H ∧ (∀ L, InPHelp H L → InNP L ∧ InCoNP L) := by
  refine ⟨diagOutsideNP, ?_, ?_, fun _ h => schoning85_phelp_subset_np_inter_conp h⟩
  · rintro ⟨V, c, d, hqfV, _, hIff⟩
    let k := Nat.pair (wordIndex (encMachine V)) (Nat.pair c d)
    let x := List.replicate k true
    have hall : x.all id = true := by simp [x]
    have hdiag : diagOutsideNP x =
        !decide (∃ w : Word, w.length ≤ polyBound c d k ∧
          AcceptsIn V (fun _ => false) (encPair x w) (polyBound c d k) true) := by
      simp only [diagOutsideNP, hall, ↓reduceIte, x, List.length_replicate, k, Nat.unpair_pair,
        wordOfIndex_wordIndex, decMachine_encMachine hqfV]
    have hspec := hIff x
    simp only [x, List.length_replicate] at hspec
    cases hval : diagOutsideNP x
    · rw [hval] at hdiag hspec
      simp only [Bool.false_eq_true, false_iff] at hspec
      have h := hdiag.symm
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      exact hspec h
    · rw [hval] at hdiag hspec
      simp only [true_iff] at hspec
      have h := hdiag.symm
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h hspec
  · let M : OracleMachine := ⟨0, [.query 0 1 2, .halt false, .halt true]⟩
    refine ⟨M, 2, 0, fun x => ?_⟩
    have h2 : 2 ≤ polyBound 2 0 x.length := by unfold polyBound; simp
    cases hx : diagOutsideNP x <;>
      exact ⟨[(x, diagOutsideNP x)], runWithTrace_mono M diagOutsideNP x (t₁ := 2) h2
        (by simp [runWithTrace, runFrom, stepConfig, initConfig, M, hx])⟩

end

/-- If `Reaches M A c₁ c₂ t`, then `M` cannot halt in strictly fewer than `t` steps from `c₁`. -/
theorem reaches_runFrom_none_of_lt {M : OracleMachine} {A : Word → Bool} {c₁ c₂ : Config} {t : Nat}
    (hreach : Reaches M A c₁ c₂ t) : ∀ t' < t, runFrom M A t' c₁ = none := by
  induction hreach with
  | refl _ => intro _ hlt; omega
  | step hstep _ ih =>
    intro t' hlt
    cases t' with
    | zero => rfl
    | succ k => rw [runFrom, hstep]; exact ih k (by omega)

/-- Concrete 3-bit self-checking witness-search `OracleMachine` (`w* = [true, false, true]`):
    queries its oracle on the 3 adaptive prefixes in `pc 0..11`, verifies the candidate in
    `pc 12..15` (halting `true` in `13` steps under the truthful prefix helper), and on any
    mismatch falls back to deterministic enumeration of candidates `000..101` in `pc 16..37`. -/
def wit3Machine : OracleMachine where
  numRegs := 0
  code := [
    .push 0 true 1, .query 0 2 4, .popBranch 0 3 3 3, .push 0 false 4,
    .push 0 true 5, .query 0 6 8, .popBranch 0 7 7 7, .push 0 false 8,
    .push 0 true 9, .query 0 10 12, .popBranch 0 11 11 11, .push 0 false 12,
    .popBranch 0 16 16 13, .popBranch 0 16 14 16, .popBranch 0 16 16 15, .halt true,
    .popBranch 0 17 16 16,
    .push 0 false 18, .push 0 false 19, .push 0 false 20, .popBranch 0 21 21 21,
    .popBranch 0 22 22 22, .popBranch 0 23 23 23,
    .push 0 true 24, .push 0 false 25, .push 0 false 26, .popBranch 0 27 27 27,
    .popBranch 0 28 28 28, .popBranch 0 29 29 29,
    .push 0 false 30, .push 0 true 31, .push 0 false 32, .popBranch 0 33 33 33,
    .popBranch 0 34 34 34, .popBranch 0 35 35 35,
    .push 0 true 36, .push 0 false 37, .push 0 true 38,
    .popBranch 0 39 39 39, .popBranch 0 40 40 40, .popBranch 0 41 41 41, .halt true
  ]

/-- Enumeration of all `2 ^ 7 = 128` possible truth tables on the `7` adaptive prefix queries
    that `wit3Machine` can ever issue (`[true]`, `[true, b₀]`, `[true, b₁, b₀]`). -/
def oracleOfFin128 (c : Fin 128) (w : Word) : Bool :=
  match w with
  | [true] => c.val.testBit 0
  | [true, false] => c.val.testBit 1
  | [true, true] => c.val.testBit 2
  | [true, false, false] => c.val.testBit 3
  | [true, false, true] => c.val.testBit 4
  | [true, true, false] => c.val.testBit 5
  | [true, true, true] => c.val.testBit 6
  | _ => false

/-- Truthful prefix helper oracle for `wit3Machine`'s unique target witness `[true, false, true]`. -/
def H_wit3_true (w : Word) : Bool :=
  match w with
  | [true] => true
  | [true, false, true] => true
  | _ => false

/-- Kernel-checked exhaustive witness (`decide`): `wit3Machine` is robust across ALL `2^7 = 128`
    truth-table prefix oracles, halting with `true` within `50` steps for every `c : Fin 128`. -/
theorem wit3_robust_all_128 :
    ∀ c : Fin 128, (runWithTrace wit3Machine (oracleOfFin128 c) [] 50).map Prod.fst = some true := by
  decide

/-- Kernel-checked witness (`decide`): under the truthful prefix helper `H_wit3_true`,
    `wit3Machine` accepts on the fast path in `≤ 15` steps (`13` steps). -/
theorem wit3_fast_under_truthful :
    (runWithTrace wit3Machine H_wit3_true [] 15).map Prod.fst = some true := by
  decide

/-- Kernel-checked witness (`decide`): under the all-false lying oracle `fun _ => false`,
    `wit3Machine` has NOT halted after `25` steps (forced onto its fallback path). -/
theorem wit3_slow_under_liar :
    runWithTrace wit3Machine (fun _ => false) [] 25 = none := by
  decide

/-- Kernel-checked witness (`decide`): despite the lying oracle `fun _ => false`, `wit3Machine`'s
    deterministic fallback still succeeds with `true` within `50` steps. -/
theorem wit3_fallback_succeeds_under_liar :
    (runWithTrace wit3Machine (fun _ => false) [] 50).map Prod.fst = some true := by
  decide

end Schoning85
