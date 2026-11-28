import PNP.ClockedAlternationPureTables

/-!
# Constructive Clocked Cook–Levin Compilation and SAT Self-Reduction

Builds on `ClockedAlternationCore`, `ClockedAlternationHierarchy`, `ClockedAlternationEvaluators`,
and `ClockedAlternationPureTables` to provide the uniform polynomial-time Cook–Levin and
self-reduction infrastructure used by unconditional clocked Kannan lower bounds:

1. **Flat-Window Trace Semantics (`evaluate_eq_some_true_iff_windowStep`):** Proves cleanly over
   `[propext, Quot.sound]` that `BinaryMachine.evaluate p (x ++ w) T = some true` holds iff `T`
   iterations of `SATCertificate.windowStep p` from `(0, (T, initWindowCells (x ++ w) T))` reach
   an accepting control state scanning `some true`.
2. **Linear-Size Propositional Tableau (`bmTableauFormula`, `satisfiable_bmTableauFormula_iff`):**
   Encodes `T` flat-window steps in `O(T * (p.length + W))` formula nodes using prefix-OR
   state uniqueness (`O(Q)` per step instead of `O(Q^2)`) and auxiliary head-symbol and opcode
   wires, placing the `m` free witness variables at indices `0 .. m - 1`.
3. **Direct `Word`-Level Tableau Codec (`bmTableauWord`, `bmTableauWord_eq`, `bmTableauWord_length_le`):**
   Provides flat-word encodings (`encAndPrefixWord`, `encOrPrefixWord`, `encInitSliceWord`,
   `encStepSliceWord`, `encAcceptSliceWord`) proven equal to `encodeFormula (bmTableauFormula p x m T)`
   and bounded in length by an explicit quartic polynomial in `T + |x| + m + 2`, enabling the
   streaming `StackBlock` compiler in `PNP/ClockedAlternationCookLevinCompiler.lean` to work
   entirely over `Word` stacks without dependent `Formula N` types.
-/

namespace PNP.ClockedAlternationCookLevin

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.ClockedSearch
open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems
open PNP.ConstructiveKarpLipton hiding Word
open PNP.KannanTheorem hiding Word
open PNP.ClockedAlternationCore
open PNP.ClockedAlternationHierarchy
open PNP.ClockedAlternationEvaluators
open PNP.ClockedAlternationPureTables

/-! ## Section 4C.1: Choice-Free Flat-Window Semantics for `BinaryMachine.evaluate` -/

private def CfgRel (c₁ c₂ : Config) : Prop :=
  c₁.1 = c₂.1 ∧ c₁.2.2.1 = c₂.2.2.1 ∧
    (∀ i : Nat, (c₁.2.1[i]?).getD none = (c₂.2.1[i]?).getD none) ∧
    (∀ i : Nat, (c₁.2.2.2[i]?).getD none = (c₂.2.2.2[i]?).getD none)

private theorem getElem?_tail_getD {α : Type} (xs : List α) (d : α) (i : Nat) :
    (xs.tail[i]?).getD d = (xs[i + 1]?).getD d := by
  cases xs with
  | nil => simp
  | cons _ tl => simp

private theorem head?_getD_eq_zero {α : Type} (xs : List α) (d : α) :
    xs.head?.getD d = (xs[0]?).getD d := by
  cases xs <;> rfl

private theorem cfgRel_stepOrStay {p : Program} {c₁ c₂ : Config} (h : CfgRel c₁ c₂) :
    CfgRel (stepOrStay p c₁) (stepOrStay p c₂) := by
  rcases h with ⟨hq, hc, hl, hr⟩
  have hlkp : BinaryMachine.lookup p c₁.1 c₁.2.2.1 = BinaryMachine.lookup p c₂.1 c₂.2.2.1 := by
    rw [hq, hc]
  dsimp only [stepOrStay, BinaryMachine.step]
  rw [hlkp]
  cases hl_res : BinaryMachine.lookup p c₂.1 c₂.2.2.1 with
  | none => exact ⟨hq, hc, hl, hr⟩
  | some ins =>
      dsimp only [bind, Option.bind]
      by_cases hqlt : ins.1 < p.length
      · simp only [hqlt, ↓reduceIte]
        have hleft : CfgRel (ins.1, BinaryMachine.left c₁.2) (ins.1, BinaryMachine.left c₂.2) := by
          refine ⟨rfl, ?_, fun i => ?_, fun i => ?_⟩
          · dsimp only [BinaryMachine.left]; rw [head?_getD_eq_zero, head?_getD_eq_zero]; exact hl 0
          · dsimp only [BinaryMachine.left]; rw [getElem?_tail_getD, getElem?_tail_getD]; exact hl (i + 1)
          · cases i with
            | zero => simp only [BinaryMachine.left, List.getElem?_cons_zero, Option.getD_some, hc]
            | succ k => simp only [BinaryMachine.left, List.getElem?_cons_succ]; exact hr k
        have hright : CfgRel (ins.1, BinaryMachine.right c₁.2) (ins.1, BinaryMachine.right c₂.2) := by
          refine ⟨rfl, ?_, fun i => ?_, fun i => ?_⟩
          · dsimp only [BinaryMachine.right]; rw [head?_getD_eq_zero, head?_getD_eq_zero]; exact hr 0
          · cases i with
            | zero => simp only [BinaryMachine.right, List.getElem?_cons_zero, Option.getD_some, hc]
            | succ k => simp only [BinaryMachine.right, List.getElem?_cons_succ]; exact hl k
          · dsimp only [BinaryMachine.right]; rw [getElem?_tail_getD, getElem?_tail_getD]; exact hr (i + 1)
        have hwr (s : Symbol) :
            CfgRel (ins.1, BinaryMachine.write s c₁.2) (ins.1, BinaryMachine.write s c₂.2) :=
          ⟨rfl, rfl, hl, hr⟩
        unfold BinaryMachine.action
        split_ifs <;> simp only [Option.map_some, Option.map_none]
        · exact hleft
        · exact hright
        · exact hwr none
        · exact hwr (some false)
        · exact hwr (some true)
        · exact ⟨hq, hc, hl, hr⟩
      · simp only [hqlt, ↓reduceIte]; exact ⟨hq, hc, hl, hr⟩

private theorem cfgRel_stepOrStay_iterate {p : Program} {c₁ c₂ : Config} (h : CfgRel c₁ c₂) (t : Nat) :
    CfgRel ((stepOrStay p)^[t] c₁) ((stepOrStay p)^[t] c₂) := by
  induction t with
  | zero => exact h
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact cfgRel_stepOrStay ih

private theorem cfgRel_haltOutput {p : Program} {c₁ c₂ : Config} (h : CfgRel c₁ c₂) :
    BinaryMachine.haltOutput p c₁ = BinaryMachine.haltOutput p c₂ := by
  rcases h with ⟨hq, hc, _, _⟩
  dsimp only [BinaryMachine.haltOutput]
  rw [hq, hc]

private theorem cfgRel_initWindow (inp : Word) (T : Nat) :
    CfgRel (0, windowTapeData (initWindowCells inp T) T) (BinaryMachine.initial inp) := by
  let ic := initWindowCells inp T
  have htake : ic.take T = List.replicate T none := by
    dsimp only [ic, initWindowCells]
    rw [List.append_assoc, List.take_left' (by simp)]
  have hdropT : ic.drop T = inp.map some ++ List.replicate (T + 2) none := by
    dsimp only [ic, initWindowCells]
    rw [List.append_assoc, List.drop_left' (by simp)]
  have hcur : (ic[T]?).getD none = (inp.map some).head?.getD none := by
    rw [← List.head?_drop (i := T) (l := ic), hdropT]
    cases inp with
    | nil => simp [List.replicate_succ]
    | cons b _ => rfl
  refine ⟨rfl, by simpa [windowTapeData, BinaryMachine.initial] using hcur, fun i => ?_, fun i => ?_⟩
  · dsimp only [windowTapeData, BinaryMachine.initial]
    rw [htake, List.reverse_replicate]
    simp only [List.getElem?_nil, Option.getD_none]
    let repL : List Symbol := List.replicate T none
    change (repL[i]?).getD none = none
    rcases hi : repL[i]? with _ | s
    · rfl
    · obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hi)).2; rfl
  · dsimp only [windowTapeData, BinaryMachine.initial]
    cases inp with
    | nil =>
        have hdrop1 : ic.drop (T + 1) = List.replicate (T + 1) none := by
          rw [← List.drop_drop, hdropT]
          simp [List.replicate_succ]
        rw [hdrop1]
        let repR : List Symbol := List.replicate (T + 1) none
        change (repR[i]?).getD none = none
        rcases hj : repR[i]? with _ | s
        · rfl
        · obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hj)).2; rfl
    | cons hd tl =>
        have hdrop1 : ic.drop (T + 1) = (tl.map some) ++ List.replicate (T + 2) none := by
          rw [← List.drop_drop, hdropT]
          rfl
        rw [hdrop1]
        let rhs : List Symbol := (tl.map some) ++ List.replicate (T + 2) none
        let tlm : List Symbol := tl.map some
        change (rhs[i]?).getD none = (tlm[i]?).getD none
        by_cases hi : i < tlm.length
        · rw [List.getElem?_append_left hi]
        · have hnil : tlm[i]? = none := List.getElem?_eq_none (by omega)
          dsimp only [tlm] at hi
          dsimp only [rhs, tlm]
          rw [List.getElem?_append_right (by omega), hnil]
          let repR : List Symbol := List.replicate (T + 2) none
          change (repR[i - tlm.length]?).getD none = none
          rcases hj : repR[i - tlm.length]? with _ | s
          · rfl
          · obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hj)).2; rfl

private theorem stepOrStay_windowStep (p : Program) (q pos : Nat) (cells : List Symbol)
    (hlo : 1 ≤ pos) (hhi : pos + 1 < cells.length) :
    let st' := windowStep p (q, (pos, cells))
    stepOrStay p (q, windowTapeData cells pos) =
      (st'.1, windowTapeData st'.2.2 st'.2.1) := by
  dsimp only [windowStep, classifyTrans, stepOrStay, BinaryMachine.step, windowTapeData]
  cases hlkp : BinaryMachine.lookup p q ((cells[pos]?).getD none) with
  | none => rfl
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only [bind, Option.bind]
      by_cases hvalid : q' < p.length ∧ validActionOp op = true
      · have hqlt : q' < p.length := hvalid.1
        have hvb : (decide (q' < p.length) && validActionOp op) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true hqlt, hvalid.2⟩
        simp only [hvb, ↓reduceIte, applyWindowOp]
        have hp_lt : pos < cells.length := by omega
        have hp_sub : pos - 1 + 1 = pos := by omega
        have hpm1 : pos - 1 < cells.length := by omega
        match op, hvalid.2 with
        | 1, _ =>
            simp only [hqlt, ↓reduceIte, BinaryMachine.action, Option.map_some, Option.getD_some,
              BinaryMachine.left]
            have htake_eq : cells.take pos = cells.take (pos - 1) ++ [cells[pos - 1]] := by
              conv_lhs => rw [show pos = (pos - 1) + 1 by omega]
              rw [List.take_add_one, List.getElem?_eq_getElem hpm1, Option.toList_some]
            have htk : ((cells.take pos).reverse).tail = (cells.take (pos - 1)).reverse := by
              rw [htake_eq, List.reverse_append, List.reverse_singleton, List.singleton_append]
              rfl
            have hhd : ((cells.take pos).reverse).head?.getD none = (cells[pos - 1]?).getD none := by
              rw [htake_eq, List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.head?_cons, List.getElem?_eq_getElem hpm1, Option.getD_some]
            have hdr : (cells[pos]?).getD none :: cells.drop (pos + 1) = cells.drop (pos - 1 + 1) := by
              rw [hp_sub, List.getElem?_eq_getElem hp_lt, Option.getD_some,
                ← List.drop_eq_getElem_cons hp_lt]
            simp only [htk, hhd, hdr, hp_sub]
        | 2, _ =>
            simp only [hqlt, ↓reduceIte, BinaryMachine.action, Option.map_some, Option.getD_some,
              BinaryMachine.right, show ((2 : Nat) = 1) = False by decide]
            have htk : (cells[pos]?).getD none :: (cells.take pos).reverse =
                (cells.take (pos + 1)).reverse := by
              rw [List.take_add_one, List.getElem?_eq_getElem hp_lt, Option.getD_some,
                Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append]
            have hhd : (cells.drop (pos + 1)).head?.getD none = (cells[pos + 1]?).getD none := by
              rw [List.head?_drop]
            have hdr : (cells.drop (pos + 1)).tail = cells.drop (pos + 1 + 1) := by
              rw [← List.drop_one, List.drop_drop, Nat.add_comm (pos + 1) 1]
            simp only [htk, hhd, hdr]
        | 3, _ =>
            simp only [hqlt, ↓reduceIte, BinaryMachine.action, Option.map_some, Option.getD_some,
              BinaryMachine.write, show ((3 : Nat) = 1) = False by decide,
              show ((3 : Nat) = 2) = False by decide]
            rw [List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self hp_lt,
              Option.getD_some, List.drop_set_of_lt (Nat.lt_succ_self _)]
        | 4, _ =>
            simp only [hqlt, ↓reduceIte, BinaryMachine.action, Option.map_some, Option.getD_some,
              BinaryMachine.write, show ((4 : Nat) = 1) = False by decide,
              show ((4 : Nat) = 2) = False by decide, show ((4 : Nat) = 3) = False by decide]
            rw [List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self hp_lt,
              Option.getD_some, List.drop_set_of_lt (Nat.lt_succ_self _)]
        | 5, _ =>
            simp only [hqlt, ↓reduceIte, BinaryMachine.action, Option.map_some, Option.getD_some,
              BinaryMachine.write, show ((5 : Nat) = 1) = False by decide,
              show ((5 : Nat) = 2) = False by decide, show ((5 : Nat) = 3) = False by decide,
              show ((5 : Nat) = 4) = False by decide]
            rw [List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self hp_lt,
              Option.getD_some, List.drop_set_of_lt (Nat.lt_succ_self _)]
      · have hnot : ¬ (q' < p.length ∧ validActionOp op = true) := hvalid
        have hvb : (decide (q' < p.length) && validActionOp op) = false := by
          apply Bool.eq_false_iff.mpr; intro h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact hnot h
        simp only [hvb, Bool.false_eq_true, ↓reduceIte, applyWindowOp]
        by_cases hqlt : q' < p.length
        · have hop : ¬ validActionOp op = true := fun hv => hnot ⟨hqlt, hv⟩
          have hn1 : op ≠ 1 := fun h => hop (by subst h; rfl)
          have hn2 : op ≠ 2 := fun h => hop (by subst h; rfl)
          have hn3 : op ≠ 3 := fun h => hop (by subst h; rfl)
          have hn4 : op ≠ 4 := fun h => hop (by subst h; rfl)
          have hn5 : op ≠ 5 := fun h => hop (by subst h; rfl)
          simp only [hqlt, ↓reduceIte, BinaryMachine.action, hn1, hn2, hn3, hn4, hn5,
            Option.map_none, Option.getD_none]
        · simp only [hqlt, ↓reduceIte, Option.getD_none]

private theorem windowStep_bounds (p : Program) (c : Nat × Nat × List Symbol) :
    c.2.1 - 1 ≤ (windowStep p c).2.1 ∧
      (windowStep p c).2.1 ≤ c.2.1 + 1 ∧
      (windowStep p c).2.2.length = c.2.2.length := by
  dsimp only [windowStep]
  rcases (classifyTrans p c.1 (c.2.2[c.2.1]?.getD none)).2 with _ | _ | _ | _ | _ | _ | k <;>
    simp [applyWindowOp, List.length_set] <;> omega

private theorem applyWindowOp_fst_iff (op pos i W : Nat) (cells : List Symbol)
    (hop : op < 6) (hpos1 : 1 ≤ pos) (hpos2 : pos + 1 < W) (hi : i < W) :
    decide (i = (applyWindowOp op pos cells).1) =
      (((i = pos) && decide (op = 0 ∨ op = 3 ∨ op = 4 ∨ op = 5)) ||
        (if i + 1 < W then decide (i + 1 = pos) && decide (op = 1) else false) ||
        (if 0 < i then decide (i - 1 = pos) && decide (op = 2) else false)) := by
  by_cases h1 : i + 1 < W <;> by_cases h2 : 0 < i
  · simp only [h1, h2, ↓reduceIte]
    rcases op with _ | _ | _ | _ | _ | _ | k <;>
      first | omega | (simp [applyWindowOp]; first | done | omega)
  · simp only [h1, h2, ↓reduceIte, Bool.or_false]
    rcases op with _ | _ | _ | _ | _ | _ | k <;>
      first | omega | (simp [applyWindowOp]; first | done | omega)
  · simp only [h1, h2, ↓reduceIte, Bool.or_false]
    rcases op with _ | _ | _ | _ | _ | _ | k <;>
      first | omega | (simp [applyWindowOp]; first | done | omega)
  · omega

private theorem applyWindowOp_isSome_eq (op pos i : Nat) (cells : List Symbol)
    (hop : op < 6) (hi : i < cells.length) :
    (((applyWindowOp op pos cells).2[i]?).getD none).isSome =
      ((decide (i = pos) && decide (op = 4 ∨ op = 5)) ||
        ((!decide (i = pos) || decide (op = 0 ∨ op = 1 ∨ op = 2)) &&
          ((cells[i]?).getD none).isSome)) := by
  rcases op with _ | _ | _ | _ | _ | _ | k
  · simp [applyWindowOp]
  · simp [applyWindowOp]
  · simp [applyWindowOp]
  · by_cases hpi : i = pos
    · subst hpi; simp [applyWindowOp, hi]
    · simp [applyWindowOp, hpi, List.getElem?_set_ne (Ne.symm hpi)]
  · by_cases hpi : i = pos
    · subst hpi; simp [applyWindowOp, hi]
    · simp [applyWindowOp, hpi, List.getElem?_set_ne (Ne.symm hpi)]
  · by_cases hpi : i = pos
    · subst hpi; simp [applyWindowOp, hi]
    · simp [applyWindowOp, hpi, List.getElem?_set_ne (Ne.symm hpi)]
  · omega

private theorem applyWindowOp_getD_eq (op pos i : Nat) (cells : List Symbol)
    (hop : op < 6) (hi : i < cells.length) :
    (((applyWindowOp op pos cells).2[i]?).getD none).getD false =
      ((decide (i = pos) && decide (op = 5)) ||
        ((!decide (i = pos) || decide (op = 0 ∨ op = 1 ∨ op = 2)) &&
          ((cells[i]?).getD none).getD false)) := by
  rcases op with _ | _ | _ | _ | _ | _ | k
  · simp [applyWindowOp]
  · simp [applyWindowOp]
  · simp [applyWindowOp]
  · by_cases hpi : i = pos
    · subst hpi; simp [applyWindowOp, hi]
    · simp [applyWindowOp, hpi, List.getElem?_set_ne (Ne.symm hpi)]
  · by_cases hpi : i = pos
    · subst hpi; simp [applyWindowOp, hi]
    · simp [applyWindowOp, hpi, List.getElem?_set_ne (Ne.symm hpi)]
  · by_cases hpi : i = pos
    · subst hpi; simp [applyWindowOp, hi]
    · simp [applyWindowOp, hpi, List.getElem?_set_ne (Ne.symm hpi)]
  · omega

/-- Soundness and invariants for `t ≤ T` iterations of `SATCertificate.windowStep p` starting at
`(0, (T, initWindowCells inp T))`: preserves bounds on `q`, `pos`, `cells.length`, and relates to
`(stepOrStay p)^[t] (BinaryMachine.initial inp)`. -/
theorem windowStep_iterate_spec (p : Program) (inp : Word) (T t : Nat) (ht : t ≤ T) :
    let st := (windowStep p)^[t] (0, (T, initWindowCells inp T))
    st.1 < p.length + 1 ∧ T - t ≤ st.2.1 ∧ st.2.1 ≤ T + t ∧
      st.2.2.length = 2 * T + inp.length + 2 ∧
      CfgRel (st.1, windowTapeData st.2.2 st.2.1) ((stepOrStay p)^[t] (BinaryMachine.initial inp)) := by
  induction t with
  | zero =>
      refine ⟨Nat.zero_lt_succ _, Nat.le_refl T, Nat.le_refl T, ?_, cfgRel_initWindow inp T⟩
      dsimp only [Function.iterate_zero_apply, initWindowCells]
      simp; omega
  | succ t ih =>
      obtain ⟨hq, hlo, hhi, hclen, hrel⟩ := ih (by omega)
      set st := (windowStep p)^[t] (0, (T, initWindowCells inp T))
      have hlt_T : t < T := ht
      have hpos1 : 1 ≤ st.2.1 := by omega
      have hpos2 : st.2.1 + 1 < st.2.2.length := by omega
      have hstep := stepOrStay_windowStep p st.1 st.2.1 st.2.2 hpos1 hpos2
      have hstep_cfg : CfgRel ((windowStep p st).1,
            windowTapeData (windowStep p st).2.2 (windowStep p st).2.1)
          (stepOrStay p ((stepOrStay p)^[t] (BinaryMachine.initial inp))) := by
        rw [← hstep]; exact cfgRel_stepOrStay hrel
      have hwb := windowStep_bounds p st
      have hwb1 : st.2.1 - 1 ≤ (windowStep p st).2.1 := hwb.1
      have hwb2 : (windowStep p st).2.1 ≤ st.2.1 + 1 := hwb.2.1
      dsimp only [st] at hwb1 hwb2 hlo hhi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨?_, by omega, by omega, hwb.2.2.trans hclen, hstep_cfg⟩
      · dsimp only [windowStep, classifyTrans]
        cases hlkp : BinaryMachine.lookup p st.1 ((st.2.2[st.2.1]?).getD none) with
        | none => exact hq
        | some ins =>
            dsimp only
            by_cases hc : (decide (ins.1 < p.length) && validActionOp ins.2) = true
            · simp only [hc, ↓reduceIte]
              have hlt' := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
              omega
            · have hcf : (decide (ins.1 < p.length) && validActionOp ins.2) = false :=
                Bool.eq_false_iff.mpr hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact hq

private theorem boundedRun_fst_eq_stepOrStay (p : Program) (fuel : Nat) (c : Config) :
    (BinaryMachine.boundedRun p fuel c).1 = (stepOrStay p)^[fuel] c := by
  rw [← bmBoundedRun_eq_boundedRun]
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      rw [Function.iterate_succ_apply', ← ih]
      change (bmTick p (bmBoundedRun p fuel c)).1 =
        stepOrStay p (bmBoundedRun p fuel c).1
      dsimp only [bmTick, stepOrStay]
      rw [bmStep_eq_step]
      cases BinaryMachine.step p (bmBoundedRun p fuel c).1 <;> rfl

/-- Exact flat-window characterization of clocked `BinaryMachine.evaluate` (`[propext, Quot.sound]`). -/
theorem evaluate_eq_some_true_iff_windowStep (p : Program) (inp : Word) (T : Nat) :
    BinaryMachine.evaluate p inp T = some true ↔
      let stT := (windowStep p)^[T] (0, (T, initWindowCells inp T))
      acceptsState p stT.1 = true ∧ (stT.2.2[stT.2.1]?).getD none = some true := by
  dsimp only
  obtain ⟨_, _, _, _, hrel⟩ := windowStep_iterate_spec p inp T T (Nat.le_refl T)
  set stT := (windowStep p)^[T] (0, (T, initWindowCells inp T))
  have hev : BinaryMachine.evaluate p inp T =
      BinaryMachine.haltOutput p (stT.1, windowTapeData stT.2.2 stT.2.1) := by
    dsimp only [BinaryMachine.evaluate]
    rw [boundedRun_fst_eq_stepOrStay]
    exact (cfgRel_haltOutput hrel).symm
  rw [hev]
  dsimp only [BinaryMachine.haltOutput, windowTapeData, acceptsState]
  cases hlkp : BinaryMachine.lookup p stT.1 ((stT.2.2[stT.2.1]?).getD none) with
  | none =>
      simp only [Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨hacc, hsym⟩
      rw [hsym] at hlkp; rw [hlkp] at hacc
      exact Bool.noConfusion hacc
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only [Option.bind_some]
      by_cases h0 : op = 0
      · subst h0
        simp only [↓reduceIte]
        constructor
        · intro hsym
          have hlk' : BinaryMachine.lookup p stT.1 (some true) = some (q', 0) := by
            simpa [hsym] using hlkp
          simp [hlk', hsym]
        · rintro ⟨_, hsym⟩
          exact hsym
      · simp only [h0, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hacc, hsym⟩
        rw [hsym] at hlkp; rw [hlkp] at hacc
        simp [h0] at hacc

/-! ## Section 4C.2: Linear-Size Cook–Levin Tableau Formula (`bmTableauFormula`) -/

/-- State control-space size `Q := p.length + 1` for program `p`. -/
def bmTabQ (p : Program) : Nat := p.length + 1

/-- Flat-window cell width `W := 2 * T + nx + m + 2` for input length `nx`, witness length `m`, and clock `T`. -/
def bmTabW (nx m T : Nat) : Nat := 2 * T + nx + m + 2

/-- Number of Boolean tableau variables per time slice:
`Q` state bits, `Q` prefix-OR uniqueness bits, `W` head bits, `2 * W` cell bits, `3` head-symbol bits,
and `6` action opcode bits. -/
def bmTabFrame (p : Program) (nx m T : Nat) : Nat :=
  2 * bmTabQ p + 3 * bmTabW nx m T + 9

/-- Total number of propositional variables in `bmTableauFormula p x m T`:
`m` leading witness bits plus `(T + 1)` time slices of size `bmTabFrame p x.length m T`. -/
def bmTableauVarCount (p : Program) (x : Word) (m T : Nat) : Nat :=
  m + (T + 1) * bmTabFrame p x.length m T

/-- Translates symbol index `0 / 1 / 2` to `Symbol` (`none / some false / some true`). -/
def bmSymOfIdx : Nat → Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem bmSymOfIdx_surj (s : Symbol) : ∃ idx < 3, bmSymOfIdx idx = s := by
  cases s with
  | none => exact ⟨0, by decide, rfl⟩
  | some b =>
      cases b with
      | false => exact ⟨1, by decide, rfl⟩
      | true => exact ⟨2, by decide, rfl⟩

/-- Conjunction of a list of formulas in `Formula N`, defaulting to `.neg .falsum`. -/
def fAndList {N : Nat} : List (Formula N) → Formula N
  | [] => .neg .falsum
  | f :: fs => .conj f (fAndList fs)

/-- Disjunction `a ∨ b := ¬(¬a ∧ ¬b)`. -/
def fDisj {N : Nat} (a b : Formula N) : Formula N :=
  .neg (.conj (.neg a) (.neg b))

/-- Implication `a → b := ¬(a ∧ ¬b)`. -/
def fImp {N : Nat} (a b : Formula N) : Formula N :=
  .neg (.conj a (.neg b))

/-- Disjunction of a list of formulas in `Formula N`, defaulting to `.falsum`. -/
def fOrList {N : Nat} : List (Formula N) → Formula N
  | [] => .falsum
  | f :: fs => fDisj f (fOrList fs)

@[simp] private theorem eval_falsum {N : Nat} (σ : Assignment N) :
    (Formula.falsum : Formula N).eval σ = false := rfl

@[simp] private theorem eval_neg {N : Nat} (a : Formula N) (σ : Assignment N) :
    (Formula.neg a).eval σ = !a.eval σ := rfl

@[simp] private theorem eval_conj {N : Nat} (a b : Formula N) (σ : Assignment N) :
    (Formula.conj a b).eval σ = (a.eval σ && b.eval σ) := rfl

@[simp] private theorem eval_fAndList {N : Nat} (fs : List (Formula N)) (σ : Assignment N) :
    (fAndList fs).eval σ = fs.all (fun f => f.eval σ) := by
  induction fs with
  | nil => simp [fAndList]
  | cons f fs ih => simp [fAndList, ih]

@[simp] private theorem eval_fDisj {N : Nat} (a b : Formula N) (σ : Assignment N) :
    (fDisj a b).eval σ = (a.eval σ || b.eval σ) := by
  simp [fDisj, Formula.eval]

@[simp] private theorem eval_fImp {N : Nat} (a b : Formula N) (σ : Assignment N) :
    (fImp a b).eval σ = (!a.eval σ || b.eval σ) := by
  simp [fImp, Formula.eval]

@[simp] private theorem eval_fOrList {N : Nat} (fs : List (Formula N)) (σ : Assignment N) :
    (fOrList fs).eval σ = fs.any (fun f => f.eval σ) := by
  induction fs with
  | nil => simp [fOrList]
  | cons f fs ih => simp [fOrList, ih]

/-- Variable `.var ⟨min idx (N - 1), ...⟩` inside `Formula N` when `0 < N`. -/
private def tabVar (N : Nat) (hN : 0 < N) (idx : Nat) : Formula N :=
  .var ⟨min idx (N - 1), by omega⟩

private theorem eval_tabVar {N : Nat} (hN : 0 < N) {idx : Nat} (hi : idx < N)
    (σ : Assignment N) :
    (tabVar N hN idx).eval σ = σ ⟨idx, hi⟩ := by
  have hm : min idx (N - 1) = idx := Nat.min_eq_left (by omega)
  simp only [tabVar, Formula.eval, hm]

private theorem bmTableauVarCount_pos (p : Program) (x : Word) (m T : Nat) :
    0 < bmTableauVarCount p x m T := by
  have hF : 0 < bmTabFrame p x.length m T := by
    dsimp only [bmTabFrame, bmTabQ, bmTabW]; omega
  have hm : 0 < (T + 1) * bmTabFrame p x.length m T := Nat.mul_pos (Nat.succ_pos T) hF
  dsimp only [bmTableauVarCount]; omega

/-- Base variable index `m + t * F` for time-slice `t` of the Cook–Levin tableau. -/
def sliceBase (m F t : Nat) : Nat := m + t * F

private def qVarOf (p : Program) (x : Word) (m T t q : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let F := bmTabFrame p x.length m T
  tabVar _ (bmTableauVarCount_pos p x m T) (sliceBase m F t + q)

private def pVarOf (p : Program) (x : Word) (m T t q : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let F := bmTabFrame p x.length m T
  tabVar _ (bmTableauVarCount_pos p x m T) (sliceBase m F t + bmTabQ p + q)

private def hVarOf (p : Program) (x : Word) (m T t i : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let F := bmTabFrame p x.length m T
  tabVar _ (bmTableauVarCount_pos p x m T) (sliceBase m F t + 2 * bmTabQ p + i)

private def isVarOf (p : Program) (x : Word) (m T t i : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let F := bmTabFrame p x.length m T
  let W := bmTabW x.length m T
  tabVar _ (bmTableauVarCount_pos p x m T) (sliceBase m F t + 2 * bmTabQ p + W + i)

private def bVarOf (p : Program) (x : Word) (m T t i : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let F := bmTabFrame p x.length m T
  let W := bmTabW x.length m T
  tabVar _ (bmTableauVarCount_pos p x m T) (sliceBase m F t + 2 * bmTabQ p + 2 * W + i)

private def hsymVarOf (p : Program) (x : Word) (m T t s : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let F := bmTabFrame p x.length m T
  let W := bmTabW x.length m T
  tabVar _ (bmTableauVarCount_pos p x m T) (sliceBase m F t + 2 * bmTabQ p + 3 * W + s)

private def actVarOf (p : Program) (x : Word) (m T t op : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let F := bmTabFrame p x.length m T
  let W := bmTabW x.length m T
  tabVar _ (bmTableauVarCount_pos p x m T) (sliceBase m F t + 2 * bmTabQ p + 3 * W + 3 + op)

private def boolLit (N : Nat) (b : Bool) : Formula N :=
  if b then .neg .falsum else .falsum

@[simp] private theorem eval_boolLit {N : Nat} (b : Bool) (σ : Assignment N) :
    (boolLit N b).eval σ = b := by
  cases b <;> rfl

private def initBitFormula (p : Program) (x : Word) (m T i : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  if i < T then .falsum
  else if i < T + x.length then boolLit _ (x[i - T]?.getD false)
  else if i < T + x.length + m then
    tabVar _ (bmTableauVarCount_pos p x m T) (i - (T + x.length))
  else .falsum

private def initSliceFormula (p : Program) (x : Word) (m T : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let Q := bmTabQ p
  let W := bmTabW x.length m T
  let qInit := fAndList ((List.range Q).map fun q =>
    formulaIff (qVarOf p x m T 0 q) (boolLit _ (decide (q = 0))))
  let hInit := fAndList ((List.range W).map fun i =>
    formulaIff (hVarOf p x m T 0 i) (boolLit _ (decide (i = T))))
  let isInit := fAndList ((List.range W).map fun i =>
    formulaIff (isVarOf p x m T 0 i) (boolLit _ (decide (T ≤ i ∧ i < T + x.length + m))))
  let bInit := fAndList ((List.range W).map fun i =>
    formulaIff (bVarOf p x m T 0 i) (initBitFormula p x m T i))
  .conj (.conj qInit hInit) (.conj isInit bInit)

private def symCondFormula (p : Program) (x : Word) (m T t i s : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  match s with
  | 0 => .neg (isVarOf p x m T t i)
  | 1 => .conj (isVarOf p x m T t i) (.neg (bVarOf p x m T t i))
  | _ => .conj (isVarOf p x m T t i) (bVarOf p x m T t i)

private def headSymFormula (p : Program) (x : Word) (m T t : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let W := bmTabW x.length m T
  fAndList ((List.range 3).map fun s =>
    formulaIff (hsymVarOf p x m T t s)
      (fOrList ((List.range W).map fun i =>
        .conj (hVarOf p x m T t i) (symCondFormula p x m T t i s))))

private def stateAtMostOneFormula (p : Program) (x : Word) (m T t : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let c0 := formulaIff (pVarOf p x m T t 0) (qVarOf p x m T t 0)
  let cStep := fAndList ((List.range p.length).map fun q =>
    .conj
      (formulaIff (pVarOf p x m T t (q + 1)) (fDisj (pVarOf p x m T t q) (qVarOf p x m T t (q + 1))))
      (.neg (.conj (pVarOf p x m T t q) (qVarOf p x m T t (q + 1)))))
  .conj c0 cStep

private def actAtMostOneFormula (p : Program) (x : Word) (m T t : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  fAndList ((List.range 6).map fun a =>
    fAndList ((List.range a).map fun b =>
      .neg (.conj (actVarOf p x m T t b) (actVarOf p x m T t a))))

private def stepTransFormula (p : Program) (x : Word) (m T t : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let Q := bmTabQ p
  fAndList ((List.range Q).map fun q =>
    fAndList ((List.range 3).map fun s =>
      let qo := classifyTrans p q (bmSymOfIdx s)
      fImp (.conj (qVarOf p x m T t q) (hsymVarOf p x m T t s))
        (.conj (qVarOf p x m T (t + 1) qo.1) (actVarOf p x m T t qo.2))))

private def stepTapeFormula (p : Program) (x : Word) (m T t : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let W := bmTabW x.length m T
  let stayOrWrite := fOrList [actVarOf p x m T t 0, actVarOf p x m T t 3,
    actVarOf p x m T t 4, actVarOf p x m T t 5]
  let mvL := actVarOf p x m T t 1
  let mvR := actVarOf p x m T t 2
  let writeSome := fDisj (actVarOf p x m T t 4) (actVarOf p x m T t 5)
  let writeKeep := fOrList [actVarOf p x m T t 0, actVarOf p x m T t 1, actVarOf p x m T t 2]
  let act5 := actVarOf p x m T t 5
  let hNext := fAndList ((List.range W).map fun i =>
    let terms := [.conj (hVarOf p x m T t i) stayOrWrite] ++
      (if i + 1 < W then [.conj (hVarOf p x m T t (i + 1)) mvL] else []) ++
      (if 0 < i then [.conj (hVarOf p x m T t (i - 1)) mvR] else [])
    formulaIff (hVarOf p x m T (t + 1) i) (fOrList terms))
  let isNext := fAndList ((List.range W).map fun i =>
    formulaIff (isVarOf p x m T (t + 1) i)
      (fDisj (.conj (hVarOf p x m T t i) writeSome)
        (.conj (fDisj (.neg (hVarOf p x m T t i)) writeKeep) (isVarOf p x m T t i))))
  let bNext := fAndList ((List.range W).map fun i =>
    formulaIff (bVarOf p x m T (t + 1) i)
      (fDisj (.conj (hVarOf p x m T t i) act5)
        (.conj (fDisj (.neg (hVarOf p x m T t i)) writeKeep) (bVarOf p x m T t i))))
  .conj hNext (.conj isNext bNext)

private def stepSliceFormula (p : Program) (x : Word) (m T t : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  .conj (.conj (headSymFormula p x m T t) (actAtMostOneFormula p x m T t))
    (.conj (.conj (stepTransFormula p x m T t) (stateAtMostOneFormula p x m T (t + 1)))
      (stepTapeFormula p x m T t))

private def acceptSliceFormula (p : Program) (x : Word) (m T : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let Q := bmTabQ p
  let accStates := fOrList ((List.range Q).map fun q =>
    if acceptsState p q then qVarOf p x m T T q else .falsum)
  .conj (headSymFormula p x m T T) (.conj (hsymVarOf p x m T T 2) accStates)

/-- Choice-free linear-size Cook–Levin tableau formula `Formula (bmTableauVarCount p x m T)`
that is satisfiable iff `∃ w : Word, w.length = m ∧ BinaryMachine.evaluate p (x ++ w) T = some true`,
with free witness bits placed directly at variables `0 .. m - 1`. -/
def bmTableauFormula (p : Program) (x : Word) (m T : Nat) :
    Formula (bmTableauVarCount p x m T) :=
  let steps := fAndList ((List.range T).map fun t => stepSliceFormula p x m T t)
  .conj (.conj (initSliceFormula p x m T) steps) (acceptSliceFormula p x m T)

private theorem qVarOf_lt (p : Program) (x : Word) (m T t q : Nat)
    (ht : t ≤ T) (hq : q < bmTabQ p) :
    sliceBase m (bmTabFrame p x.length m T) t + q < bmTableauVarCount p x m T := by
  have hm : t * bmTabFrame p x.length m T + bmTabFrame p x.length m T ≤
      (T + 1) * bmTabFrame p x.length m T := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right (bmTabFrame p x.length m T) (Nat.succ_le_succ ht)
  have hF : q < bmTabFrame p x.length m T := by dsimp only [bmTabFrame]; omega
  dsimp only [sliceBase, bmTableauVarCount]; omega

private theorem pVarOf_lt (p : Program) (x : Word) (m T t q : Nat)
    (ht : t ≤ T) (hq : q < bmTabQ p) :
    sliceBase m (bmTabFrame p x.length m T) t + bmTabQ p + q < bmTableauVarCount p x m T := by
  have hm : t * bmTabFrame p x.length m T + bmTabFrame p x.length m T ≤
      (T + 1) * bmTabFrame p x.length m T := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right (bmTabFrame p x.length m T) (Nat.succ_le_succ ht)
  have hF : bmTabQ p + q < bmTabFrame p x.length m T := by dsimp only [bmTabFrame]; omega
  dsimp only [sliceBase, bmTableauVarCount]; omega

private theorem hVarOf_lt (p : Program) (x : Word) (m T t i : Nat)
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + i < bmTableauVarCount p x m T := by
  have hm : t * bmTabFrame p x.length m T + bmTabFrame p x.length m T ≤
      (T + 1) * bmTabFrame p x.length m T := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right (bmTabFrame p x.length m T) (Nat.succ_le_succ ht)
  have hF : 2 * bmTabQ p + i < bmTabFrame p x.length m T := by dsimp only [bmTabFrame]; omega
  dsimp only [sliceBase, bmTableauVarCount]; omega

private theorem isVarOf_lt (p : Program) (x : Word) (m T t i : Nat)
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + bmTabW x.length m T + i <
      bmTableauVarCount p x m T := by
  have hm : t * bmTabFrame p x.length m T + bmTabFrame p x.length m T ≤
      (T + 1) * bmTabFrame p x.length m T := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right (bmTabFrame p x.length m T) (Nat.succ_le_succ ht)
  have hF : 2 * bmTabQ p + bmTabW x.length m T + i < bmTabFrame p x.length m T := by
    dsimp only [bmTabFrame]; omega
  dsimp only [sliceBase, bmTableauVarCount]; omega

private theorem bVarOf_lt (p : Program) (x : Word) (m T t i : Nat)
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + 2 * bmTabW x.length m T + i <
      bmTableauVarCount p x m T := by
  have hm : t * bmTabFrame p x.length m T + bmTabFrame p x.length m T ≤
      (T + 1) * bmTabFrame p x.length m T := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right (bmTabFrame p x.length m T) (Nat.succ_le_succ ht)
  have hF : 2 * bmTabQ p + 2 * bmTabW x.length m T + i < bmTabFrame p x.length m T := by
    dsimp only [bmTabFrame]; omega
  dsimp only [sliceBase, bmTableauVarCount]; omega

private theorem hsymVarOf_lt (p : Program) (x : Word) (m T t s : Nat)
    (ht : t ≤ T) (hs : s < 3) :
    sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + 3 * bmTabW x.length m T + s <
      bmTableauVarCount p x m T := by
  have hm : t * bmTabFrame p x.length m T + bmTabFrame p x.length m T ≤
      (T + 1) * bmTabFrame p x.length m T := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right (bmTabFrame p x.length m T) (Nat.succ_le_succ ht)
  have hF : 2 * bmTabQ p + 3 * bmTabW x.length m T + s < bmTabFrame p x.length m T := by
    dsimp only [bmTabFrame]; omega
  dsimp only [sliceBase, bmTableauVarCount]; omega

private theorem actVarOf_lt (p : Program) (x : Word) (m T t op : Nat)
    (ht : t ≤ T) (hop : op < 6) :
    sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + 3 * bmTabW x.length m T + 3 + op <
      bmTableauVarCount p x m T := by
  have hm : t * bmTabFrame p x.length m T + bmTabFrame p x.length m T ≤
      (T + 1) * bmTabFrame p x.length m T := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right (bmTabFrame p x.length m T) (Nat.succ_le_succ ht)
  have hF : 2 * bmTabQ p + 3 * bmTabW x.length m T + 3 + op < bmTabFrame p x.length m T := by
    dsimp only [bmTabFrame]; omega
  dsimp only [sliceBase, bmTableauVarCount]; omega

private theorem witVar_lt (p : Program) (x : Word) (m T j : Nat) (hj : j < m) :
    j < bmTableauVarCount p x m T := by
  dsimp only [bmTableauVarCount]; omega

private theorem symCondFormula_eval {p : Program} {x : Word} {m T t i s : Nat}
    (σ : Assignment (bmTableauVarCount p x m T))
    (sym : Symbol)
    (his : (isVarOf p x m T t i).eval σ = sym.isSome)
    (hbit : (bVarOf p x m T t i).eval σ = sym.getD false) :
    (symCondFormula p x m T t i s).eval σ = decide (sym = bmSymOfIdx s) := by
  cases sym with
  | none =>
      simp only [Option.isSome_none, Option.getD_none] at his hbit
      rcases s with _ | _ | _ <;> simp [symCondFormula, bmSymOfIdx, Formula.eval, his, hbit]
  | some b =>
      simp only [Option.isSome_some, Option.getD_some] at his hbit
      rcases s with _ | _ | _ <;> cases b <;>
        simp [symCondFormula, bmSymOfIdx, Formula.eval, his, hbit]

private theorem stateAtMostOne_unique {p : Program} {x : Word} {m T t : Nat}
    {σ : Assignment (bmTableauVarCount p x m T)}
    (hsat : (stateAtMostOneFormula p x m T t).eval σ = true)
    {q₀ : Nat} (hq₀ : q₀ < bmTabQ p)
    (htrue : (qVarOf p x m T t q₀).eval σ = true) :
    ∀ q < bmTabQ p, (qVarOf p x m T t q).eval σ = decide (q = q₀) := by
  dsimp only [stateAtMostOneFormula] at hsat
  simp only [Formula.eval, eval_formulaIff, eval_fAndList, List.all_eq_true, List.mem_map,
    List.mem_range, Bool.and_eq_true, eval_fDisj, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hsat
  rcases hsat with ⟨hc0, hstep⟩
  have hp_of_ge : ∀ q, q₀ ≤ q → q < bmTabQ p → (pVarOf p x m T t q).eval σ = true := by
    intro q hle hq
    induction q with
    | zero =>
        obtain rfl : q₀ = 0 := by omega
        exact (beq_iff_eq.mp hc0).trans htrue
    | succ q ih =>
        by_cases heq : q₀ = q + 1
        · subst heq
          have hqstep := (hstep q (by dsimp only [bmTabQ] at hq; omega)).1
          rw [beq_iff_eq.mp hqstep, htrue, Bool.or_true]
        · have hqstep := (hstep q (by dsimp only [bmTabQ] at hq; omega)).1
          rw [beq_iff_eq.mp hqstep, ih (by omega) (by omega), Bool.true_or]
  have hp_of_lt : ∀ q < q₀, (pVarOf p x m T t q).eval σ = false := by
    intro q hlt
    by_contra htrue_p
    have hp_t : (pVarOf p x m T t q).eval σ = true := Bool.eq_true_of_ne_false htrue_p
    have hp_pred : (pVarOf p x m T t (q₀ - 1)).eval σ = true := by
      have rec_up : ∀ k, q ≤ k → k < q₀ → (pVarOf p x m T t k).eval σ = true := by
        intro k hqk hkq₀
        induction k with
        | zero =>
            obtain rfl : q = 0 := by omega
            exact hp_t
        | succ k ih =>
            by_cases heq : q = k + 1
            · subst heq; exact hp_t
            · have hkstep := (hstep k (by dsimp only [bmTabQ] at hq₀; omega)).1
              rw [beq_iff_eq.mp hkstep, ih (by omega) (by omega), Bool.true_or]
      exact rec_up (q₀ - 1) (by omega) (by omega)
    have hcon := (hstep (q₀ - 1) (by dsimp only [bmTabQ] at hq₀; omega)).2
    rw [show q₀ - 1 + 1 = q₀ by omega, hp_pred, htrue] at hcon
    exact Bool.noConfusion hcon
  intro q hq
  by_cases heq : q = q₀
  · subst heq; simp [htrue]
  · simp only [decide_eq_false heq]
    by_cases hlt : q < q₀
    · cases q with
      | zero =>
          have hp0 := hp_of_lt 0 hlt
          rwa [beq_iff_eq.mp hc0] at hp0
      | succ qp =>
          have hqstep := (hstep qp (by dsimp only [bmTabQ] at hq; omega)).1
          have hpp1 := hp_of_lt (qp + 1) hlt
          rw [beq_iff_eq.mp hqstep, Bool.or_eq_false_iff] at hpp1
          exact hpp1.2
    · have hge : q₀ < q := by omega
      have hqpred := hp_of_ge (q - 1) (by omega) (by omega)
      have hcon := (hstep (q - 1) (by dsimp only [bmTabQ] at hq; omega)).2
      rw [show q - 1 + 1 = q by omega, hqpred] at hcon
      cases hqv : (qVarOf p x m T t q).eval σ with
      | false => rfl
      | true => rw [hqv] at hcon; exact Bool.noConfusion hcon

private theorem actAtMostOne_unique {p : Program} {x : Word} {m T t : Nat}
    {σ : Assignment (bmTableauVarCount p x m T)}
    (hsat : (actAtMostOneFormula p x m T t).eval σ = true)
    {op₀ : Nat} (hop₀ : op₀ < 6)
    (htrue : (actVarOf p x m T t op₀).eval σ = true) :
    ∀ op < 6, (actVarOf p x m T t op).eval σ = decide (op = op₀) := by
  dsimp only [actAtMostOneFormula] at hsat
  simp only [eval_fAndList, List.all_eq_true, List.mem_map, List.mem_range, Formula.eval,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hsat
  intro op hop
  by_cases heq : op = op₀
  · subst heq; simp [htrue]
  · simp only [decide_eq_false heq]
    by_cases hlt : op < op₀
    · have hcon := hsat op₀ hop₀ op hlt
      rw [htrue, Bool.and_true, Bool.not_eq_true'] at hcon
      exact hcon
    · have hcon := hsat op hop op₀ (by omega)
      rw [htrue, Bool.true_and, Bool.not_eq_true'] at hcon
      exact hcon

private theorem headSymFormula_eval {p : Program} {x : Word} {m T t : Nat}
    {σ : Assignment (bmTableauVarCount p x m T)}
    (hsat : (headSymFormula p x m T t).eval σ = true)
    {pos : Nat} (hpos : pos < bmTabW x.length m T) (cells : List Symbol)
    (hh : ∀ i < bmTabW x.length m T, (hVarOf p x m T t i).eval σ = decide (i = pos))
    (his : ∀ i < bmTabW x.length m T,
      (isVarOf p x m T t i).eval σ = ((cells[i]?).getD none).isSome)
    (hb : ∀ i < bmTabW x.length m T,
      (bVarOf p x m T t i).eval σ = ((cells[i]?).getD none).getD false) :
    ∀ s < 3, (hsymVarOf p x m T t s).eval σ = decide ((cells[pos]?).getD none = bmSymOfIdx s) := by
  dsimp only [headSymFormula] at hsat
  simp only [eval_fAndList, List.all_eq_true, List.mem_map, List.mem_range, eval_formulaIff,
    eval_fOrList, beq_iff_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hsat
  intro s hs
  rw [hsat s hs]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, hcond⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    rw [List.mem_range] at hi
    simp only [Formula.eval, Bool.and_eq_true] at hcond
    rw [hh i hi, decide_eq_true_eq] at hcond
    obtain ⟨hc1, hc2⟩ := hcond
    subst hc1
    rw [symCondFormula_eval σ ((cells[i]?).getD none) (his i hi) (hb i hi),
      decide_eq_true_eq] at hc2
    exact decide_eq_true hc2
  · intro heq
    refine ⟨_, List.mem_map.mpr ⟨pos, List.mem_range.mpr hpos, rfl⟩, ?_⟩
    simp only [Formula.eval, Bool.and_eq_true, hh pos hpos, decide_true, true_and,
      symCondFormula_eval σ ((cells[pos]?).getD none) (his pos hpos) (hb pos hpos),
      decide_eq_true_eq]
    exact decide_eq_true_eq.mp heq

private def tableauVal (p : Program) (x w : Word) (m T idx : Nat) : Bool :=
  if idx < m then w.getD idx false
  else
    let F := bmTabFrame p x.length m T
    let Q := bmTabQ p
    let W := bmTabW x.length m T
    let t := (idx - m) / F
    let off := (idx - m) % F
    let st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
    let sym := (st.2.2[st.2.1]?).getD none
    let qo := classifyTrans p st.1 sym
    if off < Q then decide (off = st.1)
    else if off < 2 * Q then decide (off - Q ≥ st.1)
    else if off < 2 * Q + W then decide (off - 2 * Q = st.2.1)
    else if off < 2 * Q + 2 * W then ((st.2.2[off - (2 * Q + W)]?).getD none).isSome
    else if off < 2 * Q + 3 * W then ((st.2.2[off - (2 * Q + 2 * W)]?).getD none).getD false
    else if off < 2 * Q + 3 * W + 3 then decide (sym = bmSymOfIdx (off - (2 * Q + 3 * W)))
    else decide (qo.2 = off - (2 * Q + 3 * W + 3))

private def tableauAssign (p : Program) (x w : Word) (m T : Nat) :
    Assignment (bmTableauVarCount p x m T) := fun v => tableauVal p x w m T v.val

private theorem div_mod_sliceBase (idx m F t off : Nat) (hidx : idx = sliceBase m F t + off)
    (hoff : off < F) :
    ¬ idx < m ∧ (idx - m) / F = t ∧ (idx - m) % F = off := by
  have hF : 0 < F := by omega
  have hm : ¬ idx < m := by dsimp only [sliceBase] at hidx; omega
  have heq : idx - m = off + F * t := by
    dsimp only [sliceBase] at hidx; rw [Nat.mul_comm t F] at hidx; omega
  refine ⟨hm, ?_, ?_⟩
  · rw [heq, Nat.add_mul_div_left _ _ hF, Nat.div_eq_of_lt hoff, Nat.zero_add]
  · rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]

private theorem tableauAssign_q (p : Program) (x w : Word) (m T t q : Nat)
    (ht : t ≤ T) (hq : q < bmTabQ p) :
    (qVarOf p x m T t q).eval (tableauAssign p x w m T) =
      decide (q = ((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).1) := by
  have hlt := qVarOf_lt p x m T t q ht hq
  rw [qVarOf, eval_tabVar _ hlt]; dsimp only [tableauAssign, tableauVal]
  obtain ⟨hge, hdiv, hmod⟩ := div_mod_sliceBase (sliceBase m (bmTabFrame p x.length m T) t + q)
    m (bmTabFrame p x.length m T) t q rfl (by dsimp only [bmTabFrame]; omega)
  simp only [hge, ↓reduceIte, hdiv, hmod, hq]

private theorem tableauAssign_p (p : Program) (x w : Word) (m T t q : Nat)
    (ht : t ≤ T) (hq : q < bmTabQ p) :
    (pVarOf p x m T t q).eval (tableauAssign p x w m T) =
      decide (q ≥ ((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).1) := by
  have hlt := pVarOf_lt p x m T t q ht hq
  rw [pVarOf, eval_tabVar _ hlt]; dsimp only [tableauAssign, tableauVal]
  let off := bmTabQ p + q
  obtain ⟨hge, hdiv, hmod⟩ := div_mod_sliceBase
    (sliceBase m (bmTabFrame p x.length m T) t + bmTabQ p + q)
    m (bmTabFrame p x.length m T) t off
    (Nat.add_assoc _ _ _) (by dsimp only [off, bmTabFrame]; omega)
  have hnot : ¬ (off < bmTabQ p) := by dsimp only [off]; omega
  have hlt2 : off < 2 * bmTabQ p := by dsimp only [off]; omega
  simp only [hge, ↓reduceIte, hdiv, hmod, hnot, hlt2, show off - bmTabQ p = q by dsimp only [off]; omega]

private theorem tableauAssign_h (p : Program) (x w : Word) (m T t i : Nat)
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    (hVarOf p x m T t i).eval (tableauAssign p x w m T) =
      decide (i = ((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).2.1) := by
  have hlt := hVarOf_lt p x m T t i ht hi
  rw [hVarOf, eval_tabVar _ hlt]; dsimp only [tableauAssign, tableauVal]
  let off := 2 * bmTabQ p + i
  obtain ⟨hge, hdiv, hmod⟩ := div_mod_sliceBase
    (sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + i)
    m (bmTabFrame p x.length m T) t off
    (Nat.add_assoc _ _ _) (by dsimp only [off, bmTabFrame]; omega)
  have hn1 : ¬ (off < bmTabQ p) := by dsimp only [off]; omega
  have hn2 : ¬ (off < 2 * bmTabQ p) := by dsimp only [off]; omega
  have hlt3 : off < 2 * bmTabQ p + bmTabW x.length m T := by dsimp only [off]; omega
  simp only [hge, ↓reduceIte, hdiv, hmod, hn1, hn2, hlt3,
    show off - 2 * bmTabQ p = i by dsimp only [off]; omega]

private theorem tableauAssign_is (p : Program) (x w : Word) (m T t i : Nat)
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    (isVarOf p x m T t i).eval (tableauAssign p x w m T) =
      ((((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).2.2[i]?).getD none).isSome := by
  have hlt := isVarOf_lt p x m T t i ht hi
  rw [isVarOf, eval_tabVar _ hlt]; dsimp only [tableauAssign, tableauVal]
  let off := 2 * bmTabQ p + bmTabW x.length m T + i
  obtain ⟨hge, hdiv, hmod⟩ := div_mod_sliceBase
    (sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + bmTabW x.length m T + i)
    m (bmTabFrame p x.length m T) t off
    (by dsimp only [off]; omega) (by dsimp only [off, bmTabFrame]; omega)
  have hn1 : ¬ (off < bmTabQ p) := by dsimp only [off]; omega
  have hn2 : ¬ (off < 2 * bmTabQ p) := by dsimp only [off]; omega
  have hn3 : ¬ (off < 2 * bmTabQ p + bmTabW x.length m T) := by dsimp only [off]; omega
  have hlt4 : off < 2 * bmTabQ p + 2 * bmTabW x.length m T := by dsimp only [off]; omega
  simp only [hge, ↓reduceIte, hdiv, hmod, hn1, hn2, hn3, hlt4,
    show off - (2 * bmTabQ p + bmTabW x.length m T) = i by dsimp only [off]; omega]

private theorem tableauAssign_b (p : Program) (x w : Word) (m T t i : Nat)
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    (bVarOf p x m T t i).eval (tableauAssign p x w m T) =
      ((((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).2.2[i]?).getD none).getD false := by
  have hlt := bVarOf_lt p x m T t i ht hi
  rw [bVarOf, eval_tabVar _ hlt]; dsimp only [tableauAssign, tableauVal]
  let off := 2 * bmTabQ p + 2 * bmTabW x.length m T + i
  obtain ⟨hge, hdiv, hmod⟩ := div_mod_sliceBase
    (sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + 2 * bmTabW x.length m T + i)
    m (bmTabFrame p x.length m T) t off
    (by dsimp only [off]; omega) (by dsimp only [off, bmTabFrame]; omega)
  have hn1 : ¬ (off < bmTabQ p) := by dsimp only [off]; omega
  have hn2 : ¬ (off < 2 * bmTabQ p) := by dsimp only [off]; omega
  have hn3 : ¬ (off < 2 * bmTabQ p + bmTabW x.length m T) := by dsimp only [off]; omega
  have hn4 : ¬ (off < 2 * bmTabQ p + 2 * bmTabW x.length m T) := by dsimp only [off]; omega
  have hlt5 : off < 2 * bmTabQ p + 3 * bmTabW x.length m T := by dsimp only [off]; omega
  simp only [hge, ↓reduceIte, hdiv, hmod, hn1, hn2, hn3, hn4, hlt5,
    show off - (2 * bmTabQ p + 2 * bmTabW x.length m T) = i by dsimp only [off]; omega]

private theorem tableauAssign_hsym (p : Program) (x w : Word) (m T t s : Nat)
    (ht : t ≤ T) (hs : s < 3) :
    (hsymVarOf p x m T t s).eval (tableauAssign p x w m T) =
      decide (let st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
        (st.2.2[st.2.1]?).getD none = bmSymOfIdx s) := by
  have hlt := hsymVarOf_lt p x m T t s ht hs
  rw [hsymVarOf, eval_tabVar _ hlt]; dsimp only [tableauAssign, tableauVal]
  let off := 2 * bmTabQ p + 3 * bmTabW x.length m T + s
  obtain ⟨hge, hdiv, hmod⟩ := div_mod_sliceBase
    (sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + 3 * bmTabW x.length m T + s)
    m (bmTabFrame p x.length m T) t off
    (by dsimp only [off]; omega) (by dsimp only [off, bmTabFrame]; omega)
  have hn1 : ¬ (off < bmTabQ p) := by dsimp only [off]; omega
  have hn2 : ¬ (off < 2 * bmTabQ p) := by dsimp only [off]; omega
  have hn3 : ¬ (off < 2 * bmTabQ p + bmTabW x.length m T) := by dsimp only [off]; omega
  have hn4 : ¬ (off < 2 * bmTabQ p + 2 * bmTabW x.length m T) := by dsimp only [off]; omega
  have hn5 : ¬ (off < 2 * bmTabQ p + 3 * bmTabW x.length m T) := by dsimp only [off]; omega
  have hlt6 : off < 2 * bmTabQ p + 3 * bmTabW x.length m T + 3 := by dsimp only [off]; omega
  simp only [hge, ↓reduceIte, hdiv, hmod, hn1, hn2, hn3, hn4, hn5, hlt6,
    show off - (2 * bmTabQ p + 3 * bmTabW x.length m T) = s by dsimp only [off]; omega]

private theorem tableauAssign_act (p : Program) (x w : Word) (m T t op : Nat)
    (ht : t ≤ T) (hop : op < 6) :
    (actVarOf p x m T t op).eval (tableauAssign p x w m T) =
      decide (let st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
        (classifyTrans p st.1 ((st.2.2[st.2.1]?).getD none)).2 = op) := by
  have hlt := actVarOf_lt p x m T t op ht hop
  rw [actVarOf, eval_tabVar _ hlt]; dsimp only [tableauAssign, tableauVal]
  let off := 2 * bmTabQ p + 3 * bmTabW x.length m T + 3 + op
  obtain ⟨hge, hdiv, hmod⟩ := div_mod_sliceBase
    (sliceBase m (bmTabFrame p x.length m T) t + 2 * bmTabQ p + 3 * bmTabW x.length m T + 3 + op)
    m (bmTabFrame p x.length m T) t off
    (by dsimp only [off]; omega) (by dsimp only [off, bmTabFrame]; omega)
  have hn1 : ¬ (off < bmTabQ p) := by dsimp only [off]; omega
  have hn2 : ¬ (off < 2 * bmTabQ p) := by dsimp only [off]; omega
  have hn3 : ¬ (off < 2 * bmTabQ p + bmTabW x.length m T) := by dsimp only [off]; omega
  have hn4 : ¬ (off < 2 * bmTabQ p + 2 * bmTabW x.length m T) := by dsimp only [off]; omega
  have hn5 : ¬ (off < 2 * bmTabQ p + 3 * bmTabW x.length m T) := by dsimp only [off]; omega
  have hn6 : ¬ (off < 2 * bmTabQ p + 3 * bmTabW x.length m T + 3) := by dsimp only [off]; omega
  simp only [hge, ↓reduceIte, hdiv, hmod, hn1, hn2, hn3, hn4, hn5, hn6,
    show off - (2 * bmTabQ p + 3 * bmTabW x.length m T + 3) = op by dsimp only [off]; omega]

private theorem initWindowCells_getElemD (x w : Word) (T i : Nat) :
    (GetElem?.getElem? (initWindowCells (x ++ w) T) i).getD none =
      if i < T then none
      else if i < T + x.length then some (x[i - T]?.getD false)
      else if i < T + x.length + w.length then some (w[i - (T + x.length)]?.getD false)
      else none := by
  let a := List.replicate T (none : Symbol)
  let b := (x ++ w).map some
  let c := List.replicate (T + 2) (none : Symbol)
  dsimp only [initWindowCells]
  by_cases hi1 : i < T
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp [hi1]),
      List.getElem?_eq_getElem (by simp [hi1]), List.getElem_replicate]
    simp [hi1]
  · by_cases hi2 : i < T + x.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, hi1, ↓reduceIte, hi2, List.map_append,
        List.getElem?_append_left (by simp; omega : i - T < (x.map some).length),
        List.getElem?_map]
      rw [List.getElem?_eq_getElem (by omega : i - T < x.length), Option.map_some, Option.getD_some]
      simp
    · by_cases hi3 : i < T + x.length + w.length
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        simp only [List.length_replicate, hi1, ↓reduceIte, hi2, hi3, List.map_append,
          List.getElem?_append_right (by simp; omega : (x.map some).length ≤ i - T),
          List.length_map, List.getElem?_map, show i - T - x.length = i - (T + x.length) by omega]
        rw [List.getElem?_eq_getElem (by omega : i - (T + x.length) < w.length),
          Option.map_some, Option.getD_some]
        simp
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_replicate, List.length_map, hi1, ↓reduceIte, hi2, hi3]
        change (c[i - (T + (x.length + w.length))]?).getD none = none
        rcases hc : c[i - (T + (x.length + w.length))]? with _ | s
        · rfl
        · obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hc)).2; rfl

private theorem classifyTrans_bounds (p : Program) (q : Nat) (sym : Symbol) (hq : q < bmTabQ p) :
    (classifyTrans p q sym).1 < bmTabQ p ∧ (classifyTrans p q sym).2 < 6 := by
  dsimp only [classifyTrans]
  cases BinaryMachine.lookup p q sym with
  | none => exact ⟨hq, Nat.zero_lt_succ 5⟩
  | some ins =>
      dsimp only
      by_cases hc : (decide (ins.1 < p.length) && validActionOp ins.2) = true
      · simp only [hc, ↓reduceIte]
        have h1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
        have h2 := (Bool.and_eq_true_iff.mp hc).2
        have h6 : ins.2 < 6 := by
          match ins.2, h2 with
          | 1, _ => exact by decide
          | 2, _ => exact by decide
          | 3, _ => exact by decide
          | 4, _ => exact by decide
          | 5, _ => exact by decide
        exact ⟨by dsimp only [bmTabQ]; omega, h6⟩
      · have hcf : (decide (ins.1 < p.length) && validActionOp ins.2) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ⟨hq, Nat.zero_lt_succ 5⟩

/-- Every valid execution witness `w` (`w.length = m`) induces a satisfying assignment
`tableauAssign p x w m T` for `bmTableauFormula p x m T` (`[propext, Quot.sound]`). -/
theorem bmTableauFormula_complete (p : Program) (x w : Word) (m T : Nat) (hw : w.length = m)
    (hev : BinaryMachine.evaluate p (x ++ w) T = some true) :
    (bmTableauFormula p x m T).eval (tableauAssign p x w m T) = true := by
  let σ := tableauAssign p x w m T
  rw [evaluate_eq_some_true_iff_windowStep] at hev
  dsimp only at hev
  obtain ⟨hacc_T, hsym_T⟩ := hev
  dsimp only [bmTableauFormula, Formula.eval]
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- initSliceFormula
    simp only [initSliceFormula, Formula.eval, Bool.and_eq_true, eval_fAndList,
      List.all_eq_true, List.mem_map, List.mem_range, eval_formulaIff, eval_boolLit,
      beq_iff_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨⟨fun q hq => ?_, fun i hi => ?_⟩, ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · exact tableauAssign_q p x w m T 0 q (Nat.zero_le T) hq
    · exact tableauAssign_h p x w m T 0 i (Nat.zero_le T) hi
    · rw [tableauAssign_is p x w m T 0 i (Nat.zero_le T) hi, Function.iterate_zero_apply]
      dsimp only; rw [initWindowCells_getElemD, hw]
      by_cases h1 : i < T
      · simp [h1, show ¬ (T ≤ i ∧ i < T + x.length + m) by omega]
      · by_cases h2 : i < T + x.length
        · simp [h1, h2, show T ≤ i ∧ i < T + x.length + m by omega]
        · by_cases h3 : i < T + x.length + m
          · simp [h1, h2, h3, show T ≤ i ∧ i < T + x.length + m by omega]
          · simp [h1, h2, h3]
    · rw [tableauAssign_b p x w m T 0 i (Nat.zero_le T) hi, Function.iterate_zero_apply]
      dsimp only; rw [initWindowCells_getElemD, hw]
      by_cases h1 : i < T
      · simp [initBitFormula, h1]
      · by_cases h2 : i < T + x.length
        · simp [initBitFormula, h1, h2]
        · by_cases h3 : i < T + x.length + m
          · simp only [initBitFormula, h1, ↓reduceIte, h2, h3, Option.getD_some]
            have hlt_w : i - (T + x.length) < bmTableauVarCount p x m T :=
              witVar_lt p x m T _ (by omega)
            rw [eval_tabVar _ hlt_w]
            dsimp only [σ, tableauAssign, tableauVal]
            simp [show i - (T + x.length) < m by omega]
          · simp [initBitFormula, h1, h2, h3]
  · -- steps: t < T
    rw [eval_fAndList, List.all_eq_true]
    intro _ hf
    obtain ⟨t, ht_lt, rfl⟩ := List.mem_map.mp hf
    have ht_T : t < T := List.mem_range.mp ht_lt
    obtain ⟨hq_t, hlo_t, hhi_t, hclen_t, _⟩ := windowStep_iterate_spec p (x ++ w) T t (by omega)
    set st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
    set st1 := (windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T))
    have hst1_eq : st1 = windowStep p st := Function.iterate_succ_apply' _ _ _
    have hW_len : st.2.2.length = bmTabW x.length m T := by
      rw [hclen_t, List.length_append, hw]; dsimp only [bmTabW]; omega
    simp only [stepSliceFormula, Formula.eval, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · -- headSymFormula t
      simp only [headSymFormula, eval_fAndList, List.all_eq_true, List.mem_map, List.mem_range,
        eval_formulaIff, eval_fOrList, beq_iff_eq, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      intro s hs
      rw [tableauAssign_hsym p x w m T t s (by omega) hs]
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true]
      constructor
      · intro heq
        have hpos_W : st.2.1 < bmTabW x.length m T := by dsimp only [bmTabW]; omega
        refine ⟨_, List.mem_map.mpr ⟨st.2.1, List.mem_range.mpr hpos_W, rfl⟩, ?_⟩
        rw [eval_conj, tableauAssign_h p x w m T t st.2.1 (by omega) hpos_W,
          symCondFormula_eval σ ((st.2.2[st.2.1]?).getD none)
          (tableauAssign_is p x w m T t st.2.1 (by omega) hpos_W)
          (tableauAssign_b p x w m T t st.2.1 (by omega) hpos_W), Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨rfl, decide_eq_true_eq.mp heq⟩
      · rintro ⟨_, hf', hc⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf'
        rw [List.mem_range] at hi
        rw [eval_conj, tableauAssign_h p x w m T t i (by omega) hi, Bool.and_eq_true,
          decide_eq_true_eq] at hc
        obtain ⟨hi_eq, hc2⟩ := hc
        rw [symCondFormula_eval σ ((st.2.2[i]?).getD none)
          (tableauAssign_is p x w m T t i (by omega) hi)
          (tableauAssign_b p x w m T t i (by omega) hi), decide_eq_true_eq] at hc2
        rw [hi_eq] at hc2
        exact decide_eq_true hc2
    · -- actAtMostOneFormula t
      simp only [actAtMostOneFormula, eval_fAndList, List.all_eq_true, List.mem_map,
        List.mem_range, Formula.eval, Bool.not_eq_true', Bool.and_eq_false_iff,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro a ha b hb
      rw [tableauAssign_act p x w m T t b (by omega) (by omega),
        tableauAssign_act p x w m T t a (by omega) (by omega)]
      by_cases hcb : (classifyTrans p st.1 ((st.2.2[st.2.1]?).getD none)).2 = b
      · right; dsimp only [st] at hcb; exact decide_eq_false (by omega)
      · left; dsimp only [st] at hcb; exact decide_eq_false hcb
    · -- stepTransFormula t
      simp only [stepTransFormula, eval_fAndList, List.all_eq_true, List.mem_map,
        List.mem_range, eval_fImp, Formula.eval, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, Bool.and_eq_true, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      intro q hq s hs
      rw [tableauAssign_q p x w m T t q (by omega) hq,
        tableauAssign_hsym p x w m T t s (by omega) hs]
      by_cases hqs : q = st.1 ∧ (st.2.2[st.2.1]?).getD none = bmSymOfIdx s
      · right; obtain ⟨rfl, heq⟩ := hqs
        have hqo := classifyTrans_bounds p st.1 (bmSymOfIdx s) hq_t
        rw [tableauAssign_q p x w m T (t + 1) _ (by omega) hqo.1,
          tableauAssign_act p x w m T t _ (by omega) hqo.2]
        have hs_st : (windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T)) =
            windowStep p st := Function.iterate_succ_apply' _ _ _
        dsimp only [st] at heq
        refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
        · rw [hs_st]
          change (classifyTrans p st.1 (bmSymOfIdx s)).1 =
            (classifyTrans p st.1 ((st.2.2[st.2.1]?).getD none)).1
          dsimp only [st]; rw [heq]
        · change (classifyTrans p st.1 ((st.2.2[st.2.1]?).getD none)).2 =
            (classifyTrans p st.1 (bmSymOfIdx s)).2
          dsimp only [st]; rw [heq]
      · left; by_cases hq' : q = st.1
        · right; dsimp only [st] at hqs hq'; exact decide_eq_false fun h => hqs ⟨hq', h⟩
        · left; dsimp only [st] at hq'; exact decide_eq_false hq'
    · -- stateAtMostOneFormula (t + 1)
      obtain ⟨hq1, _, _, _, _⟩ := windowStep_iterate_spec p (x ++ w) T (t + 1) (by omega)
      simp only [stateAtMostOneFormula, Formula.eval, Bool.and_eq_true, eval_formulaIff,
        eval_fAndList, List.all_eq_true, List.mem_map, List.mem_range, eval_fDisj,
        beq_iff_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨?_, fun q hq => ⟨?_, ?_⟩⟩
      · rw [tableauAssign_p p x w m T (t + 1) 0 (by omega) (Nat.zero_lt_succ _),
          tableauAssign_q p x w m T (t + 1) 0 (by omega) (Nat.zero_lt_succ _)]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Nat.le_zero]; exact ⟨Eq.symm, Eq.symm⟩
      · rw [tableauAssign_p p x w m T (t + 1) (q + 1) (by omega) (by dsimp only [bmTabQ]; omega),
          tableauAssign_p p x w m T (t + 1) q (by omega) (by dsimp only [bmTabQ]; omega),
          tableauAssign_q p x w m T (t + 1) (q + 1) (by omega) (by dsimp only [bmTabQ]; omega)]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      · rw [tableauAssign_p p x w m T (t + 1) q (by omega) (by dsimp only [bmTabQ]; omega),
          tableauAssign_q p x w m T (t + 1) (q + 1) (by omega) (by dsimp only [bmTabQ]; omega)]
        rw [Bool.not_eq_true', Bool.and_eq_false_iff]
        by_cases hc : st1.1 ≤ q
        · right; exact decide_eq_false (by dsimp only [st1] at hc; omega)
        · left; exact decide_eq_false (by dsimp only [st1] at hc; exact hc)
    · -- stepTapeFormula t
      let op := (classifyTrans p st.1 ((st.2.2[st.2.1]?).getD none)).2
      have hop_lt : op < 6 := (classifyTrans_bounds p st.1 _ hq_t).2
      have hact (a : Nat) (ha : a < 6) : (actVarOf p x m T t a).eval σ = decide (op = a) :=
        tableauAssign_act p x w m T t a (by omega) ha
      have hsw : (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 3,
          actVarOf p x m T t 4, actVarOf p x m T t 5]).eval σ =
          decide (op = 0 ∨ op = 3 ∨ op = 4 ∨ op = 5) := by
        simp only [eval_fOrList, List.any_cons, List.any_nil, Bool.or_false,
          hact 0 (by decide), hact 3 (by decide), hact 4 (by decide), hact 5 (by decide)]
        rcases op, hop_lt with _ | _ | _ | _ | _ | _ | k <;> simp
      have hws : (fDisj (actVarOf p x m T t 4) (actVarOf p x m T t 5)).eval σ =
          decide (op = 4 ∨ op = 5) := by
        simp only [eval_fDisj, hact 4 (by decide), hact 5 (by decide)]
        rcases op, hop_lt with _ | _ | _ | _ | _ | _ | k <;> simp
      have hwk : (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 1,
          actVarOf p x m T t 2]).eval σ = decide (op = 0 ∨ op = 1 ∨ op = 2) := by
        simp only [eval_fOrList, List.any_cons, List.any_nil, Bool.or_false,
          hact 0 (by decide), hact 1 (by decide), hact 2 (by decide)]
        rcases op, hop_lt with _ | _ | _ | _ | _ | _ | k <;> simp
      have ha1 := hact 1 (by decide)
      have ha2 := hact 2 (by decide)
      have ha5 := hact 5 (by decide)
      simp only [stepTapeFormula, Formula.eval, Bool.and_eq_true, eval_fAndList,
        List.all_eq_true, List.mem_map, List.mem_range, eval_formulaIff, beq_iff_eq,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have hpos1 : 1 ≤ st.2.1 := by omega
      have hpos_W : st.2.1 + 1 < bmTabW x.length m T := by dsimp only [bmTabW]; omega
      have hws_next : ((windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T))).2 =
          applyWindowOp op st.2.1 st.2.2 := by
        rw [Function.iterate_succ_apply']; rfl
      refine ⟨fun i hi => ?_, ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
      · -- hNext
        rw [tableauAssign_h p x w m T (t + 1) i (by omega) hi, hws_next]
        rw [applyWindowOp_fst_iff op st.2.1 i (bmTabW x.length m T) st.2.2 hop_lt
          (by omega) (by omega) hi]
        have hh_i := tableauAssign_h p x w m T t i (by omega) hi
        rw [eval_fOrList, List.any_append, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false, eval_conj, hh_i, hsw]
        by_cases h1 : i + 1 < bmTabW x.length m T <;> by_cases h2 : 0 < i
        · simp only [h1, h2, ↓reduceIte, List.any_cons, List.any_nil, eval_conj,
            tableauAssign_h p x w m T t (i + 1) (by omega) h1,
            tableauAssign_h p x w m T t (i - 1) (by omega) (by omega), Bool.or_false]
          rw [ha1, ha2]
        · simp only [h1, h2, ↓reduceIte, List.any_cons, List.any_nil, eval_conj,
            tableauAssign_h p x w m T t (i + 1) (by omega) h1, Bool.or_false]
          rw [ha1]
        · simp only [h1, h2, ↓reduceIte, List.any_cons, List.any_nil, eval_conj,
            tableauAssign_h p x w m T t (i - 1) (by omega) (by omega), Bool.or_false]
          rw [ha2]
        · dsimp only [bmTabW] at h1; omega
      · -- isNext
        rw [tableauAssign_is p x w m T (t + 1) i (by omega) hi, hws_next]
        have hi_c : i < st.2.2.length := by rw [hW_len]; exact hi
        rw [applyWindowOp_isSome_eq op st.2.1 i st.2.2 hop_lt hi_c,
          eval_fDisj, eval_conj, eval_conj, hws, eval_fDisj, hwk, eval_neg,
          tableauAssign_h p x w m T t i (by omega) hi,
          tableauAssign_is p x w m T t i (by omega) hi]
      · -- bNext
        rw [tableauAssign_b p x w m T (t + 1) i (by omega) hi, hws_next]
        have hi_c : i < st.2.2.length := by rw [hW_len]; exact hi
        rw [applyWindowOp_getD_eq op st.2.1 i st.2.2 hop_lt hi_c,
          eval_fDisj, eval_conj, eval_conj, ha5, eval_fDisj, hwk, eval_neg,
          tableauAssign_h p x w m T t i (by omega) hi,
          tableauAssign_b p x w m T t i (by omega) hi]
  · -- acceptSliceFormula T
    obtain ⟨hq_T, hlo_T, hhi_T, hclen_T, _⟩ := windowStep_iterate_spec p (x ++ w) T T (Nat.le_refl T)
    set stT := (windowStep p)^[T] (0, (T, initWindowCells (x ++ w) T))
    have hpos_W : stT.2.1 < bmTabW x.length m T := by dsimp only [bmTabW]; omega
    simp only [acceptSliceFormula, Formula.eval, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_⟩
    · simp only [headSymFormula, eval_fAndList, List.all_eq_true, List.mem_map, List.mem_range,
        eval_formulaIff, eval_fOrList, beq_iff_eq, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      intro s hs
      rw [tableauAssign_hsym p x w m T T s (Nat.le_refl T) hs]
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true]
      constructor
      · intro heq
        refine ⟨_, List.mem_map.mpr ⟨stT.2.1, List.mem_range.mpr hpos_W, rfl⟩, ?_⟩
        rw [eval_conj, tableauAssign_h p x w m T T stT.2.1 (Nat.le_refl T) hpos_W,
          symCondFormula_eval σ ((stT.2.2[stT.2.1]?).getD none)
          (tableauAssign_is p x w m T T stT.2.1 (Nat.le_refl T) hpos_W)
          (tableauAssign_b p x w m T T stT.2.1 (Nat.le_refl T) hpos_W), Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨rfl, decide_eq_true_eq.mp heq⟩
      · rintro ⟨_, hf', hc⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf'
        rw [List.mem_range] at hi
        rw [eval_conj, tableauAssign_h p x w m T T i (Nat.le_refl T) hi, Bool.and_eq_true,
          decide_eq_true_eq] at hc
        obtain ⟨hi_eq, hc2⟩ := hc
        rw [symCondFormula_eval σ ((stT.2.2[i]?).getD none)
          (tableauAssign_is p x w m T T i (Nat.le_refl T) hi)
          (tableauAssign_b p x w m T T i (Nat.le_refl T) hi), decide_eq_true_eq] at hc2
        rw [hi_eq] at hc2
        exact decide_eq_true hc2
    · rw [tableauAssign_hsym p x w m T T 2 (Nat.le_refl T) (by decide)]
      exact decide_eq_true hsym_T
    · rw [eval_fOrList, List.any_eq_true]
      refine ⟨_, List.mem_map.mpr ⟨stT.1, List.mem_range.mpr hq_T, rfl⟩, ?_⟩
      simp only [hacc_T, ↓reduceIte, tableauAssign_q p x w m T T stT.1 (Nat.le_refl T) hq_T]
      exact decide_eq_true rfl

/-- Any satisfying assignment `σ` for `bmTableauFormula p x m T` yields witness
`w := List.ofFn fun j : Fin m => σ ⟨j.val, witVar_lt p x m T j.val j.isLt⟩` on which
`BinaryMachine.evaluate p (x ++ w) T = some true` (`[propext, Quot.sound]`). -/
theorem bmTableauFormula_sound (p : Program) (x : Word) (m T : Nat)
    (σ : Assignment (bmTableauVarCount p x m T))
    (hsat : (bmTableauFormula p x m T).eval σ = true) :
    let w : Word := List.ofFn fun j : Fin m => σ ⟨j.val, witVar_lt p x m T j.val j.isLt⟩
    w.length = m ∧ BinaryMachine.evaluate p (x ++ w) T = some true := by
  let w : Word := List.ofFn fun j : Fin m => σ ⟨j.val, witVar_lt p x m T j.val j.isLt⟩
  have hw : w.length = m := List.length_ofFn
  dsimp only [bmTableauFormula, Formula.eval] at hsat
  simp only [Bool.and_eq_true] at hsat
  rcases hsat with ⟨⟨hinit, hsteps⟩, hacc⟩
  rw [eval_fAndList, List.all_eq_true] at hsteps
  have htrace : ∀ t ≤ T,
      let st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
      let sym := (st.2.2[st.2.1]?).getD none
      (∀ q < bmTabQ p, (qVarOf p x m T t q).eval σ = decide (q = st.1)) ∧
      (∀ i < bmTabW x.length m T, (hVarOf p x m T t i).eval σ = decide (i = st.2.1)) ∧
      (∀ i < bmTabW x.length m T,
        (isVarOf p x m T t i).eval σ = ((st.2.2[i]?).getD none).isSome) ∧
      (∀ i < bmTabW x.length m T,
        (bVarOf p x m T t i).eval σ = ((st.2.2[i]?).getD none).getD false) := by
    intro t ht
    induction t with
    | zero =>
        simp only [initSliceFormula, Formula.eval, Bool.and_eq_true, eval_fAndList,
          List.all_eq_true, List.mem_map, List.mem_range, eval_formulaIff, eval_boolLit,
          beq_iff_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hinit
        rcases hinit with ⟨⟨hq0, hh0⟩, ⟨his0, hb0⟩⟩
        rw [Function.iterate_zero_apply]
        refine ⟨fun q hq => hq0 q hq, fun i hi => hh0 i hi, fun i hi => ?_, fun i hi => ?_⟩
        · rw [his0 i hi]; dsimp only; rw [initWindowCells_getElemD, hw]
          by_cases h1 : i < T
          · simp [h1, show ¬ (T ≤ i ∧ i < T + x.length + m) by omega]
          · by_cases h2 : i < T + x.length
            · simp [h1, h2, show T ≤ i ∧ i < T + x.length + m by omega]
            · by_cases h3 : i < T + x.length + m
              · simp [h1, h2, h3, show T ≤ i ∧ i < T + x.length + m by omega]
              · simp [h1, h2, h3]
        · rw [hb0 i hi]; dsimp only; rw [initWindowCells_getElemD, hw]
          by_cases h1 : i < T
          · simp [initBitFormula, h1]
          · by_cases h2 : i < T + x.length
            · simp [initBitFormula, h1, h2]
            · by_cases h3 : i < T + x.length + m
              · simp only [initBitFormula, h1, ↓reduceIte, h2, h3, Option.getD_some]
                have hidx : i - (T + x.length) < w.length := by rw [hw]; omega
                rw [List.getElem?_eq_getElem hidx, Option.getD_some,
                  eval_tabVar _ (witVar_lt p x m T _ (by omega))]
                simp [w]
              · simp [initBitFormula, h1, h2, h3]
    | succ t ih =>
        obtain ⟨hq_ih, hh_ih, his_ih, hb_ih⟩ := ih (by omega)
        obtain ⟨hq_t, hlo_t, hhi_t, hclen_t, _⟩ := windowStep_iterate_spec p (x ++ w) T t (by omega)
        set st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
        have hW_len : st.2.2.length = bmTabW x.length m T := by
          rw [hclen_t, List.length_append, hw]; dsimp only [bmTabW]; omega
        have hstep_t := hsteps (stepSliceFormula p x m T t)
          (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
        simp only [stepSliceFormula, Formula.eval, Bool.and_eq_true] at hstep_t
        rcases hstep_t with ⟨⟨hhsym, hact_amo⟩, ⟨⟨htr, hq_amo⟩, htape⟩⟩
        have hpos_W : st.2.1 < bmTabW x.length m T := by dsimp only [bmTabW]; omega
        have hsym_eval := headSymFormula_eval hhsym hpos_W st.2.2 hh_ih his_ih hb_ih
        obtain ⟨s_cur, hs_cur_lt, hs_cur_eq⟩ := bmSymOfIdx_surj ((st.2.2[st.2.1]?).getD none)
        have hhsym_cur : (hsymVarOf p x m T t s_cur).eval σ = true := by
          rw [hsym_eval s_cur hs_cur_lt, hs_cur_eq]; exact decide_eq_true rfl
        simp only [stepTransFormula, eval_fAndList, List.all_eq_true, List.mem_map,
          List.mem_range, eval_fImp, Formula.eval, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_true, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at htr
        have himp := htr st.1 hq_t s_cur hs_cur_lt
        rw [hq_ih st.1 hq_t, hhsym_cur, decide_eq_true rfl] at himp
        rcases himp with hfalse | ⟨hq1_true, hact_true⟩
        · exact Bool.noConfusion hfalse
        have hqo_b := classifyTrans_bounds p st.1 (bmSymOfIdx s_cur) hq_t
        have hq_next := stateAtMostOne_unique hq_amo hqo_b.1 hq1_true
        have hact_next := actAtMostOne_unique hact_amo hqo_b.2 hact_true
        set op := (classifyTrans p st.1 (bmSymOfIdx s_cur)).2
        have hop_lt : op < 6 := hqo_b.2
        have hsw : (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 3,
            actVarOf p x m T t 4, actVarOf p x m T t 5]).eval σ =
            decide (op = 0 ∨ op = 3 ∨ op = 4 ∨ op = 5) := by
          simp only [eval_fOrList, List.any_cons, List.any_nil, Bool.or_false,
            hact_next 0 (by decide), hact_next 3 (by decide),
            hact_next 4 (by decide), hact_next 5 (by decide)]
          rcases op, hop_lt with _ | _ | _ | _ | _ | _ | k <;> simp
        have hws : (fDisj (actVarOf p x m T t 4) (actVarOf p x m T t 5)).eval σ =
            decide (op = 4 ∨ op = 5) := by
          simp only [eval_fDisj, hact_next 4 (by decide), hact_next 5 (by decide)]
          rcases op, hop_lt with _ | _ | _ | _ | _ | _ | k <;> simp
        have hwk : (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 1,
            actVarOf p x m T t 2]).eval σ = decide (op = 0 ∨ op = 1 ∨ op = 2) := by
          simp only [eval_fOrList, List.any_cons, List.any_nil, Bool.or_false,
            hact_next 0 (by decide), hact_next 1 (by decide), hact_next 2 (by decide)]
          rcases op, hop_lt with _ | _ | _ | _ | _ | _ | k <;> simp
        have ha1 : (actVarOf p x m T t 1).eval σ = decide (op = 1) := by
          rw [hact_next 1 (by decide)]; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]; exact ⟨Eq.symm, Eq.symm⟩
        have ha2 : (actVarOf p x m T t 2).eval σ = decide (op = 2) := by
          rw [hact_next 2 (by decide)]; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]; exact ⟨Eq.symm, Eq.symm⟩
        have ha5 : (actVarOf p x m T t 5).eval σ = decide (op = 5) := by
          rw [hact_next 5 (by decide)]; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]; exact ⟨Eq.symm, Eq.symm⟩
        simp only [stepTapeFormula, Formula.eval, Bool.and_eq_true, eval_fAndList,
          List.all_eq_true, List.mem_map, List.mem_range, eval_formulaIff, beq_iff_eq,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at htape
        rcases htape with ⟨hh_n, ⟨his_n, hb_n⟩⟩
        have hpos1 : 1 ≤ st.2.1 := by omega
        have hpos_W' : st.2.1 + 1 < bmTabW x.length m T := by dsimp only [bmTabW]; omega
        have hq_next' : ∀ q < bmTabQ p,
            (qVarOf p x m T (t + 1) q).eval σ =
              decide (q = ((windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T))).1) := by
          have hq_st : ((windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T))).1 =
              (classifyTrans p st.1 (bmSymOfIdx s_cur)).1 := by
            rw [Function.iterate_succ_apply']
            change (windowStep p st).1 = _
            dsimp only [windowStep]
            rw [← hs_cur_eq]
          intro q hq; rw [hq_st]; exact hq_next q hq
        have hws_next : ((windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T))).2 =
            applyWindowOp op st.2.1 st.2.2 := by
          rw [Function.iterate_succ_apply']
          change (windowStep p st).2 = _
          dsimp only [windowStep]
          rw [← hs_cur_eq]
        refine ⟨hq_next', fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · rw [hh_n i hi, hws_next]
          rw [applyWindowOp_fst_iff op st.2.1 i (bmTabW x.length m T) st.2.2 hop_lt
            (by omega) (by omega) hi]
          simp only [eval_fOrList, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
            eval_conj, hh_ih i hi, hsw]
          by_cases h1 : i + 1 < bmTabW x.length m T <;> by_cases h2 : 0 < i
          · simp only [h1, h2, ↓reduceIte, List.any_cons, List.any_nil, eval_conj,
              hh_ih (i + 1) h1, hh_ih (i - 1) (by omega), ha1, ha2, Bool.or_false]
          · simp only [h1, h2, ↓reduceIte, List.any_cons, List.any_nil, eval_conj,
              hh_ih (i + 1) h1, ha1, Bool.or_false]
          · simp only [h1, h2, ↓reduceIte, List.any_cons, List.any_nil, eval_conj,
              hh_ih (i - 1) (by omega), ha2, Bool.or_false]
          · dsimp only [bmTabW] at h1; omega
        · rw [his_n i hi, hws_next]
          have hi_c : i < st.2.2.length := by rw [hW_len]; exact hi
          rw [applyWindowOp_isSome_eq op st.2.1 i st.2.2 hop_lt hi_c,
            eval_fDisj, eval_conj, eval_conj, hws, eval_fDisj, hwk, eval_neg,
            hh_ih i hi, his_ih i hi]
        · rw [hb_n i hi, hws_next]
          have hi_c : i < st.2.2.length := by rw [hW_len]; exact hi
          rw [applyWindowOp_getD_eq op st.2.1 i st.2.2 hop_lt hi_c,
            eval_fDisj, eval_conj, eval_conj, ha5, eval_fDisj, hwk, eval_neg,
            hh_ih i hi, hb_ih i hi]
  obtain ⟨hq_T, hh_T, his_T, hb_T⟩ := htrace T (Nat.le_refl T)
  obtain ⟨_, hlo_T, hhi_T, hclen_T, _⟩ := windowStep_iterate_spec p (x ++ w) T T (Nat.le_refl T)
  set stT := (windowStep p)^[T] (0, (T, initWindowCells (x ++ w) T))
  have hpos_W : stT.2.1 < bmTabW x.length m T := by dsimp only [bmTabW]; omega
  simp only [acceptSliceFormula, Formula.eval, Bool.and_eq_true, eval_fOrList,
    List.any_eq_true] at hacc
  rcases hacc with ⟨hhsym, hsym2, qf, hqf_mem, hqtrue⟩
  obtain ⟨q', hq'lt, rfl⟩ := List.mem_map.mp hqf_mem
  rw [List.mem_range] at hq'lt
  have hsym_eval := headSymFormula_eval hhsym hpos_W stT.2.2 hh_T his_T hb_T 2 (by decide)
  rw [hsym2] at hsym_eval
  have hsym_T : (stT.2.2[stT.2.1]?).getD none = some true :=
    (decide_eq_true_eq.mp hsym_eval.symm)
  by_cases hacc_b : acceptsState p q' = true
  · simp only [hacc_b, ↓reduceIte, hq_T q' hq'lt, decide_eq_true_eq] at hqtrue
    subst hqtrue
    refine ⟨hw, (evaluate_eq_some_true_iff_windowStep p (x ++ w) T).mpr ⟨hacc_b, hsym_T⟩⟩
  · simp [hacc_b] at hqtrue

/-- Choice-free Cook–Levin equivalence: `bmTableauFormula p x m T` is satisfiable iff
there exists `w : Word` with `w.length = m` and `BinaryMachine.evaluate p (x ++ w) T = some true`. -/
theorem satisfiable_bmTableauFormula_iff (p : Program) (x : Word) (m T : Nat) :
    FiniteSearch.Satisfiable (bmTableauFormula p x m T) ↔
      ∃ w : Word, w.length = m ∧ BinaryMachine.evaluate p (x ++ w) T = some true := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨_, bmTableauFormula_sound p x m T σ hσ⟩
  · rintro ⟨w, hw, hev⟩
    exact ⟨tableauAssign p x w m T, bmTableauFormula_complete p x w m T hw hev⟩

/-! ## Section 4C.3: Streaming `BinaryMachine` Cook–Levin Tableau Compiler (`sbCompileTableau`) -/

/-- `Word`-level variable encoder `[true, true, true] ++ SATCertificate.unary idx` matching
`encodeBody (tabVar N hN idx)` whenever `idx < N`. -/
def encVarIdxWord (idx : Nat) : Word :=
  [true, true, true] ++ SATCertificate.unary idx

/-- `Word`-level Boolean constant encoder matching `encodeBody (boolLit N b)`. -/
def encBoolLitWord (b : Bool) : Word :=
  if b then [false, true, false, false] else [false, false]

/-- `Word`-level disjunction encoder matching `encodeBody (fDisj a b)`. -/
def encDisjWord (a b : Word) : Word :=
  encNegBody (encConjBody (encNegBody a) (encNegBody b))

/-- `Word`-level implication encoder matching `encodeBody (fImp a b)`. -/
def encImpWord (a b : Word) : Word :=
  encNegBody (encConjBody a (encNegBody b))

/-- `Word`-level conjunction prefix `xs.flatMap (fun w => [true, false] ++ w)` for splitting `encAndListWord`. -/
def encAndPrefixWord : List Word → Word
  | [] => []
  | w :: ws => [true, false] ++ w ++ encAndPrefixWord ws

/-- `Word`-level right-associated conjunction list encoder matching `encodeBody (fAndList fs)`. -/
def encAndListWord : List Word → Word
  | [] => [false, true, false, false]
  | w :: ws => [true, false] ++ w ++ encAndListWord ws

/-- `Word`-level right-associated disjunction list encoder matching `encodeBody (fOrList fs)`. -/
def encOrListWord : List Word → Word
  | [] => [false, false]
  | w :: ws => encDisjWord w (encOrListWord ws)

private theorem encVarIdxWord_eq {N : Nat} (hN : 0 < N) {idx : Nat} (hi : idx < N) :
    encVarIdxWord idx = encodeBody (tabVar N hN idx) := by
  have hmin : min idx (N - 1) = idx := Nat.min_eq_left (by omega)
  simp [encVarIdxWord, tabVar, encodeBody, hmin]

private theorem encBoolLitWord_eq (N : Nat) (b : Bool) :
    encBoolLitWord b = encodeBody (boolLit N b) := by
  cases b <;> rfl

private theorem encDisjWord_eq {N : Nat} (a b : Formula N) :
    encDisjWord (encodeBody a) (encodeBody b) = encodeBody (fDisj a b) := by
  simp [encDisjWord, encNegBody, encConjBody, fDisj, encodeBody]

private theorem encImpWord_eq {N : Nat} (a b : Formula N) :
    encImpWord (encodeBody a) (encodeBody b) = encodeBody (fImp a b) := by
  simp [encImpWord, encNegBody, encConjBody, fImp, encodeBody]

private theorem encConjBody_eq {N : Nat} (a b : Formula N) :
    encConjBody (encodeBody a) (encodeBody b) = encodeBody (.conj a b) := by
  simp [encConjBody, encodeBody]

private theorem encIffWord_eq {N : Nat} (a b : Formula N) :
    encIffBody (encodeBody a) (encodeBody b) = encodeBody (formulaIff a b) := by
  simp [encIffBody, encNegBody, encConjBody, formulaIff, encodeBody, List.append_assoc]

private theorem encAndListWord_eq {N : Nat} (fs : List (Formula N)) :
    encAndListWord (fs.map encodeBody) = encodeBody (fAndList fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [List.map_cons, encAndListWord, fAndList, encodeBody, ih, List.append_assoc]

private theorem encOrListWord_eq {N : Nat} (fs : List (Formula N)) :
    encOrListWord (fs.map encodeBody) = encodeBody (fOrList fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [List.map_cons, encOrListWord, fOrList, ← encDisjWord_eq, ih]

/-- Splitting identity decomposing `encAndListWord (xs ++ ys)` into prefix `xs` and suffix `ys`. -/
theorem encAndListWord_append (xs ys : List Word) :
    encAndListWord (xs ++ ys) = encAndPrefixWord xs ++ encAndListWord ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encAndListWord, encAndPrefixWord, ih, List.append_assoc]

/-- Concatenation law for `encAndPrefixWord`. -/
theorem encAndPrefixWord_append (xs ys : List Word) :
    encAndPrefixWord (xs ++ ys) = encAndPrefixWord xs ++ encAndPrefixWord ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encAndPrefixWord, ih, List.append_assoc]

/-- `Word`-level disjunction prefix `xs.flatMap (fun w => [0,1,1,0,0,1] ++ w ++ [0,1])`. -/
def encOrPrefixWord : List Word → Word
  | [] => []
  | w :: ws => [false, true, true, false, false, true] ++ w ++ [false, true] ++ encOrPrefixWord ws

/-- Decomposition of `encOrListWord` into `encOrPrefixWord` followed by `[false, false]`. -/
theorem encOrListWord_eq_prefix (ws : List Word) :
    encOrListWord ws = encOrPrefixWord ws ++ [false, false] := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp [encOrListWord, encOrPrefixWord, encDisjWord, encNegBody, encConjBody, ih,
        List.append_assoc]

/-- `Word`-level encoder for initial tape cell `i` at time `t = 0`. -/
def encInitBitWord (x : Word) (m T i : Nat) : Word :=
  if i < T then [false, false]
  else if i < T + x.length then encBoolLitWord (x[i - T]?.getD false)
  else if i < T + x.length + m then encVarIdxWord (i - (T + x.length))
  else [false, false]

/-- `Word`-level variable encoder for state wire `(t, q)`. -/
def encQVar (p : Program) (nx m T t q : Nat) : Word :=
  encVarIdxWord (sliceBase m (bmTabFrame p nx m T) t + q)

/-- `Word`-level variable encoder for prefix-OR wire `(t, q)`. -/
def encPVar (p : Program) (nx m T t q : Nat) : Word :=
  encVarIdxWord (sliceBase m (bmTabFrame p nx m T) t + bmTabQ p + q)

/-- `Word`-level variable encoder for head-position wire `(t, i)`. -/
def encHVar (p : Program) (nx m T t i : Nat) : Word :=
  encVarIdxWord (sliceBase m (bmTabFrame p nx m T) t + 2 * bmTabQ p + i)

/-- `Word`-level variable encoder for tape `isSome` wire `(t, i)`. -/
def encIsVar (p : Program) (nx m T t i : Nat) : Word :=
  let W := bmTabW nx m T
  encVarIdxWord (sliceBase m (bmTabFrame p nx m T) t + 2 * bmTabQ p + W + i)

/-- `Word`-level variable encoder for tape payload bit wire `(t, i)`. -/
def encBVar (p : Program) (nx m T t i : Nat) : Word :=
  let W := bmTabW nx m T
  encVarIdxWord (sliceBase m (bmTabFrame p nx m T) t + 2 * bmTabQ p + 2 * W + i)

/-- `Word`-level variable encoder for scanned-symbol wire `(t, s)`. -/
def encHsymVar (p : Program) (nx m T t s : Nat) : Word :=
  let W := bmTabW nx m T
  encVarIdxWord (sliceBase m (bmTabFrame p nx m T) t + 2 * bmTabQ p + 3 * W + s)

/-- `Word`-level variable encoder for transition-opcode wire `(t, op)`. -/
def encActVar (p : Program) (nx m T t op : Nat) : Word :=
  let W := bmTabW nx m T
  encVarIdxWord (sliceBase m (bmTabFrame p nx m T) t + 2 * bmTabQ p + 3 * W + 3 + op)

/-- `Word`-level encoder for `initSliceFormula p x m T`. -/
def encInitSliceWord (p : Program) (x : Word) (m T : Nat) : Word :=
  let Q := bmTabQ p
  let W := bmTabW x.length m T
  let qInit := encAndListWord ((List.range Q).map fun q =>
    encIffBody (encQVar p x.length m T 0 q) (encBoolLitWord (decide (q = 0))))
  let hInit := encAndListWord ((List.range W).map fun i =>
    encIffBody (encHVar p x.length m T 0 i) (encBoolLitWord (decide (i = T))))
  let isInit := encAndListWord ((List.range W).map fun i =>
    encIffBody (encIsVar p x.length m T 0 i)
      (encBoolLitWord (decide (T ≤ i ∧ i < T + x.length + m))))
  let bInit := encAndListWord ((List.range W).map fun i =>
    encIffBody (encBVar p x.length m T 0 i) (encInitBitWord x m T i))
  encConjBody (encConjBody qInit hInit) (encConjBody isInit bInit)

/-- `Word`-level encoder for `symCondFormula p x m T t i s`. -/
def encSymCondWord (p : Program) (nx m T t i s : Nat) : Word :=
  match s with
  | 0 => encNegBody (encIsVar p nx m T t i)
  | 1 => encConjBody (encIsVar p nx m T t i) (encNegBody (encBVar p nx m T t i))
  | _ => encConjBody (encIsVar p nx m T t i) (encBVar p nx m T t i)

/-- `Word`-level encoder for `headSymFormula p x m T t`. -/
def encHeadSymWord (p : Program) (nx m T t : Nat) : Word :=
  let W := bmTabW nx m T
  encAndListWord ((List.range 3).map fun s =>
    encIffBody (encHsymVar p nx m T t s)
      (encOrListWord ((List.range W).map fun i =>
        encConjBody (encHVar p nx m T t i) (encSymCondWord p nx m T t i s))))

/-- `Word`-level encoder for `stateAtMostOneFormula p x m T t`. -/
def encStateAtMostOneWord (p : Program) (nx m T t : Nat) : Word :=
  let c0 := encIffBody (encPVar p nx m T t 0) (encQVar p nx m T t 0)
  let cStep := encAndListWord ((List.range p.length).map fun q =>
    encConjBody
      (encIffBody (encPVar p nx m T t (q + 1))
        (encDisjWord (encPVar p nx m T t q) (encQVar p nx m T t (q + 1))))
      (encNegBody (encConjBody (encPVar p nx m T t q) (encQVar p nx m T t (q + 1)))))
  encConjBody c0 cStep

/-- `Word`-level encoder for `actAtMostOneFormula p x m T t`. -/
def encActAtMostOneWord (p : Program) (nx m T t : Nat) : Word :=
  encAndListWord ((List.range 6).map fun a =>
    encAndListWord ((List.range a).map fun b =>
      encNegBody (encConjBody (encActVar p nx m T t b) (encActVar p nx m T t a))))

/-- `Word`-level encoder for `stepTransFormula p x m T t`. -/
def encStepTransWord (p : Program) (nx m T t : Nat) : Word :=
  let Q := bmTabQ p
  encAndListWord ((List.range Q).map fun q =>
    encAndListWord ((List.range 3).map fun s =>
      let qo := classifyTrans p q (bmSymOfIdx s)
      encImpWord (encConjBody (encQVar p nx m T t q) (encHsymVar p nx m T t s))
        (encConjBody (encQVar p nx m T (t + 1) qo.1) (encActVar p nx m T t qo.2))))

/-- `Word`-level encoder for `stepTapeFormula p x m T t`. -/
def encStepTapeWord (p : Program) (nx m T t : Nat) : Word :=
  let W := bmTabW nx m T
  let stayOrWrite := encOrListWord [encActVar p nx m T t 0, encActVar p nx m T t 3,
    encActVar p nx m T t 4, encActVar p nx m T t 5]
  let mvL := encActVar p nx m T t 1
  let mvR := encActVar p nx m T t 2
  let writeSome := encDisjWord (encActVar p nx m T t 4) (encActVar p nx m T t 5)
  let writeKeep := encOrListWord [encActVar p nx m T t 0, encActVar p nx m T t 1,
    encActVar p nx m T t 2]
  let act5 := encActVar p nx m T t 5
  let hNext := encAndListWord ((List.range W).map fun i =>
    let terms := [encConjBody (encHVar p nx m T t i) stayOrWrite] ++
      (if i + 1 < W then [encConjBody (encHVar p nx m T t (i + 1)) mvL] else []) ++
      (if 0 < i then [encConjBody (encHVar p nx m T t (i - 1)) mvR] else [])
    encIffBody (encHVar p nx m T (t + 1) i) (encOrListWord terms))
  let isNext := encAndListWord ((List.range W).map fun i =>
    encIffBody (encIsVar p nx m T (t + 1) i)
      (encDisjWord (encConjBody (encHVar p nx m T t i) writeSome)
        (encConjBody (encDisjWord (encNegBody (encHVar p nx m T t i)) writeKeep)
          (encIsVar p nx m T t i))))
  let bNext := encAndListWord ((List.range W).map fun i =>
    encIffBody (encBVar p nx m T (t + 1) i)
      (encDisjWord (encConjBody (encHVar p nx m T t i) act5)
        (encConjBody (encDisjWord (encNegBody (encHVar p nx m T t i)) writeKeep)
          (encBVar p nx m T t i))))
  encConjBody hNext (encConjBody isNext bNext)

/-- `Word`-level encoder for `stepSliceFormula p x m T t`. -/
def encStepSliceWord (p : Program) (nx m T t : Nat) : Word :=
  encConjBody (encConjBody (encHeadSymWord p nx m T t) (encActAtMostOneWord p nx m T t))
    (encConjBody (encConjBody (encStepTransWord p nx m T t) (encStateAtMostOneWord p nx m T (t + 1)))
      (encStepTapeWord p nx m T t))

/-- `Word`-level encoder for `acceptSliceFormula p x m T`. -/
def encAcceptSliceWord (p : Program) (nx m T : Nat) : Word :=
  let Q := bmTabQ p
  let accStates := encOrListWord ((List.range Q).map fun q =>
    if acceptsState p q then encQVar p nx m T T q else [false, false])
  encConjBody (encHeadSymWord p nx m T T) (encConjBody (encHsymVar p nx m T T 2) accStates)

/-- `Word`-level tableau formula body matching `encodeBody (bmTableauFormula p x m T)`. -/
def bmTableauBodyWord (p : Program) (x : Word) (m T : Nat) : Word :=
  let steps := encAndListWord ((List.range T).map fun t => encStepSliceWord p x.length m T t)
  encConjBody (encConjBody (encInitSliceWord p x m T) steps) (encAcceptSliceWord p x.length m T)

/-- Direct `Word`-level Cook–Levin tableau formula matching `encodeFormula (bmTableauFormula p x m T)`. -/
def bmTableauWord (p : Program) (x : Word) (m T : Nat) : Word :=
  SATCertificate.unary (bmTableauVarCount p x m T) ++ bmTableauBodyWord p x m T

private theorem encQVar_eq {p : Program} {x : Word} {m T t q : Nat}
    (ht : t ≤ T) (hq : q < bmTabQ p) :
    encQVar p x.length m T t q = encodeBody (qVarOf p x m T t q) :=
  encVarIdxWord_eq (bmTableauVarCount_pos p x m T) (qVarOf_lt p x m T t q ht hq)

private theorem encPVar_eq {p : Program} {x : Word} {m T t q : Nat}
    (ht : t ≤ T) (hq : q < bmTabQ p) :
    encPVar p x.length m T t q = encodeBody (pVarOf p x m T t q) :=
  encVarIdxWord_eq (bmTableauVarCount_pos p x m T) (pVarOf_lt p x m T t q ht hq)

private theorem encHVar_eq {p : Program} {x : Word} {m T t i : Nat}
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    encHVar p x.length m T t i = encodeBody (hVarOf p x m T t i) :=
  encVarIdxWord_eq (bmTableauVarCount_pos p x m T) (hVarOf_lt p x m T t i ht hi)

private theorem encIsVar_eq {p : Program} {x : Word} {m T t i : Nat}
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    encIsVar p x.length m T t i = encodeBody (isVarOf p x m T t i) :=
  encVarIdxWord_eq (bmTableauVarCount_pos p x m T) (isVarOf_lt p x m T t i ht hi)

private theorem encBVar_eq {p : Program} {x : Word} {m T t i : Nat}
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    encBVar p x.length m T t i = encodeBody (bVarOf p x m T t i) :=
  encVarIdxWord_eq (bmTableauVarCount_pos p x m T) (bVarOf_lt p x m T t i ht hi)

private theorem encHsymVar_eq {p : Program} {x : Word} {m T t s : Nat}
    (ht : t ≤ T) (hs : s < 3) :
    encHsymVar p x.length m T t s = encodeBody (hsymVarOf p x m T t s) :=
  encVarIdxWord_eq (bmTableauVarCount_pos p x m T) (hsymVarOf_lt p x m T t s ht hs)

private theorem encActVar_eq {p : Program} {x : Word} {m T t op : Nat}
    (ht : t ≤ T) (hop : op < 6) :
    encActVar p x.length m T t op = encodeBody (actVarOf p x m T t op) :=
  encVarIdxWord_eq (bmTableauVarCount_pos p x m T) (actVarOf_lt p x m T t op ht hop)

private theorem encInitBitWord_eq (p : Program) (x : Word) (m T i : Nat) :
    encInitBitWord x m T i = encodeBody (initBitFormula p x m T i) := by
  dsimp only [encInitBitWord, initBitFormula]
  split_ifs with h1 h2 h3
  · rfl
  · exact encBoolLitWord_eq _ _
  · exact encVarIdxWord_eq (bmTableauVarCount_pos p x m T)
      (witVar_lt p x m T (i - (T + x.length)) (by omega))
  · rfl

private theorem encInitSliceWord_eq (p : Program) (x : Word) (m T : Nat) :
    encInitSliceWord p x m T = encodeBody (initSliceFormula p x m T) := by
  dsimp only [encInitSliceWord, initSliceFormula]
  have hq : encAndListWord ((List.range (bmTabQ p)).map fun q =>
      encIffBody (encQVar p x.length m T 0 q) (encBoolLitWord (decide (q = 0)))) =
      encodeBody (fAndList ((List.range (bmTabQ p)).map fun q =>
        formulaIff (qVarOf p x m T 0 q) (boolLit _ (decide (q = 0))))) := by
    rw [← encAndListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun q hqm => ?_
    rw [List.mem_range] at hqm
    dsimp only [Function.comp_apply]
    rw [encQVar_eq (Nat.zero_le T) hqm, encBoolLitWord_eq (bmTableauVarCount p x m T),
      encIffWord_eq]
  have hh : encAndListWord ((List.range (bmTabW x.length m T)).map fun i =>
      encIffBody (encHVar p x.length m T 0 i) (encBoolLitWord (decide (i = T)))) =
      encodeBody (fAndList ((List.range (bmTabW x.length m T)).map fun i =>
        formulaIff (hVarOf p x m T 0 i) (boolLit _ (decide (i = T))))) := by
    rw [← encAndListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun i him => ?_
    rw [List.mem_range] at him
    dsimp only [Function.comp_apply]
    rw [encHVar_eq (Nat.zero_le T) him, encBoolLitWord_eq (bmTableauVarCount p x m T),
      encIffWord_eq]
  have his : encAndListWord ((List.range (bmTabW x.length m T)).map fun i =>
      encIffBody (encIsVar p x.length m T 0 i)
        (encBoolLitWord (decide (T ≤ i ∧ i < T + x.length + m)))) =
      encodeBody (fAndList ((List.range (bmTabW x.length m T)).map fun i =>
        formulaIff (isVarOf p x m T 0 i) (boolLit _ (decide (T ≤ i ∧ i < T + x.length + m))))) := by
    rw [← encAndListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun i him => ?_
    rw [List.mem_range] at him
    dsimp only [Function.comp_apply]
    rw [encIsVar_eq (Nat.zero_le T) him, encBoolLitWord_eq (bmTableauVarCount p x m T),
      encIffWord_eq]
  have hb : encAndListWord ((List.range (bmTabW x.length m T)).map fun i =>
      encIffBody (encBVar p x.length m T 0 i) (encInitBitWord x m T i)) =
      encodeBody (fAndList ((List.range (bmTabW x.length m T)).map fun i =>
        formulaIff (bVarOf p x m T 0 i) (initBitFormula p x m T i))) := by
    rw [← encAndListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun i him => ?_
    rw [List.mem_range] at him
    dsimp only [Function.comp_apply]
    rw [encBVar_eq (Nat.zero_le T) him, encInitBitWord_eq p x m T i, encIffWord_eq]
  simp only [encConjBody, encodeBody, hq, hh, his, hb, List.append_assoc]

private theorem encSymCondWord_eq {p : Program} {x : Word} {m T t i : Nat}
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) (s : Nat) :
    encSymCondWord p x.length m T t i s = encodeBody (symCondFormula p x m T t i s) := by
  rcases s with _ | _ | s
  · simp [encSymCondWord, symCondFormula, encNegBody, encodeBody, encIsVar_eq ht hi]
  · simp [encSymCondWord, symCondFormula, encConjBody, encNegBody, encodeBody,
      encIsVar_eq ht hi, encBVar_eq ht hi]
  · simp [encSymCondWord, symCondFormula, encConjBody, encodeBody,
      encIsVar_eq ht hi, encBVar_eq ht hi]

private theorem encHeadSymWord_eq {p : Program} {x : Word} {m T t : Nat} (ht : t ≤ T) :
    encHeadSymWord p x.length m T t = encodeBody (headSymFormula p x m T t) := by
  dsimp only [encHeadSymWord, headSymFormula]
  rw [← encAndListWord_eq, List.map_map]; congr 1
  refine List.map_congr_left fun s hsm => ?_
  rw [List.mem_range] at hsm
  have hor : encOrListWord ((List.range (bmTabW x.length m T)).map fun i =>
      encConjBody (encHVar p x.length m T t i) (encSymCondWord p x.length m T t i s)) =
      encodeBody (fOrList ((List.range (bmTabW x.length m T)).map fun i =>
        .conj (hVarOf p x m T t i) (symCondFormula p x m T t i s))) := by
    rw [← encOrListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun i him => ?_
    rw [List.mem_range] at him
    simp [encConjBody, encodeBody, encHVar_eq ht him, encSymCondWord_eq ht him s]
  dsimp only [Function.comp_apply]
  rw [encHsymVar_eq ht hsm, hor, encIffWord_eq]

private theorem encStateAtMostOneWord_eq {p : Program} {x : Word} {m T t : Nat} (ht : t ≤ T) :
    encStateAtMostOneWord p x.length m T t = encodeBody (stateAtMostOneFormula p x m T t) := by
  dsimp only [encStateAtMostOneWord, stateAtMostOneFormula]
  have hc0 : encIffBody (encPVar p x.length m T t 0) (encQVar p x.length m T t 0) =
      encodeBody (formulaIff (pVarOf p x m T t 0) (qVarOf p x m T t 0)) := by
    rw [encPVar_eq ht (by dsimp [bmTabQ]; omega),
      encQVar_eq ht (by dsimp [bmTabQ]; omega), encIffWord_eq]
  have hstep : encAndListWord ((List.range p.length).map fun q =>
      encConjBody
        (encIffBody (encPVar p x.length m T t (q + 1))
          (encDisjWord (encPVar p x.length m T t q) (encQVar p x.length m T t (q + 1))))
        (encNegBody (encConjBody (encPVar p x.length m T t q) (encQVar p x.length m T t (q + 1))))) =
      encodeBody (fAndList ((List.range p.length).map fun q =>
        .conj
          (formulaIff (pVarOf p x m T t (q + 1)) (fDisj (pVarOf p x m T t q) (qVarOf p x m T t (q + 1))))
          (.neg (.conj (pVarOf p x m T t q) (qVarOf p x m T t (q + 1)))))) := by
    rw [← encAndListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun q hqm => ?_
    rw [List.mem_range] at hqm
    have hq0 : q < bmTabQ p := by dsimp [bmTabQ]; omega
    have hq1 : q + 1 < bmTabQ p := by dsimp [bmTabQ]; omega
    dsimp only [Function.comp_apply]
    rw [encPVar_eq ht hq0, encPVar_eq ht hq1, encQVar_eq ht hq1,
      encDisjWord_eq, encIffWord_eq]
    simp only [encConjBody, encNegBody, encodeBody, List.append_assoc]
  rw [hc0, hstep, encConjBody_eq]

private theorem encActAtMostOneWord_eq {p : Program} {x : Word} {m T t : Nat} (ht : t ≤ T) :
    encActAtMostOneWord p x.length m T t = encodeBody (actAtMostOneFormula p x m T t) := by
  dsimp only [encActAtMostOneWord, actAtMostOneFormula]
  rw [← encAndListWord_eq, List.map_map]; congr 1
  refine List.map_congr_left fun a ham => ?_
  rw [List.mem_range] at ham
  dsimp only [Function.comp_apply]
  rw [← encAndListWord_eq, List.map_map]; congr 1
  refine List.map_congr_left fun b hbm => ?_
  rw [List.mem_range] at hbm
  simp [encNegBody, encConjBody, encodeBody, encActVar_eq ht (by omega : b < 6),
    encActVar_eq ht (by omega : a < 6)]

private theorem encStepTransWord_eq {p : Program} {x : Word} {m T t : Nat} (ht : t < T) :
    encStepTransWord p x.length m T t = encodeBody (stepTransFormula p x m T t) := by
  dsimp only [encStepTransWord, stepTransFormula]
  rw [← encAndListWord_eq, List.map_map]; congr 1
  refine List.map_congr_left fun q hqm => ?_
  rw [List.mem_range] at hqm
  dsimp only [Function.comp_apply]
  rw [← encAndListWord_eq, List.map_map]; congr 1
  refine List.map_congr_left fun s hsm => ?_
  rw [List.mem_range] at hsm
  have hbd := classifyTrans_bounds p q (bmSymOfIdx s) hqm
  dsimp only [Function.comp_apply]
  rw [encQVar_eq (by omega : t ≤ T) hqm, encHsymVar_eq (by omega : t ≤ T) hsm,
    encQVar_eq (by omega : t + 1 ≤ T) hbd.1, encActVar_eq (by omega : t ≤ T) hbd.2]
  simp only [encConjBody]
  rw [← encodeBody.eq_3, ← encodeBody.eq_3, encImpWord_eq]

private theorem encStepTapeWord_eq {p : Program} {x : Word} {m T t : Nat} (ht : t < T) :
    encStepTapeWord p x.length m T t = encodeBody (stepTapeFormula p x m T t) := by
  dsimp only [encStepTapeWord, stepTapeFormula]
  have ha0 := encActVar_eq (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) (by decide : 0 < 6)
  have ha1 := encActVar_eq (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) (by decide : 1 < 6)
  have ha2 := encActVar_eq (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) (by decide : 2 < 6)
  have ha3 := encActVar_eq (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) (by decide : 3 < 6)
  have ha4 := encActVar_eq (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) (by decide : 4 < 6)
  have ha5 := encActVar_eq (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) (by decide : 5 < 6)
  have hSW : encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
      encActVar p x.length m T t 4, encActVar p x.length m T t 5] =
      encodeBody (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 3,
        actVarOf p x m T t 4, actVarOf p x m T t 5]) := by
    rw [← encOrListWord_eq]; simp [ha0, ha3, ha4, ha5]
  have hWS : encDisjWord (encActVar p x.length m T t 4) (encActVar p x.length m T t 5) =
      encodeBody (fDisj (actVarOf p x m T t 4) (actVarOf p x m T t 5)) := by
    rw [ha4, ha5, encDisjWord_eq]
  have hWK : encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 1,
      encActVar p x.length m T t 2] =
      encodeBody (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 1,
        actVarOf p x m T t 2]) := by
    rw [← encOrListWord_eq]; simp [ha0, ha1, ha2]
  have hhNext : encAndListWord ((List.range (bmTabW x.length m T)).map fun i =>
      encIffBody (encHVar p x.length m T (t + 1) i)
        (encOrListWord ([encConjBody (encHVar p x.length m T t i)
            (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
              encActVar p x.length m T t 4, encActVar p x.length m T t 5])] ++
          (if i + 1 < bmTabW x.length m T then
            [encConjBody (encHVar p x.length m T t (i + 1)) (encActVar p x.length m T t 1)] else []) ++
          (if 0 < i then
            [encConjBody (encHVar p x.length m T t (i - 1)) (encActVar p x.length m T t 2)] else [])))) =
      encodeBody (fAndList ((List.range (bmTabW x.length m T)).map fun i =>
        formulaIff (hVarOf p x m T (t + 1) i)
          (fOrList ([.conj (hVarOf p x m T t i) (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 3,
              actVarOf p x m T t 4, actVarOf p x m T t 5])] ++
            (if i + 1 < bmTabW x.length m T then
              [.conj (hVarOf p x m T t (i + 1)) (actVarOf p x m T t 1)] else []) ++
            (if 0 < i then
              [.conj (hVarOf p x m T t (i - 1)) (actVarOf p x m T t 2)] else []))))) := by
    rw [← encAndListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun i him => ?_
    rw [List.mem_range] at him
    have h0 : encConjBody (encHVar p x.length m T t i)
        (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
          encActVar p x.length m T t 4, encActVar p x.length m T t 5]) =
        encodeBody (.conj (hVarOf p x m T t i)
          (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 3,
            actVarOf p x m T t 4, actVarOf p x m T t 5])) := by
      simp [encConjBody, encodeBody, encHVar_eq (by omega : t ≤ T) him, hSW]
    have hp1 : (if i + 1 < bmTabW x.length m T then
        [encConjBody (encHVar p x.length m T t (i + 1)) (encActVar p x.length m T t 1)] else []) =
        (if i + 1 < bmTabW x.length m T then
          [.conj (hVarOf p x m T t (i + 1)) (actVarOf p x m T t 1)] else []).map encodeBody := by
      split_ifs with hlt
      · simp [encConjBody, encodeBody, encHVar_eq (by omega : t ≤ T) hlt, ha1]
      · rfl
    have hm1 : (if 0 < i then
        [encConjBody (encHVar p x.length m T t (i - 1)) (encActVar p x.length m T t 2)] else []) =
        (if 0 < i then
          [.conj (hVarOf p x m T t (i - 1)) (actVarOf p x m T t 2)] else []).map encodeBody := by
      split_ifs with hpos
      · have hm1_lt : i - 1 < bmTabW x.length m T := by omega
        have hm1_var := encHVar_eq (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hm1_lt
        simp [encConjBody, encodeBody, hm1_var, ha2]
      · rfl
    dsimp only [Function.comp_apply]
    have hor : encOrListWord ([encConjBody (encHVar p x.length m T t i)
          (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
            encActVar p x.length m T t 4, encActVar p x.length m T t 5])] ++
        (if i + 1 < bmTabW x.length m T then
          [encConjBody (encHVar p x.length m T t (i + 1)) (encActVar p x.length m T t 1)] else []) ++
        (if 0 < i then
          [encConjBody (encHVar p x.length m T t (i - 1)) (encActVar p x.length m T t 2)] else [])) =
        encodeBody (fOrList ([.conj (hVarOf p x m T t i)
          (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 3,
            actVarOf p x m T t 4, actVarOf p x m T t 5])] ++
          (if i + 1 < bmTabW x.length m T then
            [.conj (hVarOf p x m T t (i + 1)) (actVarOf p x m T t 1)] else []) ++
          (if 0 < i then
            [.conj (hVarOf p x m T t (i - 1)) (actVarOf p x m T t 2)] else []))) := by
      rw [h0, hp1, hm1,
        show [encodeBody (.conj (hVarOf p x m T t i)
          (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 3,
            actVarOf p x m T t 4, actVarOf p x m T t 5]))] =
          [.conj (hVarOf p x m T t i)
            (fOrList [actVarOf p x m T t 0, actVarOf p x m T t 3,
              actVarOf p x m T t 4, actVarOf p x m T t 5])].map encodeBody from rfl,
        ← List.map_append, ← List.map_append, encOrListWord_eq]
    rw [encHVar_eq (by omega : t + 1 ≤ T) him, hor, encIffWord_eq]
  have hisNext : encAndListWord ((List.range (bmTabW x.length m T)).map fun i =>
      encIffBody (encIsVar p x.length m T (t + 1) i)
        (encDisjWord (encConjBody (encHVar p x.length m T t i)
            (encDisjWord (encActVar p x.length m T t 4) (encActVar p x.length m T t 5)))
          (encConjBody (encDisjWord (encNegBody (encHVar p x.length m T t i))
              (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 1,
                encActVar p x.length m T t 2]))
            (encIsVar p x.length m T t i)))) =
      encodeBody (fAndList ((List.range (bmTabW x.length m T)).map fun i =>
        formulaIff (isVarOf p x m T (t + 1) i)
          (fDisj (.conj (hVarOf p x m T t i) (fDisj (actVarOf p x m T t 4) (actVarOf p x m T t 5)))
            (.conj (fDisj (.neg (hVarOf p x m T t i)) (fOrList [actVarOf p x m T t 0,
              actVarOf p x m T t 1, actVarOf p x m T t 2])) (isVarOf p x m T t i))))) := by
    rw [← encAndListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun i him => ?_
    rw [List.mem_range] at him
    dsimp only [Function.comp_apply]
    rw [encIsVar_eq (by omega : t + 1 ≤ T) him, encHVar_eq (by omega : t ≤ T) him,
      encIsVar_eq (by omega : t ≤ T) him, hWS, hWK]
    dsimp only [encNegBody, encConjBody]
    rw [← encodeBody.eq_2, encDisjWord_eq, ← encodeBody.eq_3, ← encodeBody.eq_3,
      encDisjWord_eq, encIffWord_eq]
  have hbNext : encAndListWord ((List.range (bmTabW x.length m T)).map fun i =>
      encIffBody (encBVar p x.length m T (t + 1) i)
        (encDisjWord (encConjBody (encHVar p x.length m T t i) (encActVar p x.length m T t 5))
          (encConjBody (encDisjWord (encNegBody (encHVar p x.length m T t i))
              (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 1,
                encActVar p x.length m T t 2]))
            (encBVar p x.length m T t i)))) =
      encodeBody (fAndList ((List.range (bmTabW x.length m T)).map fun i =>
        formulaIff (bVarOf p x m T (t + 1) i)
          (fDisj (.conj (hVarOf p x m T t i) (actVarOf p x m T t 5))
            (.conj (fDisj (.neg (hVarOf p x m T t i)) (fOrList [actVarOf p x m T t 0,
              actVarOf p x m T t 1, actVarOf p x m T t 2])) (bVarOf p x m T t i))))) := by
    rw [← encAndListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun i him => ?_
    rw [List.mem_range] at him
    dsimp only [Function.comp_apply]
    rw [encBVar_eq (by omega : t + 1 ≤ T) him, encHVar_eq (by omega : t ≤ T) him,
      encBVar_eq (by omega : t ≤ T) him, ha5, hWK]
    dsimp only [encNegBody, encConjBody]
    rw [← encodeBody.eq_2, encDisjWord_eq, ← encodeBody.eq_3, ← encodeBody.eq_3,
      encDisjWord_eq, encIffWord_eq]
  rw [hhNext, hisNext, hbNext, encConjBody_eq, encConjBody_eq]

private theorem encStepSliceWord_eq {p : Program} {x : Word} {m T t : Nat} (ht : t < T) :
    encStepSliceWord p x.length m T t = encodeBody (stepSliceFormula p x m T t) := by
  dsimp only [encStepSliceWord, stepSliceFormula]
  simp only [encConjBody, encodeBody, encHeadSymWord_eq (by omega : t ≤ T),
    encActAtMostOneWord_eq (by omega : t ≤ T), encStepTransWord_eq ht,
    encStateAtMostOneWord_eq (by omega : t + 1 ≤ T), encStepTapeWord_eq ht, List.append_assoc]

private theorem encAcceptSliceWord_eq (p : Program) (x : Word) (m T : Nat) :
    encAcceptSliceWord p x.length m T = encodeBody (acceptSliceFormula p x m T) := by
  dsimp only [encAcceptSliceWord, acceptSliceFormula]
  have hacc : encOrListWord ((List.range (bmTabQ p)).map fun q =>
      if acceptsState p q then encQVar p x.length m T T q else [false, false]) =
      encodeBody (fOrList ((List.range (bmTabQ p)).map fun q =>
        if acceptsState p q then qVarOf p x m T T q else .falsum)) := by
    rw [← encOrListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun q hqm => ?_
    rw [List.mem_range] at hqm
    simp only [Function.comp_apply]
    split_ifs
    · exact encQVar_eq (Nat.le_refl T) hqm
    · rfl
  simp only [encConjBody, encodeBody, encHeadSymWord_eq (Nat.le_refl T),
    encHsymVar_eq (Nat.le_refl T) (by decide : 2 < 3), hacc, List.append_assoc]

/-- Exact equality between the `Word`-level tableau body encoder and `encodeBody (bmTableauFormula ...)`. -/
theorem bmTableauBodyWord_eq (p : Program) (x : Word) (m T : Nat) :
    bmTableauBodyWord p x m T = encodeBody (bmTableauFormula p x m T) := by
  dsimp only [bmTableauBodyWord, bmTableauFormula]
  have hsteps : encAndListWord ((List.range T).map fun t => encStepSliceWord p x.length m T t) =
      encodeBody (fAndList ((List.range T).map fun t => stepSliceFormula p x m T t)) := by
    rw [← encAndListWord_eq, List.map_map]; congr 1
    refine List.map_congr_left fun t htm => ?_
    rw [List.mem_range] at htm
    exact encStepSliceWord_eq htm
  simp only [encConjBody, encodeBody, encInitSliceWord_eq, hsteps,
    encAcceptSliceWord_eq, List.append_assoc]

/-- Exact equality between `bmTableauWord p x m T` and `encodeFormula (bmTableauFormula p x m T)`. -/
theorem bmTableauWord_eq (p : Program) (x : Word) (m T : Nat) :
    bmTableauWord p x m T = encodeFormula (bmTableauFormula p x m T) := by
  simp [bmTableauWord, encodeFormula, bmTableauBodyWord_eq]

private theorem encVarIdxWord_length (idx : Nat) :
    (encVarIdxWord idx).length = idx + 4 := by
  simp [encVarIdxWord, SATCertificate.unary]

private theorem encAndList_range_le (n B : Nat) (f : Nat → Word)
    (hf : ∀ i < n, (f i).length ≤ B) :
    (encAndListWord ((List.range n).map f)).length ≤ n * (B + 2) + 4 := by
  have hgen : ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ B) →
      (encAndListWord ws).length ≤ ws.length * (B + 2) + 4 := by
    intro ws
    induction ws with
    | nil => intro _; simp [encAndListWord]
    | cons w ws ih =>
        intro h
        have hw := h w (by simp)
        have hws := ih fun u hu => h u (by simp [hu])
        simp only [encAndListWord, List.length_append, List.length_cons, List.length_nil] at hws ⊢
        rw [Nat.succ_mul]; omega
  simpa using hgen ((List.range n).map f) fun w hw => by
    rw [List.mem_map] at hw; rcases hw with ⟨i, hi, rfl⟩
    exact hf i (List.mem_range.mp hi)

private theorem encOrListWord_length_le (ws : List Word) (B : Nat)
    (hB : ∀ w ∈ ws, w.length ≤ B) :
    (encOrListWord ws).length ≤ ws.length * (B + 8) + 2 := by
  induction ws with
  | nil => simp [encOrListWord]
  | cons w ws ih =>
      have hw := hB w (by simp)
      have hws := ih fun u hu => hB u (by simp [hu])
      simp only [encOrListWord, encDisjWord, encNegBody, encConjBody,
        List.length_append, List.length_cons, List.length_nil] at hws ⊢
      rw [Nat.succ_mul]; omega

private theorem encOrList_range_le (n B : Nat) (f : Nat → Word)
    (hf : ∀ i < n, (f i).length ≤ B) :
    (encOrListWord ((List.range n).map f)).length ≤ n * (B + 8) + 2 := by
  simpa using encOrListWord_length_le ((List.range n).map f) B fun w hw => by
    rw [List.mem_map] at hw; rcases hw with ⟨i, hi, rfl⟩
    exact hf i (List.mem_range.mp hi)

private theorem encIffBody_length (a b : Word) :
    (encIffBody a b).length = 2 * a.length + 2 * b.length + 16 := by
  simp only [encIffBody, encNegBody, encConjBody, List.length_append,
    List.length_cons, List.length_nil]
  omega

private theorem encDisjWord_length (a b : Word) :
    (encDisjWord a b).length = a.length + b.length + 8 := by
  simp only [encDisjWord, encNegBody, encConjBody, List.length_append,
    List.length_cons, List.length_nil]
  omega

private theorem encImpWord_length (a b : Word) :
    (encImpWord a b).length = a.length + b.length + 6 := by
  simp only [encImpWord, encNegBody, encConjBody, List.length_append,
    List.length_cons, List.length_nil]
  omega

/-- Upper bound `bmTabW nx m T ≤ 2 * (T + nx + m + 2)`. -/
theorem bmTabW_le (nx m T : Nat) :
    bmTabW nx m T ≤ 2 * (T + nx + m + 2) := by
  dsimp only [bmTabW]; omega

/-- Upper bound `bmTabFrame p nx m T ≤ (2 * bmTabQ p + 11) * (T + nx + m + 2)`. -/
theorem bmTabFrame_le (p : Program) (nx m T : Nat) :
    bmTabFrame p nx m T ≤ (2 * bmTabQ p + 11) * (T + nx + m + 2) := by
  have h1 : 2 * bmTabQ p ≤ 2 * bmTabQ p * (T + nx + m + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 3 * bmTabW nx m T + 9 ≤ 11 * (T + nx + m + 2) := by
    dsimp only [bmTabW]; omega
  dsimp only [bmTabFrame]
  rw [Nat.add_mul]
  omega

/-- Quadratic upper bound on the number of Cook–Levin tableau variables. -/
theorem bmTableauVarCount_le (p : Program) (x : Word) (m T : Nat) :
    bmTableauVarCount p x m T ≤ (2 * bmTabQ p + 12) * (T + x.length + m + 2) ^ 2 := by
  have hm : m ≤ (T + x.length + m + 2) ^ 2 := by
    calc m ≤ T + x.length + m + 2 := by omega
      _ ≤ (T + x.length + m + 2) * (T + x.length + m + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (T + x.length + m + 2) ^ 2 := (Nat.pow_two _).symm
  have hmul : (T + 1) * bmTabFrame p x.length m T ≤
      (2 * bmTabQ p + 11) * (T + x.length + m + 2) ^ 2 := by
    calc (T + 1) * bmTabFrame p x.length m T
        ≤ (T + x.length + m + 2) * ((2 * bmTabQ p + 11) * (T + x.length + m + 2)) :=
          Nat.mul_le_mul (by omega) (bmTabFrame_le p x.length m T)
      _ = (2 * bmTabQ p + 11) * (T + x.length + m + 2) ^ 2 := by ring
  dsimp only [bmTableauVarCount]
  calc m + (T + 1) * bmTabFrame p x.length m T
      ≤ (T + x.length + m + 2) ^ 2 + (2 * bmTabQ p + 11) * (T + x.length + m + 2) ^ 2 :=
        Nat.add_le_add hm hmul
    _ = (2 * bmTabQ p + 12) * (T + x.length + m + 2) ^ 2 := by ring

private def encVarBound (p : Program) (nx m T : Nat) : Nat :=
  (2 * bmTabQ p + 14) * (T + nx + m + 2) ^ 2

private theorem sq_ge_four (S : Nat) (hS : 2 ≤ S) : 4 ≤ S ^ 2 := by
  calc 4 = 2 * 2 := rfl
    _ ≤ S * S := Nat.mul_le_mul hS hS
    _ = S ^ 2 := (Nat.pow_two S).symm

private theorem encVarWord_slice_le (p : Program) (x : Word) (m T t off : Nat)
    (ht : t ≤ T) (hoff : off ≤ bmTabFrame p x.length m T) :
    (encVarIdxWord (sliceBase m (bmTabFrame p x.length m T) t + off)).length ≤
      encVarBound p x.length m T := by
  have hidx : sliceBase m (bmTabFrame p x.length m T) t + off ≤ bmTableauVarCount p x m T := by
    dsimp only [sliceBase, bmTableauVarCount]
    rw [Nat.add_mul, Nat.one_mul]
    have hmul : t * bmTabFrame p x.length m T ≤ T * bmTabFrame p x.length m T :=
      Nat.mul_le_mul_right _ ht
    omega
  have hvc := bmTableauVarCount_le p x m T
  have h4 : 4 ≤ 2 * (T + x.length + m + 2) ^ 2 := by
    have := sq_ge_four (T + x.length + m + 2) (by omega); omega
  rw [encVarIdxWord_length]
  dsimp only [encVarBound]
  calc sliceBase m (bmTabFrame p x.length m T) t + off + 4
      ≤ bmTableauVarCount p x m T + 4 := Nat.add_le_add_right hidx 4
    _ ≤ (2 * bmTabQ p + 12) * (T + x.length + m + 2) ^ 2 + 2 * (T + x.length + m + 2) ^ 2 :=
        Nat.add_le_add hvc h4
    _ = (2 * bmTabQ p + 14) * (T + x.length + m + 2) ^ 2 := by ring

private theorem encQVar_len_le {p : Program} {x : Word} {m T t q : Nat}
    (ht : t ≤ T) (hq : q < bmTabQ p) :
    (encQVar p x.length m T t q).length ≤ encVarBound p x.length m T :=
  encVarWord_slice_le p x m T t q ht (by dsimp [bmTabFrame]; omega)

private theorem encPVar_len_le {p : Program} {x : Word} {m T t q : Nat}
    (ht : t ≤ T) (hq : q < bmTabQ p) :
    (encPVar p x.length m T t q).length ≤ encVarBound p x.length m T := by
  dsimp only [encPVar]; rw [Nat.add_assoc]
  exact encVarWord_slice_le p x m T t (bmTabQ p + q) ht (by dsimp [bmTabFrame]; omega)

private theorem encHVar_len_le {p : Program} {x : Word} {m T t i : Nat}
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    (encHVar p x.length m T t i).length ≤ encVarBound p x.length m T := by
  dsimp only [encHVar]; rw [Nat.add_assoc]
  exact encVarWord_slice_le p x m T t (2 * bmTabQ p + i) ht (by dsimp [bmTabFrame]; omega)

private theorem encIsVar_len_le {p : Program} {x : Word} {m T t i : Nat}
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    (encIsVar p x.length m T t i).length ≤ encVarBound p x.length m T := by
  dsimp only [encIsVar]; rw [Nat.add_assoc, Nat.add_assoc]
  exact encVarWord_slice_le p x m T t (2 * bmTabQ p + (bmTabW x.length m T + i)) ht
    (by dsimp [bmTabFrame]; omega)

private theorem encBVar_len_le {p : Program} {x : Word} {m T t i : Nat}
    (ht : t ≤ T) (hi : i < bmTabW x.length m T) :
    (encBVar p x.length m T t i).length ≤ encVarBound p x.length m T := by
  dsimp only [encBVar]; rw [Nat.add_assoc, Nat.add_assoc]
  exact encVarWord_slice_le p x m T t (2 * bmTabQ p + (2 * bmTabW x.length m T + i)) ht
    (by dsimp [bmTabFrame]; omega)

private theorem encHsymVar_len_le {p : Program} {x : Word} {m T t s : Nat}
    (ht : t ≤ T) (hs : s < 3) :
    (encHsymVar p x.length m T t s).length ≤ encVarBound p x.length m T := by
  dsimp only [encHsymVar]; rw [Nat.add_assoc, Nat.add_assoc]
  exact encVarWord_slice_le p x m T t (2 * bmTabQ p + (3 * bmTabW x.length m T + s)) ht
    (by dsimp [bmTabFrame]; omega)

private theorem encActVar_len_le {p : Program} {x : Word} {m T t op : Nat}
    (ht : t ≤ T) (hop : op < 6) :
    (encActVar p x.length m T t op).length ≤ encVarBound p x.length m T := by
  dsimp only [encActVar]; rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  exact encVarWord_slice_le p x m T t (2 * bmTabQ p + (3 * bmTabW x.length m T + (3 + op))) ht
    (by dsimp [bmTabFrame]; omega)

private theorem encSymCondWord_length_le (p : Program) (nx m T t i s V : Nat)
    (h1 : (encIsVar p nx m T t i).length ≤ V) (h2 : (encBVar p nx m T t i).length ≤ V) :
    (encSymCondWord p nx m T t i s).length ≤ 2 * V + 4 := by
  rcases s with _ | _ | s
  · simp [encSymCondWord, encNegBody]; omega
  · simp [encSymCondWord, encConjBody, encNegBody]; omega
  · simp [encSymCondWord, encConjBody]; omega

private theorem encInitSliceWord_len_le (p : Program) (x : Word) (m T : Nat) :
    (encInitSliceWord p x m T).length ≤
      (bmTabQ p + 3 * bmTabW x.length m T) * (4 * encVarBound p x.length m T + 26) + 30 := by
  have hS4 : 4 ≤ (T + x.length + m + 2) ^ 2 := sq_ge_four _ (by omega)
  have hV8 : 8 ≤ encVarBound p x.length m T := by
    dsimp only [encVarBound]
    have : 2 * (T + x.length + m + 2) ^ 2 ≤ (2 * bmTabQ p + 14) * (T + x.length + m + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hq := encAndList_range_le (bmTabQ p) (2 * encVarBound p x.length m T + 24)
    (fun q => encIffBody (encQVar p x.length m T 0 q) (encBoolLitWord (decide (q = 0))))
    fun q hq => by
      rw [encIffBody_length]
      have hqV := encQVar_len_le (p := p) (x := x) (m := m) (T := T) (Nat.zero_le T) hq
      have hb : (encBoolLitWord (decide (q = 0))).length ≤ 4 := by
        cases decide (q = 0) <;> simp [encBoolLitWord]
      omega
  have hh := encAndList_range_le (bmTabW x.length m T) (2 * encVarBound p x.length m T + 24)
    (fun i => encIffBody (encHVar p x.length m T 0 i) (encBoolLitWord (decide (i = T))))
    fun i hi => by
      rw [encIffBody_length]
      have hhV := encHVar_len_le (p := p) (x := x) (m := m) (T := T) (Nat.zero_le T) hi
      have hb : (encBoolLitWord (decide (i = T))).length ≤ 4 := by
        cases decide (i = T) <;> simp [encBoolLitWord]
      omega
  have his := encAndList_range_le (bmTabW x.length m T) (2 * encVarBound p x.length m T + 24)
    (fun i => encIffBody (encIsVar p x.length m T 0 i)
      (encBoolLitWord (decide (T ≤ i ∧ i < T + x.length + m))))
    fun i hi => by
      rw [encIffBody_length]
      have hisV := encIsVar_len_le (p := p) (x := x) (m := m) (T := T) (Nat.zero_le T) hi
      have hb : (encBoolLitWord (decide (T ≤ i ∧ i < T + x.length + m))).length ≤ 4 := by
        cases decide (T ≤ i ∧ i < T + x.length + m) <;> simp [encBoolLitWord]
      omega
  have hb := encAndList_range_le (bmTabW x.length m T) (4 * encVarBound p x.length m T + 16)
    (fun i => encIffBody (encBVar p x.length m T 0 i) (encInitBitWord x m T i))
    fun i hi => by
      rw [encIffBody_length]
      have hbV := encBVar_len_le (p := p) (x := x) (m := m) (T := T) (Nat.zero_le T) hi
      have hib : (encInitBitWord x m T i).length ≤ encVarBound p x.length m T := by
        dsimp only [encInitBitWord]
        split_ifs with ha hc hd
        · simp; omega
        · cases x[i - T]?.getD false <;> simp [encBoolLitWord] <;> omega
        · rw [encVarIdxWord_length]
          have hsq : T + x.length + m + 2 + 1 ≤ (T + x.length + m + 2) ^ 2 := by
            have h2 : 2 ≤ T + x.length + m + 2 := by omega
            have hge4 : T + x.length + m + 2 + (T + x.length + m + 2) ≤ (T + x.length + m + 2) ^ 2 := by
              rw [Nat.pow_two, ← Nat.two_mul]
              exact Nat.mul_le_mul_right _ h2
            omega
          have hlin : i - (T + x.length) + 4 ≤ T + x.length + m + 2 + 1 := by omega
          have : (T + x.length + m + 2) ^ 2 ≤ encVarBound p x.length m T := by
            dsimp only [encVarBound]
            exact Nat.le_mul_of_pos_left _ (by omega)
          omega
        · simp; omega
      omega
  have ha1 : bmTabQ p * (2 * encVarBound p x.length m T + 26) ≤
      bmTabQ p * (4 * encVarBound p x.length m T + 26) :=
    Nat.mul_le_mul_left _ (by omega)
  have ha2 : bmTabW x.length m T * (2 * encVarBound p x.length m T + 26) ≤
      bmTabW x.length m T * (4 * encVarBound p x.length m T + 26) :=
    Nat.mul_le_mul_left _ (by omega)
  have ha4 : bmTabW x.length m T * (4 * encVarBound p x.length m T + 18) ≤
      bmTabW x.length m T * (4 * encVarBound p x.length m T + 26) :=
    Nat.mul_le_mul_left _ (by omega)
  have hdist : bmTabQ p * (4 * encVarBound p x.length m T + 26) +
      3 * (bmTabW x.length m T * (4 * encVarBound p x.length m T + 26)) =
      (bmTabQ p + 3 * bmTabW x.length m T) * (4 * encVarBound p x.length m T + 26) := by
    ring
  rw [show 2 * encVarBound p x.length m T + 24 + 2 = 2 * encVarBound p x.length m T + 26 from rfl]
    at hq hh his
  rw [show 4 * encVarBound p x.length m T + 16 + 2 = 4 * encVarBound p x.length m T + 18 from rfl] at hb
  dsimp only [encInitSliceWord]
  simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem encHeadSymWord_len_le (p : Program) (x : Word) (m T t : Nat) (ht : t ≤ T) :
    (encHeadSymWord p x.length m T t).length ≤
      24 * bmTabW x.length m T * (encVarBound p x.length m T + 10) + 100 := by
  have h := encAndList_range_le 3
    (2 * encVarBound p x.length m T +
      2 * (bmTabW x.length m T * (3 * encVarBound p x.length m T + 14) + 2) + 16)
    (fun s => encIffBody (encHsymVar p x.length m T t s)
      (encOrListWord ((List.range (bmTabW x.length m T)).map fun i =>
        encConjBody (encHVar p x.length m T t i) (encSymCondWord p x.length m T t i s))))
    fun s hs => by
      rw [encIffBody_length]
      have hhsl := encHsymVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) ht hs
      have hor := encOrList_range_le (bmTabW x.length m T) (3 * encVarBound p x.length m T + 6)
        (fun i => encConjBody (encHVar p x.length m T t i) (encSymCondWord p x.length m T t i s))
        fun i hi => by
          have h1 := encHVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) ht hi
          have h2 := encIsVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) ht hi
          have h3 := encBVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) ht hi
          have hsc := encSymCondWord_length_le p x.length m T t i s (encVarBound p x.length m T) h2 h3
          simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]
          omega
      rw [show 3 * encVarBound p x.length m T + 6 + 8 = 3 * encVarBound p x.length m T + 14 from rfl] at hor
      omega
  dsimp only [encHeadSymWord]
  have hW1 : 1 ≤ bmTabW x.length m T := by dsimp [bmTabW]; omega
  have h6 : 6 * encVarBound p x.length m T ≤ 6 * bmTabW x.length m T * encVarBound p x.length m T := by
    calc 6 * encVarBound p x.length m T = 6 * 1 * encVarBound p x.length m T := by ring
      _ ≤ 6 * bmTabW x.length m T * encVarBound p x.length m T :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hW1)
  have hexp1 : 3 * (2 * encVarBound p x.length m T +
      2 * (bmTabW x.length m T * (3 * encVarBound p x.length m T + 14) + 2) + 16 + 2) + 4 =
      18 * bmTabW x.length m T * encVarBound p x.length m T +
      6 * encVarBound p x.length m T + 84 * bmTabW x.length m T + 70 := by ring
  have hexp2 : 24 * bmTabW x.length m T * (encVarBound p x.length m T + 10) =
      24 * bmTabW x.length m T * encVarBound p x.length m T + 240 * bmTabW x.length m T := by ring
  have hexp3 : 18 * bmTabW x.length m T * encVarBound p x.length m T +
      6 * bmTabW x.length m T * encVarBound p x.length m T =
      24 * bmTabW x.length m T * encVarBound p x.length m T := by ring
  omega

private theorem encStepSliceWord_act_len_le (p : Program) (x : Word) (m T t : Nat) (ht : t ≤ T) :
    (encActAtMostOneWord p x.length m T t).length ≤ 100 * encVarBound p x.length m T + 500 := by
  dsimp only [encActAtMostOneWord]
  have ha := encAndList_range_le 6 (6 * (2 * encVarBound p x.length m T + 6) + 4)
    (fun a => encAndListWord ((List.range a).map fun b =>
      encNegBody (encConjBody (encActVar p x.length m T t b) (encActVar p x.length m T t a))))
    fun a ha => by
      have hi := encAndList_range_le a (2 * encVarBound p x.length m T + 4)
        (fun b => encNegBody (encConjBody (encActVar p x.length m T t b) (encActVar p x.length m T t a)))
        fun b hb => by
          have hbV := encActVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) ht (by omega : b < 6)
          have haV := encActVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) ht (by omega : a < 6)
          simp only [encNegBody, encConjBody, List.length_append, List.length_cons, List.length_nil]
          omega
      exact Nat.le_trans hi (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) le_rfl)
  exact Nat.le_trans ha (by omega)

private theorem encStepSliceWord_trans_len_le (p : Program) (x : Word) (m T t : Nat) (ht : t < T) :
    (encStepTransWord p x.length m T t).length ≤
      20 * bmTabQ p * encVarBound p x.length m T + 150 * bmTabQ p := by
  dsimp only [encStepTransWord]
  have ha := encAndList_range_le (bmTabQ p) (12 * encVarBound p x.length m T + 48)
    (fun q => encAndListWord ((List.range 3).map fun s =>
      let qo := classifyTrans p q (bmSymOfIdx s)
      encImpWord (encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t s))
        (encConjBody (encQVar p x.length m T (t + 1) qo.1) (encActVar p x.length m T t qo.2))))
    fun q hq => by
      have hi := encAndList_range_le 3 (4 * encVarBound p x.length m T + 10)
        (fun s =>
          let qo := classifyTrans p q (bmSymOfIdx s)
          encImpWord (encConjBody (encQVar p x.length m T t q) (encHsymVar p x.length m T t s))
            (encConjBody (encQVar p x.length m T (t + 1) qo.1) (encActVar p x.length m T t qo.2)))
        fun s hs => by
          have hbd := classifyTrans_bounds p q (bmSymOfIdx s) hq
          have ha := encQVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hq
          have hb := encHsymVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hs
          have hc := encQVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t + 1) (by omega) hbd.1
          have hd := encActVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hbd.2
          rw [encImpWord_length]
          simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]
          omega
      exact Nat.le_trans hi (by omega)
  have hQ1 : 1 ≤ bmTabQ p := by dsimp [bmTabQ]; omega
  rw [show 12 * encVarBound p x.length m T + 48 + 2 = 12 * encVarBound p x.length m T + 50 from rfl] at ha
  dsimp only at ha
  have hexp : bmTabQ p * (12 * encVarBound p x.length m T + 50) =
      12 * bmTabQ p * encVarBound p x.length m T + 50 * bmTabQ p := by ring
  have hm : 12 * bmTabQ p * encVarBound p x.length m T ≤
      20 * bmTabQ p * encVarBound p x.length m T :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem encStepSliceWord_state_len_le (p : Program) (x : Word) (m T t : Nat) (ht : t < T) :
    (encStateAtMostOneWord p x.length m T (t + 1)).length ≤
      12 * bmTabQ p * encVarBound p x.length m T + 100 * bmTabQ p := by
  dsimp only [encStateAtMostOneWord]
  have hQ1 : 1 ≤ bmTabQ p := by dsimp [bmTabQ]; omega
  have hp0 := encPVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t + 1) (by omega) hQ1
  have hq0 := encQVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t + 1) (by omega) hQ1
  have hc0 : (encIffBody (encPVar p x.length m T (t + 1) 0)
      (encQVar p x.length m T (t + 1) 0)).length ≤ 4 * encVarBound p x.length m T + 16 := by
    rw [encIffBody_length]; omega
  have hst := encAndList_range_le p.length (8 * encVarBound p x.length m T + 38)
    (fun q => encConjBody
      (encIffBody (encPVar p x.length m T (t + 1) (q + 1))
        (encDisjWord (encPVar p x.length m T (t + 1) q) (encQVar p x.length m T (t + 1) (q + 1))))
      (encNegBody (encConjBody (encPVar p x.length m T (t + 1) q)
        (encQVar p x.length m T (t + 1) (q + 1)))))
    fun q hq => by
      have ha := encPVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t + 1) (by omega)
        (by dsimp [bmTabQ]; omega : q < bmTabQ p)
      have hb := encPVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t + 1) (by omega)
        (by dsimp [bmTabQ]; omega : q + 1 < bmTabQ p)
      have hc := encQVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t + 1) (by omega)
        (by dsimp [bmTabQ]; omega : q + 1 < bmTabQ p)
      simp only [encConjBody, encNegBody, encIffBody_length, encDisjWord_length,
        List.length_append, List.length_cons, List.length_nil]
      omega
  have hplen : p.length ≤ bmTabQ p := by dsimp [bmTabQ]; omega
  have hmul : p.length * (8 * encVarBound p x.length m T + 40) ≤
      bmTabQ p * (8 * encVarBound p x.length m T + 40) := Nat.mul_le_mul_right _ hplen
  rw [show 8 * encVarBound p x.length m T + 38 + 2 = 8 * encVarBound p x.length m T + 40 from rfl] at hst
  have h1 : 4 * encVarBound p x.length m T ≤ 4 * bmTabQ p * encVarBound p x.length m T := by
    calc 4 * encVarBound p x.length m T = 4 * 1 * encVarBound p x.length m T := by ring
      _ ≤ 4 * bmTabQ p * encVarBound p x.length m T :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hQ1)
  have hexp1 : bmTabQ p * (8 * encVarBound p x.length m T + 40) =
      8 * bmTabQ p * encVarBound p x.length m T + 40 * bmTabQ p := by ring
  have hexp2 : 4 * bmTabQ p * encVarBound p x.length m T + 8 * bmTabQ p * encVarBound p x.length m T =
      12 * bmTabQ p * encVarBound p x.length m T := by ring
  have hclen : ∀ a b : Word, (encConjBody a b).length = 2 + a.length + b.length := fun _ _ => by
    simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]
  rw [hclen]
  omega

private theorem encStepSliceWord_tape_len_le (p : Program) (x : Word) (m T t : Nat) (ht : t < T) :
    (encStepTapeWord p x.length m T t).length ≤
      100 * bmTabW x.length m T * encVarBound p x.length m T + 700 * bmTabW x.length m T := by
  have hac : ∀ op, op < 6 → (encActVar p x.length m T t op).length ≤ encVarBound p x.length m T :=
    fun op ho => encActVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) ho
  have hSW : (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
      encActVar p x.length m T t 4, encActVar p x.length m T t 5]).length ≤
      4 * encVarBound p x.length m T + 34 := by
    have h := encOrListWord_length_le [encActVar p x.length m T t 0,
      encActVar p x.length m T t 3, encActVar p x.length m T t 4,
      encActVar p x.length m T t 5] (encVarBound p x.length m T) fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu | hu | hu <;> rw [hu] <;> exact hac _ (by decide)
    exact Nat.le_trans h (by simp; omega)
  have hWS : (encDisjWord (encActVar p x.length m T t 4) (encActVar p x.length m T t 5)).length ≤
      2 * encVarBound p x.length m T + 8 := by
    rw [encDisjWord_length]
    have ha4 := hac 4 (by decide)
    have ha5 := hac 5 (by decide)
    omega
  have hWK : (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 1,
      encActVar p x.length m T t 2]).length ≤ 3 * encVarBound p x.length m T + 26 := by
    have h := encOrListWord_length_le [encActVar p x.length m T t 0,
      encActVar p x.length m T t 1, encActVar p x.length m T t 2]
      (encVarBound p x.length m T) fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu | hu <;> rw [hu] <;> exact hac _ (by decide)
    exact Nat.le_trans h (by simp; omega)
  have hhN := encAndList_range_le (bmTabW x.length m T) (32 * encVarBound p x.length m T + 310)
    (fun i => encIffBody (encHVar p x.length m T (t + 1) i)
      (encOrListWord ([encConjBody (encHVar p x.length m T t i)
          (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
            encActVar p x.length m T t 4, encActVar p x.length m T t 5])] ++
        (if i + 1 < bmTabW x.length m T then [encConjBody (encHVar p x.length m T t (i + 1))
          (encActVar p x.length m T t 1)] else []) ++
        (if 0 < i then [encConjBody (encHVar p x.length m T t (i - 1))
          (encActVar p x.length m T t 2)] else []))))
    fun i hi => by
      rw [encIffBody_length]
      have hh1 := encHVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t + 1) (by omega) hi
      have hh0 := encHVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hi
      set ts := [encConjBody (encHVar p x.length m T t i)
          (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 3,
            encActVar p x.length m T t 4, encActVar p x.length m T t 5])] ++
        (if i + 1 < bmTabW x.length m T then [encConjBody (encHVar p x.length m T t (i + 1))
          (encActVar p x.length m T t 1)] else []) ++
        (if 0 < i then [encConjBody (encHVar p x.length m T t (i - 1))
          (encActVar p x.length m T t 2)] else [])
      have hor : (encOrListWord ts).length ≤ ts.length * (5 * encVarBound p x.length m T + 44) + 2 :=
        encOrListWord_length_le ts (5 * encVarBound p x.length m T + 36) fun u hu => by
          dsimp only [ts] at hu
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | hu2) | hu3
          · simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]; omega
          · split_ifs at hu2 with hlt
            · simp only [List.mem_singleton] at hu2; subst hu2
              have hp := encHVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hlt
              have ha1 := hac 1 (by decide)
              simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]; omega
            · simp at hu2
          · split_ifs at hu3 with hpos
            · simp only [List.mem_singleton] at hu3; subst hu3
              have hm := encHVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega)
                (by omega : i - 1 < bmTabW x.length m T)
              have ha2 := hac 2 (by decide)
              simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]; omega
            · simp at hu3
      have htslen : ts.length ≤ 3 := by
        dsimp only [ts]; simp only [List.length_append, List.length_cons, List.length_nil]
        split_ifs <;> simp
      have hor3 : (encOrListWord ts).length ≤ 3 * (5 * encVarBound p x.length m T + 44) + 2 :=
        Nat.le_trans hor (Nat.add_le_add (Nat.mul_le_mul_right _ htslen) le_rfl)
      omega
  have hisN := encAndList_range_le (bmTabW x.length m T) (20 * encVarBound p x.length m T + 140)
    (fun i => encIffBody (encIsVar p x.length m T (t + 1) i)
      (encDisjWord (encConjBody (encHVar p x.length m T t i)
          (encDisjWord (encActVar p x.length m T t 4) (encActVar p x.length m T t 5)))
        (encConjBody (encDisjWord (encNegBody (encHVar p x.length m T t i))
            (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 1,
              encActVar p x.length m T t 2]))
          (encIsVar p x.length m T t i))))
    fun i hi => by
      have ha := encIsVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t + 1) (by omega) hi
      have hb := encHVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hi
      have hc := encIsVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hi
      have ha4 := hac 4 (by decide)
      have ha5 := hac 5 (by decide)
      simp only [encIffBody_length, encDisjWord_length, encConjBody, encNegBody,
        List.length_append, List.length_cons, List.length_nil]
      omega
  have hbN := encAndList_range_le (bmTabW x.length m T) (20 * encVarBound p x.length m T + 140)
    (fun i => encIffBody (encBVar p x.length m T (t + 1) i)
      (encDisjWord (encConjBody (encHVar p x.length m T t i) (encActVar p x.length m T t 5))
        (encConjBody (encDisjWord (encNegBody (encHVar p x.length m T t i))
            (encOrListWord [encActVar p x.length m T t 0, encActVar p x.length m T t 1,
              encActVar p x.length m T t 2]))
          (encBVar p x.length m T t i))))
    fun i hi => by
      have ha := encBVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t + 1) (by omega) hi
      have hb := encHVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hi
      have hc := encBVar_len_le (p := p) (x := x) (m := m) (T := T) (t := t) (by omega) hi
      have hd := hac 5 (by decide)
      simp only [encIffBody_length, encDisjWord_length, encConjBody, encNegBody,
        List.length_append, List.length_cons, List.length_nil]
      omega
  have hW1 : 1 ≤ bmTabW x.length m T := by dsimp [bmTabW]; omega
  rw [show 32 * encVarBound p x.length m T + 310 + 2 = 32 * encVarBound p x.length m T + 312 from rfl] at hhN
  rw [show 20 * encVarBound p x.length m T + 140 + 2 = 20 * encVarBound p x.length m T + 142 from rfl]
    at hisN hbN
  have hlen_conj : ∀ a b : Word, (encConjBody a b).length = 2 + a.length + b.length := fun _ _ => by
    simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]
  have hexp : 2 + (bmTabW x.length m T * (32 * encVarBound p x.length m T + 312) + 4) +
      (2 + (bmTabW x.length m T * (20 * encVarBound p x.length m T + 142) + 4) +
        (bmTabW x.length m T * (20 * encVarBound p x.length m T + 142) + 4)) =
      72 * bmTabW x.length m T * encVarBound p x.length m T + 596 * bmTabW x.length m T + 16 := by ring
  have hm : 72 * bmTabW x.length m T * encVarBound p x.length m T ≤
      100 * bmTabW x.length m T * encVarBound p x.length m T :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [encStepTapeWord]
  rw [hlen_conj, hlen_conj]
  omega

private theorem encStepSliceWord_len_le (p : Program) (x : Word) (m T t : Nat) (ht : t < T) :
    (encStepSliceWord p x.length m T t).length ≤
      300 * (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) + 1200 := by
  have h1 := encHeadSymWord_len_le p x m T t (by omega)
  have h2 := encStepSliceWord_act_len_le p x m T t (by omega)
  have h3 := encStepSliceWord_trans_len_le p x m T t ht
  have h4 := encStepSliceWord_state_len_le p x m T t ht
  have h5 := encStepSliceWord_tape_len_le p x m T t ht
  have hQ1 : 1 ≤ bmTabQ p := by dsimp [bmTabQ]; omega
  have hW1 : 1 ≤ bmTabW x.length m T := by dsimp [bmTabW]; omega
  dsimp only [encStepSliceWord]
  simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]
  have hact_bd : 100 * encVarBound p x.length m T ≤
      100 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T := by
    calc 100 * encVarBound p x.length m T = 100 * 1 * encVarBound p x.length m T := by ring
      _ ≤ 100 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 (by omega))
  have hq32 : 32 * bmTabQ p * encVarBound p x.length m T ≤
      32 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (by omega))
  have hw124 : 124 * bmTabW x.length m T * encVarBound p x.length m T ≤
      124 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 124 (by omega))
  have hm1 : 32 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T +
      100 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T +
      124 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T =
      256 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T := by ring
  have hm2 : 256 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T ≤
      300 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T :=
    Nat.mul_le_mul_right _ (by omega)
  have hexp_h1 : 24 * bmTabW x.length m T * (encVarBound p x.length m T + 10) =
      24 * bmTabW x.length m T * encVarBound p x.length m T + 240 * bmTabW x.length m T := by ring
  have hexp : 300 * (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) =
      300 * (bmTabQ p + bmTabW x.length m T) * encVarBound p x.length m T +
      3000 * (bmTabQ p + bmTabW x.length m T) := by ring
  have hlin1 : 24 * bmTabW x.length m T * encVarBound p x.length m T +
      100 * bmTabW x.length m T * encVarBound p x.length m T =
      124 * bmTabW x.length m T * encVarBound p x.length m T := by ring
  have hlin2 : 20 * bmTabQ p * encVarBound p x.length m T +
      12 * bmTabQ p * encVarBound p x.length m T =
      32 * bmTabQ p * encVarBound p x.length m T := by ring
  omega

/-- Quartic polynomial upper bound on `|(bmTableauWord p x m T)|`. -/
theorem bmTableauWord_length_le (p : Program) (x : Word) (m T : Nat) :
    (bmTableauWord p x m T).length ≤
      15000 * (bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 4 := by
  have hS2 : 2 ≤ T + x.length + m + 2 := by omega
  have hS_sq : 4 ≤ (T + x.length + m + 2) ^ 2 := sq_ge_four _ hS2
  have hS3 : T + x.length + m + 2 ≤ (T + x.length + m + 2) ^ 3 := by
    have h1 : 1 ≤ (T + x.length + m + 2) ^ 2 := by omega
    calc T + x.length + m + 2 = (T + x.length + m + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ (T + x.length + m + 2) * (T + x.length + m + 2) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (T + x.length + m + 2) ^ 3 := by ring
  have hS4_mul : (T + x.length + m + 2) * (T + x.length + m + 2) ^ 3 =
      (T + x.length + m + 2) ^ 4 := by ring
  have hS4_ge : 16 ≤ (T + x.length + m + 2) ^ 4 := by
    calc 16 = 4 * 4 := rfl
      _ ≤ (T + x.length + m + 2) ^ 2 * (T + x.length + m + 2) ^ 2 := Nat.mul_le_mul hS_sq hS_sq
      _ = (T + x.length + m + 2) ^ 4 := by ring
  have hQ4 : 25 ≤ (bmTabQ p + 4) ^ 2 := by
    have hq5 : 5 ≤ bmTabQ p + 4 := by dsimp [bmTabQ]; omega
    calc 25 = 5 * 5 := rfl
      _ ≤ (bmTabQ p + 4) * (bmTabQ p + 4) := Nat.mul_le_mul hq5 hq5
      _ = (bmTabQ p + 4) ^ 2 := (Nat.pow_two _).symm
  have hQW : bmTabQ p + bmTabW x.length m T ≤ 2 * (bmTabQ p + 4) * (T + x.length + m + 2) := by
    have hW := bmTabW_le x.length m T
    have hq1 : bmTabQ p ≤ bmTabQ p * (T + x.length + m + 2) := Nat.le_mul_of_pos_right _ (by omega)
    calc bmTabQ p + bmTabW x.length m T
        ≤ bmTabQ p * (T + x.length + m + 2) + 2 * (T + x.length + m + 2) := by omega
      _ = (bmTabQ p + 2) * (T + x.length + m + 2) := by ring
      _ ≤ (2 * (bmTabQ p + 4)) * (T + x.length + m + 2) := Nat.mul_le_mul_right _ (by omega)
  have hV : encVarBound p x.length m T + 10 ≤ 15 * (bmTabQ p + 4) * (T + x.length + m + 2) ^ 2 := by
    dsimp only [encVarBound]
    have h10 : 10 ≤ 3 * (T + x.length + m + 2) ^ 2 := by omega
    have h1 : (2 * bmTabQ p + 14) * (T + x.length + m + 2) ^ 2 + 3 * (T + x.length + m + 2) ^ 2 =
        (2 * bmTabQ p + 17) * (T + x.length + m + 2) ^ 2 := by ring
    have h2 : (2 * bmTabQ p + 17) * (T + x.length + m + 2) ^ 2 ≤
        (15 * (bmTabQ p + 4)) * (T + x.length + m + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have hexp : 15 * (bmTabQ p + 4) * (T + x.length + m + 2) ^ 2 =
        (15 * (bmTabQ p + 4)) * (T + x.length + m + 2) ^ 2 := rfl
    omega
  have hmul : (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) ≤
      30 * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3) := by
    calc (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10)
        ≤ (2 * (bmTabQ p + 4) * (T + x.length + m + 2)) *
            (15 * (bmTabQ p + 4) * (T + x.length + m + 2) ^ 2) := Nat.mul_le_mul hQW hV
      _ = 30 * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3) := by ring
  have hS34 : (T + x.length + m + 2) ^ 3 ≤ (T + x.length + m + 2) ^ 4 := by
    calc (T + x.length + m + 2) ^ 3 = (T + x.length + m + 2) ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ (T + x.length + m + 2) ^ 3 * (T + x.length + m + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (T + x.length + m + 2) ^ 4 := by ring
  set P := (bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 4
  have hP400 : 400 ≤ P := by
    calc 400 = 25 * 16 := by decide
      _ ≤ P := Nat.mul_le_mul hQ4 hS4_ge
  have hmul4 : (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) ≤ 30 * P := by
    have : (bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3 ≤ P :=
      Nat.mul_le_mul_left _ hS34
    omega
  have hinit := encInitSliceWord_len_le p x m T
  have hinit4 : (encInitSliceWord p x m T).length ≤ 360 * P + 30 := by
    have h1 : (bmTabQ p + 3 * bmTabW x.length m T) * (4 * encVarBound p x.length m T + 26) ≤
        12 * ((bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10)) := by
      calc (bmTabQ p + 3 * bmTabW x.length m T) * (4 * encVarBound p x.length m T + 26)
          ≤ (3 * (bmTabQ p + bmTabW x.length m T)) * (4 * (encVarBound p x.length m T + 10)) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = 12 * ((bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10)) := by ring
    omega
  have hsteps := encAndList_range_le T
    (300 * (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) + 1200)
    (fun t => encStepSliceWord p x.length m T t)
    (fun t ht => encStepSliceWord_len_le p x m T t ht)
  have hT_lin : T * 1202 ≤ 50 * P := by
    calc T * 1202 ≤ (T + x.length + m + 2) ^ 3 * 1202 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (T + x.length + m + 2) ^ 3 * (50 * 25) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (T + x.length + m + 2) ^ 4 * (50 * (bmTabQ p + 4) ^ 2) :=
          Nat.mul_le_mul hS34 (Nat.mul_le_mul_left 50 hQ4)
      _ = 50 * P := by ring
  have hsteps4 : (encAndListWord ((List.range T).map fun t => encStepSliceWord p x.length m T t)).length ≤
      9050 * P + 4 := by
    have h300 : 300 * (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) + 1202 ≤
        9000 * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3) + 1202 := by
      rw [Nat.mul_assoc 300]
      have hmul_30 : 300 * ((bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10)) ≤
          300 * (30 * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3)) :=
        Nat.mul_le_mul_left 300 hmul
      have h9k : 300 * (30 * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3)) =
          9000 * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3) := by ring
      omega
    have hmul_T : T * (300 * (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) + 1202) ≤
        T * (9000 * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3) + 1202) :=
      Nat.mul_le_mul_left T h300
    have hTS : T * (T + x.length + m + 2) ^ 3 ≤ (T + x.length + m + 2) ^ 4 := by
      calc T * (T + x.length + m + 2) ^ 3 ≤ (T + x.length + m + 2) * (T + x.length + m + 2) ^ 3 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (T + x.length + m + 2) ^ 4 := hS4_mul
    have hTS_P : T * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3) ≤ P := by
      calc T * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3)
          = (bmTabQ p + 4) ^ 2 * (T * (T + x.length + m + 2) ^ 3) := by ring
        _ ≤ P := Nat.mul_le_mul_left _ hTS
    have h9000 : T * (9000 * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3) + 1202) =
        9000 * (T * ((bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 3)) + T * 1202 := by ring
    rw [show 300 * (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) + 1200 + 2 =
      300 * (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) + 1202 from rfl] at hsteps
    omega
  have hacc : (encAcceptSliceWord p x.length m T).length ≤ 1000 * P + 250 := by
    have ha := encOrList_range_le (bmTabQ p) (encVarBound p x.length m T)
      (fun q => if acceptsState p q then encQVar p x.length m T T q else [false, false])
      fun q hq => by
        split_ifs
        · exact encQVar_len_le (Nat.le_refl T) hq
        · have : 4 ≤ encVarBound p x.length m T := by
            dsimp only [encVarBound]
            have : (T + x.length + m + 2) ^ 2 ≤ (2 * bmTabQ p + 14) * (T + x.length + m + 2) ^ 2 :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          simp; omega
    have hh := encHeadSymWord_len_le p x m T T (Nat.le_refl T)
    have hs2 := encHsymVar_len_le (p := p) (x := x) (m := m) (T := T) (Nat.le_refl T) (by decide : 2 < 3)
    dsimp only [encAcceptSliceWord]
    simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]
    have hq_le : bmTabQ p * (encVarBound p x.length m T + 8) ≤
        (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hw_le : bmTabW x.length m T * (encVarBound p x.length m T + 10) ≤
        (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) :=
      Nat.mul_le_mul_right _ (by omega)
    have hV1 : encVarBound p x.length m T ≤
        (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) := by
      calc encVarBound p x.length m T ≤ encVarBound p x.length m T + 10 := by omega
        _ = 1 * (encVarBound p x.length m T + 10) := (Nat.one_mul _).symm
        _ ≤ (bmTabQ p + bmTabW x.length m T) * (encVarBound p x.length m T + 10) :=
            Nat.mul_le_mul_right _ (by dsimp [bmTabQ]; omega)
    have hexp : 24 * bmTabW x.length m T * (encVarBound p x.length m T + 10) =
        24 * (bmTabW x.length m T * (encVarBound p x.length m T + 10)) := by ring
    omega
  have hun : (SATCertificate.unary (bmTableauVarCount p x m T)).length ≤ 15 * P := by
    have hvc := bmTableauVarCount_le p x m T
    have h2 : 2 * bmTabQ p + 12 ≤ 14 * (bmTabQ p + 4) ^ 2 := by
      have : 2 * bmTabQ p + 12 ≤ 14 * (bmTabQ p + 4) := by omega
      have hq1 : bmTabQ p + 4 ≤ (bmTabQ p + 4) ^ 2 := by
        calc bmTabQ p + 4 = (bmTabQ p + 4) * 1 := (Nat.mul_one _).symm
          _ ≤ (bmTabQ p + 4) * (bmTabQ p + 4) := Nat.mul_le_mul_left _ (by omega)
          _ = (bmTabQ p + 4) ^ 2 := (Nat.pow_two _).symm
      omega
    have hS24 : (T + x.length + m + 2) ^ 2 ≤ (T + x.length + m + 2) ^ 4 := by
      calc (T + x.length + m + 2) ^ 2 = (T + x.length + m + 2) ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ (T + x.length + m + 2) ^ 2 * (T + x.length + m + 2) ^ 2 :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (T + x.length + m + 2) ^ 4 := by ring
    simp only [SATCertificate.unary, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    have hm1 : (2 * bmTabQ p + 12) * (T + x.length + m + 2) ^ 2 ≤ 14 * P := by
      calc (2 * bmTabQ p + 12) * (T + x.length + m + 2) ^ 2
          ≤ (14 * (bmTabQ p + 4) ^ 2) * (T + x.length + m + 2) ^ 4 := Nat.mul_le_mul h2 hS24
        _ = 14 * P := by ring
    omega
  dsimp only [bmTableauWord, bmTableauBodyWord]
  simp only [encConjBody, List.length_append, List.length_cons, List.length_nil]
  have h15000 : 15000 * (bmTabQ p + 4) ^ 2 * (T + x.length + m + 2) ^ 4 = 15000 * P := by ring
  omega

/-! ## Section 4C.4: Unary Dropping, Monomial Synthesis, and Santhanam Unpadding Primitives -/

/-- Drops `|st rN|` leading bits from register `rSrc` while emptying `rN` in linear steps.
Works identically for unary subtraction `(1^a).drop b = 1^(a - b)` and coin-suffix slicing. -/
def sbDropByLen (k : Nat) (rSrc rN : Fin k) : StackBlock k 1 :=
  .loop
    (sbIfPop rN (sbRet 0)
      (sbIfPop rSrc (sbRet 1) (sbRet 1) (sbRet 1))
      (sbIfPop rSrc (sbRet 1) (sbRet 1) (sbRet 1)))

/-- Exact linear-time specification for `sbDropByLen`: replaces `rSrc` with
`(st rSrc).drop (st rN).length`, clears `rN`, and preserves all other registers. -/
theorem sb_dropByLen {k : Nat} {rSrc rN : Fin k} (hne : rSrc ≠ rN) (st : SBState k) :
    SB (sbDropByLen k rSrc rN) st 0
      (sbUpd (sbUpd st rSrc ((st rSrc).drop (st rN).length)) rN [])
      (4 * (st rN).length + 3) := by
  have hgen : ∀ (n src : Word) (s0 : SBState k), s0 rN = n → s0 rSrc = src →
      SB (sbDropByLen k rSrc rN) s0 0
        (sbUpd (sbUpd s0 rSrc (src.drop n.length)) rN []) (4 * n.length + 3) := by
    intro n
    induction n with
    | nil =>
        intro src s0 hn hsrc
        have heq : sbUpd (sbUpd s0 rSrc (src.drop 0)) rN [] = s0 := by
          funext r; dsimp only [sbUpd]
          by_cases h1 : r = rN; · subst h1; simp [hn]
          by_cases h2 : r = rSrc; · subst h2; simp [h1, hsrc]
          simp [h1, h2]
        rw [List.length_nil, heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hn (sb_ret (0 : Fin 2) s0))) (by omega)
    | cons b tl ih =>
        intro src s0 hn hsrc
        let s1 := sbUpd s0 rN tl
        have hs1N : s1 rN = tl := sbUpd_self _ _ _
        have hs1S : s1 rSrc = src := by simp [s1, hne, hsrc]
        have hstep : ∃ s2,
            SB (sbIfPop rN (sbRet (0 : Fin 2))
              (sbIfPop rSrc (sbRet (1 : Fin 2)) (sbRet (1 : Fin 2)) (sbRet (1 : Fin 2)))
              (sbIfPop rSrc (sbRet (1 : Fin 2)) (sbRet (1 : Fin 2)) (sbRet (1 : Fin 2)))) s0 1 s2 4 ∧
            s2 rN = tl ∧ s2 rSrc = src.drop 1 ∧
            ∀ r, r ≠ rSrc → r ≠ rN → s2 r = s0 r := by
          cases src with
          | nil =>
              refine ⟨s1, ?_, hs1N, by simpa using hs1S, fun r _ h2 => by simp [s1, h2]⟩
              cases b
              · exact sb_weaken (sb_ifPop_false hn (sb_ifPop_empty hs1S (sb_ret (1 : Fin 2) s1))) (by omega)
              · exact sb_weaken (sb_ifPop_true hn (sb_ifPop_empty hs1S (sb_ret (1 : Fin 2) s1))) (by omega)
          | cons c xs =>
              let s2 := sbUpd s1 rSrc xs
              refine ⟨s2, ?_, by simp [s2, hne.symm, hs1N], sbUpd_self _ _ _,
                fun r h1 h2 => by simp [s2, s1, h1, h2]⟩
              cases b
              · cases c
                · exact sb_weaken (sb_ifPop_false hn (sb_ifPop_false hs1S (sb_ret (1 : Fin 2) s2))) (by omega)
                · exact sb_weaken (sb_ifPop_false hn (sb_ifPop_true hs1S (sb_ret (1 : Fin 2) s2))) (by omega)
              · cases c
                · exact sb_weaken (sb_ifPop_true hn (sb_ifPop_false hs1S (sb_ret (1 : Fin 2) s2))) (by omega)
                · exact sb_weaken (sb_ifPop_true hn (sb_ifPop_true hs1S (sb_ret (1 : Fin 2) s2))) (by omega)
        obtain ⟨s2, es, hs2N, hs2S, hs2O⟩ := hstep
        have hrec := ih (src.drop 1) s2 hs2N hs2S
        have hfin : sbUpd (sbUpd s2 rSrc ((src.drop 1).drop tl.length)) rN [] =
            sbUpd (sbUpd s0 rSrc (src.drop (b :: tl).length)) rN [] := by
          funext r; dsimp only [sbUpd]
          by_cases h1 : r = rN; · subst h1; simp
          by_cases h2 : r = rSrc
          · subst h2; simp [h1]
          simp [h1, h2, hs2O r h2 h1]
        rw [hfin] at hrec
        exact sb_weaken (sb_loop_step es hrec) (by simp only [List.length_cons]; omega)
  exact hgen (st rN) (st rSrc) st rfl rfl

/-- Reusable 24-register `StackBlock` writing `List.replicate (C * (|st rY| + off) ^ E) true`
into empty register `rOut` (where `off = 2` if `plusTwo` else `1`), preserving `rY` and clearing
scratch registers `18..21`. -/
def sbPushMonomial (C E : Nat) (plusTwo : Bool) (rY rOut : Fin 24) : StackBlock 24 1 :=
  let pushOff : StackBlock 24 1 :=
    if plusTwo then sbSeq1 (.push 18 true) (.push 18 true) else .push 18 true
  sbSeq1 (sbPushLenOnes 24 rY 18 19)
    (sbSeq1 pushOff
      (sbSeq1 (sbUnaryPowConst 24 E 18 19 20 21)
        (sbSeq1 (sbUnaryScaleConst 24 C 19 rOut 21)
          (sbSeq1 (sbClear 24 18) (sbClear 24 19)))))

/-- Exact polynomial-time specification for `sbPushMonomial`. -/
theorem sb_pushMonomial (C E : Nat) (plusTwo : Bool) {rY rOut : Fin 24}
    (hY : rY.val ≤ 17) (hO : rOut.val ≤ 17) (hYO : rY ≠ rOut) (st : SBState 24)
    (hOut : st rOut = []) (h18 : st 18 = []) (h19 : st 19 = [])
    (h20 : st 20 = []) (h21 : st 21 = []) :
    let off := if plusTwo then 2 else 1
    let N := (st rY).length + off
    SB (sbPushMonomial C E plusTwo rY rOut) st 0
      (sbUpd st rOut (List.replicate (C * N ^ E) true))
      ((E + 1) * (N ^ E * (7 * N + 14) + 5) + C * (7 * N ^ E + 7) +
        6 * N ^ E + 10 * (st rY).length + 30) := by
  intro off N
  have hneY : ∀ q : Fin 24, 18 ≤ q.val → rY ≠ q := fun q hq h => by subst h; omega
  have hneO : ∀ q : Fin 24, 18 ≤ q.val → rOut ≠ q := fun q hq h => by subst h; omega
  have e1 := @sb_pushLenOnes 24 rY 18 19 (hneY 18 (by decide)) (hneY 19 (by decide)) (by decide) st h19
  rw [h18, List.append_nil] at e1
  let s1 := sbUpd st 18 (List.replicate (st rY).length true)
  have e2 : SB (if plusTwo then sbSeq1 (.push 18 true) (.push 18 true) else .push 18 true) s1 0
      (sbUpd s1 18 (List.replicate N true)) 2 := by
    cases plusTwo with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ep := sb_push (k := 24) 18 true s1
        rw [show s1 18 = List.replicate (st rY).length true from sbUpd_self _ _ _,
          show true :: List.replicate (st rY).length true = List.replicate N true by
            dsimp only [N, off]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [List.replicate_succ]] at ep
        exact sb_weaken ep (by omega)
    | true =>
        simp only [↓reduceIte]
        have ep1 := sb_push (k := 24) 18 true s1
        rw [show s1 18 = List.replicate (st rY).length true from sbUpd_self _ _ _] at ep1
        let s1a := sbUpd s1 18 (true :: List.replicate (st rY).length true)
        have ep2 := sb_push (k := 24) 18 true s1a
        rw [show s1a 18 = true :: List.replicate (st rY).length true from sbUpd_self _ _ _,
          show true :: true :: List.replicate (st rY).length true = List.replicate N true by
            dsimp only [N, off]; simp only [↓reduceIte]
            rw [show (st rY).length + 2 = (st rY).length + 1 + 1 by omega,
              List.replicate_succ, List.replicate_succ],
          show sbUpd s1a 18 (List.replicate N true) = sbUpd s1 18 (List.replicate N true) by
            funext r; dsimp only [s1a, sbUpd]; by_cases h : r = 18 <;> simp [h]] at ep2
        exact sb_weaken (sb_seq1 ep1 ep2) (by omega)
  let s2 := sbUpd s1 18 (List.replicate N true)
  have e3 := @sb_unaryPowConst 24 E 18 19 20 21
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s2
    (by simp [s2, s1, h19]) (by simp [s2, s1, h20]) (by simp [s2, s1, h21])
    (by rw [show s2 18 = List.replicate N true from sbUpd_self _ _ _, List.length_replicate]
        dsimp only [N, off]; cases plusTwo <;> simp)
  rw [show s2 18 = List.replicate N true from sbUpd_self _ _ _, List.length_replicate] at e3
  let s3 := sbUpd s2 19 (List.replicate (N ^ E) true)
  have e4 := @sb_unaryScaleConst 24 C 19 rOut 21 (hneO 19 (by decide)).symm (by decide)
    (hneO 21 (by decide)) s3 (by simp [s3, s2, s1, h21])
  have hs3_out : s3 rOut = [] := by
    dsimp only [s3, s2, s1]; repeat rw [sbUpd_ne _ (hneO _ (by decide))]
    exact hOut
  rw [show s3 19 = List.replicate (N ^ E) true from sbUpd_self _ _ _, List.length_replicate,
    hs3_out, List.append_nil] at e4
  let s4 := sbUpd s3 rOut (List.replicate (C * N ^ E) true)
  have e5 := sb_clear 18 s4
  rw [show s4 18 = List.replicate N true by
    dsimp only [s4, s3, s2]; rw [sbUpd_ne _ (hneO 18 (by decide)).symm]; simp,
    List.length_replicate] at e5
  let s5 := sbUpd s4 18 []
  have e6 := sb_clear 19 s5
  rw [show s5 19 = List.replicate (N ^ E) true by
    dsimp only [s5, s4, s3]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (hneO 19 (by decide)).symm]
    exact sbUpd_self _ _ _, List.length_replicate] at e6
  have hfin : sbUpd s5 19 [] = sbUpd st rOut (List.replicate (C * N ^ E) true) := by
    funext r; dsimp only [s5, s4, s3, s2, s1, sbUpd]
    by_cases h19r : r = 19; · subst h19r; simp [(hneO 19 (by decide)).symm, h19]
    by_cases h18r : r = 18; · subst h18r; simp [h19r, (hneO 18 (by decide)).symm, h18]
    by_cases hOr : r = rOut; · subst hOr; simp [h19r, h18r]
    simp [h19r, h18r, hOr]
  rw [hfin] at e6
  have hN_le : N ≤ (st rY).length + 2 := by dsimp only [N, off]; cases plusTwo <;> simp
  have _ := hYO
  exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 e6))))) (by omega)

/-- Reusable 24-register `StackBlock` computing
`List.replicate (SanthanamMA1LowerBound.santhanamUnpadLen |st rY|) true` into register `18`,
leaving `rY` intact and scratch registers `19..22 = []` in `O((|st rY| + 1)^2)` steps. -/
def sbSanthanamUnpadLen (rY : Fin 24) : StackBlock 24 1 :=
  let dblBody : StackBlock 24 2 :=
    sbSeq1 (sbCopyWord 24 19 20 22)
      (sbSeq1 (sbCopyWord 24 19 20 22)
        (sbSeq1 (sbCopyWord 24 18 21 22)
          (sbSeq2 (sbLtLen 24 21 20 22)
            (sbRet 0)
            (sbSeq1 (sbCopyWord 24 19 20 22)
              (sbSeq1 (sbRevInto 24 20 19) (sbRet 1))))))
  let posBranch : StackBlock 24 1 :=
    sbSeq1 (.push 18 true)
      (sbSeq1 (.push 19 true)
        (sbSeq1 (.loop dblBody) (sbDropByLen 24 18 19)))
  sbSeq1 (sbPushLenOnes 24 rY 18 19)
    (sbIfPop 18 .nop posBranch posBranch)

/-- Exact quadratic-time specification for `sbSanthanamUnpadLen`. -/
theorem sb_santhanamUnpadLen {rY : Fin 24} (hY : rY.val ≤ 17) (st : SBState 24)
    (h18 : st 18 = []) (h19 : st 19 = []) (h20 : st 20 = [])
    (h21 : st 21 = []) (h22 : st 22 = []) :
    SB (sbSanthanamUnpadLen rY) st 0
      (sbUpd st 18 (List.replicate (SanthanamMA1LowerBound.santhanamUnpadLen (st rY).length) true))
      (50 * ((st rY).length + 1) ^ 2 + 50) := by
  have hneY : ∀ q : Fin 24, 18 ≤ q.val → rY ≠ q := fun q hq h => by subst h; omega
  have e1 := @sb_pushLenOnes 24 rY 18 19 (hneY 18 (by decide)) (hneY 19 (by decide)) (by decide) st h19
  rw [h18, List.append_nil] at e1
  cases hn : (st rY).length with
  | zero =>
      rw [hn] at e1
      have hs1_18 : (sbUpd st 18 (List.replicate 0 true)) 18 = [] := by simp
      have hfin : sbUpd st 18 (List.replicate 0 true) =
          sbUpd st 18 (List.replicate (SanthanamMA1LowerBound.santhanamUnpadLen 0) true) := by
        simp [SanthanamMA1LowerBound.santhanamUnpadLen]
      rw [hfin] at e1
      exact sb_weaken (sb_seq1 e1 (sb_ifPop_empty
        (by simp [SanthanamMA1LowerBound.santhanamUnpadLen]) (sb_nop _))) (by omega)
  | succ m =>
      rw [hn] at e1
      let s1 := sbUpd st 18 (List.replicate (m + 1) true)
      have hn_pos : 0 < m + 1 := Nat.succ_pos m
      have hbl_pos : 0 < SanthanamMA1LowerBound.bitLen (m + 1) :=
        SanthanamMA1LowerBound.bitLen_pos_iff.mpr hn_pos
      let T := SanthanamMA1LowerBound.bitLen (m + 1) - 1
      have hT_le : 2 ^ T ≤ m + 1 := SanthanamMA1LowerBound.two_pow_bitLen_pred_le hn_pos
      have hT_gt : m + 1 < 2 ^ (T + 1) := by
        have h1 : T + 1 = SanthanamMA1LowerBound.bitLen (m + 1) := by omega
        rw [h1]; exact SanthanamMA1LowerBound.lt_two_pow_bitLen (m + 1)
      have hT_le_n : T ≤ m + 1 := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hT_le
      have hs1_18 : s1 18 = true :: List.replicate m true := by simp [s1, List.replicate_succ]
      let s1p := sbUpd s1 18 (List.replicate m true)
      have ep1 := sb_push (k := 24) 18 true s1p
      rw [show s1p 18 = List.replicate m true from sbUpd_self _ _ _,
        show true :: List.replicate m true = List.replicate (m + 1) true from List.replicate_succ.symm,
        show sbUpd s1p 18 (List.replicate (m + 1) true) = s1 by
          funext r; dsimp only [s1p, s1, sbUpd]; by_cases h : r = 18 <;> simp [h]] at ep1
      have ep2 := sb_push (k := 24) 19 true s1
      rw [show s1 19 = [] by simp [s1, h19]] at ep2
      let s2 := sbUpd s1 19 (List.replicate (2 ^ 0) true)
      let dblBody : StackBlock 24 2 :=
        sbSeq1 (sbCopyWord 24 19 20 22)
          (sbSeq1 (sbCopyWord 24 19 20 22)
            (sbSeq1 (sbCopyWord 24 18 21 22)
              (sbSeq2 (sbLtLen 24 21 20 22)
                (sbRet 0)
                (sbSeq1 (sbCopyWord 24 19 20 22)
                  (sbSeq1 (sbRevInto 24 20 19) (sbRet 1))))))
      have hLoop : ∀ (rem t : Nat) (s : SBState 24),
          t + rem = T → s 18 = List.replicate (m + 1) true → s 19 = List.replicate (2 ^ t) true →
          s 20 = [] → s 21 = [] → s 22 = [] →
          SB (.loop dblBody) s 0 (sbUpd s 19 (List.replicate (2 ^ T) true))
            ((rem + 1) * (40 * (m + 1) + 40)) := by
        intro rem
        induction rem with
        | zero =>
            intro t s htr hs18 hs19 hs20 hs21 hs22
            have htT : t = T := by omega
            subst htT
            have eC1 := @sb_copyWord 24 19 20 22 (by decide) (by decide) (by decide) s hs22
            rw [hs19, hs20, List.append_nil, List.length_replicate] at eC1
            let sa := sbUpd s 20 (List.replicate (2 ^ T) true)
            have eC2 := @sb_copyWord 24 19 20 22 (by decide) (by decide) (by decide) sa
              (by simp [sa, hs22])
            rw [show sa 19 = List.replicate (2 ^ T) true by simp [sa, hs19],
              show sa 20 = List.replicate (2 ^ T) true from sbUpd_self _ _ _,
              List.length_replicate, ← List.replicate_add] at eC2
            let sb := sbUpd sa 20 (List.replicate (2 ^ T + 2 ^ T) true)
            have eC3 := @sb_copyWord 24 18 21 22 (by decide) (by decide) (by decide) sb
              (by simp [sb, sa, hs22])
            rw [show sb 18 = List.replicate (m + 1) true by simp [sb, sa, hs18],
              show sb 21 = [] by simp [sb, sa, hs21], List.append_nil, List.length_replicate] at eC3
            let sc := sbUpd sb 21 (List.replicate (m + 1) true)
            have eLt := @sb_ltLen 24 21 20 22 (by decide) (by decide) (by decide) sc
              (by simp [sc, sb, sa, hs22])
            have hlt : (m + 1) < 2 ^ T + 2 ^ T := by
              rw [Nat.pow_succ, Nat.mul_two] at hT_gt; exact hT_gt
            rw [show sc 21 = List.replicate (m + 1) true from sbUpd_self _ _ _,
              show sc 20 = List.replicate (2 ^ T + 2 ^ T) true by simp [sc, sb],
              List.length_replicate, List.length_replicate] at eLt
            simp only [hlt, ↓reduceIte] at eLt
            have hsc_res : sbUpd (sbUpd (sbUpd sc 21 []) 20 []) 22 [] =
                sbUpd s 19 (List.replicate (2 ^ T) true) := by
              funext r; dsimp only [sc, sb, sa, sbUpd]
              by_cases h22r : r = 22; · subst h22r; simp [hs22]
              by_cases h20r : r = 20; · subst h20r; simp [h22r, hs20]
              by_cases h21r : r = 21; · subst h21r; simp [h22r, h20r, hs21]
              by_cases h19r : r = 19; · subst h19r; simp [h22r, h20r, h21r, hs19]
              simp [h22r, h20r, h21r, h19r]
            rw [hsc_res] at eLt
            exact sb_weaken (sb_loop_exit (sb_seq1 eC1 (sb_seq1 eC2 (sb_seq1 eC3
              (sb_seq2_0 eLt (sb_ret (0 : Fin 2) _)))))) (by omega)
        | succ rem' ih =>
            intro t s htr hs18 hs19 hs20 hs21 hs22
            have hp_le : 2 ^ (t + 1) ≤ m + 1 :=
              le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hT_le
            have hpt_le : 2 ^ t ≤ m + 1 :=
              le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hT_le
            have eC1 := @sb_copyWord 24 19 20 22 (by decide) (by decide) (by decide) s hs22
            rw [hs19, hs20, List.append_nil, List.length_replicate] at eC1
            let sa := sbUpd s 20 (List.replicate (2 ^ t) true)
            have eC2 := @sb_copyWord 24 19 20 22 (by decide) (by decide) (by decide) sa
              (by simp [sa, hs22])
            rw [show sa 19 = List.replicate (2 ^ t) true by simp [sa, hs19],
              show sa 20 = List.replicate (2 ^ t) true from sbUpd_self _ _ _,
              List.length_replicate, ← List.replicate_add] at eC2
            let sb := sbUpd sa 20 (List.replicate (2 ^ t + 2 ^ t) true)
            have eC3 := @sb_copyWord 24 18 21 22 (by decide) (by decide) (by decide) sb
              (by simp [sb, sa, hs22])
            rw [show sb 18 = List.replicate (m + 1) true by simp [sb, sa, hs18],
              show sb 21 = [] by simp [sb, sa, hs21], List.append_nil, List.length_replicate] at eC3
            let sc := sbUpd sb 21 (List.replicate (m + 1) true)
            have eLt := @sb_ltLen 24 21 20 22 (by decide) (by decide) (by decide) sc
              (by simp [sc, sb, sa, hs22])
            have hnlt : ¬((m + 1) < 2 ^ t + 2 ^ t) := by
              rw [Nat.pow_succ, Nat.mul_two] at hp_le; omega
            rw [show sc 21 = List.replicate (m + 1) true from sbUpd_self _ _ _,
              show sc 20 = List.replicate (2 ^ t + 2 ^ t) true by simp [sc, sb],
              List.length_replicate, List.length_replicate] at eLt
            simp only [hnlt, ↓reduceIte] at eLt
            have hsc_s : sbUpd (sbUpd (sbUpd sc 21 []) 20 []) 22 [] = s := by
              funext r; dsimp only [sc, sb, sa, sbUpd]
              by_cases h22r : r = 22; · subst h22r; simp [hs22]
              by_cases h20r : r = 20; · subst h20r; simp [h22r, hs20]
              by_cases h21r : r = 21; · subst h21r; simp [h22r, h20r, hs21]
              simp [h22r, h20r, h21r]
            rw [hsc_s] at eLt
            have eC4 := @sb_copyWord 24 19 20 22 (by decide) (by decide) (by decide) s hs22
            rw [hs19, hs20, List.append_nil, List.length_replicate] at eC4
            let sd := sbUpd s 20 (List.replicate (2 ^ t) true)
            have eRev := @sb_revInto 24 20 19 (by decide) sd
            rw [show sd 20 = List.replicate (2 ^ t) true from sbUpd_self _ _ _,
              show sd 19 = List.replicate (2 ^ t) true by simp [sd, hs19],
              List.reverse_replicate, ← List.replicate_add,
              show 2 ^ t + 2 ^ t = 2 ^ (t + 1) by rw [Nat.pow_succ, Nat.mul_two],
              List.length_replicate] at eRev
            let sNext := sbUpd (sbUpd sd 20 []) 19 (List.replicate (2 ^ (t + 1)) true)
            have hrec := ih (t + 1) sNext (by omega)
              (by simp [sNext, sd, hs18]) (sbUpd_self _ _ _) (by simp [sNext])
              (by simp [sNext, sd, hs21]) (by simp [sNext, sd, hs22])
            have hfinN : sbUpd sNext 19 (List.replicate (2 ^ T) true) =
                sbUpd s 19 (List.replicate (2 ^ T) true) := by
              funext r; dsimp only [sNext, sd, sbUpd]
              by_cases h19r : r = 19; · subst h19r; simp
              by_cases h20r : r = 20; · subst h20r; simp [h19r, hs20]
              simp [h19r, h20r]
            rw [hfinN] at hrec
            have hstep : SB dblBody s 1 sNext _ := sb_seq1 eC1 (sb_seq1 eC2 (sb_seq1 eC3
              (sb_seq2_1 eLt (sb_seq1 eC4 (sb_seq1 eRev (sb_ret (1 : Fin 2) sNext))))))
            have hbd_iter : (rem' + 1 + 1) * (40 * (m + 1) + 40) =
                (40 * (m + 1) + 40) + (rem' + 1) * (40 * (m + 1) + 40) := by ring
            exact sb_weaken (sb_loop_step hstep hrec) (by omega)
      have eL := hLoop T 0 s2 (by omega) (by simp [s2, s1]) (sbUpd_self _ _ _)
        (by simp [s2, s1, h20]) (by simp [s2, s1, h21]) (by simp [s2, s1, h22])
      let s3 := sbUpd s2 19 (List.replicate (2 ^ T) true)
      have eDr := @sb_dropByLen 24 18 19 (by decide) s3
      rw [show s3 18 = List.replicate (m + 1) true by simp [s3, s2, s1],
        show s3 19 = List.replicate (2 ^ T) true from sbUpd_self _ _ _,
        List.length_replicate, List.drop_replicate] at eDr
      have hUnpEq : m + 1 - 2 ^ T = SanthanamMA1LowerBound.santhanamUnpadLen (m + 1) := by
        simp [SanthanamMA1LowerBound.santhanamUnpadLen, T]
      have hfin : sbUpd (sbUpd s3 18 (List.replicate (m + 1 - 2 ^ T) true)) 19 [] =
          sbUpd st 18 (List.replicate (SanthanamMA1LowerBound.santhanamUnpadLen (m + 1)) true) := by
        rw [hUnpEq]; funext r; dsimp only [s3, s2, s1, sbUpd]
        by_cases h19r : r = 19; · subst h19r; simp [h19]
        by_cases h18r : r = 18; · subst h18r; simp [h19r]
        simp [h19r, h18r]
      rw [hfin] at eDr
      have hsq : (T + 1) * (40 * (m + 1) + 40) ≤ (m + 2) * (40 * (m + 1) + 40) :=
        Nat.mul_le_mul_right _ (by omega)
      have hquad : (m + 2) * (40 * (m + 1) + 40) + 12 * (m + 1) + 20 ≤
          50 * (m + 1 + 1) ^ 2 + 50 := by
        have h1 : 50 * (m + 1 + 1) ^ 2 = 40 * (m + 2) * (m + 1) + 10 * (m + 2) * (m + 1) +
            50 * (m + 2) := by ring
        have h2 : (m + 2) * (40 * (m + 1) + 40) = 40 * (m + 2) * (m + 1) + 40 * (m + 2) := by ring
        have h3 : 2 * (m + 1) ≤ 10 * (m + 2) * (m + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact sb_weaken (sb_seq1 e1 (sb_ifPop_true hs1_18
        (sb_seq1 ep1 (sb_seq1 ep2 (sb_seq1 eL eDr))))) (by omega)

/-- Reusable 24-register `StackBlock` checking `|st rTarget| ≤ C * (|st rY| + offset) ^ E`
(where `offset ∈ {1, 2}` via `plusTwo : Bool`), exiting `1` iff `|st rTarget| ≤ bound` and `0`
otherwise, while preserving all registers identically (`18..21 = []`). -/
def sbCheckMonomialLen (C E : Nat) (plusTwo : Bool) (rY rTarget : Fin 24) : StackBlock 24 2 :=
  let pushOff : StackBlock 24 1 :=
    if plusTwo then sbSeq1 (.push 18 true) (.push 18 true) else .push 18 true
  sbSeq1 (sbPushLenOnes 24 rY 18 19)
    (sbSeq1 pushOff
      (sbSeq1 (sbUnaryPowConst 24 E 18 19 20 21)
        (sbSeq1 (sbUnaryScaleConst 24 C 19 20 21)
          (sbSeq1 (sbClear 24 18)
            (sbSeq1 (sbClear 24 19)
              (sbSeq1 (sbCopyWord 24 rTarget 19 21)
                (sbLtLen 24 20 19 21)))))))

/-- Exact deterministic specification for `sbCheckMonomialLen`, preserving `st` identically. -/
theorem sb_checkMonomialLen (C E : Nat) (plusTwo : Bool) {rY rTarget : Fin 24}
    (hY : rY.val ≤ 17) (hT : rTarget.val ≤ 17 ∨ 22 ≤ rTarget.val) (st : SBState 24)
    (h18 : st 18 = []) (h19 : st 19 = []) (h20 : st 20 = []) (h21 : st 21 = []) :
    let off := if plusTwo then 2 else 1
    let N := (st rY).length + off
    let B := C * N ^ E
    SB (sbCheckMonomialLen C E plusTwo rY rTarget) st (if (st rTarget).length ≤ B then 1 else 0) st
      ((E + 1) * (N ^ E * (7 * N + 14) + 5) + C * (7 * N ^ E + 7) +
        6 * N ^ E + 4 * B + 12 * (st rY).length + 12 * (st rTarget).length + 40) := by
  intro off N B
  have hneY : ∀ q : Fin 24, 18 ≤ q.val → rY ≠ q := fun q hq h => by subst h; omega
  have hneT : ∀ q : Fin 24, 18 ≤ q.val → q.val ≤ 21 → rTarget ≠ q := fun q hq1 hq2 h => by
    subst h; omega
  have e1 := @sb_pushLenOnes 24 rY 18 19 (hneY 18 (by decide)) (hneY 19 (by decide)) (by decide) st h19
  rw [h18, List.append_nil] at e1
  let s1 := sbUpd st 18 (List.replicate (st rY).length true)
  have e2 : SB (if plusTwo then sbSeq1 (.push 18 true) (.push 18 true) else .push 18 true) s1 0
      (sbUpd s1 18 (List.replicate N true)) 2 := by
    cases plusTwo with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ep := sb_push (k := 24) 18 true s1
        rw [show s1 18 = List.replicate (st rY).length true from sbUpd_self _ _ _,
          show true :: List.replicate (st rY).length true = List.replicate N true by
            dsimp only [N, off]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [List.replicate_succ]] at ep
        exact sb_weaken ep (by omega)
    | true =>
        simp only [↓reduceIte]
        have ep1 := sb_push (k := 24) 18 true s1
        rw [show s1 18 = List.replicate (st rY).length true from sbUpd_self _ _ _] at ep1
        let s1a := sbUpd s1 18 (true :: List.replicate (st rY).length true)
        have ep2 := sb_push (k := 24) 18 true s1a
        rw [show s1a 18 = true :: List.replicate (st rY).length true from sbUpd_self _ _ _,
          show true :: true :: List.replicate (st rY).length true = List.replicate N true by
            dsimp only [N, off]; simp only [↓reduceIte]
            rw [show (st rY).length + 2 = (st rY).length + 1 + 1 by omega,
              List.replicate_succ, List.replicate_succ],
          show sbUpd s1a 18 (List.replicate N true) = sbUpd s1 18 (List.replicate N true) by
            funext r; dsimp only [s1a, sbUpd]; by_cases h : r = 18 <;> simp [h]] at ep2
        exact sb_weaken (sb_seq1 ep1 ep2) (by omega)
  let s2 := sbUpd s1 18 (List.replicate N true)
  have e3 := @sb_unaryPowConst 24 E 18 19 20 21
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s2
    (by simp [s2, s1, h19]) (by simp [s2, s1, h20]) (by simp [s2, s1, h21])
    (by rw [show s2 18 = List.replicate N true from sbUpd_self _ _ _, List.length_replicate]
        dsimp only [N, off]; cases plusTwo <;> simp)
  rw [show s2 18 = List.replicate N true from sbUpd_self _ _ _, List.length_replicate] at e3
  let s3 := sbUpd s2 19 (List.replicate (N ^ E) true)
  have e4 := @sb_unaryScaleConst 24 C 19 20 21 (by decide) (by decide) (by decide) s3
    (by simp [s3, s2, s1, h21])
  rw [show s3 19 = List.replicate (N ^ E) true from sbUpd_self _ _ _, List.length_replicate,
    show s3 20 = [] by simp [s3, s2, s1, h20], List.append_nil] at e4
  let s4 := sbUpd s3 20 (List.replicate B true)
  have e5 := sb_clear 18 s4
  rw [show s4 18 = List.replicate N true by simp [s4, s3, s2], List.length_replicate] at e5
  let s5 := sbUpd s4 18 []
  have e6 := sb_clear 19 s5
  rw [show s5 19 = List.replicate (N ^ E) true by simp [s5, s4, s3], List.length_replicate] at e6
  let s6 := sbUpd s5 19 []
  have e7 := @sb_copyWord 24 rTarget 19 21 (hneT 19 (by decide) (by decide))
    (hneT 21 (by decide) (by decide)) (by decide) s6
    (by simp [s6, s5, s4, s3, s2, s1, h21])
  have hs6_T : s6 rTarget = st rTarget := by
    dsimp only [s6, s5, s4, s3, s2, s1]
    repeat rw [sbUpd_ne _ (hneT _ (by decide) (by decide))]
  rw [hs6_T, show s6 19 = [] from sbUpd_self _ _ _, List.append_nil] at e7
  let s7 := sbUpd s6 19 (st rTarget)
  have e8 := @sb_ltLen 24 20 19 21 (by decide) (by decide) (by decide) s7
    (by simp [s7, s6, s5, s4, s3, s2, s1, h21])
  rw [show s7 20 = List.replicate B true by simp [s7, s6, s5, s4],
    show s7 19 = st rTarget from sbUpd_self _ _ _, List.length_replicate] at e8
  have hfin : sbUpd (sbUpd (sbUpd s7 20 []) 19 []) 21 [] = st := by
    funext r; dsimp only [s7, s6, s5, s4, s3, s2, s1, sbUpd]
    by_cases h21r : r = 21; · subst h21r; simp [h21]
    by_cases h20r : r = 20; · subst h20r; simp [h21r, h20]
    by_cases h19r : r = 19; · subst h19r; simp [h21r, h19]
    by_cases h18r : r = 18; · subst h18r; simp [h21r, h20r, h19r, h18]
    simp [h21r, h20r, h19r, h18r]
  rw [hfin] at e8
  have hflip : (if B < (st rTarget).length then (0 : Fin 2) else 1) =
      (if (st rTarget).length ≤ B then 1 else 0) := by
    by_cases h : (st rTarget).length ≤ B
    · have hnot : ¬(B < (st rTarget).length) := by omega
      simp [h, hnot]
    · have hlt : B < (st rTarget).length := by omega
      simp [h, hlt]
  rw [hflip] at e8
  have hN_le : N ≤ (st rY).length + 2 := by
    dsimp only [N, off]; cases plusTwo <;> simp
  exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4
    (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 e7 e8))))))) (by omega)

/-- Pure polynomial step-bound envelope for `sb_checkMonomialLen` whenever `N ≤ pktLen + 2`
and `E + 1 ≤ D`. -/
theorem mono_step_poly_base (C E N pktLen D : Nat) (hN : N ≤ pktLen + 2)
    (hD : E + 1 ≤ D) :
    let P := (pktLen + 2) ^ D
    (E + 1) * (N ^ E * (7 * N + 14) + 5) + C * (7 * N ^ E + 7) + 6 * N ^ E + 4 * (C * N ^ E) ≤
      (30 * (E + 1) + 18 * C + 20) * P := by
  intro P
  have h1P : 1 ≤ P := Nat.one_le_pow D _ (by omega)
  have hNE : N ^ E ≤ (pktLen + 2) ^ E := Nat.pow_le_pow_left hN E
  have hNE_P : N ^ E ≤ P := le_trans hNE (Nat.pow_le_pow_right (by omega) (by omega))
  have hNE1_P : N ^ E * N ≤ P := by
    calc N ^ E * N ≤ (pktLen + 2) ^ E * (pktLen + 2) := Nat.mul_le_mul hNE hN
      _ = (pktLen + 2) ^ (E + 1) := (Nat.pow_succ _ _).symm
      _ ≤ P := Nat.pow_le_pow_right (by omega) hD
  have h1 : (E + 1) * (N ^ E * (7 * N + 14) + 5) ≤ 30 * (E + 1) * P := by
    have hin : N ^ E * (7 * N + 14) + 5 ≤ 30 * P := by
      have : N ^ E * (7 * N + 14) = 7 * (N ^ E * N) + 14 * N ^ E := by ring
      omega
    calc _ ≤ (E + 1) * (30 * P) := Nat.mul_le_mul_left _ hin
      _ = 30 * (E + 1) * P := by ring
  have h2 : C * (7 * N ^ E + 7) + 4 * (C * N ^ E) ≤ 18 * C * P := by
    have hin : 7 * N ^ E + 7 + 4 * N ^ E ≤ 18 * P := by omega
    calc C * (7 * N ^ E + 7) + 4 * (C * N ^ E) = C * (7 * N ^ E + 7 + 4 * N ^ E) := by ring
      _ ≤ C * (18 * P) := Nat.mul_le_mul_left _ hin
      _ = 18 * C * P := by ring
  have hExp : (30 * (E + 1) + 18 * C + 20) * P =
      30 * (E + 1) * P + 18 * C * P + 20 * P := by ring
  omega

/-- Specialization of `mono_step_poly_base` to `N = xLen + 2` when `xLen ≤ pktLen`. -/
theorem mono_step_poly (C E xLen pktLen D : Nat) (hx : xLen ≤ pktLen)
    (hD : E + 1 ≤ D) :
    let N := xLen + 2
    let P := (pktLen + 2) ^ D
    (E + 1) * (N ^ E * (7 * N + 14) + 5) + C * (7 * N ^ E + 7) + 6 * N ^ E + 4 * (C * N ^ E) ≤
      (30 * (E + 1) + 18 * C + 20) * P :=
  mono_step_poly_base C E (xLen + 2) pktLen D (by omega) hD

end PNP.ClockedAlternationCookLevin
