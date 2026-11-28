import PNP.AC02FregeWRPBarrierCore
import PNP.AC02FregeResXorSim

/-!
# `AC⁰` vs. `AC⁰[2]` Separation, Switching Breakdown, `𝔽₂`-PC, and `WRP` Frontier Synthesis

Building on `PNP.AC02FregeWRPBarrierCore` (Gaussian-elimination `WRP`, concrete `AC⁰[2]`-Frege
soundness, `OracleCircuit.Sat`, and `ac02RefutationVerifier`) and `PNP.AC02FregeResXorSim`
(depth-`6` `AC⁰[2]`-Frege `p`-simulation of `Res(⊕)` and Tseitin / `WRP` refutations), this
module establishes the structural lower-bound separations and barrier synthesis.

## Main Components

1. **`AC⁰` vs. `AC⁰[2]` Formula Separation (`Section 4A`):**
   - Compiles XOR-free `AC02Formula n` formulas (`hasNoXor = true`) to `AC0ParityLowerBound.AC0Circuit`
     (`ac02NoXor_to_ac0Circuit`) and proves no constant-depth polynomial-size XOR-free formula
     family computes `parityAC02Formula n` (`parity_separates_ac02_from_ac0_formulas`).
2. **Random-Restriction Switching-Lemma Breakdown (`Section 4B`):**
   - Evaluates `parityAC02Formula n` under arbitrary partial restrictions `ρ`
     (`parity_under_restriction`) and proves `parity_switching_breakdown`: any consistent DNF over
     `r ≥ 1` live variables must have width `≥ r` and at least `2 ^ (r - 1)` terms.
3. **Multilinear `𝔽₂` Polynomial Calculus & `Res(⊕)` Embedding (`Section 4C`):**
   - Defines `F2PCProof`, proves soundness (`f2PC_sound`), and embeds `ParityExtendedResProof cnf`
     into bounded-degree `F2PC` (`resXor_embeds_in_f2PC`).
4. **Interpolation Barrier & Unified Synthesis (`Section 4D`):**
   - Wires feasible-interpolation circuit transfers (`ac02Frege_interpolation_transfers_circuit_lb`),
     cryptographic blockers (`ac02Frege_interpolation_blocked_by_hard_pair_or_prf`), and the unified
     frontier theorem (`ac02_wrp_frontier_synthesis`).
-/

namespace PNP.AC02FregeWRPBarrier

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.OptimalProofSystems
open PNP.ParallelKtAndWeakProofBarrier
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF

/-! ## Section 4: `AC⁰` vs. `AC⁰[2]` Separation, Switching Breakdown, `𝔽₂`-PC, and Barrier Synthesis -/

/-! ### Part A: `PARITY` in Depth-1 `AC⁰[2]` vs. `AC⁰` Formula Lower Bounds -/

/-- The `n`-variable parity formula `x₀ ⊕ x₁ ⊕ ⋯ ⊕ x_{n-1}` in `AC02Formula`. -/
def parityAC02Formula (n : Nat) : AC02Formula n :=
  .xorList ((List.finRange n).map AC02Formula.var)

private theorem maxDepth_vars_zero {n : Nat} :
    ∀ (vs : List (Fin n)), AC02Formula.depth.maxDepth (vs.map AC02Formula.var) = 0
  | [] => rfl
  | _ :: vs => by
      simp [List.map_cons, AC02Formula.depth.maxDepth, AC02Formula.depth, maxDepth_vars_zero vs]

/-- `parityAC02Formula n` has alternation depth `1`. -/
theorem parityAC02Formula_depth (n : Nat) : (parityAC02Formula n).depth = 1 := by
  dsimp only [parityAC02Formula, AC02Formula.depth]
  rw [maxDepth_vars_zero]

private theorem sumSize_vars_eq {n : Nat} :
    ∀ (vs : List (Fin n)), AC02Formula.size.sumSize (vs.map AC02Formula.var) = vs.length
  | [] => rfl
  | _ :: vs => by
      simp only [List.map_cons, AC02Formula.size.sumSize, AC02Formula.size,
        sumSize_vars_eq vs, List.length_cons]
      omega

/-- `parityAC02Formula n` has linear formula symbol size `n + 1`. -/
theorem parityAC02Formula_size (n : Nat) : (parityAC02Formula n).size = n + 1 := by
  dsimp only [parityAC02Formula, AC02Formula.size]
  rw [sumSize_vars_eq, List.length_finRange, Nat.add_comm]

private theorem evalXor_eq_xorList {n : Nat} (a : Assignment n) :
    ∀ fs : List (AC02Formula n),
      AC02Formula.eval.evalXor a fs = DAGResolutionWidthSize.xorList (AC02Formula.eval a) fs
  | [] => rfl
  | _ :: fs => by
      simp only [AC02Formula.eval.evalXor, DAGResolutionWidthSize.xorList,
        evalXor_eq_xorList a fs]

private theorem xorList_eval_var_eq_parityWord {n : Nat} (a : Assignment n) :
    ∀ (vs : List (Fin n)),
      DAGResolutionWidthSize.xorList (AC02Formula.eval a) (vs.map AC02Formula.var) =
        AC0ParityLowerBound.parityWord (vs.map a)
  | [] => rfl
  | v :: vs => by
      rw [List.map_cons, List.map_cons, DAGResolutionWidthSize.xorList,
        AC0ParityLowerBound.parityWord_cons, AC02Formula.eval,
        xorList_eval_var_eq_parityWord a vs]

/-- `parityAC02Formula n` computes `AC0ParityLowerBound.parityVec` on every assignment. -/
theorem parityAC02Formula_eval (n : Nat) (a : Assignment n) :
    (parityAC02Formula n).eval a = AC0ParityLowerBound.parityVec a := by
  dsimp only [parityAC02Formula, AC02Formula.eval, AC0ParityLowerBound.parityVec]
  rw [evalXor_eq_xorList, xorList_eval_var_eq_parityWord]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

/-- On any `n`-bit word `w`, `parityAC02Formula n` evaluates to `parityWord w`. -/
theorem parityAC02Formula_eval_word {n : Nat} {w : SATCertificate.Word} (hw : w.length = n) :
    (parityAC02Formula n).eval (ConstructiveKarpLipton.wordAssignment w) =
      AC0ParityLowerBound.parityWord w := by
  rw [parityAC02Formula_eval]
  exact AC0ParityLowerBound.parityVec_wordAssignment hw

private theorem ac0Eval_len (x : SATCertificate.Word) (gs : List AC0ParityLowerBound.AC0GateOp)
    (prev : List Bool) :
    (AC0ParityLowerBound.ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold AC0ParityLowerBound.ac0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0Eval_append (x : SATCertificate.Word)
    (gs₁ gs₂ : List AC0ParityLowerBound.AC0GateOp) (prev : List Bool) :
    AC0ParityLowerBound.ac0EvalGates x (gs₁ ++ gs₂) prev =
      AC0ParityLowerBound.ac0EvalGates x gs₂ (AC0ParityLowerBound.ac0EvalGates x gs₁ prev) := by
  unfold AC0ParityLowerBound.ac0EvalGates
  exact List.foldl_append

private theorem ac0Eval_prefix (x : SATCertificate.Word)
    (gs₁ gs₂ : List AC0ParityLowerBound.AC0GateOp) (prev : List Bool)
    (i : Nat) (hi : i < prev.length + gs₁.length) :
    OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates x (gs₁ ++ gs₂) prev) i =
      OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates x gs₁ prev) i := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, ac0Eval_append, AC0ParityLowerBound.ac0EvalGates,
        List.foldl_cons, List.foldl_nil, OracleCircuit.lookup,
        List.getElem?_append_left (by rw [ac0Eval_len, List.length_append]; omega)]
      exact ih

private theorem ac0Eval_push_last (x : SATCertificate.Word)
    (gs : List AC0ParityLowerBound.AC0GateOp) (g : AC0ParityLowerBound.AC0GateOp) :
    OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates x (gs ++ [g]) []) gs.length =
      g.eval x (AC0ParityLowerBound.ac0EvalGates x gs []) := by
  rw [ac0Eval_append, AC0ParityLowerBound.ac0EvalGates, List.foldl_cons, List.foldl_nil,
    OracleCircuit.lookup,
    List.getElem?_append_right (by rw [ac0Eval_len, List.length_nil, Nat.zero_add]),
    ac0Eval_len, List.length_nil, Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero]
  rfl

private theorem ac0Depths_len (gs : List AC0ParityLowerBound.AC0GateOp) :
    (AC0ParityLowerBound.ac0Depths gs).length = gs.length := by
  unfold AC0ParityLowerBound.ac0Depths
  suffices h : ∀ (l : List AC0ParityLowerBound.AC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [AC0ParityLowerBound.ac0GateDepth acc g]) ds).length =
        ds.length + l.length by
    have h1 := h gs []; rwa [List.length_nil, Nat.zero_add] at h1
  intro l
  induction l with
  | nil => intro ds; rfl
  | cons g gs ih =>
      intro ds
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0Depths_prefix (gs₁ gs₂ : List AC0ParityLowerBound.AC0GateOp)
    (i : Nat) (hi : i < gs₁.length) :
    (AC0ParityLowerBound.ac0Depths (gs₁ ++ gs₂)).getD i 0 =
      (AC0ParityLowerBound.ac0Depths gs₁).getD i 0 := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, AC0ParityLowerBound.ac0Depths, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change (AC0ParityLowerBound.ac0Depths (gs₁ ++ gs') ++
        [AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths (gs₁ ++ gs')) g]).getD i 0 = _
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [ac0Depths_len, List.length_append]; omega)]
      exact ih

private theorem ac0Depths_push_last (gs : List AC0ParityLowerBound.AC0GateOp)
    (g : AC0ParityLowerBound.AC0GateOp) :
    (AC0ParityLowerBound.ac0Depths (gs ++ [g])).getD gs.length 0 =
      AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths gs) g := by
  rw [AC0ParityLowerBound.ac0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (AC0ParityLowerBound.ac0Depths gs ++
    [AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths gs) g]).getD gs.length 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ac0Depths_len]),
    ac0Depths_len, Nat.sub_self, List.getElem?_cons_zero]
  rfl

private structure AC0CompileState (n maxD : Nat) where
  gates : List AC0ParityLowerBound.AC0GateOp
  wf : ∀ i < gates.length, (gates.getD i (.const false)).valid n i = true
  depthOk : ∀ i < gates.length, (AC0ParityLowerBound.ac0Depths gates).getD i 0 ≤ maxD

private theorem foldl_max_depth_getD_le (ds : List Nat) (maxD : Nat)
    (h : ∀ i < ds.length, ds.getD i 0 ≤ maxD) :
    ds.foldl max 0 ≤ maxD := by
  suffices gen : ∀ (xs : List Nat) (acc : Nat),
      acc ≤ maxD → (∀ i < xs.length, xs.getD i 0 ≤ maxD) → xs.foldl max acc ≤ maxD from
    gen ds 0 (Nat.zero_le maxD) h
  intro xs
  induction xs with
  | nil => intro acc ha _; exact ha
  | cons x xs ih =>
      intro acc ha hx
      rw [List.foldl_cons]
      refine ih (max acc x) (Nat.max_le.mpr ⟨ha, hx 0 (by simp)⟩) fun i hi => ?_
      simpa using hx (i + 1) (Nat.succ_lt_succ hi)

private theorem foldl_max_gateDepth_le (ds : List Nat) (srcs : List Nat) (k : Nat)
    (h : ∀ s ∈ srcs, ds.getD s 0 ≤ k) :
    srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ k := by
  suffices gen : ∀ (ss : List Nat) (acc : Nat),
      acc ≤ k → (∀ s ∈ ss, ds.getD s 0 ≤ k) →
      ss.foldl (fun a s => max a (ds.getD s 0)) acc ≤ k from
    gen srcs 0 (Nat.zero_le k) h
  intro ss
  induction ss with
  | nil => intro acc ha _; exact ha
  | cons s ss ih =>
      intro acc ha hs
      exact ih (max acc (ds.getD s 0)) (Nat.max_le.mpr ⟨ha, hs s List.mem_cons_self⟩)
        fun u hu => hs u (List.mem_cons_of_mem s hu)

private def compilePushGate {n maxD : Nat} (st : AC0CompileState n maxD)
    (g : AC0ParityLowerBound.AC0GateOp)
    (hg_wf : g.valid n st.gates.length = true)
    (hg_d : AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths st.gates) g ≤ maxD) :
    { p : AC0CompileState n maxD × Nat //
      p.1.gates = st.gates ++ [g] ∧ p.2 = st.gates.length } := by
  let st' : AC0CompileState n maxD :=
    { gates := st.gates ++ [g]
      wf := fun i hi => by
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < st.gates.length
        · have hget : (st.gates ++ [g]).getD i (.const false) =
              st.gates.getD i (.const false) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]; rfl
          rw [hget]; exact st.wf i hlt
        · have heq : i = st.gates.length := by omega
          subst heq
          have hget : (st.gates ++ [g]).getD st.gates.length (.const false) = g := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero]; rfl
          rw [hget]; exact hg_wf
      depthOk := fun i hi => by
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < st.gates.length
        · rw [ac0Depths_prefix _ _ _ hlt]; exact st.depthOk i hlt
        · have heq : i = st.gates.length := by omega
          subst heq
          rw [ac0Depths_push_last]; exact hg_d }
  exact ⟨(st', st.gates.length), rfl, rfl⟩

private theorem evalAnd_eq_all {n : Nat} (a : Assignment n) :
    ∀ (fs : List (AC02Formula n)), AC02Formula.eval.evalAnd a fs = fs.all (AC02Formula.eval a)
  | [] => rfl
  | f :: fs => by
      simp only [AC02Formula.eval.evalAnd, List.all_cons, evalAnd_eq_all a fs]

private theorem evalOr_eq_any {n : Nat} (a : Assignment n) :
    ∀ (fs : List (AC02Formula n)), AC02Formula.eval.evalOr a fs = fs.any (AC02Formula.eval a)
  | [] => rfl
  | f :: fs => by
      simp only [AC02Formula.eval.evalOr, List.any_cons, evalOr_eq_any a fs]

private theorem allNoXor_mem {n : Nat} :
    ∀ (fs : List (AC02Formula n)),
      AC02Formula.hasNoXor.allNoXor fs = true → ∀ f ∈ fs, f.hasNoXor = true
  | [], _, _, h => False.elim (by cases h)
  | f :: fs, hall, g, hg => by
      simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hall
      rcases List.mem_cons.mp hg with rfl | hrest
      · exact hall.1
      · exact allNoXor_mem fs hall.2 g hrest

private theorem depth_mem_le_maxDepth {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (f : AC02Formula n),
      f ∈ fs → f.depth ≤ AC02Formula.depth.maxDepth fs
  | [], _, h => False.elim (by cases h)
  | g :: gs, f, hf => by
      dsimp only [AC02Formula.depth.maxDepth]
      rcases List.mem_cons.mp hf with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (depth_mem_le_maxDepth gs f hrest) (Nat.le_max_right _ _)

mutual
  private def compileAC02Aux {n maxD : Nat} (st : AC0CompileState n maxD) :
      (φ : AC02Formula n) → φ.hasNoXor = true → φ.depth ≤ maxD →
      { p : AC0CompileState n maxD × Nat //
        (∃ ext, p.1.gates = st.gates ++ ext) ∧
        p.1.gates.length = st.gates.length + φ.size ∧
        p.2 < p.1.gates.length ∧
        (AC0ParityLowerBound.ac0Depths p.1.gates).getD p.2 0 ≤ φ.depth ∧
        ∀ w : SATCertificate.Word, w.length = n →
          OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w p.1.gates []) p.2 =
            φ.eval (ConstructiveKarpLipton.wordAssignment w) }
    | .var v, _, _ => by
        let r := compilePushGate st (.input v.val) (decide_eq_true v.isLt) (Nat.zero_le maxD)
        refine ⟨r.1, ⟨[.input v.val], r.2.1⟩, ?_, ?_, ?_, fun w _ => ?_⟩
        · rw [r.2.1, List.length_append, List.length_singleton]; rfl
        · rw [r.2.1, r.2.2, List.length_append, List.length_singleton]; omega
        · rw [r.2.1, r.2.2, ac0Depths_push_last]; exact Nat.le_refl 0
        · rw [r.2.1, r.2.2, ac0Eval_push_last]; rfl
    | .const b, _, _ => by
        let r := compilePushGate st (.const b) rfl (Nat.zero_le maxD)
        refine ⟨r.1, ⟨[.const b], r.2.1⟩, ?_, ?_, ?_, fun w _ => ?_⟩
        · rw [r.2.1, List.length_append, List.length_singleton]; rfl
        · rw [r.2.1, r.2.2, List.length_append, List.length_singleton]; omega
        · rw [r.2.1, r.2.2, ac0Depths_push_last]; exact Nat.le_refl 0
        · rw [r.2.1, r.2.2, ac0Eval_push_last]; rfl
    | .neg φ, hnox, hd => by
        let r1 := compileAC02Aux st φ hnox hd
        let r2 := compilePushGate r1.1.1 (.neg r1.1.2) (decide_eq_true r1.2.2.2.1)
          (Nat.le_trans r1.2.2.2.2.1 hd)
        refine ⟨r2.1, ?_, ?_, ?_, ?_, fun w hw => ?_⟩
        · obtain ⟨ext1, hext1⟩ := r1.2.1
          exact ⟨ext1 ++ [.neg r1.1.2], by rw [r2.2.1, hext1, List.append_assoc]⟩
        · rw [r2.2.1, List.length_append, List.length_singleton, r1.2.2.1]
          dsimp only [AC02Formula.size]; omega
        · rw [r2.2.1, r2.2.2, List.length_append, List.length_singleton]; omega
        · rw [r2.2.1, r2.2.2, ac0Depths_push_last]; exact r1.2.2.2.2.1
        · rw [r2.2.1, r2.2.2, ac0Eval_push_last]
          dsimp only [AC0ParityLowerBound.AC0GateOp.eval, AC02Formula.eval]
          rw [r1.2.2.2.2.2 w hw]
    | .andList fs, hnox, hd => by
        have hhd : ∀ f ∈ fs, f.depth ≤ maxD := fun f hf =>
          Nat.le_trans (depth_mem_le_maxDepth fs f hf) (by
            dsimp only [AC02Formula.depth] at hd; omega)
        let r1 := compileAC02List st fs hnox hhd
        have hwfG : (AC0ParityLowerBound.AC0GateOp.andGate r1.1.2).valid n r1.1.1.gates.length =
            true := by
          dsimp only [AC0ParityLowerBound.AC0GateOp.valid]
          rw [List.all_eq_true]; intro s hs
          exact decide_eq_true (r1.2.2.2.1 s hs)
        have hdg_le : AC0ParityLowerBound.ac0GateDepth
            (AC0ParityLowerBound.ac0Depths r1.1.1.gates) (.andGate r1.1.2) ≤
            (AC02Formula.andList fs).depth := by
          dsimp only [AC0ParityLowerBound.ac0GateDepth, AC02Formula.depth]
          exact Nat.add_le_add_left (foldl_max_gateDepth_le _ _ _ fun s hs => by
            obtain ⟨f, hf_mem, hf_lt, hf_d, _⟩ := r1.2.2.2.2.1 s hs
            exact Nat.le_trans hf_d (depth_mem_le_maxDepth fs f hf_mem)) 1
        let r2 := compilePushGate r1.1.1 (.andGate r1.1.2) hwfG (Nat.le_trans hdg_le hd)
        refine ⟨r2.1, ?_, ?_, ?_, ?_, fun w hw => ?_⟩
        · obtain ⟨ext1, hext1⟩ := r1.2.1
          exact ⟨ext1 ++ [.andGate r1.1.2], by rw [r2.2.1, hext1, List.append_assoc]⟩
        · rw [r2.2.1, List.length_append, List.length_singleton, r1.2.2.1]
          dsimp only [AC02Formula.size]; omega
        · rw [r2.2.1, r2.2.2, List.length_append, List.length_singleton]; omega
        · rw [r2.2.1, r2.2.2, ac0Depths_push_last]; exact hdg_le
        · rw [r2.2.1, r2.2.2, ac0Eval_push_last]
          dsimp only [AC0ParityLowerBound.AC0GateOp.eval, AC02Formula.eval]
          rw [evalAnd_eq_all]
          exact (r1.2.2.2.2.2 w hw).1
    | .orList fs, hnox, hd => by
        have hhd : ∀ f ∈ fs, f.depth ≤ maxD := fun f hf =>
          Nat.le_trans (depth_mem_le_maxDepth fs f hf) (by
            dsimp only [AC02Formula.depth] at hd; omega)
        let r1 := compileAC02List st fs hnox hhd
        have hwfG : (AC0ParityLowerBound.AC0GateOp.orGate r1.1.2).valid n r1.1.1.gates.length =
            true := by
          dsimp only [AC0ParityLowerBound.AC0GateOp.valid]
          rw [List.all_eq_true]; intro s hs
          exact decide_eq_true (r1.2.2.2.1 s hs)
        have hdg_le : AC0ParityLowerBound.ac0GateDepth
            (AC0ParityLowerBound.ac0Depths r1.1.1.gates) (.orGate r1.1.2) ≤
            (AC02Formula.orList fs).depth := by
          dsimp only [AC0ParityLowerBound.ac0GateDepth, AC02Formula.depth]
          exact Nat.add_le_add_left (foldl_max_gateDepth_le _ _ _ fun s hs => by
            obtain ⟨f, hf_mem, hf_lt, hf_d, _⟩ := r1.2.2.2.2.1 s hs
            exact Nat.le_trans hf_d (depth_mem_le_maxDepth fs f hf_mem)) 1
        let r2 := compilePushGate r1.1.1 (.orGate r1.1.2) hwfG (Nat.le_trans hdg_le hd)
        refine ⟨r2.1, ?_, ?_, ?_, ?_, fun w hw => ?_⟩
        · obtain ⟨ext1, hext1⟩ := r1.2.1
          exact ⟨ext1 ++ [.orGate r1.1.2], by rw [r2.2.1, hext1, List.append_assoc]⟩
        · rw [r2.2.1, List.length_append, List.length_singleton, r1.2.2.1]
          dsimp only [AC02Formula.size]; omega
        · rw [r2.2.1, r2.2.2, List.length_append, List.length_singleton]; omega
        · rw [r2.2.1, r2.2.2, ac0Depths_push_last]; exact hdg_le
        · rw [r2.2.1, r2.2.2, ac0Eval_push_last]
          dsimp only [AC0ParityLowerBound.AC0GateOp.eval, AC02Formula.eval]
          rw [evalOr_eq_any]
          exact (r1.2.2.2.2.2 w hw).2
    | .xorList _, hnox, _ => by cases hnox

  private def compileAC02List {n maxD : Nat} (st : AC0CompileState n maxD) :
      (fs : List (AC02Formula n)) → AC02Formula.hasNoXor.allNoXor fs = true →
      (∀ f ∈ fs, f.depth ≤ maxD) →
      { p : AC0CompileState n maxD × List Nat //
        (∃ ext, p.1.gates = st.gates ++ ext) ∧
        p.1.gates.length = st.gates.length + AC02Formula.size.sumSize fs ∧
        (∀ s ∈ p.2, s < p.1.gates.length) ∧
        (∀ s ∈ p.2, ∃ f ∈ fs, s < p.1.gates.length ∧
          (AC0ParityLowerBound.ac0Depths p.1.gates).getD s 0 ≤ f.depth ∧
          ∀ w : SATCertificate.Word, w.length = n →
            OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w p.1.gates []) s =
              f.eval (ConstructiveKarpLipton.wordAssignment w)) ∧
        ∀ w : SATCertificate.Word, w.length = n →
          p.2.all (OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w p.1.gates [])) =
            fs.all (AC02Formula.eval (ConstructiveKarpLipton.wordAssignment w)) ∧
          p.2.any (OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w p.1.gates [])) =
            fs.any (AC02Formula.eval (ConstructiveKarpLipton.wordAssignment w)) }
    | [], _, _ =>
        ⟨(st, []), ⟨[], (List.append_nil _).symm⟩, rfl,
          (fun _ h => by cases h), (fun _ h => by cases h), fun _ _ => ⟨rfl, rfl⟩⟩
    | f :: fs, hall, hhd => by
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hall
        let r1 := compileAC02Aux st f hall.1 (hhd f List.mem_cons_self)
        let r2 := compileAC02List r1.1.1 fs hall.2
          (fun g hg => hhd g (List.mem_cons_of_mem f hg))
        refine ⟨(r2.1.1, r1.1.2 :: r2.1.2), ?_, ?_, ?_, ?_, fun w hw => ?_⟩
        · obtain ⟨ext1, hext1⟩ := r1.2.1
          obtain ⟨ext2, hext2⟩ := r2.2.1
          exact ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩
        · rw [r2.2.2.1, r1.2.2.1, AC02Formula.size.sumSize, Nat.add_assoc]
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hrest
          · obtain ⟨ext2, hext2⟩ := r2.2.1
            rw [hext2, List.length_append]; omega
          · exact r2.2.2.2.1 s hrest
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hrest
          · obtain ⟨ext2, hext2⟩ := r2.2.1
            have hlt : r1.1.2 < r2.1.1.gates.length := by rw [hext2, List.length_append]; omega
            refine ⟨f, List.mem_cons_self, hlt, ?_, fun w hw => ?_⟩
            · rw [hext2, ac0Depths_prefix _ _ _ r1.2.2.2.1]; exact r1.2.2.2.2.1
            · rw [hext2, ac0Eval_prefix _ _ _ _ _ (by rw [List.length_nil, Nat.zero_add]; exact r1.2.2.2.1)]
              exact r1.2.2.2.2.2 w hw
          · obtain ⟨g, hg_mem, hg_lt, hg_d, hg_ev⟩ := r2.2.2.2.2.1 s hrest
            exact ⟨g, List.mem_cons_of_mem f hg_mem, hg_lt, hg_d, hg_ev⟩
        · obtain ⟨ext2, hext2⟩ := r2.2.1
          have hfx : OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w r2.1.1.gates []) r1.1.2 =
              f.eval (ConstructiveKarpLipton.wordAssignment w) := by
            rw [hext2, ac0Eval_prefix _ _ _ _ _ (by rw [List.length_nil, Nat.zero_add]; exact r1.2.2.2.1)]
            exact r1.2.2.2.2.2 w hw
          have htail := r2.2.2.2.2.2 w hw
          simp only [List.all_cons, List.any_cons, hfx, htail.1, htail.2, and_self]
end

/-- **XOR-Free `AC⁰` Formula Compilation (`[propext, Quot.sound]`):**
Every `AC02Formula n` with `φ.hasNoXor = true` compiles into a well-formed `AC0ParityLowerBound.AC0Circuit`
of depth at most `φ.depth`, gate count `φ.size`, and identical evaluation on all `n`-bit words. -/
def ac02NoXor_to_ac0Circuit {n : Nat} (φ : AC02Formula n) (hnox : φ.hasNoXor = true) :
    { C : AC0ParityLowerBound.AC0Circuit //
      C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ φ.depth ∧ C.gates.length = φ.size ∧
      ∀ w : SATCertificate.Word, w.length = n →
        C.eval w = φ.eval (ConstructiveKarpLipton.wordAssignment w) } := by
  let st0 : AC0CompileState n φ.depth :=
    { gates := []
      wf := fun _ h => False.elim (Nat.not_lt_zero _ h)
      depthOk := fun _ h => False.elim (Nat.not_lt_zero _ h) }
  let r := compileAC02Aux st0 φ hnox (Nat.le_refl _)
  let C : AC0ParityLowerBound.AC0Circuit :=
    { varCount := n
      gates := r.1.1.gates
      output := r.1.2 }
  refine ⟨C, ⟨r.2.2.2.1, fun i => ?_⟩, rfl, ?_, ?_, fun w hw => r.2.2.2.2.2 w hw⟩
  · have hwf := r.1.1.wf i.val i.isLt
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt] at hwf
  · dsimp only [AC0ParityLowerBound.AC0Circuit.depth, C]
    exact foldl_max_depth_getD_le _ _ fun i hi => by
      rw [ac0Depths_len] at hi
      exact r.1.1.depthOk i hi
  · rw [r.2.2.1]; exact Nat.zero_add _

/-- **Unconditional `AC⁰` vs. `AC⁰[2]` Formula Separation (`[propext, Quot.sound]`):**
No constant-depth, polynomial-size family of XOR-free `AC02Formula n` formulas (`hasNoXor = true`)
can agree with `parityAC02Formula n` (which has depth `1` and size `n + 1`) on all `n`-bit inputs. -/
theorem parity_separates_ac02_from_ac0_formulas (d A k : Nat)
    (F : (n : Nat) → AC02Formula n)
    (hnox : ∀ n, (F n).hasNoXor = true)
    (hd : ∀ n, (F n).depth ≤ d)
    (hsz : ∀ n, (F n).size ≤ A * (n + 2) ^ k) :
    (∀ n, (parityAC02Formula n).depth = 1 ∧ (parityAC02Formula n).size = n + 1) ∧
    ¬ (∀ n, ∀ w ∈ ConstructiveKarpLipton.wordsOfLen n,
        (F n).eval (ConstructiveKarpLipton.wordAssignment w) =
          (parityAC02Formula n).eval (ConstructiveKarpLipton.wordAssignment w)) := by
  refine ⟨fun n => ⟨parityAC02Formula_depth n, parityAC02Formula_size n⟩, fun hcomp => ?_⟩
  let C : Nat → AC0ParityLowerBound.AC0Circuit := fun n =>
    (ac02NoXor_to_ac0Circuit (F n) (hnox n)).1
  have hnot := AC0ParityLowerBound.parity_not_in_AC0 d A k C
    (fun n => (ac02NoXor_to_ac0Circuit (F n) (hnox n)).2.1)
    (fun n => (ac02NoXor_to_ac0Circuit (F n) (hnox n)).2.2.1)
    (fun n => Nat.le_trans (ac02NoXor_to_ac0Circuit (F n) (hnox n)).2.2.2.1 (hd n))
    (fun n => by
      rw [(ac02NoXor_to_ac0Circuit (F n) (hnox n)).2.2.2.2.1]
      exact hsz n)
  apply hnot
  intro n w hw
  have hwl : w.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
  rw [(ac02NoXor_to_ac0Circuit (F n) (hnox n)).2.2.2.2.2 w hwl,
    hcomp n w hw, parityAC02Formula_eval_word hwl]

/-! ### Part B: Partial Restrictions and Random-Restriction Switching-Lemma Breakdown -/

/-- Partial Boolean restriction fixing a subset of variables (`some b`) and leaving the rest free (`none`). -/
abbrev Restriction (n : Nat) := Fin n → Option Bool

/-- Ordered list of variables left unassigned (`none`) by restriction `ρ`. -/
def Restriction.liveVars {n : Nat} (ρ : Restriction n) : List (Fin n) :=
  (List.finRange n).filter fun i => (ρ i).isNone

/-- Apply partial restriction `ρ` syntactically to an `AC02Formula n`. -/
def Restriction.applyAC02 {n : Nat} (ρ : Restriction n) : AC02Formula n → AC02Formula n
  | .var v => match ρ v with | some b => .const b | none => .var v
  | .const b => .const b
  | .neg φ => .neg (ρ.applyAC02 φ)
  | .andList fs => .andList (applyList fs)
  | .orList fs => .orList (applyList fs)
  | .xorList fs => .xorList (applyList fs)
where
  applyList : List (AC02Formula n) → List (AC02Formula n)
    | [] => []
    | f :: fs => ρ.applyAC02 f :: applyList fs

/-- Embed a Boolean assignment `y : Fin ρ.liveVars.length → Bool` on the live variables into
`Assignment n`, filling fixed positions with `ρ`. -/
def Restriction.embed {n : Nat} (ρ : Restriction n) (y : Fin ρ.liveVars.length → Bool) :
    Assignment n := fun v =>
  match ρ v with
  | some b => b
  | none =>
      let idx := ρ.liveVars.findIdx (· == v)
      if h : idx < ρ.liveVars.length then y ⟨idx, h⟩ else false

/-- Embed a live-variable word `w` of length `ρ.liveVars.length` via `ρ`. -/
def Restriction.embedWord {n : Nat} (ρ : Restriction n) (w : SATCertificate.Word) :
    Assignment n :=
  ρ.embed (ConstructiveKarpLipton.wordAssignment w)

/-- Cumulative XOR parity of all variables fixed by `ρ`. -/
def Restriction.fixedParity {n : Nat} (ρ : Restriction n) : Bool :=
  AC0ParityLowerBound.parityWord
    (((List.finRange n).filter fun i => (ρ i).isSome).map fun i => (ρ i).getD false)

private theorem parityWord_filter_partition {α : Type} (p : α → Bool) (f : α → Bool) :
    ∀ (xs : List α),
      AC0ParityLowerBound.parityWord (xs.map f) =
        xor (AC0ParityLowerBound.parityWord ((xs.filter p).map f))
            (AC0ParityLowerBound.parityWord ((xs.filter fun a => !p a).map f))
  | [] => rfl
  | x :: xs => by
      have ih := parityWord_filter_partition p f xs
      cases hx : p x <;>
        simp [hx, AC0ParityLowerBound.parityWord_cons, ih, Bool.xor_left_comm]

private theorem findIdx_nodup_getElem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (_hnd : l.Nodup) (k : Nat) (hk : k < l.length),
      l.findIdx (· == l[k]) = k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | a :: l, hnd, 0, _ => by
      simp [List.findIdx_cons]
  | a :: l, hnd, k + 1, hk => by
      rw [List.nodup_cons] at hnd
      have hk' : k < l.length := Nat.lt_of_succ_lt_succ hk
      have hne : (a == l[k]'hk') = false := by
        rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hnd; exact hnd.1 (List.getElem_mem hk')
      simp only [List.getElem_cons_succ, List.findIdx_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Nat.succ (findIdx_nodup_getElem l hnd.2 k hk')

mutual
  private theorem applyAC02_eval_eq {n : Nat} (ρ : Restriction n) (y : Assignment n) :
      ∀ (φ : AC02Formula n),
        (ρ.applyAC02 φ).eval y =
          φ.eval (fun v => match ρ v with | some b => b | none => y v)
    | .var v => by
        dsimp only [Restriction.applyAC02, AC02Formula.eval]
        cases ρ v <;> rfl
    | .const _ => rfl
    | .neg φ => by
        dsimp only [Restriction.applyAC02, AC02Formula.eval]
        rw [applyAC02_eval_eq ρ y φ]
    | .andList fs => (applyAC02_eval_list_eq ρ y fs).1
    | .orList fs => (applyAC02_eval_list_eq ρ y fs).2.1
    | .xorList fs => (applyAC02_eval_list_eq ρ y fs).2.2

  private theorem applyAC02_eval_list_eq {n : Nat} (ρ : Restriction n) (y : Assignment n) :
      ∀ (fs : List (AC02Formula n)),
        AC02Formula.eval.evalAnd y (Restriction.applyAC02.applyList ρ fs) =
          AC02Formula.eval.evalAnd (fun v => match ρ v with | some b => b | none => y v) fs ∧
        AC02Formula.eval.evalOr y (Restriction.applyAC02.applyList ρ fs) =
          AC02Formula.eval.evalOr (fun v => match ρ v with | some b => b | none => y v) fs ∧
        AC02Formula.eval.evalXor y (Restriction.applyAC02.applyList ρ fs) =
          AC02Formula.eval.evalXor (fun v => match ρ v with | some b => b | none => y v) fs
    | [] => ⟨rfl, rfl, rfl⟩
    | f :: fs => by
        have hf := applyAC02_eval_eq ρ y f
        have ih := applyAC02_eval_list_eq ρ y fs
        simp only [Restriction.applyAC02.applyList, AC02Formula.eval.evalAnd,
          AC02Formula.eval.evalOr, AC02Formula.eval.evalXor, hf, ih.1, ih.2.1, ih.2.2,
          and_self]
end

/-- **Exact Parity Formula Evaluation Under Any Partial Restriction (`[propext, Quot.sound]`):**
Under any partial restriction `ρ`, `parityAC02Formula n` computes `ρ.fixedParity ⊕ PARITY` on the
surviving `r := ρ.liveVars.length` live variables. -/
theorem parity_under_restriction {n : Nat} (ρ : Restriction n) (w : SATCertificate.Word)
    (hw : w.length = ρ.liveVars.length) :
    (parityAC02Formula n).eval (ρ.embedWord w) =
      xor ρ.fixedParity (AC0ParityLowerBound.parityWord w) := by
  dsimp only [parityAC02Formula, AC02Formula.eval]
  rw [evalXor_eq_xorList, xorList_eval_var_eq_parityWord]
  rw [parityWord_filter_partition (fun i => (ρ i).isSome) (ρ.embedWord w) (List.finRange n)]
  have hfix : ((List.finRange n).filter fun i => (ρ i).isSome).map (ρ.embedWord w) =
      ((List.finRange n).filter fun i => (ρ i).isSome).map fun i => (ρ i).getD false := by
    apply List.map_congr_left
    intro i hi
    have his := (List.mem_filter.mp hi).2
    dsimp only [Restriction.embedWord, Restriction.embed]
    cases hρ : ρ i with
    | none => rw [hρ] at his; cases his
    | some b => rfl
  have hlive_eq : ((List.finRange n).filter fun i => !(ρ i).isSome) = ρ.liveVars := by
    dsimp only [Restriction.liveVars]
    congr 1; funext i; cases ρ i <;> rfl
  have hlive : (ρ.liveVars.map (ρ.embedWord w)) = w := by
    apply List.ext_getElem (by rw [List.length_map, hw])
    intro k hk1 hk2
    have hkl : k < ρ.liveVars.length := by rw [List.length_map] at hk1; exact hk1
    rw [List.getElem_map]
    let v := ρ.liveVars[k]'hkl
    have hv_mem : v ∈ ρ.liveVars := List.getElem_mem hkl
    have hv_none : (ρ v).isNone = true := (List.mem_filter.mp hv_mem).2
    have hnd : ρ.liveVars.Nodup := (List.nodup_finRange n).filter _
    have hfi : ρ.liveVars.findIdx (· == v) = k := findIdx_nodup_getElem ρ.liveVars hnd k hkl
    dsimp only [Restriction.embedWord, Restriction.embed]
    cases hρ : ρ v with
    | some _ => rw [hρ] at hv_none; cases hv_none
    | none =>
        dsimp only [v] at hfi
        simp only [hfi, hkl, ↓reduceDIte, ConstructiveKarpLipton.wordAssignment,
          OracleCircuit.lookup, List.getElem?_eq_getElem hk2, Option.getD_some]
  rw [hfix, hlive_eq, hlive]
  rfl

private theorem parityWord_set_zero {w : SATCertificate.Word} (hw : 1 ≤ w.length) :
    AC0ParityLowerBound.parityWord (w.set 0 (!(w.getD 0 false))) =
      !AC0ParityLowerBound.parityWord w := by
  have hw0 : w.getD 0 false = w[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [hw0]
  exact AC0ParityLowerBound.parityWord_set_not (xs := w) (i := 0) (by omega)

private theorem parityVec_flip_bit {r : Nat} (x : Fin r → Bool) (i : Fin r) :
    AC0ParityLowerBound.parityVec (fun j => if j = i then !x i else x j) =
      !AC0ParityLowerBound.parityVec x := by
  dsimp only [AC0ParityLowerBound.parityVec]
  let xs := List.ofFn x
  have hxs_len : i.val < xs.length := by dsimp only [xs]; simp
  have hset : List.ofFn (fun j : Fin r => if j = i then !x i else x j) =
      xs.set i.val (!(xs[i.val]'hxs_len)) := by
    apply List.ext_getElem (by simp [xs])
    intro k hk1 hk2
    dsimp only [xs]
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases hik : i.val = k
    · have hk_lt : k < r := by simp at hk1; exact hk1
      have hke : (⟨k, hk_lt⟩ : Fin r) = i := Fin.ext hik.symm
      simp [hik, hke]
    · have hk_lt : k < r := by simp at hk1; exact hk1
      have hkne : (⟨k, hk_lt⟩ : Fin r) ≠ i := fun h => hik (congrArg Fin.val h).symm
      simp [hik, hkne]
  rw [hset]
  exact AC0ParityLowerBound.parityWord_set_not hxs_len

private theorem missing_fin_of_len_lt {r : Nat} (vs : List (Fin r)) (hlt : vs.length < r) :
    ∃ i : Fin r, i ∉ vs := by
  cases hf : (List.finRange r).find? (fun i => !decide (i ∈ vs)) with
  | some i =>
      refine ⟨i, fun hi => ?_⟩
      have hs := List.find?_some hf
      simp [hi] at hs
  | none =>
      exfalso
      have hsub : ∀ i ∈ List.finRange r, i ∈ vs := fun i hi => by
        have hnone := List.find?_eq_none.mp hf i hi
        cases hd : decide (i ∈ vs)
        · rw [hd, Bool.not_false] at hnone; exact absurd rfl hnone
        · exact of_decide_eq_true hd
      have hle := nodup_length_le_of_subset _ _ (List.nodup_finRange r) hsub
      rw [List.length_finRange] at hle
      omega

private theorem flip0_wordAssignment {r : Nat} (hr : 1 ≤ r) (w : SATCertificate.Word)
    (hw : w.length = r) :
    ∀ l : AC0ParityLowerBound.Literal r,
      (if l.var.val = 0 then ⟨l.var, !l.pos⟩ else l).eval (ConstructiveKarpLipton.wordAssignment w) =
        l.eval (ConstructiveKarpLipton.wordAssignment (w.set 0 (!(w.getD 0 false)))) := by
  intro l
  dsimp only [AC0ParityLowerBound.Literal.eval, ConstructiveKarpLipton.wordAssignment,
    OracleCircuit.lookup]
  have hlt0 : 0 < w.length := by omega
  have hw0 : w.getD 0 false = w[0]'hlt0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt0, Option.getD_some]
  by_cases h0 : l.var.val = 0
  · simp only [h0, ↓reduceIte]
    rw [List.getElem?_set]
    simp only [hlt0, ↓reduceIte, List.getElem?_eq_getElem hlt0, Option.getD_some, hw0]
    cases l.pos <;> cases (w[0]'hlt0) <;> rfl
  · have h0s : 0 ≠ l.var.val := fun h => h0 h.symm
    simp only [h0, ↓reduceIte]
    rw [List.getElem?_set]
    simp only [h0s, ↓reduceIte]

/-- **Random-Restriction Switching-Lemma Breakdown for `AC⁰[2]` (`[propext, Quot.sound]`):**
Under *any* partial restriction `ρ` leaving `r := ρ.liveVars.length ≥ 1` variables live, any
`AC0ParityLowerBound.DNF r` agreeing with `(ρ.applyAC02 (parityAC02Formula n))` on all live words
suffers complete switching failure:
1. Every satisfied term `t ∈ F` has width at least `r` (`r ≤ t.length`); no small-width DNF
   represents the restricted parity formula.
2. `F` requires at least `2 ^ (r - 1)` terms. -/
theorem parity_switching_breakdown {n : Nat} (ρ : Restriction n)
    (hr : 1 ≤ ρ.liveVars.length)
    (F : AC0ParityLowerBound.DNF ρ.liveVars.length)
    (hagree : ∀ w : SATCertificate.Word, w.length = ρ.liveVars.length →
      F.eval (ConstructiveKarpLipton.wordAssignment w) =
        (parityAC02Formula n).eval (ρ.embedWord w)) :
    (∀ t ∈ F, ∀ x : Fin ρ.liveVars.length → Bool, t.eval x = true →
      ρ.liveVars.length ≤ t.length) ∧
    2 ^ (ρ.liveVars.length - 1) ≤ F.length := by
  let r := ρ.liveVars.length
  have hagree_vec : ∀ x : Fin r → Bool,
      F.eval x = xor ρ.fixedParity (AC0ParityLowerBound.parityVec x) := by
    intro x
    let w := List.ofFn x
    have hwl : w.length = r := List.length_ofFn
    have hwa : ConstructiveKarpLipton.wordAssignment w = x := by
      funext i
      dsimp only [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup, w]
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
      simp
    have h1 := hagree w hwl
    rw [parity_under_restriction ρ w hwl, hwa] at h1
    rw [h1, ← AC0ParityLowerBound.parityVec_wordAssignment hwl, hwa]
  refine ⟨?_, ?_⟩
  · intro t ht x htx
    by_contra hlt
    have hlt' : (t.map AC0ParityLowerBound.Literal.var).length < r := by
      rw [List.length_map]; exact Nat.lt_of_not_le hlt
    obtain ⟨i, hi_notin⟩ := missing_fin_of_len_lt (t.map AC0ParityLowerBound.Literal.var) hlt'
    let x' : Fin r → Bool := fun j => if j = i then !x i else x j
    have htx' : t.eval x' = true := by
      dsimp only [AC0ParityLowerBound.Term.eval] at htx ⊢
      rw [List.all_eq_true] at htx ⊢
      intro l hl
      have hne : l.var ≠ i := fun heq => by
        subst heq; exact hi_notin (List.mem_map.mpr ⟨l, hl, rfl⟩)
      have hlit_eq : l.eval x' = l.eval x := by
        dsimp only [AC0ParityLowerBound.Literal.eval, x']
        simp [hne]
      rw [hlit_eq]; exact htx l hl
    have hFx : F.eval x = true :=
      List.any_eq_true.mpr ⟨t, ht, htx⟩
    have hFx' : F.eval x' = true :=
      List.any_eq_true.mpr ⟨t, ht, htx'⟩
    have hv1 := hagree_vec x
    have hv2 := hagree_vec x'
    rw [hFx] at hv1
    rw [hFx'] at hv2
    have hflip := parityVec_flip_bit x i
    change AC0ParityLowerBound.parityVec x' = !AC0ParityLowerBound.parityVec x at hflip
    rw [hflip] at hv2
    cases ρ.fixedParity <;> cases AC0ParityLowerBound.parityVec x <;> simp_all
  · cases hfp : ρ.fixedParity with
    | false =>
        apply AC0ParityLowerBound.parity_dnf_requires_exp_terms hr F
        intro w hw
        have h1 := hagree w hw
        rw [parity_under_restriction ρ w hw, hfp, Bool.false_xor] at h1
        exact h1
    | true =>
        let flipLit : AC0ParityLowerBound.Literal r → AC0ParityLowerBound.Literal r :=
          fun l => if l.var.val = 0 then ⟨l.var, !l.pos⟩ else l
        let F' : AC0ParityLowerBound.DNF r := F.map (List.map flipLit)
        have hF'_len : F'.length = F.length := List.length_map _
        rw [← hF'_len]
        apply AC0ParityLowerBound.parity_dnf_requires_exp_terms hr F'
        intro w hw
        have hev_F' : F'.eval (ConstructiveKarpLipton.wordAssignment w) =
            F.eval (ConstructiveKarpLipton.wordAssignment (w.set 0 (!(w.getD 0 false)))) := by
          dsimp only [F', AC0ParityLowerBound.DNF.eval]
          rw [List.any_map]
          congr 1; funext t
          dsimp only [Function.comp_def, AC0ParityLowerBound.Term.eval]
          rw [List.all_map]
          congr 1; funext l
          exact flip0_wordAssignment hr w hw l
        rw [hev_F', hagree (w.set 0 (!(w.getD 0 false))) (by rw [List.length_set]; exact hw),
          parity_under_restriction ρ _ (by rw [List.length_set]; exact hw),
          hfp, Bool.true_xor, parityWord_set_zero (by omega), Bool.not_not]

/-! ### Part C: Multilinear `𝔽₂` Polynomial Calculus & `Res(⊕)` Degree Embedding -/

/-- Multilinear monomial over `n` Boolean variables, represented as a list of variable indices. -/
abbrev F2Monomial (n : Nat) := List (Fin n)

/-- Evaluate an `F2Monomial n` (`∏_{v ∈ m} a v`) over `𝔽₂`. -/
def F2Monomial.eval {n : Nat} (a : Assignment n) (m : F2Monomial n) : Bool :=
  m.all a

/-- Reduce `m` via `x_v^2 = x_v` into canonical strictly-increasing order inside `Fin n`. -/
def F2Monomial.reduce (n : Nat) (m : F2Monomial n) : F2Monomial n :=
  (List.finRange n).filter fun v => decide (v ∈ m)

private theorem f2Monomial_reduce_eval {n : Nat} (m : F2Monomial n) (a : Assignment n) :
    (m.reduce n).eval a = m.eval a := by
  dsimp only [F2Monomial.eval, F2Monomial.reduce]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h v hv
    exact h v (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)
  · intro h v hv
    exact h v (decide_eq_true_eq.mp (List.mem_filter.mp hv).2)

private theorem f2Monomial_reduce_length_le {n : Nat} (m : F2Monomial n) :
    (m.reduce n).length ≤ m.length := by
  dsimp only [F2Monomial.reduce]
  exact nodup_length_le_of_subset _ m ((List.nodup_finRange n).filter _) fun v hv =>
    decide_eq_true_eq.mp (List.mem_filter.mp hv).2

private theorem f2Monomial_reduce_idemp {n : Nat} (m : F2Monomial n) :
    (m.reduce n).reduce n = m.reduce n := by
  dsimp only [F2Monomial.reduce]
  apply List.filter_congr
  intro v _
  simp only [decide_eq_decide, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩

/-- Multilinear `𝔽₂` polynomial represented as a modulo-2 sum of monomials. -/
abbrev F2Poly (n : Nat) := List (F2Monomial n)

/-- Evaluate an `F2Poly n` over `𝔽₂` (`true` denotes `1`, `false` denotes `0`). -/
def F2Poly.eval {n : Nat} (a : Assignment n) (p : F2Poly n) : Bool :=
  DAGResolutionWidthSize.xorList (F2Monomial.eval a) p

/-- Syntactic degree of `p : F2Poly n` (maximum monomial length in `p`). -/
def F2Poly.deg {n : Nat} (p : F2Poly n) : Nat :=
  p.foldl (fun acc m => max acc m.length) 0

private theorem f2Poly_deg_le_of_all {n : Nat} {p : F2Poly n} {d : Nat}
    (h : ∀ m ∈ p, m.length ≤ d) : p.deg ≤ d := by
  dsimp only [F2Poly.deg]
  suffices gen : ∀ (xs : F2Poly n) (acc : Nat),
      acc ≤ d → (∀ m ∈ xs, m.length ≤ d) → xs.foldl (fun a m => max a m.length) acc ≤ d from
    gen p 0 (Nat.zero_le d) h
  intro xs
  induction xs with
  | nil => intro acc ha _; exact ha
  | cons m xs ih =>
      intro acc ha hm
      exact ih (max acc m.length) (Nat.max_le.mpr ⟨ha, hm m List.mem_cons_self⟩)
        fun m' hm' => hm m' (List.mem_cons_of_mem m hm')

private theorem mem_f2Poly_deg {n : Nat} {p : F2Poly n} {m : F2Monomial n} (hm : m ∈ p) :
    m.length ≤ p.deg := by
  dsimp only [F2Poly.deg]
  suffices gen : ∀ (xs : F2Poly n) (acc : Nat),
      acc ≤ xs.foldl (fun a t => max a t.length) acc ∧
      ∀ t ∈ xs, t.length ≤ xs.foldl (fun a t => max a t.length) acc from
    (gen p 0).2 m hm
  intro xs
  induction xs with
  | nil => intro acc; exact ⟨Nat.le_refl acc, fun _ h => by cases h⟩
  | cons t xs ih =>
      intro acc
      obtain ⟨ih1, ih2⟩ := ih (max acc t.length)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right _ _) ih1
      · exact ih2 x hrest

/-- Polynomial addition `p + q` over `𝔽₂`. -/
def F2Poly.add {n : Nat} (p q : F2Poly n) : F2Poly n := p ++ q

/-- Multiplication of `p` by monomial `m`. -/
def F2Poly.mulMono {n : Nat} (m : F2Monomial n) (p : F2Poly n) : F2Poly n :=
  p.map (m ++ ·)

/-- Polynomial multiplication `p · q` over `𝔽₂`. -/
def F2Poly.mul {n : Nat} (p q : F2Poly n) : F2Poly n :=
  p.flatMap fun m => q.mulMono m

/-- Canonicalize `p : F2Poly n` by multilinearizing each monomial (`x_v^2 = x_v`) and canceling
even-multiplicity monomials modulo `2`. -/
def F2Poly.canonical (n : Nat) (p : F2Poly n) : F2Poly n :=
  let reds := p.map (F2Monomial.reduce n)
  (dedupLits reds).filter fun m => countEq reds m % 2 == 1

private theorem f2Poly_add_eval {n : Nat} (p q : F2Poly n) (a : Assignment n) :
    (F2Poly.add p q).eval a = xor (p.eval a) (q.eval a) := by
  dsimp only [F2Poly.add, F2Poly.eval]
  induction p with
  | nil => simp [DAGResolutionWidthSize.xorList]
  | cons m p ih =>
      rw [List.cons_append, DAGResolutionWidthSize.xorList, DAGResolutionWidthSize.xorList,
        ih, Bool.xor_assoc]

private theorem f2Poly_mulMono_eval {n : Nat} (m : F2Monomial n) (p : F2Poly n) (a : Assignment n) :
    (F2Poly.mulMono m p).eval a = (m.eval a && p.eval a) := by
  dsimp only [F2Poly.mulMono, F2Poly.eval]
  induction p with
  | nil => simp [DAGResolutionWidthSize.xorList]
  | cons t p ih =>
      rw [List.map_cons, DAGResolutionWidthSize.xorList, DAGResolutionWidthSize.xorList, ih]
      have hmt : (m ++ t).eval a = (m.eval a && t.eval a) := by
        dsimp only [F2Monomial.eval]; simp
      rw [hmt]
      cases m.eval a <;> cases t.eval a <;> simp

private theorem f2Poly_mul_eval {n : Nat} (p q : F2Poly n) (a : Assignment n) :
    (F2Poly.mul p q).eval a = (p.eval a && q.eval a) := by
  dsimp only [F2Poly.mul, F2Poly.eval]
  induction p with
  | nil => simp [DAGResolutionWidthSize.xorList]
  | cons m p ih =>
      rw [List.flatMap_cons]
      change (F2Poly.add (F2Poly.mulMono m q) (F2Poly.mul p q)).eval a =
        ((m.eval a ^^ DAGResolutionWidthSize.xorList (F2Monomial.eval a) p) && q.eval a)
      rw [f2Poly_add_eval, f2Poly_mulMono_eval]
      dsimp only [F2Poly.mul, F2Poly.eval] at ih ⊢
      rw [ih]
      cases m.eval a <;> cases DAGResolutionWidthSize.xorList (F2Monomial.eval a) p <;>
        cases DAGResolutionWidthSize.xorList (F2Monomial.eval a) q <;> rfl

private theorem xorList_map_reduce_eq {n : Nat} (p : F2Poly n) (a : Assignment n) :
    DAGResolutionWidthSize.xorList (F2Monomial.eval a) (p.map (F2Monomial.reduce n)) = p.eval a := by
  dsimp only [F2Poly.eval]
  induction p with
  | nil => rfl
  | cons m p ih =>
      rw [List.map_cons, DAGResolutionWidthSize.xorList, DAGResolutionWidthSize.xorList,
        f2Monomial_reduce_eval, ih]

private theorem countEq_filter_dedup_mod2 {α : Type} [DecidableEq α] (reds : List α) :
    ∀ (xs : List α), xs.Nodup → ∀ (y : α),
      countEq (xs.filter fun m => countEq reds m % 2 == 1) y % 2 =
        if y ∈ xs then countEq reds y % 2 else 0
  | [], _, _ => by simp [countEq]
  | x :: xs, hnd, y => by
      rw [List.nodup_cons] at hnd
      have ih := countEq_filter_dedup_mod2 reds xs hnd.2 y
      rw [List.filter_cons]
      by_cases hx1 : (countEq reds x % 2 == 1) = true
      · simp only [hx1, ↓reduceIte, countEq]
        by_cases hxy : x = y
        · subst hxy
          have hy_notin : x ∉ xs := hnd.1
          have h0 : countEq (xs.filter fun m => countEq reds m % 2 == 1) x % 2 = 0 := by
            rw [ih, ite_eq_right]; intro h; exact absurd h hy_notin
          have hadd : (1 + countEq (xs.filter fun m => countEq reds m % 2 == 1) x) % 2 = 1 := by
            omega
          simp [hadd, beq_iff_eq.mp hx1]
        · simp only [hxy, ↓reduceIte, Nat.zero_add, ih, List.mem_cons]
          have hy_ne : ¬ (y = x) := fun h => hxy h.symm
          simp [hy_ne]
      · simp only [hx1, ↓reduceIte, Bool.false_eq_true, ih, List.mem_cons]
        by_cases hxy : x = y
        · subst hxy
          have hm : countEq reds x % 2 = 0 := by
            have hn1 : countEq reds x % 2 ≠ 1 := fun h => hx1 (beq_iff_eq.mpr h)
            have hlt2 := Nat.mod_lt (countEq reds x) Nat.zero_lt_two
            omega
          simp [hnd.1, hm]
        · have hy_ne : ¬ (y = x) := fun h => hxy h.symm
          simp [hy_ne]

private theorem f2Poly_canonical_eval {n : Nat} (p : F2Poly n) (a : Assignment n) :
    (p.canonical n).eval a = p.eval a := by
  dsimp only [F2Poly.canonical]
  show DAGResolutionWidthSize.xorList (F2Monomial.eval a) _ = p.eval a
  rw [← xorList_map_reduce_eq p a]
  let reds := p.map (F2Monomial.reduce n)
  apply xorList_congr_mod2 (F2Monomial.eval a) ((dedupLits reds).filter _) reds
  intro m _
  rw [countEq_filter_dedup_mod2 reds (dedupLits reds) (nodup_dedupLits reds) m]
  by_cases hm : m ∈ dedupLits reds
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have hnotin : m ∉ reds := fun hmem => hm (mem_dedupLits.mpr hmem)
    have hc0 : countEq reds m = 0 := by
      clear hm
      suffices hsuf : ∀ xs : List (F2Monomial n), m ∉ xs → countEq xs m = 0 from hsuf reds hnotin
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons r rs ih =>
          intro hnot
          rw [List.mem_cons, not_or] at hnot
          have hne : r ≠ m := fun h => hnot.1 h.symm
          simp only [countEq, hne, ↓reduceIte, Nat.zero_add]
          exact ih hnot.2
    rw [hc0]

private theorem f2Poly_canonical_deg_le {n : Nat} (p : F2Poly n) :
    (p.canonical n).deg ≤ p.deg := by
  apply f2Poly_deg_le_of_all
  intro m hm
  dsimp only [F2Poly.canonical] at hm
  have hmem := mem_dedupLits.mp (List.mem_filter.mp hm).1
  obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hmem
  rw [← ht_eq]
  exact Nat.le_trans (f2Monomial_reduce_length_le t) (mem_f2Poly_deg ht_mem)

private theorem xorList_append_gen {α : Type} (f : α → Bool) :
    ∀ (xs ys : List α),
      DAGResolutionWidthSize.xorList f (xs ++ ys) =
        xor (DAGResolutionWidthSize.xorList f xs) (DAGResolutionWidthSize.xorList f ys)
  | [], _ => by simp [DAGResolutionWidthSize.xorList]
  | x :: xs, ys => by
      simp [List.cons_append, DAGResolutionWidthSize.xorList, xorList_append_gen f xs ys]

private theorem xorList_map_gen {α β : Type} (f : β → Bool) (g : α → β) :
    ∀ (xs : List α),
      DAGResolutionWidthSize.xorList f (xs.map g) =
        DAGResolutionWidthSize.xorList (fun x => f (g x)) xs
  | [] => rfl
  | _ :: xs => by
      simp [List.map_cons, DAGResolutionWidthSize.xorList, xorList_map_gen f g xs]

private theorem xorList_all_false {α : Type} (f : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = false) → DAGResolutionWidthSize.xorList f xs = false
  | [], _ => rfl
  | x :: xs, h => by
      rw [DAGResolutionWidthSize.xorList, h x List.mem_cons_self,
        xorList_all_false f xs (fun y hy => h y (List.mem_cons_of_mem x hy))]
      rfl

private theorem xorList_xor_dist {α : Type} (g h : α → Bool) :
    ∀ (xs : List α),
      DAGResolutionWidthSize.xorList (fun x => xor (g x) (h x)) xs =
        xor (DAGResolutionWidthSize.xorList g xs) (DAGResolutionWidthSize.xorList h xs)
  | [] => rfl
  | x :: xs => by
      rw [DAGResolutionWidthSize.xorList, DAGResolutionWidthSize.xorList,
        DAGResolutionWidthSize.xorList, xorList_xor_dist g h xs]
      cases g x <;> cases h x <;> cases DAGResolutionWidthSize.xorList g xs <;>
        cases DAGResolutionWidthSize.xorList h xs <;> rfl

private theorem xorList_swap {α β : Type} (f : α → β → Bool) (xs : List α) :
    ∀ (ys : List β),
      DAGResolutionWidthSize.xorList (fun b => DAGResolutionWidthSize.xorList (fun a => f a b) xs) ys =
        DAGResolutionWidthSize.xorList (fun a => DAGResolutionWidthSize.xorList (fun b => f a b) ys) xs
  | [] => by
      symm
      exact xorList_all_false (fun _ => false) xs fun _ _ => rfl
  | y :: ys => by
      rw [DAGResolutionWidthSize.xorList, xorList_swap f xs ys, ← xorList_xor_dist]
      congr 1

private theorem xorList_const_true {α : Type} :
    ∀ (xs : List α), DAGResolutionWidthSize.xorList (fun _ => true) xs = decide (xs.length % 2 = 1)
  | [] => rfl
  | _ :: xs => by
      rw [DAGResolutionWidthSize.xorList, xorList_const_true xs, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one xs.length with h | h <;> simp [h, Nat.add_mod]

private theorem xorList_decide_eq {α : Type} [DecidableEq α] (S : α) :
    ∀ (ps : List α), ps.Nodup →
      DAGResolutionWidthSize.xorList (fun t => decide (t = S)) ps = decide (S ∈ ps)
  | [], _ => rfl
  | t :: ps, hnd => by
      rw [List.nodup_cons] at hnd
      by_cases hts : t = S
      · subst hts
        have hfalse : DAGResolutionWidthSize.xorList (fun x => decide (x = t)) ps = false :=
          xorList_all_false (fun x => decide (x = t)) ps fun x hx =>
            decide_eq_false fun hxt => hnd.1 (hxt ▸ hx)
        simp [DAGResolutionWidthSize.xorList, hfalse]
      · rw [DAGResolutionWidthSize.xorList, decide_eq_false hts, xorList_decide_eq S ps hnd.2,
          Bool.false_xor]
        simp [Ne.symm hts]

private def subAssignments {n : Nat} : List (Fin n) → List (Assignment n)
  | [] => [fun _ => false]
  | v :: vs =>
      let rest := subAssignments vs
      rest ++ rest.map fun a u => if u = v then true else a u

private theorem subAssignments_len {n : Nat} :
    ∀ (S : List (Fin n)), (subAssignments S).length = 2 ^ S.length
  | [] => rfl
  | v :: vs => by
      dsimp only [subAssignments]
      rw [List.length_append, List.length_map, subAssignments_len vs, List.length_cons,
        Nat.pow_succ]
      omega

private theorem subAssignments_support {n : Nat} :
    ∀ (S : List (Fin n)) (a : Assignment n), a ∈ subAssignments S → ∀ u ∉ S, a u = false
  | [], a, ha, u, _ => by
      obtain rfl := List.mem_singleton.mp ha; rfl
  | v :: vs, a, ha, u, hu => by
      have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
      have huvs : u ∉ vs := fun h => hu (List.mem_cons_of_mem v h)
      dsimp only [subAssignments] at ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact subAssignments_support vs a h1 u huvs
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp h2
        simp [huv, subAssignments_support vs a' ha' u huvs]

private theorem xorList_subAssignments_monomial {n : Nat} :
    ∀ (S : List (Fin n)), S.Nodup → ∀ (m : F2Monomial n),
      DAGResolutionWidthSize.xorList (fun a => m.eval a) (subAssignments S) =
        decide ((∀ u ∈ m, u ∈ S) ∧ (∀ u ∈ S, u ∈ m))
  | [], _, m => by
      dsimp only [subAssignments, DAGResolutionWidthSize.xorList]
      rw [Bool.xor_false]
      cases m with
      | nil =>
          have ht : (∀ u ∈ ([] : List (Fin n)), u ∈ ([] : List (Fin n))) ∧
              (∀ u ∈ ([] : List (Fin n)), u ∈ ([] : List (Fin n))) :=
            ⟨fun _ h => h, fun _ h => h⟩
          rw [decide_eq_true ht]; rfl
      | cons v vs =>
          have hf : ¬ ((∀ u ∈ v :: vs, u ∈ ([] : List (Fin n))) ∧
              (∀ u ∈ ([] : List (Fin n)), u ∈ v :: vs)) := by
            intro h; exact absurd (h.1 v List.mem_cons_self) (by simp)
          rw [decide_eq_false hf]; rfl
  | v :: vs, hnd, m => by
      rw [List.nodup_cons] at hnd
      dsimp only [subAssignments]
      rw [xorList_append_gen, xorList_map_gen]
      by_cases hvm : v ∈ m
      · have h1 : DAGResolutionWidthSize.xorList (fun a => m.eval a) (subAssignments vs) = false :=
          xorList_all_false (fun a => m.eval a) (subAssignments vs) fun a ha => by
            have h0 := subAssignments_support vs a ha v hnd.1
            rw [Bool.eq_false_iff]; intro hall
            change m.all a = true at hall
            have hv := List.all_eq_true.mp hall v hvm
            rw [h0] at hv; cases hv
        have hfilt : ∀ (ms : F2Monomial n) (a : Assignment n),
            F2Monomial.eval (fun u => if u = v then true else a u) ms =
              F2Monomial.eval a (ms.filter (· != v)) := by
          intro ms a
          induction ms with
          | nil => rfl
          | cons u us ih =>
              dsimp only [F2Monomial.eval] at ih ⊢
              rw [List.filter_cons, List.all_cons]
              by_cases huv : u = v
              · subst huv
                simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true, Bool.true_and]
                exact ih
              · have hb : (u != v) = true := bne_iff_ne.mpr huv
                simp only [huv, ↓reduceIte, hb, List.all_cons]
                rw [ih]
        have h2 : DAGResolutionWidthSize.xorList
              (fun a => m.eval (fun u => if u = v then true else a u)) (subAssignments vs) =
            DAGResolutionWidthSize.xorList
              (fun a => F2Monomial.eval a (m.filter (· != v))) (subAssignments vs) := by
          congr 1; funext a; exact hfilt m a
        rw [h1, Bool.false_xor, h2, xorList_subAssignments_monomial vs hnd.2 (m.filter (· != v))]
        congr 1
        apply propext
        constructor
        · intro ⟨hf1, hf2⟩
          refine ⟨fun u hu => ?_, fun u hu => ?_⟩
          · by_cases huv : u = v
            · subst huv; exact List.mem_cons_self
            · exact List.mem_cons_of_mem v (hf1 u (List.mem_filter.mpr ⟨hu, bne_iff_ne.mpr huv⟩))
          · rcases List.mem_cons.mp hu with rfl | hrest
            · exact hvm
            · exact (List.mem_filter.mp (hf2 u hrest)).1
        · intro ⟨hm1, hm2⟩
          refine ⟨fun u hu => ?_, fun u hu => ?_⟩
          · obtain ⟨hum, hne⟩ := List.mem_filter.mp hu
            rcases List.mem_cons.mp (hm1 u hum) with rfl | hrest
            · simp at hne
            · exact hrest
          · have huv : u ≠ v := fun h => hnd.1 (h ▸ hu)
            exact List.mem_filter.mpr ⟨hm2 u (List.mem_cons_of_mem v hu), bne_iff_ne.mpr huv⟩
      · have heq : (fun a => m.eval (fun u => if u = v then true else a u)) =
            (fun a => m.eval a) := by
          funext a
          have hall : ∀ (ms : F2Monomial n), (∀ u ∈ ms, u ≠ v) →
              F2Monomial.eval (fun u => if u = v then true else a u) ms = F2Monomial.eval a ms := by
            intro ms hms
            induction ms with
            | nil => rfl
            | cons u us ih =>
                have huv : u ≠ v := hms u List.mem_cons_self
                dsimp only [F2Monomial.eval] at ih ⊢
                have hite : (if u = v then true else a u) = a u := by simp [huv]
                rw [List.all_cons, List.all_cons, hite,
                  ih (fun w hw => hms w (List.mem_cons_of_mem u hw))]
          exact hall m fun u hu h => hvm (h ▸ hu)
        rw [heq, Bool.xor_self]
        symm
        rw [decide_eq_false_iff_not]
        intro h
        exact hvm (h.2 v List.mem_cons_self)

private theorem canonical_eval_true_eq_const {n : Nat} (p : F2Poly n)
    (htrue : ∀ a : Assignment n, p.eval a = true) :
    p.canonical n = [[]] := by
  have hcan_true : ∀ a : Assignment n, (p.canonical n).eval a = true := fun a => by
    rw [f2Poly_canonical_eval]; exact htrue a
  have hcan_red : ∀ m ∈ p.canonical n, m.reduce n = m := fun m hm => by
    dsimp only [F2Poly.canonical] at hm
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp (List.mem_filter.mp hm).1)
    exact f2Monomial_reduce_idemp t
  have hcan_nd : (p.canonical n).Nodup := by
    dsimp only [F2Poly.canonical]
    exact (nodup_dedupLits _).filter _
  have hmem_iff : ∀ S : F2Monomial n, S.reduce n = S → (S ∈ p.canonical n ↔ S = []) := by
    intro S hS
    have hS_nd : S.Nodup := by
      rw [← hS]; exact (List.nodup_finRange n).filter _
    have hlhs : DAGResolutionWidthSize.xorList (fun a => (p.canonical n).eval a)
        (subAssignments S) = decide (S = []) := by
      have heq : (fun a => (p.canonical n).eval a) = (fun _ => true) := funext hcan_true
      rw [heq, xorList_const_true, subAssignments_len]
      cases hS_cases : S with
      | nil => simp
      | cons hd tl =>
          have hmod : (2 ^ (hd :: tl).length) % 2 = 0 := by
            rw [List.length_cons, Nat.pow_succ, Nat.mul_mod_left]
          rw [hmod]; rfl
    have hrhs : DAGResolutionWidthSize.xorList (fun a => (p.canonical n).eval a)
        (subAssignments S) = decide (S ∈ p.canonical n) := by
      dsimp only [F2Poly.eval]
      rw [xorList_swap]
      have hcongr : DAGResolutionWidthSize.xorList
          (fun m => DAGResolutionWidthSize.xorList (fun a => m.eval a) (subAssignments S))
          (p.canonical n) =
          DAGResolutionWidthSize.xorList (fun m => decide (m = S)) (p.canonical n) := by
        clear hlhs
        have hgen : ∀ (xs : F2Poly n), (∀ m ∈ xs, m.reduce n = m) →
            DAGResolutionWidthSize.xorList
              (fun m => DAGResolutionWidthSize.xorList (fun a => m.eval a) (subAssignments S)) xs =
            DAGResolutionWidthSize.xorList (fun m => decide (m = S)) xs := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons m ms ih =>
              rw [DAGResolutionWidthSize.xorList, DAGResolutionWidthSize.xorList,
                ih (fun t ht => hxs t (List.mem_cons_of_mem m ht)),
                xorList_subAssignments_monomial S hS_nd m]
              have heq_sub : ((∀ u ∈ m, u ∈ S) ∧ (∀ u ∈ S, u ∈ m)) ↔ m = S := by
                constructor
                · intro ⟨h12, h21⟩
                  rw [← hxs m List.mem_cons_self, ← hS]
                  dsimp only [F2Monomial.reduce]
                  apply List.filter_congr
                  intro u _; simp only [decide_eq_decide]
                  exact ⟨h12 u, h21 u⟩
                · intro heq; subst heq; exact ⟨fun _ h => h, fun _ h => h⟩
              by_cases hmS : m = S
              · simp [hmS]
              · have h1 : ¬ ((∀ u ∈ m, u ∈ S) ∧ (∀ u ∈ S, u ∈ m)) := fun h => hmS (heq_sub.mp h)
                simp [hmS, h1]
        exact hgen (p.canonical n) hcan_red
      rw [hcongr, xorList_decide_eq S (p.canonical n) hcan_nd]
      exact decide_eq_decide.mpr Iff.rfl
    rw [hlhs] at hrhs
    exact (decide_eq_decide.mp hrhs).symm
  have hnil_red : F2Monomial.reduce n ([] : F2Monomial n) = [] := by
    dsimp only [F2Monomial.reduce]; simp
  have hnil_mem : [] ∈ p.canonical n := (hmem_iff [] hnil_red).mpr rfl
  cases hcan : p.canonical n with
  | nil => rw [hcan] at hnil_mem; cases hnil_mem
  | cons hd tl =>
      have hhd_mem : hd ∈ p.canonical n := by rw [hcan]; exact List.mem_cons_self
      have hhd_eq : hd = [] := (hmem_iff hd (hcan_red hd hhd_mem)).mp hhd_mem
      subst hhd_eq
      cases tl with
      | nil => rfl
      | cons hd2 tl2 =>
          have hhd2_mem : hd2 ∈ p.canonical n := by
            rw [hcan]; exact List.mem_cons_of_mem [] List.mem_cons_self
          have hhd2_eq : hd2 = [] := (hmem_iff hd2 (hcan_red hd2 hhd2_mem)).mp hhd2_mem
          rw [hcan, List.nodup_cons] at hcan_nd
          exact absurd (hhd2_eq ▸ List.mem_cons_self) hcan_nd.1

/-- Multilinear polynomial encoding the negation of literal `l` (`1 - x_v` or `x_v`). -/
def litNegPoly {n : Nat} (l : Lit n) : F2Poly n :=
  if l.sign then [[], [l.var]] else [[l.var]]

/-- Multilinear polynomial `clauseToF2Poly c` evaluating to `!(c.eval a)` over `𝔽₂`. -/
def clauseToF2Poly {n : Nat} : PigeonholeTreeResolution.Clause n → F2Poly n
  | [] => [[]]
  | l :: ls => F2Poly.mul (litNegPoly l) (clauseToF2Poly ls)

private theorem clauseToF2Poly_eval {n : Nat} (c : PigeonholeTreeResolution.Clause n)
    (a : Assignment n) : (clauseToF2Poly c).eval a = !(PigeonholeTreeResolution.Clause.eval c a) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rw [clauseToF2Poly, f2Poly_mul_eval, ih, PigeonholeTreeResolution.Clause.eval_cons]
      have hl : (litNegPoly l).eval a = !(l.eval a) := by
        dsimp only [litNegPoly, F2Poly.eval, Lit.eval]
        cases l.sign <;> simp [DAGResolutionWidthSize.xorList, F2Monomial.eval]
      rw [hl]
      cases l.eval a <;> cases PigeonholeTreeResolution.Clause.eval ls a <;> rfl

private theorem clauseToF2Poly_deg_le {n : Nat} (c : PigeonholeTreeResolution.Clause n) :
    (clauseToF2Poly c).deg ≤ c.length := by
  induction c with
  | nil =>
      apply f2Poly_deg_le_of_all
      intro m hm
      obtain rfl := List.mem_singleton.mp hm
      exact Nat.le_refl 0
  | cons l ls ih =>
      apply f2Poly_deg_le_of_all
      intro m hm
      dsimp only [clauseToF2Poly, F2Poly.mul, F2Poly.mulMono] at hm
      rw [List.mem_flatMap] at hm
      obtain ⟨m1, hm1, hm2⟩ := hm
      rw [List.mem_map] at hm2
      obtain ⟨m2, hm2_in, rfl⟩ := hm2
      have hm1_le : m1.length ≤ 1 := by
        dsimp only [litNegPoly] at hm1
        cases hs : l.sign <;> simp [hs] at hm1
        · subst hm1; exact Nat.le_refl 1
        · rcases hm1 with rfl | rfl <;> simp
      have hm2_le : m2.length ≤ ls.length := Nat.le_trans (mem_f2Poly_deg hm2_in) ih
      rw [List.length_append, List.length_cons]
      omega

/-- Sum of `clauseToF2Poly c` over `c ∈ parityClausesAux vs rhs`, evaluating to `!(⟨vs, rhs⟩.eval a)`. -/
def parityClausesPolySum {n : Nat} (vs : List (Fin n)) (rhs : Bool) : F2Poly n :=
  (DAGResolutionWidthSize.parityClausesAux vs rhs).foldl
    (fun acc c => F2Poly.add acc (clauseToF2Poly c)) []

private theorem xorList_and_left_gen {α : Type} (b : Bool) (f : α → Bool) :
    ∀ (xs : List α),
      DAGResolutionWidthSize.xorList (fun x => b && f x) xs =
        (b && DAGResolutionWidthSize.xorList f xs)
  | [] => by cases b <;> rfl
  | x :: xs => by
      simp only [DAGResolutionWidthSize.xorList, xorList_and_left_gen b f xs]
      cases b <;> cases f x <;> cases DAGResolutionWidthSize.xorList f xs <;> rfl

private theorem parityClausesAux_poly_eval {n : Nat} (a : Assignment n) :
    ∀ (vs : List (Fin n)) (rhs : Bool),
      DAGResolutionWidthSize.xorList (fun c => (clauseToF2Poly c).eval a)
        (DAGResolutionWidthSize.parityClausesAux vs rhs) =
        xor rhs (DAGResolutionWidthSize.xorList a vs)
  | [], rhs => by
      cases rhs <;>
        simp [DAGResolutionWidthSize.parityClausesAux, DAGResolutionWidthSize.xorList,
          clauseToF2Poly, F2Poly.eval, F2Monomial.eval]
  | v :: vs, rhs => by
      rw [DAGResolutionWidthSize.parityClausesAux, xorList_append_gen, xorList_map_gen,
        xorList_map_gen]
      have h1 : DAGResolutionWidthSize.xorList (fun c => (clauseToF2Poly (⟨v, false⟩ :: c)).eval a)
          (DAGResolutionWidthSize.parityClausesAux vs (!rhs)) =
          (a v && DAGResolutionWidthSize.xorList (fun c => (clauseToF2Poly c).eval a)
            (DAGResolutionWidthSize.parityClausesAux vs (!rhs))) := by
        rw [← xorList_and_left_gen (a v)]
        congr 1; funext c
        rw [clauseToF2Poly_eval, clauseToF2Poly_eval, PigeonholeTreeResolution.Clause.eval_cons]
        dsimp only [Lit.eval]
        cases a v <;> cases PigeonholeTreeResolution.Clause.eval c a <;> rfl
      have h2 : DAGResolutionWidthSize.xorList (fun c => (clauseToF2Poly (⟨v, true⟩ :: c)).eval a)
          (DAGResolutionWidthSize.parityClausesAux vs rhs) =
          (!a v && DAGResolutionWidthSize.xorList (fun c => (clauseToF2Poly c).eval a)
            (DAGResolutionWidthSize.parityClausesAux vs rhs)) := by
        rw [← xorList_and_left_gen (!a v)]
        congr 1; funext c
        rw [clauseToF2Poly_eval, clauseToF2Poly_eval, PigeonholeTreeResolution.Clause.eval_cons]
        dsimp only [Lit.eval]
        cases a v <;> cases PigeonholeTreeResolution.Clause.eval c a <;> rfl
      rw [h1, h2, parityClausesAux_poly_eval a vs (!rhs), parityClausesAux_poly_eval a vs rhs,
        DAGResolutionWidthSize.xorList]
      cases rhs <;> cases a v <;> cases DAGResolutionWidthSize.xorList a vs <;> rfl

private theorem parityClausesPolySum_eval {n : Nat} (a : Assignment n) :
    ∀ (vs : List (Fin n)) (rhs : Bool),
      (parityClausesPolySum vs rhs).eval a =
        xor rhs (DAGResolutionWidthSize.xorList a vs) := by
  have hfold : ∀ (cs : List (PigeonholeTreeResolution.Clause n)) (init : F2Poly n),
      (cs.foldl (fun acc c => F2Poly.add acc (clauseToF2Poly c)) init).eval a =
        xor (init.eval a)
          (DAGResolutionWidthSize.xorList (fun c => (clauseToF2Poly c).eval a) cs) := by
    intro cs
    induction cs with
    | nil => intro _; simp [DAGResolutionWidthSize.xorList]
    | cons c cs ih =>
        intro init
        rw [List.foldl_cons, ih, f2Poly_add_eval, DAGResolutionWidthSize.xorList, Bool.xor_assoc]
  intro vs rhs
  dsimp only [parityClausesPolySum]
  rw [hfold]
  have hnil : F2Poly.eval a ([] : F2Poly n) = false := rfl
  rw [hnil, Bool.false_xor]
  exact parityClausesAux_poly_eval a vs rhs

/-- Single derivation step in multilinear Polynomial Calculus (`F2PC`) over `𝔽₂`. -/
inductive F2PCStep (n : Nat) where
  | axiomClause (c : PigeonholeTreeResolution.Clause n)
  | add (i j : Nat)
  | mulVar (i : Nat) (v : Fin n)
  | canonical (i : Nat)
  deriving DecidableEq, Repr

/-- Polynomial derived by a single `F2PCStep n` relative to prior lines `prev`. -/
def F2PCStep.poly {n : Nat} (prev : List (F2Poly n)) : F2PCStep n → F2Poly n
  | .axiomClause c => clauseToF2Poly c
  | .add i j => (prev.getD i []).add (prev.getD j [])
  | .mulVar i v => (prev.getD i []).mulMono [v]
  | .canonical i => (prev.getD i []).canonical n

/-- Local validity checker for an `F2PCStep n`. -/
def F2PCStep.isValid {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (prev : List (F2Poly n)) : F2PCStep n → Bool
  | .axiomClause c => decide (c ∈ cnf)
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .mulVar i _ => decide (i < prev.length)
  | .canonical i => decide (i < prev.length)

/-- Execute a list of `F2PCStep n`s, accumulating all derived `F2Poly n` polynomials. -/
def f2PCRun {n : Nat} (prev : List (F2Poly n)) : List (F2PCStep n) → List (F2Poly n)
  | [] => prev
  | s :: ss => f2PCRun (prev ++ [s.poly prev]) ss

/-- Sequential validity checker for a list of `F2PCStep n`s. -/
def f2PCStepsValid {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (prev : List (F2Poly n)) : List (F2PCStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && f2PCStepsValid cnf (prev ++ [s.poly prev]) ss

/-- Concrete multilinear `𝔽₂` Polynomial Calculus (`F2PC`) CNF refutation deriving `1 = 0` (`[[]]`). -/
structure F2PCProof {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) where
  steps : List (F2PCStep n)
  valid : f2PCStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_one : (f2PCRun [] steps).getD (steps.length - 1) [] = [[]]

/-- Proof degree of an `F2PCProof` (maximum polynomial degree across all derived lines). -/
def F2PCProof.degree {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} (π : F2PCProof cnf) : Nat :=
  (f2PCRun [] π.steps).foldl (fun acc p => max acc p.deg) 0

private theorem f2PCRun_length {n : Nat} :
    ∀ (steps : List (F2PCStep n)) (prev : List (F2Poly n)),
      (f2PCRun prev steps).length = prev.length + steps.length
  | [], prev => by simp [f2PCRun]
  | s :: ss, prev => by
      rw [f2PCRun, f2PCRun_length ss (prev ++ [s.poly prev]), List.length_append,
        List.length_singleton, List.length_cons]
      omega

private theorem f2PCRun_sound {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (a : Assignment n) (ha : cnf.eval a = true) :
    ∀ (steps : List (F2PCStep n)) (prev : List (F2Poly n)),
      f2PCStepsValid cnf prev steps = true →
      (∀ p ∈ prev, p.eval a = false) →
      ∀ p ∈ f2PCRun prev steps, p.eval a = false
  | [], _, _, hprev => hprev
  | s :: ss, prev, hv, hprev => by
      dsimp only [f2PCStepsValid] at hv
      rw [Bool.and_eq_true] at hv
      have hget : ∀ idx, (prev.getD idx []).eval a = false := fun idx => by
        rw [List.getD_eq_getElem?_getD]
        cases hg : prev[idx]? with
        | none => rfl
        | some q => exact hprev q (List.mem_of_getElem? hg)
      have hnew : (s.poly prev).eval a = false := by
        cases s with
        | axiomClause c =>
            dsimp only [F2PCStep.isValid] at hv
            have hc : c ∈ cnf := of_decide_eq_true hv.1
            have hce : PigeonholeTreeResolution.Clause.eval c a = true := by
              dsimp only [PigeonholeTreeResolution.CNF.eval] at ha
              exact List.all_eq_true.mp ha c hc
            rw [F2PCStep.poly, clauseToF2Poly_eval, hce]; rfl
        | add i j =>
            rw [F2PCStep.poly, f2Poly_add_eval, hget i, hget j]; rfl
        | mulVar i v =>
            rw [F2PCStep.poly, f2Poly_mulMono_eval, hget i, Bool.and_false]
        | canonical i =>
            rw [F2PCStep.poly, f2Poly_canonical_eval, hget i]
      apply f2PCRun_sound a ha ss (prev ++ [s.poly prev]) hv.2
      intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hprev q h1
      · obtain rfl := List.mem_singleton.mp h2; exact hnew

/-- **Soundness of `F2PCProof` (`100%` `[propext, Quot.sound]`):**
Any valid `F2PCProof cnf` implies `cnf.Unsatisfiable`. -/
theorem f2PC_sound {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} (π : F2PCProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  by_contra ha
  have ha' : cnf.eval a = true := Bool.eq_true_of_not_eq_false ha
  have hlast_lt : π.steps.length - 1 < (f2PCRun [] π.steps).length := by
    rw [f2PCRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
  have hmem : ([[]] : F2Poly n) ∈ f2PCRun [] π.steps := by
    have h1 := π.last_one
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_lt, Option.getD_some] at h1
    rw [← h1]
    exact List.getElem_mem hlast_lt
  have hf := f2PCRun_sound a ha' π.steps [] π.valid (fun _ h => by cases h) _ hmem
  have ht : F2Poly.eval a ([[]] : F2Poly n) = true := rfl
  rw [hf] at ht
  cases ht

private def polyGet {n : Nat} (l : List (F2Poly n)) (i : Nat) : Option (F2Poly n) := l[i]?

private structure F2PCBuilder {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (maxDeg : Nat) where
  steps : List (F2PCStep n)
  valid : f2PCStepsValid cnf [] steps = true
  allDeg : ∀ p ∈ f2PCRun [] steps, p.deg ≤ maxDeg

private theorem f2PCRun_append {n : Nat} :
    ∀ (s1 s2 : List (F2PCStep n)) (prev : List (F2Poly n)),
      f2PCRun prev (s1 ++ s2) = f2PCRun (f2PCRun prev s1) s2
  | [], _, _ => rfl
  | s :: ss, s2, prev => by simp [List.cons_append, f2PCRun, f2PCRun_append ss s2]

private theorem f2PCStepsValid_append {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) :
    ∀ (s1 s2 : List (F2PCStep n)) (prev : List (F2Poly n)),
      f2PCStepsValid cnf prev (s1 ++ s2) =
        (f2PCStepsValid cnf prev s1 && f2PCStepsValid cnf (f2PCRun prev s1) s2)
  | [], _, _ => by simp [f2PCStepsValid, f2PCRun]
  | s :: ss, s2, prev => by
      simp [List.cons_append, f2PCStepsValid, f2PCRun, f2PCStepsValid_append cnf ss s2,
        Bool.and_assoc]

private theorem f2PCRun_prefix {n : Nat} :
    ∀ (ss : List (F2PCStep n)) (prev : List (F2Poly n)) (i : Nat),
      i < prev.length → polyGet (f2PCRun prev ss) i = polyGet prev i
  | [], _, _, _ => rfl
  | s :: ss, prev, i, hi => by
      rw [f2PCRun]
      have ih := f2PCRun_prefix ss (prev ++ [s.poly prev]) i (by simp; omega)
      dsimp only [polyGet] at ih ⊢
      rw [ih, List.getElem?_append_left hi]

private theorem f2PCRun_mono_get {n : Nat} (s1 s2 : List (F2PCStep n)) (i : Nat) (p : F2Poly n)
    (hi : polyGet (f2PCRun [] s1) i = some p) :
    polyGet (f2PCRun [] (s1 ++ s2)) i = some p := by
  have hlt : i < (f2PCRun [] s1).length := by
    dsimp only [polyGet] at hi; exact (List.getElem?_eq_some_iff.mp hi).1
  rw [f2PCRun_append, f2PCRun_prefix s2 (f2PCRun [] s1) i hlt, hi]

private theorem f2PCRun_push_get {n : Nat} (steps : List (F2PCStep n)) (s : F2PCStep n) :
    polyGet (f2PCRun [] (steps ++ [s])) (f2PCRun [] steps).length =
      some (s.poly (f2PCRun [] steps)) := by
  dsimp only [polyGet]
  rw [f2PCRun_append, f2PCRun, f2PCRun, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero]

private def F2PCBuilder.empty {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (maxDeg : Nat) :
    F2PCBuilder cnf maxDeg where
  steps := []
  valid := rfl
  allDeg := fun _ h => by cases h

private def F2PCBuilder.push {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {maxDeg : Nat}
    (b : F2PCBuilder cnf maxDeg) (s : F2PCStep n)
    (hval : s.isValid cnf (f2PCRun [] b.steps) = true)
    (hdeg : (s.poly (f2PCRun [] b.steps)).deg ≤ maxDeg) :
    { p : F2PCBuilder cnf maxDeg × Nat //
      (∃ ex, p.1.steps = b.steps ++ ex) ∧
      polyGet (f2PCRun [] p.1.steps) p.2 = some (s.poly (f2PCRun [] b.steps)) } :=
  let b' : F2PCBuilder cnf maxDeg :=
    { steps := b.steps ++ [s]
      valid := by
        rw [f2PCStepsValid_append, b.valid, Bool.true_and]
        dsimp only [f2PCStepsValid]; rw [hval, Bool.and_true]
      allDeg := fun q hq => by
        rw [f2PCRun_append, f2PCRun, f2PCRun] at hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact b.allDeg q h1
        · obtain rfl := List.mem_singleton.mp h2; exact hdeg }
  ⟨(b', (f2PCRun [] b.steps).length), ⟨[s], rfl⟩, f2PCRun_push_get b.steps s⟩

private theorem f2Poly_add_deg_le {n : Nat} (p q : F2Poly n) :
    (F2Poly.add p q).deg ≤ max p.deg q.deg := by
  apply f2Poly_deg_le_of_all
  intro m hm
  dsimp only [F2Poly.add] at hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact Nat.le_trans (mem_f2Poly_deg h1) (Nat.le_max_left _ _)
  · exact Nat.le_trans (mem_f2Poly_deg h2) (Nat.le_max_right _ _)

private theorem f2Poly_mulVar_deg_le {n : Nat} (v : Fin n) (p : F2Poly n) :
    (F2Poly.mulMono [v] p).deg ≤ p.deg + 1 := by
  apply f2Poly_deg_le_of_all
  intro m hm
  dsimp only [F2Poly.mulMono] at hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  have ht_le := mem_f2Poly_deg ht
  rw [List.length_append, List.length_singleton]
  omega

private theorem f2Poly_canonical_deg_le_n {n : Nat} (p : F2Poly n) :
    (p.canonical n).deg ≤ n := by
  apply f2Poly_deg_le_of_all
  intro m hm
  dsimp only [F2Poly.canonical] at hm
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp (List.mem_filter.mp hm).1)
  dsimp only [F2Monomial.reduce]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])

private theorem poly_canonical_eq {n : Nat} (prev : List (F2Poly n)) (j : Nat) (P : F2Poly n)
    (hj : polyGet prev j = some P) :
    (F2PCStep.canonical j).poly prev = P.canonical n := by
  dsimp only [F2PCStep.poly, polyGet] at hj ⊢
  rw [List.getD_eq_getElem?_getD, hj]; rfl

private theorem poly_mulVar_eq {n : Nat} (prev : List (F2Poly n)) (j : Nat) (v : Fin n)
    (P : F2Poly n) (hj : polyGet prev j = some P) :
    (F2PCStep.mulVar j v).poly prev = F2Poly.mulMono [v] P := by
  dsimp only [F2PCStep.poly, polyGet] at hj ⊢
  rw [List.getD_eq_getElem?_getD, hj]; rfl

private theorem poly_add_eq {n : Nat} (prev : List (F2Poly n)) (i j : Nat) (P Q : F2Poly n)
    (hi : polyGet prev i = some P) (hj : polyGet prev j = some Q) :
    (F2PCStep.add i j).poly prev = F2Poly.add P Q := by
  dsimp only [F2PCStep.poly, polyGet] at hi hj ⊢
  rw [List.getD_eq_getElem?_getD, hi, List.getD_eq_getElem?_getD, hj]; rfl

private def emitF2Canonical {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {maxDeg : Nat}
    (b : F2PCBuilder cnf maxDeg) (j : Nat) (P : F2Poly n)
    (hj : polyGet (f2PCRun [] b.steps) j = some P) (hn : n ≤ maxDeg) :
    { r : F2PCBuilder cnf maxDeg × Nat × F2Poly n //
      (∃ ex, r.1.steps = b.steps ++ ex) ∧
      polyGet (f2PCRun [] r.1.steps) r.2.1 = some r.2.2 ∧
      r.2.2 = P.canonical n ∧ r.2.2.deg ≤ n ∧ ∀ a, r.2.2.eval a = P.eval a } := by
  have hj_lt : j < (f2PCRun [] b.steps).length := by
    dsimp only [polyGet] at hj; exact (List.getElem?_eq_some_iff.mp hj).1
  have hpoly := poly_canonical_eq (f2PCRun [] b.steps) j P hj
  let r := b.push (.canonical j) (by dsimp only [F2PCStep.isValid]; exact decide_eq_true hj_lt)
    (by rw [hpoly]; exact Nat.le_trans (f2Poly_canonical_deg_le_n P) hn)
  have hget : polyGet (f2PCRun [] r.1.1.steps) r.1.2 = some (P.canonical n) := by
    rw [← hpoly]; exact r.2.2
  exact ⟨(r.1.1, r.1.2, P.canonical n), r.2.1, hget, rfl, f2Poly_canonical_deg_le_n P,
    fun a => f2Poly_canonical_eval P a⟩

private def emitMulLitNeg {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {maxDeg : Nat}
    (b : F2PCBuilder cnf maxDeg) (j : Nat) (P : F2Poly n)
    (hj : polyGet (f2PCRun [] b.steps) j = some P) (hP_deg : P.deg ≤ n)
    (l : Lit n) (hn1 : n + 1 ≤ maxDeg) :
    { r : F2PCBuilder cnf maxDeg × Nat × F2Poly n //
      (∃ ex, r.1.steps = b.steps ++ ex) ∧
      polyGet (f2PCRun [] r.1.steps) r.2.1 = some r.2.2 ∧
      r.2.2.deg ≤ n ∧ ∀ a, r.2.2.eval a = (P.eval a && !(l.eval a)) } := by
  have hj_lt : j < (f2PCRun [] b.steps).length := by
    dsimp only [polyGet] at hj; exact (List.getElem?_eq_some_iff.mp hj).1
  have hm_poly := poly_mulVar_eq (f2PCRun [] b.steps) j l.var P hj
  let r1 := b.push (.mulVar j l.var) (by dsimp only [F2PCStep.isValid]; exact decide_eq_true hj_lt)
    (by rw [hm_poly]; have := f2Poly_mulVar_deg_le l.var P; omega)
  have hr1_get : polyGet (f2PCRun [] r1.1.1.steps) r1.1.2 = some (F2Poly.mulMono [l.var] P) := by
    rw [← hm_poly]; exact r1.2.2
  cases hl : l.sign with
  | false =>
      let r2 := emitF2Canonical r1.1.1 r1.1.2 (F2Poly.mulMono [l.var] P) hr1_get (by omega)
      refine ⟨r2.1, ?_, r2.2.2.1, r2.2.2.2.2.1, fun a => ?_⟩
      · obtain ⟨ex1, hex1⟩ := r1.2.1
        obtain ⟨ex2, hex2⟩ := r2.2.1
        exact ⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩
      · rw [r2.2.2.2.2.2 a, f2Poly_mulMono_eval]
        simp only [F2Monomial.eval, List.all_cons, List.all_nil, Bool.and_true, Lit.eval, hl]
        cases a l.var <;> cases P.eval a <;> rfl
  | true =>
      have hj_r1 : polyGet (f2PCRun [] r1.1.1.steps) j = some P := by
        obtain ⟨ex1, hex1⟩ := r1.2.1; rw [hex1]; exact f2PCRun_mono_get _ ex1 j P hj
      have hj_lt1 : j < (f2PCRun [] r1.1.1.steps).length := by
        dsimp only [polyGet] at hj_r1; exact (List.getElem?_eq_some_iff.mp hj_r1).1
      have hr1_lt : r1.1.2 < (f2PCRun [] r1.1.1.steps).length := by
        dsimp only [polyGet] at hr1_get; exact (List.getElem?_eq_some_iff.mp hr1_get).1
      have ha_poly := poly_add_eq (f2PCRun [] r1.1.1.steps) j r1.1.2 P
        (F2Poly.mulMono [l.var] P) hj_r1 hr1_get
      let r2 := r1.1.1.push (.add j r1.1.2)
        (by dsimp only [F2PCStep.isValid]; simp [hj_lt1, hr1_lt])
        (by
          rw [ha_poly]
          have h1 := f2Poly_add_deg_le P (F2Poly.mulMono [l.var] P)
          have h2 := f2Poly_mulVar_deg_le l.var P
          omega)
      have hr2_get : polyGet (f2PCRun [] r2.1.1.steps) r2.1.2 =
          some (F2Poly.add P (F2Poly.mulMono [l.var] P)) := by
        rw [← ha_poly]; exact r2.2.2
      let r3 := emitF2Canonical r2.1.1 r2.1.2 _ hr2_get (by omega)
      refine ⟨r3.1, ?_, r3.2.2.1, r3.2.2.2.2.1, fun a => ?_⟩
      · obtain ⟨ex1, hex1⟩ := r1.2.1
        obtain ⟨ex2, hex2⟩ := r2.2.1
        obtain ⟨ex3, hex3⟩ := r3.2.1
        exact ⟨ex1 ++ ex2 ++ ex3, by rw [hex3, hex2, hex1]; simp only [List.append_assoc]⟩
      · rw [r3.2.2.2.2.2 a, f2Poly_add_eval, f2Poly_mulMono_eval]
        simp only [F2Monomial.eval, List.all_cons, List.all_nil, Bool.and_true, Lit.eval, hl]
        cases a l.var <;> cases P.eval a <;> rfl

private def emitMulClauseNeg {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {maxDeg : Nat} :
    ∀ (ls : PigeonholeTreeResolution.Clause n) (b : F2PCBuilder cnf maxDeg)
      (j : Nat) (P : F2Poly n),
      polyGet (f2PCRun [] b.steps) j = some P → P.deg ≤ n → n + 1 ≤ maxDeg →
      { r : F2PCBuilder cnf maxDeg × Nat × F2Poly n //
        (∃ ex, r.1.steps = b.steps ++ ex) ∧
        polyGet (f2PCRun [] r.1.steps) r.2.1 = some r.2.2 ∧
        r.2.2.deg ≤ n ∧
        ∀ a, r.2.2.eval a = (P.eval a && !(PigeonholeTreeResolution.Clause.eval ls a)) }
  | [], b, j, P, hj, hdeg, _ =>
      ⟨(b, j, P), ⟨[], (List.append_nil _).symm⟩, hj, hdeg, fun a => by
        rw [PigeonholeTreeResolution.Clause.eval_nil, Bool.not_false, Bool.and_true]⟩
  | l :: ls, b, j, P, hj, hdeg, hn1 => by
      let r1 := emitMulLitNeg b j P hj hdeg l hn1
      let r2 := emitMulClauseNeg ls r1.1.1 r1.1.2.1 r1.1.2.2 r1.2.2.1 r1.2.2.2.1 hn1
      refine ⟨r2.1, ?_, r2.2.2.1, r2.2.2.2.1, fun a => ?_⟩
      · obtain ⟨ex1, hex1⟩ := r1.2.1
        obtain ⟨ex2, hex2⟩ := r2.2.1
        exact ⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩
      · rw [r2.2.2.2.2 a, r1.2.2.2.2 a, PigeonholeTreeResolution.Clause.eval_cons]
        cases l.eval a <;> cases PigeonholeTreeResolution.Clause.eval ls a <;>
          cases P.eval a <;> rfl

private def emitParityCNF {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {maxDeg : Nat} :
    ∀ (cs : List (PigeonholeTreeResolution.Clause n)) (b : F2PCBuilder cnf maxDeg)
      (j0 : Nat) (P0 : F2Poly n),
      polyGet (f2PCRun [] b.steps) j0 = some P0 → P0.deg ≤ maxDeg →
      (∀ c ∈ cs, c ∈ cnf ∧ c.length ≤ maxDeg) →
      { r : F2PCBuilder cnf maxDeg × Nat × F2Poly n //
        (∃ ex, r.1.steps = b.steps ++ ex) ∧
        polyGet (f2PCRun [] r.1.steps) r.2.1 = some r.2.2 ∧
        ∀ a, r.2.2.eval a =
          xor (P0.eval a)
            (DAGResolutionWidthSize.xorList (fun c => (clauseToF2Poly c).eval a) cs) }
  | [], b, j0, P0, hj0, _, _ =>
      ⟨(b, j0, P0), ⟨[], (List.append_nil _).symm⟩, hj0, fun a => by
        rw [DAGResolutionWidthSize.xorList, Bool.xor_false]⟩
  | c :: cs, b, j0, P0, hj0, hP0, hcs => by
      have hc := hcs c List.mem_cons_self
      let r1 := b.push (.axiomClause c)
        (by dsimp only [F2PCStep.isValid]; exact decide_eq_true hc.1)
        (Nat.le_trans (clauseToF2Poly_deg_le c) hc.2)
      have hj0_1 : polyGet (f2PCRun [] r1.1.1.steps) j0 = some P0 := by
        obtain ⟨ex1, hex1⟩ := r1.2.1; rw [hex1]; exact f2PCRun_mono_get _ ex1 j0 P0 hj0
      have hj0_lt : j0 < (f2PCRun [] r1.1.1.steps).length := by
        dsimp only [polyGet] at hj0_1; exact (List.getElem?_eq_some_iff.mp hj0_1).1
      have hr1_lt : r1.1.2 < (f2PCRun [] r1.1.1.steps).length := by
        dsimp only [polyGet] at r1; exact (List.getElem?_eq_some_iff.mp r1.2.2).1
      have ha_poly := poly_add_eq (f2PCRun [] r1.1.1.steps) j0 r1.1.2 P0 (clauseToF2Poly c)
        hj0_1 r1.2.2
      let r2 := r1.1.1.push (.add j0 r1.1.2)
        (by dsimp only [F2PCStep.isValid]; simp [hj0_lt, hr1_lt])
        (by
          rw [ha_poly]
          exact Nat.le_trans (f2Poly_add_deg_le _ _)
            (Nat.max_le.mpr ⟨hP0, Nat.le_trans (clauseToF2Poly_deg_le c) hc.2⟩))
      have hr2_get : polyGet (f2PCRun [] r2.1.1.steps) r2.1.2 =
          some (F2Poly.add P0 (clauseToF2Poly c)) := by
        rw [← ha_poly]; exact r2.2.2
      let r3 := emitParityCNF cs r2.1.1 r2.1.2 (F2Poly.add P0 (clauseToF2Poly c)) hr2_get
        (Nat.le_trans (f2Poly_add_deg_le _ _)
          (Nat.max_le.mpr ⟨hP0, Nat.le_trans (clauseToF2Poly_deg_le c) hc.2⟩))
        (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
      refine ⟨r3.1, ?_, r3.2.2.1, fun a => ?_⟩
      · obtain ⟨ex1, hex1⟩ := r1.2.1
        obtain ⟨ex2, hex2⟩ := r2.2.1
        obtain ⟨ex3, hex3⟩ := r3.2.1
        exact ⟨ex1 ++ ex2 ++ ex3, by rw [hex3, hex2, hex1]; simp only [List.append_assoc]⟩
      · rw [r3.2.2.2 a, f2Poly_add_eval, DAGResolutionWidthSize.xorList, Bool.xor_assoc]

private def simF2LineEval {n : Nat} (l : DAGResolutionWidthSize.ProofLine n)
    (a : Assignment n) : Bool :=
  match l with
  | .inl c => !(PigeonholeTreeResolution.Clause.eval c a)
  | .inr e => !(e.eval a)

private structure SimF2State {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (maxDeg : Nat)
    (prev : List (DAGResolutionWidthSize.ProofLine n)) where
  builder : F2PCBuilder cnf maxDeg
  zeroIdx : Nat
  zeroOk : ∃ zP, polyGet (f2PCRun [] builder.steps) zeroIdx = some zP ∧
    zP.deg ≤ n ∧ ∀ a, zP.eval a = false
  lineMap : List Nat
  len_eq : lineMap.length = prev.length
  mapped : ∀ (k : Nat) (l : DAGResolutionWidthSize.ProofLine n),
    prev[k]? = some l →
    (lineMap[k]?).isSome = true ∧
    ∀ j, lineMap[k]? = some j →
      ∃ P, polyGet (f2PCRun [] builder.steps) j = some P ∧
        P.deg ≤ n ∧ ∀ a, P.eval a = simF2LineEval l a

private def simF2Lookup {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {maxDeg : Nat}
    {prev : List (DAGResolutionWidthSize.ProofLine n)}
    (st : SimF2State cnf maxDeg prev) (idx : Nat) (l : DAGResolutionWidthSize.ProofLine n)
    (hprev : prev[idx]? = some l) :
    { p : Nat × F2Poly n //
      polyGet (f2PCRun [] st.builder.steps) p.1 = some p.2 ∧
      p.2.deg ≤ n ∧ ∀ a, p.2.eval a = simF2LineEval l a } :=
  let h := st.mapped idx l hprev
  let j := (st.lineMap[idx]?).getD 0
  let P := (polyGet (f2PCRun [] st.builder.steps) j).getD []
  ⟨(j, P), by
    cases hg : st.lineMap[idx]? with
    | none => have h1 := h.1; rw [hg] at h1; cases h1
    | some j' =>
        have hj_eq : j = j' := by dsimp only [j]; rw [hg]; rfl
        rw [hj_eq]
        have hP := h.2 j' hg
        cases hp : polyGet (f2PCRun [] st.builder.steps) j' with
        | none => obtain ⟨Q, hQ, _⟩ := hP; rw [hp] at hQ; cases hQ
        | some Q =>
            have hPQ : P = Q := by dsimp only [P]; rw [hj_eq, hp]; rfl
            rw [hPQ]
            obtain ⟨Q', hQ', hdeg, hev⟩ := hP
            rw [hp] at hQ'; injection hQ' with hqq; rw [hqq]
            exact ⟨rfl, hdeg, hev⟩⟩

private def simF2ZeroLookup {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {maxDeg : Nat}
    {prev : List (DAGResolutionWidthSize.ProofLine n)} (st : SimF2State cnf maxDeg prev) :
    { p : Nat × F2Poly n //
      polyGet (f2PCRun [] st.builder.steps) p.1 = some p.2 ∧
      p.2.deg ≤ n ∧ ∀ a, p.2.eval a = false } :=
  let P := (polyGet (f2PCRun [] st.builder.steps) st.zeroIdx).getD []
  ⟨(st.zeroIdx, P), by
    cases hp : polyGet (f2PCRun [] st.builder.steps) st.zeroIdx with
    | none => obtain ⟨Q, hQ, _⟩ := st.zeroOk; rw [hp] at hQ; cases hQ
    | some Q =>
        have hPQ : P = Q := by dsimp only [P]; rw [hp]; rfl
        rw [hPQ]
        obtain ⟨Q', hQ', hdeg, hev⟩ := st.zeroOk
        rw [hp] at hQ'; injection hQ' with hqq; rw [hqq]
        exact ⟨rfl, hdeg, hev⟩⟩

private def castSimF2State {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {maxDeg : Nat}
    {p₁ p₂ : List (DAGResolutionWidthSize.ProofLine n)} (h : p₁ = p₂)
    (st : SimF2State cnf maxDeg p₁) : SimF2State cnf maxDeg p₂ where
  builder := st.builder
  zeroIdx := st.zeroIdx
  zeroOk := st.zeroOk
  lineMap := st.lineMap
  len_eq := h ▸ st.len_eq
  mapped := h ▸ st.mapped

private def simF2Extend {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {maxDeg : Nat}
    {prev : List (DAGResolutionWidthSize.ProofLine n)}
    (st : SimF2State cnf maxDeg prev) (s : DAGResolutionWidthSize.ParityExtendedStep n)
    (b' : F2PCBuilder cnf maxDeg) (jNew : Nat) (PNew : F2Poly n)
    (hex : ∃ ex, b'.steps = st.builder.steps ++ ex)
    (hjNew : polyGet (f2PCRun [] b'.steps) jNew = some PNew)
    (hdegNew : PNew.deg ≤ n)
    (hevNew : ∀ a, PNew.eval a = simF2LineEval s.line a) :
    SimF2State cnf maxDeg (prev ++ [s.line]) where
  builder := b'
  zeroIdx := st.zeroIdx
  zeroOk := by
    obtain ⟨ex, hexEq⟩ := hex
    obtain ⟨zP, hzP, hzd, hze⟩ := st.zeroOk
    exact ⟨zP, hexEq ▸ f2PCRun_mono_get _ ex _ _ hzP, hzd, hze⟩
  lineMap := st.lineMap ++ [jNew]
  len_eq := by simp [st.len_eq]
  mapped := fun k l hk => by
    by_cases hklt : k < prev.length
    · rw [List.getElem?_append_left hklt] at hk
      have hmap := st.mapped k l hk
      obtain ⟨ex, hexEq⟩ := hex
      have hklt' : k < st.lineMap.length := st.len_eq ▸ hklt
      refine ⟨?_, fun j hj => ?_⟩
      · rw [List.getElem?_append_left hklt']; exact hmap.1
      · rw [List.getElem?_append_left hklt'] at hj
        obtain ⟨P, hP, hdeg, hev⟩ := hmap.2 j hj
        exact ⟨P, hexEq ▸ f2PCRun_mono_get _ ex _ _ hP, hdeg, hev⟩
    · have hklen : k = prev.length := by
        have hlt : k < (prev ++ [s.line]).length := (List.getElem?_eq_some_iff.mp hk).1
        rw [List.length_append, List.length_singleton] at hlt; omega
      subst hklen
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] at hk
      injection hk with hleq
      rw [← hleq]
      have hge : st.lineMap.length ≤ prev.length := Nat.le_of_eq st.len_eq
      let lm := st.lineMap ++ [jNew]
      have hpos : lm[prev.length]? = some jNew := by
        dsimp only [lm]
        rw [List.getElem?_append_right hge, st.len_eq, Nat.sub_self, List.getElem?_cons_zero]
      refine ⟨by change lm[prev.length]?.isSome = true; rw [hpos]; rfl, fun j hj => ?_⟩
      change lm[prev.length]? = some j at hj
      rw [hpos] at hj; injection hj with hjeq; rw [← hjeq]
      exact ⟨PNew, hjNew, hdegNew, hevNew⟩

private def simF2Step {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (prev : List (DAGResolutionWidthSize.ProofLine n))
    (st : SimF2State cnf (max (maxCNFClauseLen cnf) (n + 1)) prev)
    (s : DAGResolutionWidthSize.ParityExtendedStep n)
    (hs : s.isValid cnf prev = true) :
    SimF2State cnf (max (maxCNFClauseLen cnf) (n + 1)) (prev ++ [s.line]) := by
  let maxDeg := max (maxCNFClauseLen cnf) (n + 1)
  cases s with
  | clauseStep ds =>
      cases ds with
      | axiomClause c =>
          have hc : c ∈ cnf := of_decide_eq_true hs
          have hcw : c.length ≤ maxDeg :=
            Nat.le_trans (length_le_maxCNFClauseLen hc) (Nat.le_max_left _ _)
          let r1 := st.builder.push (.axiomClause c) hs
            (Nat.le_trans (clauseToF2Poly_deg_le c) hcw)
          let r2 := emitF2Canonical r1.1.1 r1.1.2 (clauseToF2Poly c) r1.2.2
            (Nat.le_trans (Nat.le_succ n) (Nat.le_max_right _ _))
          have hex : ∃ ex, r2.1.1.steps = st.builder.steps ++ ex := by
            obtain ⟨ex1, hex1⟩ := r1.2.1; obtain ⟨ex2, hex2⟩ := r2.2.1
            exact ⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩
          exact simF2Extend st (.clauseStep (.axiomClause c)) r2.1.1 r2.1.2.1 r2.1.2.2 hex
            r2.2.2.1 r2.2.2.2.2.1 fun a => by
              rw [r2.2.2.2.2.2 a, clauseToF2Poly_eval]; rfl
      | weaken idx c =>
          dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
          cases hprev : prev[idx]? with
          | none => rw [hprev] at hs; cases hs
          | some l0 =>
              rw [hprev] at hs
              cases l0 with
              | inr _ => cases hs
              | inl c0 =>
                  have hsub : ∀ lt ∈ c0, lt ∈ c := fun lt hlt =>
                    decide_eq_true_eq.mp (List.all_eq_true.mp hs lt hlt)
                  let p0 := simF2Lookup st idx (.inl c0) hprev
                  let r := emitMulClauseNeg c st.builder p0.1.1 p0.1.2 p0.2.1 p0.2.2.1
                    (Nat.le_max_right _ _)
                  exact simF2Extend st (.clauseStep (.weaken idx c)) r.1.1 r.1.2.1 r.1.2.2 r.2.1
                    r.2.2.1 r.2.2.2.1 fun a => by
                      rw [r.2.2.2.2 a, p0.2.2.2 a]
                      dsimp only [simF2LineEval,
                        DAGResolutionWidthSize.ParityExtendedStep.line,
                        DAGResolutionWidthSize.DAGResStep.clause]
                      cases hc0 : PigeonholeTreeResolution.Clause.eval c0 a with
                      | false => simp
                      | true =>
                          dsimp only [PigeonholeTreeResolution.Clause.eval] at hc0 ⊢
                          rw [List.any_eq_true] at hc0
                          obtain ⟨lt, hlt, hlte⟩ := hc0
                          have hce : (c.any fun l => l.eval a) = true :=
                            List.any_eq_true.mpr ⟨lt, hsub lt hlt, hlte⟩
                          rw [hce]; rfl
      | resolve v iL iR c =>
          dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
          cases hiL : prev[iL]? with
          | none => rw [hiL] at hs; cases hs
          | some lL =>
              cases lL with
              | inr _ => rw [hiL] at hs; cases hs
              | inl cL =>
                  cases hiR : prev[iR]? with
                  | none => rw [hiL, hiR] at hs; cases hs
                  | some lR =>
                      rw [hiL, hiR] at hs
                      cases lR with
                      | inr _ => cases hs
                      | inl cR =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                            Bool.or_eq_true] at hs
                          by_cases hL : ⟨v, true⟩ ∈ cL
                          · by_cases hR : ⟨v, false⟩ ∈ cR
                            · let pL := simF2Lookup st iL (.inl cL) hiL
                              let r1 := emitMulClauseNeg c st.builder pL.1.1 pL.1.2
                                pL.2.1 pL.2.2.1 (Nat.le_max_right _ _)
                              let pR := simF2Lookup st iR (.inl cR) hiR
                              have hpR1 : polyGet (f2PCRun [] r1.1.1.steps) pR.1.1 =
                                  some pR.1.2 := by
                                obtain ⟨ex1, hex1⟩ := r1.2.1
                                rw [hex1]; exact f2PCRun_mono_get _ ex1 _ _ pR.2.1
                              let r2 := emitMulClauseNeg c r1.1.1 pR.1.1 pR.1.2 hpR1
                                pR.2.2.1 (Nat.le_max_right _ _)
                              have hr1_2 : polyGet (f2PCRun [] r2.1.1.steps) r1.1.2.1 =
                                  some r1.1.2.2 := by
                                obtain ⟨ex2, hex2⟩ := r2.2.1
                                rw [hex2]; exact f2PCRun_mono_get _ ex2 _ _ r1.2.2.1
                              have hlt1 : r1.1.2.1 < (f2PCRun [] r2.1.1.steps).length := by
                                dsimp only [polyGet] at hr1_2
                                exact (List.getElem?_eq_some_iff.mp hr1_2).1
                              have hlt2 : r2.1.2.1 < (f2PCRun [] r2.1.1.steps).length := by
                                have h2g := r2.2.2.1; dsimp only [polyGet] at h2g
                                exact (List.getElem?_eq_some_iff.mp h2g).1
                              have hadd_poly := poly_add_eq (f2PCRun [] r2.1.1.steps)
                                r1.1.2.1 r2.1.2.1 r1.1.2.2 r2.1.2.2 hr1_2 r2.2.2.1
                              let r3 := r2.1.1.push (.add r1.1.2.1 r2.1.2.1)
                                (by dsimp only [F2PCStep.isValid]; simp [hlt1, hlt2])
                                (by
                                  rw [hadd_poly]
                                  exact Nat.le_trans (f2Poly_add_deg_le _ _)
                                    (Nat.le_trans (Nat.max_le.mpr ⟨r1.2.2.2.1, r2.2.2.2.1⟩)
                                      (Nat.le_trans (Nat.le_succ n) (Nat.le_max_right _ _))))
                              have hex : ∃ ex, r3.1.1.steps = st.builder.steps ++ ex := by
                                obtain ⟨ex1, hex1⟩ := r1.2.1
                                obtain ⟨ex2, hex2⟩ := r2.2.1
                                obtain ⟨ex3, hex3⟩ := r3.2.1
                                exact ⟨ex1 ++ ex2 ++ ex3,
                                  by rw [hex3, hex2, hex1]; simp only [List.append_assoc]⟩
                              have hr3_get : polyGet (f2PCRun [] r3.1.1.steps) r3.1.2 =
                                  some (F2Poly.add r1.1.2.2 r2.1.2.2) := by
                                rw [← hadd_poly]; exact r3.2.2
                              have hadd_deg : (F2Poly.add r1.1.2.2 r2.1.2.2).deg ≤ n :=
                                Nat.le_trans (f2Poly_add_deg_le _ _)
                                  (Nat.max_le.mpr ⟨r1.2.2.2.1, r2.2.2.2.1⟩)
                              exact simF2Extend st (.clauseStep (.resolve v iL iR c))
                                r3.1.1 r3.1.2 (F2Poly.add r1.1.2.2 r2.1.2.2) hex hr3_get hadd_deg
                                fun a => by
                                  rw [f2Poly_add_eval, r1.2.2.2.2 a, r2.2.2.2.2 a,
                                    pL.2.2.2 a, pR.2.2.2 a]
                                  dsimp only [simF2LineEval,
                                    DAGResolutionWidthSize.ParityExtendedStep.line,
                                    DAGResolutionWidthSize.DAGResStep.clause]
                                  cases hc_ev : PigeonholeTreeResolution.Clause.eval c a with
                                  | true => simp
                                  | false =>
                                      have hcL_ev : PigeonholeTreeResolution.Clause.eval cL a =
                                          a v := by
                                        cases hav : a v with
                                        | true =>
                                            dsimp only [PigeonholeTreeResolution.Clause.eval]
                                            exact List.any_eq_true.mpr
                                              ⟨⟨v, true⟩, hL, by simp [Lit.eval, hav]⟩
                                        | false =>
                                            rw [Bool.eq_false_iff]; intro ht
                                            dsimp only [PigeonholeTreeResolution.Clause.eval] at ht
                                            obtain ⟨lt, hlt, hlt_ev⟩ := List.any_eq_true.mp ht
                                            rcases hs.1.2 lt hlt with rfl | hlc
                                            · simp [Lit.eval, hav] at hlt_ev
                                            · have hexc : PigeonholeTreeResolution.Clause.eval c a =
                                                  true := List.any_eq_true.mpr ⟨lt, hlc, hlt_ev⟩
                                              rw [hexc] at hc_ev; cases hc_ev
                                      have hcR_ev : PigeonholeTreeResolution.Clause.eval cR a =
                                          !(a v) := by
                                        cases hav : a v with
                                        | false =>
                                            dsimp only [PigeonholeTreeResolution.Clause.eval]
                                            exact List.any_eq_true.mpr
                                              ⟨⟨v, false⟩, hR, by simp [Lit.eval, hav]⟩
                                        | true =>
                                            change PigeonholeTreeResolution.Clause.eval cR a = false
                                            rw [Bool.eq_false_iff]; intro ht
                                            dsimp only [PigeonholeTreeResolution.Clause.eval] at ht
                                            obtain ⟨lt, hlt, hlt_ev⟩ := List.any_eq_true.mp ht
                                            rcases hs.2 lt hlt with rfl | hlc
                                            · simp [Lit.eval, hav] at hlt_ev
                                            · have hexc : PigeonholeTreeResolution.Clause.eval c a =
                                                  true := List.any_eq_true.mpr ⟨lt, hlc, hlt_ev⟩
                                              rw [hexc] at hc_ev; cases hc_ev
                                      rw [hcL_ev, hcR_ev]
                                      cases a v <;> rfl
                            · let pR := simF2Lookup st iR (.inl cR) hiR
                              let r := emitMulClauseNeg c st.builder pR.1.1 pR.1.2 pR.2.1 pR.2.2.1
                                (Nat.le_max_right _ _)
                              exact simF2Extend st (.clauseStep (.resolve v iL iR c))
                                r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 r.2.2.2.1 fun a => by
                                  rw [r.2.2.2.2 a, pR.2.2.2 a]
                                  dsimp only [simF2LineEval,
                                    DAGResolutionWidthSize.ParityExtendedStep.line,
                                    DAGResolutionWidthSize.DAGResStep.clause]
                                  cases hcR : PigeonholeTreeResolution.Clause.eval cR a with
                                  | false => simp
                                  | true =>
                                      dsimp only [PigeonholeTreeResolution.Clause.eval] at hcR ⊢
                                      obtain ⟨lt, hlt, hlt_ev⟩ := List.any_eq_true.mp hcR
                                      rcases hs.2 lt hlt with rfl | hlc
                                      · exact absurd hlt hR
                                      · have hce : c.any (fun l => l.eval a) = true :=
                                          List.any_eq_true.mpr ⟨lt, hlc, hlt_ev⟩
                                        rw [hce]; rfl
                          · let pL := simF2Lookup st iL (.inl cL) hiL
                            let r := emitMulClauseNeg c st.builder pL.1.1 pL.1.2 pL.2.1 pL.2.2.1
                              (Nat.le_max_right _ _)
                            exact simF2Extend st (.clauseStep (.resolve v iL iR c))
                              r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 r.2.2.2.1 fun a => by
                                rw [r.2.2.2.2 a, pL.2.2.2 a]
                                dsimp only [simF2LineEval,
                                  DAGResolutionWidthSize.ParityExtendedStep.line,
                                  DAGResolutionWidthSize.DAGResStep.clause]
                                cases hcL : PigeonholeTreeResolution.Clause.eval cL a with
                                | false => simp
                                | true =>
                                    dsimp only [PigeonholeTreeResolution.Clause.eval] at hcL ⊢
                                    obtain ⟨lt, hlt, hlt_ev⟩ := List.any_eq_true.mp hcL
                                    rcases hs.1.2 lt hlt with rfl | hlc
                                    · exact absurd hlt hL
                                    · have hce : c.any (fun l => l.eval a) = true :=
                                        List.any_eq_true.mpr ⟨lt, hlc, hlt_ev⟩
                                      rw [hce]; rfl
  | parityFromCNF vs rhs =>
      dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
      have hvs_len : vs.length ≤ maxCNFClauseLen cnf := parityCNF_len_le_maxCNFClauseLen hs
      let z := simF2ZeroLookup st
      let r1 := emitParityCNF (DAGResolutionWidthSize.parityClausesAux vs rhs) st.builder
        z.1.1 z.1.2 z.2.1 (Nat.le_trans z.2.2.1 (Nat.le_trans (Nat.le_succ n) (Nat.le_max_right _ _)))
        fun c hc =>
          ⟨decide_eq_true_eq.mp (List.all_eq_true.mp hs c hc),
           Nat.le_trans (parityClausesAux_len_le vs rhs c hc)
             (Nat.le_trans hvs_len (Nat.le_max_left _ _))⟩
      let r2 := emitF2Canonical r1.1.1 r1.1.2.1 r1.1.2.2 r1.2.2.1
        (Nat.le_trans (Nat.le_succ n) (Nat.le_max_right _ _))
      have hex : ∃ ex, r2.1.1.steps = st.builder.steps ++ ex := by
        obtain ⟨ex1, hex1⟩ := r1.2.1; obtain ⟨ex2, hex2⟩ := r2.2.1
        exact ⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩
      exact simF2Extend st (.parityFromCNF vs rhs) r2.1.1 r2.1.2.1 r2.1.2.2 hex
        r2.2.2.1 r2.2.2.2.2.1 fun a => by
          rw [r2.2.2.2.2.2 a, r1.2.2.2 a, z.2.2.2 a, Bool.false_xor,
            parityClausesAux_poly_eval a vs rhs]
          dsimp only [simF2LineEval, DAGResolutionWidthSize.ParityExtendedStep.line,
            DAGResolutionWidthSize.XorConstraint.eval]
          cases rhs <;> cases DAGResolutionWidthSize.xorList a vs <;> rfl
  | parityAdd i j vs rhs =>
      dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some l1 =>
          cases l1 with
          | inl _ => rw [hi] at hs; cases hs
          | inr e1 =>
              cases hj : prev[j]? with
              | none => rw [hi, hj] at hs; cases hs
              | some l2 =>
                  rw [hi, hj] at hs
                  cases l2 with
                  | inl _ => cases hs
                  | inr e2 =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
                      let p1 := simF2Lookup st i (.inr e1) hi
                      let p2 := simF2Lookup st j (.inr e2) hj
                      have hlt1 : p1.1.1 < (f2PCRun [] st.builder.steps).length := by
                        have h1g := p1.2.1; dsimp only [polyGet] at h1g
                        exact (List.getElem?_eq_some_iff.mp h1g).1
                      have hlt2 : p2.1.1 < (f2PCRun [] st.builder.steps).length := by
                        have h2g := p2.2.1; dsimp only [polyGet] at h2g
                        exact (List.getElem?_eq_some_iff.mp h2g).1
                      have hadd_poly := poly_add_eq (f2PCRun [] st.builder.steps) p1.1.1 p2.1.1
                        p1.1.2 p2.1.2 p1.2.1 p2.2.1
                      have hadd_deg : (F2Poly.add p1.1.2 p2.1.2).deg ≤ n :=
                        Nat.le_trans (f2Poly_add_deg_le _ _)
                          (Nat.max_le.mpr ⟨p1.2.2.1, p2.2.2.1⟩)
                      let r := st.builder.push (.add p1.1.1 p2.1.1)
                        (by dsimp only [F2PCStep.isValid]; simp [hlt1, hlt2])
                        (by
                          rw [hadd_poly]
                          exact Nat.le_trans hadd_deg
                            (Nat.le_trans (Nat.le_succ n) (Nat.le_max_right _ _)))
                      have hr_get : polyGet (f2PCRun [] r.1.1.steps) r.1.2 =
                          some (F2Poly.add p1.1.2 p2.1.2) := by
                        rw [← hadd_poly]; exact r.2.2
                      exact simF2Extend st (.parityAdd i j vs rhs) r.1.1 r.1.2
                        (F2Poly.add p1.1.2 p2.1.2) r.2.1 hr_get hadd_deg fun a => by
                          rw [f2Poly_add_eval, p1.2.2.2 a, p2.2.2.2 a]
                          have hxor : DAGResolutionWidthSize.xorList a vs =
                              xor (DAGResolutionWidthSize.xorList a e1.vars)
                                (DAGResolutionWidthSize.xorList a e2.vars) := by
                            rw [← xorList_append_gen a e1.vars e2.vars]
                            exact xorList_congr_mod2 a vs (e1.vars ++ e2.vars) fun v _ => by
                              rw [hs.1]; exact parityCancel_count_mod2 (e1.vars ++ e2.vars) v
                          dsimp only [simF2LineEval, DAGResolutionWidthSize.ParityExtendedStep.line,
                            DAGResolutionWidthSize.XorConstraint.eval]
                          rw [hxor, hs.2]
                          cases e1.rhs <;> cases e2.rhs <;>
                            cases DAGResolutionWidthSize.xorList a e1.vars <;>
                            cases DAGResolutionWidthSize.xorList a e2.vars <;> rfl
  | contraFromXor i =>
      dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some l =>
          rw [hi] at hs
          cases l with
          | inl _ => cases hs
          | inr e =>
              have he : e = ⟨[], true⟩ := decide_eq_true_eq.mp hs
              let p := simF2Lookup st i (.inr e) hi
              let r := emitF2Canonical st.builder p.1.1 p.1.2 p.2.1
                (Nat.le_trans (Nat.le_succ n) (Nat.le_max_right _ _))
              exact simF2Extend st (.contraFromXor i) r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1
                r.2.2.2.2.1 fun a => by
                  rw [r.2.2.2.2.2 a, p.2.2.2 a, he]
                  rfl

private def simF2Steps {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} :
    ∀ (steps : List (DAGResolutionWidthSize.ParityExtendedStep n))
      (prev : List (DAGResolutionWidthSize.ProofLine n)),
      SimF2State cnf (max (maxCNFClauseLen cnf) (n + 1)) prev →
      DAGResolutionWidthSize.parityExtStepsValid cnf prev steps = true →
      SimF2State cnf (max (maxCNFClauseLen cnf) (n + 1))
        (prev ++ steps.map DAGResolutionWidthSize.ParityExtendedStep.line)
  | [], prev, st, _ => by rw [List.map_nil, List.append_nil]; exact st
  | s :: ss, prev, st, hval => by
      dsimp only [DAGResolutionWidthSize.parityExtStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have heq : prev ++ [s.line] ++ ss.map DAGResolutionWidthSize.ParityExtendedStep.line =
          prev ++ (s :: ss).map DAGResolutionWidthSize.ParityExtendedStep.line := by
        simp [List.map_cons, List.append_assoc]
      exact castSimF2State heq
        (simF2Steps ss (prev ++ [s.line]) (simF2Step prev st s hval.1) hval.2)

private theorem foldl_max_deg_le {n : Nat} (ps : List (F2Poly n)) (D : Nat)
    (h : ∀ p ∈ ps, p.deg ≤ D) :
    ps.foldl (fun acc p => max acc p.deg) 0 ≤ D := by
  suffices gen : ∀ (xs : List (F2Poly n)) (acc : Nat),
      acc ≤ D → (∀ p ∈ xs, p.deg ≤ D) → xs.foldl (fun a p => max a p.deg) acc ≤ D from
    gen ps 0 (Nat.zero_le D) h
  intro xs
  induction xs with
  | nil => intro acc ha _; exact ha
  | cons p xs ih =>
      intro acc ha hp
      exact ih (max acc p.deg) (Nat.max_le.mpr ⟨ha, hp p List.mem_cons_self⟩)
        fun q hq => hp q (List.mem_cons_of_mem p hq)

/-- **`Res(⊕)` → Bounded-Degree `F2PC` Embedding (`[propext, Quot.sound]`):**
Every `ParityExtendedResProof cnf` over `n` variables embeds into a valid `F2PCProof cnf` of
polynomial calculus degree at most `max (maxCNFClauseLen cnf) (n + 1)`. -/
theorem resXor_embeds_in_f2PC {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π : DAGResolutionWidthSize.ParityExtendedResProof cnf) :
    ∃ π' : F2PCProof cnf,
      π'.degree ≤ max (maxCNFClauseLen cnf) (n + 1) := by
  have hcnf_ne : cnf ≠ [] := by
    intro hnil
    have hu := (DAGResolutionWidthSize.parityExtended_sound π).1 (fun _ => false)
    rw [hnil] at hu
    cases hu
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ ∈ cnf := by
    cases hcnf : cnf with
    | nil => exact False.elim (hcnf_ne hcnf)
    | cons c cs => exact ⟨c, List.mem_cons_self⟩
  let maxDeg := max (maxCNFClauseLen cnf) (n + 1)
  have hc₀_deg : (clauseToF2Poly c₀).deg ≤ maxDeg :=
    Nat.le_trans (clauseToF2Poly_deg_le c₀)
      (Nat.le_trans (length_le_maxCNFClauseLen hc₀) (Nat.le_max_left _ _))
  let b0 := F2PCBuilder.empty cnf maxDeg
  let r1 := b0.push (.axiomClause c₀) (decide_eq_true hc₀) hc₀_deg
  have hr1_lt : r1.1.2 < (f2PCRun [] r1.1.1.steps).length := by
    have h1g := r1.2.2; dsimp only [polyGet] at h1g
    exact (List.getElem?_eq_some_iff.mp h1g).1
  have ha_poly := poly_add_eq (f2PCRun [] r1.1.1.steps) r1.1.2 r1.1.2
    (clauseToF2Poly c₀) (clauseToF2Poly c₀) r1.2.2 r1.2.2
  let r2 := r1.1.1.push (.add r1.1.2 r1.1.2)
    (by dsimp only [F2PCStep.isValid]; simp [hr1_lt])
    (by
      rw [ha_poly]
      exact Nat.le_trans (f2Poly_add_deg_le _ _) (Nat.max_le.mpr ⟨hc₀_deg, hc₀_deg⟩))
  have hr2_get : polyGet (f2PCRun [] r2.1.1.steps) r2.1.2 =
      some (F2Poly.add (clauseToF2Poly c₀) (clauseToF2Poly c₀)) := by
    rw [← ha_poly]; exact r2.2.2
  let r3 := emitF2Canonical r2.1.1 r2.1.2 _ hr2_get
    (Nat.le_trans (Nat.le_succ n) (Nat.le_max_right _ _))
  let st0 : SimF2State cnf maxDeg [] :=
    { builder := r3.1.1
      zeroIdx := r3.1.2.1
      zeroOk := ⟨r3.1.2.2, r3.2.2.1, r3.2.2.2.2.1, fun a => by
        rw [r3.2.2.2.2.2 a, f2Poly_add_eval, Bool.xor_self]⟩
      lineMap := []
      len_eq := rfl
      mapped := fun _ _ hk => by cases hk }
  let stAll := simF2Steps π.steps [] st0 π.valid
  let lastIdx := π.steps.length - 1
  let lineList := π.steps.map DAGResolutionWidthSize.ParityExtendedStep.line
  have hlast_lt : lastIdx < lineList.length := by
    dsimp only [lineList]; rw [List.length_map]
    exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
  have hlast_eq : lineList[lastIdx]? = some (Sum.inl []) := by
    have h1 := List.getElem?_eq_getElem hlast_lt
    have h2 : lineList[lastIdx] = (π.steps.getLast π.nonempty).line := by
      dsimp only [lineList]; rw [List.getElem_map, List.getLast_eq_getElem]
    rw [h1, h2, π.last_nil]
  let pBot := simF2Lookup stAll lastIdx (Sum.inl [])
    (by simpa only [List.nil_append] using hlast_eq)
  let rFin := emitF2Canonical stAll.builder pBot.1.1 pBot.1.2 pBot.2.1
    (Nat.le_trans (Nat.le_succ n) (Nat.le_max_right _ _))
  have hbot_can : rFin.1.2.2 = [[]] := by
    rw [rFin.2.2.2.1]
    exact canonical_eval_true_eq_const pBot.1.2 fun a => by
      rw [pBot.2.2.2 a]; rfl
  have hne : rFin.1.1.steps ≠ [] := by
    intro hnil
    have hl : rFin.1.1.steps.length = stAll.builder.steps.length + 1 := by
      dsimp only [rFin, emitF2Canonical, F2PCBuilder.push]; simp
    rw [hnil] at hl; simp at hl
  have hlast_one : (f2PCRun [] rFin.1.1.steps).getD (rFin.1.1.steps.length - 1) [] = [[]] := by
    have hstep_len : rFin.1.1.steps.length - 1 = (f2PCRun [] stAll.builder.steps).length := by
      have hl : rFin.1.1.steps.length = stAll.builder.steps.length + 1 := by
        dsimp only [rFin, emitF2Canonical, F2PCBuilder.push]; simp
      rw [hl, f2PCRun_length, List.length_nil, Nat.zero_add]; omega
    have hidx_eq : rFin.1.2.1 = (f2PCRun [] stAll.builder.steps).length := rfl
    have hget := rFin.2.2.1
    dsimp only [polyGet] at hget
    rw [hstep_len, ← hidx_eq, List.getD_eq_getElem?_getD, hget, Option.getD_some,
      hbot_can]
  let π' : F2PCProof cnf :=
    { steps := rFin.1.1.steps
      valid := rFin.1.1.valid
      nonempty := hne
      last_one := hlast_one }
  exact ⟨π', foldl_max_deg_le _ maxDeg rFin.1.1.allDeg⟩

/-! ### Part D: Conditional Interpolation Barrier & Unified `WRP` / `AC⁰[2]`-Frege Synthesis -/

/-- **Feasible Interpolation Transfers Circuit Lower Bounds to `AC⁰[2]`-Frege (`[propext, Quot.sound]`):**
If depth-`d` `AC⁰[2]`-Frege admits `(c, k)` feasible interpolation, then every hard disjoint `NP`-pair
`P` (`SuperPolyDisjointPairHard P`) forces super-polynomial `AC02BoundedProof` symbol-size lower
bounds. -/
theorem ac02Frege_interpolation_transfers_circuit_lb (d c k : Nat)
    (hFI : AdmitsFeasibleInterpolation (ac02FregeSystem d) c k)
    (P : DisjointNPVerifierPair) (hHard : SuperPolyDisjointPairHard P) :
    ∀ c' k' : Nat, ∃ n : Nat, ∀ π : AC02BoundedProof (P.splitCNF n).toCNF d,
      c' * (n + 1) ^ k' < π.proof.symbolSize :=
  (feasible_interpolation_transfers_circuit_lower_bound hFI P).2 hHard

/-- **Conditional Cryptographic Interpolation Barrier for `AC⁰[2]`-Frege (`[propext, Quot.sound]`):**
Polynomial-size depth-`d` `AC⁰[2]`-Frege refutations of either a `SuperPolyDisjointPairHard` pair
or a circuit-hiding `CryptoCommitmentPair` block `AdmitsPolyFeasibleInterpolation (ac02FregeSystem d)`. -/
theorem ac02Frege_interpolation_blocked_by_hard_pair_or_prf (d : Nat) :
    (∀ (P : DisjointNPVerifierPair) (cRef kRef : Nat),
      SuperPolyDisjointPairHard P →
      (∀ n : Nat, ∃ π : AC02BoundedProof (P.splitCNF n).toCNF d,
        π.proof.symbolSize ≤ cRef * (n + 1) ^ kRef) →
      ¬ AdmitsPolyFeasibleInterpolation (ac02FregeSystem d)) ∧
    (∀ (C : CryptoCommitmentPair) (cRef kRef : Nat),
      (∀ n : Nat, ∃ π : AC02BoundedProof (C.toDisjointPair.splitCNF n).toCNF d,
        π.proof.symbolSize ≤ cRef * (n + 1) ^ kRef) →
      ¬ AdmitsPolyFeasibleInterpolation (ac02FregeSystem d)) :=
  ⟨fun P _ _ hHard hPoly =>
      hard_disjoint_pair_blocks_feasible_interpolation (S := ac02FregeSystem d) P hHard hPoly,
   fun C _ _ hPoly =>
      prf_or_hard_disjoint_pair_blocks_feasible_interpolation.1 (ac02FregeSystem d) C _ _ hPoly⟩

/-- **Unified `WRP` / `Res(⊕)` / Bounded-Depth `AC⁰[2]`-Frege Frontier Synthesis:**
Combines our constructive proof-complexity, circuit-complexity, and cryptographic barriers:
1. Choice-free `𝔽₂` Weak Rank Principle (`wrp_total_choice_free`), CNF unsatisfiability, and
   depth-`6` `AC⁰[2]`-Frege polynomial refutations for bounded-column-weight `wrpFixedBCNF`.
2. Depth-`6` `AC⁰[2]`-Frege `p`-simulation of `Res(⊕)` (`ac02_p_simulates_resXor`) and exponential
   separation against general `DAGResProof` on `gridTseitinCNF` (`O(m^12)` vs. `2 ^ Ω(m^2)`).
3. Unconditional `AC⁰` vs. `AC⁰[2]` formula separation (`parity_separates_ac02_from_ac0_formulas`)
   and exact random-restriction switching breakdown (`parity_switching_breakdown`).
4. Sound multilinear `𝔽₂` Polynomial Calculus (`f2PC_sound`) and bounded-degree embedding of
   `Res(⊕)` (`resXor_embeds_in_f2PC`).
5. Conditional feasible-interpolation barrier (`ac02Frege_interpolation_blocked_by_hard_pair_or_prf`),
   `OracleCircuit.Sat` & `CookReckhowSystem` soundness, and `ac02RefutationVerifier` bounded-arithmetic
   unprovability vs. succinct-argument equivalence (`ac02_k12c_unprovability_snarg_equivalence`). -/
theorem ac02_wrp_frontier_synthesis :
    ((∀ (n m : Nat), n < m → ∀ (A : F2Matrix m n) (B : F2Matrix n m),
        ∃ i j : Fin m, f2MatMul A B i j ≠ f2Id m i j) ∧
      (∀ (m n : Nat), n < m → ∀ (M : F2Matrix m n),
        ∃ u : Fin m → Bool, (∃ i₀ : Fin m, u i₀ = true) ∧
          ∀ j : Fin n, f2Dot u (fun i => M i j) = false) ∧
      (∀ {m n w : Nat}, n < m → ∀ (B : F2Matrix n m),
        (∀ j : Fin m, ((List.finRange n).filter fun k => B k j).length ≤ w) →
        (wrpFixedBCNF B).Unsatisfiable ∧
        ∃ π : AC02BoundedProof (wrpFixedBCNF B) 6,
          π.proof.stepCount ≤
            (2 * (m * m) + 1) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * (m * n) + w + 8) + 6)) ∧
    ((∀ (m : Nat) (hm : 2 ≤ m),
        ∃ π : AC02BoundedProof (DAGResolutionWidthSize.gridTseitinCNF m hm) 6,
          π.proof.stepCount ≤ 500000 * m ^ 8 ∧
          π.proof.symbolSize ≤ 130000000000 * m ^ 12) ∧
      (∀ (m : Nat) (hm : 2 ≤ m)
        (π : DAGResolutionWidthSize.DAGResProof (DAGResolutionWidthSize.gridTseitinCNF m hm)),
        2 ^ (m ^ 2 / 4096) ≤ π.size)) ∧
    ((∀ (d A k : Nat) (F : (n : Nat) → AC02Formula n),
        (∀ n, (F n).hasNoXor = true) → (∀ n, (F n).depth ≤ d) →
        (∀ n, (F n).size ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ w ∈ ConstructiveKarpLipton.wordsOfLen n,
          (F n).eval (ConstructiveKarpLipton.wordAssignment w) =
            (parityAC02Formula n).eval (ConstructiveKarpLipton.wordAssignment w))) ∧
      (∀ {n : Nat} (ρ : Restriction n), 1 ≤ ρ.liveVars.length →
        ∀ (F : AC0ParityLowerBound.DNF ρ.liveVars.length),
          (∀ w : SATCertificate.Word, w.length = ρ.liveVars.length →
            F.eval (ConstructiveKarpLipton.wordAssignment w) =
              (parityAC02Formula n).eval (ρ.embedWord w)) →
          (∀ t ∈ F, ∀ x : Fin ρ.liveVars.length → Bool, t.eval x = true →
            ρ.liveVars.length ≤ t.length) ∧
          2 ^ (ρ.liveVars.length - 1) ≤ F.length)) ∧
    ((∀ {n : Nat} {cnf : PigeonholeTreeResolution.CNF n},
        F2PCProof cnf → cnf.Unsatisfiable) ∧
      (∀ {n : Nat} {cnf : PigeonholeTreeResolution.CNF n},
        DAGResolutionWidthSize.ParityExtendedResProof cnf →
        ∃ π' : F2PCProof cnf, π'.degree ≤ max (maxCNFClauseLen cnf) (n + 1))) ∧
    ((∀ d : Nat,
        (∀ (C : CryptoCommitmentPair) (cRef kRef : Nat),
          (∀ n : Nat, ∃ π : AC02BoundedProof (C.toDisjointPair.splitCNF n).toCNF d,
            π.proof.symbolSize ≤ cRef * (n + 1) ^ kRef) →
          ¬ AdmitsPolyFeasibleInterpolation (ac02FregeSystem d))) ∧
      (∀ {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}, AC02Proof cnf →
        ¬ OracleCircuit.Sat (fun _ => false) (OracleCircuit.encode (cnfToOracleCircuit cnf)))) :=
  ⟨⟨wrp_total_choice_free, fun _ _ hlt M => f2_left_kernel_exists hlt M, fun {_ _ _} hlt B hw =>
      let h := wrpFixedBCNF_ac02_bounded_weight_poly_refutation hlt B hw
      let ⟨π, hπ1, _⟩ := h.2
      ⟨h.1, π, hπ1⟩⟩,
   ⟨gridTseitin_ac02_poly_refutation, DAGResolutionWidthSize.gridTseitin_dag_resolution_lower_bound⟩,
   ⟨fun d A k F hnox hd hsz => (parity_separates_ac02_from_ac0_formulas d A k F hnox hd hsz).2,
    fun ρ hr F hag => parity_switching_breakdown ρ hr F hag⟩,
   ⟨fun π => f2PC_sound π, fun π => resXor_embeds_in_f2PC π⟩,
   ⟨fun d => (ac02Frege_interpolation_blocked_by_hard_pair_or_prf d).2,
    fun π => ac02_sound_oracleSat π⟩⟩

end PNP.AC02FregeWRPBarrier
