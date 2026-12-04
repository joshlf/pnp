/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Boppana97AC0AvgSensTheorem
import PNP.AC0ParityLowerBound
import PNP.RazTalAC0FourierTailCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.GKKRWHypercontractivityKKLCore
import PNP.BBCMWBlockSensitivityDegreeCore

/-!
# Average Sensitivity of Bounded-Depth `AC⁰` Circuits Atlas: Boppana (1997)

This capstone atlas assembles the four-module formalization of Ravi B. Boppana, *The average
sensitivity of bounded-depth circuits*, Information Processing Letters 63(5):257–261 (1997),
`doi:10.1016/s0020-0190(97)00131-2`, along the chain
`Boppana97AverageSensitivityCore` → `Boppana97DNFInfluenceBoundCore` →
`Boppana97AC0AvgSensTheorem` → `AC0AverageSensitivityBoppana97Atlas`, and connects it via five
verified bridges to existing circuit, Fourier, threshold, hypercontractivity, and query-complexity
modules in the repository.

## Pillars

1. **Average Sensitivity & Random Restrictions (`PNP.Boppana97AverageSensitivityCore`):**
   - Exact Parseval–influence identity `avgSens f = ∑_S |S| · f̂(S)²`, exact `p`-random
     restriction expectation identity `𝔼_{ρ ~ R_p}[avgSens(f|_ρ)] = p · avgSens f`, subadditivity,
     Lipschitz perturbation, and decision-tree bound `avgSens f ≤ avgDepth t ≤ t.depth`.
2. **DNF/CNF Width, Size, Switching & Top-DAG Bounds (`PNP.Boppana97DNFInfluenceBoundCore`):**
   - Boundary-charging bound `avgSens f ≤ 2 w · Pr[f = 1]`, sharp width-`w` bound `avgSens f ≤ w`
     for every `w`-DNF and `w`-CNF, `n`-independent size-`s` bound `avgSens f ≤ 2 log₂ s + 6`,
     self-contained Razborov-style Håstad Switching Lemma under `R_p`
     (`Pr[t ≤ (cdt F ρ).depth] ≤ (16 w p)^t`), decision-tree normal-form conversions, and
     self-bootstrapping supremum bound `avgSens C.eval ≤ (64 w)^k · w` for depth-`k` `TopAC0` DAGs.
3. **Boppana's Main Theorem, Corollaries & Sharpness (`PNP.Boppana97AC0AvgSensTheorem`):**
   - `boppana97_ac0_avgSens_bound`: every well-formed depth-`d` (`2 ≤ d`), size-`s` (`2 ≤ s`)
     `DeMorganAC0 n` circuit satisfies `avgSens C.eval ≤ (896 * (Real.logb 2 s + 1)) ^ (d - 1)`
     with zero dependence on `n`.
   - Flagship corollaries: `PARITY` (`s ≥ 2^{Ω(n^{1/(d-1)})}`), `MAJORITY`
     (`s ≥ 2^{Ω(n^{1/(2(d-1))})}`), and Fourier `L₂` tail
     `W^{> k}[C] ≤ (896 * (Real.logb 2 s + 1))^{d-1} / k`.
   - Matching sharpness witnesses: `Tribes_{2^w, w}` (`avgSens ≥ (2/3) log₂ s` at depth 2) and
     `parityAC0Circuit` (depth-`d` `PARITY` DAG on `n = b^{d-1}` variables of size
     `≤ 6 * b^{d-2} * 2^b`, matching `(log s)^{d-1}` tightly for every `d ≥ 2`).
4. **Five Cross-Module Bridges (Sections 1–5 of this module):**
   - **Section 1 (`PNP.AC0ParityLowerBound`):** Exact wire-aliased De Morgan compiler
     `ac0ToDeMorgan` compiling any `mod3`-free `AC0Circuit` into a `DeMorganAC0` circuit with
     exact evaluation, depth `≤ C.depth`, and size `≤ 2 * C.gates.length`; recovers
     `PARITY ∉ pure AC⁰` via average sensitivity alongside Razborov–Smolensky's `AC⁰[3]` theorem.
   - **Section 2 (`PNP.RazTalAC0FourierTailCore`):** Exact Fourier-character and coefficient
     equivalence (`boppana_fourierCoeff_eq_razTal`), `{0, 1}`-to-`{±1}` scaling on nonempty sets,
     and side-by-side contrast of Boppana's `L₂` tail bound `W^{> k}` with Raz–Tal's `L₁` level-2
     bound `ac0_fourier_l1_level2_bound`.
   - **Section 3 (`PNP.ThresholdAndNaturalProofsFrontier`):** Explicit depth-1, `(n + 1)`-gate
     `TC0Circuit` proving `majWord ∈ TC⁰`, juxtaposed with Boppana's exponential lower bound for
     `MAJ` on pure `AC⁰` and the existing `parity_separates_TC0_from_AC0_3`.
   - **Section 4 (`PNP.GKKRWHypercontractivityKKLCore`):** Exact quadratic identity linking
     `GKKRW.levelWeight A_f k` to Boppana's degree-`k` Fourier energy, yielding
     `k · (4 · levelWeight A_f k / 4^n) ≤ avgSens f` alongside `kkl_level_k_bound`.
   - **Section 5 (`PNP.BBCMWBlockSensitivityDegreeCore`):** Proof that
     `pointSens f x ≤ bsAt f x ≤ bs f`, yielding `avgSens f ≤ bs f ≤ exactDeg f ^ 2` and
     `avgSens f ≤ 5 * approxDeg f ^ 2`, contrasted with `AND_n` where `bs = n` while
     `avgSens = n * 2^{-(n-1)}`.
5. **Grand Capstone Atlas (Section 6, `boppana97_grand_atlas`).**

## Scope and Honest Accounting

* **Explicit constant `C = 896`:** The main theorem proves
  `avgSens C.eval ≤ (896 * (Real.logb 2 s + 1)) ^ (d - 1)` (and the sharper `Nat.log` form
  `(64 * (3 * Nat.log 2 (s + 1) + 11)) ^ (d - 1)`). The constant `896` arises transparently from
  the `16 * w * p` switching base, `p = 1 / (32 * w)` self-bootstrapping step, and `R_{1/2}`
  bottom-fan-in trimming width `w = 3 * Nat.log 2 (s + 1) + 11`. Later sharpenings of the leading
  constant and multi-switching tail refinements—notably Håstad (2014), Tal (2017), and Rossman
  (2018)—are distinct follow-ups beyond Boppana (1997).
* **Pure De Morgan `AC⁰` vs. `AC⁰[3]`:** Boppana's switching-lemma argument applies to `mod3`-free
  (`AND`/`OR`/`NOT`) `AC⁰` circuits (`IsPureAC0`). For `AC⁰[3]` circuits with `MOD_3` gates,
  `PNP.AC0ParityLowerBound` already provides the Razborov–Smolensky polynomial-method lower bound
  for `PARITY`, which we credit and link alongside here.
* **`L₂` vs. `L₁` Fourier tails:** Boppana's Fourier tail corollary bounds the `L₂` high-degree
  energy `W^{> k}[f] = ∑_{|S| > k} f̂(S)²` via Markov's inequality on `avgSens f`; the `L₁`
  level-2 Fourier bound for `AC⁰` formulas is already established in `PNP.RazTalAC0FourierTailCore`
  and is bridged here for structural comparison.
* **Uniformity and model fidelity:** Both `DeMorganAC0` and `AC0Circuit` are non-uniform
  unbounded-fan-in DAGs with literal/input leaves and no hidden depth inflation; `ac0ToDeMorgan`
  eliminates internal `NOT` gates by wire-aliasing dual wires without adding any gate depth.
-/

set_option autoImplicit false

namespace PNP.AC0AverageSensitivityBoppana97Atlas

open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem

/-! ## Section 1: Bridge to `PNP.AC0ParityLowerBound` (`AC0Circuit` → `DeMorganAC0`) -/

/-- Decidable check that an `AC0GateOp` is a pure De Morgan gate (no `MOD_3` gate). -/
def ac0GateIsPure : PNP.AC0ParityLowerBound.AC0GateOp → Bool
  | .mod3 _ => false
  | _ => true

/-- A circuit in `PNP.AC0ParityLowerBound.AC0Circuit` is pure `AC⁰` if it contains no `mod3`
gates. -/
def IsPureAC0 (C : PNP.AC0ParityLowerBound.AC0Circuit) : Prop :=
  C.gates.all ac0GateIsPure = true

/-- Accumulator state for wire-aliased De Morgan compilation of a pure `AC0Circuit`. -/
structure DMCompileState (n : ℕ) where
  -- Accumulated De Morgan gates.
  gates : List (DMGate n)
  -- Positive wire index for each compiled source gate.
  posMap : List ℕ
  -- Negated wire index for each compiled source gate.
  negMap : List ℕ

/-- Compile one `AC0GateOp` into `DMCompileState n`, pushing `NOT` gates through by wire aliasing
without adding gate depth. -/
def dmCompileStep (n : ℕ) (st : DMCompileState n)
    (g : PNP.AC0ParityLowerBound.AC0GateOp) : DMCompileState n :=
  let L := st.gates.length
  match g with
  | .const b =>
      { gates := st.gates ++ [.const b, .const (!b)]
        posMap := st.posMap ++ [L]
        negMap := st.negMap ++ [L + 1] }
  | .input idx =>
      if h : idx < n then
        { gates := st.gates ++ [.lit ⟨⟨idx, h⟩, true⟩, .lit ⟨⟨idx, h⟩, false⟩]
          posMap := st.posMap ++ [L]
          negMap := st.negMap ++ [L + 1] }
      else
        { gates := st.gates ++ [.const false, .const true]
          posMap := st.posMap ++ [L]
          negMap := st.negMap ++ [L + 1] }
  | .neg s =>
      { gates := st.gates
        posMap := st.posMap ++ [st.negMap.getD s 0]
        negMap := st.negMap ++ [st.posMap.getD s 0] }
  | .andGate srcs =>
      let gp := DMGate.andGate (srcs.map (fun s => st.posMap.getD s 0))
      let gn := DMGate.orGate (srcs.map (fun s => st.negMap.getD s 0))
      { gates := st.gates ++ [gp, gn]
        posMap := st.posMap ++ [L]
        negMap := st.negMap ++ [L + 1] }
  | .orGate srcs =>
      let gp := DMGate.orGate (srcs.map (fun s => st.posMap.getD s 0))
      let gn := DMGate.andGate (srcs.map (fun s => st.negMap.getD s 0))
      { gates := st.gates ++ [gp, gn]
        posMap := st.posMap ++ [L]
        negMap := st.negMap ++ [L + 1] }
  | .mod3 _ =>
      { gates := st.gates ++ [.const false, .const true]
        posMap := st.posMap ++ [L]
        negMap := st.negMap ++ [L + 1] }

/-- Compile a list of `AC0GateOp` gates into a `DMCompileState n`. -/
def dmCompileGates (n : ℕ) (gs : List PNP.AC0ParityLowerBound.AC0GateOp) : DMCompileState n :=
  gs.foldl (dmCompileStep n) { gates := [], posMap := [], negMap := [] }

/-- Compile a pure `AC0Circuit` on `n` variables into a `DeMorganAC0 n` circuit with at most
`2 * C.gates.length` gates and depth at most `C.depth`. -/
def ac0ToDeMorgan (n : ℕ) (C : PNP.AC0ParityLowerBound.AC0Circuit) : DeMorganAC0 n :=
  let st := dmCompileGates n C.gates
  { gates := st.gates, output := st.posMap.getD C.output 0 }

/-- Helper: length of `dmEvalGates x gs acc`. -/
private theorem dmEvalGates_len {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n))
    (acc : List Bool) : (dmEvalGates x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [dmEvalGates]
  | cons g gs ih => simp only [dmEvalGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega

/-- Helper: length of `dmDepths gs`. -/
private theorem dmDepths_len {n : ℕ} (gs : List (DMGate n)) : (dmDepths gs).length = gs.length := by
  have hgen : ∀ (l : List (DMGate n)) (acc : List ℕ),
      (l.foldl (fun ds g => ds ++ [dmGateDepth ds g]) acc).length = acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons g l ih => intro acc; simp only [List.foldl_cons]; rw [ih]; simp; omega
  simpa [dmDepths] using hgen gs []

/-- Helper: appending gates to `dmEvalGates` preserves all earlier wire values. -/
private theorem dmEvalGates_append_getD_left {n : ℕ} (x : Fin n → Bool)
    (gs₁ gs₂ : List (DMGate n)) {i : ℕ} (hi : i < gs₁.length) :
    (dmEvalGates x (gs₁ ++ gs₂) []).getD i false = (dmEvalGates x gs₁ []).getD i false := by
  unfold dmEvalGates
  rw [List.foldl_append]
  have hlen : (List.foldl (fun acc g => acc ++ [DMGate.eval x acc g]) [] gs₁).length =
      gs₁.length := by
    have := dmEvalGates_len x gs₁ []
    simpa [dmEvalGates] using this
  have hgen : ∀ (gs : List (DMGate n)) (acc : List Bool), i < acc.length →
      (gs.foldl (fun a g => a ++ [DMGate.eval x a g]) acc).getD i false = acc.getD i false := by
    intro gs
    induction gs with
    | nil => intro acc _; rfl
    | cons g gs ih =>
        intro acc hi'
        simp only [List.foldl_cons]
        rw [ih (acc ++ [g.eval x acc]) (by simp; omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  exact hgen gs₂ _ (by omega)

/-- Helper: appending gates to `dmDepths` preserves all earlier wire depths. -/
private theorem dmDepths_append_getD_left {n : ℕ} (gs₁ gs₂ : List (DMGate n))
    {i : ℕ} (hi : i < gs₁.length) :
    (dmDepths (gs₁ ++ gs₂)).getD i 0 = (dmDepths gs₁).getD i 0 := by
  unfold dmDepths
  rw [List.foldl_append]
  have hlen : (gs₁.foldl (fun ds g => ds ++ [dmGateDepth ds g]) []).length = gs₁.length :=
    dmDepths_len gs₁
  have hgen : ∀ (gs : List (DMGate n)) (acc : List ℕ), i < acc.length →
      (gs.foldl (fun ds g => ds ++ [dmGateDepth ds g]) acc).getD i 0 = acc.getD i 0 := by
    intro gs
    induction gs with
    | nil => intro acc _; rfl
    | cons g gs ih =>
        intro acc hi'
        simp only [List.foldl_cons]
        rw [ih (acc ++ [dmGateDepth acc g]) (by simp; omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  exact hgen gs₂ _ (by omega)

/-- Helper: `dmEvalGates` evaluated at the two newly appended gates `gs ++ [g1, g2]`. -/
private theorem dmEvalGates_append_two {n : ℕ} (x : Fin n → Bool) (gs : List (DMGate n))
    (g1 g2 : DMGate n) (h2 : g2.valid gs.length = true) :
    (dmEvalGates x (gs ++ [g1, g2]) []).getD gs.length false =
      g1.eval x (dmEvalGates x gs []) ∧
    (dmEvalGates x (gs ++ [g1, g2]) []).getD (gs.length + 1) false =
      g2.eval x (dmEvalGates x gs []) := by
  let pre := dmEvalGates x gs []
  have hpre_len : pre.length = gs.length := by
    simpa [pre] using dmEvalGates_len x gs []
  have h1 : dmEvalGates x (gs ++ [g1, g2]) [] =
      (pre ++ [g1.eval x pre]) ++ [g2.eval x (pre ++ [g1.eval x pre])] := by
    unfold dmEvalGates
    rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    rfl
  have hg2_eq : g2.eval x (pre ++ [g1.eval x pre]) = g2.eval x pre := by
    cases g2 with
    | «lit» _ => rfl
    | const _ => rfl
    | andGate cs =>
        simp only [DMGate.eval]
        apply list_all_congr_pred
        intro i hi
        have hilt : i < pre.length := by
          rw [hpre_len]; exact of_decide_eq_true (List.all_eq_true.mp h2 i hi)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
    | orGate cs =>
        simp only [DMGate.eval]
        apply list_any_congr_pred
        intro i hi
        have hilt : i < pre.length := by
          rw [hpre_len]; exact of_decide_eq_true (List.all_eq_true.mp h2 i hi)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
  rw [h1, hg2_eq]
  constructor
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [hpre_len]), List.getElem?_append_right (by omega),
      hpre_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · simp only [List.getD_eq_getElem?_getD]
    have hlen1 : (pre ++ [g1.eval x pre]).length = gs.length + 1 := by simp [hpre_len]
    rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some]

/-- Helper: `dmDepths` at the two newly appended gates `gs ++ [g1, g2]`. -/
private theorem dmDepths_append_two {n : ℕ} (gs : List (DMGate n)) (g1 g2 : DMGate n)
    (h2 : g2.valid gs.length = true) :
    dmDepths (gs ++ [g1, g2]) =
      dmDepths gs ++ [dmGateDepth (dmDepths gs) g1, dmGateDepth (dmDepths gs) g2] := by
  let ds := dmDepths gs
  have hds_len : ds.length = gs.length := dmDepths_len gs
  have h1 : dmDepths (gs ++ [g1, g2]) =
      (ds ++ [dmGateDepth ds g1]) ++ [dmGateDepth (ds ++ [dmGateDepth ds g1]) g2] := by
    unfold dmDepths
    rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    rfl
  have hfold_eq : ∀ (cs : List ℕ) (init : ℕ), (∀ i ∈ cs, i < ds.length) →
      cs.foldl (fun acc i => max acc ((ds ++ [dmGateDepth ds g1]).getD i 0)) init =
        cs.foldl (fun acc i => max acc (ds.getD i 0)) init := by
    intro cs
    induction cs with
    | nil => intro init _; rfl
    | cons i cs ih =>
        intro init hcs
        simp only [List.foldl_cons]
        have hilt : i < ds.length := hcs i List.mem_cons_self
        have hget : (ds ++ [dmGateDepth ds g1]).getD i 0 = ds.getD i 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
        rw [hget]
        exact ih _ (fun j hj => hcs j (List.mem_cons_of_mem i hj))
  have hg2_dep : dmGateDepth (ds ++ [dmGateDepth ds g1]) g2 = dmGateDepth ds g2 := by
    cases g2 with
    | «lit» _ | const _ => rfl
    | andGate cs =>
        simp only [dmGateDepth]
        congr 1
        exact hfold_eq cs 0 (fun i hi => by
          rw [hds_len]; exact of_decide_eq_true (List.all_eq_true.mp h2 i hi))
    | orGate cs =>
        simp only [dmGateDepth]
        congr 1
        exact hfold_eq cs 0 (fun i hi => by
          rw [hds_len]; exact of_decide_eq_true (List.all_eq_true.mp h2 i hi))
  rw [h1, hg2_dep]
  simp [ds, List.append_assoc]

/-- Helper: monotonicity of `foldl max` under pointwise comparison of gate depths. -/
private theorem foldl_max_le_of_le {α : Type} (l : List α) (f g : α → ℕ) (a b : ℕ)
    (hab : a ≤ b) (hfg : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => max acc (f x)) a ≤ l.foldl (fun acc x => max acc (g x)) b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons x l ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact max_le_max hab (hfg x List.mem_cons_self)
      · intro y hy; exact hfg y (List.mem_cons_of_mem x hy)

/-- Inductive invariant for `dmCompileGates n gs` over a prefix of a pure well-formed
`AC0Circuit`. -/
private theorem dmCompileGates_spec (n : ℕ) (gs : List PNP.AC0ParityLowerBound.AC0GateOp)
    (hpure : gs.all ac0GateIsPure = true)
    (hval : ∀ k (hk : k < gs.length), (gs[k]'hk).valid n k = true) :
    let st := dmCompileGates n gs
    st.gates.length ≤ 2 * gs.length ∧
    st.posMap.length = gs.length ∧
    st.negMap.length = gs.length ∧
    (∀ k (hk : k < st.gates.length), (st.gates[k]'hk).valid k = true) ∧
    (∀ i, i < gs.length → st.posMap.getD i 0 < st.gates.length ∧
      st.negMap.getD i 0 < st.gates.length) ∧
    (∀ i, i < gs.length →
      (dmDepths st.gates).getD (st.posMap.getD i 0) 0 ≤
        (PNP.AC0ParityLowerBound.ac0Depths gs).getD i 0 ∧
      (dmDepths st.gates).getD (st.negMap.getD i 0) 0 ≤
        (PNP.AC0ParityLowerBound.ac0Depths gs).getD i 0) ∧
    (∀ d ∈ dmDepths st.gates,
      d ≤ (PNP.AC0ParityLowerBound.ac0Depths gs).foldl max 0) ∧
    (∀ (x : Fin n → Bool) (i : ℕ), i < gs.length →
      (dmEvalGates x st.gates []).getD (st.posMap.getD i 0) false =
        PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs []) i ∧
      (dmEvalGates x st.gates []).getD (st.negMap.getD i 0) false =
        !(PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs []) i)) := by
  induction gs using List.reverseRecOn with
  | nil =>
      refine ⟨by simp [dmCompileGates], by simp [dmCompileGates], by simp [dmCompileGates],
        fun k hk => by simp [dmCompileGates] at hk,
        fun i hi => by simp at hi,
        fun i hi => by simp at hi,
        fun d hd => by simp [dmCompileGates, dmDepths] at hd,
        fun x i hi => by simp at hi⟩
  | append_singleton gs g ih =>
      have hpure_pre : gs.all ac0GateIsPure = true := by
        simp only [List.all_append, Bool.and_eq_true] at hpure; exact hpure.1
      have hpure_g : ac0GateIsPure g = true := by
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true] at hpure
        exact hpure.2
      have hval_pre : ∀ k (hk : k < gs.length), (gs[k]'hk).valid n k = true := by
        intro k hk
        have h1 := hval k (by simp; omega)
        rwa [List.getElem_append_left hk] at h1
      have hval_g : g.valid n gs.length = true := by
        have h1 := hval gs.length (by simp)
        simpa [List.getElem_append_right le_rfl] using h1
      have hih := ih hpure_pre hval_pre
      set st0 := dmCompileGates n gs
      obtain ⟨ih_len, ih_plen, ih_nlen, ih_gval, ih_bounds, ih_dep, ih_maxdep, ih_eval⟩ := hih
      have hst_eq : dmCompileGates n (gs ++ [g]) = dmCompileStep n st0 g := by
        simp [dmCompileGates, st0, List.foldl_append]
      let ac0_ds0 := PNP.AC0ParityLowerBound.ac0Depths gs
      have hac0_ds_len : ac0_ds0.length = gs.length := by
        have hgen : ∀ (l : List PNP.AC0ParityLowerBound.AC0GateOp) (acc : List ℕ),
            (l.foldl (fun ds g => ds ++ [PNP.AC0ParityLowerBound.ac0GateDepth ds g]) acc).length =
              acc.length + l.length := by
          intro l
          induction l with
          | nil => intro acc; simp
          | cons a l ihl => intro acc; simp [List.foldl_cons, ihl]; omega
        simpa [ac0_ds0, PNP.AC0ParityLowerBound.ac0Depths] using hgen gs []
      have hac0_ds_step : PNP.AC0ParityLowerBound.ac0Depths (gs ++ [g]) =
          ac0_ds0 ++ [PNP.AC0ParityLowerBound.ac0GateDepth ac0_ds0 g] := by
        simp [ac0_ds0, PNP.AC0ParityLowerBound.ac0Depths, List.foldl_append]
      have hac0_max_step :
          (PNP.AC0ParityLowerBound.ac0Depths (gs ++ [g])).foldl max 0 =
            max (ac0_ds0.foldl max 0) (PNP.AC0ParityLowerBound.ac0GateDepth ac0_ds0 g) := by
        rw [hac0_ds_step, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hac0_eval_step : ∀ x : Fin n → Bool,
          PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) (gs ++ [g]) [] =
            PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs [] ++
              [g.eval (List.ofFn x) (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs [])] := by
        intro x
        simp [PNP.AC0ParityLowerBound.ac0EvalGates, List.foldl_append]
      have hac0_eval_len : ∀ x : Fin n → Bool,
          (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs []).length = gs.length := by
        intro x
        have hgen : ∀ (l : List PNP.AC0ParityLowerBound.AC0GateOp) (acc : List Bool),
            (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) l acc).length =
              acc.length + l.length := by
          intro l
          induction l with
          | nil => intro acc; simp [PNP.AC0ParityLowerBound.ac0EvalGates]
          | cons a l ihl =>
              intro acc; simp [PNP.AC0ParityLowerBound.ac0EvalGates, List.foldl_cons] at ihl ⊢
              rw [ihl]; simp; omega
        simpa using hgen gs []
      have hlookup_app_left : ∀ (l₁ l₂ : List Bool) (i : ℕ), i < l₁.length →
          PNP.OracleCircuit.lookup (l₁ ++ l₂) i = PNP.OracleCircuit.lookup l₁ i := by
        intro l₁ l₂ i hi
        simp [PNP.OracleCircuit.lookup, List.getElem?_append_left hi]
      have hlookup_app_last : ∀ (l : List Bool) (b : Bool),
          PNP.OracleCircuit.lookup (l ++ [b]) l.length = b := by
        intro l b
        simp [PNP.OracleCircuit.lookup]
      -- Common helper for the two-gate append cases (`const`, `input`, `andGate`, `orGate`).
      have htwo_step : ∀ (g1 g2 : DMGate n),
          g1.valid st0.gates.length = true →
          g2.valid st0.gates.length = true →
          dmGateDepth (dmDepths st0.gates) g1 ≤ PNP.AC0ParityLowerBound.ac0GateDepth ac0_ds0 g →
          dmGateDepth (dmDepths st0.gates) g2 ≤ PNP.AC0ParityLowerBound.ac0GateDepth ac0_ds0 g →
          (∀ x : Fin n → Bool,
            g1.eval x (dmEvalGates x st0.gates []) =
              g.eval (List.ofFn x) (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs []) ∧
            g2.eval x (dmEvalGates x st0.gates []) =
              !(g.eval (List.ofFn x) (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs []))) →
          let st : DMCompileState n :=
            { gates := st0.gates ++ [g1, g2]
              posMap := st0.posMap ++ [st0.gates.length]
              negMap := st0.negMap ++ [st0.gates.length + 1] }
          st.gates.length ≤ 2 * (gs ++ [g]).length ∧
          st.posMap.length = (gs ++ [g]).length ∧
          st.negMap.length = (gs ++ [g]).length ∧
          (∀ k (hk : k < st.gates.length), (st.gates[k]'hk).valid k = true) ∧
          (∀ i, i < (gs ++ [g]).length → st.posMap.getD i 0 < st.gates.length ∧
            st.negMap.getD i 0 < st.gates.length) ∧
          (∀ i, i < (gs ++ [g]).length →
            (dmDepths st.gates).getD (st.posMap.getD i 0) 0 ≤
              (PNP.AC0ParityLowerBound.ac0Depths (gs ++ [g])).getD i 0 ∧
            (dmDepths st.gates).getD (st.negMap.getD i 0) 0 ≤
              (PNP.AC0ParityLowerBound.ac0Depths (gs ++ [g])).getD i 0) ∧
          (∀ d ∈ dmDepths st.gates,
            d ≤ (PNP.AC0ParityLowerBound.ac0Depths (gs ++ [g])).foldl max 0) ∧
          (∀ (x : Fin n → Bool) (i : ℕ), i < (gs ++ [g]).length →
            (dmEvalGates x st.gates []).getD (st.posMap.getD i 0) false =
              PNP.OracleCircuit.lookup
                (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) (gs ++ [g]) []) i ∧
            (dmEvalGates x st.gates []).getD (st.negMap.getD i 0) false =
              !(PNP.OracleCircuit.lookup
                (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) (gs ++ [g]) []) i)) := by
        intro g1 g2 hg1v hg2v hg1d hg2d hev12 st
        have hlen_st : st.gates.length = st0.gates.length + 2 := by simp [st]
        have hdep_st := dmDepths_append_two st0.gates g1 g2 hg2v
        refine ⟨by simp [st, List.length_append]; omega,
          by simp [st, ih_plen], by simp [st, ih_nlen], ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hk0 : k < st0.gates.length
          · dsimp only [st]
            rw [List.getElem_append_left hk0]; exact ih_gval k hk0
          · by_cases hk1 : k = st0.gates.length
            · subst hk1
              dsimp only [st]
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
              exact hg1v
            · have hk2 : k = st0.gates.length + 1 := by simp [st] at hk; omega
              subst hk2
              dsimp only [st]
              let gs2 := st0.gates ++ [g1, g2]
              have hget2 : gs2[st0.gates.length + 1]'(by simp [gs2]) = g2 := by
                simp only [gs2, List.getElem_append_right
                    (by omega : st0.gates.length ≤ st0.gates.length + 1),
                  show st0.gates.length + 1 - st0.gates.length = 1 by omega,
                  List.getElem_cons_succ, List.getElem_cons_zero]
              change (gs2[st0.gates.length + 1]'(by simp [gs2])).valid (st0.gates.length + 1) = true
              rw [hget2]
              cases hg2c : g2 with
              | «lit» _ | const _ => rfl
              | andGate cs =>
                  rw [hg2c] at hg2v
                  simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hg2v ⊢
                  intro i hi; have := hg2v i hi; omega
              | orGate cs =>
                  rw [hg2c] at hg2v
                  simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hg2v ⊢
                  intro i hi; have := hg2v i hi; omega
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hil : i < gs.length
          · have hpm : st.posMap.getD i 0 = st0.posMap.getD i 0 := by
              simp only [st, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < st0.posMap.length)]
            have hnm : st.negMap.getD i 0 = st0.negMap.getD i 0 := by
              simp only [st, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < st0.negMap.length)]
            rw [hpm, hnm, hlen_st]
            obtain ⟨hb1, hb2⟩ := ih_bounds i hil
            exact ⟨by omega, by omega⟩
          · have hieq : i = gs.length := by omega
            subst hieq
            have hpm : st.posMap.getD gs.length 0 = st0.gates.length := by
              simp only [st, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), ih_plen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            have hnm : st.negMap.getD gs.length 0 = st0.gates.length + 1 := by
              simp only [st, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), ih_nlen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hpm, hnm, hlen_st]; exact ⟨by omega, by omega⟩
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hil : i < gs.length
          · have hpm : st.posMap.getD i 0 = st0.posMap.getD i 0 := by
              simp only [st, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < st0.posMap.length)]
            have hnm : st.negMap.getD i 0 = st0.negMap.getD i 0 := by
              simp only [st, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < st0.negMap.length)]
            have hd_ac0 : (PNP.AC0ParityLowerBound.ac0Depths (gs ++ [g])).getD i 0 =
                ac0_ds0.getD i 0 := by
              rw [hac0_ds_step]
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < ac0_ds0.length)]
            obtain ⟨hb1, hb2⟩ := ih_bounds i hil
            obtain ⟨hd1, hd2⟩ := ih_dep i hil
            rw [hpm, hnm, hd_ac0, dmDepths_append_getD_left st0.gates [g1, g2] hb1,
              dmDepths_append_getD_left st0.gates [g1, g2] hb2]
            exact ⟨hd1, hd2⟩
          · have hieq : i = gs.length := by omega
            subst hieq
            have hpm : st.posMap.getD gs.length 0 = st0.gates.length := by
              simp only [st, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), ih_plen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            have hnm : st.negMap.getD gs.length 0 = st0.gates.length + 1 := by
              simp only [st, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), ih_nlen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            have hd_ac0 : (PNP.AC0ParityLowerBound.ac0Depths (gs ++ [g])).getD gs.length 0 =
                PNP.AC0ParityLowerBound.ac0GateDepth ac0_ds0 g := by
              rw [hac0_ds_step]
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), hac0_ds_len, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hpm, hnm, hd_ac0, show st.gates = st0.gates ++ [g1, g2] from rfl, hdep_st]
            have hdlen : (dmDepths st0.gates).length = st0.gates.length := dmDepths_len _
            constructor
            · simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), hdlen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
              exact hg1d
            · simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), hdlen,
                show st0.gates.length + 1 - st0.gates.length = 1 by omega]
              simpa using hg2d
        · intro d hd
          rw [show st.gates = st0.gates ++ [g1, g2] from rfl, hdep_st] at hd
          rw [hac0_max_step]
          rcases List.mem_append.mp hd with h1 | h2
          · exact (ih_maxdep d h1).trans (Nat.le_max_left _ _)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact hg1d.trans (Nat.le_max_right _ _)
            · exact hg2d.trans (Nat.le_max_right _ _)
        · intro x i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hil : i < gs.length
          · have hpm : st.posMap.getD i 0 = st0.posMap.getD i 0 := by
              simp only [st, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < st0.posMap.length)]
            have hnm : st.negMap.getD i 0 = st0.negMap.getD i 0 := by
              simp only [st, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < st0.negMap.length)]
            obtain ⟨hb1, hb2⟩ := ih_bounds i hil
            rw [hpm, hnm, show st.gates = st0.gates ++ [g1, g2] from rfl,
              dmEvalGates_append_getD_left x st0.gates [g1, g2] hb1,
              dmEvalGates_append_getD_left x st0.gates [g1, g2] hb2,
              hac0_eval_step x, hlookup_app_left _ _ i (by rw [hac0_eval_len x]; exact hil)]
            exact ih_eval x i hil
          · have hieq : i = gs.length := by omega
            subst hieq
            have hpm : st.posMap.getD gs.length 0 = st0.gates.length := by
              simp only [st, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), ih_plen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            have hnm : st.negMap.getD gs.length 0 = st0.gates.length + 1 := by
              simp only [st, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), ih_nlen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hpm, hnm, show st.gates = st0.gates ++ [g1, g2] from rfl, hac0_eval_step x]
            have hlen_ev := hac0_eval_len x
            rw [← hlen_ev, hlookup_app_last]
            obtain ⟨he1, he2⟩ := dmEvalGates_append_two x st0.gates g1 g2 hg2v
            rw [he1, he2]
            exact hev12 x
      rw [hst_eq]
      cases g with
      | const b =>
          exact htwo_step (.const b) (.const (!b)) rfl rfl (by simp [dmGateDepth])
            (by simp [dmGateDepth]) (fun x => ⟨rfl, rfl⟩)
      | input idx =>
          have hidx : idx < n := of_decide_eq_true hval_g
          simp only [dmCompileStep, hidx, ↓reduceDIte]
          apply htwo_step (.lit ⟨⟨idx, hidx⟩, true⟩) (.lit ⟨⟨idx, hidx⟩, false⟩) rfl rfl
            (by simp [dmGateDepth]) (by simp [dmGateDepth])
          intro x
          have hlook : PNP.OracleCircuit.lookup (List.ofFn x) idx = x ⟨idx, hidx⟩ := by
            have hlt : idx < (List.ofFn x).length := by rw [List.length_ofFn]; exact hidx
            simp [PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hlt]
          simp [DMGate.eval, Lit.eval, PNP.AC0ParityLowerBound.AC0GateOp.eval, hlook]
      | neg s =>
          have hs : s < gs.length := of_decide_eq_true hval_g
          simp only [dmCompileStep]
          refine ⟨by simp; omega, by simp [ih_plen], by simp [ih_nlen], ih_gval, ?_, ?_, ?_, ?_⟩
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hil : i < gs.length
            · simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < st0.posMap.length),
                List.getElem?_append_left (by omega : i < st0.negMap.length)]
              exact ih_bounds i hil
            · have hieq : i = gs.length := by omega
              subst hieq
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), ih_plen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some,
                List.getElem?_append_right (by omega), ih_nlen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
              exact ⟨(ih_bounds s hs).2, (ih_bounds s hs).1⟩
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hil : i < gs.length
            · rw [hac0_ds_step]
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < st0.posMap.length),
                List.getElem?_append_left (by omega : i < st0.negMap.length),
                List.getElem?_append_left (by omega : i < ac0_ds0.length)]
              exact ih_dep i hil
            · have hieq : i = gs.length := by omega
              subst hieq
              have hpm : (st0.posMap ++ [st0.negMap.getD s 0]).getD gs.length 0 =
                  st0.negMap.getD s 0 := by
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by omega), ih_plen, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have hnm : (st0.negMap ++ [st0.posMap.getD s 0]).getD gs.length 0 =
                  st0.posMap.getD s 0 := by
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by omega), ih_nlen, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have hd_ac0 :
                  (PNP.AC0ParityLowerBound.ac0Depths (gs ++ [.neg s])).getD gs.length 0 =
                    ac0_ds0.getD s 0 := by
                rw [hac0_ds_step]
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by omega), hac0_ds_len, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
                rfl
              rw [hpm, hnm, hd_ac0]
              exact ⟨(ih_dep s hs).2, (ih_dep s hs).1⟩
          · intro d hd
            rw [hac0_max_step]
            exact (ih_maxdep d hd).trans (Nat.le_max_left _ _)
          · intro x i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hil : i < gs.length
            · rw [hac0_eval_step x, hlookup_app_left _ _ i (by rw [hac0_eval_len x]; exact hil)]
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < st0.posMap.length),
                List.getElem?_append_left (by omega : i < st0.negMap.length)]
              exact ih_eval x i hil
            · have hieq : i = gs.length := by omega
              subst hieq
              have hpm : (st0.posMap ++ [st0.negMap.getD s 0]).getD gs.length 0 =
                  st0.negMap.getD s 0 := by
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by omega), ih_plen, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have hnm : (st0.negMap ++ [st0.posMap.getD s 0]).getD gs.length 0 =
                  st0.posMap.getD s 0 := by
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by omega), ih_nlen, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              rw [hpm, hnm, hac0_eval_step x]
              have hlen_ev := hac0_eval_len x
              rw [← hlen_ev, hlookup_app_last]
              obtain ⟨he1, he2⟩ := ih_eval x s hs
              simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval]
              exact ⟨he2, by rw [he1, Bool.not_not]⟩
      | andGate srcs =>
          have hsrcs : ∀ s ∈ srcs, s < gs.length := fun s hs =>
            of_decide_eq_true (List.all_eq_true.mp hval_g s hs)
          have hgpv : (DMGate.andGate (srcs.map (fun s => st0.posMap.getD s 0)) : DMGate n).valid
              st0.gates.length = true := by
            simp only [DMGate.valid, List.all_map, List.all_eq_true, Function.comp_apply,
              decide_eq_true_eq]
            exact fun s hs => (ih_bounds s (hsrcs s hs)).1
          have hgnv : (DMGate.orGate (srcs.map (fun s => st0.negMap.getD s 0)) : DMGate n).valid
              st0.gates.length = true := by
            simp only [DMGate.valid, List.all_map, List.all_eq_true, Function.comp_apply,
              decide_eq_true_eq]
            exact fun s hs => (ih_bounds s (hsrcs s hs)).2
          have hgpd : dmGateDepth (dmDepths st0.gates)
              (DMGate.andGate (srcs.map (fun s => st0.posMap.getD s 0)) : DMGate n) ≤
              PNP.AC0ParityLowerBound.ac0GateDepth ac0_ds0 (.andGate srcs) := by
            simp only [dmGateDepth, PNP.AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
            have hle := foldl_max_le_of_le srcs
              (fun s => (dmDepths st0.gates).getD (st0.posMap.getD s 0) 0)
              (fun s => ac0_ds0.getD s 0) 0 0 le_rfl (fun s hs => (ih_dep s (hsrcs s hs)).1)
            omega
          have hgnd : dmGateDepth (dmDepths st0.gates)
              (DMGate.orGate (srcs.map (fun s => st0.negMap.getD s 0)) : DMGate n) ≤
              PNP.AC0ParityLowerBound.ac0GateDepth ac0_ds0 (.andGate srcs) := by
            simp only [dmGateDepth, PNP.AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
            have hle := foldl_max_le_of_le srcs
              (fun s => (dmDepths st0.gates).getD (st0.negMap.getD s 0) 0)
              (fun s => ac0_ds0.getD s 0) 0 0 le_rfl (fun s hs => (ih_dep s (hsrcs s hs)).2)
            omega
          apply htwo_step _ _ hgpv hgnv hgpd hgnd
          intro x
          constructor
          · simp only [DMGate.eval, PNP.AC0ParityLowerBound.AC0GateOp.eval, List.all_map]
            apply list_all_congr_pred
            intro s hs; exact (ih_eval x s (hsrcs s hs)).1
          · simp only [DMGate.eval, PNP.AC0ParityLowerBound.AC0GateOp.eval, List.any_map]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, Function.comp_apply, Bool.not_eq_true',
              List.all_eq_false]
            constructor
            · rintro ⟨s, hs, h1⟩
              refine ⟨s, hs, ?_⟩
              rw [(ih_eval x s (hsrcs s hs)).2] at h1
              cases h : PNP.OracleCircuit.lookup
                  (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs []) s
              · simp
              · rw [h] at h1; cases h1
            · rintro ⟨s, hs, h1⟩
              refine ⟨s, hs, ?_⟩
              rw [(ih_eval x s (hsrcs s hs)).2]
              cases h : PNP.OracleCircuit.lookup
                  (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs []) s
              · rfl
              · exact absurd h h1
      | orGate srcs =>
          have hsrcs : ∀ s ∈ srcs, s < gs.length := fun s hs =>
            of_decide_eq_true (List.all_eq_true.mp hval_g s hs)
          have hgpv : (DMGate.orGate (srcs.map (fun s => st0.posMap.getD s 0)) : DMGate n).valid
              st0.gates.length = true := by
            simp only [DMGate.valid, List.all_map, List.all_eq_true, Function.comp_apply,
              decide_eq_true_eq]
            exact fun s hs => (ih_bounds s (hsrcs s hs)).1
          have hgnv : (DMGate.andGate (srcs.map (fun s => st0.negMap.getD s 0)) : DMGate n).valid
              st0.gates.length = true := by
            simp only [DMGate.valid, List.all_map, List.all_eq_true, Function.comp_apply,
              decide_eq_true_eq]
            exact fun s hs => (ih_bounds s (hsrcs s hs)).2
          have hgpd : dmGateDepth (dmDepths st0.gates)
              (DMGate.orGate (srcs.map (fun s => st0.posMap.getD s 0)) : DMGate n) ≤
              PNP.AC0ParityLowerBound.ac0GateDepth ac0_ds0 (.orGate srcs) := by
            simp only [dmGateDepth, PNP.AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
            have hle := foldl_max_le_of_le srcs
              (fun s => (dmDepths st0.gates).getD (st0.posMap.getD s 0) 0)
              (fun s => ac0_ds0.getD s 0) 0 0 le_rfl (fun s hs => (ih_dep s (hsrcs s hs)).1)
            omega
          have hgnd : dmGateDepth (dmDepths st0.gates)
              (DMGate.andGate (srcs.map (fun s => st0.negMap.getD s 0)) : DMGate n) ≤
              PNP.AC0ParityLowerBound.ac0GateDepth ac0_ds0 (.orGate srcs) := by
            simp only [dmGateDepth, PNP.AC0ParityLowerBound.ac0GateDepth, List.foldl_map]
            have hle := foldl_max_le_of_le srcs
              (fun s => (dmDepths st0.gates).getD (st0.negMap.getD s 0) 0)
              (fun s => ac0_ds0.getD s 0) 0 0 le_rfl (fun s hs => (ih_dep s (hsrcs s hs)).2)
            omega
          apply htwo_step _ _ hgpv hgnv hgpd hgnd
          intro x
          constructor
          · simp only [DMGate.eval, PNP.AC0ParityLowerBound.AC0GateOp.eval, List.any_map]
            apply list_any_congr_pred
            intro s hs; exact (ih_eval x s (hsrcs s hs)).1
          · simp only [DMGate.eval, PNP.AC0ParityLowerBound.AC0GateOp.eval, List.all_map]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, Function.comp_apply, Bool.not_eq_true',
              List.any_eq_false]
            constructor
            · intro h s hs
              have h1 := h s hs
              rw [(ih_eval x s (hsrcs s hs)).2] at h1
              cases h2 : PNP.OracleCircuit.lookup
                  (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs []) s
              · simp
              · rw [h2] at h1; cases h1
            · intro h s hs
              have h1 := h s hs
              rw [(ih_eval x s (hsrcs s hs)).2]
              cases h2 : PNP.OracleCircuit.lookup
                  (PNP.AC0ParityLowerBound.ac0EvalGates (List.ofFn x) gs []) s
              · rfl
              · exact absurd h2 h1
      | mod3 _ =>
          simp [ac0GateIsPure] at hpure_g

/-- **Exact Compilation Bridge (`AC0Circuit` → `DeMorganAC0`):**
Every well-formed `mod3`-free `AC0Circuit` on `n` variables compiles to a well-formed
`DeMorganAC0 n` circuit computing the exact same Boolean function on `List.ofFn x`, with
depth `≤ C.depth` and gate count `≤ 2 * C.gates.length`. -/
theorem ac0ToDeMorgan_spec {n : ℕ} (C : PNP.AC0ParityLowerBound.AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hpure : IsPureAC0 C) :
    (ac0ToDeMorgan n C).WellFormed ∧
    (ac0ToDeMorgan n C).depth ≤ C.depth ∧
    (ac0ToDeMorgan n C).gates.length ≤ 2 * C.gates.length ∧
    ∀ x : Fin n → Bool, (ac0ToDeMorgan n C).eval x = C.eval (List.ofFn x) := by
  have hval : ∀ k (hk : k < C.gates.length), (C.gates[k]'hk).valid n k = true := by
    intro k hk; rw [← hvc]; exact hwf.2 ⟨k, hk⟩
  obtain ⟨hlen, _, _, hgval, hbounds, _, hmaxdep, heval⟩ :=
    dmCompileGates_spec n C.gates hpure hval
  refine ⟨⟨(hbounds C.output hwf.1).1, fun ⟨k, hk⟩ => hgval k hk⟩, ?_, hlen, ?_⟩
  · unfold DeMorganAC0.depth PNP.AC0ParityLowerBound.AC0Circuit.depth
    rw [list_foldl_max_le_iff]
    exact ⟨Nat.zero_le _, hmaxdep⟩
  · intro x
    exact (heval x C.output hwf.1).1

/-- **Boppana's Average Sensitivity Bound for Pure `AC0Circuit`s:**
Every well-formed `mod3`-free `AC0Circuit` of depth `≤ d` (`2 ≤ d`) and size `≤ s` (`1 ≤ s`)
satisfies `avgSens (fun x => C.eval (List.ofFn x)) ≤ (896 * (Real.logb 2 (2 * s) + 1)) ^ (d - 1)`. -/
theorem ac0Circuit_avgSens_bound {n d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (C : PNP.AC0ParityLowerBound.AC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hpure : IsPureAC0 C) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s) :
    avgSens (fun x : Fin n → Bool => C.eval (List.ofFn x)) ≤
      (896 * (Real.logb 2 ((2 * s : ℕ) : ℝ) + 1)) ^ (d - 1) := by
  obtain ⟨hdwf, hddep, hdlen, hdeval⟩ := ac0ToDeMorgan_spec C hwf hvc hpure
  have heq : (fun x : Fin n → Bool => C.eval (List.ofFn x)) = (ac0ToDeMorgan n C).eval :=
    funext (fun x => (hdeval x).symm)
  rw [heq]
  exact boppana97_ac0_avgSens_bound hd (by omega) (ac0ToDeMorgan n C) hdwf (hddep.trans hdep)
    (hdlen.trans (by omega))

/-- Exact equivalence between `parityWord` and counting `true` bits modulo `2`. -/
theorem parityWord_eq_count_mod_two (xs : PNP.AC0ParityLowerBound.Word) :
    PNP.AC0ParityLowerBound.parityWord xs = decide (xs.count true % 2 = 1) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      rw [PNP.AC0ParityLowerBound.parityWord_cons, ih]
      cases b
      · simp
      · simp only [List.count_cons_self]
        by_cases h : xs.count true % 2 = 1 <;> simp [h] <;> omega

/-- Exact count of `true` entries in `List.ofFn x` equals the Hamming-weight `Finset` cardinality. -/
theorem count_true_ofFn {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true = (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.count_cons, ih (fun i => x i.succ)]
      have hcard :
          (Finset.univ.filter (fun i : Fin (n + 1) => x i = true)).card =
            (Finset.univ.filter (fun i : Fin n => x i.succ = true)).card +
              (if x 0 = true then 1 else 0) := by
        let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => x i = true)
        let T : Finset (Fin n) := Finset.univ.filter (fun i => x i.succ = true)
        have himg : S.erase 0 = T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simp [S, T]
          · intro k; simp [S, T]
        cases hx0 : x 0
        · have hnot : (0 : Fin (n + 1)) ∉ S := by simp [S, hx0]
          have hEq : S = S.erase 0 := (Finset.erase_eq_of_notMem hnot).symm
          rw [show (Finset.univ.filter (fun i : Fin (n + 1) => x i = true)) = S from rfl,
            hEq, himg, Finset.card_map]; simp [T]
        · have hmem : (0 : Fin (n + 1)) ∈ S := by simp [S, hx0]
          have h1 := Finset.card_erase_add_one hmem
          rw [himg, Finset.card_map] at h1
          simpa [S, T] using h1.symm
      rw [hcard]
      cases x 0 <;> simp

/-- Exact agreement between `Boppana97AC0AvgSensTheorem.parityVec` and
`PNP.AC0ParityLowerBound.parityVec`. -/
theorem parityVec_eq_ac0ParityVec {n : ℕ} (x : Fin n → Bool) :
    parityVec x = PNP.AC0ParityLowerBound.parityVec x := by
  unfold parityVec PNP.AC0ParityLowerBound.parityVec
  rw [parityWord_eq_count_mod_two, count_true_ofFn]

/-- **Boppana's `PARITY` Lower Bound on Pure `AC0Circuit`s:**
Every well-formed `mod3`-free depth-`d` (`2 ≤ d`), size-`s` (`1 ≤ s`) `AC0Circuit` computing
`parityWord` on `n`-bit words satisfies `n ≤ (896 * (Real.logb 2 (2 * s) + 1)) ^ (d - 1)`. -/
theorem boppana97_parity_pure_ac0_lb {n d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (C : PNP.AC0ParityLowerBound.AC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hpure : IsPureAC0 C) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s)
    (hcomp : ∀ w ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
      C.eval w = PNP.AC0ParityLowerBound.parityWord w) :
    (n : ℝ) ≤ (896 * (Real.logb 2 ((2 * s : ℕ) : ℝ) + 1)) ^ (d - 1) := by
  have hb := ac0Circuit_avgSens_bound hd hs C hwf hvc hpure hdep hlen
  have heq : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityVec x := by
    intro x
    have hmem : List.ofFn x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
      (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n (List.ofFn x)).mpr List.length_ofFn
    rw [hcomp (List.ofFn x) hmem, parityVec_eq_ac0ParityVec x]
    rfl
  rw [avgSens_congr heq, avgSens_parityVec] at hb
  exact hb

/-! ## Section 2: Bridge to `PNP.RazTalAC0FourierTailCore` (`L₂` Total Influence vs. `L₁` Level-2) -/

/-- Exact identity between `Boppana97AverageSensitivityCore.fourierChar` and
`PNP.RazTalAC0FourierTailCore.fourierChar` on `Fin n → Bool`. -/
theorem boppana_fourierChar_eq_razTal {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    fourierChar S x = PNP.RazTalAC0FourierTailCore.fourierChar S x := by
  unfold fourierChar PNP.RazTalAC0FourierTailCore.fourierChar
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> rfl

/-- Exact identity between `Boppana97AverageSensitivityCore.fourierCoeff` and
`PNP.RazTalAC0FourierTailCore.fourierCoeff` on `Fin n → Bool`. -/
theorem boppana_fourierCoeff_eq_razTal {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff f S = PNP.RazTalAC0FourierTailCore.fourierCoeff f S := by
  unfold fourierCoeff PNP.RazTalAC0FourierTailCore.fourierCoeff
    PNP.ForrelationQuantumQueryCore.uniformExpect
  rw [card_boolFun, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  congr 1

/-- On every nonempty subset `S`, `{±1}` Fourier coefficients equal `-2` times `{0, 1}`
(`boolToReal`) Fourier coefficients. -/
theorem fourierCoeff_pm1_eq_neg_two_mul_boolToReal {n : ℕ} (f : (Fin n → Bool) → Bool)
    {S : Finset (Fin n)} (hS : S ≠ ∅) :
    fourierCoeff (pm1 f) S =
      -2 * PNP.RazTalAC0FourierTailCore.fourierCoeff
        (fun x => PNP.RazTalAC0FourierTailCore.boolToReal (f x)) S := by
  rw [boppana_fourierCoeff_eq_razTal]
  have hpoint : ∀ x : Fin n → Bool,
      pm1 f x = 1 - 2 * PNP.RazTalAC0FourierTailCore.boolToReal (f x) := by
    intro x
    unfold pm1 boolSign PNP.RazTalAC0FourierTailCore.boolToReal
    cases f x <;> norm_num
  have hzero := PNP.RazTalAC0FourierTailCore.uniformExpect_fourierChar S
  rw [ite_eq_right hS] at hzero
  unfold PNP.ForrelationQuantumQueryCore.uniformExpect at hzero
  unfold PNP.RazTalAC0FourierTailCore.fourierCoeff
    PNP.ForrelationQuantumQueryCore.uniformExpect
  simp_rw [hpoint, sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, one_mul]
  have h1 : (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
      ∑ x : Fin n → Bool, PNP.RazTalAC0FourierTailCore.fourierChar S x = 0 := by
    simpa [one_mul] using hzero
  rw [h1, zero_sub]
  have h2 : ∑ x : Fin n → Bool,
      2 * (PNP.RazTalAC0FourierTailCore.boolToReal (f x) *
        PNP.RazTalAC0FourierTailCore.fourierChar S x) =
      2 * ∑ x : Fin n → Bool,
        PNP.RazTalAC0FourierTailCore.boolToReal (f x) *
          PNP.RazTalAC0FourierTailCore.fourierChar S x :=
    (Finset.mul_sum _ _ _).symm
  rw [h2]
  ring

/-- Level-2 Fourier `L₂` weight is bounded by `avgSens f / 2`. -/
theorem fourierL2_level2_le_avgSens_div_two {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 2),
      (fourierCoeff (pm1 f) S) ^ 2 ≤ avgSens f / 2 := by
  have h1 : fourierTailWeightGe f 2 ≤ avgSens f / 2 := by
    have hmul := mul_fourierTailWeightGe_le_avgSens f 2
    push_cast at hmul; linarith
  have hsub :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 2) ⊆
        Finset.univ.filter (fun S => 2 ≤ S.card) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans h1

/-- **Boppana `L₂` Tail vs. Raz–Tal `L₁` Level-2 Contrast:**
Pairs Boppana's `L₂` high-degree Fourier tail bound for arbitrary `DeMorganAC0` DAGs with the
exact `{±1}`-to-`{0, 1}` coefficient bridge and Raz–Tal's `L₁` level-2 Fourier bound
`ac0_fourier_l1_level2_bound` for `AC0Formula`s. -/
theorem boppana97_vs_raztal_fourier_contrast {n d s k : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k)
    (C : DeMorganAC0 n) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s) :
    fourierTailWeight C.eval k ≤ (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) / (k : ℝ) ∧
    (∀ S : Finset (Fin n), S ≠ ∅ →
      fourierCoeff (pm1 C.eval) S =
        -2 * PNP.RazTalAC0FourierTailCore.fourierCoeff
          (fun x => PNP.RazTalAC0FourierTailCore.boolToReal (C.eval x)) S) ∧
    (∀ (m d' w' S' : ℕ) (F : PNP.RazTalAC0FourierTailCore.AC0Formula m),
      F.depth ≤ d' → F.bottomWidth ≤ w' → F.gateCount ≤ S' →
      4 * (32 * PNP.RazTalAC0FourierTailCore.switchingDepthParam d' w' S' m) ^ d' ≤ m →
      PNP.RazTalAC0FourierTailCore.fourierL1Level
        (fun x => PNP.RazTalAC0FourierTailCore.boolToReal (F.eval x)) 2 ≤
        PNP.RazTalAC0FourierTailCore.ac0L1Level2Bound d' w' S' m) :=
  ⟨boppana97_fourier_tail_corollary hd hs hk C hwf hdep hlen,
    fun _ hS => fourierCoeff_pm1_eq_neg_two_mul_boolToReal C.eval hS,
    fun _ _ _ _ F hd' hw' hS' hm =>
      PNP.RazTalAC0FourierTailCore.ac0_fourier_l1_level2_bound F hd' hw' hS' hm⟩

/-! ## Section 3: Bridge to `PNP.ThresholdAndNaturalProofsFrontier` (`MAJ ∈ TC⁰` vs. `MAJ ∉ pure AC⁰`) -/

/-- Majority language on words (`true` iff strictly more than `w.length / 2` bits are `true`). -/
def majWord (w : PNP.OracleCircuit.Word) : Bool :=
  decide (w.length / 2 < w.count true)

/-- Exact agreement between `majWord (List.ofFn x)` and `majVec x`. -/
theorem majWord_ofFn {n : ℕ} (x : Fin n → Bool) : majWord (List.ofFn x) = majVec x := by
  unfold majWord majVec
  rw [List.length_ofFn, count_true_ofFn]

/-- Explicit depth-1, `(n + 1)`-gate `TC0Circuit` computing `majWord` on `n`-bit inputs. -/
def majTC0Circuit (n : ℕ) : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit where
  varCount := n
  gates := (List.range n).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input ++
    [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n)]
  output := n

/-- `majTC0Circuit n` is well-formed, has threshold depth `1`, size `n + 1`, weight `0`, and
computes `majWord` on every `n`-bit word. -/
theorem majTC0Circuit_spec (n : ℕ) :
    (majTC0Circuit n).WellFormed ∧
    (majTC0Circuit n).varCount = n ∧
    (majTC0Circuit n).depth = 1 ∧
    (majTC0Circuit n).gates.length = n + 1 ∧
    (majTC0Circuit n).maxAbsWeight = 0 ∧
    ∀ w : PNP.OracleCircuit.Word, w.length = n → (majTC0Circuit n).eval w = majWord w := by
  let inputs := (List.range n).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input
  have hin_len : inputs.length = n := by simp [inputs]
  have hwf : (majTC0Circuit n).WellFormed := by
    refine ⟨by simp [majTC0Circuit], fun ⟨k, hk⟩ => ?_⟩
    simp only [majTC0Circuit, List.length_append, List.length_map, List.length_range,
      List.length_singleton] at hk ⊢
    by_cases hkn : k < n
    · rw [List.getElem_append_left (by simp; exact hkn)]
      simp [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, hkn]
    · have hkeq : k = n := by omega
      subst k
      simp only [List.getElem_append_right (by simp :
        ((List.range n).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input).length ≤ n),
        List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero]
      simp only [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, List.all_eq_true,
        List.mem_range, decide_eq_true_eq]
      exact fun s hs => hs
  have hds_in : PNP.ThresholdAndNaturalProofsFrontier.tc0Depths inputs = List.replicate n 0 := by
    have haux : ∀ k : ℕ,
        PNP.ThresholdAndNaturalProofsFrontier.tc0Depths
          ((List.range k).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input) =
          List.replicate k 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
          unfold PNP.ThresholdAndNaturalProofsFrontier.tc0Depths at ih ⊢
          rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.replicate_succ']
          rfl
    exact haux n
  have hdep : (majTC0Circuit n).depth = 1 := by
    unfold PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit.depth majTC0Circuit
    change (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths
      (inputs ++ [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n)])).foldl
      max 0 = 1
    have hds_all :
        PNP.ThresholdAndNaturalProofsFrontier.tc0Depths
          (inputs ++ [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n)]) =
          List.replicate n 0 ++ [1] := by
      unfold PNP.ThresholdAndNaturalProofsFrontier.tc0Depths
      rw [List.foldl_append]
      change (List.foldl _ (PNP.ThresholdAndNaturalProofsFrontier.tc0Depths inputs)
        [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n)]) = _
      rw [hds_in, List.foldl_cons, List.foldl_nil]
      congr 1
      simp only [PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth]
      have hfold0 : ∀ (l : List ℕ) (init : ℕ), init = 0 →
          l.foldl (fun acc s => max acc ((List.replicate n 0).getD s 0)) init = 0 := by
        intro l
        induction l with
        | nil => intro init h; exact h
        | cons a l ih =>
            intro init h; subst h
            simp only [List.foldl_cons]
            apply ih
            have h0 : (List.replicate n 0).getD a 0 = 0 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
              split_ifs <;> rfl
            rw [h0]; rfl
      rw [hfold0 (List.range n) 0 rfl]
    rw [hds_all, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrep0 : (List.replicate n 0).foldl max 0 = 0 := by
      have haux : ∀ k : ℕ, (List.replicate k 0).foldl max 0 = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ, List.foldl_cons]; exact ih
      exact haux n
    rw [hrep0]; rfl
  have hwt : (majTC0Circuit n).maxAbsWeight = 0 := by
    unfold PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit.maxAbsWeight majTC0Circuit
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have haux : ∀ k : ℕ,
        ((List.range k).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input).foldl
          (fun acc g => match g with
            | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
            | _ => acc) 0 = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, ih]
          rfl
    exact haux n
  have heval : ∀ w : PNP.OracleCircuit.Word, w.length = n → (majTC0Circuit n).eval w = majWord w := by
    intro w hw
    have hin_ev : PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w inputs [] = w := by
      have haux : ∀ k : ℕ, k ≤ w.length →
          PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w
            ((List.range k).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input) [] =
            w.take k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
            intro hk
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
            unfold PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates at ih ⊢
            rw [List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
              List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
            congr 1
            simp [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval, PNP.OracleCircuit.lookup,
              List.getElem?_eq_getElem (by omega : k < w.length)]
      have h := haux n (by omega)
      rwa [List.take_of_length_le (by omega)] at h
    unfold PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit.eval majTC0Circuit
    change PNP.OracleCircuit.lookup
      (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w
        (inputs ++ [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n)]) []) n = _
    have happ :
        PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w
          (inputs ++ [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n)]) [] =
          w ++ [(PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n)).eval w w] := by
      unfold PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates
      rw [List.foldl_append]
      change List.foldl _ (PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w inputs []) _ = _
      rw [hin_ev, List.foldl_cons, List.foldl_nil]
    rw [happ, PNP.OracleCircuit.lookup, List.getElem?_append_right (by omega), hw, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    simp only [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval, List.length_range]
    have hfilt_len :
        ((List.range n).filter (PNP.OracleCircuit.lookup w)).length = w.count true := by
      have haux : ∀ k : ℕ, k ≤ w.length →
          ((List.range k).filter (PNP.OracleCircuit.lookup w)).length = (w.take k).count true := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
              List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
              List.count_append]
            have hlook : PNP.OracleCircuit.lookup w k = w[k]'(by omega) := by
              simp [PNP.OracleCircuit.lookup, List.getElem?_eq_getElem (by omega : k < w.length)]
            simp only [List.filter_cons, List.filter_nil, hlook]
            cases w[k]'(by omega) <;> simp
      have h := haux n (by omega)
      rwa [List.take_of_length_le (by omega)] at h
    rw [hfilt_len]
    unfold majWord
    rw [hw]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  exact ⟨hwf, rfl, hdep, by simp [majTC0Circuit], hwt, heval⟩

/-- `majWord` belongs to `TC⁰` (at depth `1` with `n + 1` gates and weight `0`). -/
theorem majWord_in_TC0 : PNP.ThresholdAndNaturalProofsFrontier.InTC0 majWord :=
  ⟨1, 1, 1, majTC0Circuit,
    fun n => (majTC0Circuit_spec n).1,
    fun n => (majTC0Circuit_spec n).2.1,
    fun n => Nat.le_of_eq (majTC0Circuit_spec n).2.2.1,
    fun n => by rw [(majTC0Circuit_spec n).2.2.2.1]; simp,
    fun n => by rw [(majTC0Circuit_spec n).2.2.2.2.1]; exact Nat.zero_le _,
    fun n w hw => (majTC0Circuit_spec n).2.2.2.2.2 w
      ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw)⟩

/-- **Boppana `MAJ` Lower Bound on Pure `AC0Circuit`s vs. `TC⁰`:**
`majWord ∈ TC⁰` (depth 1, `n + 1` gates), whereas every well-formed `mod3`-free depth-`d`
(`2 ≤ d`), size-`s` (`1 ≤ s`) `AC0Circuit` computing `majWord` on `n`-bit inputs (`1 ≤ n`)
satisfies `Real.sqrt n / 2 ≤ (896 * (Real.logb 2 (2 * s) + 1)) ^ (d - 1)`. -/
theorem boppana97_maj_tc0_vs_pure_ac0 :
    PNP.ThresholdAndNaturalProofsFrontier.InTC0 majWord ∧
    (∀ {n d s : ℕ} (_ : 1 ≤ n) (_ : 2 ≤ d) (_ : 1 ≤ s)
      (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → C.varCount = n → IsPureAC0 C → C.depth ≤ d → C.gates.length ≤ s →
      (∀ w ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, C.eval w = majWord w) →
      Real.sqrt (n : ℝ) / 2 ≤ (896 * (Real.logb 2 ((2 * s : ℕ) : ℝ) + 1)) ^ (d - 1)) ∧
    PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord := by
  refine ⟨majWord_in_TC0, ?_, PNP.ThresholdAndNaturalProofsFrontier.parity_in_TC0⟩
  intro n d s hn hd hs C hwf hvc hpure hdep hlen hcomp
  have hb := ac0Circuit_avgSens_bound hd hs C hwf hvc hpure hdep hlen
  have heq : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = majVec x := by
    intro x
    have hmem : List.ofFn x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
      (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n (List.ofFn x)).mpr List.length_ofFn
    rw [hcomp (List.ofFn x) hmem, majWord_ofFn]
  rw [avgSens_congr heq] at hb
  exact (avgSens_majVec_ge_sqrt hn).trans hb

/-! ## Section 4: Bridge to `PNP.GKKRWHypercontractivityKKLCore` (KKL Level Weight vs. Influence) -/

/-- Exact character agreement between `Boppana97AverageSensitivityCore.fourierChar` and
`PNP.GKKRWHypercontractivityKKLCore.chi`. -/
theorem fourierChar_eq_gkkrw_chi {n : ℕ} (s x : Fin n → Bool) :
    fourierChar (Finset.univ.filter (fun i : Fin n => s i = true)) x =
      PNP.GKKRWHypercontractivityKKLCore.chi s x := by
  unfold fourierChar PNP.GKKRWHypercontractivityKKLCore.chi
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases hsi : s i <;> cases hxi : x i <;> simp [boolSign, PNP.GKKRWHypercontractivityKKLCore.sgn]

/-- Exact Hamming weight equality between `GKKRWHypercontractivityKKLCore.wt s` and the cardinality
of `s`'s support `Finset`. -/
theorem gkkrw_wt_eq_card {n : ℕ} (s : Fin n → Bool) :
    PNP.GKKRWHypercontractivityKKLCore.wt s =
      (Finset.univ.filter (fun i : Fin n => s i = true)).card := by
  unfold PNP.GKKRWHypercontractivityKKLCore.wt
  rw [Finset.card_filter]

/-- Exact quadratic Fourier bridge between `GKKRWHypercontractivityKKLCore.levelWeight` on the
accepting set `A_f = {x | f x = true}` and degree-`k` Fourier energy of `pm1 f` (`1 ≤ k`). -/
theorem gkkrw_levelWeight_eq_fourier_level {n k : ℕ} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool) :
    4 * PNP.GKKRWHypercontractivityKKLCore.levelWeight
        (Finset.univ.filter (fun x : Fin n → Bool => f x = true)) k =
      (4 : ℝ) ^ n *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          (fourierCoeff (pm1 f) S) ^ 2 := by
  let A : Finset (Fin n → Bool) := Finset.univ.filter (fun x => f x = true)
  let supp : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun s => Finset.univ.filter (fun i => s i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun s => by funext i; cases h : s i <;> simp [h]
      right_inv := fun S => by ext i; simp }
  have hterm : ∀ s : Fin n → Bool, supp s ≠ ∅ →
      4 * (PNP.GKKRWHypercontractivityKKLCore.fourierCount A s) ^ 2 =
        (4 : ℝ) ^ n * (fourierCoeff (pm1 f) (supp s)) ^ 2 := by
    intro s hsne
    have hsum0 : ∑ x : Fin n → Bool, fourierChar (supp s) x = 0 := by
      rw [sum_fourierChar, ite_eq_right hsne]
    have hpm1 : ∀ x : Fin n → Bool,
        pm1 f x * fourierChar (supp s) x =
          fourierChar (supp s) x - 2 * (if x ∈ A then fourierChar (supp s) x else 0) := by
      intro x
      unfold pm1 boolSign
      by_cases hx : x ∈ A
      · have hfx : f x = true := (Finset.mem_filter.mp hx).2
        simp only [hfx, ↓reduceIte, hx]; ring
      · have hfx : f x = false := Bool.eq_false_iff.mpr (fun h => hx (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h⟩))
        simp only [hfx, Bool.false_eq_true, ↓reduceIte, hx]; ring
    have hcoeff : fourierCoeff (pm1 f) (supp s) =
        -(2 : ℝ) * (2 : ℝ)⁻¹ ^ n * PNP.GKKRWHypercontractivityKKLCore.fourierCount A s := by
      unfold fourierCoeff PNP.GKKRWHypercontractivityKKLCore.fourierCount
      simp_rw [hpm1]
      rw [Finset.sum_sub_distrib, hsum0, zero_sub, ← Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun x : Fin n → Bool => x ∈ A) = A := by ext x; simp
      rw [hfilt]
      have hchi : ∑ x ∈ A, fourierChar (supp s) x =
          ∑ x ∈ A, PNP.GKKRWHypercontractivityKKLCore.chi s x :=
        Finset.sum_congr rfl (fun x _ => fourierChar_eq_gkkrw_chi s x)
      rw [hchi]; ring
    rw [hcoeff]
    have h4 : (4 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
    calc
      4 * (PNP.GKKRWHypercontractivityKKLCore.fourierCount A s) ^ 2
          = 4 * ((4 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n) ^ 2) *
              (PNP.GKKRWHypercontractivityKKLCore.fourierCount A s) ^ 2 := by rw [h4, mul_one]
      _ = (4 : ℝ) ^ n * (-(2 : ℝ) * (2 : ℝ)⁻¹ ^ n *
            PNP.GKKRWHypercontractivityKKLCore.fourierCount A s) ^ 2 := by ring
  unfold PNP.GKKRWHypercontractivityKKLCore.levelWeight
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv supp _ _ (fun s => ?_)
  rw [gkkrw_wt_eq_card s]
  change (4 : ℝ) * (if (supp s).card = k then
      (PNP.GKKRWHypercontractivityKKLCore.fourierCount A s) ^ 2 else 0) =
    (4 : ℝ) ^ n * (if (supp s).card = k then (fourierCoeff (pm1 f) (supp s)) ^ 2 else 0)
  by_cases hc : (supp s).card = k
  · simp only [hc, ↓reduceIte]
    have hne : supp s ≠ ∅ := by
      intro hem; rw [hem, Finset.card_empty] at hc; omega
    exact hterm s hne
  · simp only [hc, ↓reduceIte, mul_zero]

/-- **KKL Level-`k` Weight vs. Boppana Total Influence (`1 ≤ k`):**
For every Boolean function `f : (Fin n → Bool) → Bool` and every degree `k ≥ 1`,
`k * (4 * levelWeight A_f k / 4^n) ≤ avgSens f`. -/
theorem gkkrw_levelWeight_le_avgSens {n k : ℕ} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool) :
    (k : ℝ) * (4 * PNP.GKKRWHypercontractivityKKLCore.levelWeight
        (Finset.univ.filter (fun x : Fin n → Bool => f x = true)) k / (4 : ℝ) ^ n) ≤
      avgSens f := by
  rw [gkkrw_levelWeight_eq_fourier_level hk f]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  rw [mul_div_cancel_left₀ _ (ne_of_gt h4pos)]
  have hsub :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k) ⊆
        Finset.univ.filter (fun S => k ≤ S.card) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; omega
  have hle :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
        (fourierCoeff (pm1 f) S) ^ 2 ≤ fourierTailWeightGe f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)).trans
    (mul_fourierTailWeightGe_le_avgSens f k)

/-- Combined `AC⁰` KKL level-`k` + Boppana influence bridge: every depth-`d`, size-`s`
`DeMorganAC0` circuit satisfies both the KKL density-driven level-`k` bound and Boppana's
circuit-complexity level-`k` bound `(4 * levelWeight A_C k / 4^n) ≤ (896 * (log₂ s + 1))^{d-1} / k`. -/
theorem boppana97_ac0_gkkrw_level_bound {n d s k : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k)
    (C : DeMorganAC0 n) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hlen : C.gates.length ≤ s) :
    4 * PNP.GKKRWHypercontractivityKKLCore.levelWeight
        (Finset.univ.filter (fun x : Fin n → Bool => C.eval x = true)) k / (4 : ℝ) ^ n ≤
      (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [le_div_iff₀ hkpos, mul_comm]
  exact (gkkrw_levelWeight_le_avgSens hk C.eval).trans
    (boppana97_ac0_avgSens_bound hd hs C hwf hdep hlen)

/-! ## Section 5: Bridge to `PNP.BBCMWBlockSensitivityDegreeCore` (`avgSens ≤ bs ≤ deg²`) -/

/-- Flipping a singleton block `{j}` in `BBCMWBlockSensitivityDegreeCore` equals `flipBit`. -/
theorem flipBlock_singleton_eq_flipBit {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    PNP.CriticalBlockSensitivityCore.flipBlock x {j} = flipBit x j := by
  funext i
  rw [PNP.BBCMWBlockSensitivityDegreeCore.flipBlock_singleton_apply]
  by_cases hij : i = j <;> simp [hij, flipBit]

/-- Point sensitivity is always bounded by local block sensitivity: `pointSens f x ≤ bsAt f x`. -/
theorem pointSens_le_bsAt {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    pointSens f x ≤ PNP.BBCMWBlockSensitivityDegreeCore.bsAt f x := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => f (flipBit x i) ≠ f x)
  have hsens : PNP.CriticalBlockSensitivityCore.HasSensitiveBlocks f x S.card := by
    let e : Fin S.card ≃ S := S.equivFin.symm
    let g : Fin S.card → Fin n := fun j => (e j).1
    have hg : Function.Injective g := fun j₁ j₂ h => e.injective (Subtype.ext h)
    refine ⟨fun j => {g j}, PNP.CriticalBlockSensitivityCore.blocksDisjoint_singleton g hg,
      fun j => ?_⟩
    rw [flipBlock_singleton_eq_flipBit]
    exact (Finset.mem_filter.mp (e j).2).2
  exact PNP.BBCMWBlockSensitivityDegreeCore.le_bsAt hsens

/-- Point sensitivity is bounded by worst-case block sensitivity `bs f`. -/
theorem pointSens_le_bs {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    pointSens f x ≤ PNP.BBCMWBlockSensitivityDegreeCore.bs f :=
  (pointSens_le_bsAt f x).trans (PNP.BBCMWBlockSensitivityDegreeCore.bsAt_le_bs f x)

/-- **Average Sensitivity vs. Worst-Case Block Sensitivity:**
`avgSens f ≤ bs f` for every Boolean function `f : (Fin n → Bool) → Bool`. -/
theorem avgSens_le_bs {n : ℕ} (f : (Fin n → Bool) → Bool) :
    avgSens f ≤ (PNP.BBCMWBlockSensitivityDegreeCore.bs f : ℝ) := by
  unfold avgSens
  have hsum :
      ∑ x : Fin n → Bool, (pointSens f x : ℝ) ≤
        ∑ _x : Fin n → Bool, (PNP.BBCMWBlockSensitivityDegreeCore.bs f : ℝ) :=
    Finset.sum_le_sum (fun x _ => by exact_mod_cast pointSens_le_bs f x)
  calc
    (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (pointSens f x : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ n * ∑ _x : Fin n → Bool, (PNP.BBCMWBlockSensitivityDegreeCore.bs f : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * (PNP.BBCMWBlockSensitivityDegreeCore.bs f : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, card_boolFun, nsmul_eq_mul]
          push_cast; rfl
    _ = (PNP.BBCMWBlockSensitivityDegreeCore.bs f : ℝ) := by
          rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Average Sensitivity vs. Exact and Approximate Polynomial Degree:**
Combining `avgSens_le_bs` with `BBCMWBlockSensitivityDegreeCore.bs_le_exactDeg_sq` and
`bs_le_five_approxDeg_sq` yields `avgSens f ≤ exactDeg f ^ 2` and
`avgSens f ≤ 5 * approxDeg f ^ 2`, while `AND_n` witnesses an exponential gap between
`avgSens(AND_n) = n * 2^{-(n-1)}` and `bs(AND_n) = n`. -/
theorem avgSens_le_degree_sq_and_gap {n : ℕ} (f : (Fin n → Bool) → Bool) :
    avgSens f ≤ ((PNP.BBCMWQuantumQueryPolyCore.exactDeg f : ℕ) : ℝ) ^ 2 ∧
    avgSens f ≤ 5 * ((PNP.BBCMWQuantumQueryPolyCore.approxDeg f : ℕ) : ℝ) ^ 2 ∧
    (avgSens (@andAll n) = (n : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) ∧
      PNP.BBCMWBlockSensitivityDegreeCore.bs (PNP.BBCMWBlockSensitivityDegreeCore.andFn n) = n) := by
  have h1 : (PNP.BBCMWBlockSensitivityDegreeCore.bs f : ℝ) ≤
      ((PNP.BBCMWQuantumQueryPolyCore.exactDeg f : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast PNP.BBCMWBlockSensitivityDegreeCore.bs_le_exactDeg_sq f
  have h2 : (PNP.BBCMWBlockSensitivityDegreeCore.bs f : ℝ) ≤
      5 * ((PNP.BBCMWQuantumQueryPolyCore.approxDeg f : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast PNP.BBCMWBlockSensitivityDegreeCore.bs_le_five_approxDeg_sq f
  have h_and_bs :
      PNP.BBCMWBlockSensitivityDegreeCore.bs (PNP.BBCMWBlockSensitivityDegreeCore.andFn n) = n :=
    le_antisymm (PNP.BBCMWBlockSensitivityDegreeCore.bs_le_n _)
      (PNP.BBCMWBlockSensitivityDegreeCore.le_bs
        PNP.BBCMWBlockSensitivityDegreeCore.hasSensitiveBlocks_and)
  exact ⟨(avgSens_le_bs f).trans h1, (avgSens_le_bs f).trans h2, avgSens_andAll n, h_and_bs⟩

/-! ## Section 6: Grand Capstone Atlas (`boppana97_grand_atlas`) -/

/-- **Boppana (1997) Grand Atlas:**
Unifies the sharp width-`w` and `n`-independent size-`s` DNF/CNF average-sensitivity theorems,
Håstad's `R_p` switching lemma, Boppana's `n`-independent depth-`d` `AC⁰` average-sensitivity
theorem, its `PARITY`, `MAJORITY`, and Fourier `L₂`-tail corollaries, matching `Tribes` and
depth-`d` `PARITY` sharpness witnesses, and all five cross-module bridges. -/
theorem boppana97_grand_atlas :
    -- (1) Sharp width-`w` DNF & `n`-independent size-`s` DNF bounds (M2)
    (∀ {n w : ℕ} (F : DNF n), F.hasVarWidth w → avgSens F.eval ≤ (w : ℝ)) ∧
    (∀ {n s : ℕ} (_ : 1 ≤ s) (F : DNF n), F.length ≤ s →
      avgSens F.eval ≤ 2 * Real.logb 2 (s : ℝ) + 6) ∧
    -- (2) Boppana's `n`-independent depth-`d` `AC⁰` average sensitivity bound (M3)
    (∀ {n d s : ℕ} (_ : 2 ≤ d) (_ : 2 ≤ s) (C : DeMorganAC0 n),
      C.WellFormed → C.depth ≤ d → C.gates.length ≤ s →
      avgSens C.eval ≤ (896 * (Real.logb 2 (s : ℝ) + 1)) ^ (d - 1)) ∧
    -- (3) `PARITY` and `MAJORITY` exponential depth-`d` `AC⁰` size lower bounds (M3)
    (∀ {n d s : ℕ} (_ : 2 ≤ d) (_ : 2 ≤ s) (C : DeMorganAC0 n),
      C.WellFormed → C.depth ≤ d → C.gates.length ≤ s → C.eval = @parityVec n →
      (n : ℝ) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) / 896 - 1 ≤ Real.logb 2 (s : ℝ)) ∧
    (∀ {n d s : ℕ} (_ : 1 ≤ n) (_ : 2 ≤ d) (_ : 2 ≤ s) (C : DeMorganAC0 n),
      C.WellFormed → C.depth ≤ d → C.gates.length ≤ s → C.eval = @majVec n →
      (n : ℝ) ^ ((1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) / 1792 - 1 ≤ Real.logb 2 (s : ℝ)) ∧
    -- (4) Sharpness witnesses: `Tribes` at depth 2 and `parityAC0Circuit` at every depth `d ≥ 2` (M3)
    (∀ {w : ℕ}, 1 ≤ w →
      (2 / 3 : ℝ) * Real.logb 2 ((2 ^ w : ℕ) : ℝ) ≤ avgSens (tribesFn (2 ^ w) w)) ∧
    (∀ {d b : ℕ} (hd : 2 ≤ d), 2 ≤ b →
      (parityAC0Circuit d b hd).WellFormed ∧
      (parityAC0Circuit d b hd).depth ≤ d ∧
      (parityAC0Circuit d b hd).gates.length ≤ 6 * b ^ (d - 2) * 2 ^ b ∧
      (parityAC0Circuit d b hd).eval = @parityVec (b ^ (d - 1))) ∧
    -- (5) Cross-module bridges: pure `AC0Circuit`, `TC⁰`, KKL level weights, and `bs ≤ deg²` (M4)
    (PNP.ThresholdAndNaturalProofsFrontier.InTC0 majWord ∧
      (∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
        avgSens f ≤ (PNP.BBCMWBlockSensitivityDegreeCore.bs f : ℝ)) ∧
      (∀ {n k : ℕ}, 1 ≤ k → ∀ f : (Fin n → Bool) → Bool,
        (k : ℝ) * (4 * PNP.GKKRWHypercontractivityKKLCore.levelWeight
            (Finset.univ.filter (fun x : Fin n → Bool => f x = true)) k / (4 : ℝ) ^ n) ≤
          avgSens f)) :=
  ⟨fun F hw => boppana97_width_w_dnf_avgSens_le_w F hw,
    fun hs F hl => boppana97_size_s_dnf_avgSens_le_log hs F hl,
    fun hd hs C hwf hdep hlen => boppana97_ac0_avgSens_bound hd hs C hwf hdep hlen,
    fun hd hs C hwf hdep hlen hcomp => boppana97_parity_ac0_exp_size_lb hd hs C hwf hdep hlen hcomp,
    fun hn hd hs C hwf hdep hlen hcomp =>
      boppana97_majority_ac0_exp_size_lb hn hd hs C hwf hdep hlen hcomp,
    fun hw => avgSens_tribes_sharp hw,
    fun hd hb => parityAC0Circuit_spec hd hb,
    ⟨majWord_in_TC0, fun f => avgSens_le_bs f, fun hk f => gkkrw_levelWeight_le_avgSens hk f⟩⟩

end PNP.AC0AverageSensitivityBoppana97Atlas
