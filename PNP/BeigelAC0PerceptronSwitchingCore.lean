/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeigelPerceptronOrderDegreeCore
import PNP.OracleFuel

/-!
# From `PP^A` Machines to Low-Order Perceptrons, `THR ∘ AC⁰` Restrictions, and `P^{NP^A}` Search

This module supplies the machine-to-perceptron translation behind Richard Beigel, *"Perceptrons,
`PP`, and the Polynomial Hierarchy"* (*Computational Complexity* 4(4):339–349, 1994,
`doi:10.1007/BF01263422`), building on `PNP.BeigelPerceptronOrderDegreeCore`.

1. **Decision trees and the polynomial method (`Section 1`):** a depth-`t` decision tree `DTree N`
   over the oracle slice `Fin N` has a `{0, 1}` indicator of degree `≤ t`
   (`DTree.indicator_mem`).
2. **`PP` query machines (`Section 2`):** a `PP` machine restricted to one oracle slice is a
   family of nondeterministic paths, each an adaptive decision tree, accepting by strict majority
   (`PPTreeMachine`). If every path makes at most `t` queries then:
   - the machine is computed by an order-`≤ t` real-weighted Perceptron
     (`ppTree_to_perceptron`);
   - it cannot compute `AND_m ∘ OR_{4m²}` unless `m ≤ t` (`ppTree_mp_order_lb`), nor `PARITY_N`
     unless `N ≤ t` (`ppTree_parity_order_lb`);
   - if it computes `OMB_N` and `1 ≤ t` then `3 ^ (N / (32 t²)) ≤ 2 · paths + 1`
     (`ppTree_omb_paths_lb`), i.e. it needs exponentially many paths.
3. **Operational machines (`Section 3`):** every fueled operational oracle machine
   (`PNP.OracleFuel.Machine`) unrolls to a query tree of height at most its fuel
   (`unroll_height_le`); restricting the oracle to one slice compiles such a tree into a
   `DTree` of no greater depth (`compileQT_eval`, `compileQT_depth_le`). Hence every fueled
   `PP` machine with fuel `t` induces an order-`≤ t` Perceptron on the oracle slice
   (`ppFuel_to_perceptron`) and obeys the `OMB` path bound (`ppFuel_omb_paths_lb`).
4. **`THR ∘ C` circuits and restrictions (`Section 4`):** a real-weighted threshold of
   subfunctions that are each computed by depth-`≤ d` decision trees has threshold degree
   `≤ d` (`thrOver_signRep`). Consequently, if a restriction leaving `n'` free variables collapses
   every subfunction of a `THR ∘ C` circuit to depth `< n'`, the circuit does not compute
   `PARITY` (`thrOver_parity_restriction_lb`). This is the restriction-to-perceptron half of the
   `THR ∘ AC⁰` lower bound; the probabilistic switching lemma that supplies such restrictions is
   not reproved here.
5. **`AC⁰` formulas and upper bounds (`Section 5`):** unbounded fan-in formulas `AC0F N`;
   `AND_m ∘ OR_k` is a depth-`≤ 2` formula with `m * (k + 1) + 1` gates (`mpCircuit_eval`,
   `mpCircuit_depth_le`, `mpCircuit_size`), so it lies in `AC⁰` and trivially in `THR ∘ AC⁰`
   (`mp_in_thr_ac0`). No exponential `THR ∘ AC⁰` lower bound holds for `AND_m ∘ OR_{4m²}`; the
   lower bound applies to `PARITY`.
6. **`OMB` in `P^{NP^A}` (`Section 6`):** binary search with `n + 1` adaptive existential
   queries `∃ i, c ≤ i < 2ⁿ ∧ A i` computes `OMB` on a slice of `2ⁿ` oracle bits
   (`ombSearchTree_outcome`, `ombSearchTree_height`). Each query is an `NP^A` predicate, so
   `OMB` on the length-`n` slice is in `P^{NP^A}` with `n + 1` adaptive queries.

## Scope

The `PP` machine model is the query-tree abstraction of a clocked nondeterministic oracle
machine: path `p` is the adaptive query tree followed by that path, and acceptance is strict
majority of accepting paths. `Section 3` connects fueled operational machines to this
abstraction; the module makes no claim about concrete Turing-machine encodings beyond
`PNP.OracleFuel`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BeigelAC0PerceptronSwitchingCore

open scoped BigOperators Classical
open PNP.SherstovApproxDegreeDualCore PNP.BeigelPerceptronOrderDegreeCore

/-! ## Section 1: Decision Trees and the Polynomial Method -/

/-- A Boolean decision tree over `N` input variables. -/
inductive DTree (N : ℕ) : Type
  -- A leaf with a fixed Boolean output.
  | leaf : Bool → DTree N
  -- Query variable `i`; follow the right subtree if it is `true`, the left subtree otherwise.
  | node : Fin N → DTree N → DTree N → DTree N

/-- Evaluate a decision tree on an input. -/
def DTree.eval {N : ℕ} : DTree N → (Fin N → Bool) → Bool
  | .leaf b, _ => b
  | .node i l r, x => if x i then r.eval x else l.eval x

/-- The depth of a decision tree: the maximum number of queries on a root-to-leaf path. -/
def DTree.depth {N : ℕ} : DTree N → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

/-- The `{0, 1}` indicator of a depth-`t` decision tree is a polynomial of degree `≤ t`. -/
theorem DTree.indicator_mem {N : ℕ} :
    ∀ T : DTree N, (fun x => boolToReal (T.eval x)) ∈ polySubmodule N T.depth
  | .leaf b => by
      show (fun _ : Fin N → Bool => boolToReal b) ∈ polySubmodule N 0
      exact const_mem_polySubmodule _
  | .node i l r => by
      have hl := polySubmodule_mono (le_max_left l.depth r.depth) (DTree.indicator_mem l)
      have hr := polySubmodule_mono (le_max_right l.depth r.depth) (DTree.indicator_mem r)
      have h1 := mul_mem_polySubmodule (lit_indicator_mem_polySubmodule (⟨i, false⟩ : PerceptronLit N)) hl
      have h2 := mul_mem_polySubmodule (lit_indicator_mem_polySubmodule (⟨i, true⟩ : PerceptronLit N)) hr
      have heq : (fun x => boolToReal ((DTree.node i l r).eval x)) =
          (fun x => boolToReal ((⟨i, false⟩ : PerceptronLit N).eval x) * boolToReal (l.eval x)) +
          (fun x => boolToReal ((⟨i, true⟩ : PerceptronLit N).eval x) * boolToReal (r.eval x)) := by
        funext x
        simp only [Pi.add_apply, DTree.eval, PerceptronLit.eval]
        cases h : x i <;> simp [boolToReal]
      have hdepth : (DTree.node i l r).depth = 1 + max l.depth r.depth := by
        simp only [DTree.depth]; omega
      rw [heq, hdepth]
      exact Submodule.add_mem _ h1 h2

/-- A threshold of a degree-`≤ d` real polynomial sign-represents with degree `≤ d`. -/
theorem signRep_of_threshold {N d : ℕ} {f : (Fin N → Bool) → Bool} {L : (Fin N → Bool) → ℝ}
    (θ : ℝ) (hL : L ∈ polySubmodule N d) (hf : ∀ x, f x = decide (θ ≤ L x)) :
    HasThresholdDegLe (sgnFn f) d := by
  let Fset : Finset (Fin N → Bool) := Finset.univ.filter fun x => f x = false
  by_cases hne : Fset.Nonempty
  · let M : ℝ := (Fset.image L).max' (Finset.image_nonempty.mpr hne)
    have hM_lt : M < θ := by
      rw [Finset.max'_lt_iff]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hfx : f x = false := (Finset.mem_filter.mp hx).2
      rw [hf x] at hfx
      simpa using hfx
    refine ⟨fun x => (M + θ) / 2 - L x, Submodule.sub_mem _ (const_mem_polySubmodule _) hL,
      fun x => ?_⟩
    cases hfx : f x with
    | true =>
        have hge : θ ≤ L x := by rw [hf x] at hfx; simpa using hfx
        have hs : sgnFn f x = -1 := by simp [sgnFn, hfx, sgn]
        rw [hs]
        show 0 < -1 * ((M + θ) / 2 - L x)
        linarith
    | false =>
        have hxF : x ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
        have hle : L x ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hxF)
        have hs : sgnFn f x = 1 := by simp [sgnFn, hfx, sgn]
        rw [hs]
        show 0 < 1 * ((M + θ) / 2 - L x)
        linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => -1, const_mem_polySubmodule (-1), fun x => ?_⟩
    have hfx : f x = true := by
      cases h : f x
      · exfalso
        have hxF : x ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hne] at hxF
        exact Finset.notMem_empty _ hxF
      · rfl
    simp [sgnFn, hfx, sgn]

/-! ## Section 2: `PP` Query Machines on One Oracle Slice -/

/-- A `PP` machine on an oracle slice `Fin N`: `paths` nondeterministic paths, path `p` following
the adaptive decision tree `tree p`; the machine accepts iff strictly more than half of the paths
accept. -/
structure PPTreeMachine (N : ℕ) where
  -- Number of nondeterministic paths.
  paths : ℕ
  -- The adaptive query tree followed by each path.
  tree : Fin paths → DTree N

/-- Number of accepting paths of `M` on oracle slice `x`. -/
def PPTreeMachine.acc {N : ℕ} (M : PPTreeMachine N) (x : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun p => (M.tree p).eval x = true).card

/-- Strict-majority acceptance of a `PP` query machine. -/
def PPTreeMachine.eval {N : ℕ} (M : PPTreeMachine N) (x : Fin N → Bool) : Bool :=
  decide (M.paths < 2 * M.acc x)

/-- Every path of `M` makes at most `t` oracle queries. -/
def PPTreeMachine.DepthLe {N : ℕ} (M : PPTreeMachine N) (t : ℕ) : Prop :=
  ∀ p, (M.tree p).depth ≤ t

/-- The accepting-path count is the sum of the path indicators. -/
theorem PPTreeMachine.acc_cast {N : ℕ} (M : PPTreeMachine N) (x : Fin N → Bool) :
    ((M.acc x : ℕ) : ℝ) = ∑ p, boolToReal ((M.tree p).eval x) := by
  unfold PPTreeMachine.acc boolToReal
  rw [Finset.natCast_card_filter]

/-- The accepting-path count never exceeds the number of paths. -/
theorem PPTreeMachine.acc_le {N : ℕ} (M : PPTreeMachine N) (x : Fin N → Bool) :
    M.acc x ≤ M.paths := by
  unfold PPTreeMachine.acc
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- With at most `t` queries per path, the accepting-path count is a degree-`≤ t` polynomial. -/
theorem PPTreeMachine.accPoly_mem {N t : ℕ} (M : PPTreeMachine N) (hM : M.DepthLe t) :
    (fun x => ∑ p, boolToReal ((M.tree p).eval x)) ∈ polySubmodule N t := by
  have hfn : (fun x => ∑ p, boolToReal ((M.tree p).eval x)) =
      ∑ p, fun x => boolToReal ((M.tree p).eval x) := by
    funext x; simp [Finset.sum_apply]
  rw [hfn]
  exact Submodule.sum_mem _ fun p _ => polySubmodule_mono (hM p) (DTree.indicator_mem (M.tree p))

/-- Strict majority as a real threshold of the path count. -/
theorem PPTreeMachine.eval_eq_threshold {N : ℕ} (M : PPTreeMachine N) (x : Fin N → Bool) :
    M.eval x = decide (((M.paths : ℝ) + 1) ≤ 2 * ∑ p, boolToReal ((M.tree p).eval x)) := by
  rw [← M.acc_cast]
  unfold PPTreeMachine.eval
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
  · have h' : M.paths + 1 ≤ 2 * M.acc x := h
    exact_mod_cast h'
  · have h' : M.paths + 1 ≤ 2 * M.acc x := by exact_mod_cast h
    omega

/-- **Sign representation of `PP` machines (`ppTree_signRep`):** a `PP` machine whose paths make
at most `t` queries has threshold degree `≤ t`. -/
theorem ppTree_signRep {N t : ℕ} (M : PPTreeMachine N) (hM : M.DepthLe t) :
    HasThresholdDegLe (sgnFn M.eval) t := by
  refine signRep_of_threshold ((M.paths : ℝ) + 1) ?_ M.eval_eq_threshold
  exact Submodule.smul_mem _ (2 : ℝ) (M.accPoly_mem hM)

/-- **`PP` machines compile to low-order Perceptrons (`ppTree_to_perceptron`):** a `PP` machine
with at most `t` queries per path is computed by an order-`≤ t` Perceptron on the oracle slice. -/
theorem ppTree_to_perceptron {N t : ℕ} (M : PPTreeMachine N) (hM : M.DepthLe t) :
    ∃ P : Perceptron N, P.OrderLe t ∧ P.Computes M.eval :=
  hasThresholdDegLe_imp_perceptron (ppTree_signRep M hM)

/-- **`PP` order lower bound for `AND_m ∘ OR_{4m²}` (`ppTree_mp_order_lb`):** a `PP` machine
computing `AND_m ∘ OR_{4m²}` on its oracle slice makes at least `m` queries on some path. -/
theorem ppTree_mp_order_lb {m t : ℕ} (hm : 1 ≤ m) (M : PPTreeMachine (m * (4 * m ^ 2)))
    (hM : M.DepthLe t) (hcomp : ∀ x, M.eval x = mpAndOr m (4 * m ^ 2) x) : m ≤ t := by
  by_contra hlt
  push Not at hlt
  have hsr := ppTree_signRep M hM
  have heq : M.eval = mpAndOr m (4 * m ^ 2) := funext hcomp
  rw [heq] at hsr
  exact mpAndOr_thresholdDeg_lb hm hlt hsr

/-- **`PP` order lower bound for `PARITY` (`ppTree_parity_order_lb`):** a `PP` machine computing
`PARITY_N` on its oracle slice makes at least `N` queries on some path. -/
theorem ppTree_parity_order_lb {N t : ℕ} (hN : 1 ≤ N) (M : PPTreeMachine N)
    (hM : M.DepthLe t) (hcomp : ∀ x, M.eval x = parityBool x) : N ≤ t := by
  by_contra hlt
  push Not at hlt
  have hsr := ppTree_signRep M hM
  have heq : M.eval = parityBool := funext hcomp
  rw [heq] at hsr
  exact (parity_deg_exact_lb hN).2 (hasThresholdDegLe_mono (by omega) hsr)

/-- **`PP` path lower bound for `OMB` (`ppTree_omb_paths_lb`):** a `PP` machine computing
`OMB_N` with at most `t ≥ 1` queries per path has `3 ^ (N / (32 t²)) ≤ 2 · paths + 1`. -/
theorem ppTree_omb_paths_lb {N t : ℕ} (ht : 1 ≤ t) (M : PPTreeMachine N) (hM : M.DepthLe t)
    (hcomp : ∀ x, M.eval x = ombBool N x) :
    (3 : ℝ) ^ (N / (32 * t ^ 2)) ≤ 2 * M.paths + 1 := by
  let q : (Fin N → Bool) → ℝ := fun x =>
    4 * (∑ p, boolToReal ((M.tree p).eval x)) - (2 * (M.paths : ℝ) + 1)
  have hq : q ∈ polySubmodule N t :=
    Submodule.sub_mem _ (Submodule.smul_mem _ (4 : ℝ) (M.accPoly_mem hM))
      (const_mem_polySubmodule _)
  refine beigel_omb_weight_degree_lb ht hq fun x => ⟨fun htrue => ?_, fun hfalse => ?_, ?_⟩
  · have hev : M.eval x = true := (hcomp x).trans htrue
    have hlt : M.paths < 2 * M.acc x := by simpa [PPTreeMachine.eval] using hev
    have hle : M.paths + 1 ≤ 2 * M.acc x := hlt
    have hR : (M.paths : ℝ) + 1 ≤ 2 * (M.acc x : ℝ) := by exact_mod_cast hle
    show 1 ≤ 4 * (∑ p, boolToReal ((M.tree p).eval x)) - (2 * (M.paths : ℝ) + 1)
    rw [← M.acc_cast]
    linarith
  · have hev : M.eval x = false := (hcomp x).trans hfalse
    have hge : 2 * M.acc x ≤ M.paths := by simpa [PPTreeMachine.eval] using hev
    have hR : 2 * (M.acc x : ℝ) ≤ M.paths := by exact_mod_cast hge
    show 4 * (∑ p, boolToReal ((M.tree p).eval x)) - (2 * (M.paths : ℝ) + 1) ≤ -1
    rw [← M.acc_cast]
    linarith
  · have hle : (M.acc x : ℝ) ≤ M.paths := by exact_mod_cast M.acc_le x
    have hnn : (0 : ℝ) ≤ M.acc x := Nat.cast_nonneg _
    show |4 * (∑ p, boolToReal ((M.tree p).eval x)) - (2 * (M.paths : ℝ) + 1)| ≤
      2 * M.paths + 1
    rw [← M.acc_cast, abs_le]
    constructor <;> linarith

/-! ## Section 3: Operational Oracle Machines and Slice Compilation -/

/-- Height of a clocked query tree: the maximum number of queries on a root-to-leaf path. -/
def qtHeight {α : Type} : ClockedOracle.QueryTree α → ℕ
  | .halt _ => 0
  | .query _ next => max (qtHeight (next false)) (qtHeight (next true)) + 1

/-- Unrolling a fueled operational machine for `fuel` steps yields height `≤ fuel`. -/
theorem unroll_height_le {C α : Type} (M : OracleFuel.Machine C α) :
    ∀ (fuel : ℕ) (c : C), qtHeight (OracleFuel.unroll M fuel c) ≤ fuel
  | 0, c => by simp [OracleFuel.unroll, qtHeight]
  | fuel + 1, c => by
      cases h : M c with
      | halt b => simp [OracleFuel.unroll, h, qtHeight]
      | step d =>
          simp only [OracleFuel.unroll, h]
          exact (unroll_height_le M fuel d).trans (Nat.le_succ _)
      | query q next =>
          simp only [OracleFuel.unroll, h, qtHeight]
          exact Nat.succ_le_succ (max_le (unroll_height_le M fuel (next false))
            (unroll_height_le M fuel (next true)))

/-- The oracle obtained by reading slice positions from `y` (via the partial index map `enc`) and
all other points from the background oracle `bg`. -/
def sliceOracle {α : Type} {N : ℕ} (enc : α → Option (Fin N)) (bg : α → Bool)
    (y : Fin N → Bool) : α → Bool :=
  fun q => match enc q with
    | some i => y i
    | none => bg q

/-- Compile a clocked query tree into a decision tree on the slice: slice queries become tree
nodes, other queries are answered by the background oracle, and a `none` leaf rejects. -/
def compileQT {α : Type} {N : ℕ} (enc : α → Option (Fin N)) (bg : α → Bool) :
    ClockedOracle.QueryTree α → DTree N
  | .halt b => .leaf (b.getD false)
  | .query q next =>
      match enc q with
      | some i => .node i (compileQT enc bg (next false)) (compileQT enc bg (next true))
      | none => compileQT enc bg (next (bg q))

/-- Compilation is faithful: the decision tree computes the tree outcome on the slice oracle. -/
theorem compileQT_eval {α : Type} {N : ℕ} (enc : α → Option (Fin N)) (bg : α → Bool)
    (y : Fin N → Bool) :
    ∀ T : ClockedOracle.QueryTree α,
      (compileQT enc bg T).eval y = (ClockedOracle.outcome T (sliceOracle enc bg y)).getD false
  | .halt b => rfl
  | .query q next => by
      cases h : enc q with
      | none =>
          simp only [compileQT, h, ClockedOracle.outcome, sliceOracle]
          exact compileQT_eval enc bg y (next (bg q))
      | some i =>
          simp only [compileQT, h, ClockedOracle.outcome, sliceOracle, DTree.eval]
          cases hy : y i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact compileQT_eval enc bg y (next false)
          · simp only [↓reduceIte]
            exact compileQT_eval enc bg y (next true)

/-- Compilation never increases the number of queries on a path. -/
theorem compileQT_depth_le {α : Type} {N : ℕ} (enc : α → Option (Fin N)) (bg : α → Bool) :
    ∀ T : ClockedOracle.QueryTree α, (compileQT enc bg T).depth ≤ qtHeight T
  | .halt b => by simp [compileQT, DTree.depth]
  | .query q next => by
      cases h : enc q with
      | none =>
          simp only [compileQT, h, qtHeight]
          exact (compileQT_depth_le enc bg (next (bg q))).trans (by
            cases bg q
            · exact (le_max_left _ _).trans (Nat.le_succ _)
            · exact (le_max_right _ _).trans (Nat.le_succ _))
      | some i =>
          simp only [compileQT, h, qtHeight, DTree.depth]
          exact Nat.succ_le_succ (max_le_max (compileQT_depth_le enc bg (next false))
            (compileQT_depth_le enc bg (next true)))

/-- A fueled operational `PP` oracle machine: path `p` starts in configuration `init p` and runs
for `fuel` steps; the machine accepts iff strictly more than half of the paths output `true`. -/
structure PPFuelMachine (C α : Type) where
  -- The deterministic operational oracle machine run on each path.
  M : OracleFuel.Machine C α
  -- Number of nondeterministic paths.
  paths : ℕ
  -- Initial configuration of each path.
  init : Fin paths → C
  -- Step budget of each path.
  fuel : ℕ

/-- Number of accepting paths of a fueled `PP` machine relative to oracle `A`. -/
def PPFuelMachine.acc {C α : Type} (P : PPFuelMachine C α) (A : α → Bool) : ℕ :=
  (Finset.univ.filter fun p => OracleFuel.evalOracle P.M A (P.init p) P.fuel = some true).card

/-- Strict-majority acceptance of a fueled `PP` machine relative to oracle `A`. -/
def PPFuelMachine.accepts {C α : Type} (P : PPFuelMachine C α) (A : α → Bool) : Bool :=
  decide (P.paths < 2 * P.acc A)

/-- The slice `PP` query machine induced by a fueled `PP` machine and a background oracle. -/
def PPFuelMachine.toTree {C α : Type} {N : ℕ} (P : PPFuelMachine C α)
    (enc : α → Option (Fin N)) (bg : α → Bool) : PPTreeMachine N where
  paths := P.paths
  tree := fun p => compileQT enc bg (OracleFuel.unroll P.M P.fuel (P.init p))

private theorem getD_false_eq_true_iff (o : Option Bool) : o.getD false = true ↔ o = some true := by
  cases o with
  | none => simp
  | some b => cases b <;> simp

/-- The induced slice machine agrees with the fueled machine on the slice oracle. -/
theorem PPFuelMachine.toTree_eval {C α : Type} {N : ℕ} (P : PPFuelMachine C α)
    (enc : α → Option (Fin N)) (bg : α → Bool) (y : Fin N → Bool) :
    (P.toTree enc bg).eval y = P.accepts (sliceOracle enc bg y) := by
  have hacc : (P.toTree enc bg).acc y = P.acc (sliceOracle enc bg y) := by
    unfold PPTreeMachine.acc PPFuelMachine.acc
    congr 1
    apply Finset.filter_congr
    intro p _
    show (compileQT enc bg (OracleFuel.unroll P.M P.fuel (P.init p))).eval y = true ↔ _
    rw [compileQT_eval, OracleFuel.unroll_outcome, getD_false_eq_true_iff]
  unfold PPTreeMachine.eval PPFuelMachine.accepts
  rw [hacc]
  rfl

/-- The induced slice machine makes at most `fuel` queries per path. -/
theorem PPFuelMachine.toTree_depthLe {C α : Type} {N : ℕ} (P : PPFuelMachine C α)
    (enc : α → Option (Fin N)) (bg : α → Bool) : (P.toTree enc bg).DepthLe P.fuel :=
  fun p => (compileQT_depth_le enc bg _).trans (unroll_height_le P.M P.fuel (P.init p))

/-- **Fueled `PP^A` machines induce low-order Perceptrons (`ppFuel_to_perceptron`):** for every
fueled `PP` oracle machine with fuel `t`, every slice encoding, and every background oracle, the
map from the slice contents `y` to acceptance is computed by an order-`≤ t` Perceptron. -/
theorem ppFuel_to_perceptron {C α : Type} {N : ℕ} (P : PPFuelMachine C α)
    (enc : α → Option (Fin N)) (bg : α → Bool) :
    ∃ Q : Perceptron N, Q.OrderLe P.fuel ∧ ∀ y, Q.eval y = P.accepts (sliceOracle enc bg y) := by
  obtain ⟨Q, hord, hcomp⟩ := ppTree_to_perceptron (P.toTree enc bg) (P.toTree_depthLe enc bg)
  exact ⟨Q, hord, fun y => (hcomp y).trans (P.toTree_eval enc bg y)⟩

/-- **Fueled `PP^A` path lower bound for `OMB` (`ppFuel_omb_paths_lb`):** if a fueled `PP`
oracle machine with fuel `t ≥ 1` computes `OMB_N` of the slice contents for every slice filling,
then `3 ^ (N / (32 t²)) ≤ 2 · paths + 1`. -/
theorem ppFuel_omb_paths_lb {C α : Type} {N : ℕ} (P : PPFuelMachine C α)
    (enc : α → Option (Fin N)) (bg : α → Bool) (ht : 1 ≤ P.fuel)
    (hcomp : ∀ y, P.accepts (sliceOracle enc bg y) = ombBool N y) :
    (3 : ℝ) ^ (N / (32 * P.fuel ^ 2)) ≤ 2 * P.paths + 1 :=
  ppTree_omb_paths_lb ht (P.toTree enc bg) (P.toTree_depthLe enc bg)
    fun y => (P.toTree_eval enc bg y).trans (hcomp y)

/-! ## Section 4: `THR ∘ C` Circuits and Restrictions -/

/-- A real-weighted threshold gate over arbitrary Boolean subfunctions (a `THR ∘ C` circuit when
the subfunctions come from a class `C`). -/
structure ThrOver (N : ℕ) where
  -- Number of subfunctions feeding the threshold gate.
  s : ℕ
  -- The subfunctions.
  sub : Fin s → (Fin N → Bool) → Bool
  -- Real weights of the threshold gate.
  w : Fin s → ℝ
  -- Real threshold of the gate.
  θ : ℝ

/-- Evaluate a threshold of subfunctions: `true` iff `θ ≤ ∑ w_j · [sub_j x]`. -/
noncomputable def ThrOver.eval {N : ℕ} (C : ThrOver N) (x : Fin N → Bool) : Bool :=
  decide (C.θ ≤ ∑ j, C.w j * boolToReal (C.sub j x))

/-- **Threshold of shallow decision trees (`thrOver_signRep`):** if every subfunction of `C` is
computed by a decision tree of depth `≤ d`, then `C` has threshold degree `≤ d`. -/
theorem thrOver_signRep {N d : ℕ} (C : ThrOver N)
    (hsub : ∀ j, ∃ T : DTree N, T.depth ≤ d ∧ ∀ x, T.eval x = C.sub j x) :
    HasThresholdDegLe (sgnFn C.eval) d := by
  choose T hTd hTe using hsub
  refine signRep_of_threshold C.θ (L := fun x => ∑ j, C.w j * boolToReal (C.sub j x)) ?_
    fun x => rfl
  have hfn : (fun x => ∑ j, C.w j * boolToReal (C.sub j x)) =
      ∑ j, C.w j • fun x => boolToReal ((T j).eval x) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hTe]
  rw [hfn]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (polySubmodule_mono (hTd j) (DTree.indicator_mem (T j)))

/-- Parity is additive over concatenation of inputs. -/
theorem parity_append {a b : ℕ} (y : Fin a → Bool) (z : Fin b → Bool) :
    parityBool (Fin.append y z) = xor (parityBool y) (parityBool z) := by
  have h1 := sgn_parityBool (Fin.append y z)
  have h2 := sgn_parityBool y
  have h3 := sgn_parityBool z
  simp only [sgnFn, walshChi] at h1 h2 h3
  rw [Fin.prod_univ_add] at h1
  simp only [Fin.append_left, Fin.append_right] at h1
  have hs : sgn (parityBool (Fin.append y z)) = sgn (xor (parityBool y) (parityBool z)) := by
    rw [sgn_xor, h1, h2, h3]
  have key : ∀ u v : Bool, sgn u = sgn v → u = v := by
    intro u v h
    cases u <;> cases v <;> first | rfl | (norm_num [sgn] at h)
  exact key _ _ hs

/-- Restrict a threshold circuit on `n' + e` variables by fixing the last `e` inputs to `zt`. -/
def ThrOver.restrictTail {n' e : ℕ} (C : ThrOver (n' + e)) (zt : Fin e → Bool) : ThrOver n' where
  s := C.s
  sub := fun j y => C.sub j (Fin.append y zt)
  w := C.w
  θ := C.θ

/-- Evaluating a tail restriction equals evaluating the circuit on the padded input. -/
theorem ThrOver.restrictTail_eval {n' e : ℕ} (C : ThrOver (n' + e)) (zt : Fin e → Bool)
    (y : Fin n' → Bool) : (C.restrictTail zt).eval y = C.eval (Fin.append y zt) := rfl

/-- **Restriction-to-perceptron lower bound for `PARITY` (`thrOver_parity_restriction_lb`):**
let `C` be a `THR ∘ C` circuit on `n' + e` variables with `1 ≤ n'`. If fixing the last `e`
inputs to `zt` collapses every subfunction to a decision tree of depth `≤ d < n'`, then `C`
does not compute `PARITY_{n' + e}`. -/
theorem thrOver_parity_restriction_lb {n' e d : ℕ} (hn' : 1 ≤ n') (hd : d < n')
    (C : ThrOver (n' + e)) (zt : Fin e → Bool)
    (hcollapse : ∀ j, ∃ T : DTree n', T.depth ≤ d ∧ ∀ y, T.eval y = C.sub j (Fin.append y zt)) :
    ¬ ∀ x, C.eval x = parityBool x := by
  intro hcomp
  have hsr := thrOver_signRep (C.restrictTail zt) hcollapse
  have heq : (C.restrictTail zt).eval = fun y => xor (parityBool y) (parityBool zt) := by
    funext y
    rw [ThrOver.restrictTail_eval, hcomp, parity_append]
  rw [heq] at hsr
  have hpar : HasThresholdDegLe (sgnFn (parityBool (n := n'))) d := by
    cases hz : parityBool zt with
    | false =>
        have hfn : (fun y : Fin n' → Bool => xor (parityBool y) false) = parityBool := by
          funext y; simp
        rw [hz, hfn] at hsr
        exact hsr
    | true =>
        rw [hz] at hsr
        have hnot := hasThresholdDegLe_not hsr
        have hfn : (fun y : Fin n' → Bool => !(xor (parityBool y) true)) = parityBool := by
          funext y; cases parityBool y <;> rfl
        rw [hfn] at hnot
        exact hnot
  exact (parity_deg_exact_lb hn').2 (hasThresholdDegLe_mono (by omega) hpar)

/-- **`THR ∘ DT` lower bound for `AND_m ∘ OR_{4m²}` (`thrOver_mp_dtree_lb`):** a threshold of
decision trees of depth `≤ d < m` does not compute `AND_m ∘ OR_{4m²}`. -/
theorem thrOver_mp_dtree_lb {m d : ℕ} (hm : 1 ≤ m) (hd : d < m) (C : ThrOver (m * (4 * m ^ 2)))
    (hsub : ∀ j, ∃ T : DTree (m * (4 * m ^ 2)), T.depth ≤ d ∧ ∀ x, T.eval x = C.sub j x) :
    ¬ ∀ x, C.eval x = mpAndOr m (4 * m ^ 2) x := by
  intro hcomp
  have hsr := thrOver_signRep C hsub
  have heq : C.eval = mpAndOr m (4 * m ^ 2) := funext hcomp
  rw [heq] at hsr
  exact mpAndOr_thresholdDeg_lb hm hd hsr

/-! ## Section 5: `AC⁰` Formulas and Upper Bounds -/

/-- Unbounded fan-in `AND`/`OR` formulas over literals on `N` variables. -/
inductive AC0F (N : ℕ) : Type
  -- The literal `x_i = b`.
  | lit : Fin N → Bool → AC0F N
  -- An `AND` gate of fan-in `k`.
  | andG : (k : ℕ) → (Fin k → AC0F N) → AC0F N
  -- An `OR` gate of fan-in `k`.
  | orG : (k : ℕ) → (Fin k → AC0F N) → AC0F N

/-- Evaluate an `AC⁰` formula. -/
def AC0F.eval {N : ℕ} : AC0F N → (Fin N → Bool) → Bool
  | .lit i b, x => x i == b
  | .andG _ cs, x => decide (∀ j, (cs j).eval x = true)
  | .orG _ cs, x => decide (∃ j, (cs j).eval x = true)

/-- Depth of an `AC⁰` formula: literals have depth `0`, each gate adds `1`. -/
def AC0F.depth {N : ℕ} : AC0F N → ℕ
  | .lit _ _ => 0
  | .andG _ cs => (Finset.univ.sup fun j => (cs j).depth) + 1
  | .orG _ cs => (Finset.univ.sup fun j => (cs j).depth) + 1

/-- Size of an `AC⁰` formula: the number of gates and literal leaves. -/
def AC0F.size {N : ℕ} : AC0F N → ℕ
  | .lit _ _ => 1
  | .andG _ cs => (∑ j, (cs j).size) + 1
  | .orG _ cs => (∑ j, (cs j).size) + 1

/-- The coordinate of entry `(i, j)` of an `m × k` grid. -/
def gridIdx {m k : ℕ} (i : Fin m) (j : Fin k) : Fin (m * k) :=
  ⟨i.val * k + j.val, by
    calc
      i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * k := (Nat.succ_mul _ _).symm
      _ ≤ m * k := Nat.mul_le_mul_right k i.isLt⟩

/-- The depth-`2` formula `⋀_{i < m} ⋁_{j < k} x_{i, j}`. -/
def mpCircuit (m k : ℕ) : AC0F (m * k) :=
  .andG m fun i => .orG k fun j => .lit (gridIdx i j) true

/-- `mpCircuit m k` computes `AND_m ∘ OR_k`. -/
theorem mpCircuit_eval (m k : ℕ) (x : Fin (m * k) → Bool) :
    (mpCircuit m k).eval x = mpAndOr m k x := by
  simp only [mpCircuit, AC0F.eval, mpAndOr, blockUnflatten, gridIdx, beq_true, decide_eq_true_eq]
  rfl

/-- `mpCircuit m k` has depth at most `2`. -/
theorem mpCircuit_depth_le (m k : ℕ) : (mpCircuit m k).depth ≤ 2 := by
  simp only [mpCircuit, AC0F.depth]
  have hinner : (Finset.univ.sup fun i : Fin m =>
      (Finset.univ.sup fun _ : Fin k => (0 : ℕ)) + 1) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    simp
  omega

/-- `mpCircuit m k` has exactly `m * (k + 1) + 1` gates and literal leaves. -/
theorem mpCircuit_size (m k : ℕ) : (mpCircuit m k).size = m * (k + 1) + 1 := by
  simp only [mpCircuit, AC0F.size, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-- **`AND_m ∘ OR_k` lies in `THR ∘ AC⁰` (`mp_in_thr_ac0`):** a single threshold gate over the
depth-`2` formula `mpCircuit m k` computes it. -/
theorem mp_in_thr_ac0 (m k : ℕ) :
    ∃ C : ThrOver (m * k), C.s = 1 ∧ (∀ j, C.sub j = (mpCircuit m k).eval) ∧
      ∀ x, C.eval x = mpAndOr m k x := by
  refine ⟨⟨1, fun _ => (mpCircuit m k).eval, fun _ => 1, 1⟩, rfl, fun _ => rfl, fun x => ?_⟩
  show decide ((1 : ℝ) ≤ ∑ _j : Fin 1, 1 * boolToReal ((mpCircuit m k).eval x)) = _
  rw [mpCircuit_eval]
  cases mpAndOr m k x <;> simp [boolToReal]

/-! ## Section 6: `OMB` in `P^{NP^A}` by Binary Search -/

/-- The `NP^A` query "some index `i` with `c ≤ i < 2ⁿ` lies in the slice `A`". -/
def existsAbove (n : ℕ) (A : ℕ → Bool) (c : ℕ) : Bool :=
  (List.range (2 ^ n)).any fun i => decide (c ≤ i) && A i

/-- `existsAbove n A c` holds iff some `i` with `c ≤ i < 2ⁿ` satisfies `A i`. -/
theorem existsAbove_eq_true_iff (n : ℕ) (A : ℕ → Bool) (c : ℕ) :
    existsAbove n A c = true ↔ ∃ i, i < 2 ^ n ∧ c ≤ i ∧ A i = true := by
  simp [existsAbove, List.any_eq_true, List.mem_range]

/-- Binary-search stage: with `r` bits left to determine above the lower bound `L`. -/
def ombSearchAux : ℕ → ℕ → ClockedOracle.QueryTree ℕ
  | 0, L => .halt (some (decide (L % 2 = 1)))
  | r + 1, L => .query (L + 2 ^ r) fun b => if b then ombSearchAux r (L + 2 ^ r) else ombSearchAux r L

/-- The full search: first ask whether the slice is nonempty, then binary-search its maximum. -/
def ombSearchTree (n : ℕ) : ClockedOracle.QueryTree ℕ :=
  .query 0 fun b => if b then ombSearchAux n 0 else .halt (some false)

/-- Each binary-search stage asks exactly one query per remaining bit. -/
theorem ombSearchAux_height : ∀ r L : ℕ, qtHeight (ombSearchAux r L) = r
  | 0, L => rfl
  | r + 1, L => by
      simp only [ombSearchAux, qtHeight, Bool.false_eq_true, ↓reduceIte,
        ombSearchAux_height r, max_self]

/-- The full search asks `n + 1` adaptive queries on every path. -/
theorem ombSearchTree_height (n : ℕ) : qtHeight (ombSearchTree n) = n + 1 := by
  simp only [ombSearchTree, qtHeight, Bool.false_eq_true, ↓reduceIte, ombSearchAux_height]
  omega

/-- Correctness of a binary-search stage: if the largest index `M < 2ⁿ` in the slice satisfies
`L ≤ M < L + 2^r`, the stage outputs the parity bit of `M`. -/
theorem ombSearchAux_outcome (n : ℕ) (A : ℕ → Bool) (M : ℕ) (hM : M < 2 ^ n) (hAM : A M = true)
    (hmax : ∀ j, M < j → j < 2 ^ n → A j = false) :
    ∀ r L : ℕ, L ≤ M → M < L + 2 ^ r →
      ClockedOracle.outcome (ombSearchAux r L) (existsAbove n A) = some (decide (M % 2 = 1))
  | 0, L, hL, hLM => by
      have hML : M = L := by simp at hLM; omega
      subst hML
      rfl
  | r + 1, L, hL, hLM => by
      simp only [ombSearchAux, ClockedOracle.outcome]
      by_cases hup : L + 2 ^ r ≤ M
      · have hq : existsAbove n A (L + 2 ^ r) = true :=
          (existsAbove_eq_true_iff n A _).mpr ⟨M, hM, hup, hAM⟩
        rw [hq]
        simp only [↓reduceIte]
        refine ombSearchAux_outcome n A M hM hAM hmax r (L + 2 ^ r) hup ?_
        rw [pow_succ] at hLM
        omega
      · have hq : existsAbove n A (L + 2 ^ r) = false := by
          cases hv : existsAbove n A (L + 2 ^ r)
          · rfl
          · obtain ⟨i, hi, hci, hAi⟩ := (existsAbove_eq_true_iff n A _).mp hv
            have := hmax i (by omega) hi
            rw [this] at hAi
            exact absurd hAi Bool.false_ne_true
        rw [hq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ombSearchAux_outcome n A M hM hAM hmax r L hL (by omega)

/-- View a slice filling `x : Fin (2ⁿ) → Bool` as a predicate on natural-number indices. -/
def sliceToNat {n : ℕ} (x : Fin (2 ^ n) → Bool) : ℕ → Bool :=
  fun i => if h : i < 2 ^ n then x ⟨i, h⟩ else false

/-- **`OMB` is in `P^{NP^A}` with `n + 1` adaptive queries (`ombSearchTree_outcome`):** on every
slice filling `x` of `2ⁿ` oracle bits, the binary search answered by the `NP^A` predicate
`existsAbove` outputs `OMB_{2ⁿ}(x)`. -/
theorem ombSearchTree_outcome (n : ℕ) (x : Fin (2 ^ n) → Bool) :
    ClockedOracle.outcome (ombSearchTree n) (existsAbove n (sliceToNat x)) =
      some (ombBool (2 ^ n) x) := by
  simp only [ombSearchTree, ClockedOracle.outcome]
  by_cases hex : ∃ i : Fin (2 ^ n), x i = true
  · let T : Finset (Fin (2 ^ n)) := Finset.univ.filter fun i => x i = true
    have hTne : T.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let k : Fin (2 ^ n) := T.max' hTne
    have hk_true : x k = true := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
    have hk_max : ∀ j : Fin (2 ^ n), k.val < j.val → x j = false := by
      intro j hj
      by_contra hne
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hne⟩
      exact absurd hj (not_lt.mpr (Finset.le_max' T j hjT))
    have hq0 : existsAbove n (sliceToNat x) 0 = true := by
      refine (existsAbove_eq_true_iff n _ 0).mpr ⟨k.val, k.isLt, Nat.zero_le _, ?_⟩
      simp [sliceToNat, k.isLt, hk_true]
    rw [hq0]
    simp only [↓reduceIte]
    have hAM : sliceToNat x k.val = true := by simp [sliceToNat, k.isLt, hk_true]
    have hmaxN : ∀ j, k.val < j → j < 2 ^ n → sliceToNat x j = false := by
      intro j hj hjn
      simp only [sliceToNat, hjn, ↓reduceDIte]
      exact hk_max ⟨j, hjn⟩ hj
    rw [ombSearchAux_outcome n (sliceToNat x) k.val k.isLt hAM hmaxN n 0 (Nat.zero_le _)
      (by simp [k.isLt]), ombBool_eq_of_max x k hk_true hk_max]
  · push Not at hex
    have hall : x = fun _ => false := funext fun i => by simpa using hex i
    have hq0 : existsAbove n (sliceToNat x) 0 = false := by
      cases hv : existsAbove n (sliceToNat x) 0
      · rfl
      · obtain ⟨i, hi, _, hAi⟩ := (existsAbove_eq_true_iff n _ 0).mp hv
        simp only [sliceToNat, hi, ↓reduceDIte] at hAi
        exact absurd hAi (hex ⟨i, hi⟩)
    rw [hq0, hall, ombBool_all_false]
    rfl

/-- `AND_m ∘ OR_k` is the conjunction of `m` parallel existential (`NP^A`-type) row queries. -/
theorem mpAndOr_eq_and_of_row_queries (m k : ℕ) (x : Fin (m * k) → Bool) :
    mpAndOr m k x = (List.finRange m).all fun i => decide (∃ j : Fin k, x (gridIdx i j) = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [mpAndOr, blockUnflatten, gridIdx, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq]
  constructor
  · intro h i
    exact decide_eq_true (of_decide_eq_true h i)
  · intro h
    exact decide_eq_true fun i => of_decide_eq_true (h i)

end PNP.BeigelAC0PerceptronSwitchingCore
