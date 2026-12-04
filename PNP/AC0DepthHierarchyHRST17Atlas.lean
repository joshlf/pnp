/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.HRST17SipserFunctionCore
import PNP.HRST17ProjectionSwitchingCore
import PNP.HRST17AverageCaseDepthHierarchyTheorem
import PNP.AC0ParityLowerBound
import PNP.AC0FregeDepthHierarchyAtlas
import PNP.AC0FregeDepthHierarchyLB
import PNP.AC0FregeMultiSwitchingCore
import PNP.NaturalProofsBarrier

/-!
# Average-Case `AC⁰` Depth Hierarchy Atlas (`PNP.AC0DepthHierarchyHRST17Atlas`)

This module lifts the unconditional average-case `AC⁰` depth hierarchy theorem of Håstad, Rossman,
Servedio, & Tan (*J. ACM* 64(5):Article 35, 2017, `doi:10.1145/3095799`; *FOCS 2015*,
`doi:10.1109/focs.2015.67`) from the layered alternating-tree model `PNP.HRST17.LayeredAC0` directly
to the repository's live DAG circuit model `PNP.AC0ParityLowerBound.AC0Circuit`, and packages the
complete 4-module chain alongside the live `AC⁰`, `AC⁰`-Frege, and Razborov–Rudich natural-proofs
landmarks.

## Main Components

1. **Live `AC0Circuit` Upper Bound (`sipserToAC0Circuit`, `sipserToAC0Circuit_spec`):**
   Compiles every calibrated depth-`d` balanced Sipser tree `hrst17Sipser d m` (`d ≥ 2`, `m ≥ 1`)
   into a well-formed, `mod3`-free `AC0Circuit` of `varCount = hrst17VarCount d m`, exact depth `d`,
   gate count `≤ 2 * hrst17VarCount d m` (namely `N` input wires plus `sipserGateCount ≤ N`
   alternating `OR`/`AND` gates), and exact input-for-input agreement on `wordOfFun x`.
2. **Dual-Rail DAG-to-Layered Unwinding (`ac0CircuitToLayered`, `ac0CircuitToLayered_spec`):**
   Converts any well-formed, `mod3`-free `AC0Circuit` of depth `≤ L` (`1 ≤ L`) into a
   `LayeredAC0 C.varCount L` circuit with dynamically chosen root polarity `isOrC` by pushing
   `.neg` gates to literals via De Morgan's laws and collapsing same-polarity DAG chains onto a
   duplicate-free frontier of size `≤ 2 * C.gates.length` per layer, yielding exact evaluation
   equivalence and an explicit tree-size bound `gateCount ≤ (2 * C.gates.length + 1) ^ L`.
3. **Live `AC0Circuit` Average-Case & Worst-Case Separations
   (`hrst17_live_ac0circuit_avg_sep`, `hrst17_live_ac0circuit_worst_case_sep`):**
   Proves unconditionally for every `d ≥ 2` and `h ≥ 6` (`m = 2 * h`) that every well-formed,
   `mod3`-free `AC0Circuit` `C` of `varCount = N`, `C.depth ≤ d - 1`, and
   `(2 * C.gates.length + 1) ^ (d - 1) ≤ 2 ^ (2 ^ (m - 1))` satisfies
   `uniformAgree (fun x => C.eval (wordOfFun x)) (hrst17Sipser d m hd hm) ≤ 1 / 2 + (20 * m + d) * (1 / 2) ^ h`,
   and deduces strict worst-case separation at `h = max 6 (d + 10)`.
4. **Unified Grand Atlas (`ac0_depth_hierarchy_hrst17_atlas`):**
   Conjoins the full 4-module HRST17 chain with `AC0ParityLowerBound.parity_not_in_AC0`,
   `AC0ParityLowerBound.ac0_prf_distinguished`, `AC0FregeDepthHierarchyAtlas.ac0Frege_depth_hierarchy_grand_atlas`,
   `AC0FregeDepthHierarchyLB.ac0Frege_strict_depth_separation`,
   `AC0FregeMultiSwitchingCore.ac0Frege_depthSepCNF_pullback_lb`, and
   `NaturalProofsBarrier.razborov_rudich_barrier`.

## Modeling Boundaries & Quantitative Scope

- **Circuit class:** `isPureAC0` restricts `AC0ParityLowerBound.AC0Circuit` to the pure
  `AC⁰` basis (`const`, `input`, `neg`, `andGate`, `orGate`), excluding `mod3` gates.
- **Quantitative parameters:** For depth `d ≥ 2` and scale `m = 2 * h` (`h ≥ 6`), the balanced
  Sipser family has `N = hrst17VarCount d m` variables, bottom fan-in `8 * m`, and internal/top
  fan-ins bounded by `16 * m * 2 ^ (8 * m)` (so `N ≤ (16 * m * 2 ^ (8 * m)) ^ d`, giving
  `2 ^ m ≥ N ^ (1 / (9 * d))` for large `m`). The proved lower bound holds for all `LayeredAC0`
  trees of `gateCount ≤ 2 ^ (2 ^ (m - 1))` (and hence all live `AC0Circuit` DAGs with
  `(2 * C.gates.length + 1) ^ (d - 1) ≤ 2 ^ (2 ^ (m - 1))`), with correlation bound
  `uniformAgree ≤ 1 / 2 + (20 * m + d) * 2 ^ (-h) = 1 / 2 + O((m + d) * 2 ^ (-m / 2))`. This
  unconditionally establishes `1 / 2 + o(1)` average-case inapproximability against
  stretched-exponential `AC⁰_{d-1}` circuits, while leaving the tighter paper-optimal
  `2 ^ (-Ω(n ^ (1 / (d - 1))))` correlation tail as a sharper quantitative target.
-/

namespace PNP.AC0DepthHierarchyHRST17Atlas

open PNP.OracleCircuit
open PNP.AC0ParityLowerBound
open PNP.AC0FregeDepthHierarchyAtlas
open PNP.AC0FregeDepthHierarchyLB
open PNP.AC0FregeMultiSwitchingCore
open PNP.NaturalProofsBarrier
open PNP.HRST17SipserFunctionCore
open PNP.HRST17

/-! ### Section 1: Input-Word Bridge, Pure `AC⁰` Predicate, and Wire Evaluation/Depth Lemmas -/

/-- Convert a Boolean function `x : Fin n → Bool` into an `OracleCircuit.Word` (`List Bool`). -/
def wordOfFun {n : ℕ} (x : Fin n → Bool) : OracleCircuit.Word :=
  List.ofFn x

/-- Looking up index `i : Fin n` in `wordOfFun x` returns `x i`. -/
theorem lookup_wordOfFun {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    OracleCircuit.lookup (wordOfFun x) i.val = x i := by
  unfold OracleCircuit.lookup wordOfFun
  rw [List.getElem?_ofFn]
  simp [i.isLt]

/-- Predicate asserting that an `AC0Circuit` uses only the pure `AC⁰` gate basis (`const`, `input`,
`neg`, `andGate`, `orGate`), with no `mod3` gates. -/
def isPureAC0 (C : AC0Circuit) : Prop :=
  ∀ g ∈ C.gates, ∀ srcs, g ≠ .mod3 srcs

/-- Value of wire `i` in `AC0Circuit` `C` on input word `x`. -/
def wireVal (C : AC0Circuit) (x : OracleCircuit.Word) (i : ℕ) : Bool :=
  OracleCircuit.lookup (ac0EvalGates x C.gates []) i

/-- Depth of wire `i` in `AC0Circuit` `C` (`0` for out-of-range indices). -/
def wireDepth (C : AC0Circuit) (i : ℕ) : ℕ :=
  (ac0Depths C.gates).getD i 0

private theorem ac0EvalGates_len (x : OracleCircuit.Word) (gs : List AC0GateOp) (prev : List Bool) :
    (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold ac0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g rest ih =>
    rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem ac0EvalGates_append (x : OracleCircuit.Word) (gs₁ gs₂ : List AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) := by
  unfold ac0EvalGates; exact List.foldl_append

private theorem ac0EvalGates_lookup_lt (x : OracleCircuit.Word) (gs : List AC0GateOp) (prev : List Bool)
    (i : ℕ) (hi : i < prev.length) :
    OracleCircuit.lookup (ac0EvalGates x gs prev) i = OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g rest ih =>
    unfold ac0EvalGates at ih ⊢
    rw [List.foldl_cons]
    have hlt : i < (prev ++ [g.eval x prev]).length := by rw [List.length_append]; omega
    rw [ih (prev ++ [g.eval x prev]) hlt]
    unfold OracleCircuit.lookup; rw [List.getElem?_append_left hi]

private theorem ac0Depths_foldl_len (gs : List AC0GateOp) (ds : List ℕ) :
    (gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g rest ih =>
    rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem ac0Depths_len (gs : List AC0GateOp) : (ac0Depths gs).length = gs.length := by
  unfold ac0Depths; simpa using ac0Depths_foldl_len gs []

private theorem ac0Depths_foldl_getD_lt (gs : List AC0GateOp) (ds : List ℕ) (i : ℕ)
    (hi : i < ds.length) :
    (gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g rest ih =>
    rw [List.foldl_cons]
    have hlt : i < (ds ++ [ac0GateDepth ds g]).length := by rw [List.length_append]; omega
    rw [ih (ds ++ [ac0GateDepth ds g]) hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_foldl_max_bounds (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl max init ∧ ∀ a ∈ l, a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons y ys ih =>
    have ⟨h1, h2⟩ := ih (max init y)
    refine ⟨le_trans (le_max_left _ _) h1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a hmem

private theorem list_foldl_max_le (l : List ℕ) (init M : ℕ) (hi : init ≤ M)
    (hl : ∀ a ∈ l, a ≤ M) : l.foldl max init ≤ M := by
  induction l generalizing init with
  | nil => exact hi
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact ih (max init y) (max_le hi (hl y List.mem_cons_self))
      (fun a ha => hl a (List.mem_cons_of_mem _ ha))

private theorem foldl_max_getD_bounds (ds : List ℕ) (srcs : List ℕ) (init : ℕ) :
    init ≤ srcs.foldl (fun acc s => max acc (ds.getD s 0)) init ∧
    ∀ s ∈ srcs, ds.getD s 0 ≤ srcs.foldl (fun acc s => max acc (ds.getD s 0)) init := by
  induction srcs generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons s rest ih =>
    have ⟨h1, h2⟩ := ih (max init (ds.getD s 0))
    refine ⟨le_trans (le_max_left _ _) h1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a hmem

private theorem foldl_max_getD_le (ds : List ℕ) (srcs : List ℕ) (init M : ℕ) (hi : init ≤ M)
    (hl : ∀ s ∈ srcs, ds.getD s 0 ≤ M) :
    srcs.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ M := by
  induction srcs generalizing init with
  | nil => exact hi
  | cons s rest ih =>
    rw [List.foldl_cons]
    exact ih (max init (ds.getD s 0)) (max_le hi (hl s List.mem_cons_self))
      (fun a ha => hl a (List.mem_cons_of_mem _ ha))

private theorem list_split_at {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    l = l.take i ++ [l[i]] ++ l.drop (i + 1) := by
  have h2 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  calc l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
    _ = l.take i ++ (l[i] :: l.drop (i + 1)) := by rw [h2]
    _ = l.take i ++ [l[i]] ++ l.drop (i + 1) := by simp

/-- Wire `i` evaluates its own gate `C.gates[i]` against the prefix of wires `< i`. -/
theorem wireVal_at_gate (C : AC0Circuit) (x : OracleCircuit.Word) (i : ℕ) (hi : i < C.gates.length) :
    wireVal C x i = (C.gates[i]).eval x (ac0EvalGates x (C.gates.take i) []) := by
  unfold wireVal
  conv_lhs => rw [list_split_at C.gates i hi]
  rw [ac0EvalGates_append, ac0EvalGates_append]
  have hlen : (ac0EvalGates x (C.gates.take i) []).length = i := by
    rw [ac0EvalGates_len, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (le_of_lt hi)]
  have hstep : ac0EvalGates x [C.gates[i]] (ac0EvalGates x (C.gates.take i) []) =
      ac0EvalGates x (C.gates.take i) [] ++ [(C.gates[i]).eval x (ac0EvalGates x (C.gates.take i) [])] := rfl
  rw [hstep]
  have hlt : i < (ac0EvalGates x (C.gates.take i) [] ++
      [(C.gates[i]).eval x (ac0EvalGates x (C.gates.take i) [])]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  rw [ac0EvalGates_lookup_lt _ _ _ i hlt]
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]; rfl

/-- Any prior wire `s < i` has the same value in `ac0EvalGates x (C.gates.take i) []` as in `wireVal C x s`. -/
theorem wireVal_take_eq (C : AC0Circuit) (x : OracleCircuit.Word) (i s : ℕ)
    (hi : i ≤ C.gates.length) (hs : s < i) :
    OracleCircuit.lookup (ac0EvalGates x (C.gates.take i) []) s = wireVal C x s := by
  unfold wireVal
  conv_rhs => rw [← List.take_append_drop i C.gates]
  rw [ac0EvalGates_append]
  have hlen : (ac0EvalGates x (C.gates.take i) []).length = i := by
    rw [ac0EvalGates_len, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hi]
  exact (ac0EvalGates_lookup_lt x (C.gates.drop i) (ac0EvalGates x (C.gates.take i) []) s
    (by rw [hlen]; exact hs)).symm

/-- Depth of wire `i` equals `ac0GateDepth` evaluated on the prefix `ac0Depths (C.gates.take i)`. -/
theorem wireDepth_at_gate (C : AC0Circuit) (i : ℕ) (hi : i < C.gates.length) :
    wireDepth C i = ac0GateDepth (ac0Depths (C.gates.take i)) C.gates[i] := by
  unfold wireDepth ac0Depths
  conv_lhs => rw [list_split_at C.gates i hi]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hpre : ((C.gates.take i).foldl (fun ds g => ds ++ [ac0GateDepth ds g]) []).length = i := by
    rw [ac0Depths_foldl_len, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (le_of_lt hi)]
  have hlt : i < ((C.gates.take i).foldl (fun ds g => ds ++ [ac0GateDepth ds g]) [] ++
      [ac0GateDepth ((C.gates.take i).foldl (fun ds g => ds ++ [ac0GateDepth ds g]) []) C.gates[i]]).length := by
    rw [List.length_append, List.length_singleton, hpre]; omega
  rw [ac0Depths_foldl_getD_lt _ _ i hlt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpre]), hpre, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

/-- Any prior wire `s < i` has the same depth in `ac0Depths (C.gates.take i)` as in `wireDepth C s`. -/
theorem wireDepth_take_eq (C : AC0Circuit) (i s : ℕ) (hi : i ≤ C.gates.length) (hs : s < i) :
    (ac0Depths (C.gates.take i)).getD s 0 = wireDepth C s := by
  unfold wireDepth ac0Depths
  conv_rhs => rw [← List.take_append_drop i C.gates]
  rw [List.foldl_append]
  have hlen : ((C.gates.take i).foldl (fun ds g => ds ++ [ac0GateDepth ds g]) []).length = i := by
    rw [ac0Depths_foldl_len, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hi]
  exact (ac0Depths_foldl_getD_lt (C.gates.drop i) _ s (by rw [hlen]; exact hs)).symm

/-- Every gate index `i < C.gates.length` satisfies `wireDepth C i ≤ C.depth`. -/
theorem wireDepth_le_depth (C : AC0Circuit) (i : ℕ) (hi : i < C.gates.length) :
    wireDepth C i ≤ C.depth := by
  unfold wireDepth AC0Circuit.depth
  set ds := ac0Depths C.gates
  have hlen : i < ds.length := by rw [ac0Depths_len]; exact hi
  have hget : ds.getD i 0 = ds[i]'hlen := by simp [List.getD_eq_getElem?_getD, hlen]
  rw [hget]
  exact (list_foldl_max_bounds ds 0).2 _ (List.getElem_mem hlen)

/-! ### Section 2: Compiling `hrst17Sipser d m` to Live `AC0Circuit` -/

/-- Recursively emit the read-once alternating `OR`/`AND` tree for `sipserEval topIsOr ws` over
input variables `varBase, ..., varBase + leafCount ws - 1`, appending gates to `acc` and returning
`(newGates, outputWire)`. -/
def emitSipserGates (varBase : ℕ) (topIsOr : Bool) :
    (ws : List ℕ) → List AC0GateOp → List AC0GateOp × ℕ
  | [], acc => (acc ++ [.input varBase], acc.length)
  | w :: rest, acc =>
    let step : ℕ → (List AC0GateOp × List ℕ) → (List AC0GateOp × List ℕ) := fun b st =>
      let res := emitSipserGates (varBase + b * leafCount rest) (!topIsOr) rest st.1
      (res.1, st.2 ++ [res.2])
    let (acc', childWires) := (List.range w).foldl (fun st b => step b st) (acc, [])
    let gate := if topIsOr then AC0GateOp.orGate childWires else AC0GateOp.andGate childWires
    (acc' ++ [gate], acc'.length)

private theorem list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ) (hi : i < l₁.length) :
    l₁[i]'hi = l₂[i]'(h ▸ hi) := by
  subst h; rfl

private theorem emitSipserGates_spec :
    ∀ (ws : List ℕ) (_hpos : ∀ w ∈ ws, 0 < w) (varBase : ℕ) (topIsOr : Bool) (acc : List AC0GateOp)
      (vc : ℕ) (_hvc : varBase + leafCount ws ≤ vc),
      let res := emitSipserGates varBase topIsOr ws acc
      (∃ extra, res.1 = acc ++ extra ∧
        extra.length = sipserGateCount ws + leafCount ws ∧
        (∀ g ∈ extra, ∀ srcs, g ≠ .mod3 srcs)) ∧
      res.2 < res.1.length ∧
      (∀ i (hi : i < res.1.length), acc.length ≤ i → (res.1[i]'hi).valid vc i = true) ∧
      ((ac0Depths res.1).getD res.2 0 = ws.length ∧
        ∀ i, acc.length ≤ i → i < res.1.length → (ac0Depths res.1).getD i 0 ≤ ws.length) ∧
      (∀ x : OracleCircuit.Word, OracleCircuit.lookup (ac0EvalGates x res.1 []) res.2 =
        sipserEval topIsOr ws (fun i => OracleCircuit.lookup x (varBase + i.val)))
  | [], _, varBase, topIsOr, acc, vc, hvc => by
    dsimp only [emitSipserGates, sipserGateCount, leafCount, List.length_nil] at hvc ⊢
    refine ⟨⟨[.input varBase], rfl, rfl, fun g hg _ h => by simp at hg; subst hg; cases h⟩,
      by rw [List.length_append, List.length_singleton]; omega, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro i hi hge
      have hieq : i = acc.length := by rw [List.length_append, List.length_singleton] at hi; omega
      subst hieq; simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        AC0GateOp.valid, decide_eq_true_eq]; omega
    · unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (ac0Depths acc ++ [0]).getD acc.length 0 = 0
      have hlen : (ac0Depths acc).length = acc.length := ac0Depths_len acc
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    · intro i hge hlt
      have hieq : i = acc.length := by rw [List.length_append, List.length_singleton] at hlt; omega
      subst hieq; unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (ac0Depths acc ++ [0]).getD acc.length 0 ≤ 0
      have hlen : (ac0Depths acc).length = acc.length := ac0Depths_len acc
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, le_refl]
    · intro x
      rw [ac0EvalGates_append]
      have hlen : (ac0EvalGates x acc []).length = acc.length := by
        rw [ac0EvalGates_len, List.length_nil, Nat.zero_add]
      change OracleCircuit.lookup (ac0EvalGates x acc [] ++
        [(AC0GateOp.input varBase).eval x (ac0EvalGates x acc [])]) acc.length = _
      simp only [OracleCircuit.lookup, AC0GateOp.eval, sipserEval,
        List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
  | w :: rest, hpos, varBase, topIsOr, acc, vc, hvc => by
    have hw : 0 < w := hpos w List.mem_cons_self
    have hrest_pos : ∀ r ∈ rest, 0 < r := fun r hr => hpos r (List.mem_cons_of_mem _ hr)
    let step : ℕ → (List AC0GateOp × List ℕ) → (List AC0GateOp × List ℕ) := fun b st =>
      let res := emitSipserGates (varBase + b * leafCount rest) (!topIsOr) rest st.1
      (res.1, st.2 ++ [res.2])
    have hloop : ∀ (k : ℕ) (_hk : k ≤ w),
        let p := (List.range k).foldl (fun st b => step b st) (acc, [])
        (∃ extra, p.1 = acc ++ extra ∧
          extra.length = k * (sipserGateCount rest + leafCount rest) ∧
          (∀ g ∈ extra, ∀ srcs, g ≠ .mod3 srcs)) ∧
        p.2.length = k ∧
        (∀ idx (hidx : idx < p.2.length), p.2[idx]'hidx < p.1.length) ∧
        (∀ i (hi : i < p.1.length), acc.length ≤ i → (p.1[i]'hi).valid vc i = true) ∧
        ((∀ idx (hidx : idx < p.2.length), (ac0Depths p.1).getD (p.2[idx]'hidx) 0 = rest.length) ∧
          ∀ i, acc.length ≤ i → i < p.1.length → (ac0Depths p.1).getD i 0 ≤ rest.length) ∧
        (∀ x : OracleCircuit.Word, ∀ idx (hidx : idx < p.2.length),
          OracleCircuit.lookup (ac0EvalGates x p.1 []) (p.2[idx]'hidx) =
            sipserEval (!topIsOr) rest
              (fun j => OracleCircuit.lookup x (varBase + idx * leafCount rest + j.val))) := by
      intro k
      induction k with
      | zero =>
        intro _; refine ⟨⟨[], by simp, by simp, fun _ h => by cases h⟩, rfl,
          fun _ h => by simp at h, fun i hi hge => by simp at hi; omega,
          ⟨fun _ h => by simp at h, fun i hge hlt => by simp at hlt; omega⟩,
          fun _ _ h => by simp at h⟩
      | succ k ih =>
        intro hk
        have ⟨⟨ex1, heq1, hlen1, hpure1⟩, hplen1, hlt1, hval1, ⟨hdep1, hdepAll1⟩, hev1⟩ :=
          ih (by omega)
        set p1 := (List.range k).foldl (fun st b => step b st) (acc, [])
        have hvc_k : varBase + k * leafCount rest + leafCount rest ≤ vc := by
          have hmul : (k + 1) * leafCount rest ≤ w * leafCount rest := Nat.mul_le_mul_right _ hk
          simp only [leafCount] at hvc; nlinarith
        have ⟨⟨ex2, heq2, hlen2, hpure2⟩, hout_lt, hval2, ⟨hdep2, hdepAll2⟩, hev2⟩ :=
          emitSipserGates_spec rest hrest_pos (varBase + k * leafCount rest) (!topIsOr) p1.1 vc hvc_k
        set res := emitSipserGates (varBase + k * leafCount rest) (!topIsOr) rest p1.1
        have hp_step : (List.range (k + 1)).foldl (fun st b => step b st) (acc, []) =
            (res.1, p1.2 ++ [res.2]) := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hp_step]; dsimp only
        have hlen_p1 : p1.1.length ≤ res.1.length := by rw [heq2, List.length_append]; omega
        have hlen_acc : acc.length ≤ p1.1.length := by rw [heq1, List.length_append]; omega
        have hpref_dep : ∀ i, i < p1.1.length → (ac0Depths res.1).getD i 0 = (ac0Depths p1.1).getD i 0 := by
          intro i hi; rw [heq2]; unfold ac0Depths; rw [List.foldl_append]
          exact ac0Depths_foldl_getD_lt ex2 _ i (by rw [ac0Depths_foldl_len, List.length_nil, Nat.zero_add]; exact hi)
        have hpref_ev : ∀ x i, i < p1.1.length →
            OracleCircuit.lookup (ac0EvalGates x res.1 []) i =
            OracleCircuit.lookup (ac0EvalGates x p1.1 []) i := by
          intro x i hi; rw [heq2, ac0EvalGates_append]
          exact ac0EvalGates_lookup_lt x ex2 _ i (by rw [ac0EvalGates_len, List.length_nil, Nat.zero_add]; exact hi)
        refine ⟨⟨ex1 ++ ex2, by rw [heq2, heq1, List.append_assoc],
            by rw [List.length_append, hlen1, hlen2, Nat.succ_mul],
            fun g hg => (List.mem_append.mp hg).elim (hpure1 g) (hpure2 g)⟩,
          by rw [List.length_append, List.length_singleton, hplen1], ?_, ?_, ⟨?_, ?_⟩, ?_⟩
        · intro idx hidx
          rw [List.length_append, List.length_singleton, hplen1] at hidx
          by_cases hlt : idx < k
          · simp only [List.getElem_append_left (by omega : idx < p1.2.length)]
            exact lt_of_lt_of_le (hlt1 idx (by omega)) hlen_p1
          · have hkeq : idx = k := by omega
            subst hkeq; simp only [List.getElem_append_right (by omega : p1.2.length ≤ idx),
              hplen1, Nat.sub_self, List.getElem_cons_zero]; exact hout_lt
        · intro i hi hge
          by_cases hlt : i < p1.1.length
          · have hget : res.1[i]'hi = p1.1[i]'hlt :=
              (list_getElem_of_eq heq2 i hi).trans (List.getElem_append_left hlt)
            rw [hget]; exact hval1 i hlt hge
          · exact hval2 i hi (by omega)
        · intro idx hidx
          rw [List.length_append, List.length_singleton, hplen1] at hidx
          by_cases hlt : idx < k
          · simp only [List.getElem_append_left (by omega : idx < p1.2.length)]
            rw [hpref_dep _ (hlt1 idx (by omega))]; exact hdep1 idx (by omega)
          · have hkeq : idx = k := by omega
            subst hkeq; simp only [List.getElem_append_right (by omega : p1.2.length ≤ idx),
              hplen1, Nat.sub_self, List.getElem_cons_zero]; exact hdep2
        · intro i hge hlt
          by_cases hi1 : i < p1.1.length
          · rw [hpref_dep i hi1]; exact hdepAll1 i hge hi1
          · exact hdepAll2 i (by omega) hlt
        · intro x idx hidx
          rw [List.length_append, List.length_singleton, hplen1] at hidx
          by_cases hlt : idx < k
          · simp only [List.getElem_append_left (by omega : idx < p1.2.length)]
            rw [hpref_ev x _ (hlt1 idx (by omega))]; exact hev1 x idx (by omega)
          · have hkeq : idx = k := by omega
            subst hkeq; simp only [List.getElem_append_right (by omega : p1.2.length ≤ idx),
              hplen1, Nat.sub_self, List.getElem_cons_zero]; exact hev2 x
    have ⟨⟨ex, heq, hlen_ex, hpure⟩, hplen, hlt_w, hval_w, ⟨hdep_w, hdepAll_w⟩, hev_w⟩ :=
      hloop w le_rfl
    set p := (List.range w).foldl (fun st b => step b st) (acc, [])
    let gate := if topIsOr then AC0GateOp.orGate p.2 else AC0GateOp.andGate p.2
    have hgate_pure : ∀ srcs, gate ≠ .mod3 srcs := by dsimp only [gate]; split_ifs <;> intro _ h <;> cases h
    have hgate_val : gate.valid vc p.1.length = true := by
      dsimp only [gate]; split_ifs <;> simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] <;>
        intro s hs <;> obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs <;> exact hlt_w idx hidx
    have hres_eq : emitSipserGates varBase topIsOr (w :: rest) acc = (p.1 ++ [gate], p.1.length) := rfl
    rw [hres_eq]; dsimp only
    have hdep_gate : ac0GateDepth (ac0Depths p.1) gate = rest.length + 1 := by
      have hmax_le : p.2.foldl (fun a s => max a ((ac0Depths p.1).getD s 0)) 0 ≤ rest.length :=
        foldl_max_getD_le _ _ 0 rest.length (Nat.zero_le _) (fun s hs => by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
          exact le_of_eq (hdep_w idx hidx))
      have hmax_ge : rest.length ≤ p.2.foldl (fun a s => max a ((ac0Depths p.1).getD s 0)) 0 := by
        have hmem : p.2[0]'(by omega) ∈ p.2 := List.getElem_mem (by omega)
        have h1 := (foldl_max_getD_bounds (ac0Depths p.1) p.2 0).2 _ hmem
        rwa [hdep_w 0 (by omega)] at h1
      have hmax_eq : p.2.foldl (fun a s => max a ((ac0Depths p.1).getD s 0)) 0 = rest.length :=
        le_antisymm hmax_le hmax_ge
      dsimp only [gate]; split_ifs <;> simp only [ac0GateDepth, hmax_eq] <;> omega
    have hlen_dp : (ac0Depths p.1).length = p.1.length := ac0Depths_len p.1
    have hdep_at_end : (ac0Depths (p.1 ++ [gate])).getD p.1.length 0 = rest.length + 1 := by
      unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (ac0Depths p.1 ++ [ac0GateDepth (ac0Depths p.1) gate]).getD p.1.length 0 = _
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_dp]),
        hlen_dp, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hdep_gate]
    refine ⟨⟨ex ++ [gate], by rw [heq, List.append_assoc], ?_, ?_⟩,
      by rw [List.length_append, List.length_singleton]; omega, ?_, ⟨hdep_at_end, ?_⟩, ?_⟩
    · rw [List.length_append, List.length_singleton, hlen_ex]; simp only [sipserGateCount, leafCount]; ring
    · intro g hg; rcases List.mem_append.mp hg with h1 | h2
      · exact hpure g h1
      · simp at h2; subst h2; exact hgate_pure
    · intro i hi hge
      by_cases hlt : i < p.1.length
      · rw [List.getElem_append_left hlt]; exact hval_w i hlt hge
      · have hieq : i = p.1.length := by rw [List.length_append, List.length_singleton] at hi; omega
        subst hieq; simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact hgate_val
    · intro i hge hlt
      by_cases hi1 : i < p.1.length
      · have hpref : (ac0Depths (p.1 ++ [gate])).getD i 0 = (ac0Depths p.1).getD i 0 := by
          unfold ac0Depths; rw [List.foldl_append]
          exact ac0Depths_foldl_getD_lt [gate] _ i
            (by rw [ac0Depths_foldl_len, List.length_nil, Nat.zero_add]; exact hi1)
        rw [hpref]; exact le_trans (hdepAll_w i hge hi1) (Nat.le_succ _)
      · have hieq : i = p.1.length := by rw [List.length_append, List.length_singleton] at hlt; omega
        subst hieq; rw [hdep_at_end]; exact le_rfl
    · intro x
      rw [ac0EvalGates_append]
      have hlen_ev : (ac0EvalGates x p.1 []).length = p.1.length := by
        rw [ac0EvalGates_len, List.length_nil, Nat.zero_add]
      change OracleCircuit.lookup (ac0EvalGates x p.1 [] ++
        [gate.eval x (ac0EvalGates x p.1 [])]) p.1.length = _
      have hlup : OracleCircuit.lookup (ac0EvalGates x p.1 [] ++
          [gate.eval x (ac0EvalGates x p.1 [])]) p.1.length =
          gate.eval x (ac0EvalGates x p.1 []) := by
        unfold OracleCircuit.lookup
        rw [List.getElem?_append_right (by rw [hlen_ev]), hlen_ev, Nat.sub_self]; rfl
      rw [hlup]; unfold sipserEval; dsimp only [gate]
      have hchild : ∀ b : Fin w,
          OracleCircuit.lookup (ac0EvalGates x p.1 []) (p.2[b.val]'(by omega)) =
          sipserEval (!topIsOr) rest
            (sliceBlock b (fun i : Fin (leafCount (w :: rest)) => OracleCircuit.lookup x (varBase + i.val))) := by
        intro b; rw [hev_w x b.val (by omega)]; congr 1; funext j
        simp only [sliceBlock, joinIdx, Nat.add_assoc]
      cases topIsOr with
      | true =>
        simp only [Bool.not_true] at hchild
        simp only [↓reduceIte, AC0GateOp.eval]
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨s, hs, hval⟩
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
          refine ⟨⟨idx, by omega⟩, ?_⟩; rw [← hchild ⟨idx, by omega⟩]; exact hval
        · rintro ⟨b, hb⟩
          exact ⟨p.2[b.val]'(by omega), List.getElem_mem (by omega), by rw [hchild b]; exact hb⟩
      | false =>
        simp only [Bool.not_false] at hchild
        simp only [Bool.false_eq_true, ↓reduceIte, AC0GateOp.eval]
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, decide_eq_true_eq]
        constructor
        · intro hall b; rw [← hchild b]; exact hall _ (List.getElem_mem (by omega))
        · intro hall s hs
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
          rw [hchild ⟨idx, by omega⟩]; exact hall ⟨idx, by omega⟩

/-- Concrete live `AC0Circuit` computing `hrst17Sipser d m hd hm` in exact depth `d` and linear
gate count `≤ 2 * hrst17VarCount d m hd hm`. -/
def sipserToAC0Circuit (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) : AC0Circuit :=
  let ws := hrst17FanIns d m hd hm
  let res := emitSipserGates 0 (hrst17TopIsOr d) ws []
  { varCount := hrst17VarCount d m hd hm
    gates := res.1
    output := res.2 }

/-- Complete specification of `sipserToAC0Circuit`: well-formed, `mod3`-free, exact depth `d`,
linear size `≤ 2 * hrst17VarCount d m hd hm`, and exact agreement with `hrst17Sipser d m hd hm`. -/
theorem sipserToAC0Circuit_spec (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    let C := sipserToAC0Circuit d m hd hm
    C.WellFormed ∧
    isPureAC0 C ∧
    C.varCount = hrst17VarCount d m hd hm ∧
    C.depth = d ∧
    C.gates.length ≤ 2 * hrst17VarCount d m hd hm ∧
    ∀ x : Fin (hrst17VarCount d m hd hm) → Bool,
      C.eval (wordOfFun x) = hrst17Sipser d m hd hm x := by
  let ws := hrst17FanIns d m hd hm
  have hpos : ∀ w ∈ ws, 0 < w := fun w hw => by have := (hrst17FanIns_bounds d m hd hm w hw).1; omega
  have hws_len : ws.length = d := hrst17FanIns_length d m hd hm
  have hspec := emitSipserGates_spec ws hpos 0 (hrst17TopIsOr d) [] (hrst17VarCount d m hd hm) (by
    simp only [ws, hrst17VarCount, Nat.zero_add, le_refl])
  rcases hspec with ⟨⟨ex, heq, hlen_ex, hpure⟩, hout_lt, hval, ⟨hdep_out, hdep_all⟩, hev⟩
  simp only [List.nil_append, List.length_nil] at heq hval hdep_all
  refine ⟨⟨hout_lt, fun i => hval i.val i.isLt (Nat.zero_le _)⟩,
    fun g hg => by dsimp only [sipserToAC0Circuit] at hg; rw [heq] at hg; exact hpure g hg, rfl, ?_, ?_, ?_⟩
  · unfold AC0Circuit.depth
    set ds := ac0Depths (sipserToAC0Circuit d m hd hm).gates
    apply le_antisymm
    · apply list_foldl_max_le _ 0 d (Nat.zero_le _)
      intro a ha; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hlt : i < (sipserToAC0Circuit d m hd hm).gates.length := by rwa [ac0Depths_len] at hi
      have hget : ds[i]'hi = ds.getD i 0 := by simp [List.getD_eq_getElem?_getD, hi]
      rw [hget, ← hws_len]; exact hdep_all i (Nat.zero_le _) hlt
    · have hlen_d : (sipserToAC0Circuit d m hd hm).output < ds.length := by
        rw [ac0Depths_len]; exact hout_lt
      have hmem := (list_foldl_max_bounds ds 0).2 _ (List.getElem_mem hlen_d)
      have hget : ds[(sipserToAC0Circuit d m hd hm).output]'hlen_d =
          ds.getD (sipserToAC0Circuit d m hd hm).output 0 := by
        simp [List.getD_eq_getElem?_getD, hlen_d]
      have hdep_out' : ds.getD (sipserToAC0Circuit d m hd hm).output 0 = ws.length := hdep_out
      rw [hget, hdep_out', hws_len] at hmem; exact hmem
  · have hgc_le : sipserGateCount ws ≤ leafCount ws :=
      (sipser_in_ac0_depth_d d m hd hm).2
    change (emitSipserGates 0 (hrst17TopIsOr d) ws []).1.length ≤ 2 * leafCount ws
    rw [heq, hlen_ex]; omega
  · intro x
    change OracleCircuit.lookup (ac0EvalGates (wordOfFun x)
      (emitSipserGates 0 (hrst17TopIsOr d) ws []).1 [])
      (emitSipserGates 0 (hrst17TopIsOr d) ws []).2 = hrst17Sipser d m hd hm x
    rw [hev (wordOfFun x)]; unfold hrst17Sipser; congr 1; funext i
    simp only [Nat.zero_add]; exact lookup_wordOfFun x i

/-! ### Section 3: Dual-Rail Unwinding of Live `AC0Circuit` DAGs into `LayeredAC0` -/

/-- Follow `.neg` chains backward from `(neg, i)` using structural `fuel`, returning `(neg', j)`
where `j` is not a `.neg` gate (whenever `i < fuel` and `C.WellFormed`). -/
def chaseNeg (C : AC0Circuit) : ℕ → Bool → ℕ → Bool × ℕ
  | 0, neg, i => (neg, i)
  | fuel + 1, neg, i =>
    match C.gates[i]? with
    | some (.neg s) => chaseNeg C fuel (!neg) s
    | _ => (neg, i)

private theorem chaseNeg_spec (C : AC0Circuit) (hwf : C.WellFormed) :
    ∀ (fuel : ℕ) (neg : Bool) (i : ℕ), i < fuel → i < C.gates.length →
      let r := chaseNeg C fuel neg i
      r.2 < C.gates.length ∧
      wireDepth C r.2 = wireDepth C i ∧
      (∀ s, C.gates[r.2]? ≠ some (.neg s)) ∧
      (∀ x : OracleCircuit.Word, (if r.1 then !(wireVal C x r.2) else wireVal C x r.2) =
        (if neg then !(wireVal C x i) else wireVal C x i))
  | 0, _, _, hlt, _ => by omega
  | fuel + 1, neg, i, hlt, hi => by
    unfold chaseNeg
    have hget : C.gates[i]? = some C.gates[i] := List.getElem?_eq_getElem hi
    rw [hget]
    cases hg : C.gates[i] with
    | neg s =>
      have hs : s < i := by
        have hv := hwf.2 ⟨i, hi⟩; rw [hg] at hv
        simpa [AC0GateOp.valid] using hv
      have ih := chaseNeg_spec C hwf fuel (!neg) s (by omega) (by omega)
      have hdep_eq : wireDepth C i = wireDepth C s := by
        rw [wireDepth_at_gate C i hi, hg]; dsimp only [ac0GateDepth]
        exact wireDepth_take_eq C i s (le_of_lt hi) hs
      have hval_eq : ∀ x, wireVal C x i = !(wireVal C x s) := fun x => by
        rw [wireVal_at_gate C x i hi, hg]; dsimp only [AC0GateOp.eval]
        rw [wireVal_take_eq C x i s (le_of_lt hi) hs]
      refine ⟨ih.1, ih.2.1.trans hdep_eq.symm, ih.2.2.1, fun x => ?_⟩
      rw [ih.2.2.2 x, hval_eq x]; cases neg <;> simp
    | const _ => refine ⟨hi, rfl, fun s h => (by rw [hget, hg] at h; cases h), fun _ => rfl⟩
    | input _ => refine ⟨hi, rfl, fun s h => (by rw [hget, hg] at h; cases h), fun _ => rfl⟩
    | andGate _ => refine ⟨hi, rfl, fun s h => (by rw [hget, hg] at h; cases h), fun _ => rfl⟩
    | orGate _ => refine ⟨hi, rfl, fun s h => (by rw [hget, hg] at h; cases h), fun _ => rfl⟩
    | mod3 _ => refine ⟨hi, rfl, fun s h => (by rw [hget, hg] at h; cases h), fun _ => rfl⟩

/-- Whether gate `g` under sign `neg` acts as a same-polarity gate for `isOr`
(`orGate` with `neg = false` or `andGate` with `neg = true` when `isOr = true`, and vice versa). -/
def samePolGate (isOr neg : Bool) : AC0GateOp → Option (List ℕ)
  | .orGate srcs => if isOr == !neg then some srcs else none
  | .andGate srcs => if isOr == neg then some srcs else none
  | _ => none

/-- Collect the duplicate-free frontier of `(neg', j)` wires reachable from `(neg, i)` through
`.neg` and same-polarity (`samePolGate isOr`) gates, using structural `fuel`. -/
def collectFrontier (C : AC0Circuit) (isOr : Bool) : ℕ → Bool → ℕ → List (Bool × ℕ)
  | 0, neg, i => [(neg, i)]
  | fuel + 1, neg, i =>
    match C.gates[i]? with
    | some (.neg s) => collectFrontier C isOr fuel (!neg) s
    | some g =>
      match samePolGate isOr neg g with
      | some srcs => (srcs.flatMap (collectFrontier C isOr fuel neg)).dedup
      | none => [(neg, i)]
    | none => [(neg, i)]

private theorem nodup_bool_lt_length_le (S : ℕ) (ls : List (Bool × ℕ))
    (hnd : ls.Nodup) (hbnd : ∀ p ∈ ls, p.2 < S) : ls.length ≤ 2 * S := by
  let f : Bool × ℕ → Option (Bool × Fin S) := fun p =>
    if h : p.2 < S then some (p.1, ⟨p.2, h⟩) else none
  let finList : List (Bool × Fin S) := ls.filterMap f
  have hlen : finList.length = ls.length := by
    have hmap : finList.length = ls.length := by
      clear hnd
      induction ls with
      | nil => rfl
      | cons p rest ih =>
        have hp : p.2 < S := hbnd p List.mem_cons_self
        have hrest : ∀ q ∈ rest, q.2 < S := fun q hq => hbnd q (List.mem_cons_of_mem _ hq)
        simp only [finList, List.filterMap_cons, f, hp, ↓reduceDIte, List.length_cons]
        exact congrArg Nat.succ (ih hrest)
    exact hmap
  have hnd_fin : finList.Nodup := by
    have haux : ∀ (l : List (Bool × ℕ)), l.Nodup → (∀ p ∈ l, p.2 < S) → (l.filterMap f).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons p rest ih =>
        intro hnd' hb'
        rw [List.nodup_cons] at hnd'
        have hp := hb' p List.mem_cons_self
        have hrest := fun q hq => hb' q (List.mem_cons_of_mem _ hq)
        simp only [List.filterMap_cons, f, hp, ↓reduceDIte, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd'.2 hrest⟩
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨q, hqmem, hfeq⟩
        have hq := hrest q hqmem
        simp [hq] at hfeq
        have hqp : q = p := Prod.ext hfeq.1 hfeq.2
        exact hnd'.1 (hqp ▸ hqmem)
    exact haux ls hnd hbnd
  have hcard : finList.toFinset.card ≤ Fintype.card (Bool × Fin S) := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hnd_fin, hlen, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  exact hcard

private theorem collectFrontier_spec (C : AC0Circuit) (hwf : C.WellFormed) (hpure : isPureAC0 C)
    (isOr : Bool) :
    ∀ (fuel : ℕ) (neg : Bool) (i : ℕ), i < fuel → i < C.gates.length →
      let fs := collectFrontier C isOr fuel neg i
      fs.Nodup ∧
      (∀ p ∈ fs, p.2 < C.gates.length ∧ wireDepth C p.2 ≤ wireDepth C i ∧
        (∀ s, C.gates[p.2]? ≠ some (.neg s)) ∧
        (∀ g, C.gates[p.2]? = some g → samePolGate isOr p.1 g = none)) ∧
      ((∀ s, C.gates[i]? ≠ some (.neg s)) →
        (∃ g srcs, C.gates[i]? = some g ∧ samePolGate isOr neg g = some srcs) →
        ∀ p ∈ fs, wireDepth C p.2 + 1 ≤ wireDepth C i) ∧
      (∀ x : OracleCircuit.Word,
        (if isOr then fs.any (fun p => if p.1 then !(wireVal C x p.2) else wireVal C x p.2)
         else fs.all (fun p => if p.1 then !(wireVal C x p.2) else wireVal C x p.2)) =
        (if neg then !(wireVal C x i) else wireVal C x i))
  | 0, _, _, hlt, _ => by omega
  | fuel + 1, neg, i, hlt, hi => by
    unfold collectFrontier
    have hget : C.gates[i]? = some C.gates[i] := List.getElem?_eq_getElem hi
    rw [hget]
    have hvalid := hwf.2 ⟨i, hi⟩
    cases hg : C.gates[i] with
    | neg s =>
      rw [hg] at hvalid; have hs : s < i := by simpa [AC0GateOp.valid] using hvalid
      have ih := collectFrontier_spec C hwf hpure isOr fuel (!neg) s (by omega) (by omega)
      have hdep_eq : wireDepth C i = wireDepth C s := by
        rw [wireDepth_at_gate C i hi, hg]; dsimp only [ac0GateDepth]
        exact wireDepth_take_eq C i s (le_of_lt hi) hs
      have hval_eq : ∀ x, wireVal C x i = !(wireVal C x s) := fun x => by
        rw [wireVal_at_gate C x i hi, hg]; dsimp only [AC0GateOp.eval]
        rw [wireVal_take_eq C x i s (le_of_lt hi) hs]
      refine ⟨ih.1, fun p hp => ?_, fun hnot _ => absurd rfl (hnot s), fun x => ?_⟩
      · have h := ih.2.1 p hp; exact ⟨h.1, by rw [hdep_eq]; exact h.2.1, h.2.2⟩
      · rw [ih.2.2.2 x, hval_eq x]; cases neg <;> simp
    | mod3 srcs => exact absurd hg (hpure _ (List.getElem_mem hi) srcs)
    | const b =>
      simp only [samePolGate]
      refine ⟨List.nodup_singleton _, fun p hp => ?_, fun _ ⟨g, srcs, hge, hs⟩ => ?_, fun x => ?_⟩
      · simp at hp; subst hp
        exact ⟨hi, le_rfl, fun s h => (by rw [hget, hg] at h; cases h),
          fun g h => (by rw [hget, hg] at h; injection h with h'; subst h'; rfl)⟩
      · injection hge with h'; subst h'; cases hs
      · cases isOr <;> simp
    | input idx =>
      simp only [samePolGate]
      refine ⟨List.nodup_singleton _, fun p hp => ?_, fun _ ⟨g, srcs, hge, hs⟩ => ?_, fun x => ?_⟩
      · simp at hp; subst hp
        exact ⟨hi, le_rfl, fun s h => (by rw [hget, hg] at h; cases h),
          fun g h => (by rw [hget, hg] at h; injection h with h'; subst h'; rfl)⟩
      · injection hge with h'; subst h'; cases hs
      · cases isOr <;> simp
    | orGate srcs =>
      rw [hg] at hvalid
      have hsrcs : ∀ s ∈ srcs, s < i := by
        simpa [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] using hvalid
      have hdep_s : ∀ s ∈ srcs, wireDepth C s + 1 ≤ wireDepth C i := fun s hs => by
        rw [wireDepth_at_gate C i hi, hg]; dsimp only [ac0GateDepth]
        have h1 := (foldl_max_getD_bounds (ac0Depths (C.gates.take i)) srcs 0).2 s hs
        rw [wireDepth_take_eq C i s (le_of_lt hi) (hsrcs s hs)] at h1; omega
      by_cases hpol : (isOr == !neg) = true
      · simp only [samePolGate, hpol, ↓reduceIte]
        have hmem_iff : ∀ p, p ∈ (srcs.flatMap (collectFrontier C isOr fuel neg)).dedup ↔
            ∃ s ∈ srcs, p ∈ collectFrontier C isOr fuel neg s := fun p => by
          rw [List.mem_dedup, List.mem_flatMap]
        refine ⟨List.nodup_dedup _, fun p hp => ?_, fun _ _ p hp => ?_, fun x => ?_⟩
        · rcases (hmem_iff p).mp hp with ⟨s, hs, hps⟩
          have hsi := hsrcs s hs
          have h := (collectFrontier_spec C hwf hpure isOr fuel neg s (by omega) (by omega)).2.1 p hps
          exact ⟨h.1, le_trans h.2.1 (Nat.le_of_succ_le (hdep_s s hs)), h.2.2⟩
        · rcases (hmem_iff p).mp hp with ⟨s, hs, hps⟩
          have hsi := hsrcs s hs
          have h := (collectFrontier_spec C hwf hpure isOr fuel neg s (by omega) (by omega)).2.1 p hps
          have hds := hdep_s s hs; omega
        · have hval_i : wireVal C x i = srcs.any (wireVal C x) := by
            rw [wireVal_at_gate C x i hi, hg]; dsimp only [AC0GateOp.eval]
            apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
            constructor <;> rintro ⟨s, hs, h⟩ <;> refine ⟨s, hs, ?_⟩
            · rwa [wireVal_take_eq C x i s (le_of_lt hi) (hsrcs s hs)] at h
            · rwa [wireVal_take_eq C x i s (le_of_lt hi) (hsrcs s hs)]
          cases isOr with
          | true =>
            have hnf : neg = false := by cases neg <;> simp_all
            subst hnf; simp only [Bool.false_eq_true, ↓reduceIte, hval_i]
            apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
            constructor
            · rintro ⟨p, hp, hvp⟩
              rcases (hmem_iff p).mp hp with ⟨s, hs, hps⟩
              have hsi := hsrcs s hs
              have ihs := (collectFrontier_spec C hwf hpure true fuel false s (by omega) (by omega)).2.2.2 x
              simp only [Bool.false_eq_true, ↓reduceIte] at ihs
              refine ⟨s, hs, ?_⟩; rw [← ihs]; exact List.any_eq_true.mpr ⟨p, hps, hvp⟩
            · rintro ⟨s, hs, hvs⟩
              have hsi := hsrcs s hs
              have ihs := (collectFrontier_spec C hwf hpure true fuel false s (by omega) (by omega)).2.2.2 x
              simp only [Bool.false_eq_true, ↓reduceIte] at ihs
              rw [← ihs, List.any_eq_true] at hvs
              rcases hvs with ⟨p, hps, hvp⟩
              exact ⟨p, (hmem_iff p).mpr ⟨s, hs, hps⟩, hvp⟩
          | false =>
            have hnt : neg = true := by cases neg <;> simp_all
            subst hnt; simp only [Bool.false_eq_true, ↓reduceIte, hval_i]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false]
            constructor
            · intro hall s hs
              have hsi := hsrcs s hs
              have ihs := (collectFrontier_spec C hwf hpure false fuel true s (by omega) (by omega)).2.2.2 x
              simp only [Bool.false_eq_true, ↓reduceIte] at ihs
              have h1 : (collectFrontier C false fuel true s).all
                  (fun p => if p.1 then !(wireVal C x p.2) else wireVal C x p.2) = true :=
                List.all_eq_true.mpr (fun p hps => hall p ((hmem_iff p).mpr ⟨s, hs, hps⟩))
              rw [ihs] at h1; cases h : wireVal C x s <;> simp_all
            · intro hall p hp
              rcases (hmem_iff p).mp hp with ⟨s, hs, hps⟩
              have hsi := hsrcs s hs
              have ihs := (collectFrontier_spec C hwf hpure false fuel true s (by omega) (by omega)).2.2.2 x
              simp only [Bool.false_eq_true, ↓reduceIte] at ihs
              have h1 : (!(wireVal C x s)) = true := by simp [hall s hs]
              rw [← ihs, List.all_eq_true] at h1; exact h1 p hps
      · simp only [samePolGate, hpol, Bool.false_eq_true, ↓reduceIte]
        refine ⟨List.nodup_singleton _, fun p hp => ?_, fun _ ⟨g, srcs', hge, hs⟩ => ?_, fun x => ?_⟩
        · simp at hp; subst hp
          exact ⟨hi, le_rfl, fun s h => (by rw [hget, hg] at h; cases h),
            fun g h => (by rw [hget, hg] at h; injection h with h'; subst h'; dsimp only [samePolGate]; simp [hpol])⟩
        · injection hge with h'; subst h'; dsimp only [samePolGate] at hs; simp at hs
        · cases isOr <;> simp
    | andGate srcs =>
      rw [hg] at hvalid
      have hsrcs : ∀ s ∈ srcs, s < i := by
        simpa [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] using hvalid
      have hdep_s : ∀ s ∈ srcs, wireDepth C s + 1 ≤ wireDepth C i := fun s hs => by
        rw [wireDepth_at_gate C i hi, hg]; dsimp only [ac0GateDepth]
        have h1 := (foldl_max_getD_bounds (ac0Depths (C.gates.take i)) srcs 0).2 s hs
        rw [wireDepth_take_eq C i s (le_of_lt hi) (hsrcs s hs)] at h1; omega
      by_cases hpol : (isOr == neg) = true
      · simp only [samePolGate, hpol, ↓reduceIte]
        have hmem_iff : ∀ p, p ∈ (srcs.flatMap (collectFrontier C isOr fuel neg)).dedup ↔
            ∃ s ∈ srcs, p ∈ collectFrontier C isOr fuel neg s := fun p => by
          rw [List.mem_dedup, List.mem_flatMap]
        refine ⟨List.nodup_dedup _, fun p hp => ?_, fun _ _ p hp => ?_, fun x => ?_⟩
        · rcases (hmem_iff p).mp hp with ⟨s, hs, hps⟩
          have hsi := hsrcs s hs
          have h := (collectFrontier_spec C hwf hpure isOr fuel neg s (by omega) (by omega)).2.1 p hps
          exact ⟨h.1, le_trans h.2.1 (Nat.le_of_succ_le (hdep_s s hs)), h.2.2⟩
        · rcases (hmem_iff p).mp hp with ⟨s, hs, hps⟩
          have hsi := hsrcs s hs
          have h := (collectFrontier_spec C hwf hpure isOr fuel neg s (by omega) (by omega)).2.1 p hps
          have hds := hdep_s s hs; omega
        · have hval_i : wireVal C x i = srcs.all (wireVal C x) := by
            rw [wireVal_at_gate C x i hi, hg]; dsimp only [AC0GateOp.eval]
            apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
            constructor <;> intro hall s hs
            · have h := hall s hs; rwa [wireVal_take_eq C x i s (le_of_lt hi) (hsrcs s hs)] at h
            · have h := hall s hs; rwa [wireVal_take_eq C x i s (le_of_lt hi) (hsrcs s hs)]
          cases isOr with
          | true =>
            have hnt : neg = true := by cases neg <;> simp_all
            subst hnt; simp only [↓reduceIte, hval_i]
            apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Bool.not_eq_true', List.all_eq_false]
            constructor
            · rintro ⟨p, hp, hvp⟩
              rcases (hmem_iff p).mp hp with ⟨s, hs, hps⟩
              have hsi := hsrcs s hs
              have ihs := (collectFrontier_spec C hwf hpure true fuel true s (by omega) (by omega)).2.2.2 x
              simp only [↓reduceIte] at ihs
              have h1 : (!(wireVal C x s)) = true := by
                rw [← ihs]; exact List.any_eq_true.mpr ⟨p, hps, hvp⟩
              exact ⟨s, hs, by cases h : wireVal C x s <;> simp_all⟩
            · rintro ⟨s, hs, hvs⟩
              have hsi := hsrcs s hs
              have ihs := (collectFrontier_spec C hwf hpure true fuel true s (by omega) (by omega)).2.2.2 x
              simp only [↓reduceIte] at ihs
              have h1 : (!(wireVal C x s)) = true := by
                have hsf : wireVal C x s = false := Bool.eq_false_iff.mpr hvs
                simp [hsf]
              rw [← ihs, List.any_eq_true] at h1
              rcases h1 with ⟨p, hps, hvp⟩
              exact ⟨p, (hmem_iff p).mpr ⟨s, hs, hps⟩, hvp⟩
          | false =>
            have hnf : neg = false := by cases neg <;> simp_all
            subst hnf; simp only [Bool.false_eq_true, ↓reduceIte, hval_i]
            apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
            constructor
            · intro hall s hs
              have hsi := hsrcs s hs
              have ihs := (collectFrontier_spec C hwf hpure false fuel false s (by omega) (by omega)).2.2.2 x
              simp only [Bool.false_eq_true, ↓reduceIte] at ihs
              rw [← ihs, List.all_eq_true]
              exact fun p hps => hall p ((hmem_iff p).mpr ⟨s, hs, hps⟩)
            · intro hall p hp
              rcases (hmem_iff p).mp hp with ⟨s, hs, hps⟩
              have hsi := hsrcs s hs
              have ihs := (collectFrontier_spec C hwf hpure false fuel false s (by omega) (by omega)).2.2.2 x
              simp only [Bool.false_eq_true, ↓reduceIte] at ihs
              have h1 := hall s hs; rw [← ihs, List.all_eq_true] at h1; exact h1 p hps
      · simp only [samePolGate, hpol, Bool.false_eq_true, ↓reduceIte]
        refine ⟨List.nodup_singleton _, fun p hp => ?_, fun _ ⟨g, srcs', hge, hs⟩ => ?_, fun x => ?_⟩
        · simp at hp; subst hp
          exact ⟨hi, le_rfl, fun s h => (by rw [hget, hg] at h; cases h),
            fun g h => (by rw [hget, hg] at h; injection h with h'; subst h'; dsimp only [samePolGate]; simp [hpol])⟩
        · injection hge with h'; subst h'; dsimp only [samePolGate] at hs; simp at hs
        · cases isOr <;> simp

/-- Convert a depth-`0` wire `(neg, i)` of `C` into a `Depth0Leaf C.varCount`. -/
def ac0WireToLeaf (C : AC0Circuit) (neg : Bool) (i : ℕ) : Depth0Leaf C.varCount :=
  let (neg', j) := chaseNeg C (i + 1) neg i
  match C.gates[j]? with
  | some (.const b) => .const (if neg' then !b else b)
  | some (.input idx) =>
    if h : idx < C.varCount then .lit (!neg') ⟨idx, h⟩ else .const false
  | _ => .const false

/-- Unwind wire `(neg, i)` of `C` into a `LayeredAC0 C.varCount L` circuit with root polarity `isOr`. -/
def ac0WireToLayered (C : AC0Circuit) : (L : ℕ) → Bool → Bool → ℕ → LayeredAC0 C.varCount L
  | 0, _, neg, i => ac0WireToLeaf C neg i
  | L + 1, isOr, neg, i =>
    (collectFrontier C isOr (i + 1) neg i).map (fun p => ac0WireToLayered C L (!isOr) p.1 p.2)

/-- Effective root polarity of a live `AC0Circuit` after chasing leading `.neg` gates from `C.output`. -/
def ac0RootIsOr (C : AC0Circuit) : Bool :=
  let (neg0, r0) := chaseNeg C (C.output + 1) false C.output
  match C.gates[r0]? with
  | some (.andGate _) => neg0
  | some (.orGate _) => !neg0
  | _ => true

/-- Compatibility invariant for `ac0WireToLayered C L isOr neg i`: depth is `≤ L`, and if depth
reaches `L` (`L ≥ 1`) then chasing `.neg`s lands on a `samePolGate isOr` gate. -/
def WireLayeredCompat (C : AC0Circuit) (L : ℕ) (isOr neg : Bool) (i : ℕ) : Prop :=
  i < C.gates.length ∧
  wireDepth C i ≤ L ∧
  (1 ≤ L → wireDepth C i = L →
    let (neg', j) := chaseNeg C (i + 1) neg i
    ∃ g srcs, C.gates[j]? = some g ∧ samePolGate isOr neg' g = some srcs)

private theorem collectFrontier_fuel_indep (C : AC0Circuit) (hwf : C.WellFormed) (isOr : Bool) :
    ∀ (f₁ f₂ : ℕ) (n0 : Bool) (k : ℕ), k < f₁ → k < f₂ → k < C.gates.length →
      collectFrontier C isOr f₁ n0 k = collectFrontier C isOr f₂ n0 k
  | 0, _, _, _, h1, _, _ => by omega
  | f₁ + 1, 0, _, _, _, h2, _ => by omega
  | f₁ + 1, f₂ + 1, n0, k, h1, h2, hk => by
    unfold collectFrontier
    have hgk : C.gates[k]? = some C.gates[k] := List.getElem?_eq_getElem hk
    rw [hgk]
    cases hgk' : C.gates[k] with
    | neg s =>
      have hsk : s < k := by
        have hv := hwf.2 ⟨k, hk⟩; rw [hgk'] at hv; simpa [AC0GateOp.valid] using hv
      exact collectFrontier_fuel_indep C hwf isOr f₁ f₂ (!n0) s (by omega) (by omega) (by omega)
    | const _ => rfl
    | input _ => rfl
    | mod3 _ => rfl
    | orGate ss =>
      have hss : ∀ s ∈ ss, s < k := by
        have hv := hwf.2 ⟨k, hk⟩; rw [hgk'] at hv
        simpa [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] using hv
      dsimp only
      cases hsp : samePolGate isOr n0 (.orGate ss) with
      | none => rfl
      | some ss' =>
        have hss' : ss' = ss := by unfold samePolGate at hsp; split_ifs at hsp <;> simp_all
        subst hss'; dsimp only
        congr 1; exact List.flatMap_congr (fun s hs => by
          have := hss s hs
          exact collectFrontier_fuel_indep C hwf isOr f₁ f₂ n0 s (by omega) (by omega) (by omega))
    | andGate ss =>
      have hss : ∀ s ∈ ss, s < k := by
        have hv := hwf.2 ⟨k, hk⟩; rw [hgk'] at hv
        simpa [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] using hv
      dsimp only
      cases hsp : samePolGate isOr n0 (.andGate ss) with
      | none => rfl
      | some ss' =>
        have hss' : ss' = ss := by unfold samePolGate at hsp; split_ifs at hsp <;> simp_all
        subst hss'; dsimp only
        congr 1; exact List.flatMap_congr (fun s hs => by
          have := hss s hs
          exact collectFrontier_fuel_indep C hwf isOr f₁ f₂ n0 s (by omega) (by omega) (by omega))

private theorem collectFrontier_eq_chaseNeg (C : AC0Circuit) (hwf : C.WellFormed) (isOr : Bool) :
    ∀ (fuel : ℕ) (neg : Bool) (i : ℕ), i < fuel → i < C.gates.length →
      let (neg', j) := chaseNeg C fuel neg i
      collectFrontier C isOr fuel neg i = collectFrontier C isOr (j + 1) neg' j
  | 0, _, _, hlt, _ => by omega
  | fuel + 1, neg, i, hlt, hi => by
    have hget : C.gates[i]? = some C.gates[i] := List.getElem?_eq_getElem hi
    cases hg : C.gates[i] with
    | neg s =>
      rw [hg] at hget
      have hs : s < i := by have hv := hwf.2 ⟨i, hi⟩; rw [hg] at hv; simpa [AC0GateOp.valid] using hv
      have ih := collectFrontier_eq_chaseNeg C hwf isOr fuel (!neg) s (by omega) (by omega)
      simp only [chaseNeg, collectFrontier, hget]
      exact ih
    | const _ => rw [hg] at hget; simp only [chaseNeg, collectFrontier, hget, samePolGate]
    | input _ => rw [hg] at hget; simp only [chaseNeg, collectFrontier, hget, samePolGate]
    | mod3 _ => rw [hg] at hget; simp only [chaseNeg, collectFrontier, hget, samePolGate]
    | andGate srcs =>
      rw [hg] at hget; simp only [chaseNeg, hget]
      exact collectFrontier_fuel_indep C hwf isOr (fuel + 1) (i + 1) neg i hlt (Nat.lt_succ_self i) hi
    | orGate srcs =>
      rw [hg] at hget; simp only [chaseNeg, hget]
      exact collectFrontier_fuel_indep C hwf isOr (fuel + 1) (i + 1) neg i hlt (Nat.lt_succ_self i) hi

private theorem ac0WireToLayered_spec (C : AC0Circuit) (hwf : C.WellFormed) (hpure : isPureAC0 C) :
    ∀ (L : ℕ) (isOr neg : Bool) (i : ℕ), WireLayeredCompat C L isOr neg i →
      (ac0WireToLayered C L isOr neg i).gateCount ≤ (2 * C.gates.length + 1) ^ L ∧
      ∀ x : Fin C.varCount → Bool,
        (ac0WireToLayered C L isOr neg i).eval isOr x =
          (if neg then !(wireVal C (wordOfFun x) i) else wireVal C (wordOfFun x) i)
  | 0, isOr, neg, i, ⟨hi, hdep0, _⟩ => by
    have hch := chaseNeg_spec C hwf (i + 1) neg i (Nat.lt_succ_self i) hi
    set r := chaseNeg C (i + 1) neg i
    have hdep_r : wireDepth C r.2 = 0 := by rw [hch.2.1]; omega
    have hget : C.gates[r.2]? = some C.gates[r.2] := List.getElem?_eq_getElem hch.1
    refine ⟨by change 0 ≤ 1; omega, fun x => ?_⟩
    rw [← hch.2.2.2 (wordOfFun x)]
    change LayeredAC0.eval (L := 0) (ac0WireToLeaf C neg i) isOr x = _
    unfold ac0WireToLeaf; dsimp only [r] at hget hdep_r hch ⊢
    rw [hget]
    cases hg : C.gates[r.2] with
    | const b =>
      have hval : wireVal C (wordOfFun x) r.2 = b := by
        rw [wireVal_at_gate C (wordOfFun x) r.2 hch.1, hg]; rfl
      rw [hval]; cases r.1 <;> rfl
    | input idx =>
      have hidx : idx < C.varCount := by
        have hv := hwf.2 ⟨r.2, hch.1⟩; rw [hg] at hv; simpa [AC0GateOp.valid] using hv
      have hval : wireVal C (wordOfFun x) r.2 = x ⟨idx, hidx⟩ := by
        rw [wireVal_at_gate C (wordOfFun x) r.2 hch.1, hg]; unfold AC0GateOp.eval
        exact lookup_wordOfFun x ⟨idx, hidx⟩
      simp only [hidx, ↓reduceDIte]
      rw [hval]; cases r.1 <;> rfl
    | neg s => exact absurd (hg ▸ hget) (hch.2.2.1 s)
    | andGate srcs =>
      exfalso; rw [wireDepth_at_gate C r.2 hch.1, hg] at hdep_r; simp [ac0GateDepth] at hdep_r
    | orGate srcs =>
      exfalso; rw [wireDepth_at_gate C r.2 hch.1, hg] at hdep_r; simp [ac0GateDepth] at hdep_r
    | mod3 srcs => exact absurd hg (hpure _ (List.getElem_mem hch.1) srcs)
  | L + 1, isOr, neg, i, ⟨hi, hdep, htop⟩ => by
    have hfs := collectFrontier_spec C hwf hpure isOr (i + 1) neg i (Nat.lt_succ_self i) hi
    set fs := collectFrontier C isOr (i + 1) neg i
    have hchild_compat : ∀ p ∈ fs, WireLayeredCompat C L (!isOr) p.1 p.2 := by
      intro p hp
      have hp_info := hfs.2.1 p hp
      have hp_dep : wireDepth C p.2 ≤ L := by
        by_cases hlt : wireDepth C i ≤ L
        · exact le_trans hp_info.2.1 hlt
        · have heqL : wireDepth C i = L + 1 := by omega
          have htop' := htop (Nat.succ_pos L) heqL
          have hch := chaseNeg_spec C hwf (i + 1) neg i (Nat.lt_succ_self i) hi
          set r := chaseNeg C (i + 1) neg i
          have hfeq : fs = collectFrontier C isOr (r.2 + 1) r.1 r.2 :=
            collectFrontier_eq_chaseNeg C hwf isOr (i + 1) neg i (Nat.lt_succ_self i) hi
          have hpr : p ∈ collectFrontier C isOr (r.2 + 1) r.1 r.2 := hfeq ▸ hp
          have hfr := collectFrontier_spec C hwf hpure isOr (r.2 + 1) r.1 r.2 (Nat.lt_succ_self _) hch.1
          have hstep := hfr.2.2.1 hch.2.2.1 htop' p hpr
          rw [hch.2.1, heqL] at hstep; omega
      refine ⟨hp_info.1, hp_dep, fun hL1 hdeq => ?_⟩
      have hch_p : chaseNeg C (p.2 + 1) p.1 p.2 = p := by
        unfold chaseNeg
        have hgp : C.gates[p.2]? = some C.gates[p.2] := List.getElem?_eq_getElem hp_info.1
        rw [hgp]
        cases hgp' : C.gates[p.2] with
        | neg s => exact absurd (hgp' ▸ hgp) (hp_info.2.2.1 s)
        | const _ => rfl | input _ => rfl | andGate _ => rfl | orGate _ => rfl | mod3 _ => rfl
      rw [hch_p]
      have hgp : C.gates[p.2]? = some C.gates[p.2] := List.getElem?_eq_getElem hp_info.1
      have hsp_none := hp_info.2.2.2 C.gates[p.2] hgp
      cases hgp' : C.gates[p.2] with
      | const _ =>
        exfalso; rw [wireDepth_at_gate C p.2 hp_info.1, hgp'] at hdeq; simp [ac0GateDepth] at hdeq; omega
      | input _ =>
        exfalso; rw [wireDepth_at_gate C p.2 hp_info.1, hgp'] at hdeq; simp [ac0GateDepth] at hdeq; omega
      | neg s => exact absurd (hgp' ▸ hgp) (hp_info.2.2.1 s)
      | mod3 srcs => exact absurd hgp' (hpure _ (List.getElem_mem hp_info.1) srcs)
      | orGate srcs =>
        refine ⟨.orGate srcs, srcs, hgp' ▸ hgp, ?_⟩
        rw [hgp'] at hsp_none; unfold samePolGate at hsp_none ⊢
        rcases p with ⟨pn, pj⟩; cases isOr <;> cases pn <;> simp_all
      | andGate srcs =>
        refine ⟨.andGate srcs, srcs, hgp' ▸ hgp, ?_⟩
        rw [hgp'] at hsp_none; unfold samePolGate at hsp_none ⊢
        rcases p with ⟨pn, pj⟩; cases isOr <;> cases pn <;> simp_all
    refine ⟨?_, ?_⟩
    · change 1 + ((fs.map (fun p => ac0WireToLayered C L (!isOr) p.1 p.2)).map LayeredAC0.gateCount).sum ≤
        (2 * C.gates.length + 1) ^ (L + 1)
      rw [List.map_map]
      have hsum_le : ∀ (ls : List (Bool × ℕ)),
          (∀ p ∈ ls, (ac0WireToLayered C L (!isOr) p.1 p.2).gateCount ≤ (2 * C.gates.length + 1) ^ L) →
          (ls.map (fun p => (ac0WireToLayered C L (!isOr) p.1 p.2).gateCount)).sum ≤
            ls.length * (2 * C.gates.length + 1) ^ L := by
        intro ls; induction ls with
        | nil => intro _; simp
        | cons p rest ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := h p List.mem_cons_self
          have h2 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
          rw [Nat.succ_mul rest.length, Nat.add_comm]; exact Nat.add_le_add h2 h1
      have hfs_len : fs.length ≤ 2 * C.gates.length :=
        nodup_bool_lt_length_le C.gates.length fs hfs.1 (fun p hp => (hfs.2.1 p hp).1)
      have h1 := hsum_le fs (fun p hp => (ac0WireToLayered_spec C hwf hpure L (!isOr) p.1 p.2 (hchild_compat p hp)).1)
      have hpow_pos : 1 ≤ (2 * C.gates.length + 1) ^ L := Nat.one_le_pow L _ (by omega)
      have h2 : fs.length * (2 * C.gates.length + 1) ^ L ≤ 2 * C.gates.length * (2 * C.gates.length + 1) ^ L :=
        Nat.mul_le_mul_right _ hfs_len
      simp only [Function.comp_def]
      rw [pow_succ', Nat.add_mul, Nat.one_mul]; omega
    · intro x
      rw [← hfs.2.2.2 (wordOfFun x)]
      have hih : ∀ p ∈ fs,
          (ac0WireToLayered C L (!isOr) p.1 p.2).eval (!isOr) x =
          (if p.1 then !(wireVal C (wordOfFun x) p.2) else wireVal C (wordOfFun x) p.2) :=
        fun p hp => (ac0WireToLayered_spec C hwf hpure L (!isOr) p.1 p.2 (hchild_compat p hp)).2 x
      cases isOr with
      | true =>
        simp only [Bool.not_true] at hih
        simp only [↓reduceIte]
        change (fs.map (fun p => ac0WireToLayered C L false p.1 p.2)).any (fun c => c.eval false x) = _
        rw [List.any_map]; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Function.comp_def]
        constructor <;> rintro ⟨p, hp, h⟩ <;> refine ⟨p, hp, ?_⟩
        · rwa [← hih p hp]
        · rwa [hih p hp]
      | false =>
        simp only [Bool.not_false] at hih
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (fs.map (fun p => ac0WireToLayered C L true p.1 p.2)).all (fun c => c.eval true x) = _
        rw [List.all_map]; apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, Function.comp_def]
        constructor <;> intro hall p hp
        · rw [← hih p hp]; exact hall p hp
        · rw [hih p hp]; exact hall p hp

/-- Compile any well-formed, `mod3`-free `AC0Circuit` of `depth ≤ L` into a `LayeredAC0 C.varCount L`
circuit with root polarity `ac0RootIsOr C`. -/
def ac0CircuitToLayered (C : AC0Circuit) (L : ℕ) : LayeredAC0 C.varCount L :=
  ac0WireToLayered C L (ac0RootIsOr C) false C.output

/-- Exact evaluation equivalence and tree-size bound `(2 * C.gates.length + 1) ^ L` for
`ac0CircuitToLayered` on any well-formed, `mod3`-free `AC0Circuit` of `depth ≤ L`. -/
theorem ac0CircuitToLayered_spec (C : AC0Circuit) (L : ℕ)
    (hwf : C.WellFormed) (hpure : isPureAC0 C) (hdep : C.depth ≤ L) :
    (ac0CircuitToLayered C L).gateCount ≤ (2 * C.gates.length + 1) ^ L ∧
    ∀ x : Fin C.varCount → Bool,
      (ac0CircuitToLayered C L).eval (ac0RootIsOr C) x = C.eval (wordOfFun x) := by
  have hcompat : WireLayeredCompat C L (ac0RootIsOr C) false C.output := by
    refine ⟨hwf.1, le_trans (wireDepth_le_depth C C.output hwf.1) hdep, fun hL1 hdeq => ?_⟩
    have hch := chaseNeg_spec C hwf (C.output + 1) false C.output (Nat.lt_succ_self _) hwf.1
    set r := chaseNeg C (C.output + 1) false C.output
    have hdep_r : wireDepth C r.2 = L := by rw [hch.2.1, hdeq]
    have hget : C.gates[r.2]? = some C.gates[r.2] := List.getElem?_eq_getElem hch.1
    have hroot : ac0RootIsOr C = match C.gates[r.2]? with
        | some (.andGate _) => r.1 | some (.orGate _) => !r.1 | _ => true := rfl
    rw [hget] at hroot
    cases hg : C.gates[r.2] with
    | const _ => exfalso; rw [wireDepth_at_gate C r.2 hch.1, hg] at hdep_r; simp [ac0GateDepth] at hdep_r; omega
    | input _ => exfalso; rw [wireDepth_at_gate C r.2 hch.1, hg] at hdep_r; simp [ac0GateDepth] at hdep_r; omega
    | neg s => exact absurd (hg ▸ hget) (hch.2.2.1 s)
    | mod3 srcs => exact absurd hg (hpure _ (List.getElem_mem hch.1) srcs)
    | orGate srcs =>
      refine ⟨.orGate srcs, srcs, hg ▸ hget, ?_⟩
      change samePolGate (ac0RootIsOr C) r.1 (.orGate srcs) = some srcs
      rw [hg] at hroot; rw [hroot]; dsimp only [samePolGate]; cases r.1 <;> rfl
    | andGate srcs =>
      refine ⟨.andGate srcs, srcs, hg ▸ hget, ?_⟩
      change samePolGate (ac0RootIsOr C) r.1 (.andGate srcs) = some srcs
      rw [hg] at hroot; rw [hroot]; dsimp only [samePolGate]; cases r.1 <;> rfl
  have h := ac0WireToLayered_spec C hwf hpure L (ac0RootIsOr C) false C.output hcompat
  exact ⟨h.1, fun x => by simpa [ac0CircuitToLayered, AC0Circuit.eval, wireVal] using h.2 x⟩

private theorem layeredAC0_cast_spec {n₁ n₂ L : ℕ} (h : n₁ = n₂) (c : LayeredAC0 n₁ L) (isOr : Bool) :
    (h ▸ c).gateCount = c.gateCount ∧
    ∀ x : Fin n₂ → Bool, (h ▸ c).eval isOr x = c.eval isOr (fun i => x (Fin.cast h i)) := by
  subst h; exact ⟨rfl, fun _ => rfl⟩

private theorem wordOfFun_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : Fin n₂ → Bool) :
    wordOfFun (fun i : Fin n₁ => x (Fin.cast h i)) = wordOfFun x := by
  subst h; rfl

/-! ### Section 4: Live `AC0Circuit` Average-Case & Worst-Case Depth Hierarchy Theorems -/

/-- **Live `AC0Circuit` Average-Case Depth Hierarchy Theorem (`AC⁰_{d-1} < AC⁰_d`):**
For every depth `d ≥ 2`, every scale `h ≥ 6` (`m = 2 * h`), and every well-formed, `mod3`-free live
`AC0Circuit` `C` on `N = hrst17VarCount d m` variables of `C.depth ≤ d - 1` and DAG size satisfying
`(2 * C.gates.length + 1) ^ (d - 1) ≤ 2 ^ (2 ^ (m - 1))`:
`uniformAgree (fun x => C.eval (wordOfFun x)) (hrst17Sipser d m hd hm) ≤ 1 / 2 + (20 * m + d) * (1 / 2) ^ h`. -/
theorem hrst17_live_ac0circuit_avg_sep (d h : ℕ) (hd : 2 ≤ d) (hh : 6 ≤ h)
    (C : AC0Circuit) (hwf : C.WellFormed) (hpure : isPureAC0 C)
    (hvc : C.varCount = hrst17VarCount d (2 * h) hd (by omega))
    (hdep : C.depth ≤ d - 1)
    (hsize : (2 * C.gates.length + 1) ^ (d - 1) ≤ 2 ^ (2 ^ (2 * h - 1))) :
    uniformAgree (fun x => C.eval (wordOfFun x)) (hrst17Sipser d (2 * h) hd (by omega)) ≤
      1 / 2 + (20 * ((2 * h : ℕ) : ℚ) + (d : ℚ)) * (1 / 2 : ℚ) ^ h := by
  have ⟨hgc, hev⟩ := ac0CircuitToLayered_spec C (d - 1) hwf hpure hdep
  let C_lay : LayeredAC0 (hrst17VarCount d (2 * h) hd (by omega)) (d - 1) :=
    hvc ▸ ac0CircuitToLayered C (d - 1)
  have ⟨hC_gc, hC_ev⟩ := layeredAC0_cast_spec hvc (ac0CircuitToLayered C (d - 1)) (ac0RootIsOr C)
  have hfun : (fun x : Fin (hrst17VarCount d (2 * h) hd (by omega)) → Bool => C.eval (wordOfFun x)) =
      C_lay.eval (ac0RootIsOr C) := by
    funext x
    rw [hC_ev x, hev (fun i => x (Fin.cast hvc i)), wordOfFun_cast hvc x]
  rw [hfun]
  exact hrst17_depth_d_vs_d_minus_1_avg_sep d h hd hh (ac0RootIsOr C) C_lay
    (by rw [hC_gc]; exact le_trans hgc hsize)

/-- **Live `AC0Circuit` Worst-Case Depth Hierarchy Theorem (`AC⁰_{d-1} ⊊ AC⁰_d` for all `d ≥ 2`):**
At `h = max 6 (d + 10)` (`m = 2 * h`), `sipserToAC0Circuit d m` is a live well-formed, `mod3`-free
`AC0Circuit` of exact depth `d` and linear size `≤ 2 * N`, yet no live well-formed, `mod3`-free
`AC0Circuit` of depth `≤ d - 1` and `(2 * C.gates.length + 1) ^ (d - 1) ≤ 2 ^ (2 ^ (m - 1))`
computes the same Boolean function. -/
theorem hrst17_live_ac0circuit_worst_case_sep (d : ℕ) (hd : 2 ≤ d) :
    let h := max 6 (d + 10)
    let m := 2 * h
    let S := sipserToAC0Circuit d m hd (by omega)
    S.WellFormed ∧ isPureAC0 S ∧ S.depth = d ∧ S.gates.length ≤ 2 * S.varCount ∧
    ∀ C : AC0Circuit, C.WellFormed → isPureAC0 C → C.varCount = S.varCount →
      C.depth ≤ d - 1 → (2 * C.gates.length + 1) ^ (d - 1) ≤ 2 ^ (2 ^ (m - 1)) →
      ∃ x : Fin S.varCount → Bool, C.eval (wordOfFun x) ≠ S.eval (wordOfFun x) := by
  intro h m S
  have ⟨hwfS, hpureS, hvcS, hdepS, hszS, hevS⟩ := sipserToAC0Circuit_spec d m hd (by omega)
  refine ⟨hwfS, hpureS, hdepS, by rw [hvcS]; exact hszS, fun C hwfC hpureC hvcC hdepC hszC => ?_⟩
  have ⟨hgc, hev⟩ := ac0CircuitToLayered_spec C (d - 1) hwfC hpureC hdepC
  have hvc_eq : C.varCount = hrst17VarCount d m hd (by omega) := hvcC.trans hvcS
  let C_lay : LayeredAC0 (hrst17VarCount d m hd (by omega)) (d - 1) :=
    hvc_eq ▸ ac0CircuitToLayered C (d - 1)
  have ⟨hC_gc, hC_ev⟩ := layeredAC0_cast_spec hvc_eq (ac0CircuitToLayered C (d - 1)) (ac0RootIsOr C)
  obtain ⟨x, hx⟩ := hrst17_worst_case_depth_hierarchy d hd (ac0RootIsOr C) C_lay
    (by rw [hC_gc]; exact le_trans hgc hszC)
  refine ⟨fun i => x (Fin.cast hvcS i), ?_⟩
  rw [wordOfFun_cast hvcS x, hevS x]
  have hC_x : C.eval (wordOfFun x) = C_lay.eval (ac0RootIsOr C) x := by
    rw [hC_ev x, hev (fun i => x (Fin.cast hvc_eq i)), wordOfFun_cast hvc_eq x]
  rw [hC_x]; exact hx

/-! ### Section 5: Unified Grand Atlas Bridging HRST17 to Live `PNP` Landmarks -/

/-- **Unified `AC⁰` Average-Case Depth Hierarchy & Proof-Complexity Grand Atlas:**
Conjoins all four stages of the HRST17 formalization with the live `PNP` landmarks:
1. Balanced depth-`d` Sipser family (`sipser_in_ac0_depth_d`, `hrst17Sipser_balanced`,
   `tribes_vs_depth1_avg_sep`);
2. Block-preserving random projections and switching lemma (`blockProj_exact_coupling`,
   `hrst17_projection_switching_lemma`, `hrst17_family_projection_switching`);
3. Iterative depth-`(d - 1)` collapse and unconditional `1 / 2 + o(1)` average-case separation
   (`hrst17_depth_d_vs_d_minus_1_avg_sep`, `hrst17_worst_case_depth_hierarchy`);
4. Live `AC0Circuit` average-case and worst-case depth hierarchy separations
   (`hrst17_live_ac0circuit_avg_sep`, `hrst17_live_ac0circuit_worst_case_sep`);
5. Live `PNP` `AC⁰` / `AC⁰`-Frege / Razborov–Rudich landmarks (`parity_not_in_AC0`,
   `ac0_prf_distinguished`, `ac0Frege_strict_depth_separation`, `ac0Frege_depthSepCNF_pullback_lb`,
   `razborov_rudich_barrier`, and `ac0Frege_depth_hierarchy_grand_atlas`). -/
theorem ac0_depth_hierarchy_hrst17_atlas :
    (∀ (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m),
      (hrst17FanIns d m hd hm).length = d ∧
      |uniformProb (hrst17Sipser d m hd hm) - 1 / 2| ≤ targetBias m) ∧
    (∀ (d h : ℕ) (hd : 2 ≤ d) (hh : 6 ≤ h) (isOrC : Bool)
        (C : LayeredAC0 (hrst17VarCount d (2 * h) hd (by omega)) (d - 1)),
      C.gateCount ≤ 2 ^ (2 ^ (2 * h - 1)) →
      uniformAgree (C.eval isOrC) (hrst17Sipser d (2 * h) hd (by omega)) ≤
        1 / 2 + (20 * ((2 * h : ℕ) : ℚ) + (d : ℚ)) * (1 / 2 : ℚ) ^ h) ∧
    (∀ (d h : ℕ) (hd : 2 ≤ d) (hh : 6 ≤ h) (C : AC0Circuit),
      C.WellFormed → isPureAC0 C →
      C.varCount = hrst17VarCount d (2 * h) hd (by omega) →
      C.depth ≤ d - 1 →
      (2 * C.gates.length + 1) ^ (d - 1) ≤ 2 ^ (2 ^ (2 * h - 1)) →
      uniformAgree (fun x => C.eval (wordOfFun x)) (hrst17Sipser d (2 * h) hd (by omega)) ≤
        1 / 2 + (20 * ((2 * h : ℕ) : ℚ) + (d : ℚ)) * (1 / 2 : ℚ) ^ h) ∧
    (∀ (d : ℕ) (hd : 2 ≤ d),
      let h := max 6 (d + 10)
      let m := 2 * h
      let S := sipserToAC0Circuit d m hd (by omega)
      S.WellFormed ∧ isPureAC0 S ∧ S.depth = d ∧ S.gates.length ≤ 2 * S.varCount ∧
      ∀ C : AC0Circuit, C.WellFormed → isPureAC0 C → C.varCount = S.varCount →
        C.depth ≤ d - 1 → (2 * C.gates.length + 1) ^ (d - 1) ≤ 2 ^ (2 ^ (m - 1)) →
        ∃ x : Fin S.varCount → Bool, C.eval (wordOfFun x) ≠ S.eval (wordOfFun x)) ∧
    (∀ (d A k : ℕ) (C : ℕ → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = parityWord x)) ∧
    (∀ (d A k : ℕ) (F : AC0PRFEnsemble d (fun n => A * (n + 2) ^ k)),
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ac0PrfHits F rsApproxProp n = 0 ∧
        2 ^ (2 ^ n) ≤ 2 * uniformHits rsApproxProp n ∧
        2 ^ (2 ^ n) * F.seedCount n ≤
          2 * (uniformHits rsApproxProp n * F.seedCount n -
            ac0PrfHits F rsApproxProp n * 2 ^ (2 ^ n))) ∧
    (∀ d : ℕ,
      AC0FregeTseitinSeparations.StrictPSimulates
        (ParisWilkieAC0FregeIndependence.ac0PKFregeSystem (SipserDepthPHPUpperBound.sepTargetDepth d))
        (ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d) ∧
      d < SipserDepthPHPUpperBound.sepTargetDepth d) ∧
    (∀ {i j : ℕ}, i < j →
      depthChain i < depthChain j ∧
      AC0FregeTseitinSeparations.StrictPSimulates
        (ParisWilkieAC0FregeIndependence.ac0PKFregeSystem (depthChain j))
        (ParisWilkieAC0FregeIndependence.ac0PKFregeSystem (depthChain i))) ∧
    (∀ {d N m₀ : ℕ} (hd : 1 ≤ d) (hm : 4 ≤ m₀),
      m₀ ^ (5 ^ (d + 2)) ≤ SipserDepthPHPUpperBound.phpScaleM d N →
      ∀ π : ParisWilkieAC0FregeIndependence.AC0FregeRefutation
          (SipserDepthPHPUpperBound.depthSepCNF d N) d,
        2 ^ m₀ ≤ π.symbolSize * (2 * SipserDepthPHPUpperBound.phpScaleM d N + 8)) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop),
      (∀ D : TruthTableProperty, IsEasy D →
        ¬∃ n₀ : ℕ, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D invDenom n) →
      ∀ P : TruthTableProperty,
        ¬ (IsEasy P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨fun d m hd hm => ⟨hrst17FanIns_length d m hd hm, hrst17Sipser_balanced d m hd hm⟩,
   hrst17_depth_d_vs_d_minus_1_avg_sep,
   hrst17_live_ac0circuit_avg_sep,
   hrst17_live_ac0circuit_worst_case_sep,
   parity_not_in_AC0,
   ac0_prf_distinguished,
   ac0Frege_strict_depth_separation,
   ac0Frege_depth_hierarchy_grand_atlas.1,
   fun hd hm hpow π => ac0Frege_depthSepCNF_pullback_lb hd hm hpow π,
   fun F IsEasy hSec P => razborov_rudich_barrier F IsEasy hSec P⟩

end PNP.AC0DepthHierarchyHRST17Atlas
