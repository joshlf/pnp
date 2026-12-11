/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.NearMaxCircuitAndLinearBounds
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Monotone Majority Circuits, Matrix Addition, and Base Distributions (`COS15` §§1–2.1)

This module lays the foundation for our formalization of Xi Chen, Igor C. Oliveira, and Rocco A.
Servedio, *"Addition is exponentially harder than counting for shallow monotone circuits"*
(*STOC 2017*, `https://doi.org/10.1145/3055399.3055425`;
`https://arxiv.org/abs/1508.03061`):

1. **Monotone Majority Circuits (`MonMajGateOp`, `MonMajCircuit`) & Model Bridges:**
   - Defines DAGs of constant (`0`/`1`), input (`x_i`), and unweighted monotone threshold
     (`THR_{t, m}`, allowing repeated wires) gates, with `size` equal to total fan-in wire
     count and `depth` equal to maximum threshold depth.
   - Proves input monotonicity (`MonMajCircuit.eval_monotone`), depth-preserving input
     restriction/remapping (`MonMajCircuit.mapInputs`), and subcircuit depth pruning
     (`MonMajCircuit.pruneAboveDepth`).
   - Compiles `MonMajCircuit` into unit-weight `TC0Circuit` (`.ltf` with `maxAbsWeight ≤ 1`) and
     compiles monotone `B2Circuit`s into `MonMajCircuit` (`size ≤ 2 * B2.size + 1`).
2. **Addition Threshold Function `U_{k, N}` & LSB Zero-Padding:**
   - Defines `additionSum` and `additionThresh` (`U_{k, N}`), along with row-major word encoding
     (`encodeMat`), LSB zero-padding (`padLSBMat`), and row restriction (`dropRowsMat`), proving
     `SUM` scaling `additionSum (padLSBMat x) = 2^(N - M) * additionSum x`.
3. **Depth-1 Weighted Threshold Extraction & Finite Distributions (`FinDist`):**
   - Extracts nonnegative integer weights from any depth-`≤ 1` `MonMajCircuit`
     (`depthLe1_to_const_or_weightedThresh`).
   - Builds a lightweight `ℚ`-valued finite expectation/distribution layer (`FinDist`) and
     constructs the level-1 hard distribution pairs `(YES_1, NO_1)` and `(YES'_1, NO'_1)`.
4. **Base-Case Hard-Distribution Bounds (`Claim 2.2`, `Lemma 2.1(2)`, `Lemma 2.1(3)`):**
   - Proves `Claim 2.2` (`claim2_2_col_dominance`) and its bitwise-flipped counterpart
     (`claim2_2_prime_col_dominance`) for every column `j : Fin N₁`, the weight-doubling bound
     (`weight_doubling_bound`), and both depth-1 hardness inequalities (`lemma2_1_pair1` and
     `lemma2_1_pair2`).
-/

set_option autoImplicit false

namespace PNP.COS15MonotoneMajorityCore

open scoped BigOperators
open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.Depth3TC0AndPRFFrontier
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Monotone Majority Circuits & Transformations -/

/-- Gate operations for a monotone unweighted threshold (`THR`) circuit DAG, allowing repeated
input wires (`srcs : List Nat`) to capture nonnegative integer weights. -/
inductive MonMajGateOp where
  | const (b : Bool)
  | input (idx : Nat)
  | thr (threshold : Nat) (srcs : List Nat)
  deriving DecidableEq, Repr

/-- Monotone majority circuit DAG with `varCount` inputs, topologically ordered `gates`, and
designated `output` wire index. -/
structure MonMajCircuit where
  varCount : Nat
  gates : List MonMajGateOp
  output : Nat
  deriving DecidableEq, Repr

/-- Evaluates one `MonMajGateOp` against input word `x` and prior wire values `prev`. -/
def MonMajGateOp.eval (x : OracleCircuit.Word) (prev : List Bool) : MonMajGateOp → Bool
  | .const b => b
  | .input idx => OracleCircuit.lookup x idx
  | .thr threshold srcs =>
      decide (threshold ≤ (srcs.filter (OracleCircuit.lookup prev)).length)

/-- Sequentially evaluates `gs` from wire prefix `prev`. -/
def monMajEvalGates (x : OracleCircuit.Word) (gs : List MonMajGateOp) (prev : List Bool) :
    List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Evaluates a `MonMajCircuit` on input word `x`. -/
def MonMajCircuit.eval (C : MonMajCircuit) (x : OracleCircuit.Word) : Bool :=
  OracleCircuit.lookup (monMajEvalGates x C.gates []) C.output

/-- Wire-index validity of a `MonMajGateOp` at gate position `prev` with `vc` inputs. -/
def MonMajGateOp.valid (vc prev : Nat) : MonMajGateOp → Bool
  | .const _ => true
  | .input idx => decide (idx < vc)
  | .thr _ srcs => srcs.all (fun s => decide (s < prev))

/-- Well-formedness of a `MonMajCircuit`: valid output index and strictly backward references. -/
def MonMajCircuit.WellFormed (C : MonMajCircuit) : Prop :=
  C.output < C.gates.length ∧ ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Threshold depth of a `MonMajGateOp` given prior wire depths `ds` (`const`/`input` have depth
`0`, `.thr` adds `1` to the maximum child depth). -/
def monMajGateDepth (ds : List Nat) : MonMajGateOp → Nat
  | .const _ | .input _ => 0
  | .thr _ srcs => 1 + srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0

/-- Computes the list of depths of every wire in `gs`. -/
def monMajDepths (gs : List MonMajGateOp) : List Nat :=
  gs.foldl (fun ds g => ds ++ [monMajGateDepth ds g]) []

/-- Depth of wire `i` in `C` (`0` if out of bounds). -/
def MonMajCircuit.wireDepth (C : MonMajCircuit) (i : Nat) : Nat :=
  (monMajDepths C.gates).getD i 0

/-- Overall threshold depth of `C`. -/
def MonMajCircuit.depth (C : MonMajCircuit) : Nat :=
  (monMajDepths C.gates).foldl max 0

/-- Wire fan-in contribution (`size`) of a single `MonMajGateOp`. -/
def MonMajGateOp.size : MonMajGateOp → Nat
  | .const _ | .input _ => 0
  | .thr _ srcs => srcs.length

/-- Total size (sum of threshold gate fan-ins / total internal wires) of a `MonMajCircuit`. -/
def MonMajCircuit.size (C : MonMajCircuit) : Nat :=
  C.gates.foldl (fun acc g => acc + g.size) 0

private theorem list_take_succ_append {α : Type*} (l : List α) {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  induction l generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons a as ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
          exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ hk))

private theorem monMajEvalGates_append (x : OracleCircuit.Word) (gs₁ gs₂ : List MonMajGateOp)
    (prev : List Bool) :
    monMajEvalGates x (gs₁ ++ gs₂) prev = monMajEvalGates x gs₂ (monMajEvalGates x gs₁ prev) :=
  List.foldl_append

private theorem monMajEvalGates_length (x : OracleCircuit.Word) (gs : List MonMajGateOp)
    (prev : List Bool) :
    (monMajEvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [monMajEvalGates]
  | cons g gs ih =>
      simp only [monMajEvalGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem monMajEvalGates_prefix (x : OracleCircuit.Word) (gs : List MonMajGateOp)
    (prev : List Bool) {k : Nat} (hk : k < prev.length) :
    OracleCircuit.lookup (monMajEvalGates x gs prev) k = OracleCircuit.lookup prev k := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [monMajEvalGates, List.foldl_cons] at ih ⊢
      rw [ih _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [OracleCircuit.lookup, List.getElem?_append_left hk]

private theorem monMajDepths_foldl_length (gs : List MonMajGateOp) (ds : List Nat) :
    (gs.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem monMajDepths_length (gs : List MonMajGateOp) :
    (monMajDepths gs).length = gs.length := by
  simpa [monMajDepths] using monMajDepths_foldl_length gs []

private theorem monMajDepths_foldl_getD_lt (gs : List MonMajGateOp) (ds : List Nat) {k : Nat}
    (hk : k < ds.length) :
    (gs.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds).getD k 0 = ds.getD k 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons] at ih ⊢
      rw [ih _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem foldl_max_le_of_mem {l : List Nat} {D init : Nat} (hinit : init ≤ D)
    (hl : ∀ d ∈ l, d ≤ D) : l.foldl max init ≤ D := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
      rw [List.foldl_cons]
      exact ih (max_le hinit (hl a (by simp))) (fun d hd => hl d (by simp [hd]))

private theorem foldl_max_ge_init (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
      rw [List.foldl_cons]
      exact Nat.le_trans (le_max_left init a) (ih (max init a))

private theorem foldl_max_mem_le {l : List Nat} {d init : Nat} (hd : d ∈ l) :
    d ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hd
  | cons a l ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact Nat.le_trans (le_max_right init d) (foldl_max_ge_init l _)
      · exact ih hmem

private theorem foldl_max_getD_ge_init (ds l : List Nat) (init : Nat) :
    init ≤ l.foldl (fun acc u => max acc (ds.getD u 0)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
      rw [List.foldl_cons]
      exact Nat.le_trans (le_max_left init _) (ih _)

private theorem foldl_max_getD_mem_le (ds l : List Nat) {s init : Nat} (hs : s ∈ l) :
    ds.getD s 0 ≤ l.foldl (fun acc u => max acc (ds.getD u 0)) init := by
  induction l generalizing init with
  | nil => cases hs
  | cons a l ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact Nat.le_trans (le_max_right init _) (foldl_max_getD_ge_init ds l _)
      · exact ih hmem

/-- Every wire `i < C.gates.length` has depth at most `C.depth`. -/
theorem MonMajCircuit.wireDepth_le_depth (C : MonMajCircuit) {i : Nat} (hi : i < C.gates.length) :
    C.wireDepth i ≤ C.depth := by
  unfold MonMajCircuit.wireDepth MonMajCircuit.depth
  have hlen : i < (monMajDepths C.gates).length := by rw [monMajDepths_length]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  exact foldl_max_mem_le (List.getElem_mem hlen)

private theorem monMajDepths_take_eq (gs : List MonMajGateOp) {k : Nat} (hk : k ≤ gs.length) :
    ∀ i < k, (monMajDepths (gs.take k)).getD i 0 = (monMajDepths gs).getD i 0 := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  intro i hi
  have hlen : i < (monMajDepths (gs.take k)).length := by
    rw [monMajDepths_length, List.length_take, Nat.min_eq_left hk]; exact hi
  conv_rhs => rw [hsplit]
  unfold monMajDepths
  rw [List.foldl_append]
  exact (monMajDepths_foldl_getD_lt (gs.drop k) _ hlen).symm

private theorem monMajEvalGates_snoc_lookup (x : OracleCircuit.Word) (g : MonMajGateOp)
    (prev : List Bool) :
    OracleCircuit.lookup (monMajEvalGates x [g] prev) prev.length = g.eval x prev := by
  change OracleCircuit.lookup (prev ++ [g.eval x prev]) prev.length = g.eval x prev
  rw [OracleCircuit.lookup, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : Nat}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) :
    l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

private theorem wireDepth_gate_eq (C : MonMajCircuit) {i : Nat} (hi : i < C.gates.length) :
    C.wireDepth i = monMajGateDepth ((monMajDepths C.gates).take i) (C.gates[i]'hi) := by
  have hsplit : C.gates = C.gates.take i ++ C.gates[i] :: C.gates.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i C.gates]
    congr 1
    exact List.drop_eq_getElem_cons hi
  have htake_len : (monMajDepths (C.gates.take i)).length = i := by
    rw [monMajDepths_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have htake_pref : (monMajDepths C.gates).take i = monMajDepths (C.gates.take i) := by
    refine List.ext_getElem
      (by rw [List.length_take, monMajDepths_length, Nat.min_eq_left (Nat.le_of_lt hi), htake_len])
      fun j _ hj2 => ?_
    have hj_lt : j < i := by rw [htake_len] at hj2; exact hj2
    rw [List.getElem_take]
    have hm1 := monMajDepths_take_eq C.gates (Nat.le_of_lt hi) j hj_lt
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [monMajDepths_length]; exact Nat.lt_trans hj_lt hi),
      List.getElem?_eq_getElem (by rw [htake_len]; exact hj_lt), Option.getD_some] at hm1
    exact hm1.symm
  rw [htake_pref]
  unfold MonMajCircuit.wireDepth monMajDepths
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_cons]
  have hlen1 : i < (monMajDepths (C.gates.take i) ++
      [monMajGateDepth (monMajDepths (C.gates.take i)) C.gates[i]]).length := by
    rw [List.length_append, htake_len, List.length_singleton]
    omega
  change (List.foldl (fun acc g => acc ++ [monMajGateDepth acc g])
    (monMajDepths (C.gates.take i) ++
      [monMajGateDepth (monMajDepths (C.gates.take i)) C.gates[i]])
    (C.gates.drop (i + 1))).getD i 0 =
    monMajGateDepth (monMajDepths (C.gates.take i)) C.gates[i]
  rw [monMajDepths_foldl_getD_lt _ _ hlen1]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq htake_len), htake_len,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- If `C.gates[i]` is `.thr threshold srcs`, every child wire `s ∈ srcs` with `s < i` has
strictly smaller depth: `C.wireDepth s + 1 ≤ C.wireDepth i`. -/
theorem MonMajCircuit.wireDepth_thr_child_lt (C : MonMajCircuit) {i : Nat} (hi : i < C.gates.length)
    {t : Nat} {srcs : List Nat} (hg : C.gates[i] = .thr t srcs)
    (hvalid : (C.gates[i]).valid C.varCount i = true) {s : Nat} (hs : s ∈ srcs) :
    C.wireDepth s + 1 ≤ C.wireDepth i := by
  have hs_lt : s < i := by
    rw [hg] at hvalid
    simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
    exact hvalid s hs
  rw [wireDepth_gate_eq C hi, hg]
  dsimp only [monMajGateDepth]
  have htake_eq : ((monMajDepths C.gates).take i).getD s 0 = C.wireDepth s := by
    have hlen : s < ((monMajDepths C.gates).take i).length := by
      rw [List.length_take, monMajDepths_length, Nat.min_eq_left (Nat.le_of_lt hi)]
      exact hs_lt
    simp only [MonMajCircuit.wireDepth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      List.getElem_take,
      List.getElem?_eq_getElem (by rw [monMajDepths_length]; exact Nat.lt_trans hs_lt hi),
      Option.getD_some]
  rw [← htake_eq]
  have hle := foldl_max_getD_mem_le ((monMajDepths C.gates).take i) srcs (init := 0) hs
  omega

private theorem filter_length_le_of_imp (l : List Nat) (p q : Nat → Bool)
    (hpq : ∀ s ∈ l, p s = true → q s = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.filter_cons]
      have ih' := ih fun s hs => hpq s (by simp [hs])
      cases hpa : p a with
      | false =>
          cases hqa : q a <;> simp [List.length_cons] <;> omega
      | true =>
          have hqa := hpq a (by simp) hpa
          simp [hqa, List.length_cons, ih']

/-- Monotonicity of `MonMajCircuit.eval`: increasing input variables coordinatewise preserves
`true` outputs. -/
theorem MonMajCircuit.eval_monotone (C : MonMajCircuit) (hC : C.WellFormed)
    {x y : OracleCircuit.Word}
    (hxy : ∀ i < C.varCount, OracleCircuit.lookup x i = true → OracleCircuit.lookup y i = true) :
    C.eval x = true → C.eval y = true := by
  have hgen : ∀ (gs : List MonMajGateOp) (px py : List Bool),
      px.length = py.length →
      (∀ idx < px.length, OracleCircuit.lookup px idx = true → OracleCircuit.lookup py idx = true) →
      (∀ i : Fin gs.length, (gs[i.val]).valid C.varCount (px.length + i.val) = true) →
      ∀ idx < px.length + gs.length,
        OracleCircuit.lookup (monMajEvalGates x gs px) idx = true →
        OracleCircuit.lookup (monMajEvalGates y gs py) idx = true := by
    intro gs
    induction gs with
    | nil =>
        intro px py _ hprev _ idx hidx hx
        simpa [monMajEvalGates] using hprev idx (by simpa using hidx) hx
    | cons g gs ih =>
        intro px py hlen hprev hval idx hidx hx
        simp only [monMajEvalGates, List.foldl_cons] at hx ⊢
        have hg_val : g.valid C.varCount px.length = true := by
          simpa using hval ⟨0, Nat.zero_lt_succ _⟩
        have hstep : g.eval x px = true → g.eval y py = true := by
          intro hgx
          cases g with
          | const b => exact hgx
          | input i =>
              dsimp only [MonMajGateOp.eval] at hgx ⊢
              simp only [MonMajGateOp.valid, decide_eq_true_eq] at hg_val
              exact hxy i hg_val hgx
          | thr t srcs =>
              dsimp only [MonMajGateOp.eval] at hgx ⊢
              simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg_val
              simp only [decide_eq_true_eq] at hgx ⊢
              have hsub := filter_length_le_of_imp srcs
                (OracleCircuit.lookup px) (OracleCircuit.lookup py)
                fun s hs => hprev s (hg_val s hs)
              omega
        have hnew_prev : ∀ j < (px ++ [g.eval x px]).length,
            OracleCircuit.lookup (px ++ [g.eval x px]) j = true →
            OracleCircuit.lookup (py ++ [g.eval y py]) j = true := by
          intro j hj hxj
          rw [List.length_append, List.length_singleton] at hj
          by_cases hjp : j < px.length
          · rw [OracleCircuit.lookup, List.getElem?_append_left hjp] at hxj
            rw [OracleCircuit.lookup, List.getElem?_append_left (by omega)]
            exact hprev j hjp hxj
          · have hjeq : j = px.length := by omega
            subst hjeq
            have hxj' : g.eval x px = true := by
              rw [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hxj
              exact hxj
            rw [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_of_eq hlen.symm),
              ← hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact hstep hxj'
        have hidx' : idx < (px ++ [g.eval x px]).length + gs.length := by
          rw [List.length_append, List.length_singleton]
          simp only [List.length_cons] at hidx
          omega
        refine ih (px ++ [g.eval x px]) (py ++ [g.eval y py])
          (by simp [hlen]) hnew_prev (fun i => ?_) idx hidx' hx
        have hvi := hval ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        simpa [List.length_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hvi
  exact hgen C.gates [] [] rfl (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun i => by simpa using hC.2 i) C.output (by simpa using hC.1)

/-- Gate-level input remapping helper for `MonMajCircuit.mapInputs`. -/
def mapGateInputs (f : Nat → Sum Bool Nat) : MonMajGateOp → MonMajGateOp
  | .const b => .const b
  | .input idx => match f idx with
    | .inl b => .const b
    | .inr j => .input j
  | .thr t srcs => .thr t srcs

/-- Remaps/restricts input wires of `C` via `f : Nat → Sum Bool Nat` (`inl b` hard-wires to
constant `b`, `inr j` reindexes to variable `j`), preserving depth, size, and `WellFormed`. -/
def MonMajCircuit.mapInputs (C : MonMajCircuit) (newVC : Nat) (f : Nat → Sum Bool Nat) :
    MonMajCircuit :=
  { varCount := newVC
    gates := C.gates.map (mapGateInputs f)
    output := C.output }

/-- Pullback input word under input remapping `f : Nat → Sum Bool Nat`. -/
def pullbackWord (vc : Nat) (f : Nat → Sum Bool Nat) (x : OracleCircuit.Word) :
    OracleCircuit.Word :=
  (List.range vc).map fun idx => match f idx with
    | .inl b => b
    | .inr j => OracleCircuit.lookup x j

/-- Looking up an in-bounds coordinate `idx < vc` in `pullbackWord vc f x` applies `f idx`. -/
theorem lookup_pullbackWord {vc : Nat} {f : Nat → Sum Bool Nat} {x : OracleCircuit.Word}
    {idx : Nat} (hidx : idx < vc) :
    OracleCircuit.lookup (pullbackWord vc f x) idx = match f idx with
      | .inl b => b
      | .inr j => OracleCircuit.lookup x j := by
  simp only [pullbackWord, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.getD_some]

private theorem monMajDepths_mapInputs (gs : List MonMajGateOp) (f : Nat → Sum Bool Nat) :
    monMajDepths (gs.map (mapGateInputs f)) = monMajDepths gs := by
  suffices hgen : ∀ (l : List MonMajGateOp) (ds : List Nat),
      (l.map (mapGateInputs f)).foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds =
      l.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds by
    exact hgen gs []
  intro l
  induction l with
  | nil => intro ds; rfl
  | cons g gs ih =>
      intro ds
      simp only [List.map_cons, List.foldl_cons]
      have hd : monMajGateDepth ds (mapGateInputs f g) = monMajGateDepth ds g := by
        cases g with
        | const _ => rfl
        | input idx => dsimp only [mapGateInputs]; cases f idx <;> rfl
        | thr _ _ => rfl
      rw [hd]
      exact ih _

private theorem gateSize_mapInputs (g : MonMajGateOp) (f : Nat → Sum Bool Nat) :
    (mapGateInputs f g).size = g.size := by
  cases g with
  | const _ => rfl
  | input idx => dsimp only [mapGateInputs]; cases f idx <;> rfl
  | thr _ _ => rfl

/-- Specification of `MonMajCircuit.mapInputs`: preserves `WellFormed`, `depth`, and `size`,
and computes `C.eval (pullbackWord C.varCount f x)`. -/
theorem MonMajCircuit.mapInputs_spec (C : MonMajCircuit) (hC : C.WellFormed) (newVC : Nat)
    (f : Nat → Sum Bool Nat)
    (hf : ∀ idx < C.varCount, match f idx with | .inl _ => True | .inr j => j < newVC) :
    let C' := C.mapInputs newVC f
    C'.WellFormed ∧ C'.varCount = newVC ∧ C'.depth = C.depth ∧ C'.size = C.size ∧
      ∀ x : OracleCircuit.Word, C'.eval x = C.eval (pullbackWord C.varCount f x) := by
  refine ⟨⟨by simpa [MonMajCircuit.mapInputs] using hC.1, fun ⟨i, hi⟩ => ?_⟩, rfl, ?_, ?_, fun x => ?_⟩
  · have hi' : i < C.gates.length := by simpa [MonMajCircuit.mapInputs] using hi
    simp only [MonMajCircuit.mapInputs, List.getElem_map]
    have hgi := hC.2 ⟨i, hi'⟩
    cases hgc : C.gates[i] with
    | const _ => simp only [mapGateInputs]; rfl
    | input idx =>
        rw [hgc] at hgi
        have hlt : idx < C.varCount := decide_eq_true_eq.mp hgi
        have hfi := hf idx hlt
        simp only [mapGateInputs]
        cases hfe : f idx with
        | inl _ => rfl
        | inr j =>
            rw [hfe] at hfi
            exact decide_eq_true hfi
    | thr t srcs =>
        rw [hgc] at hgi
        simp only [mapGateInputs]
        exact hgi
  · dsimp only [MonMajCircuit.depth, MonMajCircuit.mapInputs]
    rw [monMajDepths_mapInputs]
  · dsimp only [MonMajCircuit.size, MonMajCircuit.mapInputs]
    suffices hsz : ∀ (gs : List MonMajGateOp) (init : Nat),
        (gs.map (mapGateInputs f)).foldl (fun acc g => acc + g.size) init =
        gs.foldl (fun acc g => acc + g.size) init by
      exact hsz C.gates 0
    intro gs
    induction gs with
    | nil => intro init; rfl
    | cons g gs ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, gateSize_mapInputs]
        exact ih _
  · dsimp only [MonMajCircuit.eval, MonMajCircuit.mapInputs]
    suffices hev : ∀ (gs : List MonMajGateOp) (prev : List Bool),
        (∀ g ∈ gs, match g with | .input idx => idx < C.varCount | _ => True) →
        monMajEvalGates x (gs.map (mapGateInputs f)) prev =
        monMajEvalGates (pullbackWord C.varCount f x) gs prev by
      rw [hev C.gates [] fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
        have hvi := hC.2 ⟨i, hi⟩
        cases hgc : C.gates[i] with
        | const _ | thr _ _ => trivial
        | input idx => rw [hgc] at hvi; exact decide_eq_true_eq.mp hvi]
    intro gs
    induction gs with
    | nil => intro prev _; rfl
    | cons g gs ih =>
        intro prev hgs
        simp only [monMajEvalGates, List.map_cons, List.foldl_cons]
        have hg_ev : (mapGateInputs f g).eval x prev =
            g.eval (pullbackWord C.varCount f x) prev := by
          have hg0 := hgs g (by simp)
          cases g with
          | const _ => rfl
          | input idx =>
              dsimp only at hg0
              dsimp only [mapGateInputs]
              cases hfe : f idx with
              | inl b =>
                  rw [MonMajGateOp.eval, MonMajGateOp.eval, lookup_pullbackWord hg0, hfe]
              | inr j =>
                  rw [MonMajGateOp.eval, MonMajGateOp.eval, lookup_pullbackWord hg0, hfe]
          | thr _ _ => rfl
        rw [hg_ev]
        exact ih _ fun g' hg' => hgs g' (by simp [hg'])

/-- Replaces every gate whose wire depth exceeds `D` with `.const false` and redirects `output`
to `target`, isolating a depth-`≤ D` subcircuit rooted at `target`. -/
def MonMajCircuit.pruneAboveDepth (C : MonMajCircuit) (D target : Nat) : MonMajCircuit :=
  let ds := monMajDepths C.gates
  { varCount := C.varCount
    gates := (C.gates.zip ds).map fun (g, d) => if d ≤ D then g else .const false
    output := target }

private theorem monMajEvalGates_pruneAboveDepth (C : MonMajCircuit) (hC : C.WellFormed) (D : Nat)
    (x : OracleCircuit.Word) :
    let ds := monMajDepths C.gates
    let gs' := (C.gates.zip ds).map fun (g, d) => if d ≤ D then g else .const false
    (monMajEvalGates x gs' []).length = C.gates.length ∧
    (∀ i (_hi : i < C.gates.length), ds.getD i 0 ≤ D →
      OracleCircuit.lookup (monMajEvalGates x gs' []) i =
        OracleCircuit.lookup (monMajEvalGates x C.gates []) i) := by
  intro ds gs'
  have hlen_ds : ds.length = C.gates.length := monMajDepths_length C.gates
  have hlen_gs' : gs'.length = C.gates.length := by
    simp only [gs', List.length_map, List.length_zip, hlen_ds, Nat.min_self]
  refine ⟨by rw [monMajEvalGates_length, List.length_nil, Nat.zero_add, hlen_gs'], ?_⟩
  have hpref : ∀ k (hk : k ≤ C.gates.length),
      ∀ i < k, ds.getD i 0 ≤ D →
        OracleCircuit.lookup (monMajEvalGates x (gs'.take k) []) i =
          OracleCircuit.lookup (monMajEvalGates x (C.gates.take k) []) i := by
    intro k
    induction k with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
        intro hk i hi hid
        have hk_lt : k < C.gates.length := hk
        have htake1 : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hk_lt] :=
          list_take_succ_append C.gates hk_lt
        have hk_lt' : k < gs'.length := by rw [hlen_gs']; exact hk_lt
        have htake2 : gs'.take (k + 1) = gs'.take k ++ [gs'[k]'hk_lt'] :=
          list_take_succ_append gs' hk_lt'
        rw [htake2, htake1, monMajEvalGates_append, monMajEvalGates_append]
        have hlen1 : (monMajEvalGates x (gs'.take k) []).length = k := by
          rw [monMajEvalGates_length, List.length_nil, Nat.zero_add, List.length_take, hlen_gs',
            Nat.min_eq_left (Nat.le_of_lt hk_lt)]
        have hlen2 : (monMajEvalGates x (C.gates.take k) []).length = k := by
          rw [monMajEvalGates_length, List.length_nil, Nat.zero_add, List.length_take,
            Nat.min_eq_left (Nat.le_of_lt hk_lt)]
        by_cases hik : i < k
        · rw [@monMajEvalGates_prefix x [gs'[k]'hk_lt'] (monMajEvalGates x (gs'.take k) []) i
              (by rw [hlen1]; exact hik),
            @monMajEvalGates_prefix x [C.gates[k]'hk_lt] (monMajEvalGates x (C.gates.take k) []) i
              (by rw [hlen2]; exact hik)]
          exact ih (Nat.le_of_lt hk_lt) i hik hid
        · have hieq : i = k := by omega
          subst hieq
          have hlu1 : OracleCircuit.lookup (monMajEvalGates x [gs'[i]'hk_lt']
              (monMajEvalGates x (gs'.take i) [])) i =
              (gs'[i]'hk_lt').eval x (monMajEvalGates x (gs'.take i) []) := by
            have hs := monMajEvalGates_snoc_lookup x (gs'[i]'hk_lt') (monMajEvalGates x (gs'.take i) [])
            rw [hlen1] at hs
            exact hs
          have hlu2 : OracleCircuit.lookup (monMajEvalGates x [C.gates[i]'hk_lt]
              (monMajEvalGates x (C.gates.take i) [])) i =
              (C.gates[i]'hk_lt).eval x (monMajEvalGates x (C.gates.take i) []) := by
            have hs := monMajEvalGates_snoc_lookup x (C.gates[i]'hk_lt) (monMajEvalGates x (C.gates.take i) [])
            rw [hlen2] at hs
            exact hs
          rw [hlu1, hlu2]
          have hgk' : gs'[i]'hk_lt' = if ds.getD i 0 ≤ D then C.gates[i]'hk_lt else .const false := by
            dsimp only [gs']
            rw [List.getElem_map, List.getElem_zip]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hlen_ds]; exact hk_lt), Option.getD_some]
          rw [hgk']
          simp only [hid, ↓reduceIte]
          cases hgc : C.gates[i] with
          | const _ | input _ => rfl
          | thr t srcs =>
              dsimp only [MonMajGateOp.eval]
              have hfl : srcs.filter (OracleCircuit.lookup (monMajEvalGates x (gs'.take i) [])) =
                  srcs.filter (OracleCircuit.lookup (monMajEvalGates x (C.gates.take i) [])) := by
                refine List.filter_congr fun s hs => ?_
                have hval := hC.2 ⟨i, hk_lt⟩
                have hslt : s < i := by
                  rw [hgc] at hval
                  simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval
                  exact hval s hs
                have hds : ds.getD s 0 ≤ D := by
                  have hch := C.wireDepth_thr_child_lt hk_lt hgc hval hs
                  have hw1 : C.wireDepth s = ds.getD s 0 := rfl
                  have hw2 : C.wireDepth i = ds.getD i 0 := rfl
                  omega
                have heq := ih (Nat.le_of_lt hk_lt) s hslt hds
                exact Bool.eq_iff_iff.mpr (by rw [heq])
              rw [hfl]
  have hfull := hpref C.gates.length (Nat.le_refl _)
  rw [List.take_length, show gs'.take C.gates.length = gs' by
    rw [← hlen_gs', List.take_length]] at hfull
  exact hfull

/-- Specification of `MonMajCircuit.pruneAboveDepth`: preserves `WellFormed`, shrinks `size ≤ C.size`,
caps `depth ≤ D`, and matches wire `target` whenever `C.wireDepth target ≤ D`. -/
theorem MonMajCircuit.pruneAboveDepth_spec (C : MonMajCircuit) (hC : C.WellFormed)
    (D target : Nat) (htarg : target < C.gates.length) (hdep : C.wireDepth target ≤ D) :
    let C' := C.pruneAboveDepth D target
    C'.WellFormed ∧ C'.varCount = C.varCount ∧ C'.size ≤ C.size ∧ C'.depth ≤ D ∧
      ∀ x : OracleCircuit.Word, C'.eval x = OracleCircuit.lookup (monMajEvalGates x C.gates []) target := by
  intro C'
  set ds := monMajDepths C.gates
  have hlen_ds : ds.length = C.gates.length := monMajDepths_length C.gates
  have hlen_g' : C'.gates.length = C.gates.length := by
    dsimp only [C', MonMajCircuit.pruneAboveDepth]
    rw [List.length_map, List.length_zip, hlen_ds, Nat.min_self]
  have hwf : C'.WellFormed := by
    refine ⟨by rw [hlen_g']; exact htarg, fun ⟨i, hi⟩ => ?_⟩
    have hi_lt : i < C.gates.length := by rw [← hlen_g']; exact hi
    have hmap_len : i < ((C.gates.zip ds).map fun (g, d) => if d ≤ D then g else .const false).length := by
      rw [List.length_map, List.length_zip, hlen_ds, Nat.min_self]; exact hi_lt
    have hgi : C'.gates[i]'hi = if ds.getD i 0 ≤ D then C.gates[i]'hi_lt else .const false := by
      refine (list_getElem_eq_of_eq
        (show C'.gates = (C.gates.zip ds).map fun (g, d) => if d ≤ D then g else .const false from rfl)
        hi hmap_len).trans ?_
      rw [List.getElem_map, List.getElem_zip]
      simp only [ds, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen_ds]; exact hi_lt), Option.getD_some]
    change MonMajGateOp.valid C.varCount i (C'.gates[i]'hi) = true
    rw [hgi]
    split_ifs
    · exact hC.2 ⟨i, hi_lt⟩
    · rfl
  have hsz : C'.size ≤ C.size := by
    dsimp only [MonMajCircuit.size, C', MonMajCircuit.pruneAboveDepth]
    suffices hgen : ∀ (l : List (MonMajGateOp × Nat)) (a b : Nat), a ≤ b →
        (l.map fun (g, d) => if d ≤ D then g else .const false).foldl (fun acc g => acc + g.size) a ≤
        l.foldl (fun acc p => acc + p.1.size) b by
      have h1 := hgen (C.gates.zip ds) 0 0 (Nat.le_refl 0)
      have hzip : (C.gates.zip ds).foldl (fun acc p => acc + p.1.size) 0 =
          C.gates.foldl (fun acc g => acc + g.size) 0 := by
        have hz : ∀ (xs : List MonMajGateOp) (ys : List Nat) (init : Nat),
            xs.length = ys.length →
            (xs.zip ys).foldl (fun acc p => acc + p.1.size) init =
              xs.foldl (fun acc g => acc + g.size) init := by
          intro xs
          induction xs with
          | nil => intro ys init _; simp
          | cons x xs ih =>
              intro ys init hlen
              cases ys with
              | nil => simp at hlen
              | cons y ys =>
                  simp only [List.zip_cons_cons, List.foldl_cons]
                  exact ih ys _ (by simp at hlen; omega)
        exact hz C.gates ds 0 hlen_ds.symm
      exact le_trans h1 (le_of_eq hzip)
    intro l
    induction l with
    | nil => intro a b hab; exact hab
    | cons p l ih =>
        intro a b hab
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        split_ifs
        · omega
        · simp [MonMajGateOp.size]; omega
  have hdepth : C'.depth ≤ D := by
    have hpt : ∀ k (hk : k ≤ C.gates.length),
        ∀ i < k, C'.wireDepth i = if ds.getD i 0 ≤ D then ds.getD i 0 else 0 := by
      intro k
      induction k with
      | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
      | succ k ih =>
          intro hk i hi
          have hk_lt : k < C.gates.length := hk
          have hk_lt' : k < C'.gates.length := by rw [hlen_g']; exact hk_lt
          by_cases hik : i < k
          · exact ih (Nat.le_of_lt hk_lt) i hik
          · have hieq : i = k := by omega
            subst hieq
            have h1 := wireDepth_gate_eq C' hk_lt'
            have h2 := wireDepth_gate_eq C hk_lt
            have hgi' : C'.gates[i]'hk_lt' =
                if ds.getD i 0 ≤ D then C.gates[i]'hk_lt else .const false := by
              have hmap_len : i < ((C.gates.zip ds).map fun (g, d) => if d ≤ D then g else .const false).length := by
                rw [List.length_map, List.length_zip, hlen_ds, Nat.min_self]; exact hk_lt
              refine (list_getElem_eq_of_eq
                (show C'.gates = (C.gates.zip ds).map fun (g, d) => if d ≤ D then g else .const false from rfl)
                hk_lt' hmap_len).trans ?_
              rw [List.getElem_map, List.getElem_zip]
              simp only [ds, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [hlen_ds]; exact hk_lt), Option.getD_some]
            rw [h1, hgi']
            split_ifs with hdi
            · rw [show ds.getD i 0 = C.wireDepth i from rfl, h2]
              cases hgc : C.gates[i] with
              | const _ | input _ => rfl
              | thr t srcs =>
                  dsimp only [monMajGateDepth]
                  congr 1
                  have hval := hC.2 ⟨i, hk_lt⟩
                  have hsrcs : ∀ s ∈ srcs, s < i ∧ ds.getD s 0 ≤ D := by
                    intro s hs
                    have hval' := hval
                    rw [hgc] at hval'
                    simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval'
                    have hslt := hval' s hs
                    have hch := C.wireDepth_thr_child_lt hk_lt hgc hval hs
                    exact ⟨hslt, by
                      have hw1 : C.wireDepth s = ds.getD s 0 := rfl
                      have hw2 : C.wireDepth i = ds.getD i 0 := rfl
                      omega⟩
                  suffices hfold : ∀ (l : List Nat) (init : Nat),
                      (∀ s ∈ l, s < i ∧ ds.getD s 0 ≤ D) →
                      l.foldl (fun acc s => max acc (((monMajDepths C'.gates).take i).getD s 0)) init =
                      l.foldl (fun acc s => max acc (((monMajDepths C.gates).take i).getD s 0)) init by
                    exact hfold srcs 0 hsrcs
                  intro l
                  induction l with
                  | nil => intro init _; rfl
                  | cons s l ihl =>
                      intro init hl
                      simp only [List.foldl_cons]
                      obtain ⟨hslt, hsd⟩ := hl s (by simp)
                      have heq1 : ((monMajDepths C'.gates).take i).getD s 0 = C'.wireDepth s := by
                        have hlen_t : s < ((monMajDepths C'.gates).take i).length := by
                          rw [List.length_take, monMajDepths_length, Nat.min_eq_left (Nat.le_of_lt hk_lt')]
                          exact hslt
                        simp only [MonMajCircuit.wireDepth, List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem hlen_t, List.getElem_take,
                          List.getElem?_eq_getElem (by rw [monMajDepths_length]; exact Nat.lt_trans hslt hk_lt'),
                          Option.getD_some]
                      have heq2 : ((monMajDepths C.gates).take i).getD s 0 = ds.getD s 0 := by
                        have hlen_t : s < ((monMajDepths C.gates).take i).length := by
                          rw [List.length_take, monMajDepths_length, Nat.min_eq_left (Nat.le_of_lt hk_lt)]
                          exact hslt
                        simp only [ds, List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem hlen_t, List.getElem_take,
                          List.getElem?_eq_getElem (by rw [monMajDepths_length]; exact Nat.lt_trans hslt hk_lt),
                          Option.getD_some]
                      rw [heq1, heq2, ih (Nat.le_of_lt hk_lt) s hslt]
                      simp only [hsd, ↓reduceIte]
                      exact ihl _ fun u hu => hl u (by simp [hu])
            · rfl
    dsimp only [MonMajCircuit.depth]
    apply foldl_max_le_of_mem (Nat.zero_le D)
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    have hi' : i < C.gates.length := by
      rw [monMajDepths_length, hlen_g'] at hi
      exact hi
    have hpt_i := hpt C.gates.length (Nat.le_refl _) i hi'
    let ds' := monMajDepths C'.gates
    have hi_ds' : i < ds'.length := hi
    have hwd : ds'[i]'hi_ds' = C'.wireDepth i := by
      unfold MonMajCircuit.wireDepth
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ds', Option.getD_some]
    change ds'[i]'hi_ds' ≤ D
    rw [hwd, hpt_i]
    split_ifs with hdi
    · exact hdi
    · exact Nat.zero_le D
  refine ⟨hwf, rfl, hsz, hdepth, fun x => ?_⟩
  dsimp only [MonMajCircuit.eval, C', MonMajCircuit.pruneAboveDepth]
  exact (monMajEvalGates_pruneAboveDepth C hC D x).2 target htarg hdep

/-- Gate-level translation from `MonMajGateOp` to unit-weight `TC0GateOp`. -/
def monMajGateToTC0 : MonMajGateOp → TC0GateOp
  | .const b => .const b
  | .input idx => .input idx
  | .thr t srcs => .ltf srcs (List.replicate srcs.length 1) (t : Int)

/-- Converts a `MonMajCircuit` into a unit-weight `TC0Circuit` (using `.ltf` with all weights `1`)
preserving `WellFormed`, `varCount`, `depth`, and evaluation. -/
def MonMajCircuit.toTC0Circuit (C : MonMajCircuit) : TC0Circuit :=
  { varCount := C.varCount
    gates := C.gates.map monMajGateToTC0
    output := C.output }

private theorem ltfWireSum_replicate_one (prev : List Bool) (srcs : List Nat) :
    ltfWireSum prev srcs (List.replicate srcs.length (1 : Int)) =
      ((srcs.filter (OracleCircuit.lookup prev)).length : Int) := by
  induction srcs with
  | nil => simp [ltfWireSum, intSum]
  | cons s ss ih =>
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, ltfWireSum,
        intSum_cons, List.filter_cons] at ih ⊢
      cases hs : OracleCircuit.lookup prev s
      · simp [ih]
      · simp [ih]; omega

private theorem tc0Depths_toTC0 (gs : List MonMajGateOp) :
    tc0Depths (gs.map monMajGateToTC0) = monMajDepths gs := by
  suffices hgen : ∀ (l : List MonMajGateOp) (ds : List Nat),
      (l.map monMajGateToTC0).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds =
      l.foldl (fun acc g => acc ++ [monMajGateDepth acc g]) ds by
    exact hgen gs []
  intro l
  induction l with
  | nil => intro ds; rfl
  | cons g gs ih =>
      intro ds
      simp only [List.map_cons, List.foldl_cons]
      have hd : tc0GateDepth ds (monMajGateToTC0 g) = monMajGateDepth ds g := by
        cases g <;> rfl
      rw [hd]
      exact ih _

/-- Specification of `MonMajCircuit.toTC0Circuit`: preserves `WellFormed`, `varCount`, `depth`,
and evaluation, with `maxAbsWeight ≤ 1` and `tc0WireCount = C.gates.length + C.size`. -/
theorem MonMajCircuit.toTC0Circuit_spec (C : MonMajCircuit) (hC : C.WellFormed) :
    let T := C.toTC0Circuit
    T.WellFormed ∧ T.varCount = C.varCount ∧ T.depth = C.depth ∧
    T.gates.length = C.gates.length ∧ T.maxAbsWeight ≤ 1 ∧
    tc0WireCount T = C.gates.length + C.size ∧
    ∀ x : OracleCircuit.Word, T.eval x = C.eval x := by
  refine ⟨⟨by simpa [MonMajCircuit.toTC0Circuit] using hC.1, fun ⟨i, hi⟩ => ?_⟩, rfl, ?_,
    by simp [MonMajCircuit.toTC0Circuit], ?_, ?_, fun x => ?_⟩
  · have hi' : i < C.gates.length := by simpa [MonMajCircuit.toTC0Circuit] using hi
    simp only [MonMajCircuit.toTC0Circuit, List.getElem_map]
    have hgi := hC.2 ⟨i, hi'⟩
    cases hgc : C.gates[i] with
    | const _ => simp only [monMajGateToTC0]; rfl
    | input _ => rw [hgc] at hgi; simp only [monMajGateToTC0]; exact hgi
    | thr t srcs =>
        rw [hgc] at hgi
        simp only [MonMajGateOp.valid] at hgi
        simp only [monMajGateToTC0, TC0GateOp.valid, Bool.and_eq_true, decide_eq_true_eq,
          List.length_replicate, true_and]
        exact hgi
  · dsimp only [TC0Circuit.depth, MonMajCircuit.depth, MonMajCircuit.toTC0Circuit]
    rw [tc0Depths_toTC0]
  · dsimp only [TC0Circuit.maxAbsWeight, MonMajCircuit.toTC0Circuit]
    suffices hm : ∀ (l : List MonMajGateOp) (init : Nat), init ≤ 1 →
        (l.map monMajGateToTC0).foldl
          (fun acc g => match g with
            | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
            | _ => acc) init ≤ 1 by
      exact hm C.gates 0 (Nat.zero_le 1)
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons g gs ih =>
        intro init hi
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        cases g with
        | const _ | input _ => exact hi
        | thr t srcs =>
            dsimp only [monMajGateToTC0]
            apply max_le hi
            suffices hrep : ∀ (k : Nat) (acc : Nat), acc ≤ 1 →
                (List.replicate k (1 : Int)).foldl (fun m w => max m w.natAbs) acc ≤ 1 from
              hrep srcs.length 0 (Nat.zero_le 1)
            intro k
            induction k with
            | zero => intro acc hacc; exact hacc
            | succ k ihk =>
                intro acc hacc
                rw [List.replicate_succ, List.foldl_cons]
                exact ihk _ (max_le hacc (le_refl 1))
  · dsimp only [tc0WireCount, MonMajCircuit.size, MonMajCircuit.toTC0Circuit]
    suffices hw : ∀ (l : List MonMajGateOp) (a b c : Nat), a = b + c →
        (l.map monMajGateToTC0).foldl (fun acc g => acc + 1 + tc0GateFanIn g) a =
        (b + l.length) + l.foldl (fun acc g => acc + g.size) c by
      simpa using hw C.gates 0 0 0 rfl
    intro l
    induction l with
    | nil => intro a b c hab; simpa using hab
    | cons g gs ih =>
        intro a b c hab
        simp only [List.map_cons, List.foldl_cons, List.length_cons]
        have hfan : tc0GateFanIn (monMajGateToTC0 g) = g.size := by
          cases g <;> rfl
        rw [hfan]
        have hrec := ih (a + 1 + g.size) (b + 1) (c + g.size) (by omega)
        rw [hrec]
        omega
  · dsimp only [TC0Circuit.eval, MonMajCircuit.eval, MonMajCircuit.toTC0Circuit]
    suffices hev : ∀ (gs : List MonMajGateOp) (prev : List Bool),
        tc0EvalGates x (gs.map monMajGateToTC0) prev = monMajEvalGates x gs prev by
      rw [hev C.gates []]
    intro gs
    induction gs with
    | nil => intro prev; rfl
    | cons g gs ih =>
        intro prev
        simp only [tc0EvalGates, monMajEvalGates, List.map_cons, List.foldl_cons]
        have hge : (monMajGateToTC0 g).eval x prev = g.eval x prev := by
          cases g with
          | const _ | input _ => rfl
          | thr t srcs =>
              dsimp only [monMajGateToTC0, TC0GateOp.eval, MonMajGateOp.eval]
              rw [ltfWireSum_replicate_one]
              exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Int.ofNat_le])
        rw [hge]
        exact ih _

/-- Any constant-depth polynomial-size family of `MonMajCircuit`s computes a language in `InTC0`. -/
theorem monMaj_family_inTC0 {L : OracleCircuit.Word → Bool} (d A k : Nat)
    (C : Nat → MonMajCircuit)
    (hwf : ∀ n, (C n).WellFormed) (hvc : ∀ n, (C n).varCount = n)
    (hdep : ∀ n, (C n).depth ≤ d) (hsz : ∀ n, (C n).gates.length ≤ A * (n + 2) ^ k)
    (hA : 1 ≤ A) (hev : ∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x) :
    InTC0 L := by
  refine ⟨d, A, k, fun n => (C n).toTC0Circuit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => ((C n).toTC0Circuit_spec (hwf n)).1
  · exact fun n => (((C n).toTC0Circuit_spec (hwf n)).2.1).trans (hvc n)
  · exact fun n => le_trans (le_of_eq ((C n).toTC0Circuit_spec (hwf n)).2.2.1) (hdep n)
  · exact fun n => le_trans (le_of_eq ((C n).toTC0Circuit_spec (hwf n)).2.2.2.1) (hsz n)
  · intro n
    have hmw := ((C n).toTC0Circuit_spec (hwf n)).2.2.2.2.1
    have hpow : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have h1 : 1 ≤ A * (n + 2) ^ k := Nat.mul_pos hA hpow
    exact le_trans hmw h1
  · intro n x hx
    rw [((C n).toTC0Circuit_spec (hwf n)).2.2.2.2.2.2 x, hev n x hx]

/-- Monotonicity predicate for a binary `B2Op`: `op a b ≤ op a' b'` whenever `a ≤ a'` and `b ≤ b'`. -/
def b2OpIsMonotone (op : B2Op) : Bool :=
  (!op.f00 || op.f01) && (!op.f00 || op.f10) && (!op.f01 || op.f11) && (!op.f10 || op.f11)

/-- Converts a monotone `B2Op` at wires `(l, r)` into an equivalent `MonMajGateOp`. -/
def b2OpToMonMaj (op : B2Op) (l r : Nat) : MonMajGateOp :=
  if op.f00 then .const true
  else if !op.f11 then .const false
  else if op.f01 then (if op.f10 then .thr 1 [l, r] else .thr 1 [r])
  else (if op.f10 then .thr 1 [l] else .thr 2 [l, r])

private theorem b2OpToMonMaj_spec (op : B2Op) (hm : b2OpIsMonotone op = true)
    (l r : Nat) (x : OracleCircuit.Word) (prev : List Bool) :
    (b2OpToMonMaj op l r).eval x prev =
      op.eval (OracleCircuit.lookup prev l) (OracleCircuit.lookup prev r) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases hpl : OracleCircuit.lookup prev l <;> cases hpr : OracleCircuit.lookup prev r <;>
    cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
    simp [b2OpIsMonotone, b2OpToMonMaj, MonMajGateOp.eval, B2Op.eval, hpl, hpr] at hm ⊢

/-- Predicate asserting that a `B2Circuit` uses only monotone gates and non-negated output wire. -/
def b2CircuitIsMonotone (C : B2Circuit) : Prop :=
  (∀ g ∈ C.gates, b2OpIsMonotone g.op = true) ∧
  (match C.out with | .const _ => True | .wire _ neg => neg = false)

/-- Compiles a monotone `B2Circuit` into an equivalent `MonMajCircuit` of size `≤ 2 * C.size + 1`. -/
def b2CircuitToMonMaj (C : B2Circuit) : MonMajCircuit :=
  let inputs := (List.range C.varCount).map MonMajGateOp.input
  let body := C.gates.map fun g => b2OpToMonMaj g.op g.lhs g.rhs
  let outGate := match C.out with
    | .const b => MonMajGateOp.const b
    | .wire idx _ => MonMajGateOp.thr 1 [idx]
  { varCount := C.varCount
    gates := inputs ++ body ++ [outGate]
    output := C.varCount + C.gates.length }

/-- Specification of `b2CircuitToMonMaj`: preserves `WellFormed`, bounds `size ≤ 2 * C.size + 1`,
and matches `C.eval z` on every `C.varCount`-bit word `z`. -/
theorem b2CircuitToMonMaj_spec (C : B2Circuit) (hC : C.WellFormed) (hm : b2CircuitIsMonotone C) :
    let M := b2CircuitToMonMaj C
    M.WellFormed ∧ M.varCount = C.varCount ∧ M.size ≤ 2 * C.size + 1 ∧
      ∀ z : OracleCircuit.Word, z.length = C.varCount → M.eval z = C.eval z := by
  intro M
  set inputs := (List.range C.varCount).map MonMajGateOp.input
  set body := C.gates.map fun g => b2OpToMonMaj g.op g.lhs g.rhs
  set outGate := match C.out with
    | .const b => MonMajGateOp.const b
    | .wire idx _ => MonMajGateOp.thr 1 [idx]
  have hlen_in : inputs.length = C.varCount := by simp [inputs]
  have hlen_body : body.length = C.gates.length := by simp [body]
  have hlen_all : M.gates.length = C.varCount + C.gates.length + 1 := by
    simp only [M, b2CircuitToMonMaj, List.length_append, List.length_singleton, List.length_map,
      List.length_range]
  have hwf : M.WellFormed := by
    have hm_out : M.output < M.gates.length := by
      dsimp only [M, b2CircuitToMonMaj] at hlen_all ⊢
      rw [hlen_all]
      omega
    refine ⟨hm_out, fun ⟨i, hi⟩ => ?_⟩
    have hi' := hi
    rw [hlen_all] at hi'
    have hM_eq : M.gates = inputs ++ body ++ [outGate] := rfl
    let catGates := inputs ++ body ++ [outGate]
    have hlen_cat : i < catGates.length := by
      simp only [catGates, List.length_append, List.length_singleton, hlen_in, hlen_body]
      exact hi'
    have hgi : M.gates[i]'hi = catGates[i]'hlen_cat :=
      list_getElem_eq_of_eq hM_eq hi hlen_cat
    change MonMajGateOp.valid C.varCount i (M.gates[i]'hi) = true
    rw [hgi]
    by_cases hi1 : i < C.varCount
    · rw [List.getElem_append_left (by rw [List.length_append, hlen_in, hlen_body]; omega),
        List.getElem_append_left (by rw [hlen_in]; exact hi1)]
      simp only [inputs, List.getElem_map, List.getElem_range, MonMajGateOp.valid, decide_eq_true_eq]
      exact hi1
    · by_cases hi2 : i < C.varCount + C.gates.length
      · have hk : i - C.varCount < C.gates.length := by omega
        rw [List.getElem_append_left (by rw [List.length_append, hlen_in, hlen_body]; omega),
          List.getElem_append_right (by rw [hlen_in]; omega)]
        simp only [hlen_in, body, List.getElem_map]
        have hgk := hC.2 ⟨i - C.varCount, hk⟩
        rcases hgate : C.gates[i - C.varCount] with ⟨op, l, r⟩
        rw [hgate] at hgk
        dsimp only at hgk ⊢
        rcases hgk with ⟨hl, hr⟩
        rcases op with ⟨f00, f01, f10, f11⟩
        cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
          simp [b2OpToMonMaj, MonMajGateOp.valid] <;> omega
      · have hieq : i = C.varCount + C.gates.length := by omega
        subst hieq
        rw [List.getElem_append_right (by rw [List.length_append, hlen_in, hlen_body])]
        simp only [List.length_append, hlen_in, hlen_body, Nat.sub_self, List.getElem_singleton]
        have hout := hC.1
        cases hco : C.out with
        | const _ => simp only [outGate, hco, MonMajGateOp.valid]
        | wire idx neg =>
            rw [hco] at hout
            simp only [B2Out.valid, decide_eq_true_eq] at hout
            simp only [outGate, hco, MonMajGateOp.valid, List.all_cons, List.all_nil, Bool.and_true,
              decide_eq_true_eq]
            exact hout
  have hsz : M.size ≤ 2 * C.size + 1 := by
    dsimp only [MonMajCircuit.size, M, b2CircuitToMonMaj, B2Circuit.size]
    have hfold_add : ∀ (l : List MonMajGateOp) (init : Nat),
        l.foldl (fun acc g => acc + g.size) init = init + l.foldl (fun acc g => acc + g.size) 0 := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons g gs ih =>
          intro init
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ih (init + g.size), ih g.size]
          omega
    rw [List.foldl_append, List.foldl_append, hfold_add body _, hfold_add [outGate] _]
    have hin0 : inputs.foldl (fun acc g => acc + g.size) 0 = 0 := by
      suffices h : ∀ k init, ((List.range k).map MonMajGateOp.input).foldl (fun acc g => acc + g.size) init = init from
        h C.varCount 0
      intro k
      induction k with
      | zero => intro init; simp
      | succ k ih =>
          intro init
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih,
            List.foldl_cons, List.foldl_nil]
          rfl
    have hbody : body.foldl (fun acc g => acc + g.size) 0 ≤ 2 * C.gates.length := by
      suffices h : ∀ (gs : List B2Gate) (init : Nat),
          (gs.map fun g => b2OpToMonMaj g.op g.lhs g.rhs).foldl (fun acc g => acc + g.size) init ≤
            init + 2 * gs.length by
        dsimp only [body]
        simpa using h C.gates 0
      intro gs
      induction gs with
      | nil => intro init; simp
      | cons g gs ih =>
          intro init
          simp only [List.map_cons, List.foldl_cons, List.length_cons]
          have hg2 : (b2OpToMonMaj g.op g.lhs g.rhs).size ≤ 2 := by
            rcases g.op with ⟨f00, f01, f10, f11⟩
            cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> simp [b2OpToMonMaj, MonMajGateOp.size]
          exact le_trans (ih _) (by omega)
    have hout1 : [outGate].foldl (fun acc g => acc + g.size) 0 ≤ 1 := by
      cases hco : C.out <;> simp [outGate, hco, MonMajGateOp.size]
    rw [hin0, Nat.zero_add]
    omega
  refine ⟨hwf, rfl, hsz, fun z _ => ?_⟩
  dsimp only [MonMajCircuit.eval, M, b2CircuitToMonMaj, B2Circuit.eval]
  rw [monMajEvalGates_append, monMajEvalGates_append]
  have hin_ev : monMajEvalGates z inputs [] = padInput C.varCount z := by
    suffices h : ∀ k, monMajEvalGates z ((List.range k).map MonMajGateOp.input) [] =
        (List.range k).map (OracleCircuit.lookup z) from h C.varCount
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, monMajEvalGates_append, ih]
        simp [monMajEvalGates, MonMajGateOp.eval]
  have hbody_ev : ∀ (gs : List B2Gate) (vals : List Bool),
      (∀ g ∈ gs, b2OpIsMonotone g.op = true) →
      monMajEvalGates z (gs.map fun g => b2OpToMonMaj g.op g.lhs g.rhs) vals =
        evalB2Gates gs vals := by
    intro gs
    induction gs with
    | nil => intro vals _; rfl
    | cons g gs ih =>
        intro vals hgs
        simp only [List.map_cons, monMajEvalGates, evalB2Gates, List.foldl_cons]
        rw [b2OpToMonMaj_spec g.op (hgs g (by simp)) g.lhs g.rhs z vals]
        exact ih _ fun g' hg' => hgs g' (by simp [hg'])
  rw [hin_ev, hbody_ev C.gates (padInput C.varCount z) hm.1]
  have hlen_vals : (evalB2Gates C.gates (padInput C.varCount z)).length = C.varCount + C.gates.length := by
    rw [evalB2Gates_length, padInput_length]
  dsimp only [monMajEvalGates]
  rw [List.foldl_cons, List.foldl_nil, OracleCircuit.lookup,
    List.getElem?_append_right (Nat.le_of_eq hlen_vals), hlen_vals, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  have houtm := hm.2
  cases hco : C.out with
  | const b => simp [MonMajGateOp.eval, B2Out.eval]
  | wire idx neg =>
      rw [hco] at houtm
      dsimp only at houtm
      subst houtm
      simp only [MonMajGateOp.eval, B2Out.eval, List.filter_cons, List.filter_nil, Bool.bne_false]
      cases OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) idx <;> simp

/-! ## Section 2: Addition Threshold Function `U_{k, N}` & LSB Zero-Padding -/

/-- `k`-row, `N`-column binary matrix type `{0, 1}^{k × N}`. -/
abbrev Mat (k N : Nat) := Fin k → Fin N → Bool

/-- Row-major word encoding of a `k × N` matrix into an `OracleCircuit.Word` of length `k * N`. -/
def encodeMat {k N : Nat} (x : Mat k N) : OracleCircuit.Word :=
  (List.finRange k).flatMap fun i => (List.finRange N).map fun j => x i j

/-- Length of `encodeMat x` is `k * N`. -/
theorem encodeMat_length {k N : Nat} (x : Mat k N) : (encodeMat x).length = k * N := by
  simp only [encodeMat]
  suffices h : ∀ (rows : List (Fin k)),
      (rows.flatMap fun i => (List.finRange N).map fun j => x i j).length = rows.length * N by
    have h0 := h (List.finRange k)
    rwa [List.length_finRange] at h0
  intro rows
  induction rows with
  | nil => simp
  | cons r rs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
        List.length_cons, Nat.succ_mul]
      omega

/-- Looking up entry `(i, j)` in `encodeMat x` recovers `x i j`. -/
theorem lookup_encodeMat {k N : Nat} (x : Mat k N) (i : Fin k) (j : Fin N) :
    OracleCircuit.lookup (encodeMat x) (i.val * N + j.val) = x i j := by
  have hgen : ∀ (m : Nat) (f : Fin m → Fin N → Bool) (a : Fin m) (b : Fin N),
      OracleCircuit.lookup ((List.finRange m).flatMap fun i => (List.finRange N).map fun j => f i j)
        (a.val * N + b.val) = f a b := by
    intro m
    induction m with
    | zero => intro _ a; exact Fin.elim0 a
    | succ m ih =>
        intro f a b
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        cases ha : a.val with
        | zero =>
            have ha0 : a = 0 := Fin.ext ha
            subst ha0
            have hmap_len : b.val < ((List.finRange N).map fun j => f 0 j).length := by
              simp [List.length_finRange, b.isLt]
            rw [Nat.zero_mul, Nat.zero_add, OracleCircuit.lookup,
              List.getElem?_append_left hmap_len, List.getElem?_map,
              List.getElem?_eq_getElem (by simp [b.isLt]), List.getElem_finRange]
            rfl
        | succ a' =>
            have ha' : a' < m := by omega
            have hge : N ≤ (a' + 1) * N + b.val := by
              rw [Nat.succ_mul, Nat.add_right_comm]
              exact Nat.le_add_left N (a' * N + b.val)
            have hmap_len : ((List.finRange N).map fun j => f 0 j).length ≤ (a' + 1) * N + b.val := by
              simp only [List.length_map, List.length_finRange]
              exact hge
            rw [OracleCircuit.lookup, List.getElem?_append_right hmap_len]
            have hsub : (a' + 1) * N + b.val - ((List.finRange N).map fun j => f 0 j).length =
                a' * N + b.val := by
              simp only [List.length_map, List.length_finRange, Nat.succ_mul]
              omega
            rw [hsub]
            have ih' := ih (fun r c => f r.succ c) ⟨a', ha'⟩ b
            dsimp only at ih'
            have ha_eq : a = Fin.succ ⟨a', ha'⟩ := Fin.ext ha
            rw [ha_eq]
            exact ih'
  exact hgen k x i j

/-- Weighted binary sum `SUM(x) = ∑_{j < N} 2^{N - 1 - j} * ∑_{i < k} x_{i, j}` (MSB at `j = 0`). -/
def additionSum {k N : Nat} (x : Mat k N) : Nat :=
  ∑ j : Fin N, 2 ^ (N - 1 - j.val) * (∑ i : Fin k, if x i j then 1 else 0)

/-- Carry threshold predicate `U_{k, N}(x)`: `true` iff `additionSum x ≥ 2 ^ N`. -/
def additionThresh (k N : Nat) (x : Mat k N) : Bool :=
  decide (2 ^ N ≤ additionSum x)

/-- `C` is a well-formed `MonMajCircuit` on `k * N` inputs computing `additionThresh k N`. -/
def ComputesAddition (C : MonMajCircuit) (k N : Nat) : Prop :=
  C.WellFormed ∧ C.varCount = k * N ∧ ∀ x : Mat k N, C.eval (encodeMat x) = additionThresh k N x

/-- Least-significant-bit zero-padding from `M` columns to `N` columns (`M ≤ N`). -/
def padLSBMat {k M N : Nat} (_hMN : M ≤ N) (x : Mat k M) : Mat k N :=
  fun i j => if h : j.val < M then x i ⟨j.val, h⟩ else false

/-- Most-significant-bit zero-padding from `M` columns to `N` columns (`M ≤ N`), included for
contrasting LSB vs MSB padding requirements. -/
def padMSBMat {k M N : Nat} (_hMN : M ≤ N) (x : Mat k M) : Mat k N :=
  fun i j => if h : N - M ≤ j.val then x i ⟨j.val - (N - M), by omega⟩ else false

/-- LSB zero-padding scales `additionSum` by `2 ^ (N - M)`. -/
theorem additionSum_padLSBMat {k M N : Nat} (hMN : M ≤ N) (x : Mat k M) :
    additionSum (padLSBMat hMN x) = 2 ^ (N - M) * additionSum x := by
  unfold additionSum
  have h1 : (∑ j : Fin N, 2 ^ (N - 1 - j.val) * (∑ i : Fin k, if padLSBMat hMN x i j then 1 else 0)) =
      ∑ j ∈ Finset.range N, if h : j < M then
        2 ^ (N - 1 - j) * (∑ i : Fin k, if x i ⟨j, h⟩ then 1 else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (n := N) (fun j => if h : j < M then
        2 ^ (N - 1 - j) * (∑ i : Fin k, if x i ⟨j, h⟩ then 1 else 0) else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [padLSBMat]
    by_cases hjm : j.val < M
    · simp only [hjm, ↓reduceDIte]
    · simp [hjm]
  have h2 : (∑ j : Fin M, 2 ^ (M - 1 - j.val) * (∑ i : Fin k, if x i j then 1 else 0)) =
      ∑ j ∈ Finset.range M, if h : j < M then
        2 ^ (M - 1 - j) * (∑ i : Fin k, if x i ⟨j, h⟩ then 1 else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (n := M) (fun j => if h : j < M then
        2 ^ (M - 1 - j) * (∑ i : Fin k, if x i ⟨j, h⟩ then 1 else 0) else 0)]
    refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  rw [h1, h2, show N = M + (N - M) by omega, Finset.sum_range_add]
  have htail : (∑ t ∈ Finset.range (N - M), if h : M + t < M then
      2 ^ (M + (N - M) - 1 - (M + t)) * (∑ i : Fin k, if x i ⟨M + t, h⟩ then 1 else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [show ¬(M + t < M) by omega]
  rw [htail, Nat.add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j < M := Finset.mem_range.mp hj
  simp only [hjm, ↓reduceDIte]
  have hexp : M + (N - M) - 1 - j = (N - M) + (M - 1 - j) := by omega
  have hsub : M + (N - M) - M = N - M := by omega
  rw [hexp, hsub, Nat.pow_add, Nat.mul_assoc]

/-- LSB zero-padding preserves `additionThresh` exactly. -/
theorem additionThresh_padLSBMat {k M N : Nat} (hMN : M ≤ N) (x : Mat k M) :
    additionThresh k N (padLSBMat hMN x) = additionThresh k M x := by
  unfold additionThresh
  rw [additionSum_padLSBMat hMN x]
  have hpow : (2 ^ N : Nat) = 2 ^ (N - M) * 2 ^ M := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hMN]
  rw [hpow]
  have hpos : 0 < 2 ^ (N - M) := Nat.one_le_two_pow
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact Nat.mul_le_mul_left_iff hpos)

/-- MSB zero-padding leaves `additionSum` unshifted (`additionSum (padMSBMat hMN x) = additionSum x`). -/
theorem additionSum_padMSBMat {k M N : Nat} (hMN : M ≤ N) (x : Mat k M) :
    additionSum (padMSBMat hMN x) = additionSum x := by
  unfold additionSum
  have h1 : (∑ j : Fin N, 2 ^ (N - 1 - j.val) * (∑ i : Fin k, if padMSBMat hMN x i j then 1 else 0)) =
      ∑ j ∈ Finset.range N, if h : N - M ≤ j ∧ j < N then
        2 ^ (N - 1 - j) * (∑ i : Fin k, if x i ⟨j - (N - M), by omega⟩ then 1 else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (n := N) (fun j => if h : N - M ≤ j ∧ j < N then
        2 ^ (N - 1 - j) * (∑ i : Fin k, if x i ⟨j - (N - M), by omega⟩ then 1 else 0) else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [padMSBMat]
    by_cases hjn : N - M ≤ j.val
    · simp [hjn, j.isLt]
    · simp [hjn]
  have h2 : (∑ j : Fin M, 2 ^ (M - 1 - j.val) * (∑ i : Fin k, if x i j then 1 else 0)) =
      ∑ j ∈ Finset.range M, if h : j < M then
        2 ^ (M - 1 - j) * (∑ i : Fin k, if x i ⟨j, h⟩ then 1 else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (n := M) (fun j => if h : j < M then
        2 ^ (M - 1 - j) * (∑ i : Fin k, if x i ⟨j, h⟩ then 1 else 0) else 0)]
    refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  rw [h1, h2]
  have hN_range : Finset.range N = Finset.range ((N - M) + M) := by congr 1; omega
  rw [hN_range, Finset.sum_range_add]
  have hhead : (∑ j ∈ Finset.range (N - M), if h : N - M ≤ j ∧ j < N then
      2 ^ (N - 1 - j) *
        (∑ i : Fin k, if x i ⟨j - (N - M), by omega⟩ then 1 else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt := Finset.mem_range.mp hj
    simp [show ¬(N - M ≤ j) by omega]
  rw [hhead, Nat.zero_add]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htm : t < M := Finset.mem_range.mp ht
  have hge : N - M ≤ N - M + t ∧ N - M + t < N := by omega
  have hexp : N - 1 - (N - M + t) = M - 1 - t := by omega
  have hidx : (N - M + t) - (N - M) = t := by omega
  simp only [hge, htm, ↓reduceDIte, hexp, hidx]
  exact congrArg (2 ^ (M - 1 - t) * ·) (Finset.sum_congr rfl fun i _ => rfl)

/-- Restricting a `MonMajCircuit` computing `U_{k, N}` via LSB zero-padding produces a circuit
computing `U_{k, M}` with at most the same size and depth. -/
theorem restrictCircuitLSB {C : MonMajCircuit} {k M N : Nat} (hMN : M ≤ N)
    (hC : ComputesAddition C k N) :
    ∃ C' : MonMajCircuit, ComputesAddition C' k M ∧ C'.size ≤ C.size ∧ C'.depth ≤ C.depth := by
  let f : Nat → Sum Bool Nat := fun idx =>
    let row := idx / N
    let col := idx % N
    if col < M then .inr (row * M + col) else .inl false
  let C' := C.mapInputs (k * M) f
  have hf : ∀ idx < C.varCount, match f idx with | .inl _ => True | .inr j => j < k * M := by
    intro idx hidx
    rw [hC.2.1] at hidx
    dsimp only [f]
    split_ifs with hcol
    · have hN0 : 0 < N := by
        by_contra hNle
        have hN0' : N = 0 := by omega
        subst hN0'; simp at hidx
      have hrow : idx / N < k := (Nat.div_lt_iff_lt_mul hN0).mpr hidx
      calc (idx / N) * M + idx % N
          < (idx / N) * M + M := Nat.add_lt_add_left hcol _
        _ = (idx / N + 1) * M := by rw [Nat.succ_mul]
        _ ≤ k * M := Nat.mul_le_mul_right M hrow
    · trivial
  have hspec := C.mapInputs_spec hC.1 (k * M) f hf
  refine ⟨C', ⟨hspec.1, hspec.2.1, fun x => ?_⟩, le_of_eq hspec.2.2.2.1, le_of_eq hspec.2.2.1⟩
  rw [hspec.2.2.2.2 (encodeMat x)]
  have hpb : ∀ idx < C.varCount,
      OracleCircuit.lookup (pullbackWord C.varCount f (encodeMat x)) idx =
        OracleCircuit.lookup (encodeMat (padLSBMat hMN x)) idx := by
    intro idx hidx
    rw [lookup_pullbackWord hidx]
    rw [hC.2.1] at hidx
    have hN0 : 0 < N := by
      by_contra hNle
      have hN0' : N = 0 := by omega
      subst hN0'; simp at hidx
    have hrow : idx / N < k := (Nat.div_lt_iff_lt_mul hN0).mpr hidx
    have hcol : idx % N < N := Nat.mod_lt idx hN0
    have heq : (⟨idx / N, hrow⟩ : Fin k).val * N + (⟨idx % N, hcol⟩ : Fin N).val = idx := by
      dsimp only
      rw [Nat.mul_comm (idx / N) N]
      exact Nat.div_add_mod idx N
    have hlu := lookup_encodeMat (padLSBMat hMN x) ⟨idx / N, hrow⟩ ⟨idx % N, hcol⟩
    rw [heq] at hlu
    rw [hlu]
    dsimp only [f, padLSBMat]
    split_ifs with hcm
    · exact lookup_encodeMat x ⟨idx / N, hrow⟩ ⟨idx % N, hcm⟩
    · rfl
  have hagree : C.eval (pullbackWord C.varCount f (encodeMat x)) =
      C.eval (encodeMat (padLSBMat hMN x)) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact C.eval_monotone hC.1 fun i hi h => (hpb i hi).symm.trans h
    · exact C.eval_monotone hC.1 fun i hi h => (hpb i hi).trans h
  rw [hagree, hC.2.2 (padLSBMat hMN x), additionThresh_padLSBMat hMN x]

/-- Pads a `d × N` matrix with `0` rows at the bottom (`d ≤ k`) to obtain a `k × N` matrix. -/
def dropRowsMat {d k N : Nat} (_hdk : d ≤ k) (x : Mat d N) : Mat k N :=
  fun i j => if h : i.val < d then x ⟨i.val, h⟩ j else false

/-- Adding zero rows preserves `additionSum` and `additionThresh` identically. -/
theorem additionThresh_dropRowsMat {d k N : Nat} (hdk : d ≤ k) (x : Mat d N) :
    additionSum (dropRowsMat hdk x) = additionSum x ∧
    additionThresh k N (dropRowsMat hdk x) = additionThresh d N x := by
  have hs : additionSum (dropRowsMat hdk x) = additionSum x := by
    unfold additionSum
    refine Finset.sum_congr rfl fun j _ => congrArg (2 ^ (N - 1 - j.val) * ·) ?_
    have h1 : (∑ i : Fin k, if dropRowsMat hdk x i j then 1 else 0) =
        ∑ i ∈ Finset.range k, if h : i < d then if x ⟨i, h⟩ j then 1 else 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (n := k)
        (fun i => if h : i < d then if x ⟨i, h⟩ j then 1 else 0 else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [dropRowsMat]
      by_cases hid : i.val < d
      · simp only [hid, ↓reduceDIte]
      · simp [hid]
    have h2 : (∑ i : Fin d, if x i j then 1 else 0) =
        ∑ i ∈ Finset.range d, if h : i < d then if x ⟨i, h⟩ j then 1 else 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (n := d)
        (fun i => if h : i < d then if x ⟨i, h⟩ j then 1 else 0 else 0)]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [h1, h2, show k = d + (k - d) by omega, Finset.sum_range_add]
    have htail : (∑ t ∈ Finset.range (k - d), if h : d + t < d then
        if x ⟨d + t, h⟩ j then 1 else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun t _ => by simp [show ¬(d + t < d) by omega]
    rw [htail, Nat.add_zero]
  exact ⟨hs, by unfold additionThresh; rw [hs]⟩

/-- Restricting a `MonMajCircuit` computing `U_{k, N}` by zeroing rows `d .. k - 1` produces a
circuit computing `U_{d, N}` with at most the same size and depth. -/
theorem restrictCircuitRows {C : MonMajCircuit} {d k N : Nat} (hdk : d ≤ k)
    (hC : ComputesAddition C k N) :
    ∃ C' : MonMajCircuit, ComputesAddition C' d N ∧ C'.size ≤ C.size ∧ C'.depth ≤ C.depth := by
  let f : Nat → Sum Bool Nat := fun idx =>
    if idx < d * N then .inr idx else .inl false
  let C' := C.mapInputs (d * N) f
  have hf : ∀ idx < C.varCount, match f idx with | .inl _ => True | .inr j => j < d * N := by
    intro idx _
    dsimp only [f]
    split_ifs with h
    · exact h
    · trivial
  have hspec := C.mapInputs_spec hC.1 (d * N) f hf
  refine ⟨C', ⟨hspec.1, hspec.2.1, fun x => ?_⟩, le_of_eq hspec.2.2.2.1, le_of_eq hspec.2.2.1⟩
  rw [hspec.2.2.2.2 (encodeMat x)]
  have hpb : ∀ idx < C.varCount,
      OracleCircuit.lookup (pullbackWord C.varCount f (encodeMat x)) idx =
        OracleCircuit.lookup (encodeMat (dropRowsMat hdk x)) idx := by
    intro idx hidx
    rw [lookup_pullbackWord hidx]
    rw [hC.2.1] at hidx
    have hN0 : 0 < N := by
      by_contra hNle
      have hN0' : N = 0 := by omega
      subst hN0'; simp at hidx
    have hrow : idx / N < k := (Nat.div_lt_iff_lt_mul hN0).mpr hidx
    have hcol : idx % N < N := Nat.mod_lt idx hN0
    have heq : (⟨idx / N, hrow⟩ : Fin k).val * N + (⟨idx % N, hcol⟩ : Fin N).val = idx := by
      dsimp only
      rw [Nat.mul_comm (idx / N) N]
      exact Nat.div_add_mod idx N
    have hlu := lookup_encodeMat (dropRowsMat hdk x) ⟨idx / N, hrow⟩ ⟨idx % N, hcol⟩
    rw [heq] at hlu
    rw [hlu]
    dsimp only [f, dropRowsMat]
    by_cases h1 : idx < d * N
    · have h2 : idx / N < d := (Nat.div_lt_iff_lt_mul hN0).mpr h1
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      have hlu2 := lookup_encodeMat x ⟨idx / N, h2⟩ ⟨idx % N, hcol⟩
      have heq2 : (⟨idx / N, h2⟩ : Fin d).val * N + (⟨idx % N, hcol⟩ : Fin N).val = idx := by
        dsimp only
        rw [Nat.mul_comm (idx / N) N]
        exact Nat.div_add_mod idx N
      rw [heq2] at hlu2
      exact hlu2
    · have h2 : ¬(idx / N < d) := by
        intro hlt
        exact h1 ((Nat.div_lt_iff_lt_mul hN0).mp hlt)
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  have hagree : C.eval (pullbackWord C.varCount f (encodeMat x)) =
      C.eval (encodeMat (dropRowsMat hdk x)) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact C.eval_monotone hC.1 fun i hi h => (hpb i hi).symm.trans h
    · exact C.eval_monotone hC.1 fun i hi h => (hpb i hi).trans h
  rw [hagree, hC.2.2 (dropRowsMat hdk x), (additionThresh_dropRowsMat hdk x).2]

/-! ## Section 3: Depth-1 Weighted Threshold Extraction & Finite `ℚ` Distributions -/

/-- Monotone nonnegative integer weighted threshold gate over `k × N` binary matrices. -/
structure WeightedThresh (k N : Nat) where
  weights : Fin k → Fin N → Nat
  threshold : Nat

/-- Weighted sum of active variables for `g : WeightedThresh k N` on matrix `x`. -/
def WeightedThresh.weightedSum {k N : Nat} (g : WeightedThresh k N) (x : Mat k N) : Nat :=
  ∑ j : Fin N, ∑ i : Fin k, if x i j then g.weights i j else 0

/-- Evaluates `g : WeightedThresh k N` on `x` (`true` iff `weightedSum ≥ threshold`). -/
def WeightedThresh.eval {k N : Nat} (g : WeightedThresh k N) (x : Mat k N) : Bool :=
  decide (g.threshold ≤ g.weightedSum x)

/-- Total weight `∑_{i, j} weights i j` of a `WeightedThresh k N`. -/
def WeightedThresh.totalWeight {k N : Nat} (g : WeightedThresh k N) : Nat :=
  ∑ j : Fin N, ∑ i : Fin k, g.weights i j

private theorem nat_le_add_iff_sub_le (a b c : Nat) : a ≤ b + c ↔ a - b ≤ c := by
  omega

private theorem monMajEvalGates_getElem (x : OracleCircuit.Word) (C : MonMajCircuit)
    (_hC : C.WellFormed) (i : Nat) (hi : i < C.gates.length) :
    OracleCircuit.lookup (monMajEvalGates x C.gates []) i =
      (C.gates[i]'hi).eval x (monMajEvalGates x (C.gates.take i) []) := by
  have hsplit : C.gates = C.gates.take i ++ ([C.gates[i]'hi] ++ C.gates.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i C.gates]
    congr 1
    exact List.drop_eq_getElem_cons hi
  conv_lhs => rw [hsplit, monMajEvalGates_append, monMajEvalGates_append]
  have hlen : (monMajEvalGates x (C.gates.take i) []).length = i := by
    rw [monMajEvalGates_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [monMajEvalGates_prefix x (C.gates.drop (i + 1)) _
    (by rw [monMajEvalGates_length, List.length_singleton, hlen]; omega)]
  have hs := monMajEvalGates_snoc_lookup x (C.gates[i]'hi) (monMajEvalGates x (C.gates.take i) [])
  rw [hlen] at hs
  exact hs

private theorem monMajEvalGates_take_lookup (x : OracleCircuit.Word) (gs : List MonMajGateOp)
    (k s : Nat) (hsk : s < k) (hk : k ≤ gs.length) :
    OracleCircuit.lookup (monMajEvalGates x (gs.take k) []) s =
      OracleCircuit.lookup (monMajEvalGates x gs []) s := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  conv_rhs => rw [hsplit, monMajEvalGates_append]
  have hlen : s < (monMajEvalGates x (gs.take k) []).length := by
    rw [monMajEvalGates_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hk]
    exact hsk
  exact (monMajEvalGates_prefix x (gs.drop k) _ hlen).symm

private theorem sum_range_mul_eq_sum_fin (m N : Nat) (fn : Nat → Nat) :
    (∑ idx ∈ Finset.range (m * N), fn idx) =
      ∑ j : Fin N, ∑ i : Fin m, fn (i.val * N + j.val) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have htail : (∑ j ∈ Finset.range N, fn (m * N + j)) = ∑ j : Fin N, fn (m * N + j.val) := by
        rw [← Fin.sum_univ_eq_sum_range (n := N) (fun j => fn (m * N + j))]
      rw [htail, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_eq_sum_range (n := m + 1) (fun i => fn (i * N + j.val)),
        Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range (n := m) (fun i => fn (i * N + j.val))]

/-- Depth-`≤ 1` monotone majority circuit extraction: any well-formed `MonMajCircuit` on `k * N`
inputs of depth `≤ 1` either computes a constant Boolean function or equals a `WeightedThresh k N`
with `totalWeight ≤ max C.size 1`. -/
theorem depthLe1_to_const_or_weightedThresh {k N : Nat} (C : MonMajCircuit)
    (hC : C.WellFormed) (hvc : C.varCount = k * N) (hdep : C.depth ≤ 1) :
    (∃ b : Bool, ∀ x : Mat k N, C.eval (encodeMat x) = b) ∨
    (∃ g : WeightedThresh k N, g.totalWeight ≤ max C.size 1 ∧
      ∀ x : Mat k N, C.eval (encodeMat x) = g.eval x) := by
  have hout := hC.1
  cases hgo : C.gates[C.output] with
  | const b =>
      refine Or.inl ⟨b, fun x => ?_⟩
      dsimp only [MonMajCircuit.eval]
      rw [monMajEvalGates_getElem (encodeMat x) C hC C.output hout, hgo]
      rfl
  | input idx =>
      have hval := hC.2 ⟨C.output, hout⟩
      rw [hgo] at hval
      simp only [MonMajGateOp.valid, decide_eq_true_eq, hvc] at hval
      have hN0 : 0 < N := by
        by_contra hNle
        have hN0' : N = 0 := by omega
        subst hN0'; simp at hval
      let r0 : Fin k := ⟨idx / N, (Nat.div_lt_iff_lt_mul hN0).mpr hval⟩
      let c0 : Fin N := ⟨idx % N, Nat.mod_lt idx hN0⟩
      let g : WeightedThresh k N :=
        { weights := fun i j => if i = r0 ∧ j = c0 then 1 else 0
          threshold := 1 }
      refine Or.inr ⟨g, ?_, fun x => ?_⟩
      · have htot : g.totalWeight = 1 := by
          dsimp only [WeightedThresh.totalWeight, g]
          have hrow : ∀ j : Fin N, (∑ i : Fin k, if i = r0 ∧ j = c0 then 1 else 0) =
              if j = c0 then 1 else 0 := by
            intro j
            by_cases hj : j = c0
            · subst hj; simp
            · simp [hj]
          simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [htot]
        exact le_max_right _ _
      · dsimp only [MonMajCircuit.eval]
        rw [monMajEvalGates_getElem (encodeMat x) C hC C.output hout, hgo, MonMajGateOp.eval]
        have hidx_eq : r0.val * N + c0.val = idx := by
          dsimp only [r0, c0]
          rw [Nat.mul_comm (idx / N) N]
          exact Nat.div_add_mod idx N
        have hlu : OracleCircuit.lookup (encodeMat x) idx = x r0 c0 := by
          simpa [hidx_eq] using lookup_encodeMat x r0 c0
        have hsum : (∑ j : Fin N, ∑ i : Fin k, if x i j then (if i = r0 ∧ j = c0 then 1 else 0) else 0) =
            if x r0 c0 then 1 else 0 := by
          rw [Finset.sum_eq_single c0]
          · rw [Finset.sum_eq_single r0]
            · simp
            · intro i _ hi; simp [hi]
            · intro hr0; exact absurd (Finset.mem_univ r0) hr0
          · intro j _ hj
            refine Finset.sum_eq_zero fun i _ => ?_
            simp [hj]
          · intro hc0; exact absurd (Finset.mem_univ c0) hc0
        rw [hlu]
        apply Bool.eq_iff_iff.mpr
        rw [WeightedThresh.eval, decide_eq_true_eq]
        dsimp only [WeightedThresh.weightedSum, g]
        rw [hsum]
        cases x r0 c0 <;> decide
  | thr thr srcs =>
      have hs_not_thr : ∀ s ∈ srcs, ∃ (hslt : s < C.output),
          match C.gates[s]'(Nat.lt_trans hslt hout) with
          | .const _ | .input _ => True
          | .thr _ _ => False := by
        intro s hs
        have hval := hC.2 ⟨C.output, hout⟩
        have hval' := hval
        rw [hgo] at hval'
        simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval'
        have hslt := hval' s hs
        have hwd_s := C.wireDepth_thr_child_lt hout hgo hval hs
        have hwd_out := C.wireDepth_le_depth hout
        have hwd0 : C.wireDepth s = 0 := by omega
        refine ⟨hslt, ?_⟩
        have hslt_g : s < C.gates.length := Nat.lt_trans hslt hout
        cases hgs : C.gates[s]'hslt_g with
        | const _ | input _ => trivial
        | thr t' srcs' =>
            rw [wireDepth_gate_eq C hslt_g, hgs] at hwd0
            simp [monMajGateDepth] at hwd0
      let isConstTrue : Nat → Bool := fun s =>
        match C.gates[s]? with
        | some (.const true) => true
        | _ => false
      let wireWeight : Nat → Nat := fun idx =>
        (srcs.filter fun s => C.gates[s]? == some (.input idx)).length
      let c1 : Nat := (srcs.filter isConstTrue).length
      by_cases hc1 : thr ≤ c1
      · refine Or.inl ⟨true, fun x => ?_⟩
        dsimp only [MonMajCircuit.eval]
        rw [monMajEvalGates_getElem (encodeMat x) C hC C.output hout, hgo, MonMajGateOp.eval]
        simp only [decide_eq_true_eq]
        have hsub : ∀ s ∈ srcs, isConstTrue s = true →
            OracleCircuit.lookup (monMajEvalGates (encodeMat x) (C.gates.take C.output) []) s = true := by
          intro s hs hct
          obtain ⟨hslt, _⟩ := hs_not_thr s hs
          have hslt_g : s < C.gates.length := Nat.lt_trans hslt hout
          have hct' : C.gates[s]'hslt_g = .const true := by
            dsimp only [isConstTrue] at hct
            rw [List.getElem?_eq_getElem hslt_g] at hct
            cases hgs : C.gates[s]'hslt_g with
            | const b => rw [hgs] at hct; cases b <;> simp at hct; rfl
            | input _ | thr _ _ => rw [hgs] at hct; simp at hct
          rw [monMajEvalGates_take_lookup (encodeMat x) C.gates C.output s hslt (Nat.le_of_lt hout),
            monMajEvalGates_getElem (encodeMat x) C hC s hslt_g, hct']
          rfl
        have hle := filter_length_le_of_imp srcs isConstTrue
          (OracleCircuit.lookup (monMajEvalGates (encodeMat x) (C.gates.take C.output) [])) hsub
        exact le_trans hc1 hle
      · have hc1_lt : c1 < thr := Nat.lt_of_not_ge hc1
        by_cases hN0 : N = 0
        · refine Or.inl ⟨false, fun x => ?_⟩
          dsimp only [MonMajCircuit.eval]
          rw [monMajEvalGates_getElem (encodeMat x) C hC C.output hout, hgo, MonMajGateOp.eval]
          simp only [decide_eq_false_iff_not, Nat.not_le]
          have hfil : srcs.filter (OracleCircuit.lookup (monMajEvalGates (encodeMat x) (C.gates.take C.output) [])) =
              srcs.filter isConstTrue := by
            refine List.filter_congr fun s hs => ?_
            obtain ⟨hslt, hnt⟩ := hs_not_thr s hs
            have hslt_g : s < C.gates.length := Nat.lt_trans hslt hout
            have hlu := monMajEvalGates_take_lookup (encodeMat x) C.gates C.output s hslt (Nat.le_of_lt hout)
            rw [monMajEvalGates_getElem (encodeMat x) C hC s hslt_g] at hlu
            rw [hlu]
            cases hgs : C.gates[s]'hslt_g with
            | const b =>
                simp only [MonMajGateOp.eval, isConstTrue, List.getElem?_eq_getElem hslt_g, hgs]
                cases b <;> rfl
            | input idx =>
                have hvs := hC.2 ⟨s, hslt_g⟩
                rw [hgs, hvc, hN0, Nat.mul_zero] at hvs
                simp [MonMajGateOp.valid] at hvs
            | thr _ _ => rw [hgs] at hnt; exact False.elim hnt
          rw [hfil]
          exact hc1_lt
        · let g : WeightedThresh k N :=
            { weights := fun i j => wireWeight (i.val * N + j.val)
              threshold := thr - c1 }
          refine Or.inr ⟨g, ?_, fun x => ?_⟩
          · have htot_eq : g.totalWeight = ∑ idx ∈ Finset.range (k * N), wireWeight idx := by
              dsimp only [WeightedThresh.totalWeight, g]
              exact (sum_range_mul_eq_sum_fin k N wireWeight).symm
            have hsum_le : ∑ idx ∈ Finset.range (k * N), wireWeight idx ≤ srcs.length := by
              have hgen : ∀ (l : List Nat),
                  ∑ idx ∈ Finset.range (k * N),
                    (l.filter fun s => C.gates[s]? == some (.input idx)).length ≤ l.length := by
                intro l
                induction l with
                | nil => simp
                | cons s ss ih =>
                    simp only [List.length_cons]
                    have hsplit : ∀ idx ∈ Finset.range (k * N),
                        ((s :: ss).filter fun u => C.gates[u]? == some (.input idx)).length =
                        (ss.filter fun u => C.gates[u]? == some (.input idx)).length +
                          if (C.gates[s]? == some (.input idx)) = true then 1 else 0 := by
                      intro idx _
                      rw [List.filter_cons]
                      cases C.gates[s]? == some (.input idx) <;> simp
                    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
                    have h1 : ∑ idx ∈ Finset.range (k * N),
                        (if (C.gates[s]? == some (.input idx)) = true then 1 else 0) ≤ 1 := by
                      cases hcs : C.gates[s]? with
                      | none => simp
                      | some gate =>
                          cases gate with
                          | const _ | thr _ _ => simp
                          | input v =>
                              by_cases hv : v < k * N
                              · simp only [beq_iff_eq, Option.some.injEq, MonMajGateOp.input.injEq]
                                have hpt : ∀ idx ∈ Finset.range (k * N),
                                    (if v = idx then 1 else 0) = if idx = v then 1 else 0 := by
                                  intro idx _; by_cases h : v = idx <;> simp [h, eq_comm]
                                rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
                                simp [hv]
                              · have hz : ∑ idx ∈ Finset.range (k * N),
                                    (if (some (MonMajGateOp.input v) == some (.input idx)) = true then 1 else 0) = 0 :=
                                  Finset.sum_eq_zero fun idx hidx => by
                                    have hlt := Finset.mem_range.mp hidx
                                    simp only [beq_iff_eq, Option.some.injEq, MonMajGateOp.input.injEq]
                                    simp [show v ≠ idx by omega]
                                rw [hz]; exact Nat.zero_le 1
                    omega
              exact hgen srcs
            have hsrcs_size : srcs.length ≤ C.size := by
              have hgate : (C.gates[C.output]'hout).size = srcs.length := by rw [hgo]; rfl
              have hmem : C.gates[C.output]'hout ∈ C.gates := List.getElem_mem hout
              clear htot_eq hsum_le hs_not_thr hgo hvc hC hdep hc1 hc1_lt
              suffices hfold : ∀ (gs : List MonMajGateOp) (init : Nat) (g0 : MonMajGateOp),
                  g0 ∈ gs → init + g0.size ≤ gs.foldl (fun acc g => acc + g.size) init by
                have := hfold C.gates 0 (C.gates[C.output]'hout) hmem
                simpa [MonMajCircuit.size, hgate] using this
              intro gs
              induction gs with
              | nil => intro _ _ h; cases h
              | cons a l ih =>
                  intro init g0 hg0
                  rw [List.foldl_cons]
                  rcases List.mem_cons.mp hg0 with rfl | hmem'
                  · suffices hge : ∀ (ll : List MonMajGateOp) (acc0 : Nat),
                        acc0 ≤ ll.foldl (fun acc g => acc + g.size) acc0 from hge l (init + g0.size)
                    intro ll
                    induction ll with
                    | nil => intro acc0; exact Nat.le_refl _
                    | cons b bs ihb =>
                        intro acc0
                        rw [List.foldl_cons]
                        exact Nat.le_trans (Nat.le_add_right _ _) (ihb _)
                  · exact Nat.le_trans (by omega) (ih (init + a.size) g0 hmem')
            exact le_trans (by rw [htot_eq]; exact hsum_le)
              (le_trans hsrcs_size (le_max_left _ _))
          · dsimp only [MonMajCircuit.eval, WeightedThresh.eval, WeightedThresh.weightedSum, g]
            rw [monMajEvalGates_getElem (encodeMat x) C hC C.output hout, hgo, MonMajGateOp.eval]
            set prev := monMajEvalGates (encodeMat x) (C.gates.take C.output) []
            have hcnt : (srcs.filter (OracleCircuit.lookup prev)).length =
                c1 + ∑ j : Fin N, ∑ i : Fin k, if x i j then wireWeight (i.val * N + j.val) else 0 := by
              have hstep : ∀ s ∈ srcs,
                  (if OracleCircuit.lookup prev s = true then 1 else 0) =
                  (if isConstTrue s = true then 1 else 0) +
                    ∑ idx ∈ Finset.range (k * N),
                      if (C.gates[s]? == some (.input idx)) = true then
                        (if OracleCircuit.lookup (encodeMat x) idx then 1 else 0)
                      else 0 := by
                intro s hs
                obtain ⟨hslt, hnt⟩ := hs_not_thr s hs
                have hslt_g : s < C.gates.length := Nat.lt_trans hslt hout
                have hlu : OracleCircuit.lookup prev s =
                    (C.gates[s]'hslt_g).eval (encodeMat x) (monMajEvalGates (encodeMat x) (C.gates.take s) []) := by
                  dsimp only [prev]
                  rw [monMajEvalGates_take_lookup (encodeMat x) C.gates C.output s hslt (Nat.le_of_lt hout),
                    monMajEvalGates_getElem (encodeMat x) C hC s hslt_g]
                rw [hlu]
                cases hgs : C.gates[s]'hslt_g with
                | const b =>
                    have h0 : (∑ idx ∈ Finset.range (k * N),
                        if (C.gates[s]? == some (.input idx)) = true then
                          (if OracleCircuit.lookup (encodeMat x) idx then 1 else 0) else 0) = 0 :=
                      Finset.sum_eq_zero fun idx _ => by
                        simp [List.getElem?_eq_getElem hslt_g, hgs]
                    rw [h0, Nat.add_zero]
                    simp only [MonMajGateOp.eval, isConstTrue, List.getElem?_eq_getElem hslt_g, hgs]
                    cases b <;> rfl
                | input idx =>
                    have hvs := hC.2 ⟨s, hslt_g⟩
                    rw [hgs, hvc] at hvs
                    simp only [MonMajGateOp.valid, decide_eq_true_eq] at hvs
                    have hct : isConstTrue s = false := by
                      simp [isConstTrue, List.getElem?_eq_getElem hslt_g, hgs]
                    simp only [hct, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    have hpt : ∀ j ∈ Finset.range (k * N),
                        (if (C.gates[s]? == some (.input j)) = true then
                          (if OracleCircuit.lookup (encodeMat x) j then 1 else 0) else 0) =
                        if j = idx then (if OracleCircuit.lookup (encodeMat x) idx then 1 else 0) else 0 := by
                      intro j _
                      simp only [List.getElem?_eq_getElem hslt_g, hgs, beq_iff_eq, Option.some.injEq,
                        MonMajGateOp.input.injEq]
                      by_cases hj : idx = j
                      · subst hj; simp
                      · simp [hj, Ne.symm hj]
                    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
                    simp [hvs, MonMajGateOp.eval]
                    rfl
                | thr _ _ => rw [hgs] at hnt; exact False.elim hnt
              have hlen_filter : ∀ (l : List Nat) (p : Nat → Bool),
                  (l.filter p).length = (l.map fun s => if p s then 1 else 0).sum := by
                intro l p
                induction l with
                | nil => simp
                | cons a as ih =>
                    simp only [List.filter_cons, List.map_cons, List.sum_cons]
                    cases p a <;> simp [ih]
                    omega
              have hlist_sum : ∀ (l : List Nat) (f1 f2 : Nat → Nat),
                  (∀ s ∈ l, f1 s = f2 s) → (l.map f1).sum = (l.map f2).sum := by
                intro l f1 f2 hf12
                induction l with
                | nil => rfl
                | cons a as ih =>
                    simp only [List.map_cons, List.sum_cons]
                    rw [hf12 a (by simp), ih (fun u hu => hf12 u (by simp [hu]))]
              have hlist_add : ∀ (l : List Nat) (f1 f2 : Nat → Nat),
                  (l.map fun s => f1 s + f2 s).sum = (l.map f1).sum + (l.map f2).sum := by
                intro l f1 f2
                induction l with
                | nil => simp
                | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega
              have hswap_sum : ∀ (l : List Nat) (S : Finset Nat) (gfn : Nat → Nat → Nat),
                  (l.map fun s => ∑ idx ∈ S, gfn s idx).sum = ∑ idx ∈ S, (l.map fun s => gfn s idx).sum := by
                intro l S gfn
                induction l with
                | nil => simp
                | cons a as ih =>
                    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
              rw [hlen_filter, hlist_sum srcs _ _ hstep, hlist_add, ← hlen_filter srcs isConstTrue,
                hswap_sum]
              congr 1
              have hrange_eq : (∑ idx ∈ Finset.range (k * N),
                  (srcs.map fun s => if (C.gates[s]? == some (.input idx)) = true then
                    (if OracleCircuit.lookup (encodeMat x) idx then 1 else 0) else 0).sum) =
                  ∑ idx ∈ Finset.range (k * N),
                    if OracleCircuit.lookup (encodeMat x) idx then wireWeight idx else 0 := by
                refine Finset.sum_congr rfl fun idx _ => ?_
                have hfl := hlen_filter srcs (fun s => C.gates[s]? == some (.input idx))
                cases hlu : OracleCircuit.lookup (encodeMat x) idx
                · simp [wireWeight]
                · simp only [↓reduceIte, wireWeight, hfl]
              rw [hrange_eq, sum_range_mul_eq_sum_fin k N
                (fun idx => if OracleCircuit.lookup (encodeMat x) idx then wireWeight idx else 0)]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [lookup_encodeMat x i j]
            rw [hcnt]
            by_cases h1 : thr - c1 ≤ ∑ j : Fin N, ∑ i : Fin k,
                if x i j then wireWeight (i.val * N + j.val) else 0
            · have h2 : thr ≤ c1 + ∑ j : Fin N, ∑ i : Fin k,
                  if x i j then wireWeight (i.val * N + j.val) else 0 :=
                (nat_le_add_iff_sub_le _ _ _).mpr h1
              simp [h1, h2]
            · have h2 : ¬(thr ≤ c1 + ∑ j : Fin N, ∑ i : Fin k,
                  if x i j then wireWeight (i.val * N + j.val) else 0) :=
                fun h => h1 ((nat_le_add_iff_sub_le _ _ _).mp h)
              simp [h1, h2]

/-! ## Section 4: Finite `ℚ`-Valued Distributions (`FinDist`) & Level-1 Distributions -/

/-- Lightweight rational expectation/distribution over type `α`, avoiding `MeasureTheory` overhead
while preserving exact rational probability calculations and Fubini composition. -/
structure FinDist (α : Type*) where
  expect : (α → ℚ) → ℚ
  supp : α → Prop
  nonneg_expect : ∀ f : α → ℚ, (∀ x, supp x → 0 ≤ f x) → 0 ≤ expect f
  expect_const : ∀ c : ℚ, expect (fun _ => c) = c
  expect_add : ∀ f g : α → ℚ, expect (fun x => f x + g x) = expect f + expect g
  expect_smul : ∀ (c : ℚ) (f : α → ℚ), expect (fun x => c * f x) = c * expect f
  expect_congr : ∀ {f g : α → ℚ}, (∀ x, supp x → f x = g x) → expect f = expect g
  supp_nonempty : ∃ x, supp x

/-- Probability of Boolean predicate `P` under `d : FinDist α`. -/
def FinDist.prob {α : Type*} (d : FinDist α) (P : α → Bool) : ℚ :=
  d.expect (fun x => if P x then 1 else 0)

/-- Expectation is monotone on `d.supp`. -/
theorem FinDist.expect_mono {α : Type*} (d : FinDist α) {f g : α → ℚ}
    (h : ∀ x, d.supp x → f x ≤ g x) : d.expect f ≤ d.expect g := by
  have hdiff : 0 ≤ d.expect (fun x => g x + (-1) * f x) :=
    d.nonneg_expect _ fun x hx => by linarith [h x hx]
  rw [d.expect_add, d.expect_smul] at hdiff
  linarith

/-- Expectation linearity over subtraction. -/
theorem FinDist.expect_sub {α : Type*} (d : FinDist α) (f g : α → ℚ) :
    d.expect (fun x => f x - g x) = d.expect f - d.expect g := by
  have heq : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by funext x; ring
  rw [heq, d.expect_add, d.expect_smul]
  ring

/-- Expectation commutes with finite sums. -/
theorem FinDist.expect_finset_sum {α β : Type*} (d : FinDist α) (s : Finset β)
    (f : β → α → ℚ) :
    d.expect (fun x => ∑ b ∈ s, f b x) = ∑ b ∈ s, d.expect (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d.expect_const 0]
  | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      rw [d.expect_add, ih]

/-- Probabilities lie in `[0, 1]`. -/
theorem FinDist.prob_nonneg {α : Type*} (d : FinDist α) (P : α → Bool) : 0 ≤ d.prob P :=
  d.nonneg_expect _ fun x _ => by cases P x <;> norm_num

/-- Probabilities are at most `1`. -/
theorem FinDist.prob_le_one {α : Type*} (d : FinDist α) (P : α → Bool) : d.prob P ≤ 1 := by
  have h1 : d.prob P ≤ d.expect (fun _ => 1) :=
    d.expect_mono fun x _ => by cases P x <;> norm_num
  rwa [d.expect_const] at h1

/-- Monotonicity of `FinDist.prob` under pointwise implication on `d.supp`. -/
theorem FinDist.prob_mono {α : Type*} (d : FinDist α) {P Q : α → Bool}
    (h : ∀ x, d.supp x → P x = true → Q x = true) : d.prob P ≤ d.prob Q :=
  d.expect_mono fun x hx => by
    by_cases hp : P x = true
    · simp [hp, h x hx hp]
    · have hpf : P x = false := Bool.eq_false_iff.mpr hp
      simp [hpf]
      cases Q x <;> norm_num

/-- Congruence of `FinDist.prob` on `d.supp`. -/
theorem FinDist.prob_congr {α : Type*} (d : FinDist α) {P Q : α → Bool}
    (h : ∀ x, d.supp x → P x = Q x) : d.prob P = d.prob Q :=
  d.expect_congr fun x hx => by rw [h x hx]

/-- Complement rule `d.prob (fun x => !(P x)) = 1 - d.prob P`. -/
theorem FinDist.prob_not {α : Type*} (d : FinDist α) (P : α → Bool) :
    d.prob (fun x => !(P x)) = 1 - d.prob P := by
  unfold FinDist.prob
  have heq : (fun x => if !(P x) then (1 : ℚ) else 0) =
      (fun x => 1 - if P x then (1 : ℚ) else 0) := by
    funext x; cases P x <;> norm_num
  rw [heq, d.expect_sub, d.expect_const]

/-- Inclusion-exclusion identity `Pr[P] + Pr[Q] = Pr[P ∨ Q] + Pr[P ∧ Q]`. -/
theorem FinDist.prob_add_eq_or_add_and {α : Type*} (d : FinDist α) (P Q : α → Bool) :
    d.prob P + d.prob Q = d.prob (fun x => P x || Q x) + d.prob (fun x => P x && Q x) := by
  unfold FinDist.prob
  rw [← d.expect_add, ← d.expect_add]
  refine d.expect_congr fun x _ => ?_
  cases hP : P x <;> cases hQ : Q x <;> simp [hP, hQ]

/-- Inclusion-exclusion inequality `Pr[P] + Pr[Q] ≤ 1 + Pr[P ∧ Q]`. -/
theorem FinDist.prob_add_le_one_add_and {α : Type*} (d : FinDist α) (P Q : α → Bool) :
    d.prob P + d.prob Q ≤ 1 + d.prob (fun x => P x && Q x) := by
  rw [d.prob_add_eq_or_add_and]
  linarith [d.prob_le_one (fun x => P x || Q x)]

/-- Upper-tail Markov bound for bounded random variables on `FinDist`:
if `c ≤ E[X]` and `X ≤ M` on `supp`, with `a < M`, then `Pr[a ≤ X] ≥ (c - a) / (M - a)`. -/
theorem FinDist.markov_ge {α : Type*} (d : FinDist α) (X : α → ℚ) {c a M : ℚ}
    (hc : c ≤ d.expect X) (hM : ∀ x, d.supp x → X x ≤ M) (ha : a < M) :
    (c - a) / (M - a) ≤ d.prob (fun x => decide (a ≤ X x)) := by
  have hpt : ∀ x, d.supp x → X x ≤ a + (M - a) * (if decide (a ≤ X x) then 1 else 0) := by
    intro x hx
    by_cases hax : a ≤ X x
    · simp only [decide_eq_true_eq, hax, ↓reduceIte, mul_one]
      linarith [hM x hx]
    · simp only [decide_eq_true_eq, hax, ↓reduceIte, mul_zero, add_zero]
      exact le_of_lt (not_le.mp hax)
  have hexp : c ≤ a + (M - a) * d.prob (fun x => decide (a ≤ X x)) := by
    have hle := le_trans hc (d.expect_mono hpt)
    rw [d.expect_add, d.expect_const, d.expect_smul] at hle
    exact hle
  have hpos : 0 < M - a := sub_pos.mpr ha
  exact (div_le_iff₀ hpos).mpr (by linarith)

/-- Existence of a support element achieving at least the expectation of a `Nat`-valued function. -/
theorem FinDist.exists_ge_of_expect_ge {α : Type*} (d : FinDist α) (g : α → Nat) {c : ℚ}
    (hc : c ≤ d.expect (fun x => (g x : ℚ))) :
    ∃ x, d.supp x ∧ c ≤ (g x : ℚ) := by
  by_cases hc0 : c ≤ 0
  · obtain ⟨x, hx⟩ := d.supp_nonempty
    exact ⟨x, hx, le_trans hc0 (Nat.cast_nonneg _)⟩
  · have hc_pos : 0 < c := lt_of_not_ge hc0
    by_contra hnone
    push Not at hnone
    have hnum_pos : (0 : Int) < c.num := Rat.num_pos.mpr hc_pos
    have hden_pos : 0 < c.den := c.pos
    have hden_q : (0 : ℚ) < (c.den : ℚ) := Nat.cast_pos.mpr hden_pos
    let p : Nat := c.num.natAbs
    have hp_pos : 1 ≤ p := by omega
    have hmul_den : c * (c.den : ℚ) = (p : ℚ) := by
      have hp_int : (p : Int) = c.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
      calc c * (c.den : ℚ) = (c.num : ℚ) := Rat.mul_den_eq_num c
        _ = ((p : Int) : ℚ) := by rw [hp_int]
        _ = (p : ℚ) := by norm_cast
    let m : Nat := (p - 1) / c.den
    have hm_mul : m * c.den ≤ p - 1 := Nat.div_mul_le_self (p - 1) c.den
    have hm_lt : (m : ℚ) < c := by
      have h1 : (m : ℚ) * (c.den : ℚ) < (p : ℚ) := by
        exact_mod_cast (by omega : m * c.den < p)
      rw [← hmul_den] at h1
      exact lt_of_mul_lt_mul_right h1 hden_q.le
    have hupper : ∀ x, d.supp x → (g x : ℚ) ≤ (m : ℚ) := by
      intro x hx
      have hlt : (g x : ℚ) * (c.den : ℚ) < c * (c.den : ℚ) := mul_lt_mul_of_pos_right (hnone x hx) hden_q
      rw [hmul_den] at hlt
      have hmul : g x * c.den < p := by exact_mod_cast hlt
      have hle_nat : g x ≤ m := (Nat.le_div_iff_mul_le hden_pos).mpr (by omega)
      exact_mod_cast hle_nat
    have hexp_le : d.expect (fun x => (g x : ℚ)) ≤ (m : ℚ) := by
      have := d.expect_mono hupper
      rwa [d.expect_const] at this
    linarith

/-- Dirac distribution at `a`. -/
def FinDist.pure {α : Type*} (a : α) : FinDist α where
  expect f := f a
  supp x := x = a
  nonneg_expect _ h := h a rfl
  expect_const _ := rfl
  expect_add _ _ := rfl
  expect_smul _ _ := rfl
  expect_congr h := h a rfl
  supp_nonempty := ⟨a, rfl⟩

/-- Monadic bind (Fubini composition) of `FinDist`. -/
def FinDist.bind {α β : Type*} (d : FinDist α) (k : α → FinDist β) : FinDist β where
  expect f := d.expect (fun a => (k a).expect f)
  supp b := ∃ a, d.supp a ∧ (k a).supp b
  nonneg_expect _ h := d.nonneg_expect _ fun a ha => (k a).nonneg_expect _ fun b hb => h b ⟨a, ha, hb⟩
  expect_const c := by
    have heq : (fun a => (k a).expect (fun _ => c)) = (fun _ => c) := funext fun a => (k a).expect_const c
    rw [heq, d.expect_const]
  expect_add f g := by
    have heq : (fun a => (k a).expect fun x => f x + g x) =
        (fun a => (k a).expect f + (k a).expect g) := funext fun a => (k a).expect_add f g
    rw [heq, d.expect_add]
  expect_smul c f := by
    have heq : (fun a => (k a).expect fun x => c * f x) =
        (fun a => c * (k a).expect f) := funext fun a => (k a).expect_smul c f
    rw [heq, d.expect_smul]
  expect_congr {f g} h := d.expect_congr fun a ha => (k a).expect_congr fun b hb => h b ⟨a, ha, hb⟩
  supp_nonempty := by
    obtain ⟨a, ha⟩ := d.supp_nonempty
    obtain ⟨b, hb⟩ := (k a).supp_nonempty
    exact ⟨b, a, ha, hb⟩

/-- Pushforward of `FinDist` along `f : α → β`. -/
def FinDist.map {α β : Type*} (f : α → β) (d : FinDist α) : FinDist β :=
  d.bind (fun a => FinDist.pure (f a))

/-- `FinDist.map` expectation formula. -/
@[simp] theorem FinDist.expect_map {α β : Type*} (f : α → β) (d : FinDist α) (g : β → ℚ) :
    (d.map f).expect g = d.expect (fun a => g (f a)) := rfl

/-- `FinDist.map` probability formula. -/
@[simp] theorem FinDist.prob_map {α β : Type*} (f : α → β) (d : FinDist α) (P : β → Bool) :
    (d.map f).prob P = d.prob (fun a => P (f a)) := rfl

/-- Fair `1/2`-coin mixture of two distributions. -/
def FinDist.coin {α : Type*} (d₁ d₂ : FinDist α) : FinDist α where
  expect f := (d₁.expect f + d₂.expect f) / 2
  supp x := d₁.supp x ∨ d₂.supp x
  nonneg_expect _ h :=
    div_nonneg (add_nonneg (d₁.nonneg_expect _ fun x hx => h x (Or.inl hx))
      (d₂.nonneg_expect _ fun x hx => h x (Or.inr hx))) (by norm_num)
  expect_const c := by rw [d₁.expect_const, d₂.expect_const]; ring
  expect_add f g := by rw [d₁.expect_add, d₂.expect_add]; ring
  expect_smul c f := by rw [d₁.expect_smul, d₂.expect_smul]; ring
  expect_congr {f g} h := by
    rw [d₁.expect_congr (fun x hx => h x (Or.inl hx)),
      d₂.expect_congr (fun x hx => h x (Or.inr hx))]
  supp_nonempty := by
    obtain ⟨x, hx⟩ := d₁.supp_nonempty
    exact ⟨x, Or.inl hx⟩

/-- Uniform distribution over `Fin n` (`0 < n`). -/
def FinDist.unifFin (n : Nat) (hn : 0 < n) : FinDist (Fin n) where
  expect f := (∑ i : Fin n, f i) / (n : ℚ)
  supp _ := True
  nonneg_expect f h :=
    div_nonneg (Finset.sum_nonneg fun i _ => h i trivial) (Nat.cast_nonneg n)
  expect_const c := by
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hn0]
  expect_add f g := by rw [Finset.sum_add_distrib, add_div]
  expect_smul c f := by rw [← Finset.mul_sum, mul_div_assoc']
  expect_congr {f g} h := by
    congr 1; exact Finset.sum_congr rfl fun i _ => h i trivial
  supp_nonempty := ⟨⟨0, hn⟩, trivial⟩

/-- Uniform distribution over `(Fin n → Bool)`. -/
def FinDist.unifBits (n : Nat) : FinDist (Fin n → Bool) where
  expect f := (∑ b : Fin n → Bool, f b) / ((2 ^ n : Nat) : ℚ)
  supp _ := True
  nonneg_expect f h :=
    div_nonneg (Finset.sum_nonneg fun b _ => h b trivial) (Nat.cast_nonneg _)
  expect_const c := by
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    have hpos : ((2 ^ n : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.one_le_two_pow)
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c hpos
  expect_add f g := by rw [Finset.sum_add_distrib, add_div]
  expect_smul c f := by rw [← Finset.mul_sum, mul_div_assoc']
  expect_congr {f g} h := by
    congr 1; exact Finset.sum_congr rfl fun b _ => h b trivial
  supp_nonempty := ⟨fun _ => false, trivial⟩

/-- Any involution on `Fin n → Bool` preserves `FinDist.unifBits n`. -/
theorem FinDist.unifBits_map_invol {n : Nat} (σ : (Fin n → Bool) → (Fin n → Bool))
    (hσ : ∀ b, σ (σ b) = b) (f : (Fin n → Bool) → ℚ) :
    ((FinDist.unifBits n).map σ).expect f = (FinDist.unifBits n).expect f := by
  simp only [FinDist.expect_map, FinDist.unifBits]
  congr 1
  exact Equiv.sum_comp (Equiv.ofBijective σ (Function.Involutive.bijective hσ)) f

/-- `n`-fold i.i.d. product distribution over `Fin n → α`. -/
def FinDist.iidVec {α : Type*} (d : FinDist α) : (n : Nat) → FinDist (Fin n → α)
  | 0 => FinDist.pure Fin.elim0
  | n + 1 => (FinDist.iidVec d n).bind fun pref => d.map fun last => Fin.snoc pref last

/-- Discrete PMF weight of atom `a` under `d : FinDist α`. -/
def FinDist.probAtom {α : Type*} [DecidableEq α] (d : FinDist α) (a : α) : ℚ :=
  d.expect (fun x => if x = a then 1 else 0)

/-- `FinDist.probAtom` is nonnegative. -/
theorem FinDist.probAtom_nonneg {α : Type*} [DecidableEq α] (d : FinDist α) (a : α) :
    0 ≤ d.probAtom a :=
  d.nonneg_expect _ fun x _ => by split_ifs <;> norm_num

/-- Total mass of `probAtom` over `Fintype α` is `1`. -/
theorem FinDist.sum_probAtom {α : Type*} [Fintype α] [DecidableEq α] (d : FinDist α) :
    ∑ a : α, d.probAtom a = 1 := by
  unfold FinDist.probAtom
  rw [← d.expect_finset_sum]
  have h1 : ∀ x : α, (∑ a : α, if x = a then (1 : ℚ) else 0) = 1 := fun x => by
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hax; simp [Ne.symm hax]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [h1, d.expect_const]

/-- Expectation of `f : α → ℚ` under `d : FinDist α` equals the finite `probAtom`-weighted sum. -/
theorem FinDist.expect_eq_sum_probAtom {α : Type*} [Fintype α] [DecidableEq α]
    (d : FinDist α) (f : α → ℚ) :
    d.expect f = ∑ a : α, d.probAtom a * f a := by
  have hmul : ∀ a : α, d.probAtom a * f a = d.expect (fun x => if x = a then f a else 0) := by
    intro a
    unfold FinDist.probAtom
    rw [mul_comm, ← d.expect_smul]
    refine d.expect_congr fun x _ => ?_
    split_ifs <;> ring
  simp_rw [hmul, ← d.expect_finset_sum]
  refine d.expect_congr fun x _ => ?_
  symm
  rw [Finset.sum_eq_single x]
  · simp
  · intro a _ hax; simp [Ne.symm hax]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Matrix generator for `NO_1` (`YES'_1`): column `j` is `(bits j, ¬ bits j)`. -/
def no1Mat (N1 : Nat) (bits : Fin N1 → Bool) : Mat 2 N1 :=
  fun i j => if i.val = 0 then bits j else !(bits j)

/-- Matrix generator for `YES_1` conditioned on split column `R : Fin N1`:
columns `< R` are `(bits j, ¬ bits j)`, column `R` is `(1, 1)`, columns `> R` are `(0, 0)`. -/
def yes1Mat (N1 : Nat) (R : Fin N1) (bits : Fin N1 → Bool) : Mat 2 N1 :=
  fun i j =>
    if j.val < R.val then (if i.val = 0 then bits j else !(bits j))
    else if j.val = R.val then true
    else false

/-- Bitwise complement of a `k × N` matrix. -/
def negMat {k N : Nat} (x : Mat k N) : Mat k N :=
  fun i j => !(x i j)

/-- Matrix generator for `NO'_1` conditioned on `R : Fin N1`:
columns `< R` are `(bits j, ¬ bits j)`, column `R` is `(0, 0)`, columns `> R` are `(1, 1)`. -/
def no1PrimeMat (N1 : Nat) (R : Fin N1) (bits : Fin N1 → Bool) : Mat 2 N1 :=
  fun i j =>
    if j.val < R.val then (if i.val = 0 then bits j else !(bits j))
    else if j.val = R.val then false
    else true

/-- Level-1 `YES_1` distribution over `{0, 1}^{2 × N1}`. -/
def yes1Dist (N1 : Nat) (hN1 : 0 < N1) : FinDist (Mat 2 N1) :=
  (FinDist.unifFin N1 hN1).bind fun R => (FinDist.unifBits N1).map (yes1Mat N1 R)

/-- Level-1 `NO_1` distribution over `{0, 1}^{2 × N1}`. -/
def no1Dist (N1 : Nat) : FinDist (Mat 2 N1) :=
  (FinDist.unifBits N1).map (no1Mat N1)

/-- Level-1 `YES'_1` distribution (`= NO_1`). -/
def yes1PrimeDist (N1 : Nat) : FinDist (Mat 2 N1) :=
  no1Dist N1

/-- Level-1 `NO'_1` distribution (`= bitwise complement of YES_1`). -/
def no1PrimeDist (N1 : Nat) (hN1 : 0 < N1) : FinDist (Mat 2 N1) :=
  (yes1Dist N1 hN1).map negMat

/-! ## Section 5: `Fact 2.4` Base Level, `Claim 2.2`, & `Lemma 2.1(2)–(3)` -/

private theorem two_pow_tail_sum (N a : Nat) (ha : a ≤ N) :
    (∑ j ∈ Finset.range a, 2 ^ (N - 1 - j)) = 2 ^ N - 2 ^ (N - a) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hexp : N - a = (N - 1 - a) + 1 := by omega
      have hidx : N - 1 - a = N - (a + 1) := by omega
      rw [hidx]
      have hp1 : 2 ^ (N - a) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
      have hp2 : 2 ^ (N - (a + 1)) ≤ 2 ^ (N - a) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ (N - a) = 2 * 2 ^ (N - (a + 1)) := by
        rw [show N - a = (N - (a + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega

private theorem sum_fin2 (f : Fin 2 → Nat) : (∑ i : Fin 2, f i) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private theorem row2_bool_sum (b : Bool) :
    (∑ i : Fin 2, if (if i.val = 0 then b else !b) then 1 else 0) = 1 := by
  rw [sum_fin2]
  cases b <;> decide

/-- `SUM(x) = 2 ^ N1` for every `x` in `supp(YES_1)`. -/
theorem additionSum_yes1Mat {N1 : Nat} (R : Fin N1) (bits : Fin N1 → Bool) :
    additionSum (yes1Mat N1 R bits) = 2 ^ N1 := by
  unfold additionSum
  have hr : (∑ j : Fin N1, 2 ^ (N1 - 1 - j.val) * (∑ i : Fin 2, if yes1Mat N1 R bits i j then 1 else 0)) =
      ∑ j ∈ Finset.range N1,
        if j < R.val then 2 ^ (N1 - 1 - j)
        else if j = R.val then 2 * 2 ^ (N1 - 1 - j)
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (n := N1) (fun j =>
      if j < R.val then 2 ^ (N1 - 1 - j)
      else if j = R.val then 2 * 2 ^ (N1 - 1 - j)
      else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j.val < R.val
    · have hy : ∀ i : Fin 2, yes1Mat N1 R bits i j = if i.val = 0 then bits j else !(bits j) := fun i => by
        dsimp only [yes1Mat]; simp [h1]
      simp only [hy, h1, ↓reduceIte, row2_bool_sum, Nat.mul_one]
    · by_cases h2 : j.val = R.val
      · have hy : ∀ _i : Fin 2, yes1Mat N1 R bits _i j = true := fun _i => by
          dsimp only [yes1Mat]; simp [h2]
        simp only [hy, h2, ↓reduceIte, lt_self_iff_false]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_comm]
      · have hy : ∀ _i : Fin 2, yes1Mat N1 R bits _i j = false := fun _i => by
          dsimp only [yes1Mat]; simp [h1, h2]
        simp [hy, h1, h2]
  rw [hr]
  have hN1_range : Finset.range N1 = Finset.range (R.val + (N1 - R.val)) := by congr 1; omega
  rw [hN1_range, Finset.sum_range_add]
  have hpref : (∑ j ∈ Finset.range R.val,
      if j < R.val then 2 ^ (N1 - 1 - j)
      else if j = R.val then 2 * 2 ^ (N1 - 1 - j) else 0) =
      2 ^ N1 - 2 ^ (N1 - R.val) := by
    have hcon : (∑ j ∈ Finset.range R.val,
        if j < R.val then 2 ^ (N1 - 1 - j)
        else if j = R.val then 2 * 2 ^ (N1 - 1 - j) else 0) =
        ∑ j ∈ Finset.range R.val, 2 ^ (N1 - 1 - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
    rw [hcon, two_pow_tail_sum N1 R.val (Nat.le_of_lt R.isLt)]
  have hrem_pos : 1 ≤ N1 - R.val := by omega
  have hsuff : (∑ t ∈ Finset.range (N1 - R.val),
      if R.val + t < R.val then 2 ^ (N1 - 1 - (R.val + t))
      else if R.val + t = R.val then 2 * 2 ^ (N1 - 1 - (R.val + t)) else 0) =
      2 ^ (N1 - R.val) := by
    conv_lhs => rw [show N1 - R.val = 1 + (N1 - R.val - 1) by omega, Finset.sum_range_add]
    have h0 : (∑ j ∈ Finset.range 1,
        if R.val + j < R.val then 2 ^ (N1 - 1 - (R.val + j))
        else if R.val + j = R.val then 2 * 2 ^ (N1 - 1 - (R.val + j)) else 0) =
        2 ^ (N1 - R.val) := by
      simp only [Finset.sum_range_one, Nat.add_zero, lt_self_iff_false, ↓reduceIte]
      rw [show N1 - R.val = (N1 - 1 - R.val) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have htail : (∑ t ∈ Finset.range (N1 - R.val - 1),
        if R.val + (1 + t) < R.val then 2 ^ (N1 - 1 - (R.val + (1 + t)))
        else if R.val + (1 + t) = R.val then 2 * 2 ^ (N1 - 1 - (R.val + (1 + t))) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [show ¬(R.val + (1 + t) < R.val) by omega]
    rw [h0, htail, Nat.add_zero]
  rw [hpref, hsuff]
  have hp : 2 ^ (N1 - R.val) ≤ 2 ^ N1 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- `SUM(y) = 2 ^ N1 - 1` for every `y` in `supp(NO_1)` (`= supp(YES'_1)`). -/
theorem additionSum_no1Mat {N1 : Nat} (bits : Fin N1 → Bool) :
    additionSum (no1Mat N1 bits) = 2 ^ N1 - 1 := by
  unfold additionSum
  have hr : (∑ j : Fin N1, 2 ^ (N1 - 1 - j.val) * (∑ i : Fin 2, if no1Mat N1 bits i j then 1 else 0)) =
      ∑ j ∈ Finset.range N1, 2 ^ (N1 - 1 - j) := by
    rw [← Fin.sum_univ_eq_sum_range (n := N1) (fun j => 2 ^ (N1 - 1 - j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn1 : (∑ i : Fin 2, if no1Mat N1 bits i j then 1 else 0) = 1 := by
      rw [sum_fin2]
      by_cases hbj : bits j <;> simp [no1Mat, hbj]
    rw [hn1, Nat.mul_one]
  rw [hr, two_pow_tail_sum N1 N1 (Nat.le_refl N1), Nat.sub_self, Nat.pow_zero]

/-- `SUM(¬x) = k * (2 ^ N - 1) - SUM(x)` for any `x : Mat k N`. -/
theorem additionSum_negMat {k N : Nat} (x : Mat k N) :
    additionSum (negMat x) = k * (2 ^ N - 1) - additionSum x := by
  unfold additionSum
  have hsum_add : (∑ j : Fin N, 2 ^ (N - 1 - j.val) * (∑ i : Fin k, if negMat x i j then 1 else 0)) +
      (∑ j : Fin N, 2 ^ (N - 1 - j.val) * (∑ i : Fin k, if x i j then 1 else 0)) =
      k * (2 ^ N - 1) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j : Fin N,
        2 ^ (N - 1 - j.val) * (∑ i : Fin k, if negMat x i j then 1 else 0) +
        2 ^ (N - 1 - j.val) * (∑ i : Fin k, if x i j then 1 else 0) =
        2 ^ (N - 1 - j.val) * k := by
      intro j
      rw [← Nat.mul_add, ← Finset.sum_add_distrib]
      have hk : (∑ i : Fin k, ((if negMat x i j then 1 else 0) + (if x i j then 1 else 0))) = k := by
        have h1 : ∀ i : Fin k, ((if negMat x i j then 1 else 0) + (if x i j then 1 else 0)) = 1 := by
          intro i
          dsimp only [negMat]
          by_cases hx : x i j = true <;> simp [hx]
        simp [h1]
      rw [hk]
    simp_rw [hpt, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (n := N) (fun j => 2 ^ (N - 1 - j)),
      two_pow_tail_sum N N (Nat.le_refl N), Nat.sub_self, Nat.pow_zero, Nat.mul_comm]
  omega

/-- Every `x` in `YES_1`, `NO_1`, `YES'_1`, `NO'_1` satisfies the `Fact 2.4` base sum invariant. -/
theorem fact2_4_base_sums {N1 : Nat} (hN1 : 0 < N1) :
    (∀ x, (yes1Dist N1 hN1).supp x → additionSum x = 2 ^ N1) ∧
    (∀ x, (no1Dist N1).supp x → additionSum x = 2 ^ N1 - 1) ∧
    (∀ x, (yes1PrimeDist N1).supp x → additionSum x = 2 ^ N1 - 1) ∧
    (∀ x, (no1PrimeDist N1 hN1).supp x → additionSum x = 2 ^ N1 - 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨R, _, bits, _, rfl⟩
    exact additionSum_yes1Mat R bits
  · rintro x ⟨bits, _, rfl⟩
    exact additionSum_no1Mat bits
  · rintro x ⟨bits, _, rfl⟩
    exact additionSum_no1Mat bits
  · rintro x ⟨y, ⟨R, _, bits, _, rfl⟩, rfl⟩
    rw [additionSum_negMat, additionSum_yes1Mat]
    have hge : 1 ≤ 2 ^ N1 := Nat.one_le_two_pow
    omega

/-- Weight of column `j` under `g : WeightedThresh 2 N1` on matrix `z`. -/
def colWeight {N1 : Nat} (g : WeightedThresh 2 N1) (j : Fin N1) (z : Mat 2 N1) : Nat :=
  (if z 0 j then g.weights 0 j else 0) + (if z 1 j then g.weights 1 j else 0)

/-- Maximum possible weight of column `j` (`w_{0, j} + w_{1, j}`). -/
def colMaxWeight {N1 : Nat} (g : WeightedThresh 2 N1) (j : Fin N1) : Nat :=
  g.weights 0 j + g.weights 1 j

private theorem weightedSum_eq_sum_colWeight {N1 : Nat} (g : WeightedThresh 2 N1) (z : Mat 2 N1) :
    g.weightedSum z = ∑ j : Fin N1, colWeight g j z := by
  unfold WeightedThresh.weightedSum colWeight
  refine Finset.sum_congr rfl fun j _ => ?_
  exact sum_fin2 _

private theorem totalWeight_eq_sum_colMaxWeight {N1 : Nat} (g : WeightedThresh 2 N1) :
    g.totalWeight = ∑ j : Fin N1, colMaxWeight g j := by
  unfold WeightedThresh.totalWeight colMaxWeight
  refine Finset.sum_congr rfl fun j _ => ?_
  exact sum_fin2 _

private def flipBitCol {N1 : Nat} (j : Fin N1) (bits : Fin N1 → Bool) : Fin N1 → Bool :=
  fun c => if c = j then !(bits j) else bits c

private theorem flipBitCol_invol {N1 : Nat} (j : Fin N1) (bits : Fin N1 → Bool) :
    flipBitCol j (flipBitCol j bits) = bits := by
  funext c
  dsimp only [flipBitCol]
  by_cases hc : c = j
  · subst hc; simp
  · simp [hc]

private def flipBitSuffix {N1 : Nat} (j : Fin N1) (bits : Fin N1 → Bool) : Fin N1 → Bool :=
  fun c => if j.val < c.val then !(bits c) else bits c

private theorem flipBitSuffix_invol {N1 : Nat} (j : Fin N1) (bits : Fin N1 → Bool) :
    flipBitSuffix j (flipBitSuffix j bits) = bits := by
  funext c
  dsimp only [flipBitSuffix]
  by_cases hc : j.val < c.val <;> simp [hc]

private def flipBitPrefix {N1 : Nat} (j : Fin N1) (bits : Fin N1 → Bool) : Fin N1 → Bool :=
  fun c => if c.val < j.val then !(bits c) else bits c

private theorem flipBitPrefix_invol {N1 : Nat} (j : Fin N1) (bits : Fin N1 → Bool) :
    flipBitPrefix j (flipBitPrefix j bits) = bits := by
  funext c
  dsimp only [flipBitPrefix]
  by_cases hc : c.val < j.val <;> simp [hc]

private theorem no1PrimeMat_eq_neg_yes1Mat {N1 : Nat} (j : Fin N1) (bits : Fin N1 → Bool) :
    no1PrimeMat N1 j bits = negMat (yes1Mat N1 j (flipBitPrefix j bits)) := by
  funext i c
  dsimp only [no1PrimeMat, negMat, yes1Mat, flipBitPrefix]
  by_cases hc1 : c.val < j.val
  · simp only [hc1, ↓reduceIte]
    fin_cases i <;> simp
  · by_cases hc2 : c.val = j.val
    · simp only [hc2, lt_self_iff_false, ↓reduceIte]; rfl
    · simp only [hc1, hc2, ↓reduceIte]; rfl

/-- Strict column-dominance indicator `Y_j(y) = 1` iff `colWeight g j y > ∑_{ℓ > j} colWeight g ℓ y`. -/
def colDomInd {N1 : Nat} (g : WeightedThresh 2 N1) (j : Fin N1) (y : Mat 2 N1) : Bool :=
  decide ((∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val), colWeight g ℓ y) <
    colWeight g j y)

private theorem sum_fin_split_at {N1 : Nat} (j : Fin N1) (f : Fin N1 → Nat) :
    (∑ ℓ : Fin N1, f ℓ) =
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val < j.val), f ℓ) +
      f j +
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val), f ℓ) := by
  have hpart1 : (∑ ℓ : Fin N1, f ℓ) =
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val ≤ j.val), f ℓ) +
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val), f ℓ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin N1 => ℓ.val ≤ j.val)]
    congr 2; ext ℓ; simp
  have hpart2 : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val ≤ j.val), f ℓ) =
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val < j.val), f ℓ) + f j := by
    have hdisj : Disjoint (Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val < j.val)) {j} := by simp
    have hun : Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val ≤ j.val) =
        Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val < j.val) ∪ {j} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hun, Finset.sum_union hdisj, Finset.sum_singleton]
  rw [hpart1, hpart2]

/-- **COS15 Claim 2.2** for `(YES_1, NO_1)`: for every column `j : Fin N1` and every `WeightedThresh 2 N1`,
`Pr_{bits}[F(yes1Mat j bits) = 1 ∧ F(no1Mat bits) = 0] ≤ Pr_{bits}[colDomInd g j (no1Mat bits) = 1]`. -/
theorem claim2_2_col_dominance {N1 : Nat} (g : WeightedThresh 2 N1) (j : Fin N1) :
    (FinDist.unifBits N1).prob (fun bits => g.eval (yes1Mat N1 j bits) && !(g.eval (no1Mat N1 bits))) ≤
      (FinDist.unifBits N1).prob (fun bits => colDomInd g j (no1Mat N1 bits)) := by
  have hpoint : ∀ bits : Fin N1 → Bool,
      (g.eval (yes1Mat N1 j bits) && !(g.eval (no1Mat N1 bits))) = true →
      colDomInd g j (no1Mat N1 (flipBitCol j bits)) = true := by
    intro bits h
    simp only [Bool.and_eq_true, Bool.not_eq_true', WeightedThresh.eval, decide_eq_true_eq,
      decide_eq_false_iff_not, Nat.not_le] at h
    rcases h with ⟨hx, hy⟩
    rw [weightedSum_eq_sum_colWeight] at hx hy
    rw [sum_fin_split_at j] at hx hy
    have hlt_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val < j.val),
        colWeight g ℓ (yes1Mat N1 j bits)) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val < j.val),
          colWeight g ℓ (no1Mat N1 bits) := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hlt : ℓ.val < j.val := (Finset.mem_filter.mp hℓ).2
      dsimp only [colWeight, yes1Mat, no1Mat]
      simp [hlt]
    have hgt_zero : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val),
        colWeight g ℓ (yes1Mat N1 j bits)) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ => ?_
      have hgt : j.val < ℓ.val := (Finset.mem_filter.mp hℓ).2
      have hy0 : yes1Mat N1 j bits 0 ℓ = false := by
        dsimp only [yes1Mat]; simp [show ¬ℓ.val < j.val by omega, show ℓ.val ≠ j.val by omega]
      have hy1 : yes1Mat N1 j bits 1 ℓ = false := by
        dsimp only [yes1Mat]; simp [show ¬ℓ.val < j.val by omega, show ℓ.val ≠ j.val by omega]
      simp [colWeight, hy0, hy1]
    have hj_yes : colWeight g j (yes1Mat N1 j bits) = colMaxWeight g j := by
      have hy0 : yes1Mat N1 j bits 0 j = true := by
        dsimp only [yes1Mat]; simp
      have hy1 : yes1Mat N1 j bits 1 j = true := by
        dsimp only [yes1Mat]; simp
      simp [colWeight, colMaxWeight, hy0, hy1]
    rw [hlt_eq, hgt_zero, hj_yes, Nat.add_zero] at hx
    have hflip_j : colWeight g j (no1Mat N1 (flipBitCol j bits)) =
        colMaxWeight g j - colWeight g j (no1Mat N1 bits) := by
      dsimp only [colWeight, colMaxWeight, no1Mat, flipBitCol]
      by_cases hbj : bits j = true <;> simp [hbj]
    have hflip_gt : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val),
        colWeight g ℓ (no1Mat N1 (flipBitCol j bits))) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val), colWeight g ℓ (no1Mat N1 bits) := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hne : ℓ ≠ j := Fin.ne_of_gt (Finset.mem_filter.mp hℓ).2
      dsimp only [colWeight, no1Mat, flipBitCol]
      simp [hne]
    have hle_j : colWeight g j (no1Mat N1 bits) ≤ colMaxWeight g j := by
      dsimp only [colWeight, colMaxWeight]
      cases no1Mat N1 bits 0 j <;> cases no1Mat N1 bits 1 j <;> simp
    dsimp only [colDomInd]
    rw [decide_eq_true_eq, hflip_gt, hflip_j]
    omega
  calc (FinDist.unifBits N1).prob (fun bits => g.eval (yes1Mat N1 j bits) && !(g.eval (no1Mat N1 bits)))
      ≤ (FinDist.unifBits N1).prob (fun bits => colDomInd g j (no1Mat N1 (flipBitCol j bits))) :=
        (FinDist.unifBits N1).prob_mono (fun bits _ h => hpoint bits h)
    _ = ((FinDist.unifBits N1).map (flipBitCol j)).prob (fun bits => colDomInd g j (no1Mat N1 bits)) := rfl
    _ = (FinDist.unifBits N1).prob (fun bits => colDomInd g j (no1Mat N1 bits)) := by
        unfold FinDist.prob
        exact FinDist.unifBits_map_invol (flipBitCol j) (flipBitCol_invol j) _

/-- **COS15 Claim 2.2** bitwise-flipped counterpart for `(YES'_1, NO'_1)` (`Lemma 2.1(3)`):
for every `j : Fin N1`, `Pr_{bits}[F(no1Mat bits) = 1 ∧ F(no1PrimeMat j bits) = 0] ≤ Pr[colDomInd g j]`. -/
theorem claim2_2_prime_col_dominance {N1 : Nat} (g : WeightedThresh 2 N1) (j : Fin N1) :
    (FinDist.unifBits N1).prob (fun bits => g.eval (no1Mat N1 bits) && !(g.eval (no1PrimeMat N1 j bits))) ≤
      (FinDist.unifBits N1).prob (fun bits => colDomInd g j (no1Mat N1 bits)) := by
  have hpoint : ∀ bits : Fin N1 → Bool,
      (g.eval (no1Mat N1 bits) && !(g.eval (no1PrimeMat N1 j bits))) = true →
      colDomInd g j (no1Mat N1 (flipBitSuffix j bits)) = true := by
    intro bits h
    simp only [Bool.and_eq_true, Bool.not_eq_true', WeightedThresh.eval, decide_eq_true_eq,
      decide_eq_false_iff_not, Nat.not_le] at h
    rcases h with ⟨hx, hy⟩
    rw [weightedSum_eq_sum_colWeight] at hx hy
    rw [sum_fin_split_at j] at hx hy
    have hlt_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val < j.val),
        colWeight g ℓ (no1PrimeMat N1 j bits)) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => ℓ.val < j.val),
          colWeight g ℓ (no1Mat N1 bits) := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hlt : ℓ.val < j.val := (Finset.mem_filter.mp hℓ).2
      dsimp only [colWeight, no1PrimeMat, no1Mat]
      simp [hlt]
    have hj_zero : colWeight g j (no1PrimeMat N1 j bits) = 0 := by
      have hn0 : no1PrimeMat N1 j bits 0 j = false := by
        dsimp only [no1PrimeMat]; simp
      have hn1 : no1PrimeMat N1 j bits 1 j = false := by
        dsimp only [no1PrimeMat]; simp
      simp [colWeight, hn0, hn1]
    have hgt_max : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val),
        colWeight g ℓ (no1PrimeMat N1 j bits)) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val), colMaxWeight g ℓ := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hgt : j.val < ℓ.val := (Finset.mem_filter.mp hℓ).2
      have hn0 : no1PrimeMat N1 j bits 0 ℓ = true := by
        dsimp only [no1PrimeMat]; simp [show ¬ℓ.val < j.val by omega, show ℓ.val ≠ j.val by omega]
      have hn1 : no1PrimeMat N1 j bits 1 ℓ = true := by
        dsimp only [no1PrimeMat]; simp [show ¬ℓ.val < j.val by omega, show ℓ.val ≠ j.val by omega]
      simp [colWeight, colMaxWeight, hn0, hn1]
    rw [hlt_eq, hj_zero, Nat.add_zero, hgt_max] at hy
    have hflip_j : colWeight g j (no1Mat N1 (flipBitSuffix j bits)) =
        colWeight g j (no1Mat N1 bits) := by
      dsimp only [colWeight, no1Mat, flipBitSuffix]
      simp
    have hflip_gt : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val),
        colWeight g ℓ (no1Mat N1 (flipBitSuffix j bits))) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val),
          (colMaxWeight g ℓ - colWeight g ℓ (no1Mat N1 bits)) := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hgt : j.val < ℓ.val := (Finset.mem_filter.mp hℓ).2
      dsimp only [colWeight, colMaxWeight, no1Mat, flipBitSuffix]
      by_cases hbl : bits ℓ = true <;> simp [hgt, hbl]
    have hle_pt : ∀ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val),
        colWeight g ℓ (no1Mat N1 bits) ≤ colMaxWeight g ℓ := fun ℓ _ => by
      dsimp only [colWeight, colMaxWeight]
      cases no1Mat N1 bits 0 ℓ <;> cases no1Mat N1 bits 1 ℓ <;> simp
    have hsub_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val),
        (colMaxWeight g ℓ - colWeight g ℓ (no1Mat N1 bits))) +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val), colWeight g ℓ (no1Mat N1 bits)) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => j.val < ℓ.val), colMaxWeight g ℓ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ => Nat.sub_add_cancel (hle_pt ℓ hℓ)
    dsimp only [colDomInd]
    rw [decide_eq_true_eq, hflip_j, hflip_gt]
    omega
  calc (FinDist.unifBits N1).prob (fun bits => g.eval (no1Mat N1 bits) && !(g.eval (no1PrimeMat N1 j bits)))
      ≤ (FinDist.unifBits N1).prob (fun bits => colDomInd g j (no1Mat N1 (flipBitSuffix j bits))) :=
        (FinDist.unifBits N1).prob_mono (fun bits _ h => hpoint bits h)
    _ = ((FinDist.unifBits N1).map (flipBitSuffix j)).prob (fun bits => colDomInd g j (no1Mat N1 bits)) := rfl
    _ = (FinDist.unifBits N1).prob (fun bits => colDomInd g j (no1Mat N1 bits)) := by
        unfold FinDist.prob
        exact FinDist.unifBits_map_invol (flipBitSuffix j) (flipBitSuffix_invol j) _

/-- Weight-doubling lemma: if a nonempty subset `S ⊆ Fin N1` satisfies
`w r > ∑_{ℓ > r} w ℓ` for every `r ∈ S`, then `2 ^ (S.card - 1) ≤ ∑_{ℓ} w ℓ`. -/
theorem weight_doubling_bound {N1 : Nat} (w : Fin N1 → Nat) (S : Finset (Fin N1))
    (hS : S.Nonempty)
    (hdom : ∀ r ∈ S, (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => r.val < ℓ.val), w ℓ) < w r) :
    2 ^ (S.card - 1) ≤ ∑ ℓ : Fin N1, w ℓ := by
  have htail : ∀ k (hk : k ≤ N1),
      let Sk := S.filter fun r : Fin N1 => N1 - k ≤ r.val
      Sk.Nonempty →
      2 ^ (Sk.card - 1) ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => N1 - k ≤ ℓ.val), w ℓ := by
    intro k
    induction k with
    | zero =>
        intro _ Sk hSk
        obtain ⟨r, hr⟩ := hSk
        have hr_lt := (Finset.mem_filter.mp hr).2
        omega
    | succ k ih =>
        intro hk Sk hSk
        have hk_le : k ≤ N1 := by omega
        set m := N1 - (k + 1)
        have hm_lt : m < N1 := by omega
        let fm : Fin N1 := ⟨m, hm_lt⟩
        let Sprev := S.filter fun r : Fin N1 => N1 - k ≤ r.val
        have hSk_eq : Sk = if fm ∈ S then insert fm Sprev else Sprev := by
          ext r
          by_cases hfm : fm ∈ S
          · simp only [hfm, ↓reduceIte, Finset.mem_insert, Sk, Sprev, Finset.mem_filter, Fin.ext_iff]
            constructor
            · rintro ⟨hrS, hrm⟩
              by_cases hreq : r.val = fm.val
              · exact Or.inl hreq
              · exact Or.inr ⟨hrS, by dsimp only [fm] at hreq; omega⟩
            · intro hmem
              rcases hmem with hreq | ⟨hrS, hrk⟩
              · have hr_eq : r = fm := Fin.ext hreq
                rw [hr_eq]
                exact ⟨hfm, le_rfl⟩
              · exact ⟨hrS, by omega⟩
          · simp only [hfm, ↓reduceIte, Sk, Sprev, Finset.mem_filter]
            constructor
            · rintro ⟨hrS, hrm⟩
              refine ⟨hrS, ?_⟩
              by_contra hlt
              have hm_val : fm.val = m := rfl
              have hreq : r = fm := Fin.ext (by rw [hm_val]; omega)
              exact hfm (hreq ▸ hrS)
            · rintro ⟨hrS, hrk⟩
              exact ⟨hrS, by omega⟩
        have hsum_split : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => m ≤ ℓ.val), w ℓ) =
            w fm + ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => N1 - k ≤ ℓ.val), w ℓ := by
          have hun : Finset.univ.filter (fun ℓ : Fin N1 => m ≤ ℓ.val) =
              insert fm (Finset.univ.filter (fun ℓ : Fin N1 => N1 - k ≤ ℓ.val)) := by
            ext ℓ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, fm, Fin.ext_iff]
            omega
          have hnot : fm ∉ Finset.univ.filter (fun ℓ : Fin N1 => N1 - k ≤ ℓ.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, fm]
            omega
          rw [hun, Finset.sum_insert hnot]
        by_cases hfm : fm ∈ S
        · have hnotS : fm ∉ Sprev := by
            simp only [Sprev, Finset.mem_filter, fm]; omega
          have hdom_fm : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => N1 - k ≤ ℓ.val), w ℓ) < w fm := by
            have h := hdom fm hfm
            have hflt : (Finset.univ.filter fun ℓ : Fin N1 => fm.val < ℓ.val) =
                Finset.univ.filter (fun ℓ : Fin N1 => N1 - k ≤ ℓ.val) := by
              ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fm]; omega
            rwa [hflt] at h
          rw [hSk_eq]
          simp only [hfm, ↓reduceIte]
          rw [Finset.card_insert_of_notMem hnotS, hsum_split]
          by_cases hSp : Sprev.Nonempty
          · have ih' := ih hk_le hSp
            have hcard : 1 ≤ Sprev.card := Finset.card_pos.mpr hSp
            calc 2 ^ (Sprev.card + 1 - 1)
                = 2 * 2 ^ (Sprev.card - 1) := by
                  conv_lhs =>
                    rw [Nat.add_sub_cancel, show Sprev.card = (Sprev.card - 1) + 1 by omega,
                      Nat.pow_succ, Nat.mul_comm]
              _ ≤ 2 * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => N1 - k ≤ ℓ.val), w ℓ :=
                  Nat.mul_le_mul_left 2 ih'
              _ ≤ w fm + ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => N1 - k ≤ ℓ.val), w ℓ := by omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hSp, Finset.card_empty]
            simp only [Nat.zero_add, Nat.sub_self, Nat.pow_zero]
            omega
        · rw [hSk_eq] at hSk ⊢
          simp only [hfm, ↓reduceIte] at hSk ⊢
          have ih' := ih hk_le hSk
          rw [hsum_split]
          exact le_trans ih' (Nat.le_add_left _ _)
  have hfull := htail N1 (Nat.le_refl N1)
  have hfiltS : S.filter (fun r : Fin N1 => N1 - N1 ≤ r.val) = S := by
    ext r; simp
  have hfiltU : Finset.univ.filter (fun ℓ : Fin N1 => N1 - N1 ≤ ℓ.val) = Finset.univ := by
    ext ℓ; simp
  rw [hfiltS, hfiltU] at hfull
  exact hfull hS

private theorem weightedThresh_lemma2_1_core {n N1 : Nat} {ε : ℚ} (hn : 1 ≤ n) (hN1 : 0 < N1)
    (hε : (n : ℚ) ≤ (N1 : ℚ) * ε) (g : WeightedThresh 2 N1) (hw : g.totalWeight ≤ 2 ^ (n - 1)) :
    (FinDist.unifFin N1 hN1).expect
      (fun j => (FinDist.unifBits N1).prob (fun bits => colDomInd g j (no1Mat N1 bits))) ≤ ε := by
  have hN1_pos : (0 : ℚ) < (N1 : ℚ) := Nat.cast_pos.mpr hN1
  set q : ℚ := (FinDist.unifFin N1 hN1).expect
    (fun j => (FinDist.unifBits N1).prob (fun bits => colDomInd g j (no1Mat N1 bits)))
  have hsum_q : (N1 : ℚ) * q =
      (FinDist.unifBits N1).expect (fun bits =>
        ((Finset.univ.filter fun j : Fin N1 => colDomInd g j (no1Mat N1 bits) = true).card : ℚ)) := by
    have hmul : (N1 : ℚ) * q =
        ∑ j : Fin N1, (FinDist.unifBits N1).prob (fun bits => colDomInd g j (no1Mat N1 bits)) := by
      dsimp only [q, FinDist.unifFin]
      have hne : (N1 : ℚ) ≠ 0 := ne_of_gt hN1_pos
      exact mul_div_cancel₀ _ hne
    rw [hmul]
    unfold FinDist.prob
    rw [← (FinDist.unifBits N1).expect_finset_sum]
    refine (FinDist.unifBits N1).expect_congr fun bits _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hcd : colDomInd g j (no1Mat N1 bits) <;> simp [hcd]
  obtain ⟨bits, _, hcard⟩ := (FinDist.unifBits N1).exists_ge_of_expect_ge
    (fun bits => (Finset.univ.filter fun j : Fin N1 => colDomInd g j (no1Mat N1 bits) = true).card)
    hsum_q.le
  set S : Finset (Fin N1) := Finset.univ.filter fun j : Fin N1 => colDomInd g j (no1Mat N1 bits) = true
  have hScard_le : S.card ≤ n := by
    by_cases hSne : S.Nonempty
    · have hdom : ∀ r ∈ S, (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N1 => r.val < ℓ.val),
          colWeight g ℓ (no1Mat N1 bits)) < colWeight g r (no1Mat N1 bits) := by
        intro r hr
        have hcol := (Finset.mem_filter.mp hr).2
        simpa [colDomInd] using hcol
      have h2 := weight_doubling_bound (fun ℓ => colWeight g ℓ (no1Mat N1 bits)) S hSne hdom
      have hle_tot : (∑ ℓ : Fin N1, colWeight g ℓ (no1Mat N1 bits)) ≤ g.totalWeight := by
        rw [totalWeight_eq_sum_colMaxWeight]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        dsimp only [colWeight, colMaxWeight]
        cases no1Mat N1 bits 0 ℓ <;> cases no1Mat N1 bits 1 ℓ <;> simp
      have hpow_le : 2 ^ (S.card - 1) ≤ 2 ^ (n - 1) := le_trans h2 (le_trans hle_tot hw)
      have hexp_le : S.card - 1 ≤ n - 1 :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
      exact Nat.zero_le n
  have hnq : (N1 : ℚ) * q ≤ (n : ℚ) := le_trans hcard (by exact_mod_cast hScard_le)
  have hq_mul : q * (N1 : ℚ) ≤ ε * (N1 : ℚ) := by
    rw [mul_comm q (N1 : ℚ), mul_comm ε (N1 : ℚ)]
    exact le_trans hnq hε
  exact le_of_mul_le_mul_right hq_mul hN1_pos

/-- **COS15 Lemma 2.1 (`(2)` — `(YES_1, NO_1)`):**
For `1 ≤ n`, `0 < N1`, `(n : ℚ) ≤ N1 * ε`, and any well-formed depth-`≤ 1` `MonMajCircuit` `F` on
`2 * N1` inputs of size `≤ 2 ^ (n - 1)`, `Pr_{YES_1}[F = 1] + Pr_{NO_1}[F = 0] ≤ 1 + ε`. -/
theorem lemma2_1_pair1 {n N1 : Nat} {ε : ℚ} (hn : 1 ≤ n) (hN1 : 0 < N1)
    (hε : (n : ℚ) ≤ (N1 : ℚ) * ε) (F : MonMajCircuit)
    (hF_wf : F.WellFormed) (hF_vc : F.varCount = 2 * N1) (hF_dep : F.depth ≤ 1)
    (hF_sz : F.size ≤ 2 ^ (n - 1)) :
    (yes1Dist N1 hN1).prob (fun x => F.eval (encodeMat x)) +
      (no1Dist N1).prob (fun y => !(F.eval (encodeMat y))) ≤ 1 + ε := by
  have hε0 : 0 ≤ ε := by
    have h1 : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    have h2 : (0 : ℚ) < (N1 : ℚ) := Nat.cast_pos.mpr hN1
    nlinarith
  rcases depthLe1_to_const_or_weightedThresh F hF_wf hF_vc hF_dep with ⟨b, hb⟩ | ⟨g, hgw, hge⟩
  · have h1 : (yes1Dist N1 hN1).prob (fun x => F.eval (encodeMat x)) = if b then 1 else 0 := by
      rw [(yes1Dist N1 hN1).prob_congr (fun x _ => hb x)]
      unfold FinDist.prob
      exact (yes1Dist N1 hN1).expect_const _
    have h2 : (no1Dist N1).prob (fun y => !(F.eval (encodeMat y))) = if b then 0 else 1 := by
      rw [(no1Dist N1).prob_congr (fun y _ => by rw [hb y])]
      unfold FinDist.prob
      cases b <;> exact (no1Dist N1).expect_const _
    rw [h1, h2]
    cases b <;> simp <;> linarith
  · have hgw' : g.totalWeight ≤ 2 ^ (n - 1) :=
      le_trans hgw (max_le hF_sz Nat.one_le_two_pow)
    have hyes : (yes1Dist N1 hN1).prob (fun x => F.eval (encodeMat x)) =
        (FinDist.unifFin N1 hN1).expect (fun R =>
          (FinDist.unifBits N1).prob (fun bits => g.eval (yes1Mat N1 R bits))) := by
      unfold FinDist.prob yes1Dist FinDist.bind
      refine (FinDist.unifFin N1 hN1).expect_congr fun R _ => ?_
      simp only [FinDist.expect_map]
      exact (FinDist.unifBits N1).expect_congr fun bits _ => by simp [hge]
    have hno : (no1Dist N1).prob (fun y => !(F.eval (encodeMat y))) =
        (FinDist.unifFin N1 hN1).expect (fun _ =>
          (FinDist.unifBits N1).prob (fun bits => !(g.eval (no1Mat N1 bits)))) := by
      rw [(FinDist.unifFin N1 hN1).expect_const _]
      unfold FinDist.prob no1Dist
      simp only [FinDist.expect_map]
      exact (FinDist.unifBits N1).expect_congr fun bits _ => by simp [hge]
    rw [hyes, hno, ← (FinDist.unifFin N1 hN1).expect_add]
    have hstep : (FinDist.unifFin N1 hN1).expect (fun R =>
        (FinDist.unifBits N1).prob (fun bits => g.eval (yes1Mat N1 R bits)) +
        (FinDist.unifBits N1).prob (fun bits => !(g.eval (no1Mat N1 bits)))) ≤
        (FinDist.unifFin N1 hN1).expect (fun R =>
          1 + (FinDist.unifBits N1).prob (fun bits => colDomInd g R (no1Mat N1 bits))) := by
      refine (FinDist.unifFin N1 hN1).expect_mono fun R _ => ?_
      exact le_trans ((FinDist.unifBits N1).prob_add_le_one_add_and _ _)
        (add_le_add (le_refl 1) (claim2_2_col_dominance g R))
    refine le_trans hstep ?_
    rw [(FinDist.unifFin N1 hN1).expect_add, (FinDist.unifFin N1 hN1).expect_const]
    exact add_le_add (le_refl 1) (weightedThresh_lemma2_1_core hn hN1 hε g hgw')

/-- **COS15 Lemma 2.1 (`(3)` — `(YES'_1, NO'_1)`):**
Explicit bitwise-flipped counterpart of `lemma2_1_pair1` for `(YES'_1, NO'_1)`. -/
theorem lemma2_1_pair2 {n N1 : Nat} {ε : ℚ} (hn : 1 ≤ n) (hN1 : 0 < N1)
    (hε : (n : ℚ) ≤ (N1 : ℚ) * ε) (F : MonMajCircuit)
    (hF_wf : F.WellFormed) (hF_vc : F.varCount = 2 * N1) (hF_dep : F.depth ≤ 1)
    (hF_sz : F.size ≤ 2 ^ (n - 1)) :
    (yes1PrimeDist N1).prob (fun x => F.eval (encodeMat x)) +
      (no1PrimeDist N1 hN1).prob (fun y => !(F.eval (encodeMat y))) ≤ 1 + ε := by
  have hε0 : 0 ≤ ε := by
    have h1 : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    have h2 : (0 : ℚ) < (N1 : ℚ) := Nat.cast_pos.mpr hN1
    nlinarith
  rcases depthLe1_to_const_or_weightedThresh F hF_wf hF_vc hF_dep with ⟨b, hb⟩ | ⟨g, hgw, hge⟩
  · have h1 : (yes1PrimeDist N1).prob (fun x => F.eval (encodeMat x)) = if b then 1 else 0 := by
      rw [(yes1PrimeDist N1).prob_congr (fun x _ => hb x)]
      unfold FinDist.prob
      exact (yes1PrimeDist N1).expect_const _
    have h2 : (no1PrimeDist N1 hN1).prob (fun y => !(F.eval (encodeMat y))) = if b then 0 else 1 := by
      rw [(no1PrimeDist N1 hN1).prob_congr (fun y _ => by rw [hb y])]
      unfold FinDist.prob
      cases b <;> exact (no1PrimeDist N1 hN1).expect_const _
    rw [h1, h2]
    cases b <;> simp <;> linarith
  · have hgw' : g.totalWeight ≤ 2 ^ (n - 1) :=
      le_trans hgw (max_le hF_sz Nat.one_le_two_pow)
    have hyes : (yes1PrimeDist N1).prob (fun x => F.eval (encodeMat x)) =
        (FinDist.unifFin N1 hN1).expect (fun _ =>
          (FinDist.unifBits N1).prob (fun bits => g.eval (no1Mat N1 bits))) := by
      rw [(FinDist.unifFin N1 hN1).expect_const _]
      unfold FinDist.prob yes1PrimeDist no1Dist
      simp only [FinDist.expect_map]
      exact (FinDist.unifBits N1).expect_congr fun bits _ => by simp [hge]
    have hno : (no1PrimeDist N1 hN1).prob (fun y => !(F.eval (encodeMat y))) =
        (FinDist.unifFin N1 hN1).expect (fun R =>
          (FinDist.unifBits N1).prob (fun bits => !(g.eval (no1PrimeMat N1 R bits)))) := by
      unfold FinDist.prob no1PrimeDist yes1Dist FinDist.bind
      simp only [FinDist.expect_map]
      refine (FinDist.unifFin N1 hN1).expect_congr fun R _ => ?_
      have heq_fn : (fun bits : Fin N1 → Bool =>
          if !(F.eval (encodeMat (negMat (yes1Mat N1 R bits)))) then (1 : ℚ) else 0) =
          (fun bits : Fin N1 → Bool =>
            if !(g.eval (negMat (yes1Mat N1 R bits))) then (1 : ℚ) else 0) := by
        funext bits; simp [hge]
      rw [heq_fn]
      have hinv := FinDist.unifBits_map_invol (flipBitPrefix R) (flipBitPrefix_invol R)
        (fun bits => if !(g.eval (negMat (yes1Mat N1 R bits))) then (1 : ℚ) else 0)
      rw [← hinv]
      simp only [FinDist.expect_map]
      exact (FinDist.unifBits N1).expect_congr fun bits _ => by
        simp [no1PrimeMat_eq_neg_yes1Mat R bits]
    rw [hyes, hno, ← (FinDist.unifFin N1 hN1).expect_add]
    have hstep : (FinDist.unifFin N1 hN1).expect (fun R =>
        (FinDist.unifBits N1).prob (fun bits => g.eval (no1Mat N1 bits)) +
        (FinDist.unifBits N1).prob (fun bits => !(g.eval (no1PrimeMat N1 R bits)))) ≤
        (FinDist.unifFin N1 hN1).expect (fun R =>
          1 + (FinDist.unifBits N1).prob (fun bits => colDomInd g R (no1Mat N1 bits))) := by
      refine (FinDist.unifFin N1 hN1).expect_mono fun R _ => ?_
      exact le_trans ((FinDist.unifBits N1).prob_add_le_one_add_and _ _)
        (add_le_add (le_refl 1) (claim2_2_prime_col_dominance g R))
    refine le_trans hstep ?_
    rw [(FinDist.unifFin N1 hN1).expect_add, (FinDist.unifFin N1 hN1).expect_const]
    exact add_le_add (le_refl 1) (weightedThresh_lemma2_1_core hn hN1 hε g hgw')

end PNP.COS15MonotoneMajorityCore
