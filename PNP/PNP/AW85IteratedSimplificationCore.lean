/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AW85KWiseRestrictionCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derandomized `k`-Wise DNF Simplification and Iterated `AC⁰` Collapse (Ajtai–Wigderson 1985)

This module formalizes the core combinatorial engine of Miklós Ajtai & Avi Wigderson,
*Deterministic simulation of probabilistic constant depth circuits*, *26th IEEE FOCS*,
pp. 11–19, 1985 (`doi:10.1109/sfcs.1985.19`):

## Core Contents

1. **Unbounded Fan-In `AC⁰` DAGs, `SignedDNF`, and Decision-Tree-of-DNF Stages (`Section 1`):**
   - Literals `AWLit n`, terms `AWTerm n`, DNFs `AWDNF n`, signed DNFs `SignedDNF n` (unifying
     DNF and CNF via De Morgan negation), decision trees of signed DNFs `DTDNF n`, unbounded
     fan-in `AC⁰` DAG circuits `AWAC0 n`, and staged circuits `AWStageCirc n`.
   - Exact conversion between depth-`D` decision trees (`AWDT n`) and width-`D` DNFs/CNFs
     (`dtToDNF`, `dtToCNF`), and zero-error layer merging (`mergeZeroWidthStage`).
2. **Single-Round `k`-Wise DNF Simplification Lemma (`Section 2`, `aw85_kwise_dnf_simplify`):**
   - Greedy maximal pairwise-disjoint term decomposition (`maxDisjointTerms`) and hitting-set
     variables (`hittingVars`).
   - **Case A (`|M| ≥ r`):** Exact independence of `r` disjoint consistent width-`≤ w` terms under
     any `(r * w)`-wise `R_{1/B}` restriction gives survival failure probability at most
     `(1 - ((B - 1) / (2 * B)) ^ w) ^ r`.
   - **Case B (`|M| < r`):** `t`-wise union bound over `Finset.powersetCard t H` gives probability
     at most `((r * w) / B) ^ t` that `≥ t` variables of the hitting set `H` stay live; when
     `< t` stay live, querying them reduces every leaf DNF from width `≤ w` to width `≤ w - 1`.
3. **Stage Lifting and Zero-Error Depth Reduction (`Section 3`):**
   - Lifts `aw85_kwise_dnf_simplify` to `DTDNF n` (`aw85_kwise_dtdnf_simplify`) and `AWStageCirc n`
     (`aw85_kwise_stage_simplify`) with exact union bound `S * 2 ^ D * ε_dnf`, followed by
     `mergeZeroWidthStage` reducing circuit depth by `1` at zero gate increase and zero error.
4. **Computable Iterated Block-Hybrid PRG (`Section 4`, `iterPRG`, `aw85PRG`):**
   - Recursive computable generator `iterPRG` composing `k`-wise `GF(2^r)` block hashes with
     independent sub-generators, proved `k`-wise uniform (`iterPRGDist_isKWiseUniform`) and
     proved to fool staged `AC⁰` circuits via `awBlockPRG_hybrid_step`.
5. **Sublinear `n^{1/m}`-Seed `AC⁰` PRG Theorem (`Section 5`, `aw85_iterated_ac0_prg`):**
   - Explicit computable stage schedule `aw85Schedule d c m n` achieving `(aw85SeedLen d c m n)^m ≤ n`
     and additive fooling error `≤ 1 / n^c` against every well-formed depth-`d`, size-`n^c`
     `AWAC0 n` circuit for all `n ≥ N₀`.
-/

set_option autoImplicit false

namespace PNP.AW85IteratedSimplificationCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.AW85KWiseRestrictionCore

/-! ## Section 1: `DTDNF`, `AWAC0` Circuits, and Staged DAGs -/

section CircuitsAndDNF

/-- Decision tree whose leaves are `SignedDNF n` formulas (`(D, w)`-DT-DNF). -/
inductive DTDNF (n : Nat) : Type
  | leaf (s : SignedDNF n) : DTDNF n
  | branch (v : Fin n) (lo hi : DTDNF n) : DTDNF n
  deriving DecidableEq

/-- Evaluate a `DTDNF n` on assignment `x : Fin n → Bool`. -/
def DTDNF.eval {n : Nat} : DTDNF n → (Fin n → Bool) → Bool
  | .leaf s, x => s.eval x
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

/-- Decision-tree depth of a `DTDNF n`. -/
def DTDNF.depth {n : Nat} : DTDNF n → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Number of leaves of a `DTDNF n`. -/
def DTDNF.leafCount {n : Nat} : DTDNF n → Nat
  | .leaf _ => 1
  | .branch _ lo hi => lo.leafCount + hi.leafCount

/-- `T.leafCount ≤ 2 ^ T.depth`. -/
theorem DTDNF.leafCount_le_two_pow_depth {n : Nat} :
    ∀ T : DTDNF n, T.leafCount ≤ 2 ^ T.depth
  | .leaf _ => by simp [DTDNF.leafCount, DTDNF.depth]
  | .branch _ lo hi => by
      simp only [DTDNF.leafCount, DTDNF.depth]
      have h1 : lo.leafCount ≤ 2 ^ max lo.depth hi.depth :=
        le_trans (DTDNF.leafCount_le_two_pow_depth lo) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have h2 : hi.leafCount ≤ 2 ^ max lo.depth hi.depth :=
        le_trans (DTDNF.leafCount_le_two_pow_depth hi) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have hpow : 2 ^ (1 + max lo.depth hi.depth) = 2 ^ max lo.depth hi.depth * 2 := by
        rw [Nat.add_comm, pow_succ]
      omega

/-- Maximum underlying DNF width across all leaves of a `DTDNF n`. -/
def DTDNF.maxLeafWidth {n : Nat} : DTDNF n → Nat
  | .leaf s => s.dnf.width
  | .branch _ lo hi => max lo.maxLeafWidth hi.maxLeafWidth

/-- Convert a width-`0` `DTDNF n` into a pure `AWDT n` of identical depth. -/
def DTDNF.toAWDT {n : Nat} : DTDNF n → AWDT n
  | .leaf s => .leaf (xor s.negated (!s.dnf.isEmpty))
  | .branch v lo hi => .branch v lo.toAWDT hi.toAWDT

/-- `T.toAWDT.depth = T.depth`. -/
theorem DTDNF.depth_toAWDT {n : Nat} : ∀ T : DTDNF n, T.toAWDT.depth = T.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by simp [DTDNF.toAWDT, AWDT.depth, DTDNF.depth, depth_toAWDT lo, depth_toAWDT hi]

/-- Whenever `T.maxLeafWidth = 0`, `T.toAWDT` evaluates identically to `T`. -/
theorem DTDNF.eval_toAWDT {n : Nat} :
    ∀ (T : DTDNF n), T.maxLeafWidth = 0 → ∀ x : Fin n → Bool, T.toAWDT.eval x = T.eval x
  | .leaf s, hw, x => by
      simp only [DTDNF.toAWDT, AWDT.eval, DTDNF.eval, SignedDNF.eval]
      rw [eval_dnf_width_zero hw x]
  | .branch v lo hi, hw, x => by
      simp only [DTDNF.maxLeafWidth] at hw
      have hlo : lo.maxLeafWidth = 0 := by omega
      have hhi : hi.maxLeafWidth = 0 := by omega
      simp only [DTDNF.toAWDT, AWDT.eval, DTDNF.eval]
      cases x v <;> simp [DTDNF.eval_toAWDT lo hlo x, DTDNF.eval_toAWDT hi hhi x]

/-- Convert a pure decision tree `T : AWDT n` into an equivalent DNF of width `≤ T.depth`. -/
def dtToDNF {n : Nat} : AWDT n → AWDNF n
  | .leaf false => []
  | .leaf true => [[]]
  | .branch v lo hi =>
      (dtToDNF lo).map (fun t => ⟨v, false⟩ :: t) ++ (dtToDNF hi).map (fun t => ⟨v, true⟩ :: t)

/-- `dtToDNF T` evaluates identically to `T`. -/
theorem eval_dtToDNF {n : Nat} :
    ∀ (T : AWDT n) (x : Fin n → Bool), (dtToDNF T).eval x = T.eval x
  | .leaf false, _ => rfl
  | .leaf true, _ => rfl
  | .branch v lo hi, x => by
      simp only [dtToDNF, AWDNF.eval, List.any_append, List.any_map, AWDT.eval]
      have hlo : (dtToDNF lo).any (fun t => AWTerm.eval x (⟨v, false⟩ :: t)) =
          (!(x v) && (dtToDNF lo).eval x) := by
        induction dtToDNF lo with
        | nil => simp [AWDNF.eval]
        | cons t ts ih =>
            have hstep : AWTerm.eval x (⟨v, false⟩ :: t) = (!(x v) && AWTerm.eval x t) := by
              simp only [AWTerm.eval, List.all_cons, AWLit.eval]
              cases x v <;> rfl
            rw [List.any_cons, hstep, ih]
            simp only [AWDNF.eval, List.any_cons]
            cases x v <;> simp
      have hhi : (dtToDNF hi).any (fun t => AWTerm.eval x (⟨v, true⟩ :: t)) =
          (x v && (dtToDNF hi).eval x) := by
        induction dtToDNF hi with
        | nil => simp [AWDNF.eval]
        | cons t ts ih =>
            have hstep : AWTerm.eval x (⟨v, true⟩ :: t) = (x v && AWTerm.eval x t) := by
              simp only [AWTerm.eval, List.all_cons, AWLit.eval]
              cases x v <;> rfl
            rw [List.any_cons, hstep, ih]
            simp only [AWDNF.eval, List.any_cons]
            cases x v <;> simp
      change ((dtToDNF lo).any (fun t => AWTerm.eval x (⟨v, false⟩ :: t)) ||
        (dtToDNF hi).any (fun t => AWTerm.eval x (⟨v, true⟩ :: t))) = _
      rw [hlo, hhi, eval_dtToDNF lo x, eval_dtToDNF hi x]
      cases x v <;> simp

/-- `dtToDNF T` has width at most `T.depth`. -/
theorem width_dtToDNF_le {n : Nat} :
    ∀ T : AWDT n, (dtToDNF T).width ≤ T.depth
  | .leaf false => by simp [dtToDNF, AWDNF.width, AWDT.depth]
  | .leaf true => by simp [dtToDNF, AWDNF.width, AWDT.depth]
  | .branch v lo hi => by
      rw [AWDNF.width_le_iff]
      intro t ht
      simp only [dtToDNF, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have h1 := le_trans (AWDNF.length_le_width (dtToDNF lo) ht') (width_dtToDNF_le lo)
        simp only [List.length_cons, AWDT.depth]
        omega
      · have h1 := le_trans (AWDNF.length_le_width (dtToDNF hi) ht') (width_dtToDNF_le hi)
        simp only [List.length_cons, AWDT.depth]
        omega

/-- Unbounded fan-in `AC⁰` gate over `Fin n`. -/
inductive AWGate (n : Nat) : Type
  | const (b : Bool) : AWGate n
  | lit (l : AWLit n) : AWGate n
  | or (ins : List Nat) : AWGate n
  | and (ins : List Nat) : AWGate n
  deriving DecidableEq

/-- Unbounded fan-in `AC⁰` DAG circuit over `n` Boolean inputs. -/
structure AWAC0 (n : Nat) where
  -- Topologically ordered gate list.
  gates : List (AWGate n)
  -- Index of the output gate.
  output : Nat
  deriving DecidableEq

/-- Number of gates of an `AWAC0 n` circuit. -/
def AWAC0.size {n : Nat} (C : AWAC0 n) : Nat :=
  C.gates.length

/-- Evaluate a single `AWGate n` given input `x` and prior gate values `prev`. -/
def AWGate.eval {n : Nat} (x : Fin n → Bool) (prev : List Bool) : AWGate n → Bool
  | .const b => b
  | .lit l => l.eval x
  | .or ins => ins.any (fun i => prev.getD i false)
  | .and ins => ins.all (fun i => prev.getD i false)

/-- Sequentially evaluate a list of `AWGate n`s. -/
def evalAWGates {n : Nat} (x : Fin n → Bool) (gs : List (AWGate n)) (prev : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Evaluate an `AWAC0 n` circuit on assignment `x : Fin n → Bool`. -/
def AWAC0.eval {n : Nat} (C : AWAC0 n) (x : Fin n → Bool) : Bool :=
  (evalAWGates x C.gates []).getD C.output false

/-- Acyclicity check for a gate at position `pos`. -/
def AWGate.valid {n : Nat} (pos : Nat) : AWGate n → Bool
  | .const _ | .lit _ => true
  | .or ins | .and ins => ins.all (fun i => decide (i < pos))

/-- Well-formedness of an `AWAC0 n` circuit: valid output wire and strictly topological references. -/
def AWAC0.WellFormed {n : Nat} (C : AWAC0 n) : Prop :=
  C.output < C.gates.length ∧
    ∀ i : Fin C.gates.length, (C.gates[i.1]).valid i.1 = true

/-- Depth of a single `AWGate n` given prior gate depths `ds`. -/
def awGateDepth {n : Nat} (ds : List Nat) : AWGate n → Nat
  | .const _ | .lit _ => 0
  | .or ins | .and ins => 1 + ins.foldr (fun i acc => max (ds.getD i 0) acc) 0

/-- Compute the topological depth list for `gs : List (AWGate n)`. -/
def awGateDepths {n : Nat} (gs : List (AWGate n)) : List Nat :=
  gs.foldl (fun ds g => ds ++ [awGateDepth ds g]) []

/-- Overall depth of an `AWAC0 n` circuit (maximum gate depth). -/
def AWAC0.depth {n : Nat} (C : AWAC0 n) : Nat :=
  (awGateDepths C.gates).foldr max 0

/-- Gate of a staged `AC⁰` DAG whose bottom layer consists of `DTDNF n` formulas. -/
inductive AWStageGate (n : Nat) : Type
  | leaf (t : DTDNF n) : AWStageGate n
  | or (ins : List Nat) : AWStageGate n
  | and (ins : List Nat) : AWStageGate n
  deriving DecidableEq

/-- Staged unbounded fan-in `AC⁰` DAG circuit over `n` Boolean variables. -/
structure AWStageCirc (n : Nat) where
  -- Topologically ordered list of staged gates.
  gates : List (AWStageGate n)
  -- Index of the output gate.
  output : Nat
  deriving DecidableEq

/-- Evaluate a single `AWStageGate n` given input `x` and prior gate values `prev`. -/
def AWStageGate.eval {n : Nat} (x : Fin n → Bool) (prev : List Bool) : AWStageGate n → Bool
  | .leaf t => t.eval x
  | .or ins => ins.any (fun i => prev.getD i false)
  | .and ins => ins.all (fun i => prev.getD i false)

/-- Sequentially evaluate a list of `AWStageGate n`s. -/
def evalAWStageGates {n : Nat} (x : Fin n → Bool) (gs : List (AWStageGate n))
    (prev : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Evaluate an `AWStageCirc n` on assignment `x : Fin n → Bool`. -/
def AWStageCirc.eval {n : Nat} (C : AWStageCirc n) (x : Fin n → Bool) : Bool :=
  (evalAWStageGates x C.gates []).getD C.output false

/-- Acyclicity check for an `AWStageGate n` at position `pos`. -/
def AWStageGate.valid {n : Nat} (pos : Nat) : AWStageGate n → Bool
  | .leaf _ => true
  | .or ins | .and ins => ins.all (fun i => decide (i < pos))

/-- Well-formedness of an `AWStageCirc n`. -/
def AWStageCirc.WellFormed {n : Nat} (C : AWStageCirc n) : Prop :=
  C.output < C.gates.length ∧
    ∀ i : Fin C.gates.length, (C.gates[i.1]).valid i.1 = true

/-- Depth of an `AWStageGate n` given prior depths `ds`. -/
def awStageGateDepth {n : Nat} (ds : List Nat) : AWStageGate n → Nat
  | .leaf _ => 0
  | .or ins | .and ins => 1 + ins.foldr (fun i acc => max (ds.getD i 0) acc) 0

/-- Topological depth list for `AWStageGate n`s. -/
def awStageDepths {n : Nat} (gs : List (AWStageGate n)) : List Nat :=
  gs.foldl (fun ds g => ds ++ [awStageGateDepth ds g]) []

/-- Remaining `OR`/`AND` stage depth of an `AWStageCirc n`. -/
def AWStageCirc.stageDepth {n : Nat} (C : AWStageCirc n) : Nat :=
  (awStageDepths C.gates).foldr max 0

/-- Decision-tree depth of a single `AWStageGate n` (`0` for `or`/`and`). -/
def stageGateTreeDepth {n : Nat} : AWStageGate n → Nat
  | .leaf t => t.depth
  | .or _ | .and _ => 0

/-- Leaf DNF width of a single `AWStageGate n` (`0` for `or`/`and`). -/
def stageGateLeafWidth {n : Nat} : AWStageGate n → Nat
  | .leaf t => t.maxLeafWidth
  | .or _ | .and _ => 0

/-- Maximum `DTDNF` decision-tree depth across all `leaf` gates of `C`. -/
def AWStageCirc.maxTreeDepth {n : Nat} (C : AWStageCirc n) : Nat :=
  C.gates.foldr (fun g acc => max (stageGateTreeDepth g) acc) 0

/-- Maximum leaf DNF width across all `leaf` gates of `C`. -/
def AWStageCirc.maxLeafWidth {n : Nat} (C : AWStageCirc n) : Nat :=
  C.gates.foldr (fun g acc => max (stageGateLeafWidth g) acc) 0

private theorem length_foldl_snoc {α β : Type} (f : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      (gs.foldl (fun a g => a ++ [f a g]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      simp only [List.foldl_cons, List.length_cons]
      rw [length_foldl_snoc f gs (acc ++ [f acc g]), List.length_append, List.length_singleton]
      omega

private theorem getD_foldl_snoc_prefix {α β : Type} (f : List β → α → β) (d : β) :
    ∀ (gs : List α) (acc : List β) (i : Nat),
      i < acc.length →
      (gs.foldl (fun a g => a ++ [f a g]) acc).getD i d = acc.getD i d
  | [], acc, _, _ => rfl
  | g :: gs, acc, i, hi => by
      simp only [List.foldl_cons]
      have hi' : i < (acc ++ [f acc g]).length := by simp; omega
      rw [getD_foldl_snoc_prefix f d gs (acc ++ [f acc g]) i hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_foldl_snoc_at {α β : Type} (f : List β → α → β) (d : β) :
    ∀ (gs : List α) (acc : List β) (i : Nat) (hi : i < gs.length),
      (gs.foldl (fun a g => a ++ [f a g]) acc).getD (acc.length + i) d =
        f ((gs.take i).foldl (fun a g => a ++ [f a g]) acc) gs[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | g :: gs, acc, 0, _ => by
      simp only [Nat.add_zero, List.foldl_cons, List.take_zero, List.foldl_nil,
        List.getElem_cons_zero]
      have hlen : acc.length < (acc ++ [f acc g]).length := by simp
      rw [getD_foldl_snoc_prefix f d gs (acc ++ [f acc g]) acc.length hlen]
      simp [List.getD_eq_getElem?_getD]
  | g :: gs, acc, i + 1, hi => by
      simp only [List.foldl_cons, List.take_succ_cons, List.getElem_cons_succ]
      have hpos : acc.length + (i + 1) = (acc ++ [f acc g]).length + i := by simp; omega
      rw [hpos]
      exact getD_foldl_snoc_at f d gs (acc ++ [f acc g]) i (Nat.lt_of_succ_lt_succ hi)

/-- Length of `awStageDepths gs` equals `gs.length`. -/
theorem length_awStageDepths {n : Nat} (gs : List (AWStageGate n)) :
    (awStageDepths gs).length = gs.length := by
  simpa [awStageDepths] using length_foldl_snoc (fun ds g => awStageGateDepth ds g) gs []

/-- Exact foldr-max bound helper for lists of natural numbers. -/
theorem foldr_max_le_iff {α : Type} (l : List α) (f : α → Nat) (M : Nat) :
    l.foldr (fun a acc => max (f a) acc) 0 ≤ M ↔ ∀ a ∈ l, f a ≤ M := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

/-- Convert a literal `l : AWLit n` into a depth-`0`, width-`1` `DTDNF n`. -/
def litToDTDNF {n : Nat} (l : AWLit n) : DTDNF n :=
  .leaf ⟨false, [[l]]⟩

/-- Convert a constant `b : Bool` into a depth-`0`, width-`0` `DTDNF n`. -/
def constToDTDNF {n : Nat} (b : Bool) : DTDNF n :=
  .leaf ⟨false, if b then [[]] else []⟩

/-- Compile an `AWGate n` into an `AWStageGate n`. -/
def compileAWGate {n : Nat} : AWGate n → AWStageGate n
  | .const b => .leaf (constToDTDNF b)
  | .lit l => .leaf (litToDTDNF l)
  | .or ins => .or ins
  | .and ins => .and ins

/-- Compile an unbounded fan-in `AWAC0 n` circuit into an equivalent `AWStageCirc n` with
`maxTreeDepth = 0` and `maxLeafWidth ≤ 1`. -/
def compileAWAC0 {n : Nat} (C : AWAC0 n) : AWStageCirc n :=
  ⟨C.gates.map compileAWGate, C.output⟩

/-- `compileAWAC0` preserves exact circuit evaluation. -/
theorem eval_compileAWAC0 {n : Nat} (C : AWAC0 n) (x : Fin n → Bool) :
    (compileAWAC0 C).eval x = C.eval x := by
  have hgen : ∀ (gs : List (AWGate n)) (acc : List Bool),
      evalAWStageGates x (gs.map compileAWGate) acc = evalAWGates x gs acc := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, evalAWStageGates, evalAWGates, List.foldl_cons]
        have hg : (compileAWGate g).eval x acc = g.eval x acc := by
          cases g with
          | const b => cases b <;> rfl
          | lit l => simp [compileAWGate, AWStageGate.eval, litToDTDNF, DTDNF.eval, SignedDNF.eval,
              AWDNF.eval, AWTerm.eval, AWGate.eval]
          | or ins => rfl
          | and ins => rfl
        rw [hg]
        exact ih (acc ++ [g.eval x acc])
  unfold AWStageCirc.eval AWAC0.eval compileAWAC0
  rw [hgen]

/-- `compileAWAC0` preserves `WellFormed`, `gates.length`, and `stageDepth = C.depth`, with
`maxTreeDepth = 0` and `maxLeafWidth ≤ 1`. -/
theorem compileAWAC0_props {n : Nat} (C : AWAC0 n) (hWF : C.WellFormed) :
    (compileAWAC0 C).WellFormed ∧
    (compileAWAC0 C).gates.length = C.size ∧
    (compileAWAC0 C).stageDepth = C.depth ∧
    (compileAWAC0 C).maxTreeDepth = 0 ∧
    (compileAWAC0 C).maxLeafWidth ≤ 1 := by
  have hlen : (compileAWAC0 C).gates.length = C.size := by
    simp [compileAWAC0, AWAC0.size]
  have hwf' : (compileAWAC0 C).WellFormed := by
    refine ⟨by simpa [compileAWAC0] using hWF.1, fun i => ?_⟩
    have hi : i.1 < C.gates.length := by simpa [compileAWAC0] using i.isLt
    have hgi := hWF.2 ⟨i.1, hi⟩
    simp only [compileAWAC0, List.getElem_map]
    cases hg : C.gates[i.1] <;> simp [compileAWGate, AWStageGate.valid, AWGate.valid, hg] at hgi ⊢
    · exact hgi
    · exact hgi
  have hdepths : awStageDepths (C.gates.map compileAWGate) = awGateDepths C.gates := by
    have hgen : ∀ (gs : List (AWGate n)) (ds : List Nat),
        (gs.map compileAWGate).foldl (fun a g => a ++ [awStageGateDepth a g]) ds =
          gs.foldl (fun a g => a ++ [awGateDepth a g]) ds := by
      intro gs
      induction gs with
      | nil => intro ds; rfl
      | cons g gs ih =>
          intro ds
          simp only [List.map_cons, List.foldl_cons]
          have hg : awStageGateDepth ds (compileAWGate g) = awGateDepth ds g := by
            cases g <;> rfl
          rw [hg]
          exact ih _
    exact hgen C.gates []
  have htd : (compileAWAC0 C).maxTreeDepth = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold AWStageCirc.maxTreeDepth compileAWAC0
    rw [foldr_max_le_iff]
    intro g hg
    obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
    cases g₀ <;> simp [compileAWGate, stageGateTreeDepth, constToDTDNF, litToDTDNF, DTDNF.depth]
  have hlw : (compileAWAC0 C).maxLeafWidth ≤ 1 := by
    unfold AWStageCirc.maxLeafWidth compileAWAC0
    rw [foldr_max_le_iff]
    intro g hg
    obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
    cases g₀ with
    | const b =>
        cases b <;>
          simp [compileAWGate, stageGateLeafWidth, constToDTDNF, DTDNF.maxLeafWidth, AWDNF.width]
    | lit l => simp [compileAWGate, stageGateLeafWidth, litToDTDNF, DTDNF.maxLeafWidth, AWDNF.width]
    | or _ => simp [compileAWGate, stageGateLeafWidth]
    | and _ => simp [compileAWGate, stageGateLeafWidth]
  exact ⟨hwf', hlen, by simp [AWStageCirc.stageDepth, AWAC0.depth, compileAWAC0, hdepths], htd, hlw⟩

end CircuitsAndDNF

/-! ## Section 2: Single-Round `k`-Wise DNF Simplification Lemma (`aw85_kwise_dnf_simplify`) -/

section KWiseDNFSimplify

/-- Clean a term by removing duplicate literals and rejecting contradictory terms (`x_v ∧ ¬x_v`). -/
def cleanTerm {n : Nat} : AWTerm n → Option (AWTerm n)
  | [] => some []
  | l :: ls =>
      match cleanTerm ls with
      | none => none
      | some cs =>
          if cs.any (fun l' => decide (l'.var = l.var ∧ l'.pos ≠ l.pos)) then none
          else if cs.any (fun l' => decide (l' = l)) then some cs
          else some (l :: cs)

/-- `cleanTerm` preserves exact term evaluation (`none` means identically `false`). -/
theorem eval_cleanTerm {n : Nat} (x : Fin n → Bool) :
    ∀ t : AWTerm n,
      (match cleanTerm t with | none => false | some t' => t'.eval x) = t.eval x
  | [] => rfl
  | l :: ls => by
      simp only [cleanTerm, AWTerm.eval, List.all_cons]
      have ih := eval_cleanTerm x ls
      cases hc : cleanTerm ls with
      | none =>
          rw [hc] at ih
          dsimp only at ih
          have hls : ls.all (AWLit.eval x) = false := ih.symm
          simp [hls]
      | some cs =>
          rw [hc] at ih
          dsimp only at ih
          by_cases hcontra : cs.any (fun l' => decide (l'.var = l.var ∧ l'.pos ≠ l.pos)) = true
          · simp only [hcontra, ↓reduceIte]
            obtain ⟨l', hl'mem, hl'p⟩ := List.any_eq_true.mp hcontra
            have ⟨hvar, hpos⟩ := of_decide_eq_true hl'p
            symm
            change (l.eval x && AWTerm.eval x ls) = false
            rw [← ih]
            by_cases hle : l.eval x = true
            · simp only [hle, Bool.true_and]
              have hl'f : l'.eval x = false := by
                unfold AWLit.eval at hle ⊢
                rw [hvar]
                cases hp1 : l.pos <;> cases hp2 : l'.pos <;> simp_all
              by_contra htrue
              have hcs : cs.all (AWLit.eval x) = true := by
                cases h : cs.all (AWLit.eval x) <;> simp_all [AWTerm.eval]
              have := List.all_eq_true.mp hcs l' hl'mem
              rw [hl'f] at this
              simp at this
            · have hlf : l.eval x = false := Bool.eq_false_iff.mpr hle
              simp [hlf]
          · simp only [hcontra, Bool.false_eq_true, ↓reduceIte]
            by_cases hdup : cs.any (fun l' => decide (l' = l)) = true
            · simp only [hdup, ↓reduceIte]
              obtain ⟨l', hl'mem, hl'eq⟩ := List.any_eq_true.mp hdup
              have heq : l' = l := of_decide_eq_true hl'eq
              subst heq
              change AWTerm.eval x cs = (l'.eval x && AWTerm.eval x ls)
              rw [← ih]
              cases hcs : AWTerm.eval x cs with
              | false => simp
              | true =>
                  have hl't : l'.eval x = true := List.all_eq_true.mp hcs l' hl'mem
                  simp [hl't]
            · simp only [hdup, Bool.false_eq_true, ↓reduceIte, List.all_cons]
              change (l.eval x && AWTerm.eval x cs) = (l.eval x && AWTerm.eval x ls)
              rw [ih]

/-- `cleanTerm` produces a term with pairwise distinct variables and length `≤ t.length`. -/
theorem cleanTerm_props {n : Nat} :
    ∀ (t cs : AWTerm n), cleanTerm t = some cs →
      (cs.map AWLit.var).Nodup ∧ cs.length ≤ t.length
  | [], cs, h => by simp [cleanTerm] at h; subst h; simp
  | l :: ls, cs, h => by
      simp only [cleanTerm] at h
      cases hc : cleanTerm ls with
      | none => rw [hc] at h; simp at h
      | some cs' =>
          rw [hc] at h
          have ⟨hnodup, hlen⟩ := cleanTerm_props ls cs' hc
          by_cases hcontra : cs'.any (fun l' => decide (l'.var = l.var ∧ l'.pos ≠ l.pos)) = true
          · simp only [hcontra, ↓reduceIte] at h; cases h
          · simp only [hcontra, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hdup : cs'.any (fun l' => decide (l' = l)) = true
            · simp only [hdup, ↓reduceIte, Option.some.injEq] at h
              subst h
              exact ⟨hnodup, by simp only [List.length_cons]; omega⟩
            · simp only [hdup, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hnin : l.var ∉ cs'.map AWLit.var := by
                intro hmem
                obtain ⟨l', hl'mem, hvar⟩ := List.mem_map.mp hmem
                by_cases hpos : l'.pos = l.pos
                · have heq : l' = l := by cases l'; cases l; simp_all
                  have : cs'.any (fun l' => decide (l' = l)) = true :=
                    List.any_eq_true.mpr ⟨l', hl'mem, decide_eq_true heq⟩
                  exact hdup this
                · have : cs'.any (fun l' => decide (l'.var = l.var ∧ l'.pos ≠ l.pos)) = true :=
                    List.any_eq_true.mpr ⟨l', hl'mem, decide_eq_true ⟨hvar, hpos⟩⟩
                  exact hcontra this
              exact ⟨List.nodup_cons.mpr ⟨hnin, hnodup⟩,
                by simp only [List.length_cons]; omega⟩

/-- Clean an `AWDNF n` by cleaning every term and dropping contradictory terms. -/
def cleanDNF {n : Nat} (φ : AWDNF n) : AWDNF n :=
  φ.filterMap cleanTerm

/-- `cleanDNF` preserves exact DNF evaluation. -/
theorem eval_cleanDNF {n : Nat} (x : Fin n → Bool) (φ : AWDNF n) :
    (cleanDNF φ).eval x = φ.eval x := by
  induction φ with
  | nil => rfl
  | cons t ts ih =>
      simp only [cleanDNF, List.filterMap_cons, AWDNF.eval, List.any_cons]
      have ht := eval_cleanTerm x t
      cases hc : cleanTerm t with
      | none =>
          rw [hc] at ht
          dsimp only at ht
          simp only [← ht, Bool.false_or]
          exact ih
      | some t' =>
          rw [hc] at ht
          dsimp only at ht
          simp only [List.any_cons]
          rw [ht]
          exact congrArg (AWTerm.eval x t || ·) ih

/-- Every term in `cleanDNF φ` has distinct variables and length at most `φ.width`. -/
theorem cleanDNF_props {n : Nat} (φ : AWDNF n) {t : AWTerm n} (ht : t ∈ cleanDNF φ) :
    (t.map AWLit.var).Nodup ∧ t.length ≤ φ.width := by
  obtain ⟨t₀, ht₀, hc⟩ := List.mem_filterMap.mp ht
  have ⟨hnd, hle⟩ := cleanTerm_props t₀ t hc
  exact ⟨hnd, le_trans hle (AWDNF.length_le_width φ ht₀)⟩

/-- Check whether two terms share any variable. -/
def termsDisjoint {n : Nat} (t₁ t₂ : AWTerm n) : Bool :=
  t₁.all (fun l₁ => t₂.all (fun l₂ => decide (l₁.var ≠ l₂.var)))

/-- `termsDisjoint t₁ t₂ = true` iff no variable appears in both `t₁` and `t₂`. -/
theorem termsDisjoint_iff {n : Nat} (t₁ t₂ : AWTerm n) :
    termsDisjoint t₁ t₂ = true ↔ ∀ l₁ ∈ t₁, ∀ l₂ ∈ t₂, l₁.var ≠ l₂.var := by
  simp [termsDisjoint]

/-- Greedy maximal pairwise-disjoint family of terms selected from `φ : AWDNF n`. -/
def maxDisjointTerms {n : Nat} (φ : AWDNF n) : List (AWTerm n) :=
  φ.foldl (fun acc t => if acc.all (fun t' => termsDisjoint t' t) then acc ++ [t] else acc) []

/-- All variables appearing in a list of terms `M : List (AWTerm n)`. -/
def hittingVars {n : Nat} (M : List (AWTerm n)) : Finset (Fin n) :=
  (M.flatMap (fun t => t.map AWLit.var)).toFinset

private theorem maxDisjointTerms_aux {n : Nat} :
    ∀ (φ acc : List (AWTerm n)),
      (∀ (i j : Nat) (hi : i < acc.length) (hj : j < acc.length),
        i ≠ j → termsDisjoint acc[i] acc[j] = true) →
      let res := φ.foldl (fun a t => if a.all (fun t' => termsDisjoint t' t) then a ++ [t] else a) acc
      (∀ t ∈ res, t ∈ acc ∨ t ∈ φ) ∧
      (∀ (i j : Nat) (hi : i < res.length) (hj : j < res.length),
        i ≠ j → termsDisjoint res[i] res[j] = true) ∧
      (∀ t ∈ φ, ∃ t' ∈ res, termsDisjoint t' t = false ∨ t' = t)
  | [], acc, hdisj => ⟨fun t ht => Or.inl ht, hdisj, fun _ h => by cases h⟩
  | t :: ts, acc, hdisj => by
      dsimp only [List.foldl_cons]
      by_cases hall : acc.all (fun t' => termsDisjoint t' t) = true
      · simp only [hall, ↓reduceIte]
        have hdisj' : ∀ (i j : Nat) (hi : i < (acc ++ [t]).length) (hj : j < (acc ++ [t]).length),
            i ≠ j → termsDisjoint (acc ++ [t])[i] (acc ++ [t])[j] = true := by
          intro i j hi hj hij
          simp only [List.length_append, List.length_singleton] at hi hj
          by_cases hil : i < acc.length
          · by_cases hjl : j < acc.length
            · simp only [List.getElem_append_left hil, List.getElem_append_left hjl]
              exact hdisj i j hil hjl hij
            · have hjeq : j = acc.length := by omega
              have hgetJ : (acc ++ [t])[j] = t := by
                rw [List.getElem_append_right (by omega)]
                simp [hjeq]
              rw [List.getElem_append_left hil, hgetJ]
              exact List.all_eq_true.mp hall acc[i] (List.getElem_mem hil)
          · have hieq : i = acc.length := by omega
            have hjl : j < acc.length := by omega
            have hgetI : (acc ++ [t])[i] = t := by
              rw [List.getElem_append_right (by omega)]
              simp [hieq]
            rw [hgetI, List.getElem_append_left hjl]
            have hsym := List.all_eq_true.mp hall acc[j] (List.getElem_mem hjl)
            rw [termsDisjoint_iff] at hsym ⊢
            intro l₁ hl₁ l₂ hl₂
            exact (hsym l₂ hl₂ l₁ hl₁).symm
        obtain ⟨hmem, hpair, hhit⟩ := maxDisjointTerms_aux ts (acc ++ [t]) hdisj'
        refine ⟨fun u hu => ?_, hpair, fun u hu => ?_⟩
        · rcases hmem u hu with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · exact Or.inl h1a
            · simp only [List.mem_singleton] at h1b; exact Or.inr (h1b ▸ List.mem_cons_self)
          · exact Or.inr (List.mem_cons_of_mem t h2)
        · rcases List.mem_cons.mp hu with hueq | hu'
          · subst hueq
            have hprefix : ∀ (ls a : List (AWTerm n)) (x : AWTerm n), x ∈ a →
                x ∈ ls.foldl (fun b s => if b.all (fun s' => termsDisjoint s' s) then b ++ [s] else b) a := by
              intro ls
              induction ls with
              | nil => intro a x hx; exact hx
              | cons s ss ih =>
                  intro a x hx
                  simp only [List.foldl_cons]
                  split_ifs
                  · exact ih _ x (List.mem_append_left _ hx)
                  · exact ih _ x hx
            exact ⟨u, hprefix ts (acc ++ [u]) u (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
              Or.inr rfl⟩
          · exact hhit u hu'
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hmem, hpair, hhit⟩ := maxDisjointTerms_aux ts acc hdisj
        refine ⟨fun u hu => ?_, hpair, fun u hu => ?_⟩
        · rcases hmem u hu with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem t h2)
        · rcases List.mem_cons.mp hu with hueq | hu'
          · subst hueq
            have hex : ∃ t' ∈ acc, termsDisjoint t' u = false := by
              by_contra hno
              push Not at hno
              apply hall
              refine List.all_eq_true.mpr fun t' ht' => ?_
              cases hd : termsDisjoint t' u
              · exact absurd hd (hno t' ht')
              · rfl
            obtain ⟨t', ht'acc, ht'f⟩ := hex
            have hprefix : ∀ (ls a : List (AWTerm n)) (x : AWTerm n), x ∈ a →
                x ∈ ls.foldl (fun b s => if b.all (fun s' => termsDisjoint s' s) then b ++ [s] else b) a := by
              intro ls
              induction ls with
              | nil => intro a x hx; exact hx
              | cons s ss ih =>
                  intro a x hx
                  simp only [List.foldl_cons]
                  split_ifs
                  · exact ih _ x (List.mem_append_left _ hx)
                  · exact ih _ x hx
            exact ⟨t', hprefix ts acc t' ht'acc, Or.inl ht'f⟩
          · exact hhit u hu'

/-- Properties of `maxDisjointTerms φ`: subset of `φ`, pairwise variable-disjoint, and its
variables hit every nonempty term of `φ`. -/
theorem maxDisjointTerms_props {n : Nat} (φ : AWDNF n) :
    (∀ t ∈ maxDisjointTerms φ, t ∈ φ) ∧
    (∀ i j : Fin (maxDisjointTerms φ).length, i ≠ j →
      termsDisjoint (maxDisjointTerms φ)[i.1] (maxDisjointTerms φ)[j.1] = true) ∧
    (∀ t ∈ φ, t ≠ [] → ∃ l ∈ t, l.var ∈ hittingVars (maxDisjointTerms φ)) := by
  obtain ⟨hmem, hpair, hhit⟩ := maxDisjointTerms_aux φ [] (fun _ _ hi => absurd hi (Nat.not_lt_zero _))
  refine ⟨fun t ht => (hmem t ht).resolve_left (by simp),
    fun i j hij => hpair i.1 j.1 i.isLt j.isLt (fun h => hij (Fin.ext h)),
    fun t ht hne => ?_⟩
  obtain ⟨t', ht'mem, hcase⟩ := hhit t ht
  rcases hcase with hfalse | rfl
  · by_contra hno
    push Not at hno
    have htd : termsDisjoint t' t = true := by
      rw [termsDisjoint_iff]
      intro l₁ hl₁ l₂ hl₂ heq
      apply hno l₂ hl₂
      unfold hittingVars
      rw [List.mem_toFinset, List.mem_flatMap]
      exact ⟨t', ht'mem, List.mem_map.mpr ⟨l₁, hl₁, heq⟩⟩
    rw [htd] at hfalse
    simp at hfalse
  · cases t' with
    | nil => exact absurd rfl hne
    | cons l ls =>
        refine ⟨l, List.mem_cons_self, ?_⟩
        unfold hittingVars
        rw [List.mem_toFinset, List.mem_flatMap]
        exact ⟨l :: ls, ht'mem, List.mem_map.mpr ⟨l, List.mem_cons_self, rfl⟩⟩

/-- Cardinality of `hittingVars M` is at most `M.length * w` whenever every term in `M` has length
at most `w`. -/
theorem card_hittingVars_le {n : Nat} (M : List (AWTerm n)) (w : Nat)
    (hw : ∀ t ∈ M, t.length ≤ w) :
    (hittingVars M).card ≤ M.length * w := by
  unfold hittingVars
  calc
    (M.flatMap (fun t => t.map AWLit.var)).toFinset.card
        ≤ (M.flatMap (fun t => t.map AWLit.var)).length := List.toFinset_card_le _
    _ ≤ M.length * w := by
        induction M with
        | nil => simp
        | cons t ts ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
            have h1 := hw t List.mem_cons_self
            have h2 := ih (fun u hu => hw u (List.mem_cons_of_mem t hu))
            have hmul : (ts.length + 1) * w = ts.length * w + w := by ring
            omega

/-- Predicate checking whether a term `t` is completely satisfied by restriction `ρ`. -/
def termSatBy {n : Nat} (ρ : AWRestrict n) (t : AWTerm n) : Bool :=
  t.all (fun l => l.restrict ρ == some true)

/-- If `termSatBy ρ t = true`, then `restrictTerm ρ t = some []`. -/
theorem restrictTerm_of_termSatBy {n : Nat} (ρ : AWRestrict n) :
    ∀ t : AWTerm n, termSatBy ρ t = true → restrictTerm ρ t = some []
  | [], _ => rfl
  | l :: ls, h => by
      simp only [termSatBy, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp only [restrictTerm, h.1]
      exact restrictTerm_of_termSatBy ρ ls h.2

/-- If `termSatBy ρ t = true` for some `t ∈ φ`, then `(restrictDNF ρ φ).eval x = true`. -/
theorem eval_restrictDNF_of_termSatBy {n : Nat} (ρ : AWRestrict n) (φ : AWDNF n)
    {t : AWTerm n} (ht : t ∈ φ) (hsat : termSatBy ρ t = true) (x : Fin n → Bool) :
    (restrictDNF ρ φ).eval x = true := by
  have hmem : [] ∈ restrictDNF ρ φ :=
    List.mem_filterMap.mpr ⟨t, ht, restrictTerm_of_termSatBy ρ t hsat⟩
  exact List.any_eq_true.mpr ⟨[], hmem, rfl⟩

/-- **Case A Probability Bound (`r` Pairwise-Disjoint Consistent Width-`≤ w` Terms):**
Under any `k`-wise `R_{1/B}` restriction `D_ρ` (`1 ≤ B`, `r * w ≤ k`), the probability that NONE
of `r` pairwise-disjoint consistent width-`≤ w` terms is satisfied by `ρ` is at most
`(1 - ((B - 1) / (2 * B)) ^ w) ^ r`. -/
theorem kWiseRestrict_disjoint_terms_miss_le {n B k r w : Nat} (hB : 1 ≤ B)
    (D_ρ : Dist (AWRestrict n)) (hD : IsKWiseRestrict k B hB D_ρ)
    (hrw : r * w ≤ k) (T : Fin r → AWTerm n)
    (hnd : ∀ j : Fin r, ((T j).map AWLit.var).Nodup)
    (hw : ∀ j : Fin r, (T j).length ≤ w)
    (hdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → termsDisjoint (T j₁) (T j₂) = true) :
    probEvent D_ρ (fun ρ => decide (∀ j : Fin r, termSatBy ρ (T j) = false)) ≤
      (1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ w) ^ r := by
  -- Flatten all literals of `T 0, ..., T (r - 1)` into a single list `allLits` of length `m ≤ r * w`.
  let allLits : List (AWLit n) := (List.finRange r).flatMap T
  have hall_len : allLits.length ≤ r * w := by
    have hgen : ∀ (js : List (Fin r)), (js.flatMap T).length ≤ js.length * w := by
      intro js
      induction js with
      | nil => simp
      | cons j js ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hw j
          have hmul : (js.length + 1) * w = js.length * w + w := by ring
          omega
    simpa [allLits, List.length_finRange] using hgen (List.finRange r)
  have hall_nodup : (allLits.map AWLit.var).Nodup := by
    have hgen : ∀ (js : List (Fin r)), js.Nodup →
        ((js.flatMap T).map AWLit.var).Nodup := by
      intro js
      induction js with
      | nil => intro _; simp
      | cons j js ih =>
          intro hjs
          obtain ⟨hjnin, hjsnd⟩ := List.nodup_cons.mp hjs
          simp only [List.flatMap_cons, List.map_append]
          refine List.nodup_append.mpr ⟨hnd j, ih hjsnd, fun v hv₁ w hv₂ hvw => ?_⟩
          obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hv₁
          obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp hv₂
          obtain ⟨j₂, hj₂, hl₂mem⟩ := List.mem_flatMap.mp hl₂
          have hjne : j ≠ j₂ := fun heq => hjnin (heq ▸ hj₂)
          exact (termsDisjoint_iff (T j) (T j₂)).mp (hdisj j j₂ hjne) l₁ hl₁ l₂ hl₂mem hvw
    exact hgen (List.finRange r) (List.nodup_finRange r)
  -- Index `allLits.length ≤ k` distinct coordinates via `idx : Fin allLits.length → Fin n`.
  let idx : Fin allLits.length → Fin n := fun t => (allLits[t]).var
  have hinj : Function.Injective idx := fun t₁ t₂ heq => by
    have hmap : (allLits.map AWLit.var)[t₁.1]'(by simp) =
        (allLits.map AWLit.var)[t₂.1]'(by simp) := by
      simpa [idx] using heq
    exact Fin.ext (hall_nodup.getElem_inj_iff.mp hmap)
  have hproj := hD allLits.length (le_trans hall_len hrw) idx hinj
  -- Partition `Fin allLits.length` into the `r` blocks `blk j` corresponding to `T j`.
  -- Every literal `l ∈ T j` appears at a unique index `posOf l` in `allLits`.
  have hmem_all : ∀ (j : Fin r) (l : AWLit n), l ∈ T j → l ∈ allLits := fun j l hl =>
    List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hl⟩
  -- Define event `E` on `Fin allLits.length → Option Bool`: for every `j`, NOT all literals of `T j`
  -- match their required polarity!
  let reqVal (t : Fin allLits.length) : Option Bool := some (allLits[t]).pos
  let blockOf (j : Fin r) : Finset (Fin allLits.length) :=
    Finset.univ.filter (fun t => (allLits[t]).var ∈ (T j).map AWLit.var)
  -- Show each `T j` is satisfied by `ρ` iff `projCoords idx ρ t = reqVal t` for all `t ∈ blockOf j`!
  have hblk_card : ∀ j : Fin r, (blockOf j).card = (T j).length := by
    intro j
    let f : Fin (T j).length → Fin allLits.length := fun i =>
      let l := (T j)[i]
      have hm : l ∈ allLits := hmem_all j l (List.getElem_mem i.isLt)
      ⟨Classical.choose (List.mem_iff_getElem.mp hm),
        (Classical.choose_spec (List.mem_iff_getElem.mp hm)).1⟩
    have hf_mem : ∀ i : Fin (T j).length, f i ∈ blockOf j := by
      intro i
      simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and]
      have hspec := (Classical.choose_spec (List.mem_iff_getElem.mp
        (hmem_all j (T j)[i] (List.getElem_mem i.isLt)))).2
      have hlit : allLits[f i] = (T j)[i] := hspec
      rw [hlit]
      exact List.mem_map.mpr ⟨(T j)[i], List.getElem_mem i.isLt, rfl⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 := (Classical.choose_spec (List.mem_iff_getElem.mp
        (hmem_all j (T j)[i₁] (List.getElem_mem i₁.isLt)))).2
      have h2 := (Classical.choose_spec (List.mem_iff_getElem.mp
        (hmem_all j (T j)[i₂] (List.getElem_mem i₂.isLt)))).2
      have hlit_eq : (T j)[i₁] = (T j)[i₂] := by
        calc
          (T j)[i₁] = allLits[f i₁] := h1.symm
          _ = allLits[f i₂] := by rw [heq]
          _ = (T j)[i₂] := h2
      have hvar_eq : ((T j).map AWLit.var)[i₁.1]'(by simp) =
          ((T j).map AWLit.var)[i₂.1]'(by simp) := by
        simpa using congrArg AWLit.var hlit_eq
      exact Fin.ext ((hnd j).getElem_inj_iff.mp hvar_eq)
    have hf_surj : ∀ t ∈ blockOf j, ∃ i : Fin (T j).length, f i = t := by
      intro t ht
      have hvm := (Finset.mem_filter.mp ht).2
      obtain ⟨l, hlmem, hveq⟩ := List.mem_map.mp hvm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlmem
      refine ⟨⟨i, hi⟩, ?_⟩
      apply hinj
      have hspec := (Classical.choose_spec (List.mem_iff_getElem.mp
        (hmem_all j (T j)[i] (List.getElem_mem hi)))).2
      dsimp only [idx]
      have hlit : allLits[f ⟨i, hi⟩] = (T j)[i] := hspec
      rw [hlit]
      exact hveq
    have hbij : (Finset.univ : Finset (Fin (T j).length)).card = (blockOf j).card :=
      Finset.card_bij (fun i _ => f i) (fun i _ => hf_mem i)
        (fun i₁ _ i₂ _ h => hf_inj h) (fun t ht => by
          obtain ⟨i, rfl⟩ := hf_surj t ht
          exact ⟨i, Finset.mem_univ i, rfl⟩)
    simpa using hbij.symm
  have hblk_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (blockOf j₁) (blockOf j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    obtain ⟨l₁, hl₁, hv₁⟩ := List.mem_map.mp (Finset.mem_filter.mp ht₁).2
    obtain ⟨l₂, hl₂, hv₂⟩ := List.mem_map.mp (Finset.mem_filter.mp ht₂).2
    exact (termsDisjoint_iff (T j₁) (T j₂)).mp (hdisj j₁ j₂ hne) l₁ hl₁ l₂ hl₂ (hv₁.trans hv₂.symm)
  have hblk_cover : ∀ t : Fin allLits.length, ∃ j : Fin r, t ∈ blockOf j := by
    intro t
    have hm : allLits[t] ∈ allLits := List.getElem_mem t.isLt
    obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp hm
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ t, List.mem_map.mpr ⟨allLits[t], htj, rfl⟩⟩⟩
  have hsat_iff : ∀ (ρ : AWRestrict n) (j : Fin r),
      termSatBy ρ (T j) = true ↔ ∀ t ∈ blockOf j, projCoords idx ρ t = reqVal t := by
    intro ρ j
    have hlit_sat : ∀ (l : AWLit n), (l.restrict ρ == some true) = true ↔ ρ l.var = some l.pos := by
      intro l
      simp only [beq_iff_eq, AWLit.restrict]
      cases ρ l.var with
      | none => simp
      | some b =>
          cases l.pos <;> cases b <;> simp
    constructor
    · intro hsat t ht
      obtain ⟨l, hlmem, hveq⟩ := List.mem_map.mp (Finset.mem_filter.mp ht).2
      have hl_in_all : l ∈ allLits := hmem_all j l hlmem
      obtain ⟨t', ht', hlt'⟩ := List.mem_iff_getElem.mp hl_in_all
      have ht_eq : t = ⟨t', ht'⟩ := hinj (by
        dsimp only [idx]
        have hlt'' : allLits[(⟨t', ht'⟩ : Fin allLits.length)] = l := hlt'
        rw [hlt'']
        exact hveq.symm)
      have hlit_eq : allLits[t] = l := by subst ht_eq; exact hlt'
      dsimp only [projCoords, idx, reqVal]
      rw [hlit_eq]
      exact (hlit_sat l).mp (List.all_eq_true.mp hsat l hlmem)
    · intro hall
      refine List.all_eq_true.mpr fun l hl => ?_
      obtain ⟨t, ht, hlt⟩ := List.mem_iff_getElem.mp (hmem_all j l hl)
      have htb : (⟨t, ht⟩ : Fin allLits.length) ∈ blockOf j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_map.mpr ⟨l, hl, by simp [hlt]⟩⟩
      have hpt := hall ⟨t, ht⟩ htb
      dsimp only [projCoords, idx, reqVal] at hpt
      have hlt' : allLits[(⟨t, ht⟩ : Fin allLits.length)] = l := hlt
      rw [hlt'] at hpt
      exact (hlit_sat l).mpr hpt
  -- Push event onto `piDist (fun _ : Fin allLits.length => restrictCoordDist B hB)`!
  let E : (Fin allLits.length → Option Bool) → Bool := fun y =>
    decide (∀ j : Fin r, ¬ (∀ t ∈ blockOf j, y t = reqVal t))
  have hpe_eq :
      probEvent D_ρ (fun ρ => decide (∀ j : Fin r, termSatBy ρ (T j) = false)) =
        probEvent (piDist (fun _ : Fin allLits.length => restrictCoordDist B hB)) E := by
    have hcomp : probEvent (mapDist (projCoords idx) D_ρ) E =
        probEvent (piDist (fun _ : Fin allLits.length => restrictCoordDist B hB)) E :=
      congrArg (fun D => probEvent D E) hproj
    rw [probEvent_mapDist] at hcomp
    rw [← hcomp]
    unfold probEvent
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hiff : (∀ j : Fin r, termSatBy ρ (T j) = false) ↔
        (∀ j : Fin r, ¬ (∀ t ∈ blockOf j, projCoords idx ρ t = reqVal t)) := by
      constructor
      · intro h j hall
        have ht := (hsat_iff ρ j).mpr hall
        rw [h j] at ht
        simp at ht
      · intro h j
        cases hs : termSatBy ρ (T j)
        · rfl
        · exact absurd ((hsat_iff ρ j).mp hs) (h j)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (decide_eq_true (hiff.mp (of_decide_eq_true h1))) h2
    · exact absurd (decide_eq_true (hiff.mpr (of_decide_eq_true h2))) h1
    · rfl
  rw [hpe_eq]
  -- Factor `probEvent (piDist ...) E` across the `r` disjoint blocks `blockOf j`!
  let c : Fin allLits.length → Fin r := fun t => Classical.choose (hblk_cover t)
  have hc_mem : ∀ t : Fin allLits.length, t ∈ blockOf (c t) := fun t =>
    Classical.choose_spec (hblk_cover t)
  have hc_iff : ∀ (t : Fin allLits.length) (j : Fin r), c t = j ↔ t ∈ blockOf j := by
    intro t j
    constructor
    · intro h; rw [← h]; exact hc_mem t
    · intro h
      by_contra hne
      exact Finset.disjoint_left.mp (hblk_disj (c t) j hne) (hc_mem t) h
  let eBlk : (Fin allLits.length → Option Bool) ≃
      ((j : Fin r) → ({t : Fin allLits.length // t ∈ blockOf j} → Option Bool)) :=
    { toFun := fun y j t => y t.1
      invFun := fun f t => f (c t) ⟨t, hc_mem t⟩
      left_inv := fun y => rfl
      right_inv := fun f => by
        funext j ⟨t, ht⟩
        have hcj : c t = j := (hc_iff t j).mpr ht
        cases hcj
        rfl }
  have hpi_split : ∀ y : Fin allLits.length → Option Bool,
      (piDist (fun _ : Fin allLits.length => restrictCoordDist B hB)).p y =
        ∏ j : Fin r, ∏ t ∈ blockOf j, (restrictCoordDist B hB).p (y t) := by
    intro y
    dsimp only [piDist]
    have hdisj_set : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) blockOf :=
      fun j₁ _ j₂ _ hne => hblk_disj j₁ j₂ hne
    have hunion : Finset.univ.biUnion blockOf = Finset.univ := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hblk_cover t
    rw [← hunion, Finset.prod_biUnion hdisj_set]
  have hfactor :
      probEvent (piDist (fun _ : Fin allLits.length => restrictCoordDist B hB)) E =
        ∏ j : Fin r,
          ∑ g : {t : Fin allLits.length // t ∈ blockOf j} → Option Bool,
            if ¬ (∀ t : {t : Fin allLits.length // t ∈ blockOf j}, g t = reqVal t.1) then
              ∏ t : {t : Fin allLits.length // t ∈ blockOf j}, (restrictCoordDist B hB).p (g t)
            else 0 := by
    unfold probEvent
    rw [← Equiv.sum_comp eBlk.symm, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hcond : E (eBlk.symm f) = true ↔
        ∀ j : Fin r, ¬ (∀ t : {t : Fin allLits.length // t ∈ blockOf j}, f j t = reqVal t.1) := by
      simp only [E, decide_eq_true_eq]
      constructor
      · intro h j hall
        apply h j
        intro t ht
        have hcj : c t = j := (hc_iff t j).mpr ht
        have hpt := hall ⟨t, ht⟩
        dsimp only [eBlk, Equiv.coe_fn_symm_mk]
        cases hcj
        exact hpt
      · intro h j hall
        apply h j
        intro ⟨t, ht⟩
        have hpt := hall t ht
        dsimp only [eBlk, Equiv.coe_fn_symm_mk] at hpt
        have hcj : c t = j := (hc_iff t j).mpr ht
        cases hcj
        exact hpt
    by_cases hE : E (eBlk.symm f) = true
    · have hall := hcond.mp hE
      simp only [hE, ↓reduceIte, hpi_split]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [hall j, not_false_eq_true, ↓reduceIte]
      rw [← Finset.prod_attach (blockOf j)]
      refine Finset.prod_congr rfl fun ⟨t, ht⟩ _ => ?_
      dsimp only [eBlk, Equiv.coe_fn_symm_mk]
      have hcj : c t = j := (hc_iff t j).mpr ht
      cases hcj
      rfl
    · have hex : ∃ j : Fin r, ∀ t : {t : Fin allLits.length // t ∈ blockOf j}, f j t = reqVal t.1 := by
        by_contra hno
        push Not at hno
        exact hE (hcond.mpr fun j hall => by obtain ⟨t, ht⟩ := hno j; exact ht (hall t))
      obtain ⟨j₀, hj₀⟩ := hex
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hE)]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  rw [hfactor]
  -- Evaluate each factor `j : Fin r`: equals `1 - ((B - 1) / (2 * B)) ^ (T j).length`!
  have hfac_le : ∀ j : Fin r,
      (∑ g : {t : Fin allLits.length // t ∈ blockOf j} → Option Bool,
          if ¬ (∀ t : {t : Fin allLits.length // t ∈ blockOf j}, g t = reqVal t.1) then
            ∏ t : {t : Fin allLits.length // t ∈ blockOf j}, (restrictCoordDist B hB).p (g t)
          else 0) ≤
        1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ w := by
    intro j
    let g₀ : {t : Fin allLits.length // t ∈ blockOf j} → Option Bool := fun t => reqVal t.1
    have htot :
        (∑ g : {t : Fin allLits.length // t ∈ blockOf j} → Option Bool,
            ∏ t : {t : Fin allLits.length // t ∈ blockOf j}, (restrictCoordDist B hB).p (g t)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => (restrictCoordDist B hB).sum_one
    have hcomp_sum :
        (∑ g : {t : Fin allLits.length // t ∈ blockOf j} → Option Bool,
            if ¬ (∀ t, g t = reqVal t.1) then
              ∏ t, (restrictCoordDist B hB).p (g t)
            else 0) =
          1 - ∏ t : {t : Fin allLits.length // t ∈ blockOf j}, (restrictCoordDist B hB).p (g₀ t) := by
      have hadd :
          (∑ g : {t : Fin allLits.length // t ∈ blockOf j} → Option Bool,
              if ¬ (∀ t, g t = reqVal t.1) then ∏ t, (restrictCoordDist B hB).p (g t) else 0) +
            ∏ t : {t : Fin allLits.length // t ∈ blockOf j}, (restrictCoordDist B hB).p (g₀ t) = 1 := by
        rw [← Finset.sum_filter]
        have hset :
            (Finset.univ.filter (fun g : {t : Fin allLits.length // t ∈ blockOf j} → Option Bool =>
              ¬ ∀ t, g t = reqVal t.1)) = Finset.univ.erase g₀ := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            and_true, funext_iff]
          rfl
        rw [hset, Finset.sum_erase_add Finset.univ _ (Finset.mem_univ g₀), htot]
      linarith
    rw [hcomp_sum]
    have hprod_g0 :
        (∏ t : {t : Fin allLits.length // t ∈ blockOf j}, (restrictCoordDist B hB).p (g₀ t)) =
          (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (T j).length := by
      have hterm : ∀ t : {t : Fin allLits.length // t ∈ blockOf j},
          (restrictCoordDist B hB).p (g₀ t) = ((B : ℚ) - 1) / (2 * (B : ℚ)) := by
        intro t
        dsimp only [g₀, reqVal, restrictCoordDist]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hblk_card j]
    rw [hprod_g0]
    have hp0 : (0 : ℚ) ≤ ((B : ℚ) - 1) / (2 * (B : ℚ)) := by
      have hBq : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
      exact div_nonneg (by linarith) (by linarith)
    have hp1 : ((B : ℚ) - 1) / (2 * (B : ℚ)) ≤ 1 := by
      have hBq : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
      rw [div_le_one (by linarith)]
      linarith
    have hpow_le : (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ w ≤
        (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (T j).length :=
      pow_le_pow_of_le_one hp0 hp1 (hw j)
    linarith
  have hfac_nn : ∀ j : Fin r,
      0 ≤ (∑ g : {t : Fin allLits.length // t ∈ blockOf j} → Option Bool,
          if ¬ (∀ t : {t : Fin allLits.length // t ∈ blockOf j}, g t = reqVal t.1) then
            ∏ t : {t : Fin allLits.length // t ∈ blockOf j}, (restrictCoordDist B hB).p (g t)
          else 0) := by
    intro j
    refine Finset.sum_nonneg fun g _ => ?_
    split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun t _ => (restrictCoordDist B hB).nonneg _
  have hprod_mono : ∀ (s : Finset (Fin r)) (f g : Fin r → ℚ),
      (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha0 := hf a (Finset.mem_insert_self a s)
        have hag := hfg a (Finset.mem_insert_self a s)
        have hs0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)
        have hsg := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
        exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)
  calc
    (∏ j : Fin r,
        ∑ g : {t : Fin allLits.length // t ∈ blockOf j} → Option Bool,
          if ¬ (∀ t : {t : Fin allLits.length // t ∈ blockOf j}, g t = reqVal t.1) then
            ∏ t : {t : Fin allLits.length // t ∈ blockOf j}, (restrictCoordDist B hB).p (g t)
          else 0)
        ≤ ∏ _j : Fin r, (1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ w) :=
          hprod_mono Finset.univ _ _ (fun j _ => hfac_nn j) (fun j _ => hfac_le j)
    _ = (1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ w) ^ r := by
          simp [Finset.prod_const]

/-- Elementary binomial upper bound `Nat.choose m t ≤ m ^ t`. -/
theorem nat_choose_le_pow (m t : Nat) : Nat.choose m t ≤ m ^ t := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
      cases m with
      | zero => simp
      | succ m =>
          have h1 : (m + 1) * Nat.choose m t = (t + 1) * Nat.choose (m + 1) (t + 1) := by
            have := Nat.add_one_mul_choose_eq m t
            linarith
          have hle1 : Nat.choose (m + 1) (t + 1) ≤ (m + 1) * Nat.choose m t := by
            have : Nat.choose (m + 1) (t + 1) ≤ (t + 1) * Nat.choose (m + 1) (t + 1) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
            omega
          have h2 : Nat.choose m t ≤ (m + 1) ^ t :=
            le_trans (ih m) (Nat.pow_le_pow_left (Nat.le_succ m) t)
          calc
            Nat.choose (m + 1) (t + 1) ≤ (m + 1) * Nat.choose m t := hle1
            _ ≤ (m + 1) * (m + 1) ^ t := Nat.mul_le_mul_left (m + 1) h2
            _ = (m + 1) ^ (t + 1) := (pow_succ' (m + 1) t).symm

/-- **Case B Probability Bound (Hitting-Set Live-Variable Tail):**
Under any `k`-wise `R_{1/B}` restriction `D_ρ` (`1 ≤ B`, `t ≤ k`), for any variable subset
`H : Finset (Fin n)` of size `H.card ≤ M`, the probability that at least `t` variables of `H`
remain live (`none`) is at most `((M : ℚ) / (B : ℚ)) ^ t`. -/
theorem kWiseRestrict_live_tail_le {n B k t M : Nat} (hB : 1 ≤ B)
    (D_ρ : Dist (AWRestrict n)) (hD : IsKWiseRestrict k B hB D_ρ)
    (ht : t ≤ k) (H : Finset (Fin n)) (hH : H.card ≤ M) :
    probEvent D_ρ (fun ρ => decide (t ≤ (H.filter (fun v => ρ v = none)).card)) ≤
      ((M : ℚ) / (B : ℚ)) ^ t := by
  -- For every `A ∈ H.powersetCard t`, probability that all `v ∈ A` are `none` equals `(B : ℚ)⁻¹ ^ t`.
  have hsub_prob : ∀ A ∈ H.powersetCard t,
      probEvent D_ρ (fun ρ => decide (∀ v ∈ A, ρ v = none)) = (B : ℚ)⁻¹ ^ t := by
    intro A hA
    have hAcard : A.card = t := (Finset.mem_powersetCard.mp hA).2
    let l : List (Fin n) := A.sort (· ≤ ·)
    have hl_nodup : l.Nodup := A.sort_nodup (· ≤ ·)
    have hl_len : l.length = t := (A.length_sort (· ≤ ·)).trans hAcard
    let idx : Fin l.length → Fin n := fun i => l[i]
    have hinj : Function.Injective idx := fun i₁ i₂ heq =>
      Fin.ext (hl_nodup.getElem_inj_iff.mp heq)
    have hproj := hD l.length (hl_len ▸ ht) idx hinj
    have hpe := congrArg (fun D => D.p (fun _ : Fin l.length => (none : Option Bool))) hproj
    simp only [mapDist, piDist, restrictCoordDist, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hl_len] at hpe
    rw [← hpe]
    unfold probEvent
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hiff : (∀ v ∈ A, ρ v = none) ↔ projCoords idx ρ = (fun _ => none) := by
      constructor
      · intro h
        funext i
        have hmem : l[i] ∈ A := (A.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)
        exact h l[i] hmem
      · intro h v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((A.mem_sort (· ≤ ·)).mpr hv)
        exact congrFun h ⟨i, hi⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp (of_decide_eq_true h1)) h2
    · exact absurd (decide_eq_true (hiff.mpr h2)) h1
    · rfl
  -- Union bound over `A ∈ H.powersetCard t`!
  have hunion :
      probEvent D_ρ (fun ρ => decide (t ≤ (H.filter (fun v => ρ v = none)).card)) ≤
        ∑ A ∈ H.powersetCard t, probEvent D_ρ (fun ρ => decide (∀ v ∈ A, ρ v = none)) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ρ _ => ?_
    by_cases hge : t ≤ (H.filter (fun v => ρ v = none)).card
    · simp only [hge, decide_true, ↓reduceIte]
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
      have hAmem : A ∈ H.powersetCard t :=
        Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hAsub (Finset.filter_subset _ _), hAcard⟩
      have hallA : ∀ v ∈ A, ρ v = none := fun v hv => (Finset.mem_filter.mp (hAsub hv)).2
      have hdecA : decide (∀ v ∈ A, ρ v = none) = true := decide_eq_true hallA
      calc
        D_ρ.p ρ = if decide (∀ v ∈ A, ρ v = none) = true then D_ρ.p ρ else 0 := by rw [hdecA]; rfl
        _ ≤ ∑ A' ∈ H.powersetCard t,
              if decide (∀ v ∈ A', ρ v = none) = true then D_ρ.p ρ else 0 :=
            Finset.single_le_sum
              (f := fun A' => if decide (∀ v ∈ A', ρ v = none) = true then D_ρ.p ρ else 0)
              (fun A' _ => by
                split_ifs
                · exact D_ρ.nonneg ρ
                · exact le_rfl) hAmem
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_nonneg fun A' _ => by
        split_ifs
        · exact D_ρ.nonneg ρ
        · exact le_rfl
  calc
    probEvent D_ρ (fun ρ => decide (t ≤ (H.filter (fun v => ρ v = none)).card))
        ≤ ∑ A ∈ H.powersetCard t, probEvent D_ρ (fun ρ => decide (∀ v ∈ A, ρ v = none)) := hunion
    _ = ∑ _A ∈ H.powersetCard t, (B : ℚ)⁻¹ ^ t := Finset.sum_congr rfl hsub_prob
    _ = ((H.powersetCard t).card : ℚ) * (B : ℚ)⁻¹ ^ t := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Nat.choose H.card t : ℚ)) * (B : ℚ)⁻¹ ^ t := by rw [Finset.card_powersetCard]
    _ ≤ ((M : ℚ) ^ t) * (B : ℚ)⁻¹ ^ t := by
          have hch : Nat.choose H.card t ≤ M ^ t :=
            le_trans (nat_choose_le_pow H.card t) (Nat.pow_le_pow_left hH t)
          have hchq : (Nat.choose H.card t : ℚ) ≤ (M : ℚ) ^ t := by exact_mod_cast hch
          exact mul_le_mul_of_nonneg_right hchq (by positivity)
    _ = ((M : ℚ) / (B : ℚ)) ^ t := by rw [div_eq_mul_inv, mul_pow]

/-- Recursively branch on all variables in `vs : List (Fin n)`, restricting `s : SignedDNF n`
along each branch. -/
def queryVarsOnSignedDNF {n : Nat} : List (Fin n) → SignedDNF n → DTDNF n
  | [], s => .leaf s
  | v :: vs, s =>
      let ρ0 : AWRestrict n := fun i => if i = v then some false else none
      let ρ1 : AWRestrict n := fun i => if i = v then some true else none
      .branch v (queryVarsOnSignedDNF vs (restrictSignedDNF ρ0 s))
        (queryVarsOnSignedDNF vs (restrictSignedDNF ρ1 s))

/-- `queryVarsOnSignedDNF` preserves exact Boolean evaluation. -/
theorem eval_queryVarsOnSignedDNF {n : Nat} :
    ∀ (vs : List (Fin n)) (s : SignedDNF n) (x : Fin n → Bool),
      (queryVarsOnSignedDNF vs s).eval x = s.eval x
  | [], _, _ => rfl
  | v :: vs, s, x => by
      simp only [queryVarsOnSignedDNF, DTDNF.eval]
      cases hxv : x v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, eval_queryVarsOnSignedDNF,
            eval_restrictSignedDNF]
          congr 1
          funext i
          by_cases h : i = v
          · subst h; simp [applyRestrict, hxv]
          · simp [applyRestrict, h]
      | true =>
          simp only [↓reduceIte, eval_queryVarsOnSignedDNF, eval_restrictSignedDNF]
          congr 1
          funext i
          by_cases h : i = v
          · subst h; simp [applyRestrict, hxv]
          · simp [applyRestrict, h]

/-- `queryVarsOnSignedDNF vs s` has tree depth at most `vs.length`. -/
theorem depth_queryVarsOnSignedDNF_le {n : Nat} :
    ∀ (vs : List (Fin n)) (s : SignedDNF n), (queryVarsOnSignedDNF vs s).depth ≤ vs.length
  | [], _ => Nat.le_refl 0
  | v :: vs, s => by
      simp only [queryVarsOnSignedDNF, DTDNF.depth, List.length_cons]
      have h1 := depth_queryVarsOnSignedDNF_le vs
        (restrictSignedDNF (fun i => if i = v then some false else none) s)
      have h2 := depth_queryVarsOnSignedDNF_le vs
        (restrictSignedDNF (fun i => if i = v then some true else none) s)
      omega

/-- If every term in `s.dnf` hits a variable in `vs` (or is already of width `≤ w`), then
`queryVarsOnSignedDNF vs s` has `maxLeafWidth ≤ w` when `s.dnf.width ≤ w + 1`. -/
theorem maxLeafWidth_queryVarsOnSignedDNF_le {n : Nat} :
    ∀ (vs : List (Fin n)) (s : SignedDNF n) (w : Nat),
      s.dnf.width ≤ w + 1 →
      (∀ t ∈ s.dnf, t.length ≤ w ∨ ∃ l ∈ t, l.var ∈ vs) →
      (queryVarsOnSignedDNF vs s).maxLeafWidth ≤ w
  | [], s, w, _, hhit => by
      simp only [queryVarsOnSignedDNF, DTDNF.maxLeafWidth]
      rw [AWDNF.width_le_iff]
      intro t ht
      rcases hhit t ht with hle | ⟨_, _, hm⟩
      · exact hle
      · cases hm
  | v :: vs, s, w, hsw, hhit => by
      simp only [queryVarsOnSignedDNF, DTDNF.maxLeafWidth, max_le_iff]
      have hbranch : ∀ (b : Bool),
          let ρb : AWRestrict n := fun i => if i = v then some b else none
          (queryVarsOnSignedDNF vs (restrictSignedDNF ρb s)).maxLeafWidth ≤ w := by
        intro b ρb
        refine maxLeafWidth_queryVarsOnSignedDNF_le vs (restrictSignedDNF ρb s) w
          (le_trans (width_restrictDNF_le ρb s.dnf) hsw) ?_
        intro t' ht'
        obtain ⟨t, ht, hrt⟩ := List.mem_filterMap.mp ht'
        rcases hhit t ht with hle | ⟨l, hlmem, hlvs⟩
        · exact Or.inl (le_trans (length_restrictTerm_le ρb t t' hrt) hle)
        · rcases List.mem_cons.mp hlvs with hlv | hlvs'
          · left
            have hlt := length_restrictTerm_lt_of_fixed ρb t t' hrt
              ⟨l, hlmem, by simp [ρb, hlv]⟩
            have htw := le_trans (AWDNF.length_le_width s.dnf ht) hsw
            omega
          · -- Either `l.var = v` (already fixed!) or `l.var ≠ v` (still present in `t'`!).
            by_cases hlv : l.var = v
            · left
              have hlt := length_restrictTerm_lt_of_fixed ρb t t' hrt
                ⟨l, hlmem, by simp [ρb, hlv]⟩
              have htw := le_trans (AWDNF.length_le_width s.dnf ht) hsw
              omega
            · right
              -- Since `ρb l.var = none`, `l` survives inside `t'`!
              have hsurv : ∀ (u u' : AWTerm n), restrictTerm ρb u = some u' →
                  l ∈ u → ρb l.var = none → l ∈ u' := by
                intro u
                induction u with
                | nil => intro _ _ hm _; cases hm
                | cons a as ih =>
                    intro u' hr hm hnone
                    simp only [restrictTerm] at hr
                    rcases List.mem_cons.mp hm with rfl | hm'
                    · have hlr : l.restrict ρb = none := by simp [AWLit.restrict, hnone]
                      rw [hlr] at hr
                      cases hrec : restrictTerm ρb as with
                      | none => rw [hrec] at hr; simp at hr
                      | some as' =>
                          rw [hrec] at hr
                          simp only [Option.map_some, Option.some.injEq] at hr
                          subst hr
                          exact List.mem_cons_self
                    · cases har : a.restrict ρb with
                      | none =>
                          rw [har] at hr
                          cases hrec : restrictTerm ρb as with
                          | none => rw [hrec] at hr; simp at hr
                          | some as' =>
                              rw [hrec] at hr
                              simp only [Option.map_some, Option.some.injEq] at hr
                              subst hr
                              exact List.mem_cons_of_mem a (ih as' hrec hm' hnone)
                      | some b' =>
                          rw [har] at hr
                          cases b' with
                          | false => simp at hr
                          | true => exact ih u' hr hm' hnone
              exact ⟨l, hsurv t t' hrt hlmem (by simp [ρb, hlv]), hlvs'⟩
      exact ⟨hbranch false, hbranch true⟩

/-- Computable single-round Ajtai–Wigderson width-reduction operator on a `SignedDNF n` under
restriction `ρ : AWRestrict n` with parameters `(r, t)`. -/
def simplifySignedDNF {n : Nat} (r t : Nat) (s : SignedDNF n) (ρ : AWRestrict n) : DTDNF n :=
  let cleaned := cleanDNF s.dnf
  if cleaned.any (fun u => u.isEmpty) then
    .leaf ⟨s.negated, [[]]⟩
  else
    let M := maxDisjointTerms cleaned
    if M.any (termSatBy ρ) then
      .leaf ⟨s.negated, [[]]⟩
    else if r ≤ M.length then
      .leaf (restrictSignedDNF ρ s)
    else
      let liveH := (List.finRange n).filter (fun v => decide (v ∈ hittingVars M ∧ ρ v = none))
      if liveH.length < t then
        queryVarsOnSignedDNF liveH (restrictSignedDNF ρ ⟨s.negated, cleaned⟩)
      else
        .leaf (restrictSignedDNF ρ s)

/-- `simplifySignedDNF` ALWAYS preserves exact restricted Boolean semantics for EVERY `ρ` and `x`. -/
theorem eval_simplifySignedDNF {n : Nat} (r t : Nat) (s : SignedDNF n)
    (ρ : AWRestrict n) (x : Fin n → Bool) :
    (simplifySignedDNF r t s ρ).eval x = s.eval (applyRestrict ρ x) := by
  unfold simplifySignedDNF
  dsimp only
  by_cases hemp : (cleanDNF s.dnf).any (fun u => u.isEmpty) = true
  · simp only [hemp, ↓reduceIte, DTDNF.eval, SignedDNF.eval]
    obtain ⟨u, humem, hue⟩ := List.any_eq_true.mp hemp
    have hu_nil : u = [] := List.isEmpty_iff.mp hue
    subst hu_nil
    have htrue : (cleanDNF s.dnf).eval (applyRestrict ρ x) = true :=
      List.any_eq_true.mpr ⟨[], humem, rfl⟩
    rw [eval_cleanDNF] at htrue
    rw [htrue]
    rfl
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hsat : (maxDisjointTerms (cleanDNF s.dnf)).any (termSatBy ρ) = true
    · simp only [hsat, ↓reduceIte, DTDNF.eval, SignedDNF.eval]
      obtain ⟨u, humem, husat⟩ := List.any_eq_true.mp hsat
      have huc : u ∈ cleanDNF s.dnf := (maxDisjointTerms_props (cleanDNF s.dnf)).1 u humem
      have htrue := eval_restrictDNF_of_termSatBy ρ (cleanDNF s.dnf) huc husat x
      rw [eval_restrictDNF, eval_cleanDNF] at htrue
      rw [htrue]
      rfl
    · simp only [hsat, Bool.false_eq_true, ↓reduceIte]
      by_cases hbig : r ≤ (maxDisjointTerms (cleanDNF s.dnf)).length
      · simp only [hbig, ↓reduceIte, DTDNF.eval, eval_restrictSignedDNF]
      · simp only [hbig, ↓reduceIte]
        by_cases hlt :
            ((List.finRange n).filter (fun v =>
              decide (v ∈ hittingVars (maxDisjointTerms (cleanDNF s.dnf)) ∧ ρ v = none))).length < t
        · simp only [hlt, ↓reduceIte, eval_queryVarsOnSignedDNF]
          rw [eval_restrictSignedDNF]
          simp [SignedDNF.eval, eval_cleanDNF]
        · simp only [hlt, ↓reduceIte, DTDNF.eval, eval_restrictSignedDNF]

/-- **Single-Round Derandomized `k`-Wise DNF Simplification Lemma (`aw85_kwise_dnf_simplify`):**
Let `s : SignedDNF n` have width `≤ w + 1`, and let `D_ρ` be any `k`-wise `R_{1/B}` restriction
(`1 ≤ B`, `r * (w + 1) ≤ k`, `t ≤ k`). Then the probability that `simplifySignedDNF r t s ρ` fails
to have `depth ≤ t` and `maxLeafWidth ≤ w` is at most
`(1 - ((B - 1) / (2 * B)) ^ (w + 1)) ^ r + ((r * (w + 1)) / B) ^ t`. -/
theorem aw85_kwise_dnf_simplify {n B k r t w : Nat} (hB : 1 ≤ B)
    (D_ρ : Dist (AWRestrict n)) (hD : IsKWiseRestrict k B hB D_ρ)
    (hrw : r * (w + 1) ≤ k) (htk : t ≤ k)
    (s : SignedDNF n) (hsw : s.dnf.width ≤ w + 1) :
    probEvent D_ρ (fun ρ =>
        !(decide ((simplifySignedDNF r t s ρ).depth ≤ t ∧
          (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w))) ≤
      (1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (w + 1)) ^ r +
        (((r * (w + 1) : Nat) : ℚ) / (B : ℚ)) ^ t := by
  have h1nn : (0 : ℚ) ≤ (1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (w + 1)) ^ r := by
    have hBq : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
    have hp0 : (0 : ℚ) ≤ ((B : ℚ) - 1) / (2 * (B : ℚ)) := div_nonneg (by linarith) (by linarith)
    have hp1 : ((B : ℚ) - 1) / (2 * (B : ℚ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hpw : (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (w + 1) ≤ 1 := pow_le_one₀ hp0 hp1
    exact pow_nonneg (by linarith) r
  have h2nn : (0 : ℚ) ≤ (((r * (w + 1) : Nat) : ℚ) / (B : ℚ)) ^ t := by positivity
  set cleaned := cleanDNF s.dnf
  by_cases hemp : cleaned.any (fun u => u.isEmpty) = true
  · -- Already constant `true`! Failure probability is `0`.
    have hzero : ∀ ρ, (!(decide ((simplifySignedDNF r t s ρ).depth ≤ t ∧
        (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w))) = false := by
      intro ρ
      have hsimp : simplifySignedDNF r t s ρ = .leaf ⟨s.negated, [[]]⟩ := by
        unfold simplifySignedDNF
        dsimp only
        rw [show (cleanDNF s.dnf).any (fun u => u.isEmpty) = true from hemp]
        rfl
      rw [hsimp]
      simp [DTDNF.depth, DTDNF.maxLeafWidth, AWDNF.width]
    have hpe0 : probEvent D_ρ (fun ρ =>
        !(decide ((simplifySignedDNF r t s ρ).depth ≤ t ∧
          (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w))) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun ρ _ => ?_
      have hz := hzero ρ
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
    linarith
  · set M := maxDisjointTerms cleaned
    obtain ⟨hMmem, hMdisj, hMhit⟩ := maxDisjointTerms_props cleaned
    by_cases hbig : r ≤ M.length
    · -- Case A: at least `r` pairwise-disjoint consistent terms of width `≤ w + 1`!
      let T : Fin r → AWTerm n := fun j => M[j.1]'(lt_of_lt_of_le j.isLt hbig)
      have hTnd : ∀ j : Fin r, ((T j).map AWLit.var).Nodup := fun j =>
        (cleanDNF_props s.dnf (hMmem (T j) (List.getElem_mem _))).1
      have hTw : ∀ j : Fin r, (T j).length ≤ w + 1 := fun j =>
        le_trans (cleanDNF_props s.dnf (hMmem (T j) (List.getElem_mem _))).2 hsw
      have hTdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → termsDisjoint (T j₁) (T j₂) = true := by
        intro j₁ j₂ hne
        exact hMdisj ⟨j₁.1, lt_of_lt_of_le j₁.isLt hbig⟩ ⟨j₂.1, lt_of_lt_of_le j₂.isLt hbig⟩
          (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; exact this)))
      have hmono :
          probEvent D_ρ (fun ρ =>
              !(decide ((simplifySignedDNF r t s ρ).depth ≤ t ∧
                (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w))) ≤
            probEvent D_ρ (fun ρ => decide (∀ j : Fin r, termSatBy ρ (T j) = false)) := by
        refine probEvent_mono D_ρ fun ρ hbad => ?_
        refine decide_eq_true fun j => ?_
        cases hts : termSatBy ρ (T j) with
        | false => rfl
        | true =>
            exfalso
            have hany : M.any (termSatBy ρ) = true :=
              List.any_eq_true.mpr ⟨T j, List.getElem_mem _, hts⟩
            have hsimp : simplifySignedDNF r t s ρ = .leaf ⟨s.negated, [[]]⟩ := by
              unfold simplifySignedDNF
              have h1 : (cleanDNF s.dnf).any (fun u => u.isEmpty) = false :=
                Bool.eq_false_iff.mpr hemp
              have h2 : (maxDisjointTerms (cleanDNF s.dnf)).any (termSatBy ρ) = true := hany
              simp [h1, h2]
            have hgood : (simplifySignedDNF r t s ρ).depth ≤ t ∧
                (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w := by
              rw [hsimp]
              simp [DTDNF.depth, DTDNF.maxLeafWidth, AWDNF.width]
            simp [hgood] at hbad
      have hboundA := kWiseRestrict_disjoint_terms_miss_le hB D_ρ hD hrw T hTnd hTw hTdisj
      linarith
    · -- Case B: `< r` maximal disjoint terms, so hitting set `H = hittingVars M` has size `≤ r * (w + 1)`!
      have hHcard : (hittingVars M).card ≤ r * (w + 1) := by
        have h1 := card_hittingVars_le M (w + 1) fun u hu =>
          le_trans (cleanDNF_props s.dnf (hMmem u hu)).2 hsw
        exact le_trans h1 (Nat.mul_le_mul_right (w + 1) (by omega))
      have hmono :
          probEvent D_ρ (fun ρ =>
              !(decide ((simplifySignedDNF r t s ρ).depth ≤ t ∧
                (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w))) ≤
            probEvent D_ρ (fun ρ => decide (t ≤ ((hittingVars M).filter (fun v => ρ v = none)).card)) := by
        refine probEvent_mono D_ρ fun ρ hbad => ?_
        refine decide_eq_true ?_
        by_contra hlt_card
        have hlt_c : ((hittingVars M).filter (fun v => ρ v = none)).card < t := by omega
        let liveH := (List.finRange n).filter (fun v => decide (v ∈ hittingVars M ∧ ρ v = none))
        have hlive_len : liveH.length = ((hittingVars M).filter (fun v => ρ v = none)).card := by
          have hnd : liveH.Nodup := (List.nodup_finRange n).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          congr 1
          ext v
          simp [liveH]
        have hlive_lt : liveH.length < t := hlive_len.symm ▸ hlt_c
        have hgood : (simplifySignedDNF r t s ρ).depth ≤ t ∧
            (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w := by
          unfold simplifySignedDNF
          have h1 : (cleanDNF s.dnf).any (fun u => u.isEmpty) = false :=
            Bool.eq_false_iff.mpr hemp
          by_cases hsat : M.any (termSatBy ρ) = true
          · have h2 : (maxDisjointTerms (cleanDNF s.dnf)).any (termSatBy ρ) = true := hsat
            simp [h1, h2, DTDNF.depth, DTDNF.maxLeafWidth, AWDNF.width]
          · have h2 : (maxDisjointTerms (cleanDNF s.dnf)).any (termSatBy ρ) = false :=
              Bool.eq_false_iff.mpr hsat
            have h3 : ¬ (r ≤ (maxDisjointTerms (cleanDNF s.dnf)).length) := hbig
            have h4 : ((List.finRange n).filter (fun v =>
                decide (v ∈ hittingVars (maxDisjointTerms (cleanDNF s.dnf)) ∧ ρ v = none))).length < t :=
              hlive_lt
            simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
            refine ⟨le_trans (depth_queryVarsOnSignedDNF_le liveH _) (by omega), ?_⟩
            have hcw : cleaned.width ≤ w + 1 := by
              rw [AWDNF.width_le_iff]
              intro u hu
              exact le_trans (cleanDNF_props s.dnf hu).2 hsw
            refine maxLeafWidth_queryVarsOnSignedDNF_le liveH
              (restrictSignedDNF ρ ⟨s.negated, cleaned⟩) w
              (le_trans (width_restrictDNF_le ρ cleaned) hcw) ?_
            intro u' hu'
            obtain ⟨u, hu, hru⟩ := List.mem_filterMap.mp hu'
            have hu_ne : u ≠ [] := by
              intro hnil
              apply hemp
              exact List.any_eq_true.mpr ⟨u, hu, by simp [hnil]⟩
            obtain ⟨l, hlmem, hlH⟩ := hMhit u hu hu_ne
            by_cases hfix : ρ l.var = none
            · right
              -- `l` is live (`ρ l.var = none`), so `l` survives in `u'` and `l.var ∈ liveH`!
              have hsurv : ∀ (a a' : AWTerm n), restrictTerm ρ a = some a' →
                  l ∈ a → ρ l.var = none → l ∈ a' := by
                intro a
                induction a with
                | nil => intro _ _ hm _; cases hm
                | cons x xs ih =>
                    intro a' hr hm hnone
                    simp only [restrictTerm] at hr
                    rcases List.mem_cons.mp hm with rfl | hm'
                    · have hlr : l.restrict ρ = none := by simp [AWLit.restrict, hnone]
                      rw [hlr] at hr
                      cases hrec : restrictTerm ρ xs with
                      | none => rw [hrec] at hr; simp at hr
                      | some xs' =>
                          rw [hrec] at hr
                          simp only [Option.map_some, Option.some.injEq] at hr
                          subst hr
                          exact List.mem_cons_self
                    · cases hxr : x.restrict ρ with
                      | none =>
                          rw [hxr] at hr
                          cases hrec : restrictTerm ρ xs with
                          | none => rw [hrec] at hr; simp at hr
                          | some xs' =>
                              rw [hrec] at hr
                              simp only [Option.map_some, Option.some.injEq] at hr
                              subst hr
                              exact List.mem_cons_of_mem x (ih xs' hrec hm' hnone)
                      | some b' =>
                          rw [hxr] at hr
                          cases b' with
                          | false => simp at hr
                          | true => exact ih a' hr hm' hnone
              refine ⟨l, hsurv u u' hru hlmem hfix, ?_⟩
              exact List.mem_filter.mpr ⟨List.mem_finRange l.var, decide_eq_true ⟨hlH, hfix⟩⟩
            · left
              have hlt1 := length_restrictTerm_lt_of_fixed ρ u u' hru ⟨l, hlmem, hfix⟩
              have huw := le_trans (AWDNF.length_le_width cleaned hu) hcw
              omega
        simp [hgood] at hbad
      have hboundB := kWiseRestrict_live_tail_le hB D_ρ hD htk (hittingVars M) hHcard
      linarith

end KWiseDNFSimplify

/-! ## Section 3: Stage Lifting and Zero-Error Depth Reduction (`mergeZeroWidthStage`) -/

section StageLiftingAndMerge

/-- Lift `simplifySignedDNF` across a `DTDNF n` tree under restriction `ρ`. -/
def simplifyDTDNF {n : Nat} (r t : Nat) : DTDNF n → AWRestrict n → DTDNF n
  | .leaf s, ρ => simplifySignedDNF r t s ρ
  | .branch v lo hi, ρ =>
      match ρ v with
      | some false => simplifyDTDNF r t lo ρ
      | some true => simplifyDTDNF r t hi ρ
      | none => .branch v (simplifyDTDNF r t lo ρ) (simplifyDTDNF r t hi ρ)

/-- `simplifyDTDNF` preserves exact restricted Boolean semantics for EVERY `ρ` and `x`. -/
theorem eval_simplifyDTDNF {n : Nat} (r t : Nat) (ρ : AWRestrict n) (x : Fin n → Bool) :
    ∀ T : DTDNF n, (simplifyDTDNF r t T ρ).eval x = T.eval (applyRestrict ρ x)
  | .leaf s => eval_simplifySignedDNF r t s ρ x
  | .branch v lo hi => by
      cases hρ : ρ v with
      | none =>
          simp only [simplifyDTDNF, hρ, DTDNF.eval, applyRestrict, Option.getD_none]
          cases x v <;> simp [eval_simplifyDTDNF r t ρ x]
      | some b =>
          cases b <;>
            simp [simplifyDTDNF, hρ, DTDNF.eval, applyRestrict, eval_simplifyDTDNF r t ρ x]

/-- Union bound for `probEvent` over two Boolean events. -/
theorem probEvent_or_le {α : Type} [Fintype α] (D : Dist α) (E₁ E₂ : α → Bool) :
    probEvent D (fun x => E₁ x || E₂ x) ≤ probEvent D E₁ + probEvent D E₂ := by
  unfold probEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  cases h1 : E₁ x <;> cases h2 : E₂ x <;> simp only [h1, h2, Bool.false_or, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, le_rfl]
  linarith [D.nonneg x]

/-- **Lifted `k`-Wise `DTDNF` Simplification Bound (`aw85_kwise_dtdnf_simplify`):**
Every `DTDNF n` of depth `≤ D` and `maxLeafWidth ≤ w + 1` simplifies under any `k`-wise `R_{1/B}`
restriction to depth `≤ D + t` and `maxLeafWidth ≤ w` with failure probability at most
`T.leafCount * ε_dnf ≤ 2 ^ D * ε_dnf`. -/
theorem aw85_kwise_dtdnf_simplify {n B k r t w : Nat} (hB : 1 ≤ B)
    (D_ρ : Dist (AWRestrict n)) (hD : IsKWiseRestrict k B hB D_ρ)
    (hrw : r * (w + 1) ≤ k) (htk : t ≤ k) :
    ∀ (T : DTDNF n) (D : Nat), T.depth ≤ D → T.maxLeafWidth ≤ w + 1 →
      probEvent D_ρ (fun ρ =>
          !(decide ((simplifyDTDNF r t T ρ).depth ≤ D + t ∧
            (simplifyDTDNF r t T ρ).maxLeafWidth ≤ w))) ≤
        (T.leafCount : ℚ) *
          ((1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (w + 1)) ^ r +
            (((r * (w + 1) : Nat) : ℚ) / (B : ℚ)) ^ t)
  | .leaf s, D, _, hw => by
      simp only [DTDNF.leafCount, Nat.cast_one, one_mul, simplifyDTDNF]
      have hmono :
          probEvent D_ρ (fun ρ =>
              !(decide ((simplifySignedDNF r t s ρ).depth ≤ D + t ∧
                (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w))) ≤
            probEvent D_ρ (fun ρ =>
              !(decide ((simplifySignedDNF r t s ρ).depth ≤ t ∧
                (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w))) := by
        refine probEvent_mono D_ρ fun ρ h => ?_
        by_contra hnot
        have hg : (simplifySignedDNF r t s ρ).depth ≤ t ∧
            (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w := by
          cases hd : decide ((simplifySignedDNF r t s ρ).depth ≤ t ∧
              (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w)
          · simp [hd] at hnot
          · exact of_decide_eq_true hd
        have hg' : (simplifySignedDNF r t s ρ).depth ≤ D + t ∧
            (simplifySignedDNF r t s ρ).maxLeafWidth ≤ w := ⟨by omega, hg.2⟩
        simp [hg'] at h
      exact le_trans hmono (aw85_kwise_dnf_simplify hB D_ρ hD hrw htk s hw)
  | .branch v lo hi, 0, hTd, _ => by simp [DTDNF.depth] at hTd
  | .branch v lo hi, D + 1, hTd, hw => by
      simp only [DTDNF.depth, DTDNF.maxLeafWidth] at hTd hw
      have hloD : lo.depth ≤ D := by omega
      have hhiD : hi.depth ≤ D := by omega
      have hloW : lo.maxLeafWidth ≤ w + 1 := by omega
      have hhiW : hi.maxLeafWidth ≤ w + 1 := by omega
      have hih_lo := aw85_kwise_dtdnf_simplify hB D_ρ hD hrw htk lo D hloD hloW
      have hih_hi := aw85_kwise_dtdnf_simplify hB D_ρ hD hrw htk hi D hhiD hhiW
      have hmono :
          probEvent D_ρ (fun ρ =>
              !(decide ((simplifyDTDNF r t (.branch v lo hi) ρ).depth ≤ D + 1 + t ∧
                (simplifyDTDNF r t (.branch v lo hi) ρ).maxLeafWidth ≤ w))) ≤
            probEvent D_ρ (fun ρ =>
              !(decide ((simplifyDTDNF r t lo ρ).depth ≤ D + t ∧
                (simplifyDTDNF r t lo ρ).maxLeafWidth ≤ w)) ||
              !(decide ((simplifyDTDNF r t hi ρ).depth ≤ D + t ∧
                (simplifyDTDNF r t hi ρ).maxLeafWidth ≤ w))) := by
        refine probEvent_mono D_ρ fun ρ hbad => ?_
        by_contra hboth
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
          not_not] at hboth
        have hlo_ok := hboth.1
        have hhi_ok := hboth.2
        have hbr : (simplifyDTDNF r t (.branch v lo hi) ρ).depth ≤ D + 1 + t ∧
            (simplifyDTDNF r t (.branch v lo hi) ρ).maxLeafWidth ≤ w := by
          cases hρ : ρ v with
          | none =>
              simp only [simplifyDTDNF, hρ, DTDNF.depth, DTDNF.maxLeafWidth]
              exact ⟨by omega, by omega⟩
          | some b =>
              cases b
              · simp only [simplifyDTDNF, hρ]; exact ⟨by omega, hlo_ok.2⟩
              · simp only [simplifyDTDNF, hρ]; exact ⟨by omega, hhi_ok.2⟩
        simp [hbr] at hbad
      have hor := probEvent_or_le D_ρ
        (fun ρ => !(decide ((simplifyDTDNF r t lo ρ).depth ≤ D + t ∧
          (simplifyDTDNF r t lo ρ).maxLeafWidth ≤ w)))
        (fun ρ => !(decide ((simplifyDTDNF r t hi ρ).depth ≤ D + t ∧
          (simplifyDTDNF r t hi ρ).maxLeafWidth ≤ w)))
      simp only [DTDNF.leafCount, Nat.cast_add]
      linarith

/-- Apply `simplifyDTDNF r t · ρ` to every `leaf` gate of an `AWStageCirc n`. -/
def simplifyStageGate {n : Nat} (r t : Nat) (ρ : AWRestrict n) : AWStageGate n → AWStageGate n
  | .leaf T => .leaf (simplifyDTDNF r t T ρ)
  | .or ins => .or ins
  | .and ins => .and ins

/-- Apply `simplifyStageGate` across an `AWStageCirc n`. -/
def simplifyStageCirc {n : Nat} (r t : Nat) (C : AWStageCirc n) (ρ : AWRestrict n) : AWStageCirc n :=
  ⟨C.gates.map (simplifyStageGate r t ρ), C.output⟩

/-- `simplifyStageCirc` preserves exact restricted circuit evaluation for EVERY `ρ` and `x`. -/
theorem eval_simplifyStageCirc {n : Nat} (r t : Nat) (C : AWStageCirc n)
    (ρ : AWRestrict n) (x : Fin n → Bool) :
    (simplifyStageCirc r t C ρ).eval x = C.eval (applyRestrict ρ x) := by
  have hgen : ∀ (gs : List (AWStageGate n)) (acc : List Bool),
      evalAWStageGates x (gs.map (simplifyStageGate r t ρ)) acc =
        evalAWStageGates (applyRestrict ρ x) gs acc := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, evalAWStageGates, List.foldl_cons]
        have hg : (simplifyStageGate r t ρ g).eval x acc = g.eval (applyRestrict ρ x) acc := by
          cases g with
          | leaf T => exact eval_simplifyDTDNF r t ρ x T
          | or _ => rfl
          | and _ => rfl
        rw [hg]
        exact ih _
  unfold AWStageCirc.eval simplifyStageCirc
  rw [hgen]

/-- `simplifyStageCirc` preserves `WellFormed`, `gates.length`, and `stageDepth`. -/
theorem simplifyStageCirc_structural {n : Nat} (r t : Nat) (C : AWStageCirc n)
    (hWF : C.WellFormed) (ρ : AWRestrict n) :
    (simplifyStageCirc r t C ρ).WellFormed ∧
    (simplifyStageCirc r t C ρ).gates.length = C.gates.length ∧
    (simplifyStageCirc r t C ρ).stageDepth = C.stageDepth := by
  have hlen : (simplifyStageCirc r t C ρ).gates.length = C.gates.length := by
    simp [simplifyStageCirc]
  have hwf' : (simplifyStageCirc r t C ρ).WellFormed := by
    refine ⟨by simpa [simplifyStageCirc] using hWF.1, fun i => ?_⟩
    have hi : i.1 < C.gates.length := by simpa [simplifyStageCirc] using i.isLt
    have hgi := hWF.2 ⟨i.1, hi⟩
    simp only [simplifyStageCirc, List.getElem_map]
    cases hg : C.gates[i.1] <;> simp [simplifyStageGate, AWStageGate.valid, hg] at hgi ⊢
    · exact hgi
    · exact hgi
  have hdep : awStageDepths (C.gates.map (simplifyStageGate r t ρ)) = awStageDepths C.gates := by
    have hgen : ∀ (gs : List (AWStageGate n)) (ds : List Nat),
        (gs.map (simplifyStageGate r t ρ)).foldl (fun a g => a ++ [awStageGateDepth a g]) ds =
          gs.foldl (fun a g => a ++ [awStageGateDepth a g]) ds := by
      intro gs
      induction gs with
      | nil => intro ds; rfl
      | cons g gs ih =>
          intro ds
          simp only [List.map_cons, List.foldl_cons]
          have hg : awStageGateDepth ds (simplifyStageGate r t ρ g) = awStageGateDepth ds g := by
            cases g <;> rfl
          rw [hg]
          exact ih _
    exact hgen C.gates []
  exact ⟨hwf', hlen, by simp [AWStageCirc.stageDepth, simplifyStageCirc, hdep]⟩

/-- **Lifted `k`-Wise Stage-Circuit Simplification Bound (`aw85_kwise_stage_simplify`):**
Every staged circuit `C` of size `≤ S`, `maxTreeDepth ≤ D`, and `maxLeafWidth ≤ w + 1` simplifies
under any `k`-wise `R_{1/B}` restriction to `maxTreeDepth ≤ D + t` and `maxLeafWidth ≤ w` with
failure probability at most `S * 2 ^ D * ε_dnf`. -/
theorem aw85_kwise_stage_simplify {n B k r t w D S : Nat} (hB : 1 ≤ B)
    (D_ρ : Dist (AWRestrict n)) (hD : IsKWiseRestrict k B hB D_ρ)
    (hrw : r * (w + 1) ≤ k) (htk : t ≤ k)
    (C : AWStageCirc n) (hS : C.gates.length ≤ S)
    (hTD : C.maxTreeDepth ≤ D) (hLW : C.maxLeafWidth ≤ w + 1) :
    probEvent D_ρ (fun ρ =>
        !(decide ((simplifyStageCirc r t C ρ).maxTreeDepth ≤ D + t ∧
          (simplifyStageCirc r t C ρ).maxLeafWidth ≤ w))) ≤
      (S : ℚ) * ((2 : ℚ) ^ D) *
        ((1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (w + 1)) ^ r +
          (((r * (w + 1) : Nat) : ℚ) / (B : ℚ)) ^ t) := by
  set ε_dnf : ℚ :=
    (1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (w + 1)) ^ r +
      (((r * (w + 1) : Nat) : ℚ) / (B : ℚ)) ^ t
  have hε_nn : 0 ≤ ε_dnf := by
    have hBq : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
    have hp0 : (0 : ℚ) ≤ ((B : ℚ) - 1) / (2 * (B : ℚ)) := div_nonneg (by linarith) (by linarith)
    have hp1 : ((B : ℚ) - 1) / (2 * (B : ℚ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hpw : (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (w + 1) ≤ 1 := pow_le_one₀ hp0 hp1
    have h1 : 0 ≤ (1 - (((B : ℚ) - 1) / (2 * (B : ℚ))) ^ (w + 1)) ^ r := pow_nonneg (by linarith) r
    have h2 : (0 : ℚ) ≤ (((r * (w + 1) : Nat) : ℚ) / (B : ℚ)) ^ t := by positivity
    linarith
  -- Induction over the gate list `C.gates`.
  have hlist : ∀ (gs : List (AWStageGate n)),
      (gs.foldr (fun g acc => max (stageGateTreeDepth g) acc) 0 ≤ D) →
      (gs.foldr (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ w + 1) →
      probEvent D_ρ (fun ρ =>
          !(decide (
            ((gs.map (simplifyStageGate r t ρ)).foldr
              (fun g acc => max (stageGateTreeDepth g) acc) 0 ≤ D + t) ∧
            ((gs.map (simplifyStageGate r t ρ)).foldr
              (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ w)))) ≤
        (gs.length : ℚ) * ((2 : ℚ) ^ D) * ε_dnf := by
    intro gs
    induction gs with
    | nil =>
        intro _ _
        have hpe0 : probEvent D_ρ (fun _ => false) = 0 := by unfold probEvent; simp
        simp [hpe0]
    | cons g gs ih =>
        intro hgd hgw
        cases g with
        | leaf T =>
            simp only [List.foldr_cons, stageGateTreeDepth, stageGateLeafWidth, max_le_iff] at hgd hgw
            have hT := aw85_kwise_dtdnf_simplify hB D_ρ hD hrw htk T D hgd.1 hgw.1
            have hleaf_le : (T.leafCount : ℚ) ≤ (2 : ℚ) ^ D := by
              have h1 : T.leafCount ≤ 2 ^ D :=
                le_trans (DTDNF.leafCount_le_two_pow_depth T)
                  (Nat.pow_le_pow_right (by omega) hgd.1)
              exact_mod_cast h1
            have hT' :
                probEvent D_ρ (fun ρ =>
                    !(decide ((simplifyDTDNF r t T ρ).depth ≤ D + t ∧
                      (simplifyDTDNF r t T ρ).maxLeafWidth ≤ w))) ≤
                  ((2 : ℚ) ^ D) * ε_dnf :=
              le_trans hT (mul_le_mul_of_nonneg_right hleaf_le hε_nn)
            have hrest := ih hgd.2 hgw.2
            have hmono :
                probEvent D_ρ (fun ρ =>
                    !(decide (
                      (((AWStageGate.leaf T :: gs).map (simplifyStageGate r t ρ)).foldr
                        (fun g acc => max (stageGateTreeDepth g) acc) 0 ≤ D + t) ∧
                      (((AWStageGate.leaf T :: gs).map (simplifyStageGate r t ρ)).foldr
                        (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ w)))) ≤
                  probEvent D_ρ (fun ρ =>
                    !(decide ((simplifyDTDNF r t T ρ).depth ≤ D + t ∧
                      (simplifyDTDNF r t T ρ).maxLeafWidth ≤ w)) ||
                    !(decide (
                      ((gs.map (simplifyStageGate r t ρ)).foldr
                        (fun g acc => max (stageGateTreeDepth g) acc) 0 ≤ D + t) ∧
                      ((gs.map (simplifyStageGate r t ρ)).foldr
                        (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ w)))) := by
              refine probEvent_mono D_ρ fun ρ hbad => ?_
              by_contra hno
              simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
                not_not] at hno
              have hgood :
                  (((AWStageGate.leaf T :: gs).map (simplifyStageGate r t ρ)).foldr
                    (fun g acc => max (stageGateTreeDepth g) acc) 0 ≤ D + t) ∧
                  (((AWStageGate.leaf T :: gs).map (simplifyStageGate r t ρ)).foldr
                    (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ w) := by
                simp only [List.map_cons, simplifyStageGate, List.foldr_cons, stageGateTreeDepth,
                  stageGateLeafWidth, max_le_iff]
                exact ⟨⟨hno.1.1, hno.2.1⟩, ⟨hno.1.2, hno.2.2⟩⟩
              have hdec : decide
                  ((((AWStageGate.leaf T :: gs).map (simplifyStageGate r t ρ)).foldr
                      (fun g acc => max (stageGateTreeDepth g) acc) 0 ≤ D + t) ∧
                    (((AWStageGate.leaf T :: gs).map (simplifyStageGate r t ρ)).foldr
                      (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ w)) = true :=
                decide_eq_true hgood
              rw [hdec] at hbad
              cases hbad
            have hor := probEvent_or_le D_ρ
              (fun ρ => !(decide ((simplifyDTDNF r t T ρ).depth ≤ D + t ∧
                (simplifyDTDNF r t T ρ).maxLeafWidth ≤ w)))
              (fun ρ => !(decide (
                ((gs.map (simplifyStageGate r t ρ)).foldr
                  (fun g acc => max (stageGateTreeDepth g) acc) 0 ≤ D + t) ∧
                ((gs.map (simplifyStageGate r t ρ)).foldr
                  (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ w))))
            have hring : ((gs.length : ℚ) + 1) * ((2 : ℚ) ^ D) * ε_dnf =
                ((2 : ℚ) ^ D) * ε_dnf + (gs.length : ℚ) * ((2 : ℚ) ^ D) * ε_dnf := by ring
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
        | or ins | and ins =>
            have hgd' : gs.foldr (fun g acc => max (stageGateTreeDepth g) acc) 0 ≤ D := by
              simpa [List.foldr_cons, stageGateTreeDepth] using hgd
            have hgw' : gs.foldr (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ w + 1 := by
              simpa [List.foldr_cons, stageGateLeafWidth] using hgw
            have hrest := ih hgd' hgw'
            have hstep_nn : 0 ≤ ((2 : ℚ) ^ D) * ε_dnf := mul_nonneg (by positivity) hε_nn
            have hring : ((gs.length : ℚ) + 1) * ((2 : ℚ) ^ D) * ε_dnf =
                (gs.length : ℚ) * ((2 : ℚ) ^ D) * ε_dnf + ((2 : ℚ) ^ D) * ε_dnf := by ring
            have h0d : stageGateTreeDepth (.or ins : AWStageGate n) = 0 ∧
                stageGateTreeDepth (.and ins : AWStageGate n) = 0 := ⟨rfl, rfl⟩
            have h0w : stageGateLeafWidth (.or ins : AWStageGate n) = 0 ∧
                stageGateLeafWidth (.and ins : AWStageGate n) = 0 := ⟨rfl, rfl⟩
            simp only [List.map_cons, simplifyStageGate, List.foldr_cons, h0d.1, h0d.2, h0w.1,
              h0w.2, Nat.zero_max, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
  have h1 := hlist C.gates hTD hLW
  have hSq : (C.gates.length : ℚ) ≤ (S : ℚ) := by exact_mod_cast hS
  have hprod_nn : 0 ≤ ((2 : ℚ) ^ D) * ε_dnf := mul_nonneg (by positivity) hε_nn
  calc
    probEvent D_ρ (fun ρ =>
        !(decide ((simplifyStageCirc r t C ρ).maxTreeDepth ≤ D + t ∧
          (simplifyStageCirc r t C ρ).maxLeafWidth ≤ w)))
        ≤ (C.gates.length : ℚ) * ((2 : ℚ) ^ D) * ε_dnf := h1
    _ ≤ (S : ℚ) * ((2 : ℚ) ^ D) * ε_dnf := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right hSq hprod_nn

/-- Extract the underlying `AWDT n` of a `leaf` gate, returning `none` for `or`/`and` gates. -/
def stageGateToDT? {n : Nat} : AWStageGate n → Option (AWDT n)
  | .leaf T => some T.toAWDT
  | .or _ | .and _ => none

/-- Zero-error layer-merge step on a single gate given the original gate list `gs`:
converts every `leaf T` to a flat `(0, D)`-`DTDNF` (`dtToDNF T.toAWDT`), and merges every `or`/`and`
gate whose inputs are ALL `leaf` gates into a single width-`≤ D` `SignedDNF` leaf! -/
def mergeStageGate {n : Nat} (gs : List (AWStageGate n)) : AWStageGate n → AWStageGate n
  | .leaf T => .leaf (.leaf ⟨false, dtToDNF T.toAWDT⟩)
  | .or ins =>
      if ins.all (fun i => (gs[i]?.bind stageGateToDT?).isSome) then
        let merged := ins.flatMap (fun i =>
          match gs[i]?.bind stageGateToDT? with
          | some T => dtToDNF T
          | none => [])
        .leaf (.leaf ⟨false, merged⟩)
      else .or ins
  | .and ins =>
      if ins.all (fun i => (gs[i]?.bind stageGateToDT?).isSome) then
        let merged := ins.flatMap (fun i =>
          match gs[i]?.bind stageGateToDT? with
          | some T => dtToDNF T.neg
          | none => [])
        .leaf (.leaf ⟨true, merged⟩)
      else .and ins

/-- Zero-error layer merge on an `AWStageCirc n` with `maxLeafWidth = 0`. -/
def mergeZeroWidthStage {n : Nat} (C : AWStageCirc n) : AWStageCirc n :=
  ⟨C.gates.map (mergeStageGate C.gates), C.output⟩

/-- `mergeZeroWidthStage` preserves exact circuit evaluation whenever `C.WellFormed` and
`C.maxLeafWidth = 0`. -/
theorem eval_mergeZeroWidthStage {n : Nat} (C : AWStageCirc n)
    (hWF : C.WellFormed) (hLW : C.maxLeafWidth = 0) (x : Fin n → Bool) :
    (mergeZeroWidthStage C).eval x = C.eval x := by
  have hlist_any_congr : ∀ {α : Type} (l : List α) (p q : α → Bool),
      (∀ a ∈ l, p a = q a) → l.any p = l.any q := by
    intro α l p q h
    induction l with
    | nil => rfl
    | cons a as ih =>
        simp only [List.any_cons, h a List.mem_cons_self,
          ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
  have hleafW : ∀ (i : Nat) (hi : i < C.gates.length) (T : DTDNF n),
      C.gates[i] = .leaf T → T.maxLeafWidth = 0 := by
    intro i hi T hT
    have hmem : AWStageGate.leaf T ∈ C.gates := hT ▸ List.getElem_mem hi
    have h0 : C.gates.foldr (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ 0 := by
      exact Nat.le_of_eq hLW
    have hle := (foldr_max_le_iff C.gates stageGateLeafWidth 0).mp h0 (.leaf T) hmem
    simp only [stageGateLeafWidth] at hle
    omega
  -- Prove by prefix induction that every gate `i < C.gates.length` evaluates identically!
  have hprefix : ∀ (k : Nat) (hk : k ≤ C.gates.length),
      evalAWStageGates x ((C.gates.take k).map (mergeStageGate C.gates)) [] =
        evalAWStageGates x (C.gates.take k) [] := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hklt : k < C.gates.length := by omega
        have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]] :=
          List.take_succ_eq_append_getElem hklt
        rw [htake, List.map_append, List.map_singleton]
        have hih := ih (by omega)
        unfold evalAWStageGates at hih ⊢
        rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_cons, List.foldl_nil, hih]
        congr 2
        set prev := (C.gates.take k).foldl (fun acc g => acc ++ [g.eval x acc]) []
        have hprev_at : ∀ (j : Nat) (hj : j < k), prev.getD j false =
            (C.gates[j]'(lt_trans hj hklt)).eval x (evalAWStageGates x (C.gates.take j) []) := by
          intro j hj
          dsimp only [prev]
          have h1 := getD_foldl_snoc_at (fun a (g : AWStageGate n) => g.eval x a) false
            (C.gates.take k) [] j (by rw [List.length_take]; omega)
          simp only [List.length_nil, zero_add, List.getElem_take, List.take_take,
            Nat.min_eq_left (le_of_lt hj)] at h1
          exact h1
        have hvalid := hWF.2 ⟨k, hklt⟩
        cases hgk : C.gates[k] with
        | leaf T =>
            have hTw : T.maxLeafWidth = 0 := hleafW k hklt T hgk
            simp only [mergeStageGate, AWStageGate.eval, DTDNF.eval, SignedDNF.eval,
              Bool.false_xor, eval_dtToDNF, DTDNF.eval_toAWDT T hTw x]
        | or ins =>
            simp only [hgk, AWStageGate.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
            simp only [mergeStageGate]
            by_cases hall : ins.all (fun i => (C.gates[i]?.bind stageGateToDT?).isSome) = true
            · simp only [hall, ↓reduceIte, AWStageGate.eval, DTDNF.eval, SignedDNF.eval,
                Bool.false_xor, AWDNF.eval, List.any_flatMap]
              refine hlist_any_congr ins _ _ fun i hi => ?_
              have hilt : i < k := hvalid i hi
              have hil : i < C.gates.length := by omega
              have hsome := List.all_eq_true.mp hall i hi
              rw [List.getElem?_eq_getElem hil] at hsome ⊢
              cases hgi : C.gates[i] with
              | leaf T =>
                  have hTw : T.maxLeafWidth = 0 := hleafW i hil T hgi
                  simp only [Option.bind_some, stageGateToDT?]
                  change (dtToDNF T.toAWDT).eval x = prev.getD i false
                  rw [eval_dtToDNF, DTDNF.eval_toAWDT T hTw x, hprev_at i hilt]
                  simp [hgi, AWStageGate.eval]
              | or _ => simp [hgi, stageGateToDT?] at hsome
              | and _ => simp [hgi, stageGateToDT?] at hsome
            · simp only [hall, Bool.false_eq_true, ↓reduceIte, AWStageGate.eval]
        | and ins =>
            simp only [hgk, AWStageGate.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
            simp only [mergeStageGate]
            by_cases hall : ins.all (fun i => (C.gates[i]?.bind stageGateToDT?).isSome) = true
            · simp only [hall, ↓reduceIte, AWStageGate.eval, DTDNF.eval, SignedDNF.eval,
                Bool.true_xor, AWDNF.eval, List.any_flatMap]
              have hdemorgan : ∀ (l : List Nat) (p : Nat → Bool),
                  (!(l.any (fun i => !(p i)))) = l.all p := by
                intro l p
                induction l with
                | nil => simp
                | cons a as ihl =>
                    simp only [List.any_cons, List.all_cons]
                    cases hpa : p a <;> simp [ihl]
              rw [← hdemorgan ins (fun i => prev.getD i false)]
              congr 1
              refine hlist_any_congr ins _ _ fun i hi => ?_
              have hilt : i < k := hvalid i hi
              have hil : i < C.gates.length := by omega
              have hsome := List.all_eq_true.mp hall i hi
              rw [List.getElem?_eq_getElem hil] at hsome ⊢
              cases hgi : C.gates[i] with
              | leaf T =>
                  have hTw : T.maxLeafWidth = 0 := hleafW i hil T hgi
                  simp only [Option.bind_some, stageGateToDT?]
                  change (dtToDNF T.toAWDT.neg).eval x = !(prev.getD i false)
                  rw [eval_dtToDNF, AWDT.eval_neg, DTDNF.eval_toAWDT T hTw x, hprev_at i hilt]
                  simp [hgi, AWStageGate.eval]
              | or _ => simp [hgi, stageGateToDT?] at hsome
              | and _ => simp [hgi, stageGateToDT?] at hsome
            · simp only [hall, Bool.false_eq_true, ↓reduceIte, AWStageGate.eval]
  have hfull := hprefix C.gates.length le_rfl
  simp only [List.take_length] at hfull
  unfold AWStageCirc.eval mergeZeroWidthStage
  rw [hfull]

/-- Structural properties of `mergeZeroWidthStage C`: preserves `WellFormed` and `gates.length`,
drops `stageDepth` by `1`, resets `maxTreeDepth = 0`, and bounds `maxLeafWidth ≤ D`. -/
theorem mergeZeroWidthStage_props {n D : Nat} (C : AWStageCirc n)
    (hWF : C.WellFormed) (hTD : C.maxTreeDepth ≤ D) :
    (mergeZeroWidthStage C).WellFormed ∧
    (mergeZeroWidthStage C).gates.length = C.gates.length ∧
    (mergeZeroWidthStage C).stageDepth ≤ C.stageDepth - 1 ∧
    (mergeZeroWidthStage C).maxTreeDepth = 0 ∧
    (mergeZeroWidthStage C).maxLeafWidth ≤ D := by
  have hlen : (mergeZeroWidthStage C).gates.length = C.gates.length := by
    simp [mergeZeroWidthStage]
  have hwf' : (mergeZeroWidthStage C).WellFormed := by
    refine ⟨by simpa [mergeZeroWidthStage] using hWF.1, fun i => ?_⟩
    have hi : i.1 < C.gates.length := by simpa [mergeZeroWidthStage] using i.isLt
    have hgi := hWF.2 ⟨i.1, hi⟩
    simp only [mergeZeroWidthStage, List.getElem_map]
    cases hg : C.gates[i.1] <;> simp only [hg] at hgi <;> simp only [mergeStageGate]
    · rfl
    · split_ifs <;> [rfl; exact hgi]
    · split_ifs <;> [rfl; exact hgi]
  -- Gate-wise tree depth bound from `hTD`.
  have hmem_le_foldr : ∀ {α : Type} (l : List α) (f : α → Nat) (a : α),
      a ∈ l → f a ≤ l.foldr (fun x acc => max (f x) acc) 0 := by
    intro α l f a ha
    exact (foldr_max_le_iff l f _).mp le_rfl a ha
  have hleafD : ∀ (i : Nat) (hi : i < C.gates.length) (T : DTDNF n),
      C.gates[i] = .leaf T → T.depth ≤ D := fun i hi T hT =>
    (foldr_max_le_iff C.gates stageGateTreeDepth D).mp hTD (.leaf T) (hT ▸ List.getElem_mem hi)
  have hmt0 : (mergeZeroWidthStage C).maxTreeDepth = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold AWStageCirc.maxTreeDepth mergeZeroWidthStage
    rw [foldr_max_le_iff]
    intro g hg
    obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
    cases g₀ <;> simp only [mergeStageGate]
    · rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
  have hmerged_width : ∀ (ins : List Nat) (neg : Bool),
      ins.all (fun i => (C.gates[i]?.bind stageGateToDT?).isSome) = true →
      AWDNF.width (ins.flatMap fun i => match C.gates[i]?.bind stageGateToDT? with
        | some T => dtToDNF (if neg then T.neg else T) | none => []) ≤ D := by
    intro ins neg hall
    rw [AWDNF.width_le_iff]
    intro u hu
    obtain ⟨i, hi, hu'⟩ := List.mem_flatMap.mp hu
    have hsome := List.all_eq_true.mp hall i hi
    cases hgi : C.gates[i]? with
    | none => simp [hgi] at hsome
    | some g' =>
        have hil : i < C.gates.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hgi; simp at hgi
        have hgi' : C.gates[i] = g' := Option.some.inj (by rwa [List.getElem?_eq_getElem hil] at hgi)
        rw [hgi] at hu' hsome
        cases g' with
        | leaf T =>
            simp only [Option.bind_some, stageGateToDT?] at hu'
            refine le_trans (AWDNF.length_le_width _ hu') (le_trans (width_dtToDNF_le _) ?_)
            cases neg <;> simp [AWDT.depth_neg, DTDNF.depth_toAWDT, hleafD i hil T hgi']
        | or _ | and _ => simp [stageGateToDT?] at hsome
  have hlw : (mergeZeroWidthStage C).maxLeafWidth ≤ D := by
    unfold AWStageCirc.maxLeafWidth mergeZeroWidthStage
    rw [foldr_max_le_iff]
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    obtain ⟨idx, hidx, hgeq⟩ := List.mem_iff_getElem.mp hg₀
    cases g₀ with
    | leaf T =>
        simp only [mergeStageGate, stageGateLeafWidth, DTDNF.maxLeafWidth]
        exact le_trans (width_dtToDNF_le T.toAWDT) (by rw [DTDNF.depth_toAWDT]; exact hleafD idx hidx T hgeq)
    | or ins =>
        simp only [mergeStageGate]
        split_ifs with hall
        · exact hmerged_width ins false hall
        · exact Nat.zero_le D
    | and ins =>
        simp only [mergeStageGate]
        split_ifs with hall
        · exact hmerged_width ins true hall
        · exact Nat.zero_le D
  -- Finally, prove gate-by-gate that `newDepth i ≤ oldDepth i - 1`!
  have hdep_at : ∀ (k : Nat) (hk : k < C.gates.length),
      (awStageDepths ((mergeZeroWidthStage C).gates)).getD k 0 ≤
        (awStageDepths C.gates).getD k 0 - 1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk
        have hnew : (awStageDepths ((mergeZeroWidthStage C).gates)).getD k 0 =
            awStageGateDepth (awStageDepths (((mergeZeroWidthStage C).gates).take k))
              ((mergeZeroWidthStage C).gates[k]'(hlen.symm ▸ hk)) := by
          simpa [awStageDepths] using
            getD_foldl_snoc_at (fun ds g => awStageGateDepth ds g) 0
              (mergeZeroWidthStage C).gates [] k (hlen.symm ▸ hk)
        have hold : (awStageDepths C.gates).getD k 0 =
            awStageGateDepth (awStageDepths (C.gates.take k)) C.gates[k] := by
          simpa [awStageDepths] using
            getD_foldl_snoc_at (fun ds g => awStageGateDepth ds g) 0 C.gates [] k hk
        rw [hnew, hold]
        have hpref : ∀ (gs : List (AWStageGate n)) (j : Nat), j < k → k ≤ gs.length →
            (awStageDepths (gs.take k)).getD j 0 = (awStageDepths gs).getD j 0 := by
          intro gs j hj hkl
          conv_rhs => rw [← List.take_append_drop k gs]
          unfold awStageDepths; rw [List.foldl_append]; symm
          apply getD_foldl_snoc_prefix
          rw [length_foldl_snoc, List.length_nil, zero_add, List.length_take]; omega
        have hvalid := hWF.2 ⟨k, hk⟩
        have hpos_of_nonleaf : ∀ j < C.gates.length, (C.gates[j]?.bind stageGateToDT?).isSome = false →
            1 ≤ (awStageDepths C.gates).getD j 0 := by
          intro j hj hns
          have hdj : (awStageDepths C.gates).getD j 0 =
              awStageGateDepth (awStageDepths (C.gates.take j)) C.gates[j] := by
            simpa [awStageDepths] using
              getD_foldl_snoc_at (fun ds g => awStageGateDepth ds g) 0 C.gates [] j hj
          rw [hdj]; rw [List.getElem?_eq_getElem hj] at hns
          cases hgj : C.gates[j] with
          | leaf T => simp [hgj, stageGateToDT?] at hns
          | or _ | and _ => simp [awStageGateDepth]
        simp only [mergeZeroWidthStage, List.getElem_map]
        cases hgk : C.gates[k] with
        | leaf T => simp [mergeStageGate, awStageGateDepth]
        | or ins | and ins =>
            simp only [hgk, AWStageGate.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
            simp only [mergeStageGate]
            split_ifs with hall
            · simp [awStageGateDepth]
            · have hex : ∃ j₀ ∈ ins, (C.gates[j₀]?.bind stageGateToDT?).isSome = false := by
                by_contra hno; push Not at hno
                apply hall; refine List.all_eq_true.mpr fun j hj => ?_
                cases hs : (C.gates[j]?.bind stageGateToDT?).isSome
                · exact absurd hs (hno j hj)
                · rfl
              obtain ⟨j₀, hj₀mem, hj₀ns⟩ := hex
              have hj₀lt : j₀ < k := hvalid j₀ hj₀mem
              have hj₀pos : 1 ≤ (awStageDepths C.gates).getD j₀ 0 :=
                hpos_of_nonleaf j₀ (by omega) hj₀ns
              have hold_ge : 1 ≤ ins.foldr (fun i acc =>
                  max ((awStageDepths (C.gates.take k)).getD i 0) acc) 0 := by
                have h1 := hmem_le_foldr ins (fun i => (awStageDepths (C.gates.take k)).getD i 0) j₀ hj₀mem
                rw [hpref C.gates j₀ hj₀lt (by omega)] at h1; omega
              simp only [awStageGateDepth, Nat.add_sub_cancel_left]
              have hle_each :
                  ins.foldr (fun i acc =>
                      max ((awStageDepths (((mergeZeroWidthStage C).gates).take k)).getD i 0) acc) 0 ≤
                    ins.foldr (fun i acc => max ((awStageDepths (C.gates.take k)).getD i 0) acc) 0 - 1 := by
                rw [foldr_max_le_iff]
                intro i hi
                have hilt : i < k := hvalid i hi
                rw [hpref (mergeZeroWidthStage C).gates i hilt (by rw [hlen]; omega)]
                have hih := ih i hilt (by omega)
                have h2 := hmem_le_foldr ins (fun j => (awStageDepths (C.gates.take k)).getD j 0) i hi
                rw [hpref C.gates i hilt (by omega)] at h2; omega
              dsimp only [mergeZeroWidthStage] at hle_each
              omega
  have hdepth_le : (mergeZeroWidthStage C).stageDepth ≤ C.stageDepth - 1 := by
    unfold AWStageCirc.stageDepth
    rw [foldr_max_le_iff]
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    have hkl : k < C.gates.length := by rw [length_awStageDepths, hlen] at hk; exact hk
    have hget : (awStageDepths (mergeZeroWidthStage C).gates)[k] =
        (awStageDepths (mergeZeroWidthStage C).gates).getD k 0 := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hget]
    have h1 := hdep_at k hkl
    have hkl' : k < (awStageDepths C.gates).length := by rw [length_awStageDepths]; exact hkl
    have hmem_old : (awStageDepths C.gates).getD k 0 ∈ awStageDepths C.gates := by
      rw [show (awStageDepths C.gates).getD k 0 = (awStageDepths C.gates)[k] by
        simp [List.getD_eq_getElem?_getD, hkl']]
      exact List.getElem_mem hkl'
    have h2 : (awStageDepths C.gates).getD k 0 ≤ (awStageDepths C.gates).foldr max 0 :=
      hmem_le_foldr (awStageDepths C.gates) id _ hmem_old
    omega
  exact ⟨hwf', hlen, hdepth_le, hmt0, hlw⟩

/-- Whenever `C.WellFormed`, `C.stageDepth = 0`, `C.maxLeafWidth = 0`, and `C.maxTreeDepth ≤ D`,
the circuit `C` evaluates identically to a single `AWDT n` of depth `≤ D`. -/
theorem stageCirc_depth_zero_to_dt {n D : Nat} (C : AWStageCirc n)
    (hWF : C.WellFormed) (hd0 : C.stageDepth = 0)
    (hTD : C.maxTreeDepth ≤ D) (hLW : C.maxLeafWidth = 0) :
    ∃ T : AWDT n, T.depth ≤ D ∧ ∀ x : Fin n → Bool, T.eval x = C.eval x := by
  have hout := hWF.1
  have hdep_out : (awStageDepths C.gates).getD C.output 0 = 0 := by
    have hkl : C.output < (awStageDepths C.gates).length := by rw [length_awStageDepths]; exact hout
    have hmem : (awStageDepths C.gates).getD C.output 0 ∈ awStageDepths C.gates := by
      rw [show (awStageDepths C.gates).getD C.output 0 = (awStageDepths C.gates)[C.output] by
        simp [List.getD_eq_getElem?_getD, hkl]]
      exact List.getElem_mem hkl
    have hle : (awStageDepths C.gates).getD C.output 0 ≤ C.stageDepth :=
      (foldr_max_le_iff (awStageDepths C.gates) id _).mp le_rfl _ hmem
    omega
  have hgate_dep : (awStageDepths C.gates).getD C.output 0 =
      awStageGateDepth (awStageDepths (C.gates.take C.output)) C.gates[C.output] := by
    simpa [awStageDepths] using
      getD_foldl_snoc_at (fun ds g => awStageGateDepth ds g) 0 C.gates [] C.output hout
  rw [hgate_dep] at hdep_out
  cases hgo : C.gates[C.output] with
  | or _ => simp [hgo, awStageGateDepth] at hdep_out
  | and _ => simp [hgo, awStageGateDepth] at hdep_out
  | leaf T =>
      have hmem : AWStageGate.leaf T ∈ C.gates := hgo ▸ List.getElem_mem hout
      have hTd : T.depth ≤ D :=
        (foldr_max_le_iff C.gates stageGateTreeDepth D).mp hTD (.leaf T) hmem
      have hTw : T.maxLeafWidth = 0 := by
        have h0 : C.gates.foldr (fun g acc => max (stageGateLeafWidth g) acc) 0 ≤ 0 := Nat.le_of_eq hLW
        have hle := (foldr_max_le_iff C.gates stageGateLeafWidth 0).mp h0 (.leaf T) hmem
        simp only [stageGateLeafWidth] at hle
        omega
      refine ⟨T.toAWDT, by rw [DTDNF.depth_toAWDT]; exact hTd, fun x => ?_⟩
      rw [DTDNF.eval_toAWDT T hTw x]
      unfold AWStageCirc.eval evalAWStageGates
      have hval := getD_foldl_snoc_at (fun acc (g : AWStageGate n) => g.eval x acc) false
        C.gates [] C.output hout
      simp only [List.length_nil, zero_add, hgo, AWStageGate.eval] at hval
      exact hval.symm

end StageLiftingAndMerge

/-! ## Section 4: Computable Iterated Block-Hybrid PRG (`iterPRG`) -/

section IteratedPRG

/-- Parameters for one block-hybrid restriction stage: `B = 2 ^ b` blocks, `k`-wise independence,
and simplification parameters `(r, t)`. -/
structure AWStageParam where
  -- Log₂ of the block count (`B = 2 ^ b`).
  b : Nat
  -- Independence parameter `k` for the block hash `h : Fin n → Fin (2 ^ b)`.
  k : Nat
  -- Disjoint-term threshold `r`.
  r : Nat
  -- Live-variable query threshold `t`.
  t : Nat
  deriving DecidableEq

/-- Exact seed bit-length of `iterPRG n k_leaf ps`. -/
def iterPRGSeedLen (n k_leaf : Nat) : List AWStageParam → Nat
  | [] => k_leaf * gf2FieldDeg n
  | p :: ps => p.k * blockHashDeg n p.b + 2 ^ p.b * iterPRGSeedLen n k_leaf ps

/-- Structured seed type matching `iterPRGSeedLen n k_leaf ps`. -/
def IterSeed (n k_leaf : Nat) : List AWStageParam → Type
  | [] => Fin k_leaf → GF2 (gf2FieldDeg n)
  | p :: ps => (Fin p.k → GF2 (blockHashDeg n p.b)) × (Fin (2 ^ p.b) → IterSeed n k_leaf ps)

/-- Computable `Fintype` instance for `IterSeed n k_leaf ps`. -/
@[instance_reducible]
def instFintypeIterSeed (n k_leaf : Nat) : (ps : List AWStageParam) → Fintype (IterSeed n k_leaf ps)
  | [] => inferInstanceAs (Fintype (Fin k_leaf → GF2 (gf2FieldDeg n)))
  | p :: ps =>
      letI : Fintype (IterSeed n k_leaf ps) := instFintypeIterSeed n k_leaf ps
      inferInstanceAs (Fintype ((Fin p.k → GF2 (blockHashDeg n p.b)) ×
        (Fin (2 ^ p.b) → IterSeed n k_leaf ps)))

attribute [instance] instFintypeIterSeed

/-- Computable `DecidableEq` instance for `IterSeed n k_leaf ps`. -/
@[instance_reducible]
def instDecidableEqIterSeed (n k_leaf : Nat) :
    (ps : List AWStageParam) → DecidableEq (IterSeed n k_leaf ps)
  | [] => inferInstanceAs (DecidableEq (Fin k_leaf → GF2 (gf2FieldDeg n)))
  | p :: ps =>
      letI : DecidableEq (IterSeed n k_leaf ps) := instDecidableEqIterSeed n k_leaf ps
      inferInstanceAs (DecidableEq ((Fin p.k → GF2 (blockHashDeg n p.b)) ×
        (Fin (2 ^ p.b) → IterSeed n k_leaf ps)))

attribute [instance] instDecidableEqIterSeed

/-- Nonemptiness of `IterSeed n k_leaf ps`. -/
theorem instNonemptyIterSeed (n k_leaf : Nat) : (ps : List AWStageParam) → Nonempty (IterSeed n k_leaf ps)
  | [] => ⟨fun _ _ => 0⟩
  | _ :: ps =>
      ⟨(fun _ _ => 0, fun _ => Classical.choice (instNonemptyIterSeed n k_leaf ps))⟩

attribute [instance] instNonemptyIterSeed

/-- Computable bijection decoding flat seed bits `Fin (iterPRGSeedLen n k_leaf ps) → Bool` into
`IterSeed n k_leaf ps`. -/
def equivIterSeed (n k_leaf : Nat) :
    (ps : List AWStageParam) → (Fin (iterPRGSeedLen n k_leaf ps) → Bool) ≃ IterSeed n k_leaf ps
  | [] => equivBitsToGF2Vec k_leaf (gf2FieldDeg n)
  | p :: ps =>
      (equivFinAdd (p.k * blockHashDeg n p.b) (2 ^ p.b * iterPRGSeedLen n k_leaf ps)).trans
        (Equiv.prodCongr
          (equivBitsToGF2Vec p.k (blockHashDeg n p.b))
          ((equivFinMul (2 ^ p.b) (iterPRGSeedLen n k_leaf ps)).trans
            (Equiv.piCongrRight fun _ => equivIterSeed n k_leaf ps)))

/-- Computable structured evaluation of the recursive Ajtai–Wigderson block-hybrid PRG. -/
def iterPRGStruct (n k_leaf : Nat) :
    (ps : List AWStageParam) → IterSeed n k_leaf ps → (Fin n → Bool)
  | [], a => polyKWiseBoolGen n k_leaf a
  | p :: ps, (a_h, subs) =>
      fun i => iterPRGStruct n k_leaf ps (subs (polyKWiseBlockHash n p.k p.b a_h i)) i

/-- Computable bitstring-seeded Ajtai–Wigderson iterated block-hybrid PRG
`(Fin (iterPRGSeedLen n k_leaf ps) → Bool) → (Fin n → Bool)`. -/
def iterPRG (n k_leaf : Nat) (ps : List AWStageParam)
    (seed : Fin (iterPRGSeedLen n k_leaf ps) → Bool) : Fin n → Bool :=
  iterPRGStruct n k_leaf ps (equivIterSeed n k_leaf ps seed)

/-- Output distribution of `iterPRG n k_leaf ps` under uniformly random seed bits. -/
def iterPRGDist (n k_leaf : Nat) (ps : List AWStageParam) : Dist (Fin n → Bool) :=
  mapDist (iterPRG n k_leaf ps) (unifDist (Fin (iterPRGSeedLen n k_leaf ps) → Bool))

/-- `iterPRGDist` equals the pushforward of `unifDist (IterSeed n k_leaf ps)` under
`iterPRGStruct`. -/
theorem iterPRGDist_eq_struct (n k_leaf : Nat) (ps : List AWStageParam) :
    iterPRGDist n k_leaf ps = mapDist (iterPRGStruct n k_leaf ps) (unifDist (IterSeed n k_leaf ps)) := by
  unfold iterPRGDist iterPRG
  have hcomp :
      mapDist (fun s => iterPRGStruct n k_leaf ps (equivIterSeed n k_leaf ps s))
        (unifDist (Fin (iterPRGSeedLen n k_leaf ps) → Bool)) =
        mapDist (iterPRGStruct n k_leaf ps)
          (mapDist (equivIterSeed n k_leaf ps) (unifDist (Fin (iterPRGSeedLen n k_leaf ps) → Bool))) := by
    rw [mapDist_comp]
  rw [hcomp, mapDist_unif_of_bijective _ (equivIterSeed n k_leaf ps).bijective]

/-- Exact one-stage recursive distribution equation for `iterPRGDist n k_leaf (p :: ps)`. -/
theorem iterPRGDist_cons (n k_leaf : Nat) (p : AWStageParam) (ps : List AWStageParam) :
    iterPRGDist n k_leaf (p :: ps) =
      mapDist (fun pr : (Fin n → Fin (2 ^ p.b)) × (Fin (2 ^ p.b) → Fin n → Bool) =>
        fun i : Fin n => pr.2 (pr.1 i) i)
        (prodDist (polyKWiseBlockHashDist n p.k p.b)
          (piDist (fun _ : Fin (2 ^ p.b) => iterPRGDist n k_leaf ps))) := by
  rw [iterPRGDist_eq_struct]
  have hunif :
      unifDist (IterSeed n k_leaf (p :: ps)) =
        prodDist (unifDist (Fin p.k → GF2 (blockHashDeg n p.b)))
          (piDist (fun _ : Fin (2 ^ p.b) => unifDist (IterSeed n k_leaf ps))) := by
    change unifDist ((Fin p.k → GF2 (blockHashDeg n p.b)) ×
      (Fin (2 ^ p.b) → IterSeed n k_leaf ps)) = _
    rw [← prodDist_unif, piDist_unif]
  rw [hunif]
  have hpush_prod :
      prodDist (polyKWiseBlockHashDist n p.k p.b)
        (piDist (fun _ : Fin (2 ^ p.b) => iterPRGDist n k_leaf ps)) =
      mapDist (fun pr : (Fin p.k → GF2 (blockHashDeg n p.b)) ×
          (Fin (2 ^ p.b) → IterSeed n k_leaf ps) =>
        (polyKWiseBlockHash n p.k p.b pr.1,
          fun b => iterPRGStruct n k_leaf ps (pr.2 b)))
        (prodDist (unifDist (Fin p.k → GF2 (blockHashDeg n p.b)))
          (piDist (fun _ : Fin (2 ^ p.b) => unifDist (IterSeed n k_leaf ps)))) := by
    unfold polyKWiseBlockHashDist
    simp_rw [iterPRGDist_eq_struct n k_leaf ps]
    rw [← mapDist_piDist]
    ext ⟨h, ys⟩
    simp only [prodDist, mapDist]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin p.k → GF2 (blockHashDeg n p.b),
        (∑ subs : Fin (2 ^ p.b) → IterSeed n k_leaf ps,
            if (polyKWiseBlockHash n p.k p.b a, fun b => iterPRGStruct n k_leaf ps (subs b)) = (h, ys)
            then (unifDist (Fin p.k → GF2 (blockHashDeg n p.b))).p a *
              (piDist (fun _ : Fin (2 ^ p.b) => unifDist (IterSeed n k_leaf ps))).p subs
            else 0) =
          (if polyKWiseBlockHash n p.k p.b a = h then
              (unifDist (Fin p.k → GF2 (blockHashDeg n p.b))).p a else 0) *
            (∑ subs : Fin (2 ^ p.b) → IterSeed n k_leaf ps,
              if (fun b => iterPRGStruct n k_leaf ps (subs b)) = ys then
                (piDist (fun _ : Fin (2 ^ p.b) => unifDist (IterSeed n k_leaf ps))).p subs else 0) := by
      intro a
      by_cases ha : polyKWiseBlockHash n p.k p.b a = h
      · simp only [ha, Prod.mk.injEq, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun subs _ => by split_ifs <;> ring
      · simp only [ha, Prod.mk.injEq, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner, ← Finset.sum_mul]
  rw [hpush_prod, mapDist_comp]
  rfl

/-- Every `iterPRGDist n k_leaf ps` is unconditionally `k`-wise uniform for every `k ≤ k_leaf`! -/
theorem iterPRGDist_isKWiseUniform (n k_leaf : Nat) :
    ∀ (ps : List AWStageParam) (k : Nat), k ≤ k_leaf →
      IsKWiseUniform k (iterPRGDist n k_leaf ps)
  | [], k, hk => by
      rw [iterPRGDist_eq_struct]
      exact (polyKWiseBoolGen_isKWiseUniform n k_leaf).mono hk
  | p :: ps, k, hk => by
      rw [iterPRGDist_cons]
      exact isKWiseUniformVal_bucketMix
        (polyKWiseBlockHashDist n p.k p.b)
        (fun _ => iterPRGDist n k_leaf ps)
        (fun _ => iterPRGDist_isKWiseUniform n k_leaf ps k hk)

/-- One-stage DNF simplification failure bound for stage parameters `p` at width `w + 1`. -/
def stageFailBound (p : AWStageParam) (w : Nat) : ℚ :=
  (1 - ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ (w + 1)) ^ p.r +
    (((p.r * (w + 1) : Nat) : ℚ) / ((2 ^ p.b : Nat) : ℚ)) ^ p.t

/-- `stageFailBound p w` is nonnegative. -/
theorem stageFailBound_nonneg (p : AWStageParam) (w : Nat) : 0 ≤ stageFailBound p w := by
  unfold stageFailBound
  have hB1 : (1 : ℚ) ≤ ((2 ^ p.b : Nat) : ℚ) := by exact_mod_cast Nat.one_le_two_pow
  have hp0 : (0 : ℚ) ≤ (((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ)) :=
    div_nonneg (by linarith) (by linarith)
  have hp1 : (((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hpw : ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ (w + 1) ≤ 1 :=
    pow_le_one₀ hp0 hp1
  have h1 : 0 ≤ (1 - ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ (w + 1)) ^ p.r :=
    pow_nonneg (by linarith) p.r
  have h2 : (0 : ℚ) ≤ (((p.r * (w + 1) : Nat) : ℚ) / ((2 ^ p.b : Nat) : ℚ)) ^ p.t := by positivity
  linarith

/-- One width-reduction step of `iterPRG`: if `iterPRGDist n k_leaf ps` fools all staged circuits
with `(stageDepth ≤ d', maxTreeDepth ≤ D + p.t, maxLeafWidth ≤ w, size ≤ S)` to error `≤ ε_sub`,
then `iterPRGDist n k_leaf (p :: ps)` fools `(stageDepth ≤ d', maxTreeDepth ≤ D, maxLeafWidth ≤ w + 1,
size ≤ S)` to error `≤ (2 ^ p.b) * (S * 2 ^ D * stageFailBound p w + ε_sub)`. -/
theorem iterPRG_width_step {n k_leaf d' D w S : Nat} (p : AWStageParam) (ps : List AWStageParam)
    (hpk : p.k ≤ k_leaf) (hrw : p.r * (w + 1) ≤ p.k) (htk : p.t ≤ p.k)
    {ε_sub : ℚ} (hε_sub : 0 ≤ ε_sub)
    (hSub : ∀ C' : AWStageCirc n, C'.WellFormed → C'.gates.length ≤ S →
      C'.stageDepth ≤ d' → C'.maxTreeDepth ≤ D + p.t → C'.maxLeafWidth ≤ w →
      |probEvent (iterPRGDist n k_leaf ps) C'.eval -
        probEvent (unifDist (Fin n → Bool)) C'.eval| ≤ ε_sub)
    (C : AWStageCirc n) (hWF : C.WellFormed) (hS : C.gates.length ≤ S)
    (hd' : C.stageDepth ≤ d') (hTD : C.maxTreeDepth ≤ D) (hLW : C.maxLeafWidth ≤ w + 1) :
    |probEvent (iterPRGDist n k_leaf (p :: ps)) C.eval -
      probEvent (unifDist (Fin n → Bool)) C.eval| ≤
      ((2 ^ p.b : Nat) : ℚ) * ((S : ℚ) * ((2 : ℚ) ^ D) * stageFailBound p w + ε_sub) := by
  have : NeZero (2 ^ p.b) := ⟨Nat.ne_of_gt (Nat.two_pow_pos p.b)⟩
  rw [iterPRGDist_cons]
  let Good : AWRestrict n → Bool := fun ρ =>
    decide ((simplifyStageCirc p.r p.t C ρ).maxTreeDepth ≤ D + p.t ∧
      (simplifyStageCirc p.r p.t C ρ).maxLeafWidth ≤ w)
  refine awBlockPRG_hybrid_step (B := 2 ^ p.b) (k := p.k) Nat.one_le_two_pow
    (polyKWiseBlockHashDist n p.k p.b) (polyKWiseBlockHash_isKWiseUniform n p.k p.b)
    (iterPRGDist n k_leaf ps) (iterPRGDist_isKWiseUniform n k_leaf ps p.k hpk)
    C.eval Good hε_sub ?_ ?_
  · intro D_ρ hDρ
    exact aw85_kwise_stage_simplify Nat.one_le_two_pow D_ρ hDρ hrw htk C hS hTD hLW
  · intro ρ hG
    have ⟨hTD', hLW'⟩ := of_decide_eq_true hG
    have ⟨hWF', hLen', hDep'⟩ := simplifyStageCirc_structural p.r p.t C hWF ρ
    have heval : (fun y => C.eval (applyRestrict ρ y)) = (simplifyStageCirc p.r p.t C ρ).eval := by
      funext y
      exact (eval_simplifyStageCirc p.r p.t C ρ y).symm
    rw [heval]
    exact hSub (simplifyStageCirc p.r p.t C ρ) hWF' (hLen' ▸ hS) (hDep' ▸ hd') hTD' hLW'

/-- Repeat `iterPRG_width_step` across `w` identical stage parameters `p` to collapse bottom width
from `w` down to `0` while growing tree depth from `D` to `D + w * p.t`. -/
theorem iterPRG_collapse_layer {n k_leaf d' S : Nat} (p : AWStageParam) (ps : List AWStageParam)
    (hpk : p.k ≤ k_leaf) (htk : p.t ≤ p.k) :
    ∀ (w D : Nat), p.r * w ≤ p.k → ∀ {ε_sub : ℚ}, 0 ≤ ε_sub →
      (∀ C' : AWStageCirc n, C'.WellFormed → C'.gates.length ≤ S →
        C'.stageDepth ≤ d' → C'.maxTreeDepth ≤ D + w * p.t → C'.maxLeafWidth = 0 →
        |probEvent (iterPRGDist n k_leaf ps) C'.eval -
          probEvent (unifDist (Fin n → Bool)) C'.eval| ≤ ε_sub) →
      ∀ C : AWStageCirc n, C.WellFormed → C.gates.length ≤ S →
        C.stageDepth ≤ d' → C.maxTreeDepth ≤ D → C.maxLeafWidth ≤ w →
        |probEvent (iterPRGDist n k_leaf (List.replicate w p ++ ps)) C.eval -
          probEvent (unifDist (Fin n → Bool)) C.eval| ≤
          ((2 ^ p.b : Nat) : ℚ) ^ w *
            ((w : ℚ) * (S : ℚ) * ((2 : ℚ) ^ (D + w * p.t)) * stageFailBound p (w - 1) + ε_sub)
  | 0, D, _, ε_sub, _, hSub, C, hWF, hS, hd', hTD, hLW => by
      simp only [List.replicate_zero, List.nil_append, pow_zero, Nat.cast_zero, zero_mul, zero_add,
        one_mul]
      exact hSub C hWF hS hd' (by simpa using hTD) (Nat.eq_zero_of_le_zero hLW)
  | w + 1, D, hrw, ε_sub, hε_sub, hSub, C, hWF, hS, hd', hTD, hLW => by
      simp only [List.replicate_succ, List.cons_append]
      have hrw' : p.r * w ≤ p.k := le_trans (Nat.mul_le_mul_left p.r (Nat.le_succ w)) hrw
      have hSub' : ∀ C' : AWStageCirc n, C'.WellFormed → C'.gates.length ≤ S →
          C'.stageDepth ≤ d' → C'.maxTreeDepth ≤ (D + p.t) + w * p.t → C'.maxLeafWidth = 0 →
          |probEvent (iterPRGDist n k_leaf ps) C'.eval -
            probEvent (unifDist (Fin n → Bool)) C'.eval| ≤ ε_sub := by
        intro C' h1 h2 h3 h4 h5
        have h4' : C'.maxTreeDepth ≤ D + (w + 1) * p.t := by
          have : D + (w + 1) * p.t = (D + p.t) + w * p.t := by ring
          omega
        exact hSub C' h1 h2 h3 h4' h5
      have hrec_nn :
          0 ≤ ((2 ^ p.b : Nat) : ℚ) ^ w *
            ((w : ℚ) * (S : ℚ) * ((2 : ℚ) ^ ((D + p.t) + w * p.t)) * stageFailBound p (w - 1) +
              ε_sub) := by
        have hsf := stageFailBound_nonneg p (w - 1)
        positivity
      have hstep := iterPRG_width_step (d' := d') (D := D) (w := w) (S := S) p
        (List.replicate w p ++ ps) hpk hrw htk hrec_nn
        (fun C' h1 h2 h3 h4 h5 =>
          iterPRG_collapse_layer p ps hpk htk w (D + p.t) hrw' hε_sub hSub' C' h1 h2 h3 h4 h5)
        C hWF hS hd' hTD hLW
      -- Compare `stageFailBound p (w - 1) ≤ stageFailBound p w` and `2 ^ D ≤ 2 ^ (D + (w + 1) * p.t)`.
      have hsf_mono : stageFailBound p (w - 1) ≤ stageFailBound p w := by
        unfold stageFailBound
        have hB1 : (1 : ℚ) ≤ ((2 ^ p.b : Nat) : ℚ) := by exact_mod_cast Nat.one_le_two_pow
        have hq0 : (0 : ℚ) ≤ (((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ)) :=
          div_nonneg (by linarith) (by linarith)
        have hq1 : (((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have hqp : ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ (w + 1) ≤
            ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ (w - 1 + 1) :=
          pow_le_pow_of_le_one hq0 hq1 (by omega)
        have h1m_nn : 0 ≤ 1 - ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ (w - 1 + 1) := by
          have := pow_le_one₀ hq0 hq1 (n := w - 1 + 1); linarith
        have hpow1 := pow_le_pow_left₀ h1m_nn (by linarith :
            1 - ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ (w - 1 + 1) ≤
              1 - ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ (w + 1)) p.r
        have h1q : ((p.r * (w - 1 + 1) : Nat) : ℚ) ≤ ((p.r * (w + 1) : Nat) : ℚ) := by
          exact_mod_cast Nat.mul_le_mul_left p.r (by omega)
        have hdiv : (((p.r * (w - 1 + 1) : Nat) : ℚ) / ((2 ^ p.b : Nat) : ℚ)) ≤
            (((p.r * (w + 1) : Nat) : ℚ) / ((2 ^ p.b : Nat) : ℚ)) :=
          div_le_div_of_nonneg_right h1q (by positivity)
        have hpow2 := pow_le_pow_left₀ (by positivity) hdiv p.t
        linarith
      have h2D_le : ((2 : ℚ) ^ D) ≤ ((2 : ℚ) ^ (D + (w + 1) * p.t)) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : D ≤ D + (w + 1) * p.t)
      have h2eq : (D + p.t) + w * p.t = D + (w + 1) * p.t := by ring
      have hB_ge1 : (1 : ℚ) ≤ ((2 ^ p.b : Nat) : ℚ) ^ w := by
        exact_mod_cast Nat.one_le_pow w (2 ^ p.b) (Nat.two_pow_pos p.b)
      have hsf_nn : 0 ≤ stageFailBound p w := stageFailBound_nonneg p w
      have hterm1 : (S : ℚ) * ((2 : ℚ) ^ D) * stageFailBound p w ≤
          ((2 ^ p.b : Nat) : ℚ) ^ w *
            ((S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) * stageFailBound p w) := by
        have ha : (S : ℚ) * ((2 : ℚ) ^ D) * stageFailBound p w ≤
            (S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) * stageFailBound p w := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2D_le (by positivity)) hsf_nn
        have hb : 0 ≤ (S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) * stageFailBound p w := by
          positivity
        nlinarith
      have hterm2 :
          ((w : ℚ) * (S : ℚ) * ((2 : ℚ) ^ ((D + p.t) + w * p.t)) * stageFailBound p (w - 1) + ε_sub) ≤
          ((w : ℚ) * (S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) * stageFailBound p w + ε_sub) := by
        rw [h2eq]
        have hm := mul_le_mul_of_nonneg_left hsf_mono (show (0 : ℚ) ≤ (w : ℚ) * (S : ℚ) *
          ((2 : ℚ) ^ (D + (w + 1) * p.t)) by positivity)
        linarith
      have hcomb :
          (S : ℚ) * ((2 : ℚ) ^ D) * stageFailBound p w +
            ((2 ^ p.b : Nat) : ℚ) ^ w *
              ((w : ℚ) * (S : ℚ) * ((2 : ℚ) ^ ((D + p.t) + w * p.t)) * stageFailBound p (w - 1) +
                ε_sub) ≤
          ((2 ^ p.b : Nat) : ℚ) ^ w *
            (((w + 1 : Nat) : ℚ) * (S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) *
              stageFailBound p w + ε_sub) := by
        have hBnn : (0 : ℚ) ≤ ((2 ^ p.b : Nat) : ℚ) ^ w := by positivity
        have hm2 := mul_le_mul_of_nonneg_left hterm2 hBnn
        have hring :
            ((2 ^ p.b : Nat) : ℚ) ^ w *
                ((S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) * stageFailBound p w) +
              ((2 ^ p.b : Nat) : ℚ) ^ w *
                ((w : ℚ) * (S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) * stageFailBound p w + ε_sub) =
            ((2 ^ p.b : Nat) : ℚ) ^ w *
              (((w + 1 : Nat) : ℚ) * (S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) *
                stageFailBound p w + ε_sub) := by
          push_cast; ring
        linarith
      have hfinal := le_trans hstep (mul_le_mul_of_nonneg_left hcomb (by positivity))
      have hpow_eq : ((2 ^ p.b : Nat) : ℚ) * (((2 ^ p.b : Nat) : ℚ) ^ w *
          (((w + 1 : Nat) : ℚ) * (S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) *
            stageFailBound p w + ε_sub)) =
        ((2 ^ p.b : Nat) : ℚ) ^ (w + 1) *
          (((w + 1 : Nat) : ℚ) * (S : ℚ) * ((2 : ℚ) ^ (D + (w + 1) * p.t)) *
            stageFailBound p (w + 1 - 1) + ε_sub) := by
        simp only [Nat.add_sub_cancel, pow_succ']
        ring
      linarith

end IteratedPRG

/-! ## Section 5: Explicit Computable Schedule and Sublinear `n^{1/m}`-Seed `AC⁰` PRG Theorem -/

section SublinearAC0PRG

/-- Layer-`j` bottom-width tower for depth `d`, exponent `c`, and seed target `m`:
starts at `w₀ = 1` and multiplies by `t_j = 3 * (4 * m * (d + 1) * w_j) * (2 * c + 5)` per layer. -/
def aw85LayerWidth (d c m : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
      let w := aw85LayerWidth d c m j
      let D := 4 * m * (d + 1) * w
      let t := 3 * D * (2 * c + 5)
      w * t

/-- `1 ≤ aw85LayerWidth d c m j` whenever `1 ≤ m`. -/
theorem one_le_aw85LayerWidth (d c m : Nat) (hm : 1 ≤ m) :
    ∀ j : Nat, 1 ≤ aw85LayerWidth d c m j
  | 0 => le_rfl
  | j + 1 => by
      have ih := one_le_aw85LayerWidth d c m hm j
      simp only [aw85LayerWidth]
      have hD : 1 ≤ 4 * m * (d + 1) * aw85LayerWidth d c m j :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hm) (Nat.succ_pos d)) ih
      have ht : 1 ≤ 3 * (4 * m * (d + 1) * aw85LayerWidth d c m j) * (2 * c + 5) :=
        Nat.mul_pos (Nat.mul_pos (by omega) hD) (by omega)
      exact Nat.mul_pos ih ht

/-- Stage parameters for a single layer with current width `w` (used `w` times in succession). -/
def aw85LayerParam (d c m n w : Nat) : AWStageParam :=
  let D := 4 * m * (d + 1) * w
  let b := Nat.log 2 n / D
  let t := 3 * D * (2 * c + 5)
  let r := 4 ^ w * ((2 * c + 5) * (Nat.log 2 n + 1) + 1)
  let k := max (r * w) t
  ⟨b, k, r, t⟩

/-- Recursive schedule across `ℓ` remaining layers starting from layer index `j`. -/
def aw85ScheduleAux (d c m n : Nat) : Nat → Nat → List AWStageParam
  | 0, _ => []
  | ℓ + 1, j =>
      let w := aw85LayerWidth d c m j
      let p := aw85LayerParam d c m n w
      List.replicate w p ++ aw85ScheduleAux d c m n ℓ (j + 1)

/-- Full Ajtai–Wigderson stage schedule for depth `d`, size/error exponent `c`, seed denominator
`m`, and input length `n` (covering `d + 1` layers from `stageDepth = d` down to `0`). -/
def aw85Schedule (d c m n : Nat) : List AWStageParam :=
  aw85ScheduleAux d c m n (d + 1) 0

/-- Maximum `k` across a stage list. -/
def scheduleMaxK (ps : List AWStageParam) : Nat :=
  ps.foldr (fun p acc => max p.k acc) 0

/-- Leaf `k`-wise independence parameter for `aw85PRG`: covers both every stage's `p.k` and the
final decision-tree depth `aw85LayerWidth d c m (d + 1)`. -/
def aw85LeafK (d c m n : Nat) : Nat :=
  max (aw85LayerWidth d c m (d + 1)) (scheduleMaxK (aw85Schedule d c m n))

/-- Exact computable seed bit-length of the Ajtai–Wigderson `AC⁰` PRG. -/
def aw85SeedLen (d c m n : Nat) : Nat :=
  iterPRGSeedLen n (aw85LeafK d c m n) (aw85Schedule d c m n)

/-- **Explicit Computable Ajtai–Wigderson (1985) Sublinear-Seed `AC⁰` PRG (`aw85PRG`):**
Maps `aw85SeedLen d c m n` seed bits to `n` pseudorandom bits. -/
def aw85PRG (d c m n : Nat) : (Fin (aw85SeedLen d c m n) → Bool) → (Fin n → Bool) :=
  iterPRG n (aw85LeafK d c m n) (aw85Schedule d c m n)

/-- Output distribution of `aw85PRG d c m n` under uniformly random seed bits. -/
def aw85PRGDist (d c m n : Nat) : Dist (Fin n → Bool) :=
  iterPRGDist n (aw85LeafK d c m n) (aw85Schedule d c m n)

/-- Sum of `p.b` across a stage list (log₂ of the product of block counts `∏ 2 ^ p.b`). -/
def scheduleSumB (ps : List AWStageParam) : Nat :=
  ps.foldr (fun p acc => p.b + acc) 0

/-- Upper bound on `iterPRGSeedLen` in terms of `scheduleSumB` and `scheduleMaxK`. -/
theorem iterPRGSeedLen_le (n k_leaf : Nat) :
    ∀ ps : List AWStageParam,
      iterPRGSeedLen n k_leaf ps ≤
        (ps.length + 1) * 2 ^ (scheduleSumB ps) *
          (max k_leaf (scheduleMaxK ps) * (max (scheduleSumB ps) (gf2FieldDeg n)))
  | [] => by
      simp only [iterPRGSeedLen, List.length_nil, zero_add, one_mul, scheduleSumB, List.foldr_nil,
        pow_zero, scheduleMaxK]
      exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  | p :: ps => by
      have ih := iterPRGSeedLen_le n k_leaf ps
      simp only [iterPRGSeedLen, List.length_cons, scheduleSumB, List.foldr_cons, scheduleMaxK,
        pow_add]
      set K := max k_leaf (max p.k (scheduleMaxK ps))
      set R := max (p.b + scheduleSumB ps) (gf2FieldDeg n)
      have hpk : p.k ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
      have hpb : blockHashDeg n p.b ≤ R := by
        unfold blockHashDeg
        exact max_le (le_trans (Nat.le_add_right _ _) (le_max_left _ _)) (le_max_right _ _)
      have h1 : p.k * blockHashDeg n p.b ≤ 2 ^ p.b * 2 ^ scheduleSumB ps * (K * R) := by
        have hpos : 1 ≤ 2 ^ p.b * 2 ^ scheduleSumB ps :=
          Nat.mul_pos (Nat.two_pow_pos p.b) (Nat.two_pow_pos _)
        calc
          p.k * blockHashDeg n p.b ≤ K * R := Nat.mul_le_mul hpk hpb
          _ = 1 * (K * R) := (Nat.one_mul _).symm
          _ ≤ (2 ^ p.b * 2 ^ scheduleSumB ps) * (K * R) := Nat.mul_le_mul_right _ hpos
      have hK' : max k_leaf (scheduleMaxK ps) ≤ K :=
        max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hR' : max (scheduleSumB ps) (gf2FieldDeg n) ≤ R :=
        max_le (le_trans (Nat.le_add_left _ _) (le_max_left _ _)) (le_max_right _ _)
      have h2 : 2 ^ p.b * iterPRGSeedLen n k_leaf ps ≤
          (ps.length + 1) * (2 ^ p.b * 2 ^ scheduleSumB ps) * (K * R) := by
        calc
          2 ^ p.b * iterPRGSeedLen n k_leaf ps
              ≤ 2 ^ p.b * ((ps.length + 1) * 2 ^ scheduleSumB ps *
                  (max k_leaf (scheduleMaxK ps) * max (scheduleSumB ps) (gf2FieldDeg n))) :=
                Nat.mul_le_mul_left _ ih
          _ ≤ 2 ^ p.b * ((ps.length + 1) * 2 ^ scheduleSumB ps * (K * R)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hK' hR'))
          _ = (ps.length + 1) * (2 ^ p.b * 2 ^ scheduleSumB ps) * (K * R) := by ring
      calc
        p.k * blockHashDeg n p.b + 2 ^ p.b * iterPRGSeedLen n k_leaf ps
            ≤ 2 ^ p.b * 2 ^ scheduleSumB ps * (K * R) +
                (ps.length + 1) * (2 ^ p.b * 2 ^ scheduleSumB ps) * (K * R) := Nat.add_le_add h1 h2
        _ = (ps.length + 1 + 1) * (2 ^ p.b * 2 ^ scheduleSumB ps) * (K * R) := by ring

/-- Total `scheduleSumB` of `aw85Schedule d c m n` satisfies
`4 * m * scheduleSumB (aw85Schedule d c m n) ≤ Nat.log 2 n`! -/
theorem scheduleSumB_aw85Schedule_le (d c m n : Nat) (_hm : 1 ≤ m) :
    4 * m * scheduleSumB (aw85Schedule d c m n) ≤ Nat.log 2 n := by
  have hrep : ∀ (w : Nat) (p : AWStageParam) (ps : List AWStageParam),
      scheduleSumB (List.replicate w p ++ ps) = w * p.b + scheduleSumB ps := by
    intro w p ps
    induction w with
    | zero => simp [scheduleSumB]
    | succ w ih =>
        simp only [List.replicate_succ, List.cons_append, scheduleSumB, List.foldr_cons] at ih ⊢
        rw [ih]; ring
  have haux : ∀ (ℓ j : Nat),
      4 * m * (d + 1) * scheduleSumB (aw85ScheduleAux d c m n ℓ j) ≤ ℓ * Nat.log 2 n := by
    intro ℓ
    induction ℓ with
    | zero => intro j; simp [aw85ScheduleAux, scheduleSumB]
    | succ ℓ ih =>
        intro j
        simp only [aw85ScheduleAux, hrep]
        have hlayer : 4 * m * (d + 1) * (aw85LayerWidth d c m j * (aw85LayerParam d c m n (aw85LayerWidth d c m j)).b) ≤
            Nat.log 2 n := by
          dsimp only [aw85LayerParam]
          have hmul : 4 * m * (d + 1) * (aw85LayerWidth d c m j *
              (Nat.log 2 n / (4 * m * (d + 1) * aw85LayerWidth d c m j))) =
              (4 * m * (d + 1) * aw85LayerWidth d c m j) *
              (Nat.log 2 n / (4 * m * (d + 1) * aw85LayerWidth d c m j)) := by ring
          rw [hmul]
          exact Nat.mul_div_le _ _
        have hrest := ih (j + 1)
        have hdist : 4 * m * (d + 1) *
            (aw85LayerWidth d c m j * (aw85LayerParam d c m n (aw85LayerWidth d c m j)).b +
              scheduleSumB (aw85ScheduleAux d c m n ℓ (j + 1))) =
            4 * m * (d + 1) *
              (aw85LayerWidth d c m j * (aw85LayerParam d c m n (aw85LayerWidth d c m j)).b) +
            4 * m * (d + 1) * scheduleSumB (aw85ScheduleAux d c m n ℓ (j + 1)) := by ring
        have hadd : (ℓ + 1) * Nat.log 2 n = Nat.log 2 n + ℓ * Nat.log 2 n := by ring
        omega
  have hfull : (d + 1) * (4 * m * scheduleSumB (aw85Schedule d c m n)) ≤ (d + 1) * Nat.log 2 n := by
    have h := haux (d + 1) 0
    unfold aw85Schedule
    linarith
  exact Nat.le_of_mul_le_mul_left hfull (Nat.succ_pos d)

/-- **Flagship Sublinear Seed-Length Bound (`aw85SeedLen_pow_le`):**
For every depth `d`, size exponent `c`, and target `m ≥ 1`, there exists `N₀` such that for all
`n ≥ N₀`, `(aw85SeedLen d c m n) ^ m ≤ n` (strictly sublinear `n^{1/m}` seed length!). -/
theorem aw85SeedLen_pow_le (d c m : Nat) (hm : 1 ≤ m) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, (aw85SeedLen d c m n) ^ m ≤ n := by
  -- Bound `(schedule.length + 1)` and `aw85LeafK d c m n` by `C_0 * (Nat.log 2 n + 2)`!
  have hlen_indep : ∀ (ℓ j n : Nat),
      (aw85ScheduleAux d c m n ℓ j).length = (aw85ScheduleAux d c m 0 ℓ j).length := by
    intro ℓ
    induction ℓ with
    | zero => intro j n; rfl
    | succ ℓ ih =>
        intro j n
        simp [aw85ScheduleAux, ih (j + 1) n]
  let L := (aw85Schedule d c m 0).length
  have hlen_eq : ∀ n : Nat, (aw85Schedule d c m n).length = L := fun n => hlen_indep (d + 1) 0 n
  -- Bound `scheduleMaxK (aw85Schedule d c m n) ≤ C_k * (Nat.log 2 n + 2)`.
  have hk_bound : ∃ Ck : Nat, ∀ n : Nat,
      aw85LeafK d c m n ≤ Ck * (Nat.log 2 n + 2) := by
    have haux : ∀ (ℓ j : Nat), ∃ C : Nat, ∀ n : Nat,
        scheduleMaxK (aw85ScheduleAux d c m n ℓ j) ≤ C * (Nat.log 2 n + 2) := by
      intro ℓ
      induction ℓ with
      | zero => intro j; exact ⟨0, fun _ => by simp [aw85ScheduleAux, scheduleMaxK]⟩
      | succ ℓ ih =>
          intro j
          obtain ⟨C', hC'⟩ := ih (j + 1)
          let w := aw85LayerWidth d c m j
          let D := 4 * m * (d + 1) * w
          let t := 3 * D * (2 * c + 5)
          let Cw := max (4 ^ w * (2 * c + 6) * w) t
          refine ⟨max Cw C', fun n => ?_⟩
          have hrep : ∀ (q : Nat) (p : AWStageParam) (ps : List AWStageParam),
              scheduleMaxK (List.replicate q p ++ ps) ≤ max p.k (scheduleMaxK ps) := by
            intro q p ps
            induction q with
            | zero => simp [scheduleMaxK]
            | succ q ihq =>
                simp only [List.replicate_succ, List.cons_append, scheduleMaxK, List.foldr_cons]
                exact max_le (le_max_left _ _) ihq
          have h1 := hrep w (aw85LayerParam d c m n w) (aw85ScheduleAux d c m n ℓ (j + 1))
          have hpk : (aw85LayerParam d c m n w).k ≤ Cw * (Nat.log 2 n + 2) := by
            dsimp only [aw85LayerParam]
            apply max_le
            · have hr1 : (2 * c + 5) * (Nat.log 2 n + 1) + 1 ≤ (2 * c + 6) * (Nat.log 2 n + 2) := by
                have h2 : (2 * c + 6) * (Nat.log 2 n + 2) =
                    (2 * c + 5) * (Nat.log 2 n + 1) + (2 * c + 5) + (Nat.log 2 n + 2) := by ring
                omega
              calc
                4 ^ w * ((2 * c + 5) * (Nat.log 2 n + 1) + 1) * w
                    ≤ 4 ^ w * ((2 * c + 6) * (Nat.log 2 n + 2)) * w :=
                      Nat.mul_le_mul_right w (Nat.mul_le_mul_left _ hr1)
                _ = (4 ^ w * (2 * c + 6) * w) * (Nat.log 2 n + 2) := by ring
                _ ≤ Cw * (Nat.log 2 n + 2) := Nat.mul_le_mul_right _ (le_max_left _ _)
            · calc
                t ≤ t * (Nat.log 2 n + 2) := Nat.le_mul_of_pos_right t (by omega)
                _ ≤ Cw * (Nat.log 2 n + 2) := Nat.mul_le_mul_right _ (le_max_right _ _)
          have h2 : scheduleMaxK (aw85ScheduleAux d c m n ℓ (j + 1)) ≤
              max Cw C' * (Nat.log 2 n + 2) :=
            le_trans (hC' n) (Nat.mul_le_mul_right _ (le_max_right _ _))
          have h1' : (aw85LayerParam d c m n w).k ≤ max Cw C' * (Nat.log 2 n + 2) :=
            le_trans hpk (Nat.mul_le_mul_right _ (le_max_left _ _))
          exact le_trans h1 (max_le h1' h2)
    obtain ⟨C', hC'⟩ := haux (d + 1) 0
    refine ⟨max (aw85LayerWidth d c m (d + 1)) C', fun n => ?_⟩
    unfold aw85LeafK
    apply max_le
    · calc
        aw85LayerWidth d c m (d + 1)
            ≤ aw85LayerWidth d c m (d + 1) * (Nat.log 2 n + 2) :=
              Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ max (aw85LayerWidth d c m (d + 1)) C' * (Nat.log 2 n + 2) :=
              Nat.mul_le_mul_right _ (le_max_left _ _)
    · exact le_trans (hC' n) (Nat.mul_le_mul_right _ (le_max_right _ _))
  obtain ⟨Ck, hCk⟩ := hk_bound
  let A := ((L + 1) * Ck) ^ (4 * m)
  obtain ⟨S₀, hS₀⟩ := poly_le_two_pow_eventually A (8 * m)
  refine ⟨max 2 (2 ^ S₀), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hlog_ge : S₀ ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (le_trans (le_max_right _ _) hn)
  have hsumB := scheduleSumB_aw85Schedule_le d c m n hm
  have hclog : gf2FieldDeg n ≤ Nat.log 2 n + 2 := by
    unfold gf2FieldDeg
    apply max_le (by omega)
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have hle : Nat.clog 2 n ≤ Nat.log 2 n + 1 := Nat.clog_le_of_le_pow (le_of_lt hlt)
    omega
  have hR_le : max (scheduleSumB (aw85Schedule d c m n)) (gf2FieldDeg n) ≤ Nat.log 2 n + 2 := by
    apply max_le
    · have : scheduleSumB (aw85Schedule d c m n) ≤ 4 * m * scheduleSumB (aw85Schedule d c m n) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact hclog
  have hmaxK : max (aw85LeafK d c m n) (scheduleMaxK (aw85Schedule d c m n)) = aw85LeafK d c m n :=
    max_eq_left (le_max_right _ _)
  have hseed_le : aw85SeedLen d c m n ≤
      2 ^ scheduleSumB (aw85Schedule d c m n) * ((L + 1) * Ck * (Nat.log 2 n + 2) ^ 2) := by
    have h1 := iterPRGSeedLen_le n (aw85LeafK d c m n) (aw85Schedule d c m n)
    rw [hlen_eq n, hmaxK] at h1
    have h2 : aw85LeafK d c m n * max (scheduleSumB (aw85Schedule d c m n)) (gf2FieldDeg n) ≤
        Ck * (Nat.log 2 n + 2) ^ 2 := by
      calc
        aw85LeafK d c m n * max (scheduleSumB (aw85Schedule d c m n)) (gf2FieldDeg n)
            ≤ (Ck * (Nat.log 2 n + 2)) * (Nat.log 2 n + 2) := Nat.mul_le_mul (hCk n) hR_le
        _ = Ck * (Nat.log 2 n + 2) ^ 2 := by ring
    calc
      aw85SeedLen d c m n
          ≤ (L + 1) * 2 ^ scheduleSumB (aw85Schedule d c m n) *
              (aw85LeafK d c m n * max (scheduleSumB (aw85Schedule d c m n)) (gf2FieldDeg n)) := h1
      _ ≤ (L + 1) * 2 ^ scheduleSumB (aw85Schedule d c m n) * (Ck * (Nat.log 2 n + 2) ^ 2) :=
            Nat.mul_le_mul_left _ h2
      _ = 2 ^ scheduleSumB (aw85Schedule d c m n) * ((L + 1) * Ck * (Nat.log 2 n + 2) ^ 2) := by ring
  -- Raise both sides to the `(4 * m)`-th power!
  have hpowB : (2 ^ scheduleSumB (aw85Schedule d c m n)) ^ (4 * m) ≤ n := by
    rw [← pow_mul, Nat.mul_comm]
    exact le_trans (Nat.pow_le_pow_right (by omega) hsumB) (Nat.pow_log_le_self 2 (by omega))
  have hpowP : ((L + 1) * Ck * (Nat.log 2 n + 2) ^ 2) ^ (4 * m) ≤ n := by
    have hrew : ((L + 1) * Ck * (Nat.log 2 n + 2) ^ 2) ^ (4 * m) =
        A * (Nat.log 2 n + 2) ^ (8 * m) := by
      dsimp only [A]
      rw [mul_pow, ← pow_mul]
      congr 1; ring
    rw [hrew]
    exact le_trans (hS₀ (Nat.log 2 n) hlog_ge) (Nat.pow_log_le_self 2 (by omega))
  have h4m : ((aw85SeedLen d c m n) ^ m) ^ 4 ≤ n ^ 4 := by
    have h1 : ((aw85SeedLen d c m n) ^ m) ^ 4 = (aw85SeedLen d c m n) ^ (4 * m) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [h1]
    calc
      (aw85SeedLen d c m n) ^ (4 * m)
          ≤ (2 ^ scheduleSumB (aw85Schedule d c m n) *
              ((L + 1) * Ck * (Nat.log 2 n + 2) ^ 2)) ^ (4 * m) :=
            Nat.pow_le_pow_left hseed_le (4 * m)
      _ = (2 ^ scheduleSumB (aw85Schedule d c m n)) ^ (4 * m) *
            ((L + 1) * Ck * (Nat.log 2 n + 2) ^ 2) ^ (4 * m) := mul_pow _ _ _
      _ ≤ n * n := Nat.mul_le_mul hpowB hpowP
      _ ≤ n * n * (n * n) := Nat.le_mul_of_pos_right _ (by nlinarith)
      _ = n ^ 4 := by ring
  by_contra hgt
  have hlt : n < (aw85SeedLen d c m n) ^ m := by omega
  have hlt4 : n ^ 4 < ((aw85SeedLen d c m n) ^ m) ^ 4 := Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- **Main Iterated `AC⁰` PRG Theorem (`aw85_iterated_ac0_prg`, Ajtai–Wigderson 1985):**
For every circuit depth `d`, size/error exponent `c`, and seed exponent denominator `m ≥ 1`, there
exists an explicit threshold `N₀` such that for all `n ≥ N₀`:
1. The computable PRG `aw85PRG d c m n` has strictly sublinear seed length
   `(aw85SeedLen d c m n) ^ m ≤ n` (`≤ n^{1/m}` bits).
2. For EVERY well-formed unbounded fan-in `AWAC0 n` circuit `C` of depth `≤ d` and size `≤ n^c`,
   `|probEvent (aw85PRGDist d c m n) C.eval - probEvent (unifDist (Fin n → Bool)) C.eval| ≤ 1 / n^c`. -/
theorem aw85_iterated_ac0_prg (d c m : Nat) (hm : 1 ≤ m) :
    ∃ N₀ : Nat, ∀ n ≥ N₀,
      (aw85SeedLen d c m n) ^ m ≤ n ∧
      ∀ C : AWAC0 n, C.WellFormed → C.depth ≤ d → C.size ≤ n ^ c →
        |probEvent (aw85PRGDist d c m n) C.eval - probEvent (unifDist (Fin n → Bool)) C.eval| ≤
          1 / (n : ℚ) ^ c := by
  -- Step 1: Bound the single-layer failure probability `stageFailBound (aw85LayerParam d c m n w) (w - 1)`
  -- by `1 / n ^ (2 * c + 4)` uniformly across all `j ≤ d` for `n ≥ N₁`!
  have hlayer_fail : ∀ (j : Nat), ∃ N_j : Nat, ∀ n ≥ N_j,
      let w := aw85LayerWidth d c m j
      let p := aw85LayerParam d c m n w
      stageFailBound p (w - 1) ≤ 1 / (n : ℚ) ^ (2 * c + 5) := by
    intro j
    let w := aw85LayerWidth d c m j
    have hw1 : 1 ≤ w := one_le_aw85LayerWidth d c m hm j
    let D := 4 * m * (d + 1) * w
    have hD1 : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hm) (Nat.succ_pos d)) hw1
    let C_rw := 4 ^ w * (2 * c + 6) * w
    obtain ⟨S_j, hS_j⟩ := poly_le_two_pow_eventually ((C_rw * 2 ^ (D + 1)) ^ (3 * D)) (3 * D)
    refine ⟨max 2 (max (2 ^ (2 * D)) (2 ^ S_j)), fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hlogD : 2 * D ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    have hlogS : S_j ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    let p := aw85LayerParam d c m n w
    have hb_ge1 : 1 ≤ p.b := by
      dsimp only [p, aw85LayerParam]
      exact (Nat.le_div_iff_mul_le hD1).mpr (by omega)
    have hB_ge2 : 2 ≤ 2 ^ p.b :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hb_ge1)
    -- Term 1: `(1 - ((B - 1) / (2 * B)) ^ w) ^ r ≤ (1 / 2) / n ^ (2 * c + 5)`.
    have hterm1 :
        (1 - ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ w) ^ p.r ≤
          (1 / 2 : ℚ) / (n : ℚ) ^ (2 * c + 5) := by
      have hBq : (2 : ℚ) ≤ ((2 ^ p.b : Nat) : ℚ) := by exact_mod_cast hB_ge2
      have hbase_ge : (1 / 4 : ℚ) ≤ (((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have hbase_w : ((4 ^ w : Nat) : ℚ)⁻¹ ≤
          ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ w := by
        simpa [one_div, inv_pow] using pow_le_pow_left₀ (by norm_num) hbase_ge w
      have hsub_nn : 0 ≤ 1 - ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ w := by
        have hle1 : (((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have := pow_le_one₀ (by linarith) hle1 (n := w); linarith
      have h4w2 : 2 ≤ 4 ^ w := le_trans (by norm_num : 2 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by omega) hw1)
      have hE : (n : ℚ) ^ (2 * c + 5) ≤ (2 : ℚ) ^ ((2 * c + 5) * (Nat.log 2 n + 1)) := by
        have hpow : n ^ (2 * c + 5) ≤ (2 ^ (Nat.log 2 n + 1)) ^ (2 * c + 5) :=
          Nat.pow_le_pow_left (le_of_lt (Nat.lt_pow_succ_log_self (by omega) n)) (2 * c + 5)
        rw [← pow_mul, Nat.mul_comm (Nat.log 2 n + 1)] at hpow
        exact_mod_cast hpow
      calc
        (1 - ((((2 ^ p.b : Nat) : ℚ) - 1) / (2 * ((2 ^ p.b : Nat) : ℚ))) ^ w) ^ p.r
            ≤ (1 - ((4 ^ w : Nat) : ℚ)⁻¹) ^ p.r := pow_le_pow_left₀ hsub_nn (by linarith) p.r
        _ = ((1 - ((4 ^ w : Nat) : ℚ)⁻¹) ^ (4 ^ w)) ^ ((2 * c + 5) * (Nat.log 2 n + 1) + 1) := by
              dsimp only [p, aw85LayerParam]; rw [pow_mul]
        _ ≤ (1 / 2 : ℚ) ^ ((2 * c + 5) * (Nat.log 2 n + 1) + 1) :=
              pow_le_pow_left₀ (by
                have h4q : (2 : ℚ) ≤ ((4 ^ w : Nat) : ℚ) := by exact_mod_cast h4w2
                have hinv : ((4 ^ w : Nat) : ℚ)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; linarith
                exact pow_nonneg (by linarith) _) (one_sub_inv_pow_le_half h4w2) _
        _ = (1 / 2 : ℚ) * ((2 : ℚ) ^ ((2 * c + 5) * (Nat.log 2 n + 1)))⁻¹ := by
              rw [pow_succ, one_div, inv_pow, mul_comm]
        _ ≤ (1 / 2 : ℚ) * ((n : ℚ) ^ (2 * c + 5))⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hE) (by norm_num)
        _ = (1 / 2 : ℚ) / (n : ℚ) ^ (2 * c + 5) := (div_eq_mul_inv _ _).symm
    -- Term 2: `((p.r * w) / B) ^ p.t ≤ (1 / 2) / n ^ (2 * c + 5)`.
    have hterm2 :
        (((p.r * (w - 1 + 1) : Nat) : ℚ) / ((2 ^ p.b : Nat) : ℚ)) ^ p.t ≤
          (1 / 2 : ℚ) / (n : ℚ) ^ (2 * c + 5) := by
      have hw_eq : w - 1 + 1 = w := by omega
      rw [hw_eq]
      have hrw_le : p.r * w ≤ C_rw * (Nat.log 2 n + 2) := by
        dsimp only [p, aw85LayerParam, C_rw]
        have hr1 : (2 * c + 5) * (Nat.log 2 n + 1) + 1 ≤ (2 * c + 6) * (Nat.log 2 n + 2) := by
          have h2 : (2 * c + 6) * (Nat.log 2 n + 2) =
              (2 * c + 5) * (Nat.log 2 n + 1) + (2 * c + 5) + (Nat.log 2 n + 2) := by ring
          omega
        calc
          4 ^ w * ((2 * c + 5) * (Nat.log 2 n + 1) + 1) * w
              ≤ 4 ^ w * ((2 * c + 6) * (Nat.log 2 n + 2)) * w :=
                Nat.mul_le_mul_right w (Nat.mul_le_mul_left _ hr1)
          _ = 4 ^ w * (2 * c + 6) * w * (Nat.log 2 n + 2) := by ring
      have hB_powD : n ≤ 2 ^ (D + 1) * (2 ^ p.b) ^ D := by
        dsimp only [p, aw85LayerParam]
        rw [← pow_mul, ← pow_add]
        have hdiv : Nat.log 2 n + 1 ≤ (D + 1) + (Nat.log 2 n / D) * D := by
          have hmod := Nat.div_add_mod (Nat.log 2 n) D
          have hlt := Nat.mod_lt (Nat.log 2 n) hD1
          rw [Nat.mul_comm] at hmod; omega
        exact le_trans (le_of_lt (Nat.lt_pow_succ_log_self (by omega) n))
          (Nat.pow_le_pow_right (by omega) hdiv)
      have hratio3D : (2 * n) * (p.r * w) ^ (3 * D) ≤ (2 ^ p.b) ^ (3 * D) := by
        have h1 : (p.r * w * 2 ^ (D + 1)) ^ (3 * D) ≤ n := by
          calc
            (p.r * w * 2 ^ (D + 1)) ^ (3 * D)
                ≤ (C_rw * (Nat.log 2 n + 2) * 2 ^ (D + 1)) ^ (3 * D) :=
                  Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hrw_le) (3 * D)
            _ = (C_rw * 2 ^ (D + 1)) ^ (3 * D) * (Nat.log 2 n + 2) ^ (3 * D) := by
                  rw [show C_rw * (Nat.log 2 n + 2) * 2 ^ (D + 1) =
                    (C_rw * 2 ^ (D + 1)) * (Nat.log 2 n + 2) by ring, mul_pow]
            _ ≤ 2 ^ Nat.log 2 n := hS_j (Nat.log 2 n) hlogS
            _ ≤ n := Nat.pow_log_le_self 2 (by omega)
        have h3 : n ^ 3 ≤ (2 ^ (D + 1)) ^ (3 * D) * (2 ^ p.b) ^ (3 * D) := by
          have h3a : n ^ 3 ≤ (2 ^ (D + 1)) ^ 3 * ((2 ^ p.b) ^ D) ^ 3 := by
            rw [← mul_pow]; exact Nat.pow_le_pow_left hB_powD 3
          have h3b : (2 ^ (D + 1)) ^ 3 ≤ (2 ^ (D + 1)) ^ (3 * D) :=
            Nat.pow_le_pow_right Nat.one_le_two_pow (by nlinarith)
          have h3c : ((2 ^ p.b) ^ D) ^ 3 = (2 ^ p.b) ^ (3 * D) := by rw [← pow_mul, Nat.mul_comm]
          rw [h3c] at h3a
          exact le_trans h3a (Nat.mul_le_mul_right _ h3b)
        have hmul : (2 ^ (D + 1)) ^ (3 * D) * ((2 * n) * (p.r * w) ^ (3 * D)) ≤
            (2 ^ (D + 1)) ^ (3 * D) * (2 ^ p.b) ^ (3 * D) := by
          have h2n_le : 2 * n * n ≤ n ^ 3 := by
            have : n ^ 3 = n * n * n := by ring
            have : 2 * n * n ≤ n * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hn2)
            omega
          calc
            (2 ^ (D + 1)) ^ (3 * D) * ((2 * n) * (p.r * w) ^ (3 * D))
                = (2 * n) * (p.r * w * 2 ^ (D + 1)) ^ (3 * D) := by rw [mul_pow]; ring
            _ ≤ (2 * n) * n := Nat.mul_le_mul_left _ h1
            _ ≤ n ^ 3 := h2n_le
            _ ≤ (2 ^ (D + 1)) ^ (3 * D) * (2 ^ p.b) ^ (3 * D) := h3
        exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (Nat.two_pow_pos (D + 1)))
      have hrat_3D : (((p.r * w : Nat) : ℚ) / ((2 ^ p.b : Nat) : ℚ)) ^ (3 * D) ≤
          (1 / (2 * (n : ℚ))) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
        exact_mod_cast hratio3D
      calc
        (((p.r * w : Nat) : ℚ) / ((2 ^ p.b : Nat) : ℚ)) ^ p.t
            = ((((p.r * w : Nat) : ℚ) / ((2 ^ p.b : Nat) : ℚ)) ^ (3 * D)) ^ (2 * c + 5) := by
              dsimp only [p, aw85LayerParam]; rw [pow_mul]
        _ ≤ (1 / (2 * (n : ℚ))) ^ (2 * c + 5) := pow_le_pow_left₀ (by positivity) hrat_3D _
        _ = ((1 / 2 : ℚ) ^ (2 * c + 5)) / (n : ℚ) ^ (2 * c + 5) := by
              rw [div_pow, one_pow, mul_pow, div_pow, one_pow, div_div]
        _ ≤ (1 / 2 : ℚ) / (n : ℚ) ^ (2 * c + 5) := by
              have hhalf_le : (1 / 2 : ℚ) ^ (2 * c + 5) ≤ (1 / 2 : ℚ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              rw [pow_one] at hhalf_le
              exact div_le_div_of_nonneg_right hhalf_le (by positivity)
    have hhw : w - 1 + 1 = w := by omega
    rw [hhw] at hterm2
    change stageFailBound p (w - 1) ≤ 1 / (n : ℚ) ^ (2 * c + 5)
    unfold stageFailBound
    rw [hhw]
    have hsum_half : (1 / 2 : ℚ) / (n : ℚ) ^ (2 * c + 5) +
        (1 / 2 : ℚ) / (n : ℚ) ^ (2 * c + 5) = 1 / (n : ℚ) ^ (2 * c + 5) := by ring
    linarith
  -- Collect a uniform threshold `N_fail` for all `j ≤ d`.
  have hall_layers : ∃ N₁ : Nat, ∀ j ≤ d, ∀ n ≥ N₁,
      let w := aw85LayerWidth d c m j
      let p := aw85LayerParam d c m n w
      stageFailBound p (w - 1) ≤ 1 / (n : ℚ) ^ (2 * c + 5) := by
    refine ⟨(List.range (d + 1)).foldr (fun j acc => max (Classical.choose (hlayer_fail j)) acc) 0,
      fun j hj n hn => ?_⟩
    have hmem : j ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
    have hle := (foldr_max_le_iff (List.range (d + 1)) (fun j => Classical.choose (hlayer_fail j)) _).mp
      le_rfl j hmem
    exact Classical.choose_spec (hlayer_fail j) n (le_trans hle hn)
  obtain ⟨N_seed, hN_seed⟩ := aw85SeedLen_pow_le d c m hm
  obtain ⟨N_fail, hN_fail⟩ := hall_layers
  let W_max := aw85LayerWidth d c m (d + 1)
  let C_const := (d + 1) * W_max * 2 ^ W_max
  refine ⟨max 2 (max N_seed (max N_fail C_const)), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_seed : N_seed ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_fail : N_fail ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_const : C_const ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  refine ⟨hN_seed n hn_seed, fun C hWF hDep hSize => ?_⟩
  -- Compile `C : AWAC0 n` to `C₀ : AWStageCirc n` with `stageDepth ≤ d`, `maxTreeDepth = 0`,
  -- `maxLeafWidth ≤ 1 = aw85LayerWidth d c m 0`, and `gates.length ≤ n ^ c`!
  have ⟨hWF0, hLen0, hDep0, hTD0, hLW0⟩ := compileAWAC0_props C hWF
  have heval0 : C.eval = (compileAWAC0 C).eval := funext fun x => (eval_compileAWAC0 C x).symm
  rw [heval0]
  -- Prove by induction on `ℓ ≤ d + 1` (remaining layers from `j = d + 1 - ℓ` down to `0`)!
  have hleafK_ge : ∀ (ℓ j : Nat), ℓ + j = d + 1 →
      ∀ p ∈ aw85ScheduleAux d c m n ℓ j, p.k ≤ aw85LeafK d c m n := by
    have hsub : ∀ (ℓ j : Nat) (p : AWStageParam),
        p ∈ aw85ScheduleAux d c m n ℓ j → p.k ≤ scheduleMaxK (aw85ScheduleAux d c m n ℓ j) := by
      intro ℓ j p hp
      exact (foldr_max_le_iff _ AWStageParam.k _).mp le_rfl p hp
    -- Actually prove `aw85ScheduleAux d c m n ℓ j` is a suffix of `aw85Schedule d c m n`!
    have hsuf : ∀ (a b : Nat) (p : AWStageParam),
        p ∈ aw85ScheduleAux d c m n b a → p ∈ aw85ScheduleAux d c m n (a + b) 0 := by
      intro a
      induction a with
      | zero => intro b p hp; simpa using hp
      | succ a ih =>
          intro b p hp
          have h1 : p ∈ aw85ScheduleAux d c m n (b + 1) a := by
            simp only [aw85ScheduleAux, List.mem_append]
            exact Or.inr hp
          have h2 := ih (b + 1) p h1
          rwa [show a + (b + 1) = a + 1 + b by omega] at h2
    intro ℓ j hsum p hp
    have hmem : p ∈ aw85Schedule d c m n := by
      have := hsuf j ℓ p hp
      rwa [show j + ℓ = d + 1 by omega] at this
    exact le_trans ((foldr_max_le_iff _ AWStageParam.k _).mp le_rfl p hmem) (le_max_right _ _)
  have hWidthMono : ∀ j₁ j₂ : Nat, j₁ ≤ j₂ → aw85LayerWidth d c m j₁ ≤ aw85LayerWidth d c m j₂ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step k _ ih =>
        have h1 : 1 ≤ 3 * (4 * m * (d + 1) * aw85LayerWidth d c m k) * (2 * c + 5) :=
          Nat.mul_pos (Nat.mul_pos (by omega)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hm) (Nat.succ_pos d))
              (one_le_aw85LayerWidth d c m hm k))) (by omega)
        exact le_trans ih (Nat.le_mul_of_pos_right _ h1)
  have hIter :
      ∀ (ℓ j : Nat) (hsum : ℓ + j = d + 1) (C' : AWStageCirc n),
        C'.WellFormed → C'.gates.length ≤ n ^ c →
        C'.stageDepth + 1 ≤ ℓ → C'.maxTreeDepth = 0 →
        C'.maxLeafWidth ≤ aw85LayerWidth d c m j →
        |probEvent (iterPRGDist n (aw85LeafK d c m n) (aw85ScheduleAux d c m n ℓ j)) C'.eval -
          probEvent (unifDist (Fin n → Bool)) C'.eval| ≤
          ((2 ^ scheduleSumB (aw85ScheduleAux d c m n ℓ j) : Nat) : ℚ) *
            ((ℓ : ℚ) * ((W_max : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ W_max) *
              (1 / (n : ℚ) ^ (2 * c + 5)))) := by
    intro ℓ
    induction ℓ with
    | zero => intro j _ _ _ _ hd _; omega
    | succ ℓ ih =>
        intro j hsum C' hWF' hS' hd' hTD' hLW'
        let w := aw85LayerWidth d c m j
        let p := aw85LayerParam d c m n w
        have hpk : p.k ≤ aw85LeafK d c m n := by
          have hw1 := one_le_aw85LayerWidth d c m hm j
          have hmem : p ∈ aw85ScheduleAux d c m n (ℓ + 1) j := by
            simp only [aw85ScheduleAux, List.mem_append, List.mem_replicate]
            exact Or.inl ⟨by omega, rfl⟩
          exact hleafK_ge (ℓ + 1) j hsum p hmem
        have hrw : p.r * w ≤ p.k := le_max_left _ _
        have htk : p.t ≤ p.k := le_max_right _ _
        have hrepB :
            scheduleSumB (aw85ScheduleAux d c m n (ℓ + 1) j) =
              w * p.b + scheduleSumB (aw85ScheduleAux d c m n ℓ (j + 1)) := by
          simp only [aw85ScheduleAux]
          have hgen : ∀ (q : Nat) (ps : List AWStageParam),
              scheduleSumB (List.replicate q p ++ ps) = q * p.b + scheduleSumB ps := by
            intro q ps
            induction q with
            | zero => simp [scheduleSumB]
            | succ q ihq =>
                simp only [List.replicate_succ, List.cons_append, scheduleSumB, List.foldr_cons] at ihq ⊢
                rw [ihq]; ring
          exact hgen w _
        have hfail_j : stageFailBound p (w - 1) ≤ 1 / (n : ℚ) ^ (2 * c + 5) :=
          hN_fail j (by omega) n hn_fail
        have hw_le_W : w ≤ W_max := hWidthMono j (d + 1) (by omega)
        have hwt_le_W : w * p.t ≤ W_max := by
          have hnext : aw85LayerWidth d c m (j + 1) = w * p.t := rfl
          rw [← hnext]
          exact hWidthMono (j + 1) (d + 1) (by omega)
        -- Apply `iterPRG_collapse_layer` to reduce width `w → 0`!
        cases ℓ with
        | zero =>
            -- Base layer (`ℓ = 0`, `stageDepth = 0`): after collapsing width `w → 0`, circuit is a
            -- single depth-`≤ w * p.t ≤ aw85LeafK` decision tree -> EXACT ERROR `0`!
            have hd0 : C'.stageDepth = 0 := by omega
            have hSub0 : ∀ C'' : AWStageCirc n, C''.WellFormed → C''.gates.length ≤ n ^ c →
                C''.stageDepth ≤ 0 → C''.maxTreeDepth ≤ 0 + w * p.t → C''.maxLeafWidth = 0 →
                |probEvent (iterPRGDist n (aw85LeafK d c m n) (aw85ScheduleAux d c m n 0 (j + 1))) C''.eval -
                  probEvent (unifDist (Fin n → Bool)) C''.eval| ≤ 0 := by
              intro C'' h1 _ h3 h4 h5
              obtain ⟨T, hTd, hTeval⟩ := stageCirc_depth_zero_to_dt C'' h1
                (Nat.eq_zero_of_le_zero h3) h4 h5
              have hTle : T.depth ≤ aw85LeafK d c m n :=
                le_trans hTd (le_trans (by simpa using hwt_le_W) (le_max_left _ _))
              have hEq : C''.eval = T.eval := funext fun x => (hTeval x).symm
              rw [hEq, kWise_fools_shallow_dt
                (iterPRGDist_isKWiseUniform n (aw85LeafK d c m n) _ _ le_rfl) T hTle, sub_self, abs_zero]
            have hcol := iterPRG_collapse_layer (d' := 0) (S := n ^ c) p
              (aw85ScheduleAux d c m n 0 (j + 1)) hpk htk w 0 hrw le_rfl hSub0
              C' hWF' hS' (Nat.le_of_eq hd0) (Nat.le_of_eq hTD') hLW'
            simp only [aw85ScheduleAux, List.append_nil] at hcol ⊢
            have hpowB : ((2 ^ p.b : Nat) : ℚ) ^ w =
                ((2 ^ scheduleSumB (List.replicate w p) : Nat) : ℚ) := by
              have hrep0 : scheduleSumB (List.replicate w p) = w * p.b := by
                simpa [aw85ScheduleAux, scheduleSumB] using hrepB
              rw [hrep0, Nat.mul_comm w p.b, pow_mul]
              push_cast
              rfl
            have h2w : ((2 : ℚ) ^ (w * p.t)) ≤ ((2 : ℚ) ^ W_max) := by
              exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hwt_le_W
            have hwq : (w : ℚ) ≤ (W_max : ℚ) := by exact_mod_cast hw_le_W
            have hinner :
                (w : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ (w * p.t)) * stageFailBound p (w - 1) + 0 ≤
                  (1 : ℚ) * ((W_max : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ W_max) *
                    (1 / (n : ℚ) ^ (2 * c + 5))) := by
              rw [add_zero, one_mul]
              have h1 : (w : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ (w * p.t)) ≤
                  (W_max : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ W_max) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hwq (by positivity)) h2w
                  (by positivity) (by positivity)
              exact mul_le_mul h1 hfail_j (stageFailBound_nonneg p (w - 1)) (by positivity)
            simp only [zero_add] at hcol ⊢
            calc
              |probEvent (iterPRGDist n (aw85LeafK d c m n) (List.replicate w p)) C'.eval -
                  probEvent (unifDist (Fin n → Bool)) C'.eval|
                  ≤ ((2 ^ p.b : Nat) : ℚ) ^ w *
                      ((w : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ (w * p.t)) *
                        stageFailBound p (w - 1) + 0) := hcol
              _ ≤ ((2 ^ scheduleSumB (List.replicate w p) : Nat) : ℚ) *
                    (((1 : Nat) : ℚ) * ((W_max : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ W_max) *
                      (1 / (n : ℚ) ^ (2 * c + 5)))) := by
                    rw [hpowB, Nat.cast_one]
                    exact mul_le_mul_of_nonneg_left hinner (by positivity)
        | succ ℓ' =>
            -- Inductive layer (`ℓ = ℓ' + 1`): collapse width `w → 0`, then apply zero-error
            -- `mergeZeroWidthStage` and invoke IH on `(ℓ' + 1, j + 1)`!
            set E_unit : ℚ := (W_max : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ W_max) *
              (1 / (n : ℚ) ^ (2 * c + 5))
            set B_rest : ℚ := ((2 ^ scheduleSumB (aw85ScheduleAux d c m n (ℓ' + 1) (j + 1)) : Nat) : ℚ)
            have hSubRec : ∀ C'' : AWStageCirc n, C''.WellFormed → C''.gates.length ≤ n ^ c →
                C''.stageDepth ≤ ℓ' + 1 → C''.maxTreeDepth ≤ 0 + w * p.t → C''.maxLeafWidth = 0 →
                |probEvent (iterPRGDist n (aw85LeafK d c m n) (aw85ScheduleAux d c m n (ℓ' + 1) (j + 1)))
                    C''.eval -
                  probEvent (unifDist (Fin n → Bool)) C''.eval| ≤
                  B_rest * (((ℓ' + 1 : Nat) : ℚ) * E_unit) := by
              intro C'' h1 h2 h3 h4 h5
              have hM_eval : C''.eval = (mergeZeroWidthStage C'').eval :=
                funext fun x => (eval_mergeZeroWidthStage C'' h1 h5 x).symm
              have h4' : C''.maxTreeDepth ≤ w * p.t := by omega
              have ⟨hMWF, hMLen, hMDep, hMTD, hMLW⟩ := mergeZeroWidthStage_props C'' h1 h4'
              rw [hM_eval]
              exact ih (j + 1) (by omega) (mergeZeroWidthStage C'') hMWF (hMLen ▸ h2)
                (by omega) hMTD hMLW
            have hcol := iterPRG_collapse_layer (d' := ℓ' + 1) (S := n ^ c) p
              (aw85ScheduleAux d c m n (ℓ' + 1) (j + 1)) hpk htk w 0 hrw
              (by positivity) hSubRec C' hWF' hS' (by omega) (Nat.le_of_eq hTD') hLW'
            have hB_ge1 : (1 : ℚ) ≤ B_rest := by
              dsimp only [B_rest]
              exact_mod_cast Nat.one_le_two_pow
            have h2w : ((2 : ℚ) ^ (0 + w * p.t)) ≤ ((2 : ℚ) ^ W_max) := by
              exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 0 + w * p.t ≤ W_max)
            have hwq : (w : ℚ) ≤ (W_max : ℚ) := by exact_mod_cast hw_le_W
            have hterm_le :
                (w : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ (0 + w * p.t)) * stageFailBound p (w - 1) ≤
                  E_unit := by
              have h1 : (w : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ (0 + w * p.t)) ≤
                  (W_max : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ W_max) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hwq (by positivity)) h2w
                  (by positivity) (by positivity)
              exact mul_le_mul h1 hfail_j (stageFailBound_nonneg p (w - 1)) (by positivity)
            have hterm_B :
                (w : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ (0 + w * p.t)) * stageFailBound p (w - 1) +
                  B_rest * (((ℓ' + 1 : Nat) : ℚ) * E_unit) ≤
                B_rest * (((ℓ' + 1 + 1 : Nat) : ℚ) * E_unit) := by
              have hE_nn : 0 ≤ E_unit := by positivity
              have h1 : E_unit ≤ B_rest * E_unit := by nlinarith
              have hring : B_rest * E_unit + B_rest * (((ℓ' + 1 : Nat) : ℚ) * E_unit) =
                  B_rest * (((ℓ' + 1 + 1 : Nat) : ℚ) * E_unit) := by push_cast; ring
              linarith
            have hpow_comb :
                ((2 ^ p.b : Nat) : ℚ) ^ w * B_rest =
                  ((2 ^ scheduleSumB (aw85ScheduleAux d c m n (ℓ' + 1 + 1) j) : Nat) : ℚ) := by
              rw [hrepB, pow_add, Nat.mul_comm w p.b, pow_mul]
              dsimp only [B_rest]
              push_cast
              ring
            calc
              |probEvent (iterPRGDist n (aw85LeafK d c m n) (aw85ScheduleAux d c m n (ℓ' + 1 + 1) j))
                  C'.eval -
                probEvent (unifDist (Fin n → Bool)) C'.eval|
                  ≤ ((2 ^ p.b : Nat) : ℚ) ^ w *
                      ((w : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ (0 + w * p.t)) *
                        stageFailBound p (w - 1) +
                      B_rest * (((ℓ' + 1 : Nat) : ℚ) * E_unit)) := hcol
              _ ≤ ((2 ^ p.b : Nat) : ℚ) ^ w *
                    (B_rest * (((ℓ' + 1 + 1 : Nat) : ℚ) * E_unit)) :=
                    mul_le_mul_of_nonneg_left hterm_B (by positivity)
              _ = ((2 ^ scheduleSumB (aw85ScheduleAux d c m n (ℓ' + 1 + 1) j) : Nat) : ℚ) *
                    (((ℓ' + 1 + 1 : Nat) : ℚ) * E_unit) := by
                    rw [← mul_assoc, hpow_comb]
  -- Apply `hIter` to `ℓ = d + 1, j = 0` and simplify the final bound to `≤ 1 / n ^ c`!
  have hmain := hIter (d + 1) 0 (by omega) (compileAWAC0 C) hWF0 (hLen0 ▸ hSize)
    (by omega) hTD0 hLW0
  have hB_le_n : ((2 ^ scheduleSumB (aw85Schedule d c m n) : Nat) : ℚ) ≤ (n : ℚ) := by
    have hsumB := scheduleSumB_aw85Schedule_le d c m n hm
    have h1 : scheduleSumB (aw85Schedule d c m n) ≤ Nat.log 2 n := by
      have : scheduleSumB (aw85Schedule d c m n) ≤ 4 * m * scheduleSumB (aw85Schedule d c m n) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) h1) (Nat.pow_log_le_self 2 (by omega))
  have hC_le_n : ((C_const : Nat) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn_const
  calc
    |probEvent (aw85PRGDist d c m n) (compileAWAC0 C).eval -
        probEvent (unifDist (Fin n → Bool)) (compileAWAC0 C).eval|
        ≤ ((2 ^ scheduleSumB (aw85Schedule d c m n) : Nat) : ℚ) *
            (((d + 1 : Nat) : ℚ) * ((W_max : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ W_max) *
              (1 / (n : ℚ) ^ (2 * c + 5)))) := hmain
    _ ≤ (n : ℚ) * (((C_const : Nat) : ℚ) * ((n : ℚ) ^ c) * (1 / (n : ℚ) ^ (2 * c + 5))) := by
          have heqC :
              ((d + 1 : Nat) : ℚ) * ((W_max : ℚ) * ((n ^ c : Nat) : ℚ) * ((2 : ℚ) ^ W_max) *
                (1 / (n : ℚ) ^ (2 * c + 5))) =
              ((C_const : Nat) : ℚ) * ((n : ℚ) ^ c) * (1 / (n : ℚ) ^ (2 * c + 5)) := by
            dsimp only [C_const]; push_cast; ring
          rw [heqC]
          exact mul_le_mul_of_nonneg_right hB_le_n (by positivity)
    _ ≤ (n : ℚ) * ((n : ℚ) * ((n : ℚ) ^ c) * (1 / (n : ℚ) ^ (2 * c + 5))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le_n (by positivity))
              (by positivity)) (by positivity)
    _ ≤ 1 / (n : ℚ) ^ c := by
          have hpow : (n : ℚ) ^ (2 * c + 5) = (n : ℚ) ^ c * ((n : ℚ) ^ c * (n : ℚ) ^ 5) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have h5 : (n : ℚ) * (n : ℚ) ≤ (n : ℚ) ^ 5 := by
            have h1 : n * n ≤ n ^ 5 := by
              have : n ^ 5 = (n * n) * (n * n * n) := by ring
              have : 1 ≤ n * n * n := by nlinarith
              nlinarith
            exact_mod_cast h1
          rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have hleft : (n : ℚ) * ((n : ℚ) * (n : ℚ) ^ c) * (n : ℚ) ^ c =
              ((n : ℚ) * (n : ℚ)) * ((n : ℚ) ^ c * (n : ℚ) ^ c) := by ring
          have hright : (n : ℚ) ^ (2 * c + 5) = (n : ℚ) ^ 5 * ((n : ℚ) ^ c * (n : ℚ) ^ c) := by
            rw [hpow]; ring
          rw [hleft, hright]
          exact mul_le_mul_of_nonneg_right h5 (by positivity)

end SublinearAC0PRG

end PNP.AW85IteratedSimplificationCore
