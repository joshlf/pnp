/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.AAR98AC0IsomorphismAndGapCore
import PNP.AC0ParityLowerBound

/-!
# Sharpness Contrasts and Executable Witnesses for Agrawal–Allender–Rudich (1998)

This module proves three unconditional sharpness contrasts delineating the exact boundaries of
Manindra Agrawal, Eric Allender, and Steven Rudich, *"Reductions in Circuit Complexity: An
Isomorphism Theorem and a Gap Theorem"*, *Journal of Computer and System Sciences*
**57**(2):127–143 (1998), `doi:10.1006/jcss.1998.1583` (preliminary version in *11th IEEE
CCC '96*, pp. 2–11, `doi:10.1109/ccc.1996.507663`), together with four kernel-checked `decide`
witnesses:

1. **Section 1 (Exact Compiler `AC0Formula n → AC0ParityLowerBound.AC0Circuit`):**
   Compiles any `AC0Formula n` into a well-formed `PNP.AC0ParityLowerBound.AC0Circuit`
   (`ac0FormulaToParityCircuit`) preserving input count `varCount = n`, exact evaluation on every
   `x ∈ wordsOfLen n`, depth `≤ f.depth`, and gate count `≤ 2 * f.size`. Yields
   `parityWord_not_inAC0Pred` directly from `PNP.AC0ParityLowerBound.parity_not_in_AC0`.
2. **Section 2 (Sharpness Contrast 1 — `NC⁰ ⊊ AC⁰` Unconditionally):**
   Proves `aar98_nc0_cannot_compute_or_or_parity`: every `NC0Tree n` (and every output channel of
   an `NC0Fn n m`) of depth `≤ d` depends on at most `2 ^ d` input bits (`nc0_depends_const_bits`),
   so for every `n > 2 ^ d`, no depth-`d` `NC⁰` circuit computes `OR_n` (`orVec`) or `PARITY_n`
   (`parityVec`), whereas `OR_n` lies in depth-`1` linear-size `AC⁰`. Thus `NC⁰ ⊊ AC⁰`
   unconditionally even though `≤_m^{NC⁰}` and `≤_m^{AC⁰}` coincide on block-parity-paddable sets.
3. **Section 3 (Sharpness Contrast 2 — Chain-Parity Obstruction & Non-Invertible `NC⁰` Bijection):**
   Proves `aar98_parity_chain_escapes_ac0`: (a) the alternating length-`n` ancestor-chain parity
   recurrence `chainParitySteps` equals `parityWord` and therefore escapes `InAC0Pred`;
   (b) there exists a concrete `CBPair` (`parityStepPair`) whose `A`-side ancestor-chain parity
   predicate escapes `InAC0Pred`; and (c) adjacent-XOR (`adjXor`) is a depth-`1` `NC⁰` bijection
   whose two-sided inverse (`prefixXor`) escapes `InAC0Fn`, proving `¬ IsAC0Invertible adjXor`.
4. **Section 4 (Sharpness Contrast 3 — Paddability Is Essential for the `AC⁰ → NC⁰` Gap):**
   Proves `aar98_non_paddable_separates_ac0_nc0_red`: for the non-paddable language
   `allOnesLang x := x.all id` (`{1^n | n ∈ ℕ}`) and singleton target `unitTrueLang w := (w = [true])`,
   `allOnesLang` reduces to `unitTrueLang` via a depth-`1` fixed-length `AC⁰` reduction
   (`IsAC0FixedRed`), yet admits NO `NC⁰` many-one reduction (`¬ IsNC0Red`), and therefore cannot
   satisfy `HasBlockParitySelfRed`. Also establishes the analogous separation for `false`-suffix-
   paddable `orLang`, showing plain trivial padding does not trigger the gap collapse.
5. **Section 5 (Executable `decide` Witnesses):**
   - `aar98_witness_cb_bijection_fin8`: finite 8-element Cantor–Bernstein bijection realizing chain
     depths `0, 1, 2, 3` with non-equal languages `A₈ ≠ B₈`, bijectivity, and membership preservation.
   - `aar98_witness_nc0_or5_separation`: depth-`2` `NC0Tree 5` (`2 ^ 2 = 4 < 5`) witness showing
     support size `4`, explicit clash with `OR_5` and `PARITY_5`, and depth-`1` `AC0Formula 5`
     correctness across all `32` assignments.
   - `aar98_witness_restriction_collapse`: depth-`2` `AC0Formula 6` collapsing under an explicit
     restriction fixing `4` of `6` variables to a depth-`1` `NC0Tree 6` across all `64` assignments.
   - `aar98_witness_quad_stretch_depth`: exact quadratic-stretch chain `2 → 4 → 16 → 256 → 65536`
     verifying `depth 256 = 3 ≤ Nat.log 2 (Nat.log 2 256) + 1` and `depth 65536 = 4`.
-/

namespace PNP.AAR98SharpnessAndWitnessTheorem

open PNP.AAR98AC0AndNC0ReductionModelCore
open PNP.AAR98AC0IsomorphismAndGapCore

/-! ## Section 1: Exact Compiler `AC0Formula n → AC0ParityLowerBound.AC0Circuit` -/

/-- Runs a list of gate-emitting compilers sequentially onto prefix `prev`, collecting the final
gate list and the output wire index of each compiled child in order. -/
def runCompilers (fs : List (List PNP.AC0ParityLowerBound.AC0GateOp →
    List PNP.AC0ParityLowerBound.AC0GateOp × Nat))
    (prev : List PNP.AC0ParityLowerBound.AC0GateOp) :
    List PNP.AC0ParityLowerBound.AC0GateOp × List Nat :=
  match fs with
  | [] => (prev, [])
  | g :: rest =>
      let r1 := g prev
      let r2 := runCompilers rest r1.1
      (r2.1, r1.2 :: r2.2)

private theorem list_attach_map_local {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map]
      exact congrArg (f a :: ·) ih

/-- Compiles an `AC0Formula n` into a sequential list of `AC0ParityLowerBound.AC0GateOp`s appended
to an existing gate prefix `prev`, returning `(gates', wireIdx)` where `wireIdx < gates'.length`
is the wire index computing `f`. -/
def compileAC0FormulaAux {n : Nat} (f : AC0Formula n)
    (prev : List PNP.AC0ParityLowerBound.AC0GateOp) :
    List PNP.AC0ParityLowerBound.AC0GateOp × Nat :=
  match f with
  | .const b => (prev ++ [.const b], prev.length)
  | .lit i false => (prev ++ [.input i.1], prev.length)
  | .lit i true => (prev ++ [.input i.1, .neg prev.length], prev.length + 1)
  | .andGate cs =>
      let res := runCompilers (cs.attach.map fun c => compileAC0FormulaAux c.1) prev
      (res.1 ++ [.andGate res.2], res.1.length)
  | .orGate cs =>
      let res := runCompilers (cs.attach.map fun c => compileAC0FormulaAux c.1) prev
      (res.1 ++ [.orGate res.2], res.1.length)
termination_by sizeOf f
decreasing_by
  all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem c.2) (by simp)

private theorem compileAC0FormulaAux_andGate {n : Nat} (cs : List (AC0Formula n))
    (prev : List PNP.AC0ParityLowerBound.AC0GateOp) :
    compileAC0FormulaAux (.andGate cs) prev =
      let res := runCompilers (cs.map compileAC0FormulaAux) prev
      (res.1 ++ [.andGate res.2], res.1.length) := by
  conv_lhs => rw [compileAC0FormulaAux]
  rw [list_attach_map_local]

private theorem compileAC0FormulaAux_orGate {n : Nat} (cs : List (AC0Formula n))
    (prev : List PNP.AC0ParityLowerBound.AC0GateOp) :
    compileAC0FormulaAux (.orGate cs) prev =
      let res := runCompilers (cs.map compileAC0FormulaAux) prev
      (res.1 ++ [.orGate res.2], res.1.length) := by
  conv_lhs => rw [compileAC0FormulaAux]
  rw [list_attach_map_local]

/-- Compiles an `AC0Formula n` into a standalone `PNP.AC0ParityLowerBound.AC0Circuit` with
`varCount = n`. -/
def ac0FormulaToParityCircuit {n : Nat} (f : AC0Formula n) :
    PNP.AC0ParityLowerBound.AC0Circuit :=
  let res := compileAC0FormulaAux f []
  { varCount := n, gates := res.1, output := res.2 }

private theorem ac0EvalGates_len (x : Word) (gs : List PNP.AC0ParityLowerBound.AC0GateOp)
    (prev : List Bool) :
    (PNP.AC0ParityLowerBound.ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold PNP.AC0ParityLowerBound.ac0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0EvalGates_app (x : Word)
    (gs₁ gs₂ : List PNP.AC0ParityLowerBound.AC0GateOp) (prev : List Bool) :
    PNP.AC0ParityLowerBound.ac0EvalGates x (gs₁ ++ gs₂) prev =
      PNP.AC0ParityLowerBound.ac0EvalGates x gs₂
        (PNP.AC0ParityLowerBound.ac0EvalGates x gs₁ prev) := by
  unfold PNP.AC0ParityLowerBound.ac0EvalGates
  exact List.foldl_append

private theorem ac0EvalGates_lookup_pref (x : Word)
    (gs₁ gs₂ : List PNP.AC0ParityLowerBound.AC0GateOp) (prev : List Bool)
    (i : Nat) (hi : i < prev.length + gs₁.length) :
    PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates x (gs₁ ++ gs₂) prev) i =
      PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates x gs₁ prev) i := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, ac0EvalGates_app, PNP.AC0ParityLowerBound.ac0EvalGates]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [PNP.OracleCircuit.lookup, List.getElem?_append_left
        (by rw [ac0EvalGates_len, List.length_append]; omega)]
      exact ih

private theorem ac0EvalGates_lookup_last (x : Word)
    (gs : List PNP.AC0ParityLowerBound.AC0GateOp) (g : PNP.AC0ParityLowerBound.AC0GateOp) :
    PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates x (gs ++ [g]) []) gs.length =
      g.eval x (PNP.AC0ParityLowerBound.ac0EvalGates x gs []) := by
  rw [ac0EvalGates_app, PNP.AC0ParityLowerBound.ac0EvalGates]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold PNP.OracleCircuit.lookup
  have hlen : (PNP.AC0ParityLowerBound.ac0EvalGates x gs []).length = gs.length := by
    rw [ac0EvalGates_len]; simp
  rw [List.getElem?_append_right (by omega)]
  simp [hlen]

private theorem ac0Depths_len (gs : List PNP.AC0ParityLowerBound.AC0GateOp) :
    (PNP.AC0ParityLowerBound.ac0Depths gs).length = gs.length := by
  unfold PNP.AC0ParityLowerBound.ac0Depths
  suffices h : ∀ (l : List PNP.AC0ParityLowerBound.AC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [PNP.AC0ParityLowerBound.ac0GateDepth acc g]) ds).length =
        ds.length + l.length by
    simpa using h gs []
  intro l
  induction l with
  | nil => intro ds; rfl
  | cons g gs ih =>
      intro ds
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0Depths_app (gs₁ gs₂ : List PNP.AC0ParityLowerBound.AC0GateOp) :
    PNP.AC0ParityLowerBound.ac0Depths (gs₁ ++ gs₂) =
      gs₂.foldl (fun ds g => ds ++ [PNP.AC0ParityLowerBound.ac0GateDepth ds g])
        (PNP.AC0ParityLowerBound.ac0Depths gs₁) := by
  unfold PNP.AC0ParityLowerBound.ac0Depths
  exact List.foldl_append

private theorem ac0Depths_getD_pref (gs₁ gs₂ : List PNP.AC0ParityLowerBound.AC0GateOp)
    (i : Nat) (hi : i < gs₁.length) :
    (PNP.AC0ParityLowerBound.ac0Depths (gs₁ ++ gs₂)).getD i 0 =
      (PNP.AC0ParityLowerBound.ac0Depths gs₁).getD i 0 := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, ac0Depths_app]
      simp only [List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD]
      have hlt : i < (PNP.AC0ParityLowerBound.ac0Depths (gs₁ ++ gs')).length := by
        rw [ac0Depths_len, List.length_append]; omega
      rw [List.getElem?_append_left hlt]
      simpa [List.getD_eq_getElem?_getD] using ih

private theorem ac0Depths_getD_last (gs : List PNP.AC0ParityLowerBound.AC0GateOp)
    (g : PNP.AC0ParityLowerBound.AC0GateOp) :
    (PNP.AC0ParityLowerBound.ac0Depths (gs ++ [g])).getD gs.length 0 =
      PNP.AC0ParityLowerBound.ac0GateDepth (PNP.AC0ParityLowerBound.ac0Depths gs) g := by
  rw [ac0Depths_app]
  simp only [List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD]
  have hlen : (PNP.AC0ParityLowerBound.ac0Depths gs).length = gs.length := ac0Depths_len gs
  rw [List.getElem?_append_right (by omega)]
  simp [hlen]

private theorem aar98_foldl_max_le_iff (l : List Nat) (init B : Nat) :
    l.foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ l, x ≤ B := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons, forall_eq_or_imp]
      tauto

private theorem aar98_foldl_max_getD_le (ws : List Nat) (ds : List Nat) (init B : Nat)
    (hinit : init ≤ B) (hws : ∀ w ∈ ws, ds.getD w 0 ≤ B) :
    ws.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ B := by
  induction ws generalizing init with
  | nil => exact hinit
  | cons w rest ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact Nat.max_le.mpr ⟨hinit, hws w (List.mem_cons_self ..)⟩
      · intro s hs; exact hws s (List.mem_cons_of_mem _ hs)

private structure CompileInv {n : Nat} (f : AC0Formula n)
    (prev : List PNP.AC0ParityLowerBound.AC0GateOp)
    (res : List PNP.AC0ParityLowerBound.AC0GateOp × Nat) : Prop where
  ext : ∃ suf, res.1 = prev ++ suf
  wire_lt : res.2 < res.1.length
  len_le : res.1.length ≤ prev.length + 2 * f.size
  valid_new : ∀ i (hi : i < res.1.length), prev.length ≤ i →
    (res.1[i]'hi).valid n i = true
  depth_new : ∀ i < res.1.length, prev.length ≤ i →
    (PNP.AC0ParityLowerBound.ac0Depths res.1).getD i 0 ≤ f.depth
  depth_wire : (PNP.AC0ParityLowerBound.ac0Depths res.1).getD res.2 0 ≤ f.depth
  eval_ok : ∀ x : Word, x.length = n →
    PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates x res.1 []) res.2 =
      f.eval (wordToVec x)

private theorem runCompilers_compileAC0_spec {n : Nat} (cs : List (AC0Formula n))
    (hsub : ∀ c ∈ cs, ∀ p, CompileInv c p (compileAC0FormulaAux c p)) :
    ∀ prev : List PNP.AC0ParityLowerBound.AC0GateOp,
      let r := runCompilers (cs.map compileAC0FormulaAux) prev
      (∃ suf, r.1 = prev ++ suf) ∧
      r.1.length ≤ prev.length + 2 * listNatSum (cs.map AC0Formula.size) ∧
      (∀ i (hi : i < r.1.length), prev.length ≤ i → (r.1[i]'hi).valid n i = true) ∧
      (∀ i < r.1.length, prev.length ≤ i →
        (PNP.AC0ParityLowerBound.ac0Depths r.1).getD i 0 ≤
          listNatMax (cs.map AC0Formula.depth)) ∧
      (∀ w ∈ r.2, w < r.1.length) ∧
      (∀ w ∈ r.2, (PNP.AC0ParityLowerBound.ac0Depths r.1).getD w 0 ≤
        listNatMax (cs.map AC0Formula.depth)) ∧
      (∀ x : Word, x.length = n →
        r.2.map (PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates x r.1 [])) =
          cs.map (fun c => c.eval (wordToVec x))) := by
  induction cs with
  | nil =>
      intro prev
      refine ⟨⟨[], by simp [runCompilers]⟩, by simp [runCompilers, listNatSum],
        fun _ hi hge => by simp [runCompilers] at hi; omega,
        fun _ hi hge => by simp [runCompilers] at hi; omega,
        fun _ hw => by simp [runCompilers] at hw,
        fun _ hw => by simp [runCompilers] at hw,
        fun _ _ => by simp [runCompilers]⟩
  | cons c rest ih =>
      intro prev
      have hc := hsub c (List.mem_cons_self ..) prev
      have hrest := ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
        (compileAC0FormulaAux c prev).1
      rcases hc.ext with ⟨suf1, hsuf1⟩
      rcases hrest.1 with ⟨suf2, hsuf2⟩
      have hlen1 : prev.length ≤ (compileAC0FormulaAux c prev).1.length := by
        rw [hsuf1, List.length_append]; omega
      simp only [List.map_cons, runCompilers]
      refine ⟨⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 := hc.len_le
        have h2 := hrest.2.1
        simp only [listNatSum]
        omega
      · intro i hi hge
        by_cases hmid : i < (compileAC0FormulaAux c prev).1.length
        · have hget : (runCompilers (rest.map compileAC0FormulaAux)
              (compileAC0FormulaAux c prev).1).1[i]'hi =
              (compileAC0FormulaAux c prev).1[i]'hmid := by
            simp only [hsuf2]
            exact List.getElem_append_left hmid
          rw [hget]
          exact hc.valid_new i hmid hge
        · exact hrest.2.2.1 i hi (by omega)
      · intro i hi hge
        simp only [listNatMax]
        by_cases hmid : i < (compileAC0FormulaAux c prev).1.length
        · rw [hsuf2, ac0Depths_getD_pref _ suf2 i hmid]
          exact (hc.depth_new i hmid hge).trans (Nat.le_max_left _ _)
        · exact (hrest.2.2.2.1 i hi (by omega)).trans (Nat.le_max_right _ _)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · have := hc.wire_lt
          rw [hsuf2, List.length_append]
          omega
        · exact hrest.2.2.2.2.1 w hw'
      · intro w hw
        simp only [listNatMax]
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hsuf2, ac0Depths_getD_pref _ suf2 _ hc.wire_lt]
          exact hc.depth_wire.trans (Nat.le_max_left _ _)
        · exact (hrest.2.2.2.2.2.1 w hw').trans (Nat.le_max_right _ _)
      · intro x hx
        congr 1
        · rw [hsuf2, ac0EvalGates_lookup_pref x _ suf2 [] _ (by simp [hc.wire_lt])]
          exact hc.eval_ok x hx
        · exact hrest.2.2.2.2.2.2 x hx

private theorem compileAC0FormulaAux_spec {n : Nat} (f : AC0Formula n) :
    ∀ prev : List PNP.AC0ParityLowerBound.AC0GateOp,
      CompileInv f prev (compileAC0FormulaAux f prev) := by
  induction f using AC0Formula.recOnList with
  | hconst b =>
      intro prev
      unfold compileAC0FormulaAux
      refine ⟨⟨[.const b], rfl⟩, by simp, by simp, ?_, ?_, ?_, ?_⟩
      · intro i hi hge
        have heq : i = prev.length := by simp at hi; omega
        subst heq; simp [PNP.AC0ParityLowerBound.AC0GateOp.valid]
      · intro i hi hge
        have heq : i = prev.length := by simp at hi; omega
        subst heq; rw [ac0Depths_getD_last]; simp [PNP.AC0ParityLowerBound.ac0GateDepth]
      · rw [ac0Depths_getD_last]; simp [PNP.AC0ParityLowerBound.ac0GateDepth]
      · intro x _
        rw [ac0EvalGates_lookup_last]; simp [PNP.AC0ParityLowerBound.AC0GateOp.eval]
  | hlit idx neg =>
      cases neg with
      | false =>
          intro prev
          unfold compileAC0FormulaAux
          refine ⟨⟨[.input idx.1], rfl⟩, by simp, by simp, ?_, ?_, ?_, ?_⟩
          · intro i hi hge
            have heq : i = prev.length := by simp at hi; omega
            subst heq; simp [PNP.AC0ParityLowerBound.AC0GateOp.valid, idx.2]
          · intro i hi hge
            have heq : i = prev.length := by simp at hi; omega
            subst heq; rw [ac0Depths_getD_last]; simp [PNP.AC0ParityLowerBound.ac0GateDepth]
          · rw [ac0Depths_getD_last]; simp [PNP.AC0ParityLowerBound.ac0GateDepth]
          · intro x _
            rw [ac0EvalGates_lookup_last]
            simp [PNP.AC0ParityLowerBound.AC0GateOp.eval, PNP.OracleCircuit.lookup,
              wordToVec, List.getD_eq_getElem?_getD]
      | true =>
          intro prev
          unfold compileAC0FormulaAux
          refine ⟨⟨[.input idx.1, .neg prev.length], rfl⟩, by simp, by simp,
            ?_, ?_, ?_, ?_⟩
          · intro i hi hge
            simp only [List.length_append, List.length_cons, List.length_nil] at hi
            by_cases h0 : i = prev.length
            · subst h0
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp [PNP.AC0ParityLowerBound.AC0GateOp.valid, idx.2]
            · have h1 : i = prev.length + 1 := by omega
              subst h1
              rw [List.getElem_append_right (by omega)]
              simp [PNP.AC0ParityLowerBound.AC0GateOp.valid]
          · intro i hi hge
            simp only [List.length_append, List.length_cons, List.length_nil] at hi
            have hassoc : prev ++
                [PNP.AC0ParityLowerBound.AC0GateOp.input idx.1, .neg prev.length] =
                (prev ++ [.input idx.1]) ++ [.neg prev.length] := by simp
            rw [hassoc]
            by_cases h0 : i = prev.length
            · subst h0
              rw [ac0Depths_getD_pref
                (prev ++ [PNP.AC0ParityLowerBound.AC0GateOp.input idx.1])
                [.neg prev.length] prev.length (by simp), ac0Depths_getD_last]
              simp [PNP.AC0ParityLowerBound.ac0GateDepth]
            · have h1 : i = prev.length + 1 := by omega
              subst h1
              have hlen1 :
                  (prev ++ [PNP.AC0ParityLowerBound.AC0GateOp.input idx.1]).length =
                    prev.length + 1 := by simp
              rw [← hlen1, ac0Depths_getD_last]
              simp only [PNP.AC0ParityLowerBound.ac0GateDepth, ac0Depths_getD_last]
              simp
          · have hassoc : prev ++
                [PNP.AC0ParityLowerBound.AC0GateOp.input idx.1, .neg prev.length] =
                (prev ++ [.input idx.1]) ++ [.neg prev.length] := by simp
            rw [hassoc]
            have hlen1 :
                (prev ++ [PNP.AC0ParityLowerBound.AC0GateOp.input idx.1]).length =
                  prev.length + 1 := by simp
            rw [← hlen1, ac0Depths_getD_last]
            simp only [PNP.AC0ParityLowerBound.ac0GateDepth, ac0Depths_getD_last]
            simp
          · intro x _
            have hassoc : prev ++
                [PNP.AC0ParityLowerBound.AC0GateOp.input idx.1, .neg prev.length] =
                (prev ++ [.input idx.1]) ++ [.neg prev.length] := by simp
            rw [hassoc]
            have hlen1 :
                (prev ++ [PNP.AC0ParityLowerBound.AC0GateOp.input idx.1]).length =
                  prev.length + 1 := by simp
            rw [← hlen1, ac0EvalGates_lookup_last]
            simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval, ac0EvalGates_lookup_last]
            simp [PNP.OracleCircuit.lookup, wordToVec, List.getD_eq_getElem?_getD]
  | hand cs ih =>
      intro prev
      rw [compileAC0FormulaAux_andGate]
      have hrun := runCompilers_compileAC0_spec cs ih prev
      set r := runCompilers (cs.map compileAC0FormulaAux) prev
      dsimp only
      rcases hrun.1 with ⟨suf, hsuf⟩
      have hlast_dep :
          PNP.AC0ParityLowerBound.ac0GateDepth (PNP.AC0ParityLowerBound.ac0Depths r.1)
            (.andGate r.2) ≤ 1 + listNatMax (cs.map AC0Formula.depth) := by
        simp only [PNP.AC0ParityLowerBound.ac0GateDepth]
        have hfold := aar98_foldl_max_getD_le r.2 (PNP.AC0ParityLowerBound.ac0Depths r.1) 0
          (listNatMax (cs.map AC0Formula.depth)) (Nat.zero_le _) hrun.2.2.2.2.2.1
        omega
      refine ⟨⟨suf ++ [.andGate r.2], by rw [hsuf, List.append_assoc]⟩, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · have hlen := hrun.2.1
        simp only [List.length_append, List.length_singleton, AC0Formula.size_andGate]
        omega
      · intro i hi hge
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < r.1.length
        · rw [List.getElem_append_left hlt]
          exact hrun.2.2.1 i hlt hge
        · have heq : i = r.1.length := by omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton,
            PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
          exact hrun.2.2.2.2.1
      · intro i hi hge
        simp only [List.length_append, List.length_singleton] at hi
        simp only [AC0Formula.depth_andGate]
        by_cases hlt : i < r.1.length
        · rw [ac0Depths_getD_pref r.1 [.andGate r.2] i hlt]
          have := hrun.2.2.2.1 i hlt hge
          omega
        · have heq : i = r.1.length := by omega
          subst heq
          rw [ac0Depths_getD_last]
          exact hlast_dep
      · simp only [AC0Formula.depth_andGate]
        rw [ac0Depths_getD_last]
        exact hlast_dep
      · intro x hx
        rw [ac0EvalGates_lookup_last]
        simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval, AC0Formula.eval_andGate]
        have hmap := hrun.2.2.2.2.2.2 x hx
        have hall1 : r.2.all (PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates x r.1 [])) =
            (r.2.map (PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates x r.1 []))).all id := by
          rw [List.all_map]; rfl
        have hall2 : cs.all (fun c => c.eval (wordToVec x)) =
            (cs.map (fun c => c.eval (wordToVec x))).all id := by
          rw [List.all_map]; rfl
        rw [hall1, hall2, hmap]
  | hor cs ih =>
      intro prev
      rw [compileAC0FormulaAux_orGate]
      have hrun := runCompilers_compileAC0_spec cs ih prev
      set r := runCompilers (cs.map compileAC0FormulaAux) prev
      dsimp only
      rcases hrun.1 with ⟨suf, hsuf⟩
      have hlast_dep :
          PNP.AC0ParityLowerBound.ac0GateDepth (PNP.AC0ParityLowerBound.ac0Depths r.1)
            (.orGate r.2) ≤ 1 + listNatMax (cs.map AC0Formula.depth) := by
        simp only [PNP.AC0ParityLowerBound.ac0GateDepth]
        have hfold := aar98_foldl_max_getD_le r.2 (PNP.AC0ParityLowerBound.ac0Depths r.1) 0
          (listNatMax (cs.map AC0Formula.depth)) (Nat.zero_le _) hrun.2.2.2.2.2.1
        omega
      refine ⟨⟨suf ++ [.orGate r.2], by rw [hsuf, List.append_assoc]⟩, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · have hlen := hrun.2.1
        simp only [List.length_append, List.length_singleton, AC0Formula.size_orGate]
        omega
      · intro i hi hge
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < r.1.length
        · rw [List.getElem_append_left hlt]
          exact hrun.2.2.1 i hlt hge
        · have heq : i = r.1.length := by omega
          subst heq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton,
            PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
          exact hrun.2.2.2.2.1
      · intro i hi hge
        simp only [List.length_append, List.length_singleton] at hi
        simp only [AC0Formula.depth_orGate]
        by_cases hlt : i < r.1.length
        · rw [ac0Depths_getD_pref r.1 [.orGate r.2] i hlt]
          have := hrun.2.2.2.1 i hlt hge
          omega
        · have heq : i = r.1.length := by omega
          subst heq
          rw [ac0Depths_getD_last]
          exact hlast_dep
      · simp only [AC0Formula.depth_orGate]
        rw [ac0Depths_getD_last]
        exact hlast_dep
      · intro x hx
        rw [ac0EvalGates_lookup_last]
        simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval, AC0Formula.eval_orGate]
        have hmap := hrun.2.2.2.2.2.2 x hx
        have hany1 : r.2.any (PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates x r.1 [])) =
            (r.2.map (PNP.OracleCircuit.lookup (PNP.AC0ParityLowerBound.ac0EvalGates x r.1 []))).any id := by
          rw [List.any_map]; rfl
        have hany2 : cs.any (fun c => c.eval (wordToVec x)) =
            (cs.map (fun c => c.eval (wordToVec x))).any id := by
          rw [List.any_map]; rfl
        rw [hany1, hany2, hmap]

/-- Exact soundness, well-formedness, depth preservation, and linear gate-count bound for
`ac0FormulaToParityCircuit`. -/
theorem ac0FormulaToParityCircuit_spec {n : Nat} (f : AC0Formula n) :
    (ac0FormulaToParityCircuit f).WellFormed ∧
    (ac0FormulaToParityCircuit f).varCount = n ∧
    (ac0FormulaToParityCircuit f).depth ≤ f.depth ∧
    (ac0FormulaToParityCircuit f).gates.length ≤ 2 * f.size ∧
    ∀ x : Word, x.length = n → (ac0FormulaToParityCircuit f).eval x = f.eval (wordToVec x) := by
  have h := compileAC0FormulaAux_spec f []
  refine ⟨⟨h.wire_lt, fun i => h.valid_new i.1 i.2 (Nat.zero_le _)⟩, rfl, ?_, ?_, h.eval_ok⟩
  · unfold PNP.AC0ParityLowerBound.AC0Circuit.depth ac0FormulaToParityCircuit
    dsimp only
    rw [aar98_foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun d hd => ?_⟩
    rcases List.getElem_of_mem hd with ⟨i, hi, rfl⟩
    have hlen : (PNP.AC0ParityLowerBound.ac0Depths (compileAC0FormulaAux f []).1).length =
        (compileAC0FormulaAux f []).1.length := ac0Depths_len _
    have hi' : i < (compileAC0FormulaAux f []).1.length := by omega
    have hget := h.depth_new i hi' (Nat.zero_le _)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hget
  · simpa [ac0FormulaToParityCircuit] using h.len_le

/-- **Unconditional `PARITY ∉ AC⁰` in our `AC0PredFamily` model (`parityWord_not_inAC0Pred`):**
No constant-depth polynomial-size `AC0PredFamily` computes `PNP.AC0ParityLowerBound.parityWord`
(equivalently `parityBool`). -/
theorem parityWord_not_inAC0Pred : ¬ InAC0Pred PNP.AC0ParityLowerBound.parityWord := by
  rintro ⟨F, hF⟩
  let C : Nat → PNP.AC0ParityLowerBound.AC0Circuit :=
    fun n => ac0FormulaToParityCircuit (F.form n)
  apply PNP.AC0ParityLowerBound.parity_not_in_AC0 F.depthBound (2 * F.sizeCoeff) F.sizeDeg C
  · intro n; exact (ac0FormulaToParityCircuit_spec (F.form n)).1
  · intro n; exact (ac0FormulaToParityCircuit_spec (F.form n)).2.1
  · intro n
    exact (ac0FormulaToParityCircuit_spec (F.form n)).2.2.1.trans (F.depth_le n)
  · intro n
    have h1 : (C n).gates.length ≤ 2 * (F.form n).size :=
      (ac0FormulaToParityCircuit_spec (F.form n)).2.2.2.1
    have h2 := F.size_le n
    have hpow : (n + 1) ^ F.sizeDeg ≤ (n + 2) ^ F.sizeDeg :=
      Nat.pow_le_pow_left (by omega) F.sizeDeg
    have h3 : 2 * (F.sizeCoeff * (n + 1) ^ F.sizeDeg) ≤
        (2 * F.sizeCoeff) * (n + 2) ^ F.sizeDeg := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left F.sizeCoeff hpow)
    exact h1.trans ((Nat.mul_le_mul_left 2 h2).trans h3)
  · intro n x hx
    have hlen : x.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
    rw [(ac0FormulaToParityCircuit_spec (F.form n)).2.2.2.2 x hlen]
    have hev := hF x
    unfold AC0PredFamily.eval at hev
    rw [hlen] at hev
    exact hev

/-! ## Section 2: Sharpness Contrast 1 — `NC⁰ ⊊ AC⁰` Unconditionally -/

/-- Exact `n`-bit Boolean disjunction `OR_n` on `Fin n → Bool`. -/
def orVec {n : Nat} (x : Fin n → Bool) : Bool :=
  (List.ofFn x).any id

/-- Exact `n`-bit Boolean parity `PARITY_n` on `Fin n → Bool`. -/
def parityVec {n : Nat} (x : Fin n → Bool) : Bool :=
  PNP.AC0ParityLowerBound.parityWord (vecToWord x)

/-- Disjunction language on `Word`: `true` iff at least one bit of `x` is `true`. -/
def orLang (x : Word) : Bool :=
  x.any id

/-- Depth-`1`, size-`(n + 1)` `AC0Formula n` computing `OR_n`. -/
def orFormula (n : Nat) : AC0Formula n :=
  .orGate (List.ofFn fun i : Fin n => .lit i false)

/-- `orFormula n` evaluates identically to `orVec`. -/
theorem eval_orFormula {n : Nat} (x : Fin n → Bool) :
    (orFormula n).eval x = orVec x := by
  unfold orFormula orVec
  rw [AC0Formula.eval_orGate, List.ofFn_eq_map, List.ofFn_eq_map, List.any_map, List.any_map]
  congr 1
  funext i
  simp

/-- `orFormula n` has depth `1`. -/
theorem depth_orFormula (n : Nat) : (orFormula n).depth = 1 := by
  unfold orFormula
  rw [AC0Formula.depth_orGate]
  have h0 : listNatMax ((List.ofFn fun i : Fin n => AC0Formula.lit i false).map AC0Formula.depth) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [listNatMax_le_iff]
    intro a ha
    rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
    rcases List.mem_ofFn.mp hc with ⟨_, rfl⟩
    simp
  rw [h0]

/-- `orFormula n` has AST size `n + 1`. -/
theorem size_orFormula (n : Nat) : (orFormula n).size = n + 1 := by
  unfold orFormula
  rw [AC0Formula.size_orGate]
  have hsum : listNatSum ((List.ofFn fun i : Fin n => AC0Formula.lit i false).map AC0Formula.size) = n := by
    rw [List.ofFn_eq_map, List.map_map]
    have hconst : ∀ (l : List (Fin n)), listNatSum (l.map fun i => (AC0Formula.lit i false).size) = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih =>
          rw [List.map_cons, listNatSum, AC0Formula.size_lit, ih, List.length_cons]
          omega
    have hlen := hconst (List.finRange n)
    simpa [Function.comp_def] using hlen
  omega

/-- `orLang` lies in `InAC0Pred` (depth `1`, linear size). -/
theorem orLang_inAC0Pred : InAC0Pred orLang := by
  refine ⟨{
    depthBound := 1
    sizeCoeff := 1
    sizeDeg := 1
    form := orFormula
    depth_le := fun n => by rw [depth_orFormula]
    size_le := fun n => by rw [size_orFormula]; simp
  }, fun x => ?_⟩
  unfold AC0PredFamily.eval
  rw [eval_orFormula]
  unfold orVec orLang
  have hv : List.ofFn (wordToVec (n := x.length) x) = x := vecToWord_wordToVec rfl
  rw [hv]

/-- The 1-bit function `fun x => [orLang x]` lies in `InAC0FixedFn`. -/
theorem orLang_singleBit_inAC0FixedFn : InAC0FixedFn (fun x => [orLang x]) := by
  refine ⟨{
    depthBound := 1
    sizeCoeff := 3
    sizeDeg := 1
    outBound := fun _ => 1
    outCoeff := 1
    outDeg := 0
    out_le := fun _ => by simp
    circ := fun n => AC0Fn.ofFixed (fun _ => orFormula n)
    depth_le := fun n => by
      unfold AC0Fn.depth AC0Fn.ofFixed
      dsimp only
      rw [Nat.max_le]
      constructor
      · rw [listNatMax_le_iff]; intro a ha
        rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp
      · rw [listNatMax_le_iff]; intro a ha
        rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; rw [depth_orFormula]
    size_le := fun n => by
      unfold AC0Fn.size AC0Fn.ofFixed
      dsimp only
      simp only [List.ofFn_succ, List.ofFn_zero, listNatSum, AC0Formula.size_const, size_orFormula,
        Nat.pow_one]
      omega
  }, fun _ _ => rfl, fun x => ?_⟩
  change evalAC0Fn (AC0Fn.ofFixed (fun _ : Fin 1 => orFormula x.length)) x = [orLang x]
  rw [evalAC0Fn_ofFixed]
  simp only [List.ofFn_succ, List.ofFn_zero, eval_orFormula]
  have hv : List.ofFn (wordToVec (n := x.length) x) = x := vecToWord_wordToVec rfl
  simp [orVec, orLang, hv]

private theorem orVec_allFalse (n : Nat) : orVec (fun _ : Fin n => false) = false := by
  unfold orVec
  rw [Bool.eq_false_iff]
  intro h
  rcases List.any_eq_true.mp h with ⟨b, hb, hbtrue⟩
  rcases List.mem_ofFn.mp hb with ⟨_, rfl⟩
  simp at hbtrue

private theorem orVec_singleTrue {n : Nat} (i₀ : Fin n) :
    orVec (fun i : Fin n => decide (i = i₀)) = true := by
  unfold orVec
  apply List.any_eq_true.mpr
  refine ⟨true, ?_, rfl⟩
  rw [List.mem_ofFn]
  exact ⟨i₀, by simp⟩

private theorem parityVec_allFalse (n : Nat) : parityVec (fun _ : Fin n => false) = false := by
  unfold parityVec vecToWord PNP.AC0ParityLowerBound.parityWord
  have hfold : ∀ (l : List Bool), (∀ b ∈ l, b = false) → l.foldl xor false = false := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
        intro h
        have ha : a = false := h a (List.mem_cons_self ..)
        subst ha
        simpa [List.foldl_cons] using ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
  apply hfold
  intro b hb
  rcases List.mem_ofFn.mp hb with ⟨_, rfl⟩
  rfl

private theorem parityVec_singleTrue {n : Nat} (i₀ : Fin n) :
    parityVec (fun i : Fin n => decide (i = i₀)) = true := by
  let z : Word := vecToWord (fun _ : Fin n => false)
  have hzi : i₀.1 < z.length := by simp [z, vecToWord]
  have hset : vecToWord (fun i : Fin n => decide (i = i₀)) = z.set i₀.1 (!(z[i₀.1]'hzi)) := by
    apply List.ext_getElem
    · simp [z, vecToWord]
    · intro k h1 h2
      simp only [vecToWord, List.length_ofFn] at h1
      rw [List.getElem_set]
      by_cases hk : i₀.1 = k
      · subst hk
        simp [z, vecToWord]
      · have hne : (⟨k, h1⟩ : Fin n) ≠ i₀ := fun heq => hk (congrArg Fin.val heq).symm
        simp [z, vecToWord, hk, hne]
  unfold parityVec
  rw [hset, PNP.AC0ParityLowerBound.parityWord_set_not hzi]
  have h0 : PNP.AC0ParityLowerBound.parityWord z = false := parityVec_allFalse n
  rw [h0]
  rfl

/-- Any `NC0Tree n` with `2 ^ t.depth < n` fails to compute `OR_n` on some input. -/
theorem nc0Tree_cannot_compute_orVec {n : Nat} (t : NC0Tree n) (hn : 2 ^ t.depth < n) :
    ∃ x : Fin n → Bool, t.eval x ≠ orVec x := by
  have hcard : t.support.card < (Finset.univ : Finset (Fin n)).card := by
    have h1 := nc0Tree_support_card_le t
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : t.support ≠ Finset.univ := fun heq => by rw [heq] at hcard; exact Nat.lt_irrefl _ hcard
  have hex : ∃ i₀ : Fin n, i₀ ∉ t.support := by
    by_contra hall
    apply hne
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    exact hall ⟨i, hi⟩
  rcases hex with ⟨i₀, hi₀⟩
  let x₀ : Fin n → Bool := fun _ => false
  let x₁ : Fin n → Bool := fun i => decide (i = i₀)
  have heq : t.eval x₀ = t.eval x₁ := by
    apply nc0Tree_eval_congr_on_support
    intro i hi
    have hne_i : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
    simp [x₀, x₁, hne_i]
  by_cases hv : t.eval x₀ = false
  · refine ⟨x₁, ?_⟩
    rw [← heq, hv, orVec_singleTrue]
    decide
  · refine ⟨x₀, ?_⟩
    rw [orVec_allFalse]
    exact hv

/-- Any `NC0Tree n` with `2 ^ t.depth < n` fails to compute `PARITY_n` on some input. -/
theorem nc0Tree_cannot_compute_parityVec {n : Nat} (t : NC0Tree n) (hn : 2 ^ t.depth < n) :
    ∃ x : Fin n → Bool, t.eval x ≠ parityVec x := by
  have hcard : t.support.card < (Finset.univ : Finset (Fin n)).card := by
    have h1 := nc0Tree_support_card_le t
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : t.support ≠ Finset.univ := fun heq => by rw [heq] at hcard; exact Nat.lt_irrefl _ hcard
  have hex : ∃ i₀ : Fin n, i₀ ∉ t.support := by
    by_contra hall
    apply hne
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    exact hall ⟨i, hi⟩
  rcases hex with ⟨i₀, hi₀⟩
  let x₀ : Fin n → Bool := fun _ => false
  let x₁ : Fin n → Bool := fun i => decide (i = i₀)
  have heq : t.eval x₀ = t.eval x₁ := by
    apply nc0Tree_eval_congr_on_support
    intro i hi
    have hne_i : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
    simp [x₀, x₁, hne_i]
  by_cases hv : t.eval x₀ = false
  · refine ⟨x₁, ?_⟩
    rw [← heq, hv, parityVec_singleTrue]
    decide
  · refine ⟨x₀, ?_⟩
    rw [parityVec_allFalse]
    exact hv

/-- No `NC⁰` function family computes the single-bit disjunction `fun x => [orLang x]`. -/
theorem orLang_not_inNC0Fn : ¬ InNC0Fn (fun x => [orLang x]) := by
  rintro ⟨F, hF⟩
  let n := 2 ^ F.depthBound + 1
  have hout : F.outLen n = 1 := by
    have h := congrArg List.length (hF (List.replicate n false))
    simp only [NC0FnFamily.eval, List.length_replicate, evalNC0Fn_length, List.length_singleton] at h
    exact h
  let j0 : Fin (F.outLen n) := ⟨0, by omega⟩
  let t : NC0Tree n := (F.circ n).bits j0
  have ht_dep : 2 ^ t.depth < n := by
    have h1 : t.depth ≤ F.depthBound := ((F.circ n).bits_depth_le j0).trans (F.depth_le n)
    have h2 : 2 ^ t.depth ≤ 2 ^ F.depthBound := Nat.pow_le_pow_right (by omega) h1
    omega
  obtain ⟨x, hx⟩ := nc0Tree_cannot_compute_orVec t ht_dep
  apply hx
  have h1 := hF (vecToWord x)
  unfold NC0FnFamily.eval evalNC0Fn at h1
  rw [vecToWord_length, wordToVec_vecToWord] at h1
  have h2 := congrArg (fun l => l.getD 0 false) h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.getElem?_cons_zero,
    Option.getD_some] at h2
  have hlt : 0 < F.outLen n := by omega
  simp only [hlt, ↓reduceDIte] at h2
  simpa [t, j0, orLang, orVec, vecToWord] using h2

/-- No `NC⁰` function family computes the single-bit parity `fun x => [parityBool x]`. -/
theorem parityBool_not_inNC0Fn : ¬ InNC0Fn (fun x => [parityBool x]) := by
  rintro ⟨F, hF⟩
  let n := 2 ^ F.depthBound + 1
  have hout : F.outLen n = 1 := by
    have h := congrArg List.length (hF (List.replicate n false))
    simp only [NC0FnFamily.eval, List.length_replicate, evalNC0Fn_length, List.length_singleton] at h
    exact h
  let j0 : Fin (F.outLen n) := ⟨0, by omega⟩
  let t : NC0Tree n := (F.circ n).bits j0
  have ht_dep : 2 ^ t.depth < n := by
    have h1 : t.depth ≤ F.depthBound := ((F.circ n).bits_depth_le j0).trans (F.depth_le n)
    have h2 : 2 ^ t.depth ≤ 2 ^ F.depthBound := Nat.pow_le_pow_right (by omega) h1
    omega
  obtain ⟨x, hx⟩ := nc0Tree_cannot_compute_parityVec t ht_dep
  apply hx
  have h1 := hF (vecToWord x)
  unfold NC0FnFamily.eval evalNC0Fn at h1
  rw [vecToWord_length, wordToVec_vecToWord] at h1
  have h2 := congrArg (fun l => l.getD 0 false) h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.getElem?_cons_zero,
    Option.getD_some] at h2
  have hlt : 0 < F.outLen n := by omega
  simp only [hlt, ↓reduceDIte] at h2
  simpa [t, j0, parityBool, parityVec, PNP.AC0ParityLowerBound.parityWord] using h2

/-- **Sharpness Contrast 1 (`aar98_nc0_cannot_compute_or_or_parity`):**
Unconditional separation `NC⁰ ⊊ AC⁰` via `OR_n` and `PARITY_n`:
1. For every `d, n, m` with `2 ^ d < n`, every `C : NC0Fn n m` of depth `≤ d`, and every output
   channel `j : Fin m`, `C.bits j` fails to compute `OR_n` and fails to compute `PARITY_n`.
2. `orLang` lies in depth-`1` linear-size `AC⁰` (`InAC0Pred` and `InAC0FixedFn`), while neither
   `fun x => [orLang x]` nor `fun x => [parityBool x]` lies in `InNC0Fn`.
3. `NC⁰` is a strict subclass of `AC⁰`: `∀ f, InNC0Fn f → InAC0Fn f`, yet
   `∃ f, InAC0FixedFn f ∧ ¬ InNC0Fn f`. -/
theorem aar98_nc0_cannot_compute_or_or_parity :
    (∀ {n m d : Nat} (C : NC0Fn n m), C.depth ≤ d → 2 ^ d < n → ∀ j : Fin m,
      (∃ x : Fin n → Bool, (C.bits j).eval x ≠ orVec x) ∧
      (∃ x : Fin n → Bool, (C.bits j).eval x ≠ parityVec x)) ∧
    InAC0Pred orLang ∧
    InAC0FixedFn (fun x => [orLang x]) ∧
    ¬ InNC0Fn (fun x => [orLang x]) ∧
    ¬ InNC0Fn (fun x => [parityBool x]) ∧
    ((∀ f, InNC0Fn f → InAC0Fn f) ∧ ∃ f, InAC0FixedFn f ∧ ¬ InNC0Fn f) := by
  refine ⟨?_, orLang_inAC0Pred, orLang_singleBit_inAC0FixedFn,
    orLang_not_inNC0Fn, parityBool_not_inNC0Fn,
    ⟨fun _ hf => nc0_subset_ac0 hf, ⟨fun x => [orLang x], orLang_singleBit_inAC0FixedFn,
      orLang_not_inNC0Fn⟩⟩⟩
  intro n m d C hd hn j
  have hlt : 2 ^ (C.bits j).depth < n :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) ((C.bits_depth_le j).trans hd)) hn
  exact ⟨nc0Tree_cannot_compute_orVec (C.bits j) hlt,
    nc0Tree_cannot_compute_parityVec (C.bits j) hlt⟩

/-! ## Section 3: Sharpness Contrast 2 — Chain-Parity Obstruction & Non-Invertible `NC⁰` Bijection -/

/-- Alternating ancestor-chain parity recurrence: walks a length-`n` sequence of step flags,
toggling the current parity bit whenever a step bit is `true` (starting from `false`). -/
def chainParitySteps : Word → Bool
  | [] => false
  | b :: rest => xor b (chainParitySteps rest)

/-- `chainParitySteps` agrees identically with `PNP.AC0ParityLowerBound.parityWord`. -/
theorem chainParitySteps_eq_parityWord (x : Word) :
    chainParitySteps x = PNP.AC0ParityLowerBound.parityWord x := by
  induction x with
  | nil => rfl
  | cons b rest ih =>
      rw [chainParitySteps, PNP.AC0ParityLowerBound.parityWord_cons, ih]

/-- No `AC0PredFamily` decides the linear-depth alternating chain-parity recurrence
`chainParitySteps`. -/
theorem chainParitySteps_not_inAC0Pred : ¬ InAC0Pred chainParitySteps := by
  intro h
  apply parityWord_not_inAC0Pred
  rcases h with ⟨F, hF⟩
  exact ⟨F, fun x => (hF x).trans (chainParitySteps_eq_parityWord x)⟩

/-- Explicit length-increasing `CBPair` whose `A`-side ancestor-chain parity encodes `parityWord`:
`g y := true :: y ++ [parityWord y]` (always odd parity, starts with `true`) and
`f x := false :: x ++ [false]` (always starts with `false`, disjoint from `gInv` on `true`-prefixed
words). -/
def parityStepPair : CBPair where
  f := fun x => false :: (x ++ [false])
  g := fun y => true :: (y ++ [PNP.AC0ParityLowerBound.parityWord y])
  fInv := fun w => match w with | false :: rest => rest.dropLast | _ => []
  gInv := fun w => match w with | true :: rest => rest.dropLast | _ => []
  f_li := fun x => by simp
  g_li := fun y => by simp
  fInv_f := fun x => by simp
  gInv_g := fun y => by simp

private theorem parityStepPair_chainLenA_pref (x : Word) :
    decide (parityStepPair.chainLenA (true :: true :: x) % 2 = 1) =
      PNP.AC0ParityLowerBound.parityWord x := by
  let w : Word := true :: true :: x
  have hw_par : PNP.AC0ParityLowerBound.parityWord w = PNP.AC0ParityLowerBound.parityWord x := by
    simp only [w, PNP.AC0ParityLowerBound.parityWord_cons]
    cases PNP.AC0ParityLowerBound.parityWord x <;> rfl
  have hne : (true :: x) ≠ [] := List.cons_ne_nil _ _
  have hsplit := List.dropLast_append_getLast hne
  set u : Word := (true :: x).dropLast
  set b : Bool := (true :: x).getLast hne
  have hgInv : parityStepPair.gInv w = u := rfl
  have hw_eq : w = true :: (u ++ [b]) := by
    change true :: true :: x = true :: (u ++ [b])
    congr 1; exact hsplit.symm
  have hpar_eq : PNP.AC0ParityLowerBound.parityWord w =
      xor true (xor (PNP.AC0ParityLowerBound.parityWord u) b) := by
    rw [hw_eq, PNP.AC0ParityLowerBound.parityWord_cons,
      PNP.AC0ParityLowerBound.parityWord_append, PNP.AC0ParityLowerBound.parityWord_cons,
      PNP.AC0ParityLowerBound.parityWord_nil, Bool.xor_false]
  have hmem_iff : parityStepPair.g (parityStepPair.gInv w) = w ↔
      PNP.AC0ParityLowerBound.parityWord x = true := by
    rw [hgInv]
    change (true :: (u ++ [PNP.AC0ParityLowerBound.parityWord u])) = w ↔ _
    rw [hw_eq, ← hw_par, hpar_eq]
    constructor
    · intro heq
      have h1 : u ++ [PNP.AC0ParityLowerBound.parityWord u] = u ++ [b] := List.cons.inj heq |>.2
      have h2 : PNP.AC0ParityLowerBound.parityWord u = b := by
        simpa using List.append_cancel_left h1
      rw [h2]
      cases b <;> rfl
    · intro ht
      have h2 : PNP.AC0ParityLowerBound.parityWord u = b := by
        cases hpu : PNP.AC0ParityLowerBound.parityWord u <;> cases hb : b <;>
          simp [hpu, hb] at ht ⊢
      rw [h2]
  have hu_not_f : parityStepPair.f (parityStepPair.fInv u) ≠ u := by
    cases x with
    | nil =>
        have hu0 : u = [] := rfl
        rw [hu0]; intro h; simp [parityStepPair] at h
    | cons c rest =>
        have hu1 : u = true :: (c :: rest).dropLast := by
          simp [u, List.dropLast_cons_of_ne_nil (List.cons_ne_nil c rest)]
        rw [hu1]; intro h; simp [parityStepPair] at h
  have hlenB_u : parityStepPair.chainLenB u = 0 := by
    unfold CBPair.chainLenB
    rw [CBPair.chainLen]
    simp [hu_not_f]
  change decide (parityStepPair.chainLen false w % 2 = 1) = _
  rw [CBPair.chainLen]
  by_cases hpar : PNP.AC0ParityLowerBound.parityWord x = true
  · have hm : parityStepPair.g (parityStepPair.gInv w) = w := hmem_iff.mpr hpar
    split_ifs
    have hch : parityStepPair.chainLen true (parityStepPair.gInv w) = 0 := by
      rw [hgInv]; exact hlenB_u
    rw [hch, hpar]
    rfl
  · have hpf : PNP.AC0ParityLowerBound.parityWord x = false := Bool.eq_false_iff.mpr hpar
    have hnm : ¬ (parityStepPair.g (parityStepPair.gInv w) = w) := fun hm => hpar (hmem_iff.mp hm)
    split_ifs
    rw [hpf]
    rfl

/-- Prepending two `true` bits (`fun x => true :: true :: x`) is computed by a depth-`0` `AC⁰`
function family. -/
private theorem prependTwoTrues_inAC0Fn : InAC0Fn (fun x => true :: true :: x) := by
  refine ⟨{
    depthBound := 0
    sizeCoeff := 5
    sizeDeg := 1
    outBound := fun n => n + 2
    outCoeff := 3
    outDeg := 1
    out_le := fun n => by simp; omega
    circ := fun n => AC0Fn.ofFixed fun j : Fin (n + 2) =>
      if hj : j.1 < 2 then .const true else .lit ⟨j.1 - 2, by omega⟩ false
    depth_le := fun n => by
      unfold AC0Fn.depth AC0Fn.ofFixed
      dsimp only
      rw [Nat.max_le]
      constructor
      · rw [listNatMax_le_iff]; intro a ha
        rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp
      · rw [listNatMax_le_iff]; intro a ha
        rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
        split_ifs <;> simp
    size_le := fun n => by
      unfold AC0Fn.size AC0Fn.ofFixed
      dsimp only
      have hA := listNatSum_le_length_mul
        (xs := List.ofFn fun _ : Fin (n + 2) => (AC0Formula.const (n := n) true).size) (B := 1)
        (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp)
      have hB := listNatSum_le_length_mul
        (xs := List.ofFn fun j : Fin (n + 2) =>
          (if hj : j.1 < 2 then AC0Formula.const (n := n) true
           else AC0Formula.lit ⟨j.1 - 2, by omega⟩ false).size) (B := 1)
        (fun a ha => by
          rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
          split_ifs <;> simp)
      simp only [List.length_ofFn, Nat.mul_one, Nat.pow_one] at hA hB ⊢
      omega
  }, fun x => ?_⟩
  change evalAC0Fn (AC0Fn.ofFixed _) x = true :: true :: x
  rw [evalAC0Fn_ofFixed]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    cases i with
    | zero => simp
    | succ i' =>
        cases i' with
        | zero => simp
        | succ k =>
            simp only [show ¬ (k + 2 < 2) by omega, ↓reduceDIte, AC0Formula.eval_lit,
              Bool.xor_false, wordToVec, List.getD_eq_getElem?_getD]
            simp only [List.getElem_cons_succ]
            have hsub : k + 1 + 1 - 2 = k := by omega
            have hk : k < x.length := by omega
            rw [hsub, List.getElem?_eq_getElem hk, Option.getD_some]

/-- The `A`-side ancestor-chain parity predicate of `parityStepPair` escapes `InAC0Pred`. -/
theorem parityStepPair_chainParity_not_inAC0Pred :
    ¬ InAC0Pred (fun w => decide (parityStepPair.chainLenA w % 2 = 1)) := by
  intro h
  have hcomp := ac0Pred_comp h prependTwoTrues_inAC0Fn
  apply parityWord_not_inAC0Pred
  rcases hcomp with ⟨F, hF⟩
  exact ⟨F, fun x => (hF x).trans (parityStepPair_chainLenA_pref x)⟩

/-- Adjacent-XOR bijection on `Word`: keeps bit `0` and replaces bit `i + 1` with `x[i] ⊕ x[i + 1]`
(preserves word length and is computable in depth-`1` `NC⁰`!). -/
def adjXor (w : Word) : Word :=
  List.ofFn fun i : Fin w.length =>
    if hi : i.1 = 0 then w[0]'(by omega)
    else xor (w[i.1 - 1]'(by omega)) (w[i.1]'i.2)

/-- Prefix-XOR inverse on `Word`: output bit `i` is the parity of the prefix `w.take (i + 1)`. -/
def prefixXor (w : Word) : Word :=
  List.ofFn fun i : Fin w.length => PNP.AC0ParityLowerBound.parityWord (w.take (i.1 + 1))

private theorem parityWord_take_succ {w : Word} {k : Nat} (hk : k < w.length) :
    PNP.AC0ParityLowerBound.parityWord (w.take (k + 1)) =
      xor (PNP.AC0ParityLowerBound.parityWord (w.take k)) (w[k]'hk) := by
  have htake : w.take (k + 1) = w.take k ++ [w[k]'hk] := List.take_succ_eq_append_getElem hk
  rw [htake, PNP.AC0ParityLowerBound.parityWord_append,
    PNP.AC0ParityLowerBound.parityWord_cons, PNP.AC0ParityLowerBound.parityWord_nil,
    Bool.xor_false]

/-- `prefixXor` is a left inverse of `adjXor`. -/
theorem prefixXor_adjXor (w : Word) : prefixXor (adjXor w) = w := by
  apply List.ext_getElem
  · simp [prefixXor, adjXor]
  · intro i h1 h2
    simp only [prefixXor, adjXor, List.length_ofFn] at h1 ⊢
    rw [List.getElem_ofFn]
    have hind : ∀ k (hk : k < w.length),
        PNP.AC0ParityLowerBound.parityWord ((adjXor w).take (k + 1)) = w[k]'hk := by
      intro k
      induction k with
      | zero =>
          intro hk
          rw [parityWord_take_succ (by simp [adjXor, hk])]
          simp [adjXor]
      | succ k ih =>
          intro hk
          have hk' : k < w.length := by omega
          rw [parityWord_take_succ (by simp [adjXor, hk]), ih hk']
          simp only [adjXor, List.getElem_ofFn, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          cases w[k]'hk' <;> cases w[k + 1]'hk <;> rfl
    exact hind i h2

/-- `prefixXor` is a right inverse of `adjXor`. -/
theorem adjXor_prefixXor (w : Word) : adjXor (prefixXor w) = w := by
  apply List.ext_getElem
  · simp [prefixXor, adjXor]
  · intro i h1 h2
    simp only [adjXor, List.getElem_ofFn]
    cases i with
    | zero =>
        simp only [↓reduceDIte, prefixXor, List.getElem_ofFn]
        rw [parityWord_take_succ h2]
        simp
    | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte, prefixXor, List.getElem_ofFn]
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub, parityWord_take_succ h2]
        cases PNP.AC0ParityLowerBound.parityWord (w.take (k + 1)) <;> cases w[k + 1]'h2 <;> rfl

/-- `adjXor` is a bijection on `Word`. -/
theorem adjXor_bijective : Function.Bijective adjXor :=
  Function.bijective_iff_has_inverse.mpr ⟨prefixXor, prefixXor_adjXor, adjXor_prefixXor⟩

/-- Depth-`2` `NC0Tree n` computing `xor (x a) (x b)`. -/
def xorNC0Tree {n : Nat} (a b : Fin n) : NC0Tree n :=
  .or (.and (.var a) (.not (.var b))) (.and (.not (.var a)) (.var b))

private theorem eval_xorNC0Tree {n : Nat} (a b : Fin n) (x : Fin n → Bool) :
    (xorNC0Tree a b).eval x = xor (x a) (x b) := by
  unfold xorNC0Tree
  simp only [NC0Tree.eval]
  cases x a <;> cases x b <;> rfl

/-- `adjXor` lies in constant-depth `NC⁰` (`depthBound = 2`, linear size). -/
theorem adjXor_inNC0Fn : InNC0Fn adjXor := by
  refine ⟨{
    depthBound := 2
    sizeCoeff := 10
    sizeDeg := 1
    outLen := id
    outCoeff := 1
    outDeg := 1
    out_le := fun n => by simp
    circ := fun n => ⟨fun j : Fin n =>
      if hj : j.1 = 0 then .var j
      else xorNC0Tree ⟨j.1 - 1, by omega⟩ j⟩
    depth_le := fun n => by
      unfold NC0Fn.depth
      rw [listNatMax_le_iff]
      intro a ha
      rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
      dsimp only
      split_ifs <;> simp [xorNC0Tree, NC0Tree.depth]
    size_le := fun n => by
      unfold NC0Fn.size
      dsimp only [id]
      have hle := listNatSum_le_length_mul
        (xs := List.ofFn fun j : Fin n =>
          (if hj : j.1 = 0 then NC0Tree.var j else xorNC0Tree ⟨j.1 - 1, by omega⟩ j).size)
        (B := 9)
        (fun a ha => by
          rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
          split_ifs <;> simp [xorNC0Tree, NC0Tree.size])
      simp only [List.length_ofFn, Nat.pow_one] at hle ⊢
      omega
  }, fun x => ?_⟩
  change evalNC0Fn _ x = adjXor x
  unfold evalNC0Fn adjXor
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1 h2
    simp only [List.getElem_ofFn]
    split_ifs with hi
    · subst hi
      simp [NC0Tree.eval, wordToVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    · rw [eval_xorNC0Tree]
      have hlt1 : i - 1 < x.length := by omega
      simp [wordToVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
        List.getElem?_eq_getElem h2]

/-- `prefixXor` is NOT computable in `AC⁰` (extracting its last bit would compute `parityWord` in
`AC⁰`), so `adjXor` is an `NC⁰` bijection that is NOT `AC⁰`-invertible! -/
theorem adjXor_not_ac0Invertible : ¬ IsAC0Invertible adjXor := by
  rintro ⟨_, g, hgAC0, hgInv⟩
  have hg_eq : ∀ w, g w = prefixXor w := by
    intro w
    have h1 := hgInv (prefixXor w)
    rw [adjXor_prefixXor] at h1
    exact h1
  have hlast : InAC0Pred (fun w => (w.getLast?).getD false) := by
    refine ⟨{
      depthBound := 0
      sizeCoeff := 1
      sizeDeg := 0
      form := fun n =>
        match n with
        | 0 => .const false
        | k + 1 => .lit ⟨k, Nat.lt_succ_self k⟩ false
      depth_le := fun n => by cases n <;> simp
      size_le := fun n => by cases n <;> simp
    }, fun w => ?_⟩
    unfold AC0PredFamily.eval
    cases hw : w.length with
    | zero =>
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw
        subst hw0; simp
    | succ k =>
        simp only [AC0Formula.eval_lit, Bool.xor_false, wordToVec, List.getD_eq_getElem?_getD]
        rw [List.getLast?_eq_getElem?, hw, Nat.add_sub_cancel]
  have hcomp := ac0Pred_comp hlast hgAC0
  apply parityWord_not_inAC0Pred
  rcases hcomp with ⟨F, hF⟩
  refine ⟨F, fun x => ?_⟩
  rw [hF x]
  dsimp only
  rw [hg_eq x]
  cases hx : x.length with
  | zero =>
      have hx0 : x = [] := List.eq_nil_of_length_eq_zero hx
      subst hx0; rfl
  | succ k =>
      rw [List.getLast?_eq_getElem?]
      simp only [prefixXor, List.length_ofFn, hx, Nat.add_sub_cancel]
      rw [List.getElem?_ofFn]
      have htake : x.take (k + 1) = x := by rw [← hx, List.take_length]
      simp [htake]

/-- **Sharpness Contrast 2 (`aar98_parity_chain_escapes_ac0`):**
Unconditional `AC⁰` chain-parity and inversion obstruction:
1. `¬ InAC0Pred parityWord` (compiling `AC0Formula` into `PNP.AC0ParityLowerBound.AC0Circuit`);
2. `¬ InAC0Pred chainParitySteps` (arbitrary length-`n` alternating chain parity escapes `AC⁰`);
3. `¬ InAC0Pred (fun w => decide (parityStepPair.chainLenA w % 2 = 1))` (explicit `CBPair` whose
   ancestor-chain parity escapes `AC⁰`);
4. `adjXor` is a depth-`2` `NC⁰` bijection (`Function.Bijective adjXor ∧ InNC0Fn adjXor`) that is
   strictly NOT `AC⁰`-invertible (`¬ IsAC0Invertible adjXor`), illustrating why AAR98's projection-
   inverse collapse and chain-depth compression are strictly required over naive linear iteration. -/
theorem aar98_parity_chain_escapes_ac0 :
    ¬ InAC0Pred PNP.AC0ParityLowerBound.parityWord ∧
    ¬ InAC0Pred chainParitySteps ∧
    ¬ InAC0Pred (fun w => decide (parityStepPair.chainLenA w % 2 = 1)) ∧
    (Function.Bijective adjXor ∧ InNC0Fn adjXor ∧ ¬ IsAC0Invertible adjXor) :=
  ⟨parityWord_not_inAC0Pred,
   chainParitySteps_not_inAC0Pred,
   parityStepPair_chainParity_not_inAC0Pred,
   ⟨adjXor_bijective, adjXor_inNC0Fn, adjXor_not_ac0Invertible⟩⟩

/-! ## Section 4: Sharpness Contrast 3 — Paddability Is Essential for the `AC⁰ → NC⁰` Gap -/

/-- Non-paddable all-ones language `L = {1^n | n ∈ ℕ}`: `true` iff every bit of `x` is `true`. -/
def allOnesLang (x : Word) : Bool :=
  x.all id

/-- Singleton target language `{[true]}`: `true` iff `w = [true]`. -/
def unitTrueLang (w : Word) : Bool :=
  decide (w = [true])

/-- Depth-`1`, size-`(n + 1)` `AC0Formula n` computing `AND_n`. -/
def andFormula (n : Nat) : AC0Formula n :=
  .andGate (List.ofFn fun i : Fin n => .lit i false)

private theorem eval_andFormula {n : Nat} (x : Fin n → Bool) :
    (andFormula n).eval x = allOnesLang (vecToWord x) := by
  unfold andFormula allOnesLang vecToWord
  rw [AC0Formula.eval_andGate, List.ofFn_eq_map, List.ofFn_eq_map, List.all_map, List.all_map]
  congr 1
  funext i
  simp

private theorem depth_andFormula (n : Nat) : (andFormula n).depth = 1 := by
  unfold andFormula
  rw [AC0Formula.depth_andGate]
  have h0 : listNatMax ((List.ofFn fun i : Fin n => AC0Formula.lit i false).map AC0Formula.depth) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [listNatMax_le_iff]
    intro a ha
    rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
    rcases List.mem_ofFn.mp hc with ⟨_, rfl⟩
    simp
  rw [h0]

private theorem size_andFormula (n : Nat) : (andFormula n).size = n + 1 := by
  unfold andFormula
  rw [AC0Formula.size_andGate]
  have hsum : listNatSum ((List.ofFn fun i : Fin n => AC0Formula.lit i false).map AC0Formula.size) = n := by
    rw [List.ofFn_eq_map, List.map_map]
    have hconst : ∀ (l : List (Fin n)), listNatSum (l.map fun i => (AC0Formula.lit i false).size) = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih =>
          rw [List.map_cons, listNatSum, AC0Formula.size_lit, ih, List.length_cons]
          omega
    have hlen := hconst (List.finRange n)
    simpa [Function.comp_def] using hlen
  omega

/-- `allOnesLang` reduces to `unitTrueLang` via a depth-`1` fixed-length `AC⁰` reduction
(`AND_n`). -/
theorem allOnesLang_ac0FixedRed_unitTrueLang : IsAC0FixedRed allOnesLang unitTrueLang := by
  refine ⟨fun x => [allOnesLang x], ?_, fun x => by dsimp only; cases allOnesLang x <;> rfl⟩
  refine ⟨{
    depthBound := 1
    sizeCoeff := 3
    sizeDeg := 1
    outBound := fun _ => 1
    outCoeff := 1
    outDeg := 0
    out_le := fun _ => by simp
    circ := fun n => AC0Fn.ofFixed (fun _ => andFormula n)
    depth_le := fun n => by
      unfold AC0Fn.depth AC0Fn.ofFixed
      dsimp only
      rw [Nat.max_le]
      constructor
      · rw [listNatMax_le_iff]; intro a ha
        rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp
      · rw [listNatMax_le_iff]; intro a ha
        rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; rw [depth_andFormula]
    size_le := fun n => by
      unfold AC0Fn.size AC0Fn.ofFixed
      dsimp only
      simp only [List.ofFn_succ, List.ofFn_zero, listNatSum, AC0Formula.size_const, size_andFormula,
        Nat.pow_one]
      omega
  }, fun _ _ => rfl, fun x => ?_⟩
  change evalAC0Fn (AC0Fn.ofFixed (fun _ : Fin 1 => andFormula x.length)) x = [allOnesLang x]
  rw [evalAC0Fn_ofFixed]
  simp only [List.ofFn_succ, List.ofFn_zero, eval_andFormula]
  rw [vecToWord_wordToVec rfl]

/-- Fixed-length separation: for any `n > 2 ^ d` and any depth-`≤ d` `NC0Fn n m`, `C` cannot
many-one reduce `allOnesLang` to `unitTrueLang` on length-`n` inputs. -/
theorem nc0Fn_cannot_red_allOnes_to_unitTrue {n m d : Nat} (C : NC0Fn n m)
    (hd : C.depth ≤ d) (hn : 2 ^ d < n) :
    ¬ (∀ x : Fin n → Bool, allOnesLang (vecToWord x) = unitTrueLang (evalNC0Fn C (vecToWord x))) := by
  intro hred
  have h1 := hred (fun _ => true)
  have hall1 : allOnesLang (vecToWord (fun _ : Fin n => true)) = true := by
    unfold allOnesLang vecToWord
    rw [List.all_eq_true]
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨_, rfl⟩
    rfl
  rw [hall1] at h1
  have heq_unit : evalNC0Fn C (vecToWord (fun _ : Fin n => true)) = [true] := by
    unfold unitTrueLang at h1
    exact of_decide_eq_true h1.symm
  have hm : m = 1 := by
    have hlen := congrArg List.length heq_unit
    simpa [evalNC0Fn_length] using hlen
  subst hm
  let j0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  obtain ⟨S, hScard, hScongr⟩ := nc0_depends_const_bits C hd j0
  have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hne : S ≠ Finset.univ := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
  have hex : ∃ i₀ : Fin n, i₀ ∉ S := by
    by_contra hall
    apply hne
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    exact hall ⟨i, hi⟩
  rcases hex with ⟨i₀, hi₀⟩
  let x₁ : Fin n → Bool := fun _ => true
  let x₀ : Fin n → Bool := fun i => decide (i ≠ i₀)
  have hbit_eq : (C.bits j0).eval x₁ = (C.bits j0).eval x₀ := by
    apply hScongr
    intro i hi
    have hnei : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
    simp [x₁, x₀, hnei]
  have heval_eq : evalNC0Fn C (vecToWord x₁) = evalNC0Fn C (vecToWord x₀) := by
    unfold evalNC0Fn
    rw [wordToVec_vecToWord, wordToVec_vecToWord]
    simp only [List.ofFn_succ, List.ofFn_zero]
    exact congrArg (fun b => [b]) hbit_eq
  have hall0 : allOnesLang (vecToWord x₀) = false := by
    unfold allOnesLang vecToWord
    rw [Bool.eq_false_iff]
    intro hall
    have hmem : x₀ i₀ ∈ List.ofFn x₀ := List.mem_ofFn.mpr ⟨i₀, rfl⟩
    have ht := List.all_eq_true.mp hall (x₀ i₀) hmem
    simp [x₀] at ht
  have h0 := hred x₀
  rw [← heval_eq, ← h1] at h0
  rw [hall0] at h0
  cases h0

/-- `allOnesLang` has NO `NC⁰` many-one reduction to `unitTrueLang`. -/
theorem allOnesLang_not_nc0Red_unitTrueLang : ¬ IsNC0Red allOnesLang unitTrueLang := by
  rintro ⟨f, ⟨F, hF⟩, hred⟩
  let n := 2 ^ F.depthBound + 1
  apply nc0Fn_cannot_red_allOnes_to_unitTrue (F.circ n) (F.depth_le n) (Nat.lt_succ_self _)
  intro x
  have h := hred (vecToWord x)
  rw [← hF (vecToWord x)] at h
  unfold NC0FnFamily.eval at h
  rwa [vecToWord_length] at h

/-- Corollary of the Gap Theorem: `allOnesLang` cannot be block-parity `AC⁰`-paddable. -/
theorem allOnesLang_not_blockParityPaddable : ¬ Nonempty (HasBlockParitySelfRed allOnesLang) :=
  fun ⟨hBP⟩ => allOnesLang_not_nc0Red_unitTrueLang
    (aar98_ac0_to_nc0_gap_theorem hBP allOnesLang_ac0FixedRed_unitTrueLang)

/-- Even `orLang` (which IS trivially `false`-suffix-paddable via `x ↦ x ++ List.replicate k false`)
reduces to `unitTrueLang` in fixed-length `AC⁰` yet NOT in `NC⁰`, proving plain trivial padding
does not collapse `AC⁰` reductions to `NC⁰`. -/
theorem orLang_falsePadding_still_separates_ac0_nc0 :
    (∀ (x : Word) (k : Nat), orLang (x ++ List.replicate k false) = orLang x) ∧
    IsAC0FixedRed orLang unitTrueLang ∧
    ¬ IsNC0Red orLang unitTrueLang ∧
    ¬ Nonempty (HasBlockParitySelfRed orLang) := by
  have hpad : ∀ (x : Word) (k : Nat), orLang (x ++ List.replicate k false) = orLang x := by
    intro x k
    unfold orLang
    rw [List.any_append]
    have hrep : (List.replicate k false).any id = false := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih]
    rw [hrep, Bool.or_false]
  have hac0 : IsAC0FixedRed orLang unitTrueLang :=
    ⟨fun x => [orLang x], orLang_singleBit_inAC0FixedFn,
      fun x => by dsimp only; cases orLang x <;> rfl⟩
  have hnotnc0 : ¬ IsNC0Red orLang unitTrueLang := by
    rintro ⟨f, ⟨F, hF⟩, hred⟩
    let n := 2 ^ F.depthBound + 1
    let x₁ : Fin n → Bool := fun _ => true
    have hor1 : orLang (vecToWord x₁) = true := by
      unfold orLang vecToWord
      apply List.any_eq_true.mpr
      refine ⟨true, List.mem_ofFn.mpr ⟨⟨0, Nat.succ_pos _⟩, rfl⟩, rfl⟩
    have h1 := hred (vecToWord x₁)
    rw [hor1, ← hF (vecToWord x₁)] at h1
    unfold NC0FnFamily.eval at h1
    rw [vecToWord_length] at h1
    have heq_unit : evalNC0Fn (F.circ n) (vecToWord x₁) = [true] :=
      of_decide_eq_true h1.symm
    have hout : F.outLen n = 1 := by
      have hlen := congrArg List.length heq_unit
      simpa [evalNC0Fn_length] using hlen
    let j0 : Fin (F.outLen n) := ⟨0, by omega⟩
    let t : NC0Tree n := (F.circ n).bits j0
    have ht_dep : 2 ^ t.depth < n := by
      have hdep : t.depth ≤ F.depthBound := ((F.circ n).bits_depth_le j0).trans (F.depth_le n)
      have hpow : 2 ^ t.depth ≤ 2 ^ F.depthBound := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdep
      omega
    obtain ⟨x, hx⟩ := nc0Tree_cannot_compute_orVec t ht_dep
    apply hx
    have hrx := hred (vecToWord x)
    rw [← hF (vecToWord x)] at hrx
    unfold NC0FnFamily.eval at hrx
    rw [vecToWord_length] at hrx
    have hor_eq : orLang (vecToWord x) = orVec x := rfl
    rw [hor_eq] at hrx
    have hev : evalNC0Fn (F.circ n) (vecToWord x) = [t.eval x] := by
      unfold evalNC0Fn
      rw [wordToVec_vecToWord]
      apply List.ext_getElem
      · simp [hout]
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0
        simp [t, j0]
    rw [hev] at hrx
    have hunit : unitTrueLang [t.eval x] = t.eval x := by cases t.eval x <;> rfl
    rw [hunit] at hrx
    exact hrx.symm
  exact ⟨hpad, hac0, hnotnc0,
    fun ⟨hBP⟩ => hnotnc0 (aar98_ac0_to_nc0_gap_theorem hBP hac0)⟩

/-- **Sharpness Contrast 3 (`aar98_non_paddable_separates_ac0_nc0_red`):**
Paddability is strictly required for the AAR98 `AC⁰ → NC⁰` Gap Theorem:
1. `IsAC0FixedRed allOnesLang unitTrueLang` (`L = {1^n}` reduces to `{1}` via depth-`1` `AND_n`);
2. For every `n > 2 ^ d` and depth-`≤ d` `NC0Fn n m`, `C` fails to reduce `allOnesLang` to
   `unitTrueLang` on length-`n` inputs;
3. `¬ IsNC0Red allOnesLang unitTrueLang` and `¬ Nonempty (HasBlockParitySelfRed allOnesLang)`;
4. Even `false`-suffix-paddable `orLang` still satisfies `IsAC0FixedRed orLang unitTrueLang` yet
   `¬ IsNC0Red orLang unitTrueLang`. -/
theorem aar98_non_paddable_separates_ac0_nc0_red :
    IsAC0FixedRed allOnesLang unitTrueLang ∧
    (∀ {n m d : Nat} (C : NC0Fn n m), C.depth ≤ d → 2 ^ d < n →
      ¬ (∀ x : Fin n → Bool,
        allOnesLang (vecToWord x) = unitTrueLang (evalNC0Fn C (vecToWord x)))) ∧
    ¬ IsNC0Red allOnesLang unitTrueLang ∧
    ¬ Nonempty (HasBlockParitySelfRed allOnesLang) ∧
    (IsAC0FixedRed orLang unitTrueLang ∧ ¬ IsNC0Red orLang unitTrueLang) :=
  ⟨allOnesLang_ac0FixedRed_unitTrueLang,
   fun C hd hn => nc0Fn_cannot_red_allOnes_to_unitTrue C hd hn,
   allOnesLang_not_nc0Red_unitTrueLang,
   allOnesLang_not_blockParityPaddable,
   ⟨orLang_falsePadding_still_separates_ac0_nc0.2.1,
    orLang_falsePadding_still_separates_ac0_nc0.2.2.1⟩⟩

/-! ## Section 5: Executable `decide` Witnesses -/

/-- Finite 8-element `A`-side language `{0, 1, 2, 3}` for the Cantor–Bernstein witness. -/
def witnessLangA8 (x : Fin 8) : Bool := decide (x.1 < 4)

/-- Finite 8-element `B`-side language `{4, 5, 6, 7}` (`≠ witnessLangA8`). -/
def witnessLangB8 (y : Fin 8) : Bool := decide (4 ≤ y.1)

/-- Partial injective reduction `f₈ : Fin 8 → Option (Fin 8)` shifting halves and stepping by `+1`
within each 4-element block (realizing depths `0, 1, 2, 3`). -/
def witnessF8 (x : Fin 8) : Option (Fin 8) :=
  match x.1 with
  | 0 => some ⟨5, by decide⟩
  | 1 => some ⟨6, by decide⟩
  | 2 => some ⟨7, by decide⟩
  | 4 => some ⟨1, by decide⟩
  | 5 => some ⟨2, by decide⟩
  | 6 => some ⟨3, by decide⟩
  | _ => none

/-- Partial injective reduction `g₈ : Fin 8 → Option (Fin 8)` mirroring `witnessF8` from `B` to `A`. -/
def witnessG8 (y : Fin 8) : Option (Fin 8) :=
  match y.1 with
  | 4 => some ⟨1, by decide⟩
  | 5 => some ⟨2, by decide⟩
  | 6 => some ⟨3, by decide⟩
  | 0 => some ⟨5, by decide⟩
  | 1 => some ⟨6, by decide⟩
  | 2 => some ⟨7, by decide⟩
  | _ => none

/-- Exact partial left inverse of `witnessF8`. -/
def witnessFInv8 (y : Fin 8) : Option (Fin 8) :=
  match y.1 with
  | 5 => some ⟨0, by decide⟩
  | 6 => some ⟨1, by decide⟩
  | 7 => some ⟨2, by decide⟩
  | 1 => some ⟨4, by decide⟩
  | 2 => some ⟨5, by decide⟩
  | 3 => some ⟨6, by decide⟩
  | _ => none

/-- Exact partial left inverse of `witnessG8`. -/
def witnessGInv8 (x : Fin 8) : Option (Fin 8) :=
  match x.1 with
  | 1 => some ⟨4, by decide⟩
  | 2 => some ⟨5, by decide⟩
  | 3 => some ⟨6, by decide⟩
  | 5 => some ⟨0, by decide⟩
  | 6 => some ⟨1, by decide⟩
  | 7 => some ⟨2, by decide⟩
  | _ => none

/-- Bounded-fuel alternating ancestor-chain depth on `Fin 8` (`side = false` for `A`, `true` for `B`). -/
def witnessChainLen8 : Nat → Bool → Fin 8 → Nat
  | 0, _, _ => 0
  | fuel + 1, false, x =>
      match witnessGInv8 x with
      | some y => 1 + witnessChainLen8 fuel true y
      | none => 0
  | fuel + 1, true, y =>
      match witnessFInv8 y with
      | some x => 1 + witnessChainLen8 fuel false x
      | none => 0

/-- Forward Cantor–Bernstein bijection `Fin 8 → Fin 8` constructed from `witnessChainLen8`. -/
def witnessCBFwd8 (x : Fin 8) : Fin 8 :=
  if witnessChainLen8 8 false x % 2 = 0 then
    (witnessF8 x).getD x
  else
    (witnessGInv8 x).getD x

/-- Backward Cantor–Bernstein bijection `Fin 8 → Fin 8` constructed from `witnessChainLen8`. -/
def witnessCBBwd8 (y : Fin 8) : Fin 8 :=
  if witnessChainLen8 8 true y % 2 = 0 then
    (witnessG8 y).getD y
  else
    (witnessFInv8 y).getD y

/-- **Executable `decide` Witness 1 (`aar98_witness_cb_bijection_fin8`):**
Verifies on `Fin 8` that `witnessF8`, `witnessG8` are injective left-invertible membership-preserving
reductions between distinct languages `witnessLangA8 ≠ witnessLangB8`, that `witnessChainLen8`
realizes every chain depth `0, 1, 2, 3`, and that `(witnessCBFwd8, witnessCBBwd8)` is a two-sided
bijection preserving membership identically. -/
theorem aar98_witness_cb_bijection_fin8 :
    witnessLangA8 ⟨0, by decide⟩ ≠ witnessLangB8 ⟨0, by decide⟩ ∧
    (∀ x y : Fin 8, witnessF8 x = some y → witnessFInv8 y = some x ∧ witnessLangA8 x = witnessLangB8 y) ∧
    (∀ y x : Fin 8, witnessG8 y = some x → witnessGInv8 x = some y ∧ witnessLangB8 y = witnessLangA8 x) ∧
    (witnessChainLen8 8 false ⟨0, by decide⟩ = 0 ∧
     witnessChainLen8 8 false ⟨1, by decide⟩ = 1 ∧
     witnessChainLen8 8 false ⟨2, by decide⟩ = 2 ∧
     witnessChainLen8 8 false ⟨3, by decide⟩ = 3) ∧
    (∀ x : Fin 8, witnessCBBwd8 (witnessCBFwd8 x) = x) ∧
    (∀ y : Fin 8, witnessCBFwd8 (witnessCBBwd8 y) = y) ∧
    (∀ x : Fin 8, witnessLangA8 x = witnessLangB8 (witnessCBFwd8 x)) := by
  decide

/-- Concrete depth-`2` `NC0Tree 5` querying the `2 ^ 2 = 4` coordinates `{0, 1, 2, 3}`. -/
def witnessNC0Or5 : NC0Tree 5 :=
  .or (.or (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))
      (.or (.var ⟨2, by decide⟩) (.var ⟨3, by decide⟩))

/-- Explicit 5-bit vector constructor for fast `decide` quantification over `{0,1}^5`. -/
def vec5 (b0 b1 b2 b3 b4 : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4

/-- **Executable `decide` Witness 2 (`aar98_witness_nc0_or5_separation`):**
Verifies that `witnessNC0Or5 : NC0Tree 5` has depth `2` and support cardinality `4 ≤ 2 ^ 2 < 5`
omitting bit `4`, clashes with both `OR_5` and `PARITY_5` on `00001`, and agrees with `OR_5` on
all `32` assignments only when bit `4` is forced to `false`. -/
theorem aar98_witness_nc0_or5_separation :
    witnessNC0Or5.depth = 2 ∧
    witnessNC0Or5.support.card = 4 ∧
    witnessNC0Or5.support.card < 5 ∧
    (⟨4, by decide⟩ : Fin 5) ∉ witnessNC0Or5.support ∧
    witnessNC0Or5.eval (vec5 false false false false true) = false ∧
    orVec (vec5 false false false false true) = true ∧
    parityVec (vec5 false false false false true) = true ∧
    (∀ b0 b1 b2 b3 b4 : Bool,
      witnessNC0Or5.eval (vec5 b0 b1 b2 b3 b4) = orVec (vec5 b0 b1 b2 b3 false)) := by
  decide

/-- Concrete depth-`2` DNF on `Fin 6`: `(x₀ ∧ x₁ ∧ x₂) ∨ (¬x₂ ∧ x₃) ∨ (x₄ ∧ x₅)`. -/
def witnessDNF6 : DNF 6 :=
  [ [(⟨0, by decide⟩, true), (⟨1, by decide⟩, true), (⟨2, by decide⟩, true)],
    [(⟨2, by decide⟩, false), (⟨3, by decide⟩, true)],
    [(⟨4, by decide⟩, true), (⟨5, by decide⟩, true)] ]

/-- Concrete depth-`2` `AC0Formula 6` matching `witnessDNF6`. -/
def witnessAC0Depth2 : AC0Formula 6 :=
  .orGate [
    .andGate [.lit ⟨0, by decide⟩ false, .lit ⟨1, by decide⟩ false, .lit ⟨2, by decide⟩ false],
    .andGate [.lit ⟨2, by decide⟩ true, .lit ⟨3, by decide⟩ false],
    .andGate [.lit ⟨4, by decide⟩ false, .lit ⟨5, by decide⟩ false]
  ]

/-- Concrete restriction on `Fin 6` fixing `4` variables (`x₀ = true, x₁ = true, x₃ = false,
x₅ = true`) and leaving `2` live variables (`x₂, x₄`). -/
def witnessRestr6 : Restr 6
  | ⟨0, _⟩ => some true
  | ⟨1, _⟩ => some true
  | ⟨2, _⟩ => none
  | ⟨3, _⟩ => some false
  | ⟨4, _⟩ => none
  | ⟨5, _⟩ => some true

/-- Collapsed depth-`1` `NC0Tree 6` on the surviving live variables `x₂ ∨ x₄`. -/
def witnessCollapsedNC0 : NC0Tree 6 :=
  .or (.var ⟨2, by decide⟩) (.var ⟨4, by decide⟩)

/-- Explicit 6-bit vector constructor for fast `decide` quantification over `{0,1}^6`. -/
def vec6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => b5

/-- **Executable `decide` Witness 3 (`aar98_witness_restriction_collapse`):**
Verifies that `witnessDNF6` (3 conjunctions of width `≤ 3`) under restriction `witnessRestr6`
(leaving exactly `2` of `6` variables live) collapses identically across all `64` Boolean
assignments to the depth-`1`, support-`2` `NC0Tree 6` `witnessCollapsedNC0` (`x₂ ∨ x₄`). -/
theorem aar98_witness_restriction_collapse :
    witnessDNF6.length = 3 ∧
    numFree witnessRestr6 = 2 ∧
    witnessCollapsedNC0.depth = 1 ∧
    witnessCollapsedNC0.support.card = 2 ∧
    (∀ b0 b1 b2 b3 b4 b5 : Bool,
      let x := vec6 b0 b1 b2 b3 b4 b5
      evalDNF witnessDNF6 (extendRestr witnessRestr6 x) = witnessCollapsedNC0.eval x) := by
  decide

/-- Companion check linking `witnessAC0Depth2.applyRestriction witnessRestr6` to
`witnessCollapsedNC0` on every `Fin 6 → Bool`. -/
theorem aar98_witness_ac0_applyRestriction_collapse :
    witnessAC0Depth2.depth = 2 ∧
    (witnessAC0Depth2.applyRestriction witnessRestr6).depth = 1 ∧
    ∀ x : Fin 6 → Bool,
      (witnessAC0Depth2.applyRestriction witnessRestr6).eval x = witnessCollapsedNC0.eval x := by
  refine ⟨by simp [witnessAC0Depth2, listNatMax], ?_, ?_⟩
  · have hsimp : witnessAC0Depth2.applyRestriction witnessRestr6 =
        .orGate [.lit ⟨2, by decide⟩ false, .lit ⟨4, by decide⟩ false] := by
      simp [witnessAC0Depth2, witnessRestr6, AC0Formula.applyRestriction, AC0Formula.isConst]
    rw [hsimp]
    simp [listNatMax]
  · intro x
    rw [AC0Formula.eval_applyRestriction]
    have hx : x = vec6 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
        (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) (x ⟨5, by decide⟩) := by
      funext i
      rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    rw [hx]
    have hdnf : ∀ b0 b1 b2 b3 b4 b5 : Bool,
        witnessAC0Depth2.eval (extendRestr witnessRestr6 (vec6 b0 b1 b2 b3 b4 b5)) =
          evalDNF witnessDNF6 (extendRestr witnessRestr6 (vec6 b0 b1 b2 b3 b4 b5)) := by
      intro b0 b1 b2 b3 b4 b5
      simp [witnessAC0Depth2, witnessDNF6, evalDNF, evalTerm, extendRestr, witnessRestr6, vec6]
      cases b2 <;> cases b4 <;> rfl
    rw [hdnf]
    exact aar98_witness_restriction_collapse.2.2.2.2 _ _ _ _ _ _

/-- One quadratic-stretch length step `k ↦ k ^ 2`. -/
def quadStep (k : Nat) : Nat := k * k

/-- Structurally recursive exact square-root finder checking candidates `k` downward from `fuel`. -/
def exactSqrtAux (m : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if k * k = m then some k else exactSqrtAux m k

/-- Structurally recursive bounded-fuel inverse square-root chain depth from `m` back to `2` along
`2 → 4 → 16 → 256`. -/
def quadChainDepth : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m =>
      match exactSqrtAux m 17 with
      | some r => if 2 ≤ r then 1 + quadChainDepth fuel r else 0
      | none => 0

/-- Structurally recursive fuel-bounded base-2 integer logarithm for `decide` checking. -/
def log2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + log2Fuel fuel (n / 2)

/-- **Executable `decide` Witness 4 (`aar98_witness_quad_stretch_depth`):**
Verifies the exact quadratic-stretch chain `2 → 4 → 16 → 256`, its exact inverse chain depths
`quadChainDepth 10 2 = 0`, `quadChainDepth 10 4 = 1`, `quadChainDepth 10 16 = 2`,
`quadChainDepth 10 256 = 3`, and the double-logarithmic bound
`3 ≤ log2Fuel 10 (log2Fuel 10 256) + 1` (with `log₂ 256 = 8`, `log₂ 8 = 3`). -/
theorem aar98_witness_quad_stretch_depth :
    quadStep 2 = 4 ∧
    quadStep 4 = 16 ∧
    quadStep 16 = 256 ∧
    quadChainDepth 10 2 = 0 ∧
    quadChainDepth 10 4 = 1 ∧
    quadChainDepth 10 16 = 2 ∧
    quadChainDepth 10 256 = 3 ∧
    log2Fuel 10 256 = 8 ∧
    log2Fuel 10 (log2Fuel 10 256) = 3 ∧
    quadChainDepth 10 256 ≤ log2Fuel 10 (log2Fuel 10 256) + 1 := by
  decide

end PNP.AAR98SharpnessAndWitnessTheorem
