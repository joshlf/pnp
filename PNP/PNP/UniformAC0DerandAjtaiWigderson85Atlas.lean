/-
Copyright (c) 2026 Josh Liebow-Feeser.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.AW85KWiseRestrictionCore
import PNP.AW85IteratedSimplificationCore
import PNP.AW85SubexpAC0DerandTheorem
import PNP.AC0ParityLowerBound
import PNP.RazTalAC0FourierTailCore
import PNP.HardnessVsRandomnessNW
import PNP.NisanZuckermanExtractorCore
import PNP.GrandBarrierSynthesis
import Mathlib.Tactic

/-!
# Uniform `AC⁰` Derandomization Atlas (Ajtai–Wigderson 1985)

This atlas integrates our complete formalization of Miklós Ajtai & Avi Wigderson,
*Deterministic simulation of probabilistic constant depth circuits*, 26th IEEE FOCS, pp. 11–19
(1985), `doi:10.1109/sfcs.1985.19`, across five live modules in `PNP`:

1. **`PNP.AC0ParityLowerBound`:** Exact bidirectional compilation between `AWAC0 n` and
   `MOD₃`-free `AC0Circuit` (via a depth-preserving dual-rail De Morgan compiler
   `compilePureAC0ToAW` and its converse `compileAWToAC0`), proving that `aw85PRG` directly fools
   all `MOD₃`-free `AC0Circuit`s of depth `≤ d` and polynomial size, together with exact parity
   agreement `awParity = parityVec` pairing `PARITY ∉ AC⁰` (`parity_not_in_AC0`) against the
   `(n - 1)`-wise sharpness bound (`aw85_kwise_fails_parity`).
2. **`PNP.RazTalAC0FourierTailCore`:** Exact depth- and semantics-preserving isomorphism between
   `AWDT n` and `DecisionTree n` (`awDTToRT` / `rtToAWDT`), transferring Ajtai–Wigderson's
   collapsed decision-tree layer directly into the Raz–Tal level-`k` Fourier `L₁` bound
   `L_{1, k} ≤ C(D, k)` (`decisionTree_fourierL1Level_le`), plus `AC0DAG` compilation.
3. **`PNP.HardnessVsRandomnessNW`:** Structural contrast between Ajtai–Wigderson's unconditional
   `n^{1/m}`-seed `AC⁰` PRG and uniform subexponential `BPP-AC⁰` simulation versus the conditional
   Nisan–Wigderson hardness-to-randomness PRG and promise-`BPP` derandomization for general
   `B2Circuit`s (`nw_average_case_hardness_implies_prg`, `prg_derandomizes_circuit_bpp`).
4. **`PNP.NisanZuckermanExtractorCore`:** Shared rational probability calculus (`Dist`, `unifDist`,
   `tvDist`, `abs_probEvent_sub_le_tvDist`, `kWisePolyHash_uniform_on_tuples`), proving that for
   every `m ≥ 2` and sufficiently large `n`, `aw85PRGDist` has total-variation distance `≥ 1/2`
   from uniform (`aw85_statistically_far_yet_ac0_pseudorandom`) while simultaneously fooling all
   depth-`d`, size-`n^c` `AC⁰` circuits to additive error `≤ 1 / n^c`.
5. **`PNP.GrandBarrierSynthesis`:** Grand synthesis combining Ajtai–Wigderson's unconditional
   uniform `AC⁰` PRG and derandomization with the repository's unconditional separation and
   four-barrier synthesis, situated historically between Adleman's non-uniform `RAC⁰ = AC⁰` (1978),
   Ajtai–Wigderson's uniform `n^ε`-seed `AC⁰` PRG (1985), Nisan's `polylog(n)`-seed `AC⁰` PRG
   (1991), and Braverman's theorem that `polylog(n)`-wise independence fools `AC⁰` (2010).
-/

set_option autoImplicit false

namespace PNP.UniformAC0DerandAjtaiWigderson85Atlas

open scoped BigOperators
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.NisanZuckermanExtractorCore
open PNP.AW85KWiseRestrictionCore
open PNP.AW85IteratedSimplificationCore
open PNP.AW85SubexpAC0DerandTheorem
open PNP.AC0ParityLowerBound
open PNP.RazTalAC0FourierTailCore
open PNP.HardnessVsRandomnessNW
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Bridge to `PNP.AC0ParityLowerBound` (`AWAC0 ↔ AC0Circuit` and `PARITY ∉ AC⁰`) -/

section AC0ParityBridge

/-- Predicate asserting that an `AC0Circuit` uses only pure `AC⁰` gates (`const`, `input`, `neg`,
`andGate`, `orGate`), with no `mod3` gates. -/
def IsPureAC0Gate : AC0GateOp → Prop
  | .mod3 _ => False
  | _ => True

/-- Predicate asserting that every gate of an `AC0Circuit` is `mod3`-free (`AC⁰` rather than
`AC⁰[3]`). -/
def IsPureAC0 (C : AC0Circuit) : Prop :=
  ∀ g ∈ C.gates, IsPureAC0Gate g

/-- Helper: `List.foldl max init l = max init (l.foldr max 0)`. -/
private theorem foldl_max_eq (l : List Nat) :
    ∀ init : Nat, l.foldl max init = max init (l.foldr max 0) := by
  induction l with
  | nil => intro init; simp
  | cons a as ih =>
      intro init
      simp only [List.foldl_cons, List.foldr_cons, ih (max init a), max_assoc]

/-- Helper: `l.foldl (fun acc s => max acc (f s)) init = max init (l.foldr (fun s acc => max (f s) acc) 0)`. -/
private theorem foldl_max_map_eq {α : Type} (f : α → Nat) (l : List α) :
    ∀ init : Nat, l.foldl (fun acc s => max acc (f s)) init =
      max init (l.foldr (fun s acc => max (f s) acc) 0) := by
  induction l with
  | nil => intro init; simp
  | cons a as ih =>
      intro init
      simp only [List.foldl_cons, List.foldr_cons, ih (max init (f a)), max_assoc]

/-- Helper: `List.getD` after appending one element. -/
private theorem getD_append_left {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Helper: `List.getD` at the first appended element. -/
private theorem getD_append_at {α : Type} (l₁ : List α) (a : α) (l₂ : List α) (d : α) :
    (l₁ ++ a :: l₂).getD l₁.length d = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

/-- Helper: `List.getD` at the second appended element. -/
private theorem getD_append_at_succ {α : Type} (l₁ : List α) (a b : α) (d : α) :
    (l₁ ++ [a, b]).getD (l₁.length + 1) d = b := by
  have h1 : l₁ ++ [a, b] = (l₁ ++ [a]) ++ [b] := by simp
  rw [h1]
  have hlen : (l₁ ++ [a]).length = l₁.length + 1 := by simp
  rw [← hlen]
  exact getD_append_at (l₁ ++ [a]) b [] d

/-- Helper: length of `ac0EvalGates` grows by `gs.length`. -/
private theorem length_ac0EvalGates (x : AC0ParityLowerBound.Word) (gs : List AC0GateOp) :
    ∀ prev : List Bool, (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs with
  | nil => intro prev; simp [ac0EvalGates]
  | cons g gs ih =>
      intro prev
      simp only [ac0EvalGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Helper: length of `ac0Depths` equals `gs.length`. -/
private theorem length_ac0Depths (gs : List AC0GateOp) :
    (ac0Depths gs).length = gs.length := by
  have hgen : ∀ (l : List AC0GateOp) (acc : List Nat),
      (l.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) acc).length = acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons g gs ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
        omega
  simpa [ac0Depths] using hgen gs []

/-- Helper: length of `evalAWGates` grows by `gs.length`. -/
private theorem length_evalAWGates_aux {n : Nat} (x : Fin n → Bool) (gs : List (AWGate n)) :
    ∀ prev : List Bool, (evalAWGates x gs prev).length = prev.length + gs.length := by
  induction gs with
  | nil => intro prev; simp [evalAWGates]
  | cons g gs ih =>
      intro prev
      simp only [evalAWGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Helper: length of `awGateDepths` equals `gs.length`. -/
private theorem length_awGateDepths_aux {n : Nat} (gs : List (AWGate n)) :
    (awGateDepths gs).length = gs.length := by
  have hgen : ∀ (l : List (AWGate n)) (acc : List Nat),
      (l.foldl (fun ds g => ds ++ [awGateDepth ds g]) acc).length = acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons g gs ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
        omega
  simpa [awGateDepths] using hgen gs []

/-- Helper: `evalAWGates` appends onto any prefix `acc`. -/
private theorem evalAWGates_append {n : Nat} (x : Fin n → Bool) (g₁ g₂ : List (AWGate n))
    (acc : List Bool) :
    evalAWGates x (g₁ ++ g₂) acc = evalAWGates x g₂ (evalAWGates x g₁ acc) := by
  unfold evalAWGates; rw [List.foldl_append]

/-- Helper: `evalAWGates` preserves existing prefix entries. -/
private theorem getD_evalAWGates_prefix {n : Nat} (x : Fin n → Bool) (gs : List (AWGate n)) :
    ∀ (prev : List Bool) (i : Nat), i < prev.length →
      (evalAWGates x gs prev).getD i false = prev.getD i false := by
  induction gs with
  | nil => intro _ _ _; rfl
  | cons g gs ih =>
      intro prev i hi
      have hlen : i < (prev ++ [g.eval x prev]).length := by simp; omega
      change (evalAWGates x gs (prev ++ [g.eval x prev])).getD i false = prev.getD i false
      rw [ih (prev ++ [g.eval x prev]) i hlen, getD_append_left prev [g.eval x prev] i false hi]

/-- Helper: `awGateDepths` preserves prefix depths when appending gates. -/
private theorem getD_awGateDepths_append_prefix {n : Nat} (g₁ g₂ : List (AWGate n)) (i : Nat)
    (hi : i < g₁.length) :
    (awGateDepths (g₁ ++ g₂)).getD i 0 = (awGateDepths g₁).getD i 0 := by
  have hgen : ∀ (gs : List (AWGate n)) (prev : List Nat) (j : Nat), j < prev.length →
      (gs.foldl (fun ds g => ds ++ [awGateDepth ds g]) prev).getD j 0 = prev.getD j 0 := by
    intro gs
    induction gs with
    | nil => intro _ _ _; rfl
    | cons g gs ih =>
        intro prev j hj
        simp only [List.foldl_cons]
        rw [ih _ j (by simp; omega), getD_append_left prev _ j 0 hj]
  unfold awGateDepths
  rw [List.foldl_append]
  exact hgen g₂ _ i (by rw [← awGateDepths, length_awGateDepths_aux]; exact hi)

/-- Helper: `OracleCircuit.lookup` on `List.ofFn x` at index `i < n` returns `x ⟨i, hi⟩`. -/
private theorem lookup_ofFn {n : Nat} (x : Fin n → Bool) (i : Nat) (hi : i < n) :
    OracleCircuit.lookup (List.ofFn x) i = x ⟨i, hi⟩ := by
  simp [OracleCircuit.lookup, List.getElem?_eq_getElem (by simp [hi] : i < (List.ofFn x).length)]

/-- Dual-rail compiler state translating a `mod3`-free `AC0Circuit` into `AWAC0 vc` without
increasing depth. -/
structure DualRailState (vc : Nat) where
  -- Emitted `AWGate vc` list so far.
  out : List (AWGate vc)
  -- For each compiled source gate `i`, wire index carrying its positive value.
  posWires : List Nat
  -- For each compiled source gate `i`, wire index carrying its negated value.
  negWires : List Nat
  deriving DecidableEq

/-- Process one pure `AC0GateOp` into a `DualRailState vc`: constants and inputs emit 2 depth-`0`
gates, `neg` swaps wire pointers in zero gates, and `andGate`/`orGate` emit a De Morgan dual pair. -/
def compilePureGateStep (vc : Nat) (st : DualRailState vc) : AC0GateOp → DualRailState vc
  | .const b =>
      let L := st.out.length
      ⟨st.out ++ [.const b, .const (!b)], st.posWires ++ [L], st.negWires ++ [L + 1]⟩
  | .input idx =>
      let L := st.out.length
      let pair : List (AWGate vc) :=
        if h : idx < vc then [.lit ⟨⟨idx, h⟩, true⟩, .lit ⟨⟨idx, h⟩, false⟩]
        else [.const false, .const true]
      ⟨st.out ++ pair, st.posWires ++ [L], st.negWires ++ [L + 1]⟩
  | .neg s =>
      ⟨st.out, st.posWires ++ [st.negWires.getD s 0], st.negWires ++ [st.posWires.getD s 0]⟩
  | .andGate srcs =>
      let L := st.out.length
      let gPos := AWGate.and (srcs.map fun s => st.posWires.getD s 0)
      let gNeg := AWGate.or (srcs.map fun s => st.negWires.getD s 0)
      ⟨st.out ++ [gPos, gNeg], st.posWires ++ [L], st.negWires ++ [L + 1]⟩
  | .orGate srcs =>
      let L := st.out.length
      let gPos := AWGate.or (srcs.map fun s => st.posWires.getD s 0)
      let gNeg := AWGate.and (srcs.map fun s => st.negWires.getD s 0)
      ⟨st.out ++ [gPos, gNeg], st.posWires ++ [L], st.negWires ++ [L + 1]⟩
  | .mod3 _ =>
      let L := st.out.length
      ⟨st.out ++ [.const false, .const true], st.posWires ++ [L], st.negWires ++ [L + 1]⟩

/-- Depth-preserving dual-rail compiler from any `mod3`-free `AC0Circuit` `C` into `AWAC0 C.varCount`. -/
def compilePureAC0ToAW (C : AC0Circuit) : AWAC0 C.varCount :=
  let st := C.gates.foldl (compilePureGateStep C.varCount) ⟨[], [], []⟩
  ⟨st.out, st.posWires.getD C.output 0⟩

/-- **Exact Depth-Preserving Compilation (`compilePureAC0ToAW_spec`):**
Every well-formed `mod3`-free `AC0Circuit` `C` compiles via `compilePureAC0ToAW C` to a well-formed
`AWAC0 C.varCount` circuit with `size ≤ 2 * C.gates.length`, `depth ≤ C.depth`, and exact
evaluation agreement `(compilePureAC0ToAW C).eval x = C.eval (List.ofFn x)`. -/
theorem compilePureAC0ToAW_spec (C : AC0Circuit) (hWF : C.WellFormed) (hPure : IsPureAC0 C) :
    (compilePureAC0ToAW C).WellFormed ∧
    (compilePureAC0ToAW C).size ≤ 2 * C.gates.length ∧
    (compilePureAC0ToAW C).depth ≤ C.depth ∧
    ∀ x : Fin C.varCount → Bool, (compilePureAC0ToAW C).eval x = C.eval (List.ofFn x) := by
  have hdemorgan_all : ∀ (l : List Nat) (p : Nat → Bool),
      l.any (fun s => !(p s)) = !(l.all p) := by
    intro l p
    induction l with
    | nil => rfl
    | cons a as ih => simp only [List.any_cons, List.all_cons, ih]; cases p a <;> simp
  have hdemorgan_any : ∀ (l : List Nat) (p : Nat → Bool),
      l.all (fun s => !(p s)) = !(l.any p) := by
    intro l p
    induction l with
    | nil => rfl
    | cons a as ih => simp only [List.all_cons, List.any_cons, ih]; cases p a <;> simp
  have hfoldr_max_le : ∀ {α : Type} (l : List α) (f : α → Nat) (M : Nat),
      (∀ a ∈ l, f a ≤ M) → l.foldr (fun a acc => max (f a) acc) 0 ≤ M := by
    intro α l f M h
    induction l with
    | nil => exact Nat.zero_le M
    | cons a as ih =>
        simp only [List.foldr_cons, max_le_iff]
        exact ⟨h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)⟩
  have hmem_foldr_max : ∀ {α : Type} (l : List α) (f : α → Nat) (a : α),
      a ∈ l → f a ≤ l.foldr (fun x acc => max (f x) acc) 0 := by
    intro α l f a
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
        intro h
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl | h'
        · exact le_max_left _ _
        · exact le_trans (ih h') (le_max_right _ _)
  -- Prefix invariant across `k ≤ C.gates.length`.
  have hinv : ∀ (k : Nat) (_hk : k ≤ C.gates.length),
      let gs := C.gates.take k
      let st := gs.foldl (compilePureGateStep C.varCount) ⟨[], [], []⟩
      st.posWires.length = k ∧
      st.negWires.length = k ∧
      st.out.length ≤ 2 * k ∧
      (∀ i < k, st.posWires.getD i 0 < st.out.length ∧ st.negWires.getD i 0 < st.out.length) ∧
      (∀ (j : Nat) (hj : j < st.out.length), (st.out[j]'hj).valid j = true) ∧
      (∀ (x : Fin C.varCount → Bool) (i : Nat), i < k →
        (evalAWGates x st.out []).getD (st.posWires.getD i 0) false =
          (ac0EvalGates (List.ofFn x) gs []).getD i false ∧
        (evalAWGates x st.out []).getD (st.negWires.getD i 0) false =
          !((ac0EvalGates (List.ofFn x) gs []).getD i false)) ∧
      (∀ i < k,
        (awGateDepths st.out).getD (st.posWires.getD i 0) 0 ≤ (ac0Depths gs).getD i 0 ∧
        (awGateDepths st.out).getD (st.negWires.getD i 0) 0 ≤ (ac0Depths gs).getD i 0) ∧
      ((awGateDepths st.out).foldr max 0 ≤ (ac0Depths gs).foldl max 0) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨rfl, rfl, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
          fun _ hj => absurd hj (Nat.not_lt_zero _),
          fun _ i hi => absurd hi (Nat.not_lt_zero _),
          fun i hi => absurd hi (Nat.not_lt_zero _), le_rfl⟩
    | succ k ih =>
        intro hk
        have hklt : k < C.gates.length := by omega
        obtain ⟨hpLen, hnLen, hoLen, hbounds, hvalid, heval, hdep_i, hdep_max⟩ := ih (by omega)
        set gs := C.gates.take k
        set g := C.gates[k]
        set st := gs.foldl (compilePureGateStep C.varCount) ⟨[], [], []⟩
        have htake : C.gates.take (k + 1) = gs ++ [g] := List.take_succ_eq_append_getElem hklt
        have hst' : (C.gates.take (k + 1)).foldl (compilePureGateStep C.varCount) ⟨[], [], []⟩ =
            compilePureGateStep C.varCount st g := by
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hev_step : ∀ x : Fin C.varCount → Bool,
            ac0EvalGates (List.ofFn x) (C.gates.take (k + 1)) [] =
              ac0EvalGates (List.ofFn x) gs [] ++
                [g.eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs [])] := by
          intro x; unfold ac0EvalGates; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hdep_step :
            ac0Depths (C.gates.take (k + 1)) =
              ac0Depths gs ++ [ac0GateDepth (ac0Depths gs) g] := by
          unfold ac0Depths; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen_ac0_ev : ∀ x : Fin C.varCount → Bool,
            (ac0EvalGates (List.ofFn x) gs []).length = k := by
          intro x
          rw [length_ac0EvalGates, List.length_nil, zero_add, List.length_take]
          omega
        have hlen_ac0_d : (ac0Depths gs).length = k := by
          rw [length_ac0Depths, List.length_take]; omega
        have hmax_step :
            (ac0Depths (C.gates.take (k + 1))).foldl max 0 =
              max ((ac0Depths gs).foldl max 0) (ac0GateDepth (ac0Depths gs) g) := by
          rw [hdep_step, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hgWF : g.valid C.varCount k = true := hWF.2 ⟨k, hklt⟩
        have hgPure : IsPureAC0Gate g := hPure g (List.getElem_mem hklt)
        -- Helper for appending two gates `[g₀, g₁]` onto `st.out` at `(L, L + 1)`.
        have hpair_step :
            ∀ (g₀ g₁ : AWGate C.varCount)
              (hv0 : g₀.valid st.out.length = true)
              (hv1 : g₁.valid (st.out.length + 1) = true)
              (hev_pair : ∀ x : Fin C.varCount → Bool,
                let aw := evalAWGates x st.out []
                g₀.eval x aw = g.eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs []) ∧
                g₁.eval x (aw ++ [g₀.eval x aw]) =
                  !(g.eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs [])))
              (hd0 : awGateDepth (awGateDepths st.out) g₀ ≤ ac0GateDepth (ac0Depths gs) g)
              (hd1 : awGateDepth (awGateDepths st.out ++ [awGateDepth (awGateDepths st.out) g₀]) g₁ ≤
                ac0GateDepth (ac0Depths gs) g),
              let st' : DualRailState C.varCount :=
                ⟨st.out ++ [g₀, g₁], st.posWires ++ [st.out.length],
                  st.negWires ++ [st.out.length + 1]⟩
              st'.posWires.length = k + 1 ∧
              st'.negWires.length = k + 1 ∧
              st'.out.length ≤ 2 * (k + 1) ∧
              (∀ i < k + 1, st'.posWires.getD i 0 < st'.out.length ∧
                st'.negWires.getD i 0 < st'.out.length) ∧
              (∀ (j : Nat) (hj : j < st'.out.length), (st'.out[j]'hj).valid j = true) ∧
              (∀ (x : Fin C.varCount → Bool) (i : Nat), i < k + 1 →
                (evalAWGates x st'.out []).getD (st'.posWires.getD i 0) false =
                  (ac0EvalGates (List.ofFn x) (C.gates.take (k + 1)) []).getD i false ∧
                (evalAWGates x st'.out []).getD (st'.negWires.getD i 0) false =
                  !((ac0EvalGates (List.ofFn x) (C.gates.take (k + 1)) []).getD i false)) ∧
              (∀ i < k + 1,
                (awGateDepths st'.out).getD (st'.posWires.getD i 0) 0 ≤
                  (ac0Depths (C.gates.take (k + 1))).getD i 0 ∧
                (awGateDepths st'.out).getD (st'.negWires.getD i 0) 0 ≤
                  (ac0Depths (C.gates.take (k + 1))).getD i 0) ∧
              ((awGateDepths st'.out).foldr max 0 ≤
                (ac0Depths (C.gates.take (k + 1))).foldl max 0) := by
          intro g₀ g₁ hv0 hv1 hev_pair hd0 hd1
          refine ⟨by simp [hpLen], by simp [hnLen], by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hik : i < k
            · rw [getD_append_left st.posWires _ i 0 (by omega),
                getD_append_left st.negWires _ i 0 (by omega)]
              have ⟨h1, h2⟩ := hbounds i hik
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            · have heq : i = k := by omega
              rw [heq]
              have hpAt : (st.posWires ++ [st.out.length]).getD k 0 = st.out.length := by
                rw [← hpLen]; exact getD_append_at st.posWires st.out.length [] 0
              have hnAt : (st.negWires ++ [st.out.length + 1]).getD k 0 = st.out.length + 1 := by
                rw [← hnLen]; exact getD_append_at st.negWires (st.out.length + 1) [] 0
              rw [hpAt, hnAt]
              simp
          · intro j hj
            simp only [List.length_append, List.length_cons, List.length_nil] at hj
            by_cases hjl : j < st.out.length
            · rw [List.getElem_append_left hjl]; exact hvalid j hjl
            · by_cases hjeq : j = st.out.length
              · subst hjeq
                rw [List.getElem_append_right le_rfl]
                simpa using hv0
              · have hj1 : j = st.out.length + 1 := by omega
                subst hj1
                rw [List.getElem_append_right (Nat.le_succ st.out.length)]
                simpa using hv1
          · intro x i hi
            have haw_step : evalAWGates x (st.out ++ [g₀, g₁]) [] =
                evalAWGates x st.out [] ++
                  [g₀.eval x (evalAWGates x st.out []),
                   g₁.eval x (evalAWGates x st.out [] ++ [g₀.eval x (evalAWGates x st.out [])])] := by
              rw [evalAWGates_append]
              simp [evalAWGates, List.append_assoc]
            have hlen_aw : (evalAWGates x st.out []).length = st.out.length := by
              rw [length_evalAWGates_aux, List.length_nil, zero_add]
            rw [haw_step, hev_step x]
            by_cases hik : i < k
            · rw [getD_append_left st.posWires _ i 0 (by omega),
                getD_append_left st.negWires _ i 0 (by omega)]
              have ⟨hb1, hb2⟩ := hbounds i hik
              rw [getD_append_left (evalAWGates x st.out []) _ (st.posWires.getD i 0) false
                  (by rw [hlen_aw]; exact hb1),
                getD_append_left (evalAWGates x st.out []) _ (st.negWires.getD i 0) false
                  (by rw [hlen_aw]; exact hb2),
                getD_append_left (ac0EvalGates (List.ofFn x) gs []) _ i false
                  (by rw [hlen_ac0_ev]; exact hik)]
              exact heval x i hik
            · have heq : i = k := by omega
              rw [heq]
              have hpAt : (st.posWires ++ [st.out.length]).getD k 0 = st.out.length := by
                rw [← hpLen]; exact getD_append_at st.posWires st.out.length [] 0
              have hnAt : (st.negWires ++ [st.out.length + 1]).getD k 0 = st.out.length + 1 := by
                rw [← hnLen]; exact getD_append_at st.negWires (st.out.length + 1) [] 0
              have hac0At : (ac0EvalGates (List.ofFn x) gs [] ++
                  [g.eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs [])]).getD k false =
                  g.eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs []) := by
                rw [← hlen_ac0_ev x]; exact getD_append_at _ _ _ _
              rw [hpAt, hnAt, hac0At, ← hlen_aw, getD_append_at, getD_append_at_succ]
              exact hev_pair x
          · intro i hi
            have hds_step : awGateDepths (st.out ++ [g₀, g₁]) =
                awGateDepths st.out ++
                  [awGateDepth (awGateDepths st.out) g₀,
                   awGateDepth (awGateDepths st.out ++ [awGateDepth (awGateDepths st.out) g₀]) g₁] := by
              unfold awGateDepths
              rw [List.foldl_append]
              simp [List.append_assoc]
            have hlen_ds : (awGateDepths st.out).length = st.out.length := length_awGateDepths_aux _
            rw [hds_step, hdep_step]
            by_cases hik : i < k
            · rw [getD_append_left st.posWires _ i 0 (by omega),
                getD_append_left st.negWires _ i 0 (by omega)]
              have ⟨hb1, hb2⟩ := hbounds i hik
              rw [getD_append_left (awGateDepths st.out) _ (st.posWires.getD i 0) 0
                  (by rw [hlen_ds]; exact hb1),
                getD_append_left (awGateDepths st.out) _ (st.negWires.getD i 0) 0
                  (by rw [hlen_ds]; exact hb2),
                getD_append_left (ac0Depths gs) _ i 0 (by rw [hlen_ac0_d]; exact hik)]
              exact hdep_i i hik
            · have heq : i = k := by omega
              rw [heq]
              have hpAt : (st.posWires ++ [st.out.length]).getD k 0 = st.out.length := by
                rw [← hpLen]; exact getD_append_at st.posWires st.out.length [] 0
              have hnAt : (st.negWires ++ [st.out.length + 1]).getD k 0 = st.out.length + 1 := by
                rw [← hnLen]; exact getD_append_at st.negWires (st.out.length + 1) [] 0
              have hdAt : (ac0Depths gs ++ [ac0GateDepth (ac0Depths gs) g]).getD k 0 =
                  ac0GateDepth (ac0Depths gs) g := by
                rw [← hlen_ac0_d]; exact getD_append_at _ _ _ _
              rw [hpAt, hnAt, hdAt, ← hlen_ds, getD_append_at, getD_append_at_succ]
              exact ⟨hd0, hd1⟩
          · have hds_step : awGateDepths (st.out ++ [g₀, g₁]) =
                awGateDepths st.out ++
                  [awGateDepth (awGateDepths st.out) g₀,
                   awGateDepth (awGateDepths st.out ++ [awGateDepth (awGateDepths st.out) g₀]) g₁] := by
              unfold awGateDepths
              rw [List.foldl_append]
              simp [List.append_assoc]
            rw [hds_step, hmax_step]
            refine hfoldr_max_le _ id _ fun d hd => ?_
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h1 | rfl | rfl
            · exact le_trans (hmem_foldr_max _ id d h1) (le_trans hdep_max (le_max_left _ _))
            · exact le_trans hd0 (le_max_right _ _)
            · exact le_trans hd1 (le_max_right _ _)
        dsimp only
        rw [hst']
        cases hg : g with
        | const b =>
            exact hpair_step (.const b) (.const (!b)) rfl rfl
              (fun _ => by simp [hg, AC0GateOp.eval, AWGate.eval])
              (Nat.zero_le _) (Nat.zero_le _)
        | input idx =>
            have hidx : idx < C.varCount := by simpa [hg, AC0GateOp.valid] using hgWF
            dsimp only [compilePureGateStep]
            simp only [hidx, ↓reduceDIte]
            exact hpair_step (.lit ⟨⟨idx, hidx⟩, true⟩) (.lit ⟨⟨idx, hidx⟩, false⟩) rfl rfl
              (fun x => by
                simp only [hg, AWGate.eval, AWLit.eval, ↓reduceIte, Bool.false_eq_true,
                  AC0GateOp.eval, lookup_ofFn x idx hidx, and_self])
              (Nat.zero_le _) (Nat.zero_le _)
        | neg s =>
            have hs : s < k := by simpa [hg, AC0GateOp.valid] using hgWF
            dsimp only [compilePureGateStep]
            refine ⟨by simp [hpLen], by simp [hnLen], by omega, ?_, hvalid, ?_, ?_, ?_⟩
            · intro i hi
              by_cases hik : i < k
              · rw [getD_append_left st.posWires _ i 0 (by omega),
                  getD_append_left st.negWires _ i 0 (by omega)]
                exact hbounds i hik
              · have heq : i = k := by omega
                rw [heq]
                have hpAt : (st.posWires ++ [st.negWires.getD s 0]).getD k 0 = st.negWires.getD s 0 := by
                  rw [← hpLen]; exact getD_append_at _ _ _ _
                have hnAt : (st.negWires ++ [st.posWires.getD s 0]).getD k 0 = st.posWires.getD s 0 := by
                  rw [← hnLen]; exact getD_append_at _ _ _ _
                rw [hpAt, hnAt]
                exact ⟨(hbounds s hs).2, (hbounds s hs).1⟩
            · intro x i hi
              rw [hev_step x]
              by_cases hik : i < k
              · rw [getD_append_left st.posWires _ i 0 (by omega),
                  getD_append_left st.negWires _ i 0 (by omega),
                  getD_append_left (ac0EvalGates (List.ofFn x) gs []) _ i false
                    (by rw [hlen_ac0_ev]; exact hik)]
                exact heval x i hik
              · have heq : i = k := by omega
                rw [heq]
                have hpAt : (st.posWires ++ [st.negWires.getD s 0]).getD k 0 = st.negWires.getD s 0 := by
                  rw [← hpLen]; exact getD_append_at _ _ _ _
                have hnAt : (st.negWires ++ [st.posWires.getD s 0]).getD k 0 = st.posWires.getD s 0 := by
                  rw [← hnLen]; exact getD_append_at _ _ _ _
                have hac0At : (ac0EvalGates (List.ofFn x) gs [] ++
                    [g.eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs [])]).getD k false =
                    g.eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs []) := by
                  rw [← hlen_ac0_ev x]; exact getD_append_at _ _ _ _
                rw [hpAt, hnAt, hac0At, hg]
                have ⟨hsp, hsn⟩ := heval x s hs
                simp only [AC0GateOp.eval, OracleCircuit.lookup, ← List.getD_eq_getElem?_getD]
                rw [hsn, hsp, Bool.not_not]
                exact ⟨rfl, rfl⟩
            · intro i hi
              rw [hdep_step]
              by_cases hik : i < k
              · rw [getD_append_left st.posWires _ i 0 (by omega),
                  getD_append_left st.negWires _ i 0 (by omega),
                  getD_append_left (ac0Depths gs) _ i 0 (by rw [hlen_ac0_d]; exact hik)]
                exact hdep_i i hik
              · have heq : i = k := by omega
                rw [heq]
                have hpAt : (st.posWires ++ [st.negWires.getD s 0]).getD k 0 = st.negWires.getD s 0 := by
                  rw [← hpLen]; exact getD_append_at _ _ _ _
                have hnAt : (st.negWires ++ [st.posWires.getD s 0]).getD k 0 = st.posWires.getD s 0 := by
                  rw [← hnLen]; exact getD_append_at _ _ _ _
                have hdAt : (ac0Depths gs ++ [ac0GateDepth (ac0Depths gs) g]).getD k 0 =
                    ac0GateDepth (ac0Depths gs) g := by
                  rw [← hlen_ac0_d]; exact getD_append_at _ _ _ _
                rw [hpAt, hnAt, hdAt, hg]
                simp only [ac0GateDepth]
                exact ⟨(hdep_i s hs).2, (hdep_i s hs).1⟩
            · rw [hmax_step]
              exact le_trans hdep_max (le_max_left _ _)
        | andGate srcs =>
            have hsrcs : ∀ s ∈ srcs, s < k := by
              simpa [hg, AC0GateOp.valid, List.all_eq_true] using hgWF
            let g₀ : AWGate C.varCount := .and (srcs.map fun s => st.posWires.getD s 0)
            let g₁ : AWGate C.varCount := .or (srcs.map fun s => st.negWires.getD s 0)
            have hv0 : g₀.valid st.out.length = true := by
              simp only [g₀, AWGate.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
              rintro _ ⟨s, hs, rfl⟩; exact (hbounds s (hsrcs s hs)).1
            have hv1 : g₁.valid (st.out.length + 1) = true := by
              simp only [g₁, AWGate.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
              rintro _ ⟨s, hs, rfl⟩; exact Nat.lt_succ_of_lt (hbounds s (hsrcs s hs)).2
            have hev_p : ∀ x : Fin C.varCount → Bool,
                let aw := evalAWGates x st.out []
                g₀.eval x aw = (AC0GateOp.andGate srcs).eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs []) ∧
                g₁.eval x (aw ++ [g₀.eval x aw]) =
                  !((AC0GateOp.andGate srcs).eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs [])) := by
              intro x
              have hlen_aw : (evalAWGates x st.out []).length = st.out.length := by
                rw [length_evalAWGates_aux, List.length_nil, zero_add]
              have h1 : g₀.eval x (evalAWGates x st.out []) =
                  srcs.all (OracleCircuit.lookup (ac0EvalGates (List.ofFn x) gs [])) := by
                simp only [g₀, AWGate.eval, List.all_map]
                have hcongr : ∀ (l : List Nat) (p q : Nat → Bool),
                    (∀ s ∈ l, p s = q s) → l.all p = l.all q := by
                  intro l p q h
                  induction l with
                  | nil => rfl
                  | cons a as ihl =>
                      simp only [List.all_cons, h a List.mem_cons_self,
                        ihl (fun b hb => h b (List.mem_cons_of_mem a hb))]
                refine hcongr srcs _ _ fun s hs => ?_
                simp only [Function.comp_apply, OracleCircuit.lookup, ← List.getD_eq_getElem?_getD]
                exact (heval x s (hsrcs s hs)).1
              have h2 : g₁.eval x (evalAWGates x st.out [] ++ [g₀.eval x (evalAWGates x st.out [])]) =
                  !(srcs.all (OracleCircuit.lookup (ac0EvalGates (List.ofFn x) gs []))) := by
                rw [← hdemorgan_all]
                simp only [g₁, AWGate.eval, List.any_map]
                have hcongr : ∀ (l : List Nat) (p q : Nat → Bool),
                    (∀ s ∈ l, p s = q s) → l.any p = l.any q := by
                  intro l p q h
                  induction l with
                  | nil => rfl
                  | cons a as ihl =>
                      simp only [List.any_cons, h a List.mem_cons_self,
                        ihl (fun b hb => h b (List.mem_cons_of_mem a hb))]
                refine hcongr srcs _ _ fun s hs => ?_
                simp only [Function.comp_apply, OracleCircuit.lookup, ← List.getD_eq_getElem?_getD]
                rw [getD_append_left _ _ _ false (by rw [hlen_aw]; exact (hbounds s (hsrcs s hs)).2)]
                exact (heval x s (hsrcs s hs)).2
              exact ⟨h1, h2⟩
            have hd0 : awGateDepth (awGateDepths st.out) g₀ ≤ ac0GateDepth (ac0Depths gs) (.andGate srcs) := by
              simp only [g₀, awGateDepth, ac0GateDepth, foldl_max_map_eq, Nat.zero_max]
              refine Nat.add_le_add_left ?_ 1
              refine hfoldr_max_le _ _ _ fun w hw => ?_
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
              exact le_trans (hdep_i s (hsrcs s hs)).1
                (hmem_foldr_max srcs (fun s => (ac0Depths gs).getD s 0) s hs)
            have hd1 : awGateDepth (awGateDepths st.out ++ [awGateDepth (awGateDepths st.out) g₀]) g₁ ≤
                ac0GateDepth (ac0Depths gs) (.andGate srcs) := by
              have hlen_ds : (awGateDepths st.out).length = st.out.length := length_awGateDepths_aux _
              simp only [g₁, awGateDepth, ac0GateDepth, foldl_max_map_eq, Nat.zero_max]
              refine Nat.add_le_add_left ?_ 1
              refine hfoldr_max_le _ _ _ fun w hw => ?_
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
              rw [getD_append_left _ _ _ 0 (by rw [hlen_ds]; exact (hbounds s (hsrcs s hs)).2)]
              exact le_trans (hdep_i s (hsrcs s hs)).2
                (hmem_foldr_max srcs (fun s => (ac0Depths gs).getD s 0) s hs)
            exact hpair_step g₀ g₁ hv0 hv1 (by simpa only [hg] using hev_p)
              (by simpa only [hg] using hd0) (by simpa only [hg] using hd1)
        | orGate srcs =>
            have hsrcs : ∀ s ∈ srcs, s < k := by
              simpa [hg, AC0GateOp.valid, List.all_eq_true] using hgWF
            let g₀ : AWGate C.varCount := .or (srcs.map fun s => st.posWires.getD s 0)
            let g₁ : AWGate C.varCount := .and (srcs.map fun s => st.negWires.getD s 0)
            have hv0 : g₀.valid st.out.length = true := by
              simp only [g₀, AWGate.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
              rintro _ ⟨s, hs, rfl⟩; exact (hbounds s (hsrcs s hs)).1
            have hv1 : g₁.valid (st.out.length + 1) = true := by
              simp only [g₁, AWGate.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
              rintro _ ⟨s, hs, rfl⟩; exact Nat.lt_succ_of_lt (hbounds s (hsrcs s hs)).2
            have hev_p : ∀ x : Fin C.varCount → Bool,
                let aw := evalAWGates x st.out []
                g₀.eval x aw = (AC0GateOp.orGate srcs).eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs []) ∧
                g₁.eval x (aw ++ [g₀.eval x aw]) =
                  !((AC0GateOp.orGate srcs).eval (List.ofFn x) (ac0EvalGates (List.ofFn x) gs [])) := by
              intro x
              have hlen_aw : (evalAWGates x st.out []).length = st.out.length := by
                rw [length_evalAWGates_aux, List.length_nil, zero_add]
              have h1 : g₀.eval x (evalAWGates x st.out []) =
                  srcs.any (OracleCircuit.lookup (ac0EvalGates (List.ofFn x) gs [])) := by
                simp only [g₀, AWGate.eval, List.any_map]
                have hcongr : ∀ (l : List Nat) (p q : Nat → Bool),
                    (∀ s ∈ l, p s = q s) → l.any p = l.any q := by
                  intro l p q h
                  induction l with
                  | nil => rfl
                  | cons a as ihl =>
                      simp only [List.any_cons, h a List.mem_cons_self,
                        ihl (fun b hb => h b (List.mem_cons_of_mem a hb))]
                refine hcongr srcs _ _ fun s hs => ?_
                simp only [Function.comp_apply, OracleCircuit.lookup, ← List.getD_eq_getElem?_getD]
                exact (heval x s (hsrcs s hs)).1
              have h2 : g₁.eval x (evalAWGates x st.out [] ++ [g₀.eval x (evalAWGates x st.out [])]) =
                  !(srcs.any (OracleCircuit.lookup (ac0EvalGates (List.ofFn x) gs []))) := by
                rw [← hdemorgan_any]
                simp only [g₁, AWGate.eval, List.all_map]
                have hcongr : ∀ (l : List Nat) (p q : Nat → Bool),
                    (∀ s ∈ l, p s = q s) → l.all p = l.all q := by
                  intro l p q h
                  induction l with
                  | nil => rfl
                  | cons a as ihl =>
                      simp only [List.all_cons, h a List.mem_cons_self,
                        ihl (fun b hb => h b (List.mem_cons_of_mem a hb))]
                refine hcongr srcs _ _ fun s hs => ?_
                simp only [Function.comp_apply, OracleCircuit.lookup, ← List.getD_eq_getElem?_getD]
                rw [getD_append_left _ _ _ false (by rw [hlen_aw]; exact (hbounds s (hsrcs s hs)).2)]
                exact (heval x s (hsrcs s hs)).2
              exact ⟨h1, h2⟩
            have hd0 : awGateDepth (awGateDepths st.out) g₀ ≤ ac0GateDepth (ac0Depths gs) (.orGate srcs) := by
              simp only [g₀, awGateDepth, ac0GateDepth, foldl_max_map_eq, Nat.zero_max]
              refine Nat.add_le_add_left ?_ 1
              refine hfoldr_max_le _ _ _ fun w hw => ?_
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
              exact le_trans (hdep_i s (hsrcs s hs)).1
                (hmem_foldr_max srcs (fun s => (ac0Depths gs).getD s 0) s hs)
            have hd1 : awGateDepth (awGateDepths st.out ++ [awGateDepth (awGateDepths st.out) g₀]) g₁ ≤
                ac0GateDepth (ac0Depths gs) (.orGate srcs) := by
              have hlen_ds : (awGateDepths st.out).length = st.out.length := length_awGateDepths_aux _
              simp only [g₁, awGateDepth, ac0GateDepth, foldl_max_map_eq, Nat.zero_max]
              refine Nat.add_le_add_left ?_ 1
              refine hfoldr_max_le _ _ _ fun w hw => ?_
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
              rw [getD_append_left _ _ _ 0 (by rw [hlen_ds]; exact (hbounds s (hsrcs s hs)).2)]
              exact le_trans (hdep_i s (hsrcs s hs)).2
                (hmem_foldr_max srcs (fun s => (ac0Depths gs).getD s 0) s hs)
            exact hpair_step g₀ g₁ hv0 hv1 (by simpa only [hg] using hev_p)
              (by simpa only [hg] using hd0) (by simpa only [hg] using hd1)
        | mod3 _ =>
            simp [hg, IsPureAC0Gate] at hgPure
  have hfull := hinv C.gates.length le_rfl
  simp only [List.take_length] at hfull
  obtain ⟨_, _, hoLen, hbounds, hvalid, heval, _, hdep_max⟩ := hfull
  refine ⟨⟨(hbounds C.output hWF.1).1, fun j => hvalid j.1 j.isLt⟩,
    hoLen, hdep_max, fun x => ?_⟩
  have h1 := (heval x C.output hWF.1).1
  simpa [compilePureAC0ToAW, AWAC0.eval, AC0Circuit.eval, OracleCircuit.lookup,
    ← List.getD_eq_getElem?_getD] using h1

/-- Reverse compiler from any `AWAC0 n` circuit to a `mod3`-free `AC0Circuit` with `varCount = n`,
emitting 2 gates per `AWGate` (`2 * i + 1` carries the value of gate `i`). -/
def compileAWGateToAC0 {n : Nat} (pos : Nat) : AWGate n → List AC0GateOp
  | .const b => [.const b, .const b]
  | .lit l => if l.pos then [.input l.var.1, .input l.var.1] else [.input l.var.1, .neg (2 * pos)]
  | .or ins => [.const false, .orGate (ins.map fun j => 2 * j + 1)]
  | .and ins => [.const false, .andGate (ins.map fun j => 2 * j + 1)]

/-- Compile an `AWAC0 n` circuit to a `mod3`-free `AC0Circuit` on `n` inputs. -/
def compileAWToAC0 {n : Nat} (C : AWAC0 n) : AC0Circuit :=
  let gs := (List.range C.gates.length).flatMap fun i =>
    match C.gates[i]? with
    | some g => compileAWGateToAC0 i g
    | none => [.const false, .const false]
  ⟨n, gs, 2 * C.output + 1⟩

/-- Every `compileAWToAC0 C` is `mod3`-free (`IsPureAC0`). -/
theorem compileAWToAC0_isPure {n : Nat} (C : AWAC0 n) : IsPureAC0 (compileAWToAC0 C) := by
  intro g hg
  simp only [compileAWToAC0, List.mem_flatMap] at hg
  obtain ⟨i, _, hgi⟩ := hg
  cases hci : C.gates[i]? with
  | none =>
      rw [hci] at hgi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgi
      rcases hgi with rfl | rfl <;> trivial
  | some ag =>
      rw [hci] at hgi
      rcases ag with _ | l | _ | _
      · simp only [compileAWGateToAC0, List.mem_cons, List.not_mem_nil, or_false] at hgi
        rcases hgi with rfl | rfl <;> trivial
      · cases hl : l.pos <;>
          simp only [compileAWGateToAC0, hl, ↓reduceIte, Bool.false_eq_true, List.mem_cons,
            List.not_mem_nil, or_false] at hgi <;>
          (rcases hgi with rfl | rfl <;> trivial)
      · simp only [compileAWGateToAC0, List.mem_cons, List.not_mem_nil, or_false] at hgi
        rcases hgi with rfl | rfl <;> trivial
      · simp only [compileAWGateToAC0, List.mem_cons, List.not_mem_nil, or_false] at hgi
        rcases hgi with rfl | rfl <;> trivial

/-- **Direct Fooling of `PNP.AC0ParityLowerBound.AC0Circuit` (`aw85_fools_pure_AC0Circuit`):**
For every depth `d ≥ 1`, exponent `c ≥ 1`, and seed root `m ≥ 1`, there exists `N₀` such that for
all `n ≥ N₀`, `aw85PRG d (c + 1) m n` has seed length `≤ n^{1/m}` and fools EVERY well-formed
`mod3`-free `AC0Circuit` with `varCount = n`, `depth ≤ d`, and `gates.length ≤ n ^ c` to additive
error `≤ 1 / n ^ c`. -/
theorem aw85_fools_pure_AC0Circuit (d c m : Nat) (hd : 1 ≤ d) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    ∃ N₀ : Nat, ∀ n ≥ N₀,
      (aw85SeedLen d (c + 1) m n) ^ m ≤ n ∧
      ∀ C : AC0Circuit, C.WellFormed → IsPureAC0 C → C.varCount = n →
        C.depth ≤ d → C.gates.length ≤ n ^ c →
        |probEvent (aw85PRGDist d (c + 1) m n) (fun x => C.eval (List.ofFn x)) -
          probEvent (unifDist (Fin n → Bool)) (fun x => C.eval (List.ofFn x))| ≤
          1 / (n : ℚ) ^ c := by
  obtain ⟨N₁, hPRG⟩ := aw85_sublinear_seed_ac0_prg d (c + 1) m hd (by omega) hm
  refine ⟨max N₁ 2, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hseed, hfool⟩ := hPRG n hn1
  refine ⟨hseed, fun C hWF hPure hvc hdep hsz => ?_⟩
  subst hvc
  obtain ⟨hCwf, hCsz, hCdep, hCev⟩ := compilePureAC0ToAW_spec C hWF hPure
  have hfn : (fun x : Fin C.varCount → Bool => C.eval (List.ofFn x)) = (compilePureAC0ToAW C).eval :=
    funext fun x => (hCev x).symm
  rw [hfn]
  have hsz' : (compilePureAC0ToAW C).size ≤ C.varCount ^ (c + 1) := by
    calc
      (compilePureAC0ToAW C).size ≤ 2 * C.gates.length := hCsz
      _ ≤ 2 * C.varCount ^ c := Nat.mul_le_mul_left 2 hsz
      _ ≤ C.varCount * C.varCount ^ c := Nat.mul_le_mul_right _ hn2
      _ = C.varCount ^ (c + 1) := by rw [pow_succ, Nat.mul_comm]
  have herr := hfool (compilePureAC0ToAW C) hCwf (le_trans hCdep hdep) hsz'
  have hpow_le : (C.varCount : ℚ) ^ c ≤ (C.varCount : ℚ) ^ (c + 1) := by
    have h1 : C.varCount ^ c ≤ C.varCount ^ (c + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ c)
    exact_mod_cast h1
  have hinv_le : (1 : ℚ) / (C.varCount : ℚ) ^ (c + 1) ≤ 1 / (C.varCount : ℚ) ^ c :=
    one_div_le_one_div_of_le (by positivity) hpow_le
  exact le_trans herr hinv_le

/-- Exact agreement between `awParity` and `PNP.AC0ParityLowerBound.parityVec`. -/
theorem awParity_eq_parityVec {n : Nat} (x : Fin n → Bool) :
    awParity x = parityVec x := by
  have haux : ∀ (l : List (Fin n)),
      l.foldr (fun i acc => xor (x i) acc) false = parityWord (l.map x) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        simp only [List.foldr_cons, List.map_cons, parityWord_cons, ih]
  have hmap : (List.finRange n).map x = List.ofFn x := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  rw [awParity, haux, hmap, parityVec]

/-- **Sharpness and `PARITY ∉ AC⁰` Synthesis (`aw85_parity_equivalence_and_lower_bound_contrast`):**
Unifies `PARITY ∉ AC⁰` (`parity_not_in_AC0`), the exact parity agreement `awParity = parityVec`,
the `(n - 1)`-wise sharpness bound (`evenParityDist` has advantage `1/2` on `parityVec`), and
Ajtai–Wigderson's unconditional fooling of all `MOD₃`-free `AC0Circuit`s. -/
theorem aw85_parity_equivalence_and_lower_bound_contrast :
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) ∧
    (∀ (n : Nat) (hn : 1 ≤ n),
      IsKWiseUniform (n - 1) (evenParityDist n hn) ∧
      |probEvent (evenParityDist n hn) parityVec -
        probEvent (unifDist (Fin n → Bool)) parityVec| = 1 / 2) ∧
    (∀ (d c m : Nat), 1 ≤ d → 1 ≤ c → 1 ≤ m →
      ∃ N₀ : Nat, ∀ n ≥ N₀,
        (aw85SeedLen d (c + 1) m n) ^ m ≤ n ∧
        ∀ C : AC0Circuit, C.WellFormed → IsPureAC0 C → C.varCount = n →
          C.depth ≤ d → C.gates.length ≤ n ^ c →
          |probEvent (aw85PRGDist d (c + 1) m n) (fun x => C.eval (List.ofFn x)) -
            probEvent (unifDist (Fin n → Bool)) (fun x => C.eval (List.ofFn x))| ≤
            1 / (n : ℚ) ^ c) := by
  refine ⟨parity_not_in_AC0, fun n hn => ?_, aw85_fools_pure_AC0Circuit⟩
  have hfun : (parityVec : (Fin n → Bool) → Bool) = awParity :=
    funext fun x => (awParity_eq_parityVec x).symm
  rw [hfun]
  exact aw85_kwise_fails_parity n hn

end AC0ParityBridge

/-! ## Section 2: Bridge to `PNP.RazTalAC0FourierTailCore` (Decision-Tree Isomorphism & Fourier `L₁`) -/

section RazTalFourierBridge

/-- Convert an `AWDT n` to a `PNP.RazTalAC0FourierTailCore.DecisionTree n`. -/
def awDTToRT {n : Nat} : AWDT n → DecisionTree n
  | .leaf b => .leaf b
  | .branch v lo hi => .branch v (awDTToRT lo) (awDTToRT hi)

/-- Convert a `PNP.RazTalAC0FourierTailCore.DecisionTree n` to an `AWDT n`. -/
def rtToAWDT {n : Nat} : DecisionTree n → AWDT n
  | .leaf b => .leaf b
  | .branch v lo hi => .branch v (rtToAWDT lo) (rtToAWDT hi)

/-- `rtToAWDT ∘ awDTToRT = id`. -/
theorem rtToAWDT_awDTToRT {n : Nat} : ∀ T : AWDT n, rtToAWDT (awDTToRT T) = T
  | .leaf _ => rfl
  | .branch v lo hi => by
      simp [awDTToRT, rtToAWDT, rtToAWDT_awDTToRT lo, rtToAWDT_awDTToRT hi]

/-- `awDTToRT ∘ rtToAWDT = id`. -/
theorem awDTToRT_rtToAWDT {n : Nat} : ∀ T : DecisionTree n, awDTToRT (rtToAWDT T) = T
  | .leaf _ => rfl
  | .branch v lo hi => by
      simp [awDTToRT, rtToAWDT, awDTToRT_rtToAWDT lo, awDTToRT_rtToAWDT hi]

/-- `awDTToRT` preserves exact Boolean evaluation. -/
theorem eval_awDTToRT {n : Nat} : ∀ (T : AWDT n) (x : Fin n → Bool),
    (awDTToRT T).eval x = T.eval x
  | .leaf _, _ => rfl
  | .branch v lo hi, x => by
      simp only [awDTToRT, DecisionTree.eval, AWDT.eval]
      cases x v <;> simp [eval_awDTToRT]

/-- `awDTToRT` preserves exact decision-tree depth. -/
theorem depth_awDTToRT {n : Nat} : ∀ T : AWDT n, (awDTToRT T).depth = T.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by simp [awDTToRT, DecisionTree.depth, AWDT.depth, depth_awDTToRT]

/-- Compile a width-`0` `AWStageCirc n` to a `PNP.RazTalAC0FourierTailCore.AC0DAG n`. -/
def stageCircToRTDAG {n : Nat} (C : AWStageCirc n) : AC0DAG n :=
  ⟨C.gates.map fun g => match g with
    | .leaf T => .dt (awDTToRT T.toAWDT)
    | .or ins => .or ins
    | .and ins => .and ins,
   C.output⟩

/-- **AW85 Collapse → Raz–Tal Fourier `L₁` Bridge (`aw85_stage_collapse_fourier_l1_bound`):**
Every well-formed staged circuit `C` that has collapsed to `stageDepth = 0`, `maxLeafWidth = 0`,
and `maxTreeDepth ≤ D` (the terminal layer of Ajtai–Wigderson's iterated restriction) satisfies
both:
1. Exact Raz–Tal level-`k` Fourier `L₁` bound `fourierL1Level (boolToReal ∘ C.eval) k ≤ C(D, k)`,
2. Exact zero-error fooling by every `D`-wise uniform distribution `D_k`. -/
theorem aw85_stage_collapse_fourier_l1_bound {n D : Nat} (C : AWStageCirc n)
    (hWF : C.WellFormed) (hd0 : C.stageDepth = 0)
    (hTD : C.maxTreeDepth ≤ D) (hLW : C.maxLeafWidth = 0) :
    (∀ k : Nat, fourierL1Level (fun x => boolToReal (C.eval x)) k ≤ (D.choose k : ℝ)) ∧
    (∀ (DistK : NisanZuckermanExtractorCore.Dist (Fin n → Bool)),
      IsKWiseUniform D DistK →
      probEvent DistK C.eval = probEvent (unifDist (Fin n → Bool)) C.eval) := by
  obtain ⟨T, hTd, hTev⟩ := stageCirc_depth_zero_to_dt C hWF hd0 hTD hLW
  have hfun : C.eval = T.eval := funext fun x => (hTev x).symm
  have hfunRT : (fun x => boolToReal (C.eval x)) = fun x => boolToReal ((awDTToRT T).eval x) := by
    funext x; rw [eval_awDTToRT, hTev x]
  refine ⟨fun k => ?_, fun DistK hK => ?_⟩
  · rw [hfunRT]
    exact decisionTree_fourierL1Level_le D (awDTToRT T) (by rw [depth_awDTToRT]; exact hTd) k
  · rw [hfun]
    exact kWise_fools_shallow_dt hK T hTd

end RazTalFourierBridge

/-! ## Section 3: Bridge to `PNP.HardnessVsRandomnessNW` (Unconditional `AC⁰` vs. Conditional `B2`) -/

section HardnessVsRandomnessBridge

/-- **Unconditional Ajtai–Wigderson (1985) vs. Conditional Nisan–Wigderson (1994) Synthesis
(`aw85_vs_nw_unconditional_conditional_contrast`):**
Directly pairs:
1. Ajtai–Wigderson's **unconditional** `n^{1/m}`-seed PRG for `AC⁰` (`aw85_sublinear_seed_ac0_prg`)
   and zero-advice uniform subexponential `BPP-AC⁰` simulation (`aw85_uniform_subexp_ac0_derand`),
   requiring zero unproven hardness assumptions, with
2. Nisan–Wigderson's **conditional** hardness-to-randomness PRG for general `B2Circuit`s
   (`nw_average_case_hardness_implies_prg`) and general promise-`BPP` circuit derandomization
   (`prg_derandomizes_circuit_bpp`), trading `AC⁰` restriction unconditionalness for full
   `P/poly` generality under `IsAvgCaseHardB2`. -/
theorem aw85_vs_nw_unconditional_conditional_contrast :
    -- (1) Ajtai–Wigderson (1985) unconditional `n^{1/m}`-seed `AC⁰` PRG & `BPP-AC⁰` derandomization:
    ((∀ (d c m : Nat), 1 ≤ d → 1 ≤ c → 1 ≤ m →
      ∃ N₀ : Nat, ∀ n ≥ N₀,
        (aw85SeedLen d c m n) ^ m ≤ n ∧
        ∀ C : AWAC0 n, C.WellFormed → C.depth ≤ d → C.size ≤ n ^ c →
          |probEvent (aw85PRGDist d c m n) C.eval - probEvent (unifDist (Fin n → Bool)) C.eval| ≤
            1 / (n : ℚ) ^ c) ∧
     (∀ (d c m : Nat), 1 ≤ d → 1 ≤ c → 1 ≤ m →
      ∀ (r : Nat → Nat) (C : ∀ n, ProbAWAC0 n (r n)) (L : ∀ n, (Fin n → Bool) → Bool),
        IsBPPAC0Family d c r C L →
        ∃ N₀ : Nat, ∀ n ≥ N₀,
          let res := aw85DerandResources d c m n (r n) (C n).size
          (∀ x : Fin n → Bool, aw85DerandDecide d c m n (r n) (C n) x = L n x) ∧
          res.seedBits ^ m ≤ n ∧
          res.seedSamples = 2 ^ res.seedBits ∧
          res.totalGateSteps ≤ 2 ^ res.seedBits * n ^ c ∧
          res.registerBits = 2 * res.seedBits + 1)) ∧
    -- (2) Nisan–Wigderson (1994) conditional general-circuit PRG & promise-`BPP` derandomization:
    ((∀ {m d ℓ a s invEps : Nat}, 1 ≤ m →
      ∀ {S : Fin m → Finset (Fin d)}, IsNWDesign m d ℓ a S →
      ∀ {f : (Fin ℓ → Bool) → Bool},
        IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (invEps * m) f →
        FoolsB2Circuits d m (nwGen S f) s invEps) ∧
     (∀ {n d m s : Nat} {G : (Fin d → Bool) → (Fin m → Bool)},
      FoolsB2Circuits d m G s 6 →
      ∀ {C : B2Circuit}, C.size ≤ s →
      ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
        IsPromiseBPPCircuit n m C prom L →
        ∀ x : Fin n → Bool, prom x → derandBPP n d m G C x = L x)) :=
  ⟨⟨aw85_sublinear_seed_ac0_prg, aw85_uniform_subexp_ac0_derand⟩,
   ⟨fun {_ _ _ _ _ _} hm {_} hDes {_} hHard => nw_average_case_hardness_implies_prg hm hDes hHard,
    fun {_ _ _ _ _} hPRG {_} hCsz {_ _} hBPP => prg_derandomizes_circuit_bpp hPRG hCsz hBPP⟩⟩

end HardnessVsRandomnessBridge

/-! ## Section 4: Bridge to `PNP.NisanZuckermanExtractorCore` (Statistical vs. Computational Fooling) -/

section NisanZuckermanDistBridge

/-- Any distribution pushed forward from a finite seed space `α` into `β` has total-variation
distance at least `1 - |α| / |β|` from `unifDist β`. -/
theorem tvDist_mapDist_ge_one_sub_card_div {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty β] (f : α → β) (D : NisanZuckermanExtractorCore.Dist α) :
    1 - (Fintype.card α : ℚ) / (Fintype.card β : ℚ) ≤ tvDist (mapDist f D) (unifDist β) := by
  let img : Finset β := Finset.univ.image f
  let E : β → Bool := fun b => decide (b ∈ img)
  have hP : probEvent (mapDist f D) E = 1 := by
    rw [probEvent_mapDist]
    unfold probEvent
    have hall : ∀ a : α, E (f a) = true := fun a =>
      decide_eq_true (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    simp [hall, D.sum_one]
  have hQ : probEvent (unifDist β) E ≤ (Fintype.card α : ℚ) / (Fintype.card β : ℚ) := by
    unfold probEvent
    have hsum :
        (∑ b : β, if E b = true then (unifDist β).p b else 0) =
          (img.card : ℚ) * (Fintype.card β : ℚ)⁻¹ := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun b : β => E b = true) = img := by
        ext b; simp [E]
      rw [hfilt]
      simp [unifDist_apply, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, div_eq_mul_inv]
    have hcard_le : (img.card : ℚ) ≤ (Fintype.card α : ℚ) := by
      have h1 : img.card ≤ (Finset.univ : Finset α).card := Finset.card_image_le
      simpa using (Nat.cast_le (α := ℚ)).mpr h1
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have htv := abs_probEvent_sub_le_tvDist (mapDist f D) (unifDist β) E
  rw [hP] at htv
  have hge : 1 - (Fintype.card α : ℚ) / (Fintype.card β : ℚ) ≤ 1 - probEvent (unifDist β) E := by
    linarith
  exact le_trans hge (le_trans (le_abs_self _) htv)

/-- **Statistical Farness vs. Computational `AC⁰` Indistinguishability
(`aw85_statistically_far_yet_ac0_pseudorandom`):**
Bridging `PNP.NisanZuckermanExtractorCore`'s statistical `tvDist` calculus with Ajtai–Wigderson's
computational PRG: for every `d ≥ 1`, `c ≥ 1`, and `m ≥ 2`, for all sufficiently large `n`:
1. `aw85PRGDist d c m n` has total-variation distance **`≥ 1 / 2`** from `unifDist (Fin n → Bool)`
   (statistically far — bounded by no nontrivial statistical extractor guarantee!), YET
2. `aw85PRGDist d c m n` fools EVERY depth-`d`, size-`n^c` `AC⁰` circuit to additive error
   **`≤ 1 / n^c`** (computationally indistinguishable for `AC⁰`!). -/
theorem aw85_statistically_far_yet_ac0_pseudorandom (d c m : Nat) (hd : 1 ≤ d) (hc : 1 ≤ c)
    (hm : 2 ≤ m) :
    ∃ N₀ : Nat, ∀ n ≥ N₀,
      (1 / 2 : ℚ) ≤ tvDist (aw85PRGDist d c m n) (unifDist (Fin n → Bool)) ∧
      ∀ C : AWAC0 n, C.WellFormed → C.depth ≤ d → C.size ≤ n ^ c →
        |probEvent (aw85PRGDist d c m n) C.eval - probEvent (unifDist (Fin n → Bool)) C.eval| ≤
          1 / (n : ℚ) ^ c := by
  obtain ⟨N₁, hPRG⟩ := aw85_sublinear_seed_ac0_prg d c m hd hc (by omega)
  obtain ⟨N₂, hShort⟩ := aw85_sublinear_seed_strictly_shorter d c m hd hc hm
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hlt : aw85SeedLen d c m n < n := hShort n hn2
  have htv := tvDist_mapDist_ge_one_sub_card_div (aw85PRG d c m n)
    (unifDist (Fin (aw85SeedLen d c m n) → Bool))
  have hratio : ((Fintype.card (Fin (aw85SeedLen d c m n) → Bool) : ℚ) /
      (Fintype.card (Fin n → Bool) : ℚ)) ≤ 1 / 2 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hmul : 2 * 2 ^ aw85SeedLen d c m n ≤ 2 ^ n := by
      have h1 : 2 ^ (aw85SeedLen d c m n + 1) ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by omega) (by omega)
      simpa [pow_succ, Nat.mul_comm] using h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmulq : (2 : ℚ) * (2 : ℚ) ^ aw85SeedLen d c m n ≤ (2 : ℚ) ^ n := by exact_mod_cast hmul
    push_cast
    linarith
  have htv' : (1 / 2 : ℚ) ≤ tvDist (aw85PRGDist d c m n) (unifDist (Fin n → Bool)) := by
    change (1 / 2 : ℚ) ≤ tvDist (mapDist (aw85PRG d c m n)
      (unifDist (Fin (aw85SeedLen d c m n) → Bool))) (unifDist (Fin n → Bool))
    linarith
  exact ⟨htv', (hPRG n hn1).2⟩

end NisanZuckermanDistBridge

/-! ## Section 5: Grand Synthesis with `PNP.GrandBarrierSynthesis` and Historical Lineage -/

section GrandAtlasSynthesis

/-- **Grand Synthesis (`uniform_ac0_derand_ajtai_wigderson85_atlas`):**
Master atlas unifying all four Ajtai–Wigderson (1985) pillars with five live `PNP` modules:
1. Unconditional `n^{1/m}`-seed `AC⁰` PRG (`aw85_sublinear_seed_ac0_prg`), direct `AC0Circuit`
   fooling (`aw85_fools_pure_AC0Circuit`), and uniform zero-advice `BPP-AC⁰` derandomization in
   `DTIME(2^{O(n^{1/m})})` and `DSPACE(O(n^{1/m}))` register workspace
   (`aw85_uniform_subexp_ac0_derand`);
2. Concrete verified `k = 2, 3` finite-field and `GF(2^r)` witnesses (`9/25`, `12/49`, `3/4`)
   plus `(n - 1)`-wise `PARITY` sharpness (`aw85_kwise_fails_parity`) paired with
   `PARITY ∉ AC⁰` (`parity_not_in_AC0`);
3. Exact Raz–Tal Fourier `L₁` level bound `L_{1, k} ≤ C(D, k)` on collapsed AW85 stage circuits
   (`aw85_stage_collapse_fourier_l1_bound`);
4. Statistical farness (`TV ≥ 1/2`) vs. computational `AC⁰` indistinguishability
   (`aw85_statistically_far_yet_ac0_pseudorandom`), and unconditional `AC⁰` PRG vs. conditional
   Nisan–Wigderson `B2Circuit` hardness-to-randomness (`aw85_vs_nw_unconditional_conditional_contrast`);
5. Connection to the repository's global four-barrier and escape-route synthesis
   (`four_barrier_and_escape_route_synthesis`).

*Historical lineage note:* Adleman (1978) / Ajtai–Ben-Or (1984) give non-uniform `RAC⁰ = AC⁰` via
advice; Ajtai–Wigderson (1985) give the first uniform subexponential `n^ε`-seed `AC⁰` PRG and
uniform `BPP-AC⁰ ⊆ DTIME(2^{n^ε}) ∩ DSPACE(n^ε)` simulation via iterated `k`-wise restrictions
(formalized here); Nisan (1991) subsequently improved the seed length to `O(log^{2d+6} n)` using
the Nisan–Wigderson design applied to parity; Braverman (2010) later proved that `polylog(n)`-wise
independence alone already fools `AC⁰`. -/
theorem uniform_ac0_derand_ajtai_wigderson85_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unconditional AW85 `n^{1/m}`-seed `AC⁰` PRG & uniform `BPP-AC⁰` derandomization:
    ((∀ (d c m : Nat), 1 ≤ d → 1 ≤ c → 1 ≤ m →
        ∃ N₀ : Nat, ∀ n ≥ N₀,
          (aw85SeedLen d c m n) ^ m ≤ n ∧
          ∀ C : AWAC0 n, C.WellFormed → C.depth ≤ d → C.size ≤ n ^ c →
            |probEvent (aw85PRGDist d c m n) C.eval - probEvent (unifDist (Fin n → Bool)) C.eval| ≤
              1 / (n : ℚ) ^ c) ∧
      (∀ (d c m : Nat), 1 ≤ d → 1 ≤ c → 1 ≤ m →
        ∀ (r : Nat → Nat) (C : ∀ n, ProbAWAC0 n (r n)) (L : ∀ n, (Fin n → Bool) → Bool),
          IsBPPAC0Family d c r C L →
          ∃ N₀ : Nat, ∀ n ≥ N₀,
            let res := aw85DerandResources d c m n (r n) (C n).size
            (∀ x : Fin n → Bool, aw85DerandDecide d c m n (r n) (C n) x = L n x) ∧
            res.seedBits ^ m ≤ n ∧
            res.seedSamples = 2 ^ res.seedBits ∧
            res.totalGateSteps ≤ 2 ^ res.seedBits * n ^ c ∧
            res.registerBits = 2 * res.seedBits + 1)) ∧
    -- (2) Concrete finite-field / `GF(2^r)` witnesses:
    ((probEvent (polyKWiseGenDist 5 2 5)
        (fun x => aw85WitnessDT5.eval (fun i => decide (x i = 0))) = 9 / 25) ∧
      (probEvent (polyKWiseGenDist 7 3 7)
        (fun x => aw85WitnessDT7.eval (fun i => decide (x i = 0))) = 12 / 49) ∧
      (probEvent (polyKWiseBoolDist 4 2) aw85WitnessDT4.eval = 3 / 4)) ∧
    -- (3) `PARITY ∉ AC⁰`, `(n - 1)`-wise `PARITY` sharpness, & `AC0Circuit` fooling:
    ((∀ (d A k : Nat) (C : Nat → AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) ∧
      (∀ (n : Nat) (hn : 1 ≤ n),
        IsKWiseUniform (n - 1) (evenParityDist n hn) ∧
        |probEvent (evenParityDist n hn) parityVec -
          probEvent (unifDist (Fin n → Bool)) parityVec| = 1 / 2) ∧
      (∀ (d c m : Nat), 1 ≤ d → 1 ≤ c → 1 ≤ m →
        ∃ N₀ : Nat, ∀ n ≥ N₀,
          (aw85SeedLen d (c + 1) m n) ^ m ≤ n ∧
          ∀ C : AC0Circuit, C.WellFormed → IsPureAC0 C → C.varCount = n →
            C.depth ≤ d → C.gates.length ≤ n ^ c →
            |probEvent (aw85PRGDist d (c + 1) m n) (fun x => C.eval (List.ofFn x)) -
              probEvent (unifDist (Fin n → Bool)) (fun x => C.eval (List.ofFn x))| ≤
              1 / (n : ℚ) ^ c)) ∧
    -- (4) Raz–Tal Fourier `L₁` bound on collapsed AW85 stage circuits:
    (∀ {n D : Nat} (C : AWStageCirc n),
      C.WellFormed → C.stageDepth = 0 → C.maxTreeDepth ≤ D → C.maxLeafWidth = 0 →
      (∀ k : Nat, fourierL1Level (fun x => boolToReal (C.eval x)) k ≤ (D.choose k : ℝ)) ∧
      (∀ (DistK : NisanZuckermanExtractorCore.Dist (Fin n → Bool)),
        IsKWiseUniform D DistK →
        probEvent DistK C.eval = probEvent (unifDist (Fin n → Bool)) C.eval)) ∧
    -- (5) Statistical farness (`TV ≥ 1/2`) vs. computational `AC⁰` indistinguishability:
    (∀ (d c m : Nat), 1 ≤ d → 1 ≤ c → 2 ≤ m →
      ∃ N₀ : Nat, ∀ n ≥ N₀,
        (1 / 2 : ℚ) ≤ tvDist (aw85PRGDist d c m n) (unifDist (Fin n → Bool)) ∧
        ∀ C : AWAC0 n, C.WellFormed → C.depth ≤ d → C.size ≤ n ^ c →
          |probEvent (aw85PRGDist d c m n) C.eval - probEvent (unifDist (Fin n → Bool)) C.eval| ≤
            1 / (n : ℚ) ^ c) ∧
    -- (6) Conditional Nisan–Wigderson general-circuit PRG & promise-`BPP` contrast:
    ((∀ {m d ℓ a s invEps : Nat}, 1 ≤ m →
        ∀ {S : Fin m → Finset (Fin d)}, IsNWDesign m d ℓ a S →
        ∀ {f : (Fin ℓ → Bool) → Bool},
          IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (invEps * m) f →
          FoolsB2Circuits d m (nwGen S f) s invEps) ∧
      (∀ {n d m s : Nat} {G : (Fin d → Bool) → (Fin m → Bool)},
        FoolsB2Circuits d m G s 6 →
        ∀ {C : B2Circuit}, C.size ≤ s →
        ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
          IsPromiseBPPCircuit n m C prom L →
          ∀ x : Fin n → Bool, prom x → derandBPP n d m G C x = L x)) ∧
    -- (7) Four-barrier & escape-route complexity landscape (`GrandBarrierSynthesis`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (¬PNP.OracleCounterexample.RelativizedQ1 ∧
        ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧
        ¬PNP.OracleCounterexample.RelativizedQ4)) := by
  have hbar := four_barrier_and_escape_route_synthesis
  refine ⟨⟨aw85_sublinear_seed_ac0_prg, aw85_uniform_subexp_ac0_derand⟩,
    ⟨witness_k2_zmod5_exact_zero_error.2, witness_k3_zmod7_exact_zero_error.2,
     witness_k2_bool_gf2_exact.2⟩,
    aw85_parity_equivalence_and_lower_bound_contrast,
    fun C hWF hd0 hTD hLW => aw85_stage_collapse_fourier_l1_bound C hWF hd0 hTD hLW,
    aw85_statistically_far_yet_ac0_pseudorandom,
    aw85_vs_nw_unconditional_conditional_contrast.2,
    ⟨hbar.2.1.1, ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩⟩

end GrandAtlasSynthesis

end PNP.UniformAC0DerandAjtaiWigderson85Atlas
