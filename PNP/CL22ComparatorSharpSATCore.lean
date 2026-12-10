/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GR20ComparatorCircuitLowerBoundsCore
import PNP.GR20NechiporukLowerBoundsAndModelsCore
import PNP.ComparatorCircuitValueRobustnessCore

/-!
# Deterministic `#SAT` & Permutation-Tracked Useful-Gate Simplification for Comparator Circuits (`CL '22`)

This module formalizes Section 5 (`Lemma 13`, `Theorem 14`, and `Theorem 2`) of Bruno P. Cavalar
and Zhenjian Lu, *Algorithms and Lower Bounds for Comparator Circuits from Shrinkage* (*ITCS 2022*,
LIPIcs Vol. 215, pp. 34:1–34:21, `https://doi.org/10.4230/LIPIcs.ITCS.2022.34`; ECCC `TR21-155`,
`https://eccc.weizmann.ac.il/report/2021/155/`; *Algorithmica* 2023,
`https://doi.org/10.1007/s00453-022-01091-y`), building directly on
`PNP.GR20ComparatorCircuitLowerBoundsCore`, `PNP.GR20NechiporukLowerBoundsAndModelsCore`, and
`PNP.ComparatorCircuitValueRobustnessCore`:

1. **Counterexample `[CL22-E1]` & Linear-Time Constant-Wire Elimination (`Section 1`):**
   - Exhibits and kernel-checks the `n = 1, ℓ = 2` counterexample (`cl22E1Circuit`) demonstrating
     that omitting output-wire redirection on TYPE-2 useless-gate removal corrupts `#SAT` from `0`
     to `1` (`cl22_e1_counterexample_witness`).
   - Implements single-pass constant-wire elimination `elimConstRun` (`O(C.gateCount)` steps) that
     tracks live-vs-constant wire states (`Fin ℓ → Sum Bool (Fin wLive)`) and emits an equivalent
     purely live `wLive`-wire gate list (or a terminal constant Boolean), preserving exact semantics.
2. **Permutation-Tracked Useful-Gate Simplification Tree (`Section 2`, `Lemma 13`, `[CL22-E1]`):**
   - Defines the computable bounded-depth tree `CompSimpTree w` of height `≤ w * (w - 1) / 2`
     (guaranteed by `GR20ComparatorCircuitLowerBoundsCore.theorem2_useful_gates_le_choose` and
     `useful_gate_decreases_ordUseful`) with total node count
     `≤ (w * (w - 1) + 1) ^ (w * (w - 1) / 2)`.
   - Implements single-pass permutation-tracked tree querying (`querySimpTree`, tracking
     `π : Equiv.Perm (Fin w)` and redirecting `outWire ↦ π o`) that returns BOTH the exact `#SAT`
     count and an equivalent all-useful circuit with `≤ w * (w - 1) / 2` gates in `C.gateCount + 1`
     table lookups (`cl22_lemma13_simpTree_sound`).
3. **Exact-`k` Disjoint Block Selection (`[CL22-E4]`) & Deterministic `#SAT` (`Section 3`,
   `Theorem 14` & `Theorem 2`):**
   - Formalizes the `[CL22-E4]` counterexample at `n = 49, k = 10` (`cl22_e4_partition_overflow_49_10`),
     showing that partitioning all `49` variables into `⌊49/10⌋ = 4` blocks forces some block of
     size `≥ 13 > k + 1`, violating both `|S_i| ≤ k` and `|S_i| ∈ {k, k + 1}`.
   - Selects `m = ⌊n / k⌋` exact-`k` pairwise-disjoint blocks `sharpSatBlock n k i` (leaving
     `n % k` remainder bits outside all blocks to be branched on at the leaves) and implements the
     pure functional `#SAT` counter `countSatCompCircuit` with explicit operation count
     `countSatCompCircuitOps`.
   - Proves exact semantic correctness (`countSatCompCircuit_eq_satCount`), **Theorem 14**
     (`cl22_theorem14_sharpSAT_wires`: `2 ^ (n - k) * poly(s, n)` operations for
     `ℓ ≤ n^(3/2) / (8 · k · √(clog 2 n))` and `k ≤ n / 4`), and **Theorem 2**
     (`cl22_theorem2_sharpSAT_gates`: same bound for `s`-gate circuits via computable backward-cone
     pruning).
-/

set_option autoImplicit false

namespace PNP.CL22ComparatorSharpSATCore

open scoped BigOperators
open Finset
open PNP.GR20ComparatorCircuitLowerBoundsCore
open PNP.GR20NechiporukLowerBoundsAndModelsCore
open PNP.ComparatorCircuitValueRobustnessCore (CompCircuit)

/-! ## Section 1: Counterexample `[CL22-E1]` & Single-Pass Constant-Wire Elimination -/

/-- Exact `#SAT` count of an `n`-variable, `w`-wire sequential comparator circuit `C`. -/
def satCount {n w : Nat} (C : SeqCompCircuit n w) : Nat :=
  (Finset.univ.filter fun x : Fin n → Bool => C.eval x = true).card

/-- Exact `#SAT` count of any Boolean function `f : (Fin n → Bool) → Bool`. -/
def fnSatCount {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  (Finset.univ.filter fun x : Fin n → Bool => f x = true).card

/-- Two semantically equivalent circuits have identical `#SAT` counts. -/
theorem satCount_eq_of_eval_eq {n w₁ w₂ : Nat}
    {C₁ : SeqCompCircuit n w₁} {C₂ : SeqCompCircuit n w₂}
    (h : ∀ x : Fin n → Bool, C₁.eval x = C₂.eval x) :
    satCount C₁ = satCount C₂ := by
  dsimp only [satCount]
  congr 1; ext x; simp [h x]

/-- `[CL22-E1]` minimal counterexample (`n = 1, ℓ = 2`): wires `[x₀, false]`, single TYPE-2 useless
gate `(0, 1)`, designated output wire `0`. Computes constant `false` (`#SAT = 0`). -/
def cl22E1Circuit : SeqCompCircuit 1 2 where
  inits
    | ⟨0, _⟩ => .pos ⟨0, by decide⟩
    | ⟨1, _⟩ => .const false
  gates := [⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩]
  outWire := ⟨0, by decide⟩

/-- Result of removing TYPE-2 useless gate `(0, 1)` from `cl22E1Circuit` WITHOUT redirecting
`outWire := 0 ↦ Equiv.swap 0 1 0 = 1`: computes `x₀` (`#SAT = 1 ≠ 0`). -/
def cl22E1Broken : SeqCompCircuit 1 2 where
  inits := cl22E1Circuit.inits
  gates := []
  outWire := ⟨0, by decide⟩

/-- Repaired result of removing TYPE-2 useless gate `(0, 1)` with `Equiv.swap 0 1` output-wire
redirection (`outWire := 1`): computes constant `false` (`#SAT = 0`). -/
def cl22E1Repaired : SeqCompCircuit 1 2 where
  inits := cl22E1Circuit.inits
  gates := []
  outWire := Equiv.swap (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩ cl22E1Circuit.outWire

/-- Kernel-checked witness for `[CL22-E1]`: omitting output-wire redirection on `cl22E1Circuit`
corrupts `#SAT` from `0` to `1`, whereas permutation-tracked redirection preserves `#SAT = 0` and
exact pointwise evaluation. -/
theorem cl22_e1_counterexample_witness :
    satCount cl22E1Circuit = 0 ∧
    satCount cl22E1Broken = 1 ∧
    satCount cl22E1Repaired = 0 ∧
    (∀ x : Fin 1 → Bool, cl22E1Repaired.eval x = cl22E1Circuit.eval x) ∧
    (∃ x : Fin 1 → Bool, cl22E1Broken.eval x ≠ cl22E1Circuit.eval x) := by
  decide

/-- Injectivity of a constant/live wire map `mp : Fin ℓ → Sum Bool (Fin wLive)` on its live
(`.inr`) coordinates: no two distinct original wires alias the same live wire index. -/
def LiveInj {ℓ wLive : Nat} (mp : Fin ℓ → Sum Bool (Fin wLive)) : Prop :=
  ∀ i j : Fin ℓ, ∀ r : Fin wLive, mp i = .inr r → mp j = .inr r → i = j

/-- Reconstructs the `ℓ`-wire Boolean vector from wire-status map `mp` and live vector `u`. -/
def decodeWireState {ℓ wLive : Nat} (mp : Fin ℓ → Sum Bool (Fin wLive))
    (u : Fin wLive → Bool) : Fin ℓ → Bool :=
  fun i =>
    match mp i with
    | .inl b => b
    | .inr r => u r

/-- Single step of constant-wire elimination: advances `mp` through comparator gate `g` and
prepends an emitted live comparator gate to `revAcc` iff both endpoints of `g` are live. -/
def elimConstStep {ℓ wLive : Nat}
    (st : (Fin ℓ → Sum Bool (Fin wLive)) × List (CompGate wLive))
    (g : CompGate ℓ) :
    (Fin ℓ → Sum Bool (Fin wLive)) × List (CompGate wLive) :=
  let mp := st.1
  let revAcc := st.2
  let a := g.andWire
  let b := g.orWire
  if a = b then st
  else
    match mp a, mp b with
    | .inl c₁, .inl c₂ =>
      (fun i => if i = a then .inl (c₁ && c₂) else if i = b then .inl (c₁ || c₂) else mp i,
        revAcc)
    | .inl false, .inr _ => st
    | .inl true, .inr r =>
      (fun i => if i = a then .inr r else if i = b then .inl true else mp i, revAcc)
    | .inr _, .inl true => st
    | .inr r, .inl false =>
      (fun i => if i = a then .inl false else if i = b then .inr r else mp i, revAcc)
    | .inr r₁, .inr r₂ => (mp, ⟨r₁, r₂⟩ :: revAcc)

/-- Single-step invariant of `elimConstStep`: preserves `LiveInj`, increases emitted gate count by
at most `1`, and matches `g.apply` exactly under `decodeWireState`. -/
theorem elimConstStep_sound {ℓ wLive : Nat}
    (mp : Fin ℓ → Sum Bool (Fin wLive)) (revAcc : List (CompGate wLive)) (g : CompGate ℓ)
    (hinj : LiveInj mp) :
    let st' := elimConstStep (mp, revAcc) g
    LiveInj st'.1 ∧
    st'.2.length ≤ revAcc.length + 1 ∧
    ∀ u : Fin wLive → Bool,
      g.apply (decodeWireState mp (CompGate.evalList revAcc.reverse u)) =
      decodeWireState st'.1 (CompGate.evalList st'.2.reverse u) := by
  dsimp only [elimConstStep]
  by_cases hab : g.andWire = g.orWire
  · rw [ite_eq_left hab]
    refine ⟨hinj, Nat.le_succ _, fun u => ?_⟩
    exact g.apply_diag hab _
  · rw [ite_eq_right hab]
    cases hma : mp g.andWire with
    | inl c₁ =>
      cases hmb : mp g.orWire with
      | inl c₂ =>
        refine ⟨?_, Nat.le_succ _, fun u => ?_⟩
        · intro i j r hi hj
          dsimp only at hi hj
          by_cases hia : i = g.andWire
          · rw [ite_eq_left hia] at hi; cases hi
          · by_cases hib : i = g.orWire
            · rw [ite_eq_right hia, ite_eq_left hib] at hi; cases hi
            · rw [ite_eq_right hia, ite_eq_right hib] at hi
              by_cases hja : j = g.andWire
              · rw [ite_eq_left hja] at hj; cases hj
              · by_cases hjb : j = g.orWire
                · rw [ite_eq_right hja, ite_eq_left hjb] at hj; cases hj
                · rw [ite_eq_right hja, ite_eq_right hjb] at hj
                  exact hinj i j r hi hj
        · funext i
          dsimp only [CompGate.apply, decodeWireState]
          by_cases hia : i = g.andWire
          · subst hia; simp [hma, hmb]
          · by_cases hib : i = g.orWire
            · subst hib; simp [hia, hma, hmb]
            · simp [hia, hib]
      | inr r =>
        cases c₁
        · refine ⟨hinj, Nat.le_succ _, fun u => ?_⟩
          funext i
          dsimp only [CompGate.apply, decodeWireState]
          by_cases hia : i = g.andWire
          · subst hia; simp [hma, hmb]
          · by_cases hib : i = g.orWire
            · subst hib; simp [hia, hma, hmb]
            · simp [hia, hib]
        · refine ⟨?_, Nat.le_succ _, fun u => ?_⟩
          · intro i j r' hi hj
            dsimp only at hi hj
            by_cases hia : i = g.andWire
            · subst hia
              simp only [↓reduceIte, Sum.inr.injEq] at hi
              subst hi
              by_cases hja : j = g.andWire
              · exact hja.symm
              · by_cases hjb : j = g.orWire
                · rw [ite_eq_right hja, ite_eq_left hjb] at hj; cases hj
                · rw [ite_eq_right hja, ite_eq_right hjb] at hj
                  exact absurd (hinj j g.orWire r hj hmb) hjb
            · by_cases hib : i = g.orWire
              · rw [ite_eq_right hia, ite_eq_left hib] at hi; cases hi
              · rw [ite_eq_right hia, ite_eq_right hib] at hi
                by_cases hja : j = g.andWire
                · subst hja
                  simp only [↓reduceIte, Sum.inr.injEq] at hj
                  subst hj
                  exact absurd (hinj i g.orWire r hi hmb) hib
                · by_cases hjb : j = g.orWire
                  · rw [ite_eq_right hja, ite_eq_left hjb] at hj; cases hj
                  · rw [ite_eq_right hja, ite_eq_right hjb] at hj
                    exact hinj i j r' hi hj
          · funext i
            dsimp only [CompGate.apply, decodeWireState]
            by_cases hia : i = g.andWire
            · subst hia; simp [hma, hmb]
            · by_cases hib : i = g.orWire
              · subst hib; simp [hia, hma, hmb]
              · simp [hia, hib]
    | inr r₁ =>
      cases hmb : mp g.orWire with
      | inl c₂ =>
        cases c₂
        · refine ⟨?_, Nat.le_succ _, fun u => ?_⟩
          · intro i j r' hi hj
            dsimp only at hi hj
            by_cases hia : i = g.andWire
            · rw [ite_eq_left hia] at hi; cases hi
            · by_cases hib : i = g.orWire
              · subst hib
                rw [ite_eq_right hia, ite_eq_left rfl] at hi
                injection hi with hr
                subst hr
                by_cases hja : j = g.andWire
                · rw [ite_eq_left hja] at hj; cases hj
                · by_cases hjb : j = g.orWire
                  · exact hjb.symm
                  · rw [ite_eq_right hja, ite_eq_right hjb] at hj
                    exact absurd (hinj j g.andWire r₁ hj hma) hja
              · rw [ite_eq_right hia, ite_eq_right hib] at hi
                by_cases hja : j = g.andWire
                · rw [ite_eq_left hja] at hj; cases hj
                · by_cases hjb : j = g.orWire
                  · subst hjb
                    rw [ite_eq_right hja, ite_eq_left rfl] at hj
                    injection hj with hr
                    subst hr
                    exact absurd (hinj i g.andWire r₁ hi hma) hia
                  · rw [ite_eq_right hja, ite_eq_right hjb] at hj
                    exact hinj i j r' hi hj
          · funext i
            dsimp only [CompGate.apply, decodeWireState]
            by_cases hia : i = g.andWire
            · subst hia; simp [hma, hmb]
            · by_cases hib : i = g.orWire
              · subst hib; simp [hia, hma, hmb]
              · simp [hia, hib]
        · refine ⟨hinj, Nat.le_succ _, fun u => ?_⟩
          funext i
          dsimp only [CompGate.apply, decodeWireState]
          by_cases hia : i = g.andWire
          · subst hia; simp [hma, hmb]
          · by_cases hib : i = g.orWire
            · subst hib; simp [hia, hma, hmb]
            · simp [hia, hib]
      | inr r₂ =>
        refine ⟨hinj, le_rfl, fun u => ?_⟩
        funext i
        simp only [List.reverse_cons, CompGate.evalList_append, CompGate.evalList_cons,
          CompGate.evalList_nil]
        set v := CompGate.evalList revAcc.reverse u
        have hrne : r₁ ≠ r₂ := fun hr => hab (hinj g.andWire g.orWire r₁ hma (hr ▸ hmb))
        dsimp only [CompGate.apply, decodeWireState]
        by_cases hia : i = g.andWire
        · subst hia; simp [hma, hmb]
        · by_cases hib : i = g.orWire
          · subst hib; simp [hia, hma, hmb, hrne.symm]
          · simp only [hia, hib, ↓reduceIte]
            cases hmi : mp i with
            | inl c => rfl
            | inr r =>
              have hne1 : r ≠ r₁ := fun hr => hia (hinj i g.andWire r hmi (hr ▸ hma))
              have hne2 : r ≠ r₂ := fun hr => hib (hinj i g.orWire r hmi (hr ▸ hmb))
              simp [hne1, hne2]

/-- Runs single-pass constant-wire elimination across a full gate list `gs`, returning the final
wire-status map and the forward-ordered list of emitted live gates. -/
def elimConstRun {ℓ wLive : Nat}
    (initMap : Fin ℓ → Sum Bool (Fin wLive)) (gs : List (CompGate ℓ)) :
    (Fin ℓ → Sum Bool (Fin wLive)) × List (CompGate wLive) :=
  let res := gs.foldl elimConstStep (initMap, [])
  (res.1, res.2.reverse)

/-- Soundness and gate-count bound of `elimConstRun`: for any `LiveInj` initial map `initMap`,
running `gs` on `decodeWireState initMap u` yields `decodeWireState res.1 (evalList res.2 u)`,
with `res.2.length ≤ gs.length`. -/
theorem elimConstRun_sound {ℓ wLive : Nat}
    (initMap : Fin ℓ → Sum Bool (Fin wLive)) (gs : List (CompGate ℓ))
    (hinj : LiveInj initMap) :
    let res := elimConstRun initMap gs
    LiveInj res.1 ∧
    res.2.length ≤ gs.length ∧
    ∀ u : Fin wLive → Bool,
      CompGate.evalList gs (decodeWireState initMap u) =
      decodeWireState res.1 (CompGate.evalList res.2 u) := by
  have hgen : ∀ (rem : List (CompGate ℓ))
      (mp : Fin ℓ → Sum Bool (Fin wLive)) (revAcc : List (CompGate wLive)),
      LiveInj mp →
      let out := rem.foldl elimConstStep (mp, revAcc)
      LiveInj out.1 ∧
      out.2.length ≤ revAcc.length + rem.length ∧
      ∀ u : Fin wLive → Bool,
        CompGate.evalList rem (decodeWireState mp (CompGate.evalList revAcc.reverse u)) =
        decodeWireState out.1 (CompGate.evalList out.2.reverse u) := by
    intro rem
    induction rem with
    | nil =>
      intro mp revAcc h
      exact ⟨h, le_rfl, fun _ => rfl⟩
    | cons g rest ih =>
      intro mp revAcc h
      have h1 := elimConstStep_sound mp revAcc g h
      have h2 := ih (elimConstStep (mp, revAcc) g).1 (elimConstStep (mp, revAcc) g).2 h1.1
      refine ⟨h2.1, ?_, fun u => ?_⟩
      · have hlen1 := h1.2.1
        have hlen2 := h2.2.1
        simp only [List.foldl_cons, List.length_cons, Prod.mk.eta] at hlen2 ⊢
        omega
      · simp only [List.foldl_cons, CompGate.evalList_cons]
        rw [h1.2.2 u]
        exact h2.2.2 u
  have h0 := hgen gs initMap [] hinj
  refine ⟨h0.1, ?_, fun u => ?_⟩
  · dsimp only [elimConstRun]
    rw [List.length_reverse]
    simpa using h0.2.1
  · exact h0.2.2 u

/-! ## Section 2: Permutation-Tracked Useful-Gate Simplification Tree (`Lemma 13`, `[CL22-E1]`) -/

/-- Directed outgoing edge from a node in `CompSimpTree w` for a candidate comparator gate `(a, b)`:
either a TYPE-1 useless leaf (no-op), a TYPE-2 useless leaf (pure swap), or a recursive useful
child node. -/
inductive GateEdge (α : Type) : Type where
  -- Gate is TYPE-1 useless (`(true, false)` never occurs): gate acts as the identity.
  | uselessType1 : GateEdge α
  -- Gate is TYPE-2 useless (`(false, true)` never occurs): gate swaps its two input wires.
  | uselessType2 : GateEdge α
  -- Gate is useful (`(true, false)` and `(false, true)` both occur): descend to child state.
  | useful (child : α) : GateEdge α

/-- Preprocessed simplification and `#SAT` decision tree (`CL '22` `Lemma 13`) of height `d` for
a fixed `w`-wire labeling on `k` variables, defined directly by recursion on height `d`:
- height `0`: `#SAT` counts plus a Boolean swap flag (`true` = TYPE-2, `false` = TYPE-1);
- height `d + 1`: `#SAT` counts plus outgoing `GateEdge`s into height-`d` child trees. -/
def CompSimpTree (w : Nat) : Nat → Type
  | 0 => (Fin w → Nat) × (Fin w → Fin w → Bool)
  | d + 1 => (Fin w → Nat) × (Fin w → Fin w → GateEdge (CompSimpTree w d))

/-- Projects the precomputed `#SAT` table from a `CompSimpTree w d` node. -/
def CompSimpTree.satCount {w : Nat} : ∀ {d : Nat}, CompSimpTree w d → Fin w → Nat
  | 0, T => T.1
  | _ + 1, T => T.1

/-- Computably tests whether pair `(a, b)` takes value `(b₁, b₂)` on some input `x : Fin k → Bool`. -/
def pairWitnessExists {k w : Nat} (v : (Fin k → Bool) → (Fin w → Bool))
    (a b : Fin w) (b₁ b₂ : Bool) : Bool :=
  decide (∃ x : Fin k → Bool, v x a = b₁ ∧ v x b = b₂)

/-- Exact logical equivalence of `pairWitnessExists`. -/
theorem pairWitnessExists_eq_true {k w : Nat} (v : (Fin k → Bool) → (Fin w → Bool))
    (a b : Fin w) (b₁ b₂ : Bool) :
    pairWitnessExists v a b b₁ b₂ = true ↔ ∃ x : Fin k → Bool, v x a = b₁ ∧ v x b = b₂ := by
  simp [pairWitnessExists]

/-- Computably builds the simplification tree `CompSimpTree w fuel` of height `fuel` starting
from wire-state family `v : (Fin k → Bool) → (Fin w → Bool)`. -/
def buildSimpTreeAux {k w : Nat} :
    (fuel : Nat) → ((Fin k → Bool) → (Fin w → Bool)) → CompSimpTree w fuel
  | 0, v =>
    (fun o => (Finset.univ.filter fun x : Fin k → Bool => v x o = true).card,
     fun a b => pairWitnessExists v a b true false)
  | fuel + 1, v =>
    (fun o => (Finset.univ.filter fun x : Fin k → Bool => v x o = true).card,
     fun a b =>
        if pairWitnessExists v a b true false then
          if pairWitnessExists v a b false true then
            .useful (buildSimpTreeAux fuel (fun x => (CompGate.mk a b).apply (v x)))
          else .uselessType2
        else .uselessType1)

/-- Preprocessed simplification and `#SAT` tree `DS` for fixed wire labeling
`I : Fin w → WireLabel k` (`CL '22` `Lemma 13`), with depth budget `w * (w - 1) / 2`. -/
def buildSimpTree {k w : Nat} (I : Fin w → WireLabel k) : CompSimpTree w (w * (w - 1) / 2) :=
  buildSimpTreeAux (w * (w - 1) / 2) (fun x i => (I i).eval x)

/-- Total number of tree nodes in `CompSimpTree w d` (`1` at leaves, `1 + ∑ useful` at nodes). -/
def CompSimpTree.nodeCount {w : Nat} : ∀ {d : Nat}, CompSimpTree w d → Nat
  | 0, _ => 1
  | _ + 1, T =>
    1 + ∑ a : Fin w, ∑ b : Fin w,
      match T.2 a b with
      | .useful child => child.nodeCount
      | _ => 0

/-- Operation count charged to construct `CompSimpTree w` on `k` variables: each tree node
evaluates all `2^k` inputs across `w` wires and classifies all `w^2` candidate pairs. -/
def buildSimpTreeOps {k w : Nat} (I : Fin w → WireLabel k) : Nat :=
  (buildSimpTree I).nodeCount * (2 ^ k * (w * w + w))

/-- Node-count bound by depth: every tree built with budget `fuel` has at most
`(w * (w - 1) + 1) ^ fuel` nodes because every useful child satisfies `a ≠ b`. -/
theorem buildSimpTreeAux_nodeCount_le {k w : Nat} :
    ∀ (fuel : Nat) (v : (Fin k → Bool) → (Fin w → Bool)),
      (buildSimpTreeAux fuel v).nodeCount ≤ (w * (w - 1) + 1) ^ fuel
  | 0, _ => le_rfl
  | fuel + 1, v => by
    let B := (w * (w - 1) + 1) ^ fuel
    let br : Fin w → Fin w → GateEdge (CompSimpTree w fuel) :=
      fun a b =>
        if pairWitnessExists v a b true false then
          if pairWitnessExists v a b false true then
            .useful (buildSimpTreeAux fuel (fun x => (CompGate.mk a b).apply (v x)))
          else .uselessType2
        else .uselessType1
    have hterm : ∀ a b : Fin w,
        (match br a b with | .useful child => child.nodeCount | _ => 0) ≤
        if a ≠ b then B else 0 := by
      intro a b
      dsimp only [br]
      by_cases h10 : pairWitnessExists v a b true false = true
      · rw [ite_eq_left h10]
        by_cases h01 : pairWitnessExists v a b false true = true
        · rw [ite_eq_left h01]
          have hne : a ≠ b := by
            rintro rfl
            rcases (pairWitnessExists_eq_true v a a true false).mp h10 with ⟨x, h1, h2⟩
            rw [h1] at h2; exact Bool.noConfusion h2
          rw [ite_eq_left hne]
          exact buildSimpTreeAux_nodeCount_le fuel _
        · rw [ite_eq_right h01]; exact Nat.zero_le _
      · rw [ite_eq_right h10]; exact Nat.zero_le _
    have hsum_le : (∑ a : Fin w, ∑ b : Fin w,
        match br a b with | .useful child => child.nodeCount | _ => 0) ≤ w * (w - 1) * B := by
      have h1 : (∑ a : Fin w, ∑ b : Fin w,
          match br a b with | .useful child => child.nodeCount | _ => 0) ≤
          ∑ a : Fin w, ∑ b : Fin w, (if a ≠ b then B else 0) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
      have h2 : (∑ a : Fin w, ∑ b : Fin w, (if a ≠ b then B else 0)) = w * (w - 1) * B := by
        have hinner : ∀ a : Fin w, (∑ b : Fin w, (if a ≠ b then B else 0)) = (w - 1) * B := by
          intro a
          have hpart : (∑ b : Fin w, (if a ≠ b then B else 0)) =
              ∑ b ∈ (Finset.univ : Finset (Fin w)).erase a, B := by
            rw [← Finset.sum_filter]
            congr 1; ext b; simp [ne_comm]
          rw [hpart, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]
      exact h1.trans (le_of_eq h2)
    have hBpos : 1 ≤ B := Nat.one_le_pow _ _ (Nat.succ_pos _)
    change 1 + (∑ a : Fin w, ∑ b : Fin w,
        match br a b with | .useful child => child.nodeCount | _ => 0) ≤
        (w * (w - 1) + 1) ^ (fuel + 1)
    rw [Nat.pow_succ']
    calc 1 + (∑ a : Fin w, ∑ b : Fin w,
            match br a b with | .useful child => child.nodeCount | _ => 0)
        ≤ B + w * (w - 1) * B := Nat.add_le_add hBpos hsum_le
      _ = (w * (w - 1) + 1) * B := by ring

/-- Exact node-count and construction-cost upper bound for `buildSimpTree` (`Lemma 13`). -/
theorem buildSimpTree_bound {k w : Nat} (I : Fin w → WireLabel k) :
    (buildSimpTree I).nodeCount ≤ (w * (w - 1) + 1) ^ (w * (w - 1) / 2) ∧
    buildSimpTreeOps I ≤ (w * (w - 1) + 1) ^ (w * (w - 1) / 2) * (2 ^ k * (w * w + w)) := by
  have hn := buildSimpTreeAux_nodeCount_le (w * (w - 1) / 2) (fun x i => (I i).eval x)
  exact ⟨hn, Nat.mul_le_mul_right _ hn⟩

/-- Single-pass permutation-tracked query on `CompSimpTree w d` (`[CL22-E1]`):
processes remaining gates `gs` under active wire permutation `π : Equiv.Perm (Fin w)` and
accumulates the reversed list `revUseful` of useful gates, returning
`(satCount, usefulGates, redirectedOutWire)` in `gs.length + 1` table lookups. -/
def querySimpTreeAux {w : Nat} :
    ∀ {d : Nat}, CompSimpTree w d → List (CompGate w) → Equiv.Perm (Fin w) → Fin w →
      List (CompGate w) → Nat × List (CompGate w) × Fin w
  | _, T, [], π, o, revUseful => (T.satCount (π o), revUseful.reverse, π o)
  | 0, T, g :: rest, π, o, revUseful =>
    let a' := π g.andWire
    let b' := π g.orWire
    if T.2 a' b' then
      querySimpTreeAux T rest (Equiv.swap a' b' * π) o revUseful
    else
      querySimpTreeAux T rest π o revUseful
  | _ + 1, T, g :: rest, π, o, revUseful =>
    let a' := π g.andWire
    let b' := π g.orWire
    match T.2 a' b' with
    | .uselessType1 => querySimpTreeAux T rest π o revUseful
    | .uselessType2 => querySimpTreeAux T rest (Equiv.swap a' b' * π) o revUseful
    | .useful child => querySimpTreeAux child rest π o (⟨a', b'⟩ :: revUseful)

/-- Top-level query against `CompSimpTree w d` for circuit `C`. -/
def querySimpTree {k w d : Nat} (T : CompSimpTree w d) (C : SeqCompCircuit k w) :
    Nat × List (CompGate w) × Fin w :=
  querySimpTreeAux T C.gates 1 C.outWire []

/-- Exact operation count of `querySimpTree T C`: `C.gateCount + 1` table lookups. -/
def querySimpTreeOps {k w : Nat} (C : SeqCompCircuit k w) : Nat :=
  C.gateCount + 1

/-- Reduction rule of `querySimpTreeAux` on a height-`0` leaf tree. -/
private theorem querySimpTreeAux_cons_zero {k w : Nat}
    (v : (Fin k → Bool) → (Fin w → Bool)) (g : CompGate w) (rest : List (CompGate w))
    (π : Equiv.Perm (Fin w)) (o : Fin w) (prefixGs : List (CompGate w)) :
    querySimpTreeAux (buildSimpTreeAux 0 v) (g :: rest) π o prefixGs =
      if pairWitnessExists v (π g.andWire) (π g.orWire) true false then
        querySimpTreeAux (buildSimpTreeAux 0 v) rest
          (Equiv.swap (π g.andWire) (π g.orWire) * π) o prefixGs
      else
        querySimpTreeAux (buildSimpTreeAux 0 v) rest π o prefixGs := rfl

/-- Reduction rule of `querySimpTreeAux` on a height-`fuel + 1` internal tree node. -/
private theorem querySimpTreeAux_cons_succ {k w : Nat} (fuel : Nat)
    (v : (Fin k → Bool) → (Fin w → Bool)) (g : CompGate w) (rest : List (CompGate w))
    (π : Equiv.Perm (Fin w)) (o : Fin w) (prefixGs : List (CompGate w)) :
    querySimpTreeAux (buildSimpTreeAux (fuel + 1) v) (g :: rest) π o prefixGs =
      if pairWitnessExists v (π g.andWire) (π g.orWire) true false then
        if pairWitnessExists v (π g.andWire) (π g.orWire) false true then
          querySimpTreeAux
            (buildSimpTreeAux fuel (fun x => (CompGate.mk (π g.andWire) (π g.orWire)).apply (v x)))
            rest π o (⟨π g.andWire, π g.orWire⟩ :: prefixGs)
        else
          querySimpTreeAux (buildSimpTreeAux (fuel + 1) v) rest
            (Equiv.swap (π g.andWire) (π g.orWire) * π) o prefixGs
      else
        querySimpTreeAux (buildSimpTreeAux (fuel + 1) v) rest π o prefixGs := by
  have hL : querySimpTreeAux (buildSimpTreeAux (fuel + 1) v) (g :: rest) π o prefixGs =
      match (buildSimpTreeAux (fuel + 1) v :
          (Fin w → Nat) × (Fin w → Fin w → GateEdge (CompSimpTree w fuel))).2
          (π g.andWire) (π g.orWire) with
      | .uselessType1 => querySimpTreeAux (buildSimpTreeAux (fuel + 1) v) rest π o prefixGs
      | .uselessType2 => querySimpTreeAux (buildSimpTreeAux (fuel + 1) v) rest
          (Equiv.swap (π g.andWire) (π g.orWire) * π) o prefixGs
      | .useful child => querySimpTreeAux child rest π o (⟨π g.andWire, π g.orWire⟩ :: prefixGs) := rfl
  have hbr : (buildSimpTreeAux (fuel + 1) v :
        (Fin w → Nat) × (Fin w → Fin w → GateEdge (CompSimpTree w fuel))).2
        (π g.andWire) (π g.orWire) =
      if pairWitnessExists v (π g.andWire) (π g.orWire) true false then
        if pairWitnessExists v (π g.andWire) (π g.orWire) false true then
          .useful (buildSimpTreeAux fuel (fun x => (CompGate.mk (π g.andWire) (π g.orWire)).apply (v x)))
        else .uselessType2
      else .uselessType1 := rfl
  rw [hL, hbr]
  by_cases h1 : pairWitnessExists v (π g.andWire) (π g.orWire) true false = true
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : pairWitnessExists v (π g.andWire) (π g.orWire) false true = true
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- Semantic soundness of `querySimpTreeAux` when `fuel` satisfies the `ordUsefulPairs` invariant
`(ordUsefulPairs v).card ≤ 2 * fuel`. -/
private theorem querySimpTreeAux_sound {k w : Nat} (I : Fin w → WireLabel k) :
    ∀ (gs : List (CompGate w)) (fuel : Nat) (prefixGs : List (CompGate w))
      (π : Equiv.Perm (Fin w)) (o : Fin w),
      let v : (Fin k → Bool) → (Fin w → Bool) :=
        fun x => CompGate.evalList prefixGs.reverse (fun i => (I i).eval x)
      (ordUsefulPairs v).card ≤ 2 * fuel →
      (∀ (t : Nat) (ht : t < prefixGs.reverse.length),
        IsUsefulPair (fun x => CompGate.evalList (prefixGs.reverse.take t) (fun i => (I i).eval x))
          (prefixGs.reverse[t]'ht).andWire (prefixGs.reverse[t]'ht).orWire) →
      let res := querySimpTreeAux (buildSimpTreeAux fuel v) gs π o prefixGs
      let C' : SeqCompCircuit k w := { inits := I, gates := res.2.1, outWire := res.2.2 }
      res.1 = satCount C' ∧
      C'.AllGatesUseful ∧
      C'.gateCount ≤ prefixGs.length + gs.length ∧
      ∀ x : Fin k → Bool, C'.eval x = CompGate.evalList gs (v x ∘ π) o := by
  intro gs
  induction gs with
  | nil =>
    intro fuel prefixGs π o v _ hall
    dsimp only [querySimpTreeAux]
    have hsat : (buildSimpTreeAux fuel v).satCount (π o) =
        satCount { inits := I, gates := prefixGs.reverse, outWire := π o } := by
      cases fuel <;> rfl
    refine ⟨hsat, ?_, ?_, fun x => rfl⟩
    · intro t ht
      exact hall t ht
    · simp [SeqCompCircuit.gateCount]
  | cons g rest ih =>
    intro fuel prefixGs π o v hfuel hall
    let a' := π g.andWire
    let b' := π g.orWire
    have hstep_perm : ∀ x : Fin k → Bool,
        CompGate.evalList (g :: rest) (v x ∘ π) o =
        CompGate.evalList rest ((CompGate.mk a' b').apply (v x) ∘ π) o := by
      intro x
      simp only [CompGate.evalList_cons]
      have hcp := CompGate.apply_comp_perm π g (v x)
      rw [hcp]
      rfl
    by_cases h10 : pairWitnessExists v a' b' true false = true
    · by_cases h01 : pairWitnessExists v a' b' false true = true
      · -- Both `(1, 0)` and `(0, 1)` occur: `(a', b')` is useful!
        have huse : IsUsefulPair v a' b' :=
          ⟨(pairWitnessExists_eq_true v a' b' true false).mp h10,
           (pairWitnessExists_eq_true v a' b' false true).mp h01⟩
        have hdec := useful_gate_decreases_ordUseful v ⟨a', b'⟩ huse
        have hfuel_pos : 1 ≤ fuel := by omega
        obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        have hv_eq : (fun x => CompGate.evalList ((CompGate.mk a' b' :: prefixGs).reverse)
            (fun i => (I i).eval x)) = fun x => (CompGate.mk a' b').apply (v x) := by
          funext x
          simp only [List.reverse_cons, CompGate.evalList_append, CompGate.evalList_cons,
            CompGate.evalList_nil, v]
        have hfuel' : (ordUsefulPairs (fun x =>
            CompGate.evalList ((CompGate.mk a' b' :: prefixGs).reverse)
              (fun i => (I i).eval x))).card ≤ 2 * fuel' := by
          rw [hv_eq]; omega
        let l' := (CompGate.mk a' b' :: prefixGs).reverse
        have hall' : ∀ (t : Nat) (ht : t < l'.length),
            IsUsefulPair
              (fun x => CompGate.evalList (l'.take t) (fun i => (I i).eval x))
              (l'[t]'ht).andWire (l'[t]'ht).orWire := by
          intro t ht
          have hl'_eq : l' = prefixGs.reverse ++ [CompGate.mk a' b'] := List.reverse_cons
          have ht' : t < prefixGs.reverse.length + 1 := by
            simpa only [hl'_eq, List.length_append, List.length_singleton] using ht
          by_cases htl : t < prefixGs.reverse.length
          · have htake : l'.take t = prefixGs.reverse.take t := by
              rw [hl'_eq]; exact List.take_append_of_le_length (le_of_lt htl)
            have hget : l'[t]'ht = prefixGs.reverse[t]'htl := by
              simp only [hl'_eq]; exact List.getElem_append_left htl
            rw [htake, hget]; exact hall t htl
          · have hteq : t = prefixGs.reverse.length := by omega
            subst hteq
            have htake : l'.take prefixGs.reverse.length = prefixGs.reverse := by
              simp [hl'_eq]
            have hget : l'[prefixGs.reverse.length]'ht = CompGate.mk a' b' := by
              simp [hl'_eq]
            rw [htake, hget]; exact huse
        have hih := ih fuel' (⟨a', b'⟩ :: prefixGs) π o hfuel' hall'
        have hq_eq : querySimpTreeAux (buildSimpTreeAux (fuel' + 1) v) (g :: rest) π o prefixGs =
            querySimpTreeAux (buildSimpTreeAux fuel' (fun x => (CompGate.mk a' b').apply (v x)))
              rest π o (⟨a', b'⟩ :: prefixGs) := by
          rw [querySimpTreeAux_cons_succ, ite_eq_left h10, ite_eq_left h01]
        dsimp only
        rw [hq_eq, ← hv_eq]
        refine ⟨hih.1, hih.2.1, ?_, fun x => ?_⟩
        · exact le_trans hih.2.2.1 (by simp only [List.length_cons]; omega)
        · rw [hstep_perm x]
          have hvx : (CompGate.mk a' b').apply (v x) =
              CompGate.evalList ((CompGate.mk a' b' :: prefixGs).reverse) (fun i => (I i).eval x) :=
            (congrFun hv_eq x).symm
          rw [hvx]
          exact hih.2.2.2 x
      · -- TYPE-2 useless: `(1, 0)` occurs, `(0, 1)` never occurs -> pure swap!
        have hswap : ∀ x : Fin k → Bool, (CompGate.mk a' b').apply (v x) = v x ∘ Equiv.swap a' b' := by
          intro x
          have hno01 : ¬ (v x a' = false ∧ v x b' = true) := fun hx =>
            h01 ((pairWitnessExists_eq_true v a' b' false true).mpr ⟨x, hx⟩)
          funext j
          dsimp only [CompGate.apply, Function.comp_apply]
          by_cases hja : j = a'
          · subst hja
            simp only [↓reduceIte, Equiv.swap_apply_left]
            cases ha : v x a' <;> cases hb : v x b'
            · rfl
            · exact absurd ⟨ha, hb⟩ hno01
            · rfl
            · rfl
          · by_cases hjb : j = b'
            · subst hjb
              simp only [hja, ↓reduceIte, Equiv.swap_apply_right]
              cases ha : v x a' <;> cases hb : v x b'
              · rfl
              · exact absurd ⟨ha, hb⟩ hno01
              · rfl
              · rfl
            · simp [hja, hjb, Equiv.swap_apply_of_ne_of_ne hja hjb]
        have hih := ih fuel prefixGs (Equiv.swap a' b' * π) o hfuel hall
        have hq_eq : querySimpTreeAux (buildSimpTreeAux fuel v) (g :: rest) π o prefixGs =
            querySimpTreeAux (buildSimpTreeAux fuel v) rest (Equiv.swap a' b' * π) o prefixGs := by
          cases fuel with
          | zero => rw [querySimpTreeAux_cons_zero, ite_eq_left h10]
          | succ fuel' => rw [querySimpTreeAux_cons_succ, ite_eq_left h10, ite_eq_right h01]
        dsimp only
        rw [hq_eq]
        refine ⟨hih.1, hih.2.1, ?_, fun x => ?_⟩
        · exact le_trans hih.2.2.1 (by simp only [List.length_cons]; omega)
        · rw [hstep_perm x, hswap x]
          exact hih.2.2.2 x
    · -- TYPE-1 useless: `(1, 0)` never occurs -> identity!
      have hnoop : ∀ x : Fin k → Bool, (CompGate.mk a' b').apply (v x) = v x := by
        intro x
        have hno10 : ¬ (v x a' = true ∧ v x b' = false) := fun hx =>
          h10 ((pairWitnessExists_eq_true v a' b' true false).mpr ⟨x, hx⟩)
        funext j
        dsimp only [CompGate.apply]
        by_cases hja : j = a'
        · subst hja
          simp only [↓reduceIte]
          cases ha : v x a' <;> cases hb : v x b'
          · rfl
          · rfl
          · exact absurd ⟨ha, hb⟩ hno10
          · rfl
        · by_cases hjb : j = b'
          · subst hjb
            simp only [hja, ↓reduceIte]
            cases ha : v x a' <;> cases hb : v x b'
            · rfl
            · rfl
            · exact absurd ⟨ha, hb⟩ hno10
            · rfl
          · simp [hja, hjb]
      have hih := ih fuel prefixGs π o hfuel hall
      have hq_eq : querySimpTreeAux (buildSimpTreeAux fuel v) (g :: rest) π o prefixGs =
          querySimpTreeAux (buildSimpTreeAux fuel v) rest π o prefixGs := by
        cases fuel with
        | zero => rw [querySimpTreeAux_cons_zero, ite_eq_right h10]
        | succ fuel' => rw [querySimpTreeAux_cons_succ, ite_eq_right h10]
      dsimp only
      rw [hq_eq]
      refine ⟨hih.1, hih.2.1, ?_, fun x => ?_⟩
      · exact le_trans hih.2.2.1 (by simp only [List.length_cons]; omega)
      · rw [hstep_perm x, hnoop x]
        exact hih.2.2.2 x

/-- **Lemma 13 (`CL '22`, incorporating `[CL22-E1]`):**
For any fixed `w`-wire labeling `I : Fin w → WireLabel k`, `buildSimpTree I` is constructed in at
most `(w * (w - 1) + 1) ^ (w * (w - 1) / 2) * (2 ^ k * (w * w + w))` operations, and for every
circuit `C : SeqCompCircuit k w` with `C.inits = I`, `querySimpTree (buildSimpTree I) C` executes
in `C.gateCount + 1` table lookups and outputs:
1. the exact `#SAT` count `satCount C`; and
2. an equivalent all-useful comparator circuit `C'` with `C'.inits = I` and
   `C'.gateCount ≤ w * (w - 1) / 2`. -/
theorem cl22_lemma13_simpTree_sound {k w : Nat} (I : Fin w → WireLabel k)
    (C : SeqCompCircuit k w) (hI : C.inits = I) :
    let T := buildSimpTree I
    let res := querySimpTree T C
    let C' : SeqCompCircuit k w := { inits := I, gates := res.2.1, outWire := res.2.2 }
    res.1 = satCount C ∧
    C'.AllGatesUseful ∧
    C'.gateCount ≤ w * (w - 1) / 2 ∧
    C'.gateCount ≤ C.gateCount ∧
    (∀ x : Fin k → Bool, C'.eval x = C.eval x) ∧
    buildSimpTreeOps I ≤ (w * (w - 1) + 1) ^ (w * (w - 1) / 2) * (2 ^ k * (w * w + w)) ∧
    querySimpTreeOps C = C.gateCount + 1 := by
  have heven : 2 * (w * (w - 1) / 2) = w * (w - 1) := by
    have hdvd : 2 ∣ w * (w - 1) := by
      rcases Nat.even_or_odd w with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · refine ⟨(2 * m + 1) * m, ?_⟩
        simp only [Nat.add_sub_cancel]; ring
    exact Nat.mul_div_cancel' hdvd
  have hfuel : (ordUsefulPairs (fun x : Fin k → Bool =>
      CompGate.evalList ([] : List (CompGate w)).reverse (fun i => (I i).eval x))).card ≤
      2 * (w * (w - 1) / 2) := by
    rw [heven]
    exact card_ordUsefulPairs_le _
  have hq := querySimpTreeAux_sound I C.gates (w * (w - 1) / 2) [] 1 C.outWire hfuel
    (fun t ht => by simp at ht)
  let C' : SeqCompCircuit k w := {
    inits := I
    gates := (querySimpTree (buildSimpTree I) C).2.1
    outWire := (querySimpTree (buildSimpTree I) C).2.2
  }
  have hev : ∀ x : Fin k → Bool, C'.eval x = C.eval x := by
    intro x
    have h1 := hq.2.2.2 x
    have hinit : (fun i => (I i).eval x) = C.initVec x := by
      funext i; dsimp only [SeqCompCircuit.initVec]; rw [hI]
    simpa [C', querySimpTree, buildSimpTree, hinit, SeqCompCircuit.eval, SeqCompCircuit.evalVec] using h1
  have hsat : (querySimpTree (buildSimpTree I) C).1 = satCount C :=
    hq.1.trans (satCount_eq_of_eval_eq hev)
  have hchoose : C'.gateCount ≤ w * (w - 1) / 2 :=
    (theorem2_useful_gates_le_choose C' hq.2.1).2
  have hgle : C'.gateCount ≤ C.gateCount := by
    simpa [C', querySimpTree, buildSimpTree, SeqCompCircuit.gateCount] using hq.2.2.1
  exact ⟨hsat, hq.2.1, hchoose, hgle, hev, (buildSimpTree_bound I).2, rfl⟩

/-- Kernel-checked `decide` sanity check of `querySimpTree` on `[CL22-E1]` (`cl22E1Circuit`) and
both `[GR20-E1]` circuits (`gr20E1Counterexample`, `gr20E1OutWireCounterexample`). -/
theorem cl22_lemma13_decide_witnesses :
    (querySimpTree (buildSimpTree cl22E1Circuit.inits) cl22E1Circuit).1 = 0 ∧
    (querySimpTree (buildSimpTree cl22E1Circuit.inits) cl22E1Circuit).2.1 = [] ∧
    (querySimpTree (buildSimpTree cl22E1Circuit.inits) cl22E1Circuit).2.2 = ⟨1, by decide⟩ ∧
    (querySimpTree (buildSimpTree gr20E1Counterexample.inits) gr20E1Counterexample).1 = 1 ∧
    (querySimpTree (buildSimpTree gr20E1OutWireCounterexample.inits)
      gr20E1OutWireCounterexample).1 = 1 := by
  decide

/-! ## Section 3: Exact-`k` Disjoint Blocks (`[CL22-E4]`) & Deterministic `#SAT` (`Thms 14 & 2`) -/

/-- Counterexample witnessing `[CL22-E4]` (`CL '22` `Theorem 14` L956 & L969):
at `n = 49, k = 10` (`4 * k ≤ n`), partitioning all `49` variables into `⌊49 / 10⌋ = 4` blocks
forces some block to have size `≥ 13 > k + 1`. -/
theorem cl22_e4_partition_overflow_49_10 (P : Fin 4 → Finset (Fin 49))
    (hcov : Finset.univ ⊆ Finset.univ.biUnion P) :
    ∃ i : Fin 4, 13 ≤ (P i).card := by
  by_contra hall
  push Not at hall
  have hsum : (∑ i : Fin 4, (P i).card) ≤ 48 := by
    calc ∑ i : Fin 4, (P i).card
        ≤ ∑ _i : Fin 4, 12 := Finset.sum_le_sum fun i _ => by have := hall i; omega
      _ = 48 := by decide
  have hcard : 49 ≤ ∑ i : Fin 4, (P i).card := by
    calc 49 = (Finset.univ : Finset (Fin 49)).card := by simp
      _ ≤ (Finset.univ.biUnion P).card := Finset.card_le_card hcov
      _ ≤ ∑ i : Fin 4, (P i).card := Finset.card_biUnion_le
  omega

/-- Contiguous exact-`k` variable block `S_i = {i * k + j | j < k}` inside `Fin n` for
`i : Fin (n / k)` (`[CL22-E4]`: leaves `n % k` remainder variables outside all `S_i`). -/
def sharpSatBlock (n k : Nat) (i : Fin (n / k)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => i.1 * k ≤ v.1 ∧ v.1 < (i.1 + 1) * k

/-- Injection `Fin k → Fin n` enumerating the `k` coordinates of `sharpSatBlock n k i`. -/
def blockCoord (n k : Nat) (i : Fin (n / k)) (j : Fin k) : Fin n :=
  ⟨i.1 * k + j.1, by
    have hmul : (i.1 + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k i.2
    have hdiv : (n / k) * k ≤ n := Nat.div_mul_le_self n k
    have hexp : (i.1 + 1) * k = i.1 * k + k := by ring
    omega⟩

/-- Explicit bijection `Fin (n - k) → Fin n` enumerating all `n - k` coordinates outside
`sharpSatBlock n k i` (including the `n % k` remainder variables). -/
def outsideCoord (n k : Nat) (i : Fin (n / k)) (t : Fin (n - k)) : Fin n :=
  if h : t.1 < i.1 * k then
    ⟨t.1, by
      have hmul : (i.1 + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k i.2
      have hdiv : (n / k) * k ≤ n := Nat.div_mul_le_self n k
      have hexp : (i.1 + 1) * k = i.1 * k + k := by ring
      omega⟩
  else
    ⟨t.1 + k, by omega⟩

/-- Every `sharpSatBlock n k i` has exact cardinality `k`, and distinct blocks are disjoint. -/
theorem sharpSatBlock_card_and_disjoint (n k : Nat) :
    (∀ i : Fin (n / k), (sharpSatBlock n k i).card = k) ∧
    Pairwise fun i₁ i₂ : Fin (n / k) => Disjoint (sharpSatBlock n k i₁) (sharpSatBlock n k i₂) := by
  constructor
  · intro i
    have himg : sharpSatBlock n k i = Finset.univ.image (blockCoord n k i) := by
      ext v
      simp only [sharpSatBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        have hexp : (i.1 + 1) * k = i.1 * k + k := by ring
        refine ⟨⟨v.1 - i.1 * k, by omega⟩, ?_⟩
        apply Fin.ext; dsimp [blockCoord]; omega
      · rintro ⟨j, rfl⟩
        have hexp : (i.1 + 1) * k = i.1 * k + k := by ring
        dsimp [blockCoord]; omega
    rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [blockCoord] at this; omega)), Finset.card_univ,
      Fintype.card_fin]
  · intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [sharpSatBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    have hlt : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hlt with h | h
    · have : (i₁.1 + 1) * k ≤ i₂.1 * k := Nat.mul_le_mul_right k h
      omega
    · have : (i₂.1 + 1) * k ≤ i₁.1 * k := Nat.mul_le_mul_right k h
      omega

/-- Combines an outer assignment `ρ : Fin (n - k) → Bool` and an inner block assignment
`z : Fin k → Bool` into a full input `Fin n → Bool` along `sharpSatBlock n k i`. -/
def combineBlockInput (n k : Nat) (i : Fin (n / k))
    (ρ : Fin (n - k) → Bool) (z : Fin k → Bool) : Fin n → Bool :=
  fun v =>
    if h1 : i.1 * k ≤ v.1 ∧ v.1 < (i.1 + 1) * k then
      z ⟨v.1 - i.1 * k, by have := Nat.add_mul i.1 1 k; omega⟩
    else if h2 : v.1 < i.1 * k then
      ρ ⟨v.1, by
        have hmul : (i.1 + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k i.2
        have hdiv : (n / k) * k ≤ n := Nat.div_mul_le_self n k
        have hexp : (i.1 + 1) * k = i.1 * k + k := by ring
        omega⟩
    else
      ρ ⟨v.1 - k, by
        have hexp : (i.1 + 1) * k = i.1 * k + k := by ring
        omega⟩

/-- Explicit equivalence `(Fin (n - k) → Bool) × (Fin k → Bool) ≃ (Fin n → Bool)` splitting
`Fin n` into `sharpSatBlock n k i` and its `n - k` complement. -/
def splitBlockEquiv (n k : Nat) (i : Fin (n / k)) :
    ((Fin (n - k) → Bool) × (Fin k → Bool)) ≃ (Fin n → Bool) where
  toFun p := combineBlockInput n k i p.1 p.2
  invFun x := (fun t => x (outsideCoord n k i t), fun j => x (blockCoord n k i j))
  left_inv p := by
    rcases p with ⟨ρ, z⟩
    ext t
    · dsimp only [combineBlockInput, outsideCoord]
      by_cases ht : t.1 < i.1 * k
      · rw [dite_eq_left ht]
        have hnot1 : ¬ (i.1 * k ≤ t.1 ∧ t.1 < (i.1 + 1) * k) := by omega
        rw [dite_eq_right hnot1, dite_eq_left ht]
      · rw [dite_eq_right ht]
        have hexp : (i.1 + 1) * k = i.1 * k + k := by ring
        have hnot1 : ¬ (i.1 * k ≤ t.1 + k ∧ t.1 + k < (i.1 + 1) * k) := by omega
        have hnot2 : ¬ (t.1 + k < i.1 * k) := by omega
        rw [dite_eq_right hnot1, dite_eq_right hnot2]
        congr 1; apply Fin.ext; simp
    · dsimp only [combineBlockInput, blockCoord]
      have hexp : (i.1 + 1) * k = i.1 * k + k := by ring
      have hin : i.1 * k ≤ i.1 * k + t.1 ∧ i.1 * k + t.1 < (i.1 + 1) * k := by omega
      rw [dite_eq_left hin]
      congr 1; apply Fin.ext; simp
  right_inv x := by
    funext v
    dsimp only [combineBlockInput, outsideCoord, blockCoord]
    by_cases h1 : i.1 * k ≤ v.1 ∧ v.1 < (i.1 + 1) * k
    · rw [dite_eq_left h1]; congr 1; apply Fin.ext; dsimp; omega
    · rw [dite_eq_right h1]
      by_cases h2 : v.1 < i.1 * k
      · rw [dite_eq_left h2, dite_eq_left h2]
      · rw [dite_eq_right h2]
        have hexp : (i.1 + 1) * k = i.1 * k + k := by ring
        have h3 : ¬ (v.1 - k < i.1 * k) := by omega
        rw [dite_eq_right h3]; congr 1; apply Fin.ext; dsimp; omega

/-- Computably picks a block index `i* : Fin (n / k)` minimizing `blockWireCount C (sharpSatBlock n k i)`. -/
def minWireBlock {n ℓ : Nat} (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n)
    (C : SeqCompCircuit n ℓ) : Fin (n / k) :=
  let m := n / k
  have hm : 0 < m := Nat.div_pos hkn hk
  (List.finRange m).foldl
    (fun best i =>
      if blockWireCount C (sharpSatBlock n k i) < blockWireCount C (sharpSatBlock n k best)
      then i else best)
    ⟨0, hm⟩

/-- The chosen block `minWireBlock` achieves `blockWireCount ≤` every block, hence
`(n / k) * blockWireCount C (sharpSatBlock n k i*) ≤ ℓ`. -/
theorem minWireBlock_le_avg {n ℓ : Nat} (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n)
    (C : SeqCompCircuit n ℓ) :
    (n / k) * blockWireCount C (sharpSatBlock n k (minWireBlock k hk hkn C)) ≤ ℓ := by
  let m := n / k
  have hm : 0 < m := Nat.div_pos hkn hk
  let f : Fin m → Nat := fun i => blockWireCount C (sharpSatBlock n k i)
  have hfold : ∀ (l : List (Fin m)) (init : Fin m),
      let b := l.foldl (fun best i => if f i < f best then i else best) init
      f b ≤ f init ∧ ∀ i ∈ l, f b ≤ f i := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons]
      by_cases hlt : f a < f init
      · rw [ite_eq_left hlt]
        have hih := ih a
        refine ⟨le_trans hih.1 (le_of_lt hlt), fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact hih.1
        · exact hih.2 i hmem
      · rw [ite_eq_right hlt]
        have hih := ih init
        refine ⟨hih.1, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact le_trans hih.1 (Nat.le_of_not_lt hlt)
        · exact hih.2 i hmem
  have hmin : ∀ i : Fin m, f (minWireBlock k hk hkn C) ≤ f i := fun i =>
    (hfold (List.finRange m) ⟨0, hm⟩).2 i (List.mem_finRange i)
  calc m * f (minWireBlock k hk hkn C)
      = ∑ _i : Fin m, f (minWireBlock k hk hkn C) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i : Fin m, f i := Finset.sum_le_sum fun i _ => hmin i
    _ ≤ ℓ := sum_blockWireCount_le C (sharpSatBlock n k) (sharpSatBlock_card_and_disjoint n k).2

/-- Reindexes a `WireLabel n` referencing a variable in `sharpSatBlock n k i` onto `WireLabel k`. -/
def reindexWireLabel (n k : Nat) (i : Fin (n / k)) : WireLabel n → WireLabel k
  | .const b => .const b
  | .pos v =>
    if h : i.1 * k ≤ v.1 ∧ v.1 < (i.1 + 1) * k then
      .pos ⟨v.1 - i.1 * k, by have := Nat.add_mul i.1 1 k; omega⟩
    else .const false
  | .neg v =>
    if h : i.1 * k ≤ v.1 ∧ v.1 < (i.1 + 1) * k then
      .neg ⟨v.1 - i.1 * k, by have := Nat.add_mul i.1 1 k; omega⟩
    else .const false

/-- Evaluates a `WireLabel n` that does NOT mention `sharpSatBlock n k i` directly on outer
assignment `ρ : Fin (n - k) → Bool`. -/
def evalOutsideLabel (n k : Nat) (i : Fin (n / k)) (ρ : Fin (n - k) → Bool)
    (l : WireLabel n) : Bool :=
  l.eval (combineBlockInput n k i ρ (fun _ => false))

/-- Pure functional `#SAT` counter for a single outer assignment `ρ` using precomputed `DS`. -/
def countSatForOuter {n ℓ k d : Nat} (i : Fin (n / k)) (C : SeqCompCircuit n ℓ)
    (B : Finset (Fin ℓ)) (eB : Fin B.card ≃o B) (DS : CompSimpTree B.card d)
    (ρ : Fin (n - k) → Bool) : Nat :=
  let initMap : Fin ℓ → Sum Bool (Fin B.card) :=
    fun w =>
      if hw : w ∈ B then .inr (eB.symm ⟨w, hw⟩)
      else .inl (evalOutsideLabel n k i ρ (C.inits w))
  let res := elimConstRun initMap C.gates
  match res.1 C.outWire with
  | .inl false => 0
  | .inl true => 2 ^ k
  | .inr rOut => (querySimpTreeAux DS res.2 1 rOut []).1

/-- **Pure Functional Deterministic `#SAT` Algorithm (`CL '22` `Theorem 14` & `Theorem 2`):**
given `1 ≤ k ≤ n` and a comparator circuit `C : SeqCompCircuit n ℓ`, selects the minimum-wire
exact-`k` block `S_{i*}`, builds the permutation-tracked simplification tree `DS` ONCE on the
`w*` wires of `S_{i*}`, and sums exact leaf `#SAT` counts across all `2 ^ (n - k)` outer
assignments `ρ : Fin (n - k) → Bool`. -/
def countSatCompCircuit {n ℓ : Nat} (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n)
    (C : SeqCompCircuit n ℓ) : Nat :=
  let iStar := minWireBlock k hk hkn C
  let S := sharpSatBlock n k iStar
  let B := blockWires C S
  let eB : Fin B.card ≃o B := B.orderIsoOfFin rfl
  let IB : Fin B.card → WireLabel k := fun r => reindexWireLabel n k iStar (C.inits (eB r).1)
  let DS := buildSimpTree IB
  ∑ ρ : Fin (n - k) → Bool, countSatForOuter iStar C B eB DS ρ

/-- Explicit deterministic operation count of `countSatCompCircuit`:
block wire scan `(n / k) * ℓ` + `buildSimpTreeOps` + `2 ^ (n - k)` leaves each performing
`C.gateCount` constant-elimination steps and at most `C.gateCount + 1` tree lookups. -/
def countSatCompCircuitOps {n ℓ : Nat} (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n)
    (C : SeqCompCircuit n ℓ) : Nat :=
  let iStar := minWireBlock k hk hkn C
  let S := sharpSatBlock n k iStar
  let B := blockWires C S
  let eB : Fin B.card ≃o B := B.orderIsoOfFin rfl
  let IB : Fin B.card → WireLabel k := fun r => reindexWireLabel n k iStar (C.inits (eB r).1)
  (n / k) * ℓ + buildSimpTreeOps IB + 2 ^ (n - k) * (2 * C.gateCount + 2)

/-- Exact correctness of `countSatForOuter` for every outer assignment `ρ`. -/
private theorem countSatForOuter_eq {n ℓ k : Nat} (i : Fin (n / k)) (C : SeqCompCircuit n ℓ)
    (ρ : Fin (n - k) → Bool) :
    let S := sharpSatBlock n k i
    let B := blockWires C S
    let eB : Fin B.card ≃o B := B.orderIsoOfFin rfl
    let IB : Fin B.card → WireLabel k := fun r => reindexWireLabel n k i (C.inits (eB r).1)
    let DS := buildSimpTree IB
    countSatForOuter i C B eB DS ρ =
      (Finset.univ.filter fun z : Fin k → Bool =>
        C.eval (combineBlockInput n k i ρ z) = true).card := by
  intro S B eB IB DS
  let initMap : Fin ℓ → Sum Bool (Fin B.card) :=
    fun w =>
      if hw : w ∈ B then .inr (eB.symm ⟨w, hw⟩)
      else .inl (evalOutsideLabel n k i ρ (C.inits w))
  have hinj : LiveInj initMap := by
    intro w₁ w₂ r h1 h2
    dsimp only [initMap] at h1 h2
    by_cases hw1 : w₁ ∈ B
    · rw [dite_eq_left hw1] at h1
      by_cases hw2 : w₂ ∈ B
      · rw [dite_eq_left hw2] at h2
        injection h1 with hr1; injection h2 with hr2
        have hsub : (⟨w₁, hw1⟩ : B) = ⟨w₂, hw2⟩ := eB.symm.injective (hr1.trans hr2.symm)
        exact congrArg Subtype.val hsub
      · rw [dite_eq_right hw2] at h2; cases h2
    · rw [dite_eq_right hw1] at h1; cases h1
  have hdecode : ∀ z : Fin k → Bool,
      C.initVec (combineBlockInput n k i ρ z) =
      decodeWireState initMap (fun r => (IB r).eval z) := by
    intro z
    funext w
    dsimp only [SeqCompCircuit.initVec, decodeWireState, initMap]
    by_cases hw : w ∈ B
    · rw [dite_eq_left hw]
      have hwS : wireMentions S (C.inits w) = true := (Finset.mem_filter.mp hw).2
      have heq : (eB (eB.symm ⟨w, hw⟩)).1 = w := by simp
      dsimp only [IB]
      rw [heq]
      cases hl : C.inits w with
      | const b => rw [hl] at hwS; exact Bool.noConfusion hwS
      | pos v =>
        rw [hl] at hwS
        have hv : i.1 * k ≤ v.1 ∧ v.1 < (i.1 + 1) * k := by
          simp only [wireMentions, decide_eq_true_eq, S, sharpSatBlock, Finset.mem_filter,
            Finset.mem_univ, true_and] at hwS
          exact hwS
        simp [WireLabel.eval, reindexWireLabel, combineBlockInput, hv]
      | neg v =>
        rw [hl] at hwS
        have hv : i.1 * k ≤ v.1 ∧ v.1 < (i.1 + 1) * k := by
          simp only [wireMentions, decide_eq_true_eq, S, sharpSatBlock, Finset.mem_filter,
            Finset.mem_univ, true_and] at hwS
          exact hwS
        simp [WireLabel.eval, reindexWireLabel, combineBlockInput, hv]
    · rw [dite_eq_right hw]
      dsimp only [evalOutsideLabel]
      cases hl : C.inits w with
      | const b => rfl
      | pos v =>
        have hv : ¬ (i.1 * k ≤ v.1 ∧ v.1 < (i.1 + 1) * k) := by
          intro hmem
          apply hw
          simp only [B, blockWires, Finset.mem_filter, Finset.mem_univ, true_and, hl,
            wireMentions, decide_eq_true_eq, S, sharpSatBlock]
          exact hmem
        simp [WireLabel.eval, combineBlockInput, hv]
      | neg v =>
        have hv : ¬ (i.1 * k ≤ v.1 ∧ v.1 < (i.1 + 1) * k) := by
          intro hmem
          apply hw
          simp only [B, blockWires, Finset.mem_filter, Finset.mem_univ, true_and, hl,
            wireMentions, decide_eq_true_eq, S, sharpSatBlock]
          exact hmem
        simp [WireLabel.eval, combineBlockInput, hv]
  have helim := elimConstRun_sound initMap C.gates hinj
  set res := elimConstRun initMap C.gates
  have heval : ∀ z : Fin k → Bool,
      C.eval (combineBlockInput n k i ρ z) =
      decodeWireState res.1 (CompGate.evalList res.2 (fun r => (IB r).eval z)) C.outWire := by
    intro z
    dsimp only [SeqCompCircuit.eval, SeqCompCircuit.evalVec]
    rw [hdecode z, helim.2.2 (fun r => (IB r).eval z)]
  dsimp only [countSatForOuter]
  change (match res.1 C.outWire with
      | .inl false => 0
      | .inl true => 2 ^ k
      | .inr rOut => (querySimpTreeAux DS res.2 1 rOut []).1) = _
  cases hout : res.1 C.outWire with
  | inl b =>
    cases b
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _
      rw [heval z, decodeWireState, hout]; simp
    · symm
      have hfilt : (Finset.univ.filter fun z : Fin k → Bool =>
          C.eval (combineBlockInput n k i ρ z) = true) = Finset.univ := by
        ext z; simp [heval z, decodeWireState, hout]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  | inr rOut =>
    dsimp only
    let Csub : SeqCompCircuit k B.card := { inits := IB, gates := res.2, outWire := rOut }
    have hlem := cl22_lemma13_simpTree_sound IB Csub rfl
    have hq_eq : (querySimpTreeAux DS res.2 1 rOut []).1 = satCount Csub := hlem.1
    rw [hq_eq]
    dsimp only [satCount]
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heval z, decodeWireState, hout]
    rfl

/-- **Exact Semantic Soundness of `countSatCompCircuit`:**
for every `1 ≤ k ≤ n` and every comparator circuit `C : SeqCompCircuit n ℓ`,
`countSatCompCircuit k hk hkn C` equals the exact number of satisfying assignments `satCount C`. -/
theorem countSatCompCircuit_eq_satCount {n ℓ : Nat} (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n)
    (C : SeqCompCircuit n ℓ) :
    countSatCompCircuit k hk hkn C = satCount C := by
  let iStar := minWireBlock k hk hkn C
  have hsum : countSatCompCircuit k hk hkn C =
      ∑ ρ : Fin (n - k) → Bool,
        (Finset.univ.filter fun z : Fin k → Bool =>
          C.eval (combineBlockInput n k iStar ρ z) = true).card :=
    Finset.sum_congr rfl fun ρ _ => countSatForOuter_eq iStar C ρ
  rw [hsum]
  dsimp only [satCount]
  let e := splitBlockEquiv n k iStar
  have hbij : (Finset.univ.filter fun x : Fin n → Bool => C.eval x = true).card =
      (Finset.univ.filter fun p : (Fin (n - k) → Bool) × (Fin k → Bool) =>
        C.eval (e p) = true).card := by
    symm
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact e.injective h
    · intro x hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hx ⊢
      exact hx
  rw [hbij]
  have hprod : (Finset.univ.filter fun p : (Fin (n - k) → Bool) × (Fin k → Bool) =>
      C.eval (e p) = true).card =
      ∑ ρ : Fin (n - k) → Bool,
        (Finset.univ.filter fun z : Fin k → Bool => C.eval (e (ρ, z)) = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.card_filter]
  rw [hprod]
  rfl

/-- Elementary `Nat` power bound: when `64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3` and
`4 * k ≤ n`, `n ≥ 4`, the minimum-wire count `w* ≤ ℓ / (n / k)` satisfies
`(w* * (w* - 1) + 1) ^ (w* * (w* - 1) / 2) ≤ 2 ^ (n / 2)` and `w* ≤ n`. -/
private theorem sharpSat_tree_size_le_two_pow_half {n ℓ k wStar : Nat}
    (hn4 : 4 ≤ n) (hk : 1 ≤ k) (h4k : 4 * k ≤ n)
    (hwire : 64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3)
    (havg : (n / k) * wStar ≤ ℓ) :
    (wStar * (wStar - 1) + 1) ^ (wStar * (wStar - 1) / 2) ≤ 2 ^ (n / 2) ∧ wStar ≤ n := by
  have hm_pos : 1 ≤ n / k := Nat.div_pos (by omega) hk
  have hn_le_2mk : n ≤ 2 * (n / k) * k := by
    have hrem : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    have hmod : n % k < k := Nat.mod_lt n hk
    have h1 : k ≤ k * (n / k) := Nat.le_mul_of_pos_right k hm_pos
    nlinarith
  have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) (by omega)
  -- Prove `16 * wStar ^ 2 * Nat.clog 2 n ≤ n`.
  have hw2_bound : 16 * wStar ^ 2 * Nat.clog 2 n ≤ n := by
    have hm_sq : (n / k) ^ 2 * wStar ^ 2 ≤ ℓ ^ 2 := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left havg 2
    have hstep1 : 64 * ((n / k) ^ 2 * wStar ^ 2) * k ^ 2 * Nat.clog 2 n ≤ n ^ 3 := by
      have := Nat.mul_le_mul_right (Nat.clog 2 n) (Nat.mul_le_mul_right (k ^ 2)
        (Nat.mul_le_mul_left 64 hm_sq))
      calc 64 * ((n / k) ^ 2 * wStar ^ 2) * k ^ 2 * Nat.clog 2 n
          ≤ 64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n := this
        _ ≤ n ^ 3 := hwire
    have hstep2 : n ^ 2 ≤ 4 * (n / k) ^ 2 * k ^ 2 := by
      calc n ^ 2 ≤ (2 * (n / k) * k) ^ 2 := Nat.pow_le_pow_left hn_le_2mk 2
        _ = 4 * (n / k) ^ 2 * k ^ 2 := by ring
    have hstep3 : n ^ 3 ≤ 4 * (n / k) ^ 2 * k ^ 2 * n := by
      calc n ^ 3 = n ^ 2 * n := by ring
        _ ≤ 4 * (n / k) ^ 2 * k ^ 2 * n := Nat.mul_le_mul_right n hstep2
    have hcomb : (4 * (n / k) ^ 2 * k ^ 2) * (16 * wStar ^ 2 * Nat.clog 2 n) ≤
        (4 * (n / k) ^ 2 * k ^ 2) * n := by
      calc (4 * (n / k) ^ 2 * k ^ 2) * (16 * wStar ^ 2 * Nat.clog 2 n)
          = 64 * ((n / k) ^ 2 * wStar ^ 2) * k ^ 2 * Nat.clog 2 n := by ring
        _ ≤ n ^ 3 := hstep1
        _ ≤ (4 * (n / k) ^ 2 * k ^ 2) * n := hstep3
    have hfac_pos : 0 < 4 * (n / k) ^ 2 * k ^ 2 := by positivity
    exact Nat.le_of_mul_le_mul_left hcomb hfac_pos
  have hw_le_n : wStar ≤ n := by
    have : wStar ^ 2 ≤ n := by nlinarith
    nlinarith
  refine ⟨?_, hw_le_n⟩
  by_cases hw0 : wStar = 0
  · subst hw0; exact Nat.one_le_pow _ _ (by decide)
  · have hw1 : 1 ≤ wStar := Nat.pos_of_ne_zero hw0
    have hbase : wStar * (wStar - 1) + 1 ≤ n ^ 2 := by
      have h1 : wStar * (wStar - 1) + 1 ≤ wStar ^ 2 := by
        cases wStar with
        | zero => omega
        | succ t => simp only [Nat.add_sub_cancel]; nlinarith
      exact h1.trans (Nat.pow_le_pow_left hw_le_n 2)
    have hn_le_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
    have hbase2 : wStar * (wStar - 1) + 1 ≤ 2 ^ (2 * Nat.clog 2 n) := by
      calc wStar * (wStar - 1) + 1 ≤ n ^ 2 := hbase
        _ ≤ (2 ^ Nat.clog 2 n) ^ 2 := Nat.pow_le_pow_left hn_le_pow 2
        _ = 2 ^ (2 * Nat.clog 2 n) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hpow : (wStar * (wStar - 1) + 1) ^ (wStar * (wStar - 1) / 2) ≤
        2 ^ (2 * Nat.clog 2 n * (wStar * (wStar - 1) / 2)) := by
      calc (wStar * (wStar - 1) + 1) ^ (wStar * (wStar - 1) / 2)
          ≤ (2 ^ (2 * Nat.clog 2 n)) ^ (wStar * (wStar - 1) / 2) := Nat.pow_le_pow_left hbase2 _
        _ = 2 ^ (2 * Nat.clog 2 n * (wStar * (wStar - 1) / 2)) := (Nat.pow_mul _ _ _).symm
    have hexp_le : 2 * Nat.clog 2 n * (wStar * (wStar - 1) / 2) ≤ n / 2 := by
      have hhalf : 2 * (wStar * (wStar - 1) / 2) ≤ wStar ^ 2 := by
        have h1 : 2 * (wStar * (wStar - 1) / 2) ≤ wStar * (wStar - 1) := Nat.mul_div_le _ 2
        have h2 : wStar * (wStar - 1) ≤ wStar ^ 2 := by
          cases wStar with | zero => simp | succ t => simp only [Nat.add_sub_cancel]; nlinarith
        exact h1.trans h2
      have h3 : 2 * Nat.clog 2 n * (wStar * (wStar - 1) / 2) ≤ wStar ^ 2 * Nat.clog 2 n := by
        calc 2 * Nat.clog 2 n * (wStar * (wStar - 1) / 2)
            = (2 * (wStar * (wStar - 1) / 2)) * Nat.clog 2 n := by ring
          _ ≤ wStar ^ 2 * Nat.clog 2 n := Nat.mul_le_mul_right _ hhalf
      have h4 : 16 * (wStar ^ 2 * Nat.clog 2 n) ≤ n := by
        simpa [Nat.mul_assoc] using hw2_bound
      omega
    exact hpow.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le)

/-- Elementary `Nat` bound: `m ≤ 2 ^ (3 * m / 4)` for every `m ≥ 4`. -/
private theorem nat_le_two_pow_three_quarters (m : Nat) (hm : 4 ≤ m) :
    m ≤ 2 ^ (3 * m / 4) := by
  by_cases hm8 : m < 8
  · interval_cases m <;> decide
  · have hq : 2 ≤ m / 4 := by omega
    have hpowq : ∀ q : Nat, 2 ≤ q → 4 * q + 3 ≤ 2 ^ (3 * q) := by
      intro q hq'
      induction q with
      | zero => omega
      | succ q ihq =>
        by_cases hq2 : q < 2
        · interval_cases q <;> decide
        · have := ihq (by omega)
          have h8 : 2 ^ (3 * (q + 1)) = 8 * 2 ^ (3 * q) := by
            rw [show 3 * (q + 1) = 3 * q + 3 by ring, Nat.pow_add]; ring
          omega
    have hq3 : 3 * (m / 4) ≤ 3 * m / 4 := by omega
    have hle1 : m ≤ 4 * (m / 4) + 3 := by omega
    exact (hle1.trans (hpowq (m / 4) hq)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hq3)

/-- **Theorem 14 (`CL '22`, Wire-Bounded Deterministic `#SAT`):**
for every `n ≥ 4`, `1 ≤ k ≤ n / 4`, and every `n`-variable comparator circuit `C` with `ℓ` wires
satisfying `64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3` (i.e. `ℓ ≤ n^(3/2) / (8 · k · √(clog 2 n))`),
`countSatCompCircuit k hk hkn C` returns the exact `#SAT` count `satCount C` in
`2 ^ (n - k) * (2 * C.gateCount + n ^ 2 + 2 * n + 2)` operations (`2^(n - k) · poly(s, n)`). -/
theorem cl22_theorem14_sharpSAT_wires {n ℓ : Nat} (k : Nat)
    (hn4 : 4 ≤ n) (hk : 1 ≤ k) (h4k : 4 * k ≤ n)
    (hwire : 64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3)
    (C : SeqCompCircuit n ℓ) :
    let hkn : k ≤ n := by omega
    countSatCompCircuit k hk hkn C = satCount C ∧
    countSatCompCircuitOps k hk hkn C ≤
      2 ^ (n - k) * (2 * C.gateCount + 2 * n ^ 2 + 2 * n + 2) := by
  intro hkn
  refine ⟨countSatCompCircuit_eq_satCount k hk hkn C, ?_⟩
  let iStar := minWireBlock k hk hkn C
  let S := sharpSatBlock n k iStar
  let B := blockWires C S
  let eB : Fin B.card ≃o B := B.orderIsoOfFin rfl
  let IB : Fin B.card → WireLabel k := fun r => reindexWireLabel n k iStar (C.inits (eB r).1)
  have havg : (n / k) * B.card ≤ ℓ := minWireBlock_le_avg k hk hkn C
  have htree := sharpSat_tree_size_le_two_pow_half hn4 hk h4k hwire havg
  have hops_tree := (buildSimpTree_bound IB).2
  have hpow_le : k + n / 2 ≤ n - k := by omega
  have h2pow : 2 ^ (n / 2) * 2 ^ k ≤ 2 ^ (n - k) := by
    rw [← Nat.pow_add, Nat.add_comm]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hpow_le
  have hBquad : B.card * B.card + B.card ≤ n ^ 2 + n := by
    have h1 : B.card * B.card ≤ n ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul htree.2 htree.2
    omega
  have hbuild_le : buildSimpTreeOps IB ≤ 2 ^ (n - k) * (n ^ 2 + n) := by
    calc buildSimpTreeOps IB
        ≤ (B.card * (B.card - 1) + 1) ^ (B.card * (B.card - 1) / 2) *
            (2 ^ k * (B.card * B.card + B.card)) := hops_tree
      _ ≤ 2 ^ (n / 2) * (2 ^ k * (n ^ 2 + n)) :=
          Nat.mul_le_mul htree.1 (Nat.mul_le_mul_left _ hBquad)
      _ = (2 ^ (n / 2) * 2 ^ k) * (n ^ 2 + n) := by ring
      _ ≤ 2 ^ (n - k) * (n ^ 2 + n) := Nat.mul_le_mul_right _ h2pow
  have hscan_le : (n / k) * ℓ ≤ 2 ^ (n - k) * (n ^ 2 + n) := by
    have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) (by omega)
    have hℓ_le : ℓ ≤ n ^ 2 := by
      have h1 : ℓ ^ 2 ≤ n ^ 3 := by
        have hfac_pos : 0 < 64 * k ^ 2 * Nat.clog 2 n := by positivity
        have hfac : 1 ≤ 64 * k ^ 2 * Nat.clog 2 n := hfac_pos
        calc ℓ ^ 2 = ℓ ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ ℓ ^ 2 * (64 * k ^ 2 * Nat.clog 2 n) := Nat.mul_le_mul_left _ hfac
          _ = 64 * ℓ ^ 2 * k ^ 2 * Nat.clog 2 n := by ring
          _ ≤ n ^ 3 := hwire
      have h2 : n ^ 3 ≤ (n ^ 2) ^ 2 := by
        have : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        simpa [← Nat.pow_mul] using this
      have h3 : ℓ ^ 2 ≤ (n ^ 2) ^ 2 := h1.trans h2
      nlinarith
    have hnk : n / k ≤ n := Nat.div_le_self n k
    have h2pos : n ≤ 2 ^ (n - k) := by
      have hsub : 3 * n / 4 ≤ n - k := by omega
      exact (nat_le_two_pow_three_quarters n hn4).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) hsub)
    calc (n / k) * ℓ ≤ n * n ^ 2 := Nat.mul_le_mul hnk hℓ_le
      _ ≤ 2 ^ (n - k) * n ^ 2 := Nat.mul_le_mul_right _ h2pos
      _ ≤ 2 ^ (n - k) * (n ^ 2 + n) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  dsimp only [countSatCompCircuitOps]
  calc (n / k) * ℓ + buildSimpTreeOps IB + 2 ^ (n - k) * (2 * C.gateCount + 2)
      ≤ 2 ^ (n - k) * (n ^ 2 + n) + 2 ^ (n - k) * (n ^ 2 + n) +
          2 ^ (n - k) * (2 * C.gateCount + 2) :=
        Nat.add_le_add (Nat.add_le_add hscan_le hbuild_le) le_rfl
    _ = 2 ^ (n - k) * (2 * C.gateCount + 2 * n ^ 2 + 2 * n + 2) := by ring

/-- Computably projects `C` onto the backward dependency cone of `C.outWire` (using
`GR20ComparatorCircuitLowerBoundsCore.backCone` and `pruneGates`), obtaining an equivalent circuit
with `w' ≤ C.gateCount + 1` wires and `≤ C.gateCount` gates. -/
def pruneToConnected {n ℓ : Nat} (C : SeqCompCircuit n ℓ) :
    Σ w' : Nat, SeqCompCircuit n w' :=
  let R := backCone C.gates {C.outWire}
  let e : Fin R.card ≃o R := R.orderIsoOfFin rfl
  let gs' := pruneGates C.gates {C.outWire}
  let hout : C.outWire ∈ R := subset_backCone C.gates {C.outWire} (Finset.mem_singleton_self _)
  let mapGate : CompGate ℓ → CompGate R.card := fun g =>
    if ha : g.andWire ∈ R then
      if hb : g.orWire ∈ R then ⟨e.symm ⟨g.andWire, ha⟩, e.symm ⟨g.orWire, hb⟩⟩
      else ⟨e.symm ⟨C.outWire, hout⟩, e.symm ⟨C.outWire, hout⟩⟩
    else ⟨e.symm ⟨C.outWire, hout⟩, e.symm ⟨C.outWire, hout⟩⟩
  ⟨R.card,
    { inits := fun r => C.inits (e r).1
      gates := gs'.map mapGate
      outWire := e.symm ⟨C.outWire, hout⟩ }⟩

/-- Soundness and size bounds of `pruneToConnected`: `w' ≤ C.gateCount + 1`,
`C'.gateCount ≤ C.gateCount`, and `∀ x, C'.eval x = C.eval x`. -/
theorem pruneToConnected_spec {n ℓ : Nat} (C : SeqCompCircuit n ℓ) :
    let P := pruneToConnected C
    P.1 ≤ C.gateCount + 1 ∧
    P.2.gateCount ≤ C.gateCount ∧
    ∀ x : Fin n → Bool, P.2.eval x = C.eval x := by
  let R := backCone C.gates {C.outWire}
  let e : Fin R.card ≃o R := R.orderIsoOfFin rfl
  let gs' := pruneGates C.gates {C.outWire}
  let hout : C.outWire ∈ R := subset_backCone C.gates {C.outWire} (Finset.mem_singleton_self _)
  let mapGate : CompGate ℓ → CompGate R.card := fun g =>
    if ha : g.andWire ∈ R then
      if hb : g.orWire ∈ R then ⟨e.symm ⟨g.andWire, ha⟩, e.symm ⟨g.orWire, hb⟩⟩
      else ⟨e.symm ⟨C.outWire, hout⟩, e.symm ⟨C.outWire, hout⟩⟩
    else ⟨e.symm ⟨C.outWire, hout⟩, e.symm ⟨C.outWire, hout⟩⟩
  have hcard : R.card ≤ C.gateCount + 1 := by
    have h1 := card_backCone_le C.gates {C.outWire}
    have h2 := pruneGates_length_le C.gates {C.outWire}
    simp only [Finset.card_singleton] at h1
    dsimp only [R, SeqCompCircuit.gateCount]
    omega
  have hglen : (gs'.map mapGate).length ≤ C.gateCount := by
    rw [List.length_map]; exact pruneGates_length_le C.gates {C.outWire}
  have hends : ∀ g ∈ gs', g.andWire ∈ R ∧ g.orWire ∈ R :=
    pruneGates_endpoints_mem_backCone C.gates {C.outWire}
  have heval_list : ∀ (l : List (CompGate ℓ)), (∀ g ∈ l, g.andWire ∈ R ∧ g.orWire ∈ R) →
      ∀ (v : Fin ℓ → Bool) (r : Fin R.card),
        CompGate.evalList (l.map mapGate) (fun i => v (e i).1) r =
        CompGate.evalList l v (e r).1 := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons g rest ih =>
      intro hl v r
      have hg := hl g (by simp)
      simp only [List.map_cons, CompGate.evalList_cons]
      have hstep : (mapGate g).apply (fun i => v (e i).1) = fun i => g.apply v (e i).1 := by
        funext i
        dsimp only [mapGate]
        rw [dite_eq_left hg.1, dite_eq_left hg.2]
        dsimp only [CompGate.apply]
        have ha : (e (e.symm ⟨g.andWire, hg.1⟩)).1 = g.andWire := by simp
        have hb : (e (e.symm ⟨g.orWire, hg.2⟩)).1 = g.orWire := by simp
        rw [ha, hb]
        by_cases h1 : i = e.symm ⟨g.andWire, hg.1⟩
        · simp [h1]
        · have h1' : (e i).1 ≠ g.andWire := fun heq => h1 (by
            apply e.injective; apply Subtype.ext; simpa [ha] using heq)
          by_cases h2 : i = e.symm ⟨g.orWire, hg.2⟩
          · simp [h2]
          · have h2' : (e i).1 ≠ g.orWire := fun heq => h2 (by
              apply e.injective; apply Subtype.ext; simpa [hb] using heq)
            simp [h1, h1', h2, h2']
      rw [hstep]
      exact ih (fun g' hg' => hl g' (by simp [hg'])) (g.apply v) r
  refine ⟨hcard, hglen, fun x => ?_⟩
  dsimp only [pruneToConnected, SeqCompCircuit.eval, SeqCompCircuit.evalVec, SeqCompCircuit.initVec]
  change CompGate.evalList (gs'.map mapGate) (fun i => (C.initVec x) (e i).1)
      (e.symm ⟨C.outWire, hout⟩) = _
  rw [heval_list gs' hends (C.initVec x) (e.symm ⟨C.outWire, hout⟩)]
  simp only [OrderIso.apply_symm_apply]
  exact (evalList_pruneGates_eq_on C.gates {C.outWire} (C.initVec x) (C.initVec x)
    (fun _ _ => rfl) C.outWire (Finset.mem_singleton_self _)).symm

/-- Gate-bounded `#SAT` counter: prunes `C` to `≤ C.gateCount + 1` connected wires and invokes
`countSatCompCircuit`. -/
def countSatCompCircuitGates {n ℓ : Nat} (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n)
    (C : SeqCompCircuit n ℓ) : Nat :=
  let P := pruneToConnected C
  countSatCompCircuit k hk hkn P.2

/-- Explicit deterministic operation count of `countSatCompCircuitGates` (charging `C.gateCount`
steps for backward-cone pruning plus `countSatCompCircuitOps` on the pruned circuit). -/
def countSatCompCircuitGatesOps {n ℓ : Nat} (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n)
    (C : SeqCompCircuit n ℓ) : Nat :=
  C.gateCount + countSatCompCircuitOps k hk hkn (pruneToConnected C).2

/-- **Theorem 2 (`CL '22`, Gate-Bounded Deterministic `#SAT`):**
for every `n ≥ 4`, `1 ≤ k ≤ n / 4`, and every `n`-variable comparator circuit `C` with `s` gates
satisfying `64 * (s + 1) ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3` (i.e.
`s + 1 ≤ n^(3/2) / (8 · k · √(clog 2 n))`), `countSatCompCircuitGates k hk hkn C` computes exact
`satCount C` in `2 ^ (n - k) * (3 * s + 2 * n ^ 2 + 2 * n + 2)` deterministic operations. -/
theorem cl22_theorem2_sharpSAT_gates {n ℓ : Nat} (k : Nat)
    (hn4 : 4 ≤ n) (hk : 1 ≤ k) (h4k : 4 * k ≤ n)
    (C : SeqCompCircuit n ℓ)
    (hgate : 64 * (C.gateCount + 1) ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3) :
    let hkn : k ≤ n := by omega
    countSatCompCircuitGates k hk hkn C = satCount C ∧
    countSatCompCircuitGatesOps k hk hkn C ≤
      2 ^ (n - k) * (3 * C.gateCount + 2 * n ^ 2 + 2 * n + 2) := by
  intro hkn
  have hp := pruneToConnected_spec C
  have hwire' : 64 * (pruneToConnected C).1 ^ 2 * k ^ 2 * Nat.clog 2 n ≤ n ^ 3 := by
    have hsq : (pruneToConnected C).1 ^ 2 ≤ (C.gateCount + 1) ^ 2 := Nat.pow_le_pow_left hp.1 2
    have hmul := Nat.mul_le_mul_right (Nat.clog 2 n) (Nat.mul_le_mul_right (k ^ 2)
      (Nat.mul_le_mul_left 64 hsq))
    exact hmul.trans hgate
  have hthm := cl22_theorem14_sharpSAT_wires k hn4 hk h4k hwire' (pruneToConnected C).2
  refine ⟨hthm.1.trans (satCount_eq_of_eval_eq hp.2.2), ?_⟩
  dsimp only [countSatCompCircuitGatesOps]
  have h1 : 1 ≤ 2 ^ (n - k) := Nat.one_le_pow _ _ (by decide)
  have hc1 : C.gateCount ≤ 2 ^ (n - k) * C.gateCount := Nat.le_mul_of_pos_left _ h1
  have hc2 : 2 * (pruneToConnected C).2.gateCount ≤ 2 * C.gateCount := Nat.mul_le_mul_left 2 hp.2.1
  calc C.gateCount + countSatCompCircuitOps k hk hkn (pruneToConnected C).2
      ≤ 2 ^ (n - k) * C.gateCount +
          2 ^ (n - k) * (2 * (pruneToConnected C).2.gateCount + 2 * n ^ 2 + 2 * n + 2) :=
        Nat.add_le_add hc1 hthm.2
    _ ≤ 2 ^ (n - k) * C.gateCount +
          2 ^ (n - k) * (2 * C.gateCount + 2 * n ^ 2 + 2 * n + 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = 2 ^ (n - k) * (3 * C.gateCount + 2 * n ^ 2 + 2 * n + 2) := by ring

end PNP.CL22ComparatorSharpSATCore
