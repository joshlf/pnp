/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SW19LocalSmoothnessAndSignRankCore
import PNP.SW19AC0ThresholdDegAmplificationTheorem
import PNP.SherstovDiscrepancyAndCommLB
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov–Wu Recursive `AC⁰` Smooth Threshold Degree, Sign-Rank, and `UPP`
This module completes Section 5 (`Lemma 5.20`, `Corollary 5.21`, `Theorems 5.22–5.25`) and the
main near-linear `AC⁰` sign-rank, smooth threshold degree, and unbounded-error communication
theorems (`Theorems 1.2`, `1.3`, `1.5`) of Alexander A. Sherstov and Pei Wu, *Near-Optimal Lower
Bounds on the Threshold Degree and Sign-Rank of `AC⁰`* (*STOC 2019*,
`doi:10.1145/3313276.3316408`; *SIAM J. Comput.* 52(2):367–436, 2023,
`doi:10.1137/20M1312459`), unconditionally using only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Mixed Layered `AC⁰` Circuits & Depth-Preserving Compositions:** defines `MixedLayeredCircuit`
   (layered circuits with depth-0 negated input literals and arbitrary per-gate `AND`/`OR` polarity
   within each layer), proves exact `AC0Circuit` lowering (`MixedLayeredCircuit.toAC0Circuit_spec`),
   depth-`+3` compressor composition (`composeMixedAndOrAnd`), and depth-`+0` bottom-alternating
   gadget substitution (`composeOrAnd2`) for constant-width `OR_m ∘ AND_2`.
2. **Recursive `AC⁰` Smooth Threshold Degree (`Corollary 5.21`, `Theorems 5.22–5.23`):** iterates
   `Theorem 5.19` from the depth-`0` dictator and depth-`2` Minsky–Papert base cases to establish
   `exp(-O(D))`-smooth threshold degree `Ω(D)` for depths `3k` (`D = n^{1 - 1/(k+1)} / log^{k(k-1)/(2(k+1))} n`)
   and `3k + 1` (`D = n^{1 - 2/(2k+3)} / log^{k^2/(2k+3)} n`).
3. **Near-Linear `AC⁰` Sign-Rank and `UPP` (`Theorems 1.2`, `1.3`, `1.5`, `5.24–5.25`):** embeds
   the pattern matrix `PM(n·t, n, f_n)` inside `f_n ∘ OR_{2t} ∘ AND_2` at zero extra depth and
   invokes `SherstovDiscrepancyAndCommLB.sherstov_patternMatrix_smooth_signRank_and_pp_lb`.
-/

set_option autoImplicit false

namespace PNP.SW19AC0SignRankAmplificationCore
open scoped BigOperators
open Finset
open PNP.AC0ParityLowerBound
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovPatternMatrixSpectrumCore
open PNP.SherstovDiscrepancyAndCommLB
open PNP.SW19SmoothORDualCore
open PNP.SW19CompressorAndEncodingCore
open PNP.SW19AC0ThresholdDegAmplificationTheorem
open PNP.SW19LocalSmoothnessWeightTransferCore
open PNP.SW19LocalSmoothnessAndSignRankCore
private theorem mul_add_lt_mul {a b n m : ℕ} (ha : a < n) (hb : b < m) : a * m + b < n * m := by nlinarith
private theorem mul_add_lt_mul' {a b n m : ℕ} (ha : a < n) (hb : b < m) : a * m + b < m * n := by nlinarith

/-! ## Section 1: Mixed Layered `AC⁰` Circuits & Depth-Preserving Composition -/
/-- A layered `AC⁰` circuit with `varCount` input bits (with both positive literals `0..varCount-1` and depth-0
negated literals `varCount..2*varCount-1`) and `layers` where each gate is `(isAnd, srcs)` (`true` for `AND`,
`false` for `OR`). -/
structure MixedLayeredCircuit where
  -- Number of Boolean input variables.
  varCount : ℕ
  -- Sequence of gate layers; each gate `(isAnd, srcs)` reads wires from strictly earlier layers.
  layers : List (List (Bool × List ℕ))
  -- Output wire index.
  output : ℕ
/-- Total wire count after evaluating a list of mixed layers starting from `w` wires. -/
def MixedLayeredCircuit.wiresAfter (w : ℕ) : List (List (Bool × List ℕ)) → ℕ
  | [] => w
  | L :: ls => MixedLayeredCircuit.wiresAfter (w + L.length) ls
/-- Layer-by-layer wire validity: every gate in every layer reads only strictly prior wires. -/
def MixedLayeredCircuit.LayersValid (w : ℕ) : List (List (Bool × List ℕ)) → Prop
  | [] => True
  | L :: ls => (∀ g ∈ L, ∀ s ∈ g.2, s < w) ∧ MixedLayeredCircuit.LayersValid (w + L.length) ls
/-- Full validity of a `MixedLayeredCircuit`. -/
def MixedLayeredCircuit.Valid (C : MixedLayeredCircuit) : Prop :=
  MixedLayeredCircuit.LayersValid (2 * C.varCount) C.layers ∧
    C.output < MixedLayeredCircuit.wiresAfter (2 * C.varCount) C.layers
/-- Maximum fan-in of gates in the bottom layer (`0` if `layers` is empty). -/
def MixedLayeredCircuit.bottomFanIn (C : MixedLayeredCircuit) : ℕ :=
  match C.layers with
  | [] => 0
  | L0 :: _ => L0.foldl (fun acc g => max acc g.2.length) 0
/-- A `MixedLayeredCircuit` is bottom-alternating if it has at least two layers `L0 :: L1 :: rest` such that every
gate in `L1` reads only gates in `L0` of the opposite polarity (`OR` in `L1` reads only `AND` in `L0`, and `AND` in
`L1` reads only `OR` in `L0`), and all gates in `rest` as well as `output` only reference wires at index `≥ 2 *
varCount + L0.length`. -/
def MixedLayeredCircuit.IsBottomAlternating (C : MixedLayeredCircuit) : Prop :=
  C.Valid ∧
    match C.layers with
    | L0 :: L1 :: rest =>
        (∀ g ∈ L1, ∀ s ∈ g.2,
          2 * C.varCount ≤ s ∧ ∃ hs : s - 2 * C.varCount < L0.length, (L0[s - 2 * C.varCount]'hs).1 = !g.1) ∧
        (∀ L ∈ rest, ∀ g ∈ L, ∀ s ∈ g.2, 2 * C.varCount + L0.length ≤ s) ∧ 2 * C.varCount + L0.length ≤ C.output
    | _ => False
/-- Convert one mixed gate `(isAnd, srcs)` to an `AC0GateOp`. -/
def MixedLayeredCircuit.gateToAC0 (g : Bool × List ℕ) : AC0GateOp :=
  if g.1 then AC0GateOp.andGate g.2 else AC0GateOp.orGate g.2
/-- Lower a `MixedLayeredCircuit` to a standard `AC0Circuit` with depth-0 input negations. -/
def MixedLayeredCircuit.toAC0Circuit (C : MixedLayeredCircuit) : AC0Circuit :=
  let posGates := (List.range C.varCount).map AC0GateOp.input; let negGates := (List.range C.varCount).map AC0GateOp.neg
  let layGates := C.layers.flatMap fun L => L.map MixedLayeredCircuit.gateToAC0
  { varCount := C.varCount
    gates := posGates ++ negGates ++ layGates
    output := C.output }
/-- Evaluate a `MixedLayeredCircuit`'s base wires (`pos ++ neg`) on an input word `w`. -/
def MixedLayeredCircuit.evalBase (C : MixedLayeredCircuit) (w : Word) : List Bool :=
  (List.range C.varCount).map (OracleCircuit.lookup w) ++
    (List.range C.varCount).map (fun i => !(OracleCircuit.lookup w i))
/-- Evaluate a single mixed gate against prior wire values `prev`. -/
def MixedLayeredCircuit.evalGate (prev : List Bool) (g : Bool × List ℕ) : Bool :=
  if g.1 then g.2.all (OracleCircuit.lookup prev) else g.2.any (OracleCircuit.lookup prev)
/-- Evaluate a sequence of mixed layers starting from `prev`. -/
def MixedLayeredCircuit.evalLayers (prev : List Bool) : List (List (Bool × List ℕ)) → List Bool
  | [] => prev
  | L :: ls => MixedLayeredCircuit.evalLayers (prev ++ L.map (MixedLayeredCircuit.evalGate prev)) ls
/-- Output bit of a `MixedLayeredCircuit` on an input word `w`. -/
def MixedLayeredCircuit.eval (C : MixedLayeredCircuit) (w : Word) : Bool :=
  OracleCircuit.lookup (MixedLayeredCircuit.evalLayers (C.evalBase w) C.layers) C.output
private theorem mixed_wiresAfter_eq (w : ℕ) (ls : List (List (Bool × List ℕ))) :
    MixedLayeredCircuit.wiresAfter w ls = w + (ls.flatMap fun L => L.map MixedLayeredCircuit.gateToAC0).length := by
  induction ls generalizing w with
  | nil => simp [MixedLayeredCircuit.wiresAfter]
  | cons L ls ih =>
      simp only [MixedLayeredCircuit.wiresAfter, List.flatMap_cons, List.length_append, List.length_map, ih]; omega
private theorem mixed_evalLayers_length (prev : List Bool) (ls : List (List (Bool × List ℕ))) :
    (MixedLayeredCircuit.evalLayers prev ls).length = MixedLayeredCircuit.wiresAfter prev.length ls := by
  induction ls generalizing prev with
  | nil => rfl
  | cons L ls ih =>
      simp only [MixedLayeredCircuit.evalLayers, MixedLayeredCircuit.wiresAfter, ih,
        List.length_append, List.length_map]
private theorem mixed_ac0EvalGates_layer (w : Word) (L : List (Bool × List ℕ)) (prev : List Bool)
    (hvalid : ∀ g ∈ L, ∀ s ∈ g.2, s < prev.length) :
    ac0EvalGates w (L.map MixedLayeredCircuit.gateToAC0) prev = prev ++ L.map (MixedLayeredCircuit.evalGate prev) := by
  have hgen : ∀ (l : List (Bool × List ℕ)) (acc : List Bool),
      prev.length ≤ acc.length → (∀ i < prev.length, OracleCircuit.lookup acc i = OracleCircuit.lookup prev i) →
      (∀ g ∈ l, ∀ s ∈ g.2, s < prev.length) → ac0EvalGates w (l.map MixedLayeredCircuit.gateToAC0) acc =
        acc ++ l.map (MixedLayeredCircuit.evalGate prev) := fun l => by
    induction l with
    | nil => intro acc _ _ _; simp [ac0EvalGates]
    | cons g l ih =>
        intro acc hlen hpref hv; unfold ac0EvalGates
        rw [List.map_cons, List.foldl_cons]; have hg := hv g (List.mem_cons_self ..)
        have hval : (MixedLayeredCircuit.gateToAC0 g).eval w acc = MixedLayeredCircuit.evalGate prev g := by
          rcases g with ⟨isAnd, srcs⟩; cases isAnd
          · simp only [MixedLayeredCircuit.gateToAC0, MixedLayeredCircuit.evalGate,
              Bool.false_eq_true, ↓reduceIte, AC0GateOp.eval]
            rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
            exact ⟨fun ⟨s, hs, ht⟩ => ⟨s, hs, by rwa [← hpref s (hg s hs)]⟩,
              fun ⟨s, hs, ht⟩ => ⟨s, hs, by rwa [hpref s (hg s hs)]⟩⟩
          · simp only [MixedLayeredCircuit.gateToAC0, MixedLayeredCircuit.evalGate,
              ↓reduceIte, AC0GateOp.eval]
            rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
            exact ⟨fun h s hs => by rw [← hpref s (hg s hs)]; exact h s hs,
              fun h s hs => by rw [hpref s (hg s hs)]; exact h s hs⟩
        rw [hval]
        have hrec := ih (acc ++ [MixedLayeredCircuit.evalGate prev g])
          (by rw [List.length_append]; omega)
          (fun i hi => by
            have hlt : i < acc.length := lt_of_lt_of_le hi hlen; dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_append_left hlt]; exact hpref i hi)
          (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))
        dsimp only [ac0EvalGates] at hrec; rw [hrec, List.append_assoc, List.singleton_append, List.map_cons]
  exact hgen L prev le_rfl (fun _ _ => rfl) hvalid
private theorem mixed_ac0EvalGates_base (w : Word) (n : ℕ) :
    ac0EvalGates w ((List.range n).map AC0GateOp.input ++ (List.range n).map AC0GateOp.neg) [] =
      (List.range n).map (OracleCircuit.lookup w) ++ (List.range n).map (fun i => !(OracleCircuit.lookup w i)) := by
  have hpos : ∀ m : ℕ, ac0EvalGates w ((List.range m).map AC0GateOp.input) [] =
      (List.range m).map (OracleCircuit.lookup w) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_append, List.map_singleton]
        unfold ac0EvalGates at ih ⊢; rw [List.foldl_append, ih]; simp [AC0GateOp.eval]
  unfold ac0EvalGates; rw [List.foldl_append]
  have hpos' : ((List.range n).map AC0GateOp.input).foldl (fun acc g => acc ++ [g.eval w acc]) [] =
      (List.range n).map (OracleCircuit.lookup w) := hpos n
  rw [hpos']
  have hneg : ∀ m : ℕ, m ≤ n →
      ((List.range m).map AC0GateOp.neg).foldl (fun acc g => acc ++ [g.eval w acc])
        ((List.range n).map (OracleCircuit.lookup w)) =
      (List.range n).map (OracleCircuit.lookup w) ++
        (List.range m).map (fun i => !(OracleCircuit.lookup w i)) := fun m => by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton, List.foldl_append, ih (by omega), ← List.append_assoc]
        dsimp only [List.foldl_cons, List.foldl_nil, AC0GateOp.eval]; congr 2; congr 1
        have hlt : m < ((List.range n).map (OracleCircuit.lookup w)).length := by simp; omega
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.getElem_map, List.getElem_range]
        rfl
  exact hneg n le_rfl
/-- Exact lowering specification of `MixedLayeredCircuit.toAC0Circuit`: preserves `varCount`, `WellFormed`,
`mod3`-freedom, `depth ≤ C.layers.length`, exact gate count, and functional equivalence on every input word. -/
theorem MixedLayeredCircuit.toAC0Circuit_spec (C : MixedLayeredCircuit) (hV : C.Valid) :
    C.toAC0Circuit.varCount = C.varCount ∧ C.toAC0Circuit.WellFormed ∧
    (∀ g ∈ C.toAC0Circuit.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧ C.toAC0Circuit.depth ≤ C.layers.length ∧
    C.toAC0Circuit.gates.length = MixedLayeredCircuit.wiresAfter (2 * C.varCount) C.layers ∧
    ∀ w : Word, C.toAC0Circuit.eval w = C.eval w := by
  have hbase_len : (C.evalBase (List.replicate C.varCount false)).length = 2 * C.varCount := by
    simp [MixedLayeredCircuit.evalBase]; omega
  have hgates_len : C.toAC0Circuit.gates.length = MixedLayeredCircuit.wiresAfter (2 * C.varCount) C.layers := by
    dsimp only [MixedLayeredCircuit.toAC0Circuit]
    rw [List.length_append, List.length_append, List.length_map, List.length_range,
      List.length_map, List.length_range, mixed_wiresAfter_eq]
    omega
  have hwf : C.toAC0Circuit.WellFormed := by
    let posGates := (List.range C.varCount).map AC0GateOp.input
    let negGates := (List.range C.varCount).map AC0GateOp.neg
    let layGates := C.layers.flatMap fun L => L.map MixedLayeredCircuit.gateToAC0
    have hlen_base : (posGates ++ negGates).length = 2 * C.varCount := by dsimp only [posGates, negGates]; simp; omega
    refine ⟨by rw [hgates_len]; exact hV.2, fun idx => ?_⟩
    let allGates := posGates ++ negGates ++ layGates; have hidx : idx.val < allGates.length := idx.isLt
    change (allGates[idx.val]'hidx).valid C.varCount idx.val = true; by_cases h1 : idx.val < C.varCount
    · have hget : allGates[idx.val]'hidx = AC0GateOp.input idx.val := by
        dsimp only [allGates]
        rw [List.getElem_append_left (by rw [hlen_base]; omega),
          List.getElem_append_left (by dsimp only [posGates]; simp; exact h1)]
        simp [posGates]
      rw [hget]; simp [AC0GateOp.valid, h1]
    · by_cases h2 : idx.val < 2 * C.varCount
      · have hget : allGates[idx.val]'hidx = AC0GateOp.neg (idx.val - C.varCount) := by
          dsimp only [allGates]
          rw [List.getElem_append_left (by rw [hlen_base]; exact h2),
            List.getElem_append_right (by dsimp only [posGates]; simp; omega)]
          simp [posGates, negGates]
        rw [hget]; simp only [AC0GateOp.valid, decide_eq_true_eq]; omega
      · have hlay_wf : ∀ (ls : List (List (Bool × List ℕ))) (w : ℕ),
            MixedLayeredCircuit.LayersValid w ls →
            ∀ (k : ℕ) (hk : k < (ls.flatMap fun L => L.map MixedLayeredCircuit.gateToAC0).length),
              let flat := ls.flatMap fun L => L.map MixedLayeredCircuit.gateToAC0
              (flat[k]'hk).valid C.varCount (w + k) = true := fun ls => by
          induction ls with
          | nil => intro _ _ k hk; simp at hk
          | cons L ls ih =>
              intro w ⟨hL, hls⟩ k hk; dsimp only
              simp only [List.flatMap_cons] at hk ⊢; by_cases hkL : k < (L.map MixedLayeredCircuit.gateToAC0).length
              · rw [List.getElem_append_left hkL, List.getElem_map]
                have hmem : L[k]'(by simpa using hkL) ∈ L := List.getElem_mem _; have hg := hL _ hmem
                cases hpol : (L[k]'(by simpa using hkL)).1 <;>
                  simp only [MixedLayeredCircuit.gateToAC0, hpol, Bool.false_eq_true, ↓reduceIte,
                    AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] <;>
                  exact fun s hs => lt_of_lt_of_le (hg s hs) (Nat.le_add_right w k)
              · rw [List.getElem_append_right (by omega)]
                have hk' : k - (L.map MixedLayeredCircuit.gateToAC0).length <
                    (ls.flatMap fun L => L.map MixedLayeredCircuit.gateToAC0).length := by
                  rw [List.length_append] at hk; omega
                have hrec := ih (w + L.length) hls (k - (L.map MixedLayeredCircuit.gateToAC0).length) hk'
                have hidx_eq : w + L.length + (k - (L.map MixedLayeredCircuit.gateToAC0).length) = w + k := by
                  rw [List.length_map] at hkL ⊢; omega
                rwa [hidx_eq] at hrec
        dsimp only [allGates]; rw [List.getElem_append_right (by rw [hlen_base]; omega)]
        have hk : idx.val - 2 * C.varCount < layGates.length := by rw [List.length_append, hlen_base] at hidx; omega
        have hrec := hlay_wf C.layers (2 * C.varCount) hV.1 (idx.val - 2 * C.varCount) hk
        have heq : 2 * C.varCount + (idx.val - 2 * C.varCount) = idx.val := by omega
        simpa only [hlen_base, heq] using hrec
  have hnomod : ∀ g ∈ C.toAC0Circuit.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs := by
    intro g hg srcs; dsimp only [MixedLayeredCircuit.toAC0Circuit] at hg
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hg
    rcases hg with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨L, _, g', _, rfl⟩
    · exact fun h => by cases h
    · exact fun h => by cases h
    · dsimp only [MixedLayeredCircuit.gateToAC0]; cases g'.1 <;> exact fun h => by cases h
  have hdepth : C.toAC0Circuit.depth ≤ C.layers.length := by
    have hfold_base : ∀ (gs : List AC0GateOp) (ds : List ℕ),
        (∀ d ∈ ds, d = 0) → (∀ g ∈ gs, (∃ i, g = AC0GateOp.input i) ∨ (∃ i, g = AC0GateOp.neg i)) →
        ∀ d ∈ gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds, d = 0 := fun gs => by
      induction gs with
      | nil => intro ds hds _ d hd; exact hds d hd
      | cons g gs ih =>
          intro ds hds hgs d hd; rw [List.foldl_cons] at hd
          refine ih _ (fun x hx => ?_) (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) d hd
          simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl
          · exact hds x hx
          · rcases hgs g (List.mem_cons_self ..) with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · rfl
            · dsimp only [ac0GateDepth, List.getD]; cases hopt : ds[i]? with
              | none => rfl
              | some v => exact hds v (List.mem_of_getElem? hopt)
    have hfold_len : ∀ (gs : List AC0GateOp) (ds : List ℕ),
        (gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + gs.length := fun gs => by
      induction gs with
      | nil => intro ds; simp
      | cons g gs ih => intro ds; rw [List.foldl_cons, ih, List.length_append]; simp; omega
    have hfold_layer : ∀ (L : List (Bool × List ℕ)) (ds : List ℕ) (k : ℕ),
        (∀ d ∈ ds, d ≤ k) → (∀ g ∈ L, ∀ s ∈ g.2, s < ds.length) →
        ∀ d ∈ (L.map MixedLayeredCircuit.gateToAC0).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds,
          d ≤ k + 1 := fun L ds k hds hvalid => by
      have hgen : ∀ (l : List (Bool × List ℕ)) (acc : List ℕ),
          ds.length ≤ acc.length → (∀ i < ds.length, acc.getD i 0 ≤ k) →
          (∀ d ∈ acc, d ≤ k + 1) → (∀ g ∈ l, ∀ s ∈ g.2, s < ds.length) →
          ∀ d ∈ (l.map MixedLayeredCircuit.gateToAC0).foldl (fun a g => a ++ [ac0GateDepth a g]) acc,
            d ≤ k + 1 := fun l => by
        induction l with
        | nil => intro acc _ _ hacc _ d hd; exact hacc d hd
        | cons g l ih =>
            intro acc hlen hpref hacc hv d hd; rw [List.map_cons, List.foldl_cons] at hd
            have hg := hv g (List.mem_cons_self ..)
            have hgd : ac0GateDepth acc (MixedLayeredCircuit.gateToAC0 g) ≤ k + 1 := by
              have hmax : ∀ (srcs : List ℕ), (∀ s ∈ srcs, s < ds.length) →
                  srcs.foldl (fun m s => max m (acc.getD s 0)) 0 ≤ k := fun srcs hs => by
                have haux : ∀ (l' : List ℕ) (m : ℕ), m ≤ k → (∀ s ∈ l', s < ds.length) →
                    l'.foldl (fun a s => max a (acc.getD s 0)) m ≤ k := fun l' => by
                  induction l' with
                  | nil => intro m hm _; exact hm
                  | cons s l' ih' =>
                      intro m hm hs'; rw [List.foldl_cons]
                      exact ih' _ (max_le hm (hpref s (hs' s (List.mem_cons_self ..))))
                        (fun s' hs'' => hs' s' (List.mem_cons_of_mem _ hs''))
                exact haux srcs 0 (Nat.zero_le k) hs
              cases hpol : g.1 <;>
                simp only [MixedLayeredCircuit.gateToAC0, hpol, Bool.false_eq_true, ↓reduceIte, ac0GateDepth] <;>
                (have := hmax g.2 hg; omega)
            refine ih (acc ++ [ac0GateDepth acc (MixedLayeredCircuit.gateToAC0 g)])
              (by rw [List.length_append]; omega)
              (fun i hi => by
                have hlt : i < acc.length := lt_of_lt_of_le hi hlen
                have hget : (acc ++ [ac0GateDepth acc (MixedLayeredCircuit.gateToAC0 g)]).getD i 0 = acc.getD i 0 := by
                  simp only [List.getD, List.getElem?_append_left hlt]
                rw [hget]; exact hpref i hi)
              (fun x hx => by
                simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl
                · exact hacc x hx
                · exact hgd)
              (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')) d hd
      exact hgen L ds le_rfl (fun i hi => by
        simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hds _ (List.getElem_mem hi)) (fun d hd => le_trans (hds d hd) (Nat.le_succ k)) hvalid
    have hfold_layers : ∀ (ls : List (List (Bool × List ℕ))) (ds : List ℕ) (k : ℕ),
        (∀ d ∈ ds, d ≤ k) → MixedLayeredCircuit.LayersValid ds.length ls →
        ∀ d ∈ (ls.flatMap fun L => L.map MixedLayeredCircuit.gateToAC0).foldl
            (fun acc g => acc ++ [ac0GateDepth acc g]) ds, d ≤ k + ls.length := fun ls => by
      induction ls with
      | nil => intro ds k hds _ d hd; simpa using hds d hd
      | cons L ls ih =>
          intro ds k hds ⟨hL, hls⟩ d hd; rw [List.flatMap_cons, List.foldl_append] at hd
          have h1 := hfold_layer L ds k hds hL
          have hlen : ((L.map MixedLayeredCircuit.gateToAC0).foldl
              (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + L.length := by
            rw [hfold_len, List.length_map]
          have hls' : MixedLayeredCircuit.LayersValid
              ((L.map MixedLayeredCircuit.gateToAC0).foldl
                (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length ls := by rwa [hlen]
          have h2 := ih _ (k + 1) h1 hls' d hd; simp only [List.length_cons]; omega
    dsimp only [AC0Circuit.depth, MixedLayeredCircuit.toAC0Circuit, ac0Depths]; rw [List.foldl_append]
    set baseDs := ((List.range C.varCount).map AC0GateOp.input ++
      (List.range C.varCount).map AC0GateOp.neg).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) []
    have hbase0 : ∀ d ∈ baseDs, d = 0 := hfold_base _ [] (fun _ h => nomatch h) fun g hg => by
      simp only [List.mem_append, List.mem_map] at hg; rcases hg with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    have hbase_len_ds : baseDs.length = 2 * C.varCount := by
      dsimp only [baseDs]; rw [hfold_len, List.length_nil, zero_add, List.length_append,
        List.length_map, List.length_map, List.length_range]; omega
    have hall := hfold_layers C.layers baseDs 0 (fun d hd => by rw [hbase0 d hd]) (by rw [hbase_len_ds]; exact hV.1)
    have hmax_le : ∀ (l : List ℕ) (m : ℕ), m ≤ C.layers.length → (∀ x ∈ l, x ≤ C.layers.length) →
        l.foldl max m ≤ C.layers.length := fun l => by
      induction l with
      | nil => intro m hm _; exact hm
      | cons x l ih =>
          intro m hm hl; rw [List.foldl_cons]
          exact ih _ (max_le hm (hl x (List.mem_cons_self ..))) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact hmax_le _ 0 (Nat.zero_le _) fun d hd => by simpa using hall d hd
  have heval : ∀ w : Word, C.toAC0Circuit.eval w = C.eval w := fun w => by
    dsimp only [AC0Circuit.eval, MixedLayeredCircuit.toAC0Circuit, MixedLayeredCircuit.eval]; congr 1
    unfold ac0EvalGates; rw [List.foldl_append]
    have hbase : ((List.range C.varCount).map AC0GateOp.input ++
        (List.range C.varCount).map AC0GateOp.neg).foldl (fun acc g => acc ++ [g.eval w acc]) [] =
        C.evalBase w := mixed_ac0EvalGates_base w C.varCount
    rw [hbase]
    have hlay : ∀ (ls : List (List (Bool × List ℕ))) (prev : List Bool),
        MixedLayeredCircuit.LayersValid prev.length ls →
        ac0EvalGates w (ls.flatMap fun L => L.map MixedLayeredCircuit.gateToAC0) prev =
          MixedLayeredCircuit.evalLayers prev ls := fun ls => by
      induction ls with
      | nil => intro prev _; rfl
      | cons L ls ih =>
          intro prev ⟨hL, hls⟩; unfold ac0EvalGates; rw [List.flatMap_cons, List.foldl_append]
          have h1 : ac0EvalGates w (L.map MixedLayeredCircuit.gateToAC0) prev =
              prev ++ L.map (MixedLayeredCircuit.evalGate prev) := mixed_ac0EvalGates_layer w L prev hL
          dsimp only [ac0EvalGates] at h1; rw [h1]
          have hlen : (prev ++ L.map (MixedLayeredCircuit.evalGate prev)).length = prev.length + L.length := by simp
          exact ih _ (by rwa [hlen])
    have hbase_len_w : (C.evalBase w).length = 2 * C.varCount := by simp [MixedLayeredCircuit.evalBase]; omega
    exact hlay C.layers (C.evalBase w) (by rw [hbase_len_w]; exact hV.1)
  exact ⟨rfl, hwf, hnomod, hdepth, hgates_len, heval⟩
/-- Lift a `LayeredCircuit` with `C.negated = true` into a `MixedLayeredCircuit` preserving exact `varCount`, layer
count, bottom fan-in, wire count, and evaluation. -/
def layeredToMixed (C : LayeredCircuit) : MixedLayeredCircuit :=
  { varCount := C.varCount
    layers := C.layers.map fun L => L.2.map fun srcs => (L.1, srcs)
    output := C.output }
/-- Specification of `layeredToMixed` when `C.negated = true`. -/
theorem layeredToMixed_spec (C : LayeredCircuit) (hneg : C.negated = true) (hV : C.Valid) :
    (layeredToMixed C).varCount = C.varCount ∧ (layeredToMixed C).layers.length = C.layers.length ∧
    (layeredToMixed C).Valid ∧ (layeredToMixed C).bottomFanIn = C.bottomFanIn ∧
    MixedLayeredCircuit.wiresAfter (2 * C.varCount) (layeredToMixed C).layers =
      LayeredCircuit.wiresAfter C.baseWires C.layers ∧
    ∀ w : Word, (layeredToMixed C).eval w = C.eval w := by
  have hbw : C.baseWires = 2 * C.varCount := by simp [LayeredCircuit.baseWires, hneg]
  have hw : ∀ (w : ℕ) (ls : List (Bool × List (List ℕ))),
      MixedLayeredCircuit.wiresAfter w (ls.map fun L => L.2.map fun srcs => (L.1, srcs)) =
        LayeredCircuit.wiresAfter w ls := fun w ls => by
    induction ls generalizing w with
    | nil => rfl
    | cons L ls ih => simp [MixedLayeredCircuit.wiresAfter, LayeredCircuit.wiresAfter, ih]
  have hlv : ∀ (w : ℕ) (ls : List (Bool × List (List ℕ))),
      LayeredCircuit.LayersValid w ls →
      MixedLayeredCircuit.LayersValid w (ls.map fun L => L.2.map fun srcs => (L.1, srcs)) := fun w ls => by
    induction ls generalizing w with
    | nil => intro _; trivial
    | cons L ls ih =>
        intro ⟨hL, hls⟩
        refine ⟨fun g hg s hs => ?_, by simpa using ih (w + L.2.length) hls⟩
        simp only [List.mem_map] at hg; obtain ⟨srcs, hsrcs, rfl⟩ := hg; exact hL srcs hsrcs s hs
  have hbf : (layeredToMixed C).bottomFanIn = C.bottomFanIn := by
    cases hL : C.layers with
    | nil => simp [layeredToMixed, MixedLayeredCircuit.bottomFanIn, LayeredCircuit.bottomFanIn, hL]
    | cons L0 rest =>
        simp only [layeredToMixed, MixedLayeredCircuit.bottomFanIn, LayeredCircuit.bottomFanIn, hL, List.map_cons]
        have hfold : ∀ (l : List (List ℕ)) (a : ℕ),
            (l.map fun srcs => (L0.1, srcs)).foldl (fun acc g => max acc g.2.length) a =
              l.foldl (fun acc srcs => max acc srcs.length) a := fun l => by
          induction l with
          | nil => intro _; rfl
          | cons s l ih => intro a; simp [ih]
        exact hfold L0.2 0
  have heval : ∀ w : Word, (layeredToMixed C).eval w = C.eval w := fun w => by
    dsimp only [MixedLayeredCircuit.eval, LayeredCircuit.eval]; congr 1
    have hbase : (layeredToMixed C).evalBase w = C.evalBase w := by
      simp [layeredToMixed, MixedLayeredCircuit.evalBase, LayeredCircuit.evalBase, hneg]
    rw [hbase]; dsimp only [layeredToMixed]
    have hlay : ∀ (prev : List Bool) (ls : List (Bool × List (List ℕ))),
        MixedLayeredCircuit.evalLayers prev (ls.map fun L => L.2.map fun srcs => (L.1, srcs)) =
          LayeredCircuit.evalLayers prev ls := fun prev ls => by
      induction ls generalizing prev with
      | nil => rfl
      | cons L ls ih =>
          simp only [List.map_cons, MixedLayeredCircuit.evalLayers, LayeredCircuit.evalLayers, List.map_map]
          have hmap : (L.2.map (MixedLayeredCircuit.evalGate prev ∘ fun srcs => (L.1, srcs))) =
              L.2.map (fun srcs => if L.1 then srcs.all (OracleCircuit.lookup prev)
                else srcs.any (OracleCircuit.lookup prev)) := by
            refine List.map_congr_left fun _ _ => rfl
          rw [hmap, ih]
    exact hlay (C.evalBase w) C.layers
  refine ⟨rfl, List.length_map .., ?_, hbf, by dsimp only [layeredToMixed]; rw [hw, ← hbw], heval⟩
  dsimp only [MixedLayeredCircuit.Valid, layeredToMixed]
  exact ⟨hlv _ _ (by rw [← hbw]; exact hV.1), by rw [hw, ← hbw]; exact hV.2⟩
/-- Depth-`0` dictator `MixedLayeredCircuit` on `n ≥ 1` variables computing `x ↦ x 0`. -/
def MixedLayeredCircuit.dictator (n : ℕ) : MixedLayeredCircuit := { varCount := n, layers := [], output := 0 }
/-- Specification of `MixedLayeredCircuit.dictator`. -/
theorem MixedLayeredCircuit.dictator_spec {n : ℕ} (hn : 1 ≤ n) :
    (MixedLayeredCircuit.dictator n).varCount = n ∧ (MixedLayeredCircuit.dictator n).layers.length = 0 ∧
    (MixedLayeredCircuit.dictator n).Valid ∧ (MixedLayeredCircuit.dictator n).bottomFanIn = 0 ∧
    MixedLayeredCircuit.wiresAfter (2 * n) (MixedLayeredCircuit.dictator n).layers = 2 * n ∧
    ∀ x : Fin n → Bool, (MixedLayeredCircuit.dictator n).eval (List.ofFn x) = x ⟨0, hn⟩ := by
  refine ⟨rfl, rfl, ⟨trivial, by simp [MixedLayeredCircuit.dictator, MixedLayeredCircuit.wiresAfter]; omega⟩,
    rfl, rfl, fun x => ?_⟩
  simp only [MixedLayeredCircuit.dictator, MixedLayeredCircuit.eval, MixedLayeredCircuit.evalLayers,
    MixedLayeredCircuit.evalBase, OracleCircuit.lookup]
  rw [List.getElem?_append_left (by simp; exact hn), List.getElem?_eq_getElem (by simp; exact hn),
    Option.getD_some, List.getElem_map, List.getElem_range]
  exact lookup_ofFn x 0 hn
/-- Depth-`3` bottom-alternating dictator `MixedLayeredCircuit` on `n ≥ 1` variables computing `x ↦ x 0` (used for
small-`N` base cases in Corollary 5.21 while maintaining `IsBottomAlternating`). -/
def MixedLayeredCircuit.dictatorAlt (n : ℕ) : MixedLayeredCircuit :=
  { varCount := n
    layers := [[(true, [0])], [(false, [2 * n])], [(true, [2 * n + 1])]]
    output := 2 * n + 2 }
/-- Specification of `MixedLayeredCircuit.dictatorAlt`. -/
theorem MixedLayeredCircuit.dictatorAlt_spec {n : ℕ} (hn : 1 ≤ n) :
    (MixedLayeredCircuit.dictatorAlt n).varCount = n ∧ (MixedLayeredCircuit.dictatorAlt n).layers.length = 3 ∧
    (MixedLayeredCircuit.dictatorAlt n).IsBottomAlternating ∧ (MixedLayeredCircuit.dictatorAlt n).bottomFanIn = 1 ∧
    MixedLayeredCircuit.wiresAfter (2 * n) (MixedLayeredCircuit.dictatorAlt n).layers = 2 * n + 3 ∧
    ∀ x : Fin n → Bool, (MixedLayeredCircuit.dictatorAlt n).eval (List.ofFn x) = x ⟨0, hn⟩ := by
  have hV : (MixedLayeredCircuit.dictatorAlt n).Valid := by
    refine ⟨⟨?_, ?_, ?_, trivial⟩, ?_⟩
    · intro g hg s hs; simp at hg; subst hg; simp at hs; subst hs; dsimp only [MixedLayeredCircuit.dictatorAlt]; omega
    · intro g hg s hs; simp at hg; subst hg; simp at hs; subst hs
      simp only [MixedLayeredCircuit.dictatorAlt, List.length_singleton]; omega
    · intro g hg s hs; simp at hg; subst hg; simp at hs; subst hs
      simp only [MixedLayeredCircuit.dictatorAlt, List.length_singleton]; omega
    · simp [MixedLayeredCircuit.dictatorAlt, MixedLayeredCircuit.wiresAfter]
  have hAlt : (MixedLayeredCircuit.dictatorAlt n).IsBottomAlternating := by
    refine ⟨hV, ⟨fun g hg s hs => ?_, fun L hL g hg s hs => ?_,
      by simp only [MixedLayeredCircuit.dictatorAlt, List.length_singleton]; omega⟩⟩
    · simp at hg; subst hg; simp at hs; subst hs
      exact ⟨le_rfl, ⟨by simp [MixedLayeredCircuit.dictatorAlt], by simp [MixedLayeredCircuit.dictatorAlt]⟩⟩
    · simp at hL; subst hL; simp at hg; subst hg; simp at hs; subst hs
      simp only [MixedLayeredCircuit.dictatorAlt, List.length_singleton]; omega
  refine ⟨rfl, rfl, hAlt, by simp [MixedLayeredCircuit.dictatorAlt, MixedLayeredCircuit.bottomFanIn],
    by simp [MixedLayeredCircuit.dictatorAlt, MixedLayeredCircuit.wiresAfter], fun x => ?_⟩
  let base := (MixedLayeredCircuit.dictatorAlt n).evalBase (List.ofFn x)
  have h0 : OracleCircuit.lookup base 0 = x ⟨0, hn⟩ := by
    simp only [base, MixedLayeredCircuit.dictatorAlt, MixedLayeredCircuit.evalBase, OracleCircuit.lookup]
    rw [List.getElem?_append_left (by simp; exact hn), List.getElem?_eq_getElem (by simp; exact hn),
      Option.getD_some, List.getElem_map, List.getElem_range]
    exact lookup_ofFn x 0 hn
  have hlen : base.length = 2 * n := by
    simp [base, MixedLayeredCircuit.dictatorAlt, MixedLayeredCircuit.evalBase]; omega
  dsimp only [MixedLayeredCircuit.eval, MixedLayeredCircuit.evalLayers, MixedLayeredCircuit.dictatorAlt]
  change OracleCircuit.lookup (((base ++ [MixedLayeredCircuit.evalGate base (true, [0])]) ++
      [MixedLayeredCircuit.evalGate (base ++ [MixedLayeredCircuit.evalGate base (true, [0])]) (false, [2 * n])]) ++
      [MixedLayeredCircuit.evalGate ((base ++ [MixedLayeredCircuit.evalGate base (true, [0])]) ++
        [MixedLayeredCircuit.evalGate (base ++ [MixedLayeredCircuit.evalGate base (true, [0])]) (false, [2 * n])])
        (true, [2 * n + 1])]) (2 * n + 2) = x ⟨0, hn⟩
  simp only [MixedLayeredCircuit.evalGate, ↓reduceIte, Bool.false_eq_true,
    List.all_cons, List.all_nil, Bool.and_true, List.any_cons, List.any_nil, Bool.or_false, h0]
  let s1 := base ++ [x ⟨0, hn⟩]
  have hl1 : s1.length = 2 * n + 1 := by dsimp only [s1]; rw [List.length_append, hlen]; rfl
  have hget1 : OracleCircuit.lookup s1 (2 * n) = x ⟨0, hn⟩ := by
    dsimp only [s1, OracleCircuit.lookup]; rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
  change OracleCircuit.lookup ((s1 ++ [OracleCircuit.lookup s1 (2 * n)]) ++
      [OracleCircuit.lookup (s1 ++ [OracleCircuit.lookup s1 (2 * n)]) (2 * n + 1)]) (2 * n + 2) = x ⟨0, hn⟩
  rw [hget1]; let s2 := s1 ++ [x ⟨0, hn⟩]
  have hl2 : s2.length = 2 * n + 2 := by dsimp only [s2]; rw [List.length_append, hl1]; rfl
  have hget2 : OracleCircuit.lookup s2 (2 * n + 1) = x ⟨0, hn⟩ := by
    dsimp only [s2, OracleCircuit.lookup]; rw [List.getElem?_append_right (by omega), hl1, Nat.sub_self]; rfl
  change OracleCircuit.lookup (s2 ++ [OracleCircuit.lookup s2 (2 * n + 1)]) (2 * n + 2) = x ⟨0, hn⟩; rw [hget2]
  dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_right (by omega), hl2, Nat.sub_self]; rfl
/-- Helper: shifting all wire references in a sequence of mixed layers by `off` when the prefix `pref` of length
`off` is followed by `C_base` yields `pref ++ evalLayers C_base ls`. -/
private theorem evalLayers_shift (pref init : List Bool) (ls : List (List (Bool × List ℕ)))
    (hvalid : MixedLayeredCircuit.LayersValid init.length ls) :
    MixedLayeredCircuit.evalLayers (pref ++ init)
      (ls.map fun L => L.map fun g => (g.1, g.2.map (· + pref.length))) =
      pref ++ MixedLayeredCircuit.evalLayers init ls := by
  induction ls generalizing init with
  | nil => rfl
  | cons L ls ih =>
      rcases hvalid with ⟨hL, hls⟩; simp only [List.map_cons, MixedLayeredCircuit.evalLayers]
      have hgate : (L.map fun g => (g.1, g.2.map (· + pref.length))).map
          (MixedLayeredCircuit.evalGate (pref ++ init)) =
          L.map (MixedLayeredCircuit.evalGate init) := by
        rw [List.map_map]; refine List.map_congr_left fun g hg => ?_; have hsrcs := hL g hg
        have hlu : ∀ s ∈ g.2, OracleCircuit.lookup (pref ++ init) (s + pref.length) =
            OracleCircuit.lookup init s := fun s hs => by
          dsimp only [OracleCircuit.lookup]
          rw [add_comm, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
        dsimp only [Function.comp_apply, MixedLayeredCircuit.evalGate]; cases g.1
        · simp only [Bool.false_eq_true, ↓reduceIte, List.any_map]
          rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
          exact ⟨fun ⟨s, hs, ht⟩ => ⟨s, hs, by dsimp only [Function.comp_apply] at ht; rwa [← hlu s hs]⟩,
            fun ⟨s, hs, ht⟩ => ⟨s, hs, by dsimp only [Function.comp_apply]; rwa [hlu s hs]⟩⟩
        · simp only [↓reduceIte, List.all_map]; rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          exact ⟨fun h s hs => by have := h s hs; dsimp only [Function.comp_apply] at this; rwa [← hlu s hs],
            fun h s hs => by dsimp only [Function.comp_apply]; rw [hlu s hs]; exact h s hs⟩
      rw [hgate, List.append_assoc]
      have hlen : (init ++ L.map (MixedLayeredCircuit.evalGate init)).length = init.length + L.length := by simp
      exact ih (init ++ L.map (MixedLayeredCircuit.evalGate init)) (by rwa [hlen])
/-- Helper: validity of shifted mixed layers. -/
private theorem layersValid_shift (off w : ℕ) (ls : List (List (Bool × List ℕ)))
    (hv : MixedLayeredCircuit.LayersValid w ls) :
    MixedLayeredCircuit.LayersValid (off + w) (ls.map fun L => L.map fun g => (g.1, g.2.map (· + off))) := by
  induction ls generalizing w with
  | nil => trivial
  | cons L ls ih =>
      rcases hv with ⟨hL, hls⟩; refine ⟨fun g hg s hs => ?_, ?_⟩
      · simp only [List.mem_map] at hg; obtain ⟨g0, hg0, rfl⟩ := hg; simp only [List.mem_map] at hs
        obtain ⟨s0, hs0, rfl⟩ := hs; have := hL g0 hg0 s0 hs0; omega
      · rw [List.length_map, add_assoc]; exact ih (w + L.length) hls
/-- Helper: wire count of shifted mixed layers. -/
private theorem wiresAfter_shift (off w : ℕ) (ls : List (List (Bool × List ℕ))) :
    MixedLayeredCircuit.wiresAfter (off + w)
      (ls.map fun L => L.map fun g => (g.1, g.2.map (· + off))) =
      off + MixedLayeredCircuit.wiresAfter w ls := by
  induction ls generalizing w with
  | nil => rfl
  | cons L ls ih =>
      simp only [List.map_cons, MixedLayeredCircuit.wiresAfter, List.length_map, add_assoc, ih]
/-- Helper: indexing into `(List.range θ).flatMap f` when every fiber `f t` has uniform length `k`. -/
private theorem flatMap_range_getElem {α : Type*} (θ k : ℕ) (f : ℕ → List α)
    (hlen : ∀ t < θ, (f t).length = k)
    (t ui : ℕ) (ht : t < θ) (hui : ui < k) (hidx : t * k + ui < ((List.range θ).flatMap f).length) :
    let flat := (List.range θ).flatMap f; let ft := f t
    flat[t * k + ui]'hidx = ft[ui]'(by rw [hlen t ht]; exact hui) := by
  induction θ with
  | zero => omega
  | succ θ ih =>
      have hrg : List.range (θ + 1) = List.range θ ++ [θ] := List.range_succ
      have hlen_pref : ((List.range θ).flatMap f).length = θ * k := by
        rw [List.length_flatMap]
        have hc : ((List.range θ).map fun i => (f i).length) = List.replicate θ k :=
          List.ext_getElem (by simp) fun i hi1 hi2 => by
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
            exact hlen i (by simp at hi1; omega)
        rw [hc, List.sum_replicate, smul_eq_mul]
      dsimp only; by_cases hlt : t < θ
      · have h1 : t * k + ui < ((List.range θ).flatMap f).length := by
          rw [hlen_pref]
          calc t * k + ui < t * k + k := Nat.add_lt_add_left hui _
            _ = (t + 1) * k := by ring
            _ ≤ θ * k := Nat.mul_le_mul_right k hlt
        have hrew : (List.range (θ + 1)).flatMap f = (List.range θ).flatMap f ++ f θ := by
          rw [hrg, List.flatMap_append, List.flatMap_singleton]
        simp only [hrew, List.getElem_append_left h1]; exact ih (fun i hi => hlen i (by omega)) hlt h1
      · have hteq : t = θ := (by omega); subst hteq
        have hrew : (List.range (t + 1)).flatMap f = (List.range t).flatMap f ++ f t := by
          rw [hrg, List.flatMap_append, List.flatMap_singleton]
        have hge : ((List.range t).flatMap f).length ≤ t * k + ui := by rw [hlen_pref]; omega
        simp only [hrew, List.getElem_append_right hge, hlen_pref, Nat.add_sub_cancel_left]
/-- Compose any `MixedLayeredCircuit` `C` (`C.varCount = n`) with the `n`-output Sherstov–Wu compressor map `H(X)_i
= ∀ j : Fin m, ∃ t : Fin θ, h i j (X t) = true` on `N ≥ θ * L` variables, producing a `MixedLayeredCircuit` of exact
depth `C.layers.length + 3`, `IsBottomAlternating`, bottom fan-in `≤ L`, and size `2 * N + 2 * θ * 2^L + 2 * n * m +
size(C)`. -/
noncomputable def composeMixedAndOrAnd {n m θ L N : ℕ}
    (C : MixedLayeredCircuit) (h : Fin n → Fin m → (Fin L → Bool) → Bool) : MixedLayeredCircuit :=
  let allU : List (Fin L → Bool) := (Finset.univ : Finset (Fin L → Bool)).toList
  let l0And : List (Bool × List ℕ) :=
    (List.range θ).flatMap fun t =>
      allU.map fun u =>
        (true, (List.range L).map fun j => if hj : j < L then if u ⟨j, hj⟩ then t * L + j else N + (t * L + j) else 0)
  let l0Or : List (Bool × List ℕ) :=
    (List.range θ).flatMap fun t =>
      allU.map fun u =>
        (false, (List.range L).map fun j => if hj : j < L then if u ⟨j, hj⟩ then N + (t * L + j) else t * L + j else 0)
  let l0 : List (Bool × List ℕ) := l0And ++ l0Or; let w0 := 2 * N
  let w1 := w0 + l0.length; let half0 := θ * allU.length
  let l1Or : List (Bool × List ℕ) :=
    (List.range (n * m)).map fun idx =>
      if hidx : idx < n * m then
        let p := finProdFinEquiv.symm (⟨idx, hidx⟩ : Fin (n * m))
        (false, (List.range θ).flatMap fun t =>
          (List.range allU.length).filterMap fun ui =>
            if hui : ui < allU.length then if h p.1 p.2 (allU[ui]'hui) then some (w0 + t * allU.length + ui) else none
            else none)
      else (false, [])
  let l1And : List (Bool × List ℕ) :=
    (List.range (n * m)).map fun idx =>
      if hidx : idx < n * m then
        let p := finProdFinEquiv.symm (⟨idx, hidx⟩ : Fin (n * m))
        (true, (List.range θ).flatMap fun t =>
          (List.range allU.length).filterMap fun ui =>
            if hui : ui < allU.length then
              if h p.1 p.2 (allU[ui]'hui) then some (w0 + half0 + t * allU.length + ui) else none
            else none)
      else (true, [])
  let l1 : List (Bool × List ℕ) := l1Or ++ l1And; let w2 := w1 + l1.length
  let l2And : List (Bool × List ℕ) :=
    (List.range n).map fun i =>
      if hi : i < n then
        (true, (List.range m).map fun j => if hj : j < m then w1 + (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)).val else w1)
      else (true, [])
  let l2Or : List (Bool × List ℕ) :=
    (List.range n).map fun i =>
      if hi : i < n then
        (false, (List.range m).map fun j =>
          if hj : j < m then w1 + n * m + (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)).val else w1)
      else (false, [])
  let l2 : List (Bool × List ℕ) := l2And ++ l2Or
  let rest := C.layers.map fun lay => lay.map fun g => (g.1, g.2.map (· + w2))
  { varCount := N
    layers := l0 :: l1 :: l2 :: rest
    output := C.output + w2 }
/-- Exact specification of `composeMixedAndOrAnd`: preserves validity and `IsBottomAlternating`, adds exact depth
`+3`, bounds bottom fan-in by `L`, bounds total wire count, and evaluates to `C.eval (List.ofFn (fun i => decide (∀
j, ∃ t, h i j (X t) = true)))`. -/
theorem composeMixedAndOrAnd_spec {n m θ L N : ℕ} (hN : θ * L ≤ N)
    (C : MixedLayeredCircuit) (hC_var : C.varCount = n) (hC_val : C.Valid) (h : Fin n → Fin m → (Fin L → Bool) → Bool) :
    let C' := composeMixedAndOrAnd (θ := θ) (N := N) C h
    C'.varCount = N ∧ C'.IsBottomAlternating ∧ C'.layers.length = C.layers.length + 3 ∧ C'.bottomFanIn ≤ L ∧
    MixedLayeredCircuit.wiresAfter (2 * N) C'.layers =
      2 * N + 2 * θ * 2 ^ L + 2 * n * m + MixedLayeredCircuit.wiresAfter (2 * n) C.layers ∧
    ∀ x : Fin N → Bool,
      let X : Fin θ → Fin L → Bool := fun t j => x ⟨t.val * L + j.val, lt_of_lt_of_le (mul_add_lt_mul t.isLt j.isLt) hN⟩
      C'.eval (List.ofFn x) =
        C.eval (List.ofFn fun i : Fin n => decide (∀ j : Fin m, ∃ t : Fin θ, h i j (X t) = true)) := by
  classical
  intro C'; let allU : List (Fin L → Bool) := (Finset.univ : Finset (Fin L → Bool)).toList
  have hallU_len : allU.length = 2 ^ L := by simp [allU]
  let l0AndRow (t : ℕ) : List (Bool × List ℕ) :=
    allU.map fun u =>
      (true, (List.range L).map fun j => if hj : j < L then if u ⟨j, hj⟩ then t * L + j else N + (t * L + j) else 0)
  let l0OrRow (t : ℕ) : List (Bool × List ℕ) :=
    allU.map fun u =>
      (false, (List.range L).map fun j => if hj : j < L then if u ⟨j, hj⟩ then N + (t * L + j) else t * L + j else 0)
  let l0And : List (Bool × List ℕ) := (List.range θ).flatMap l0AndRow
  let l0Or : List (Bool × List ℕ) := (List.range θ).flatMap l0OrRow; let l0 : List (Bool × List ℕ) := l0And ++ l0Or
  let w0 := 2 * N; let w1 := w0 + l0.length; let half0 := θ * allU.length
  have hl0And_len : l0And.length = half0 := by
    dsimp only [l0And, l0AndRow, half0]; rw [List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  have hl0Or_len : l0Or.length = half0 := by
    dsimp only [l0Or, l0OrRow, half0]; rw [List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  have hl0_len : l0.length = 2 * half0 := by dsimp only [l0]; rw [List.length_append, hl0And_len, hl0Or_len]; omega
  let l1Or : List (Bool × List ℕ) :=
    (List.range (n * m)).map fun idx =>
      if hidx : idx < n * m then
        let p := finProdFinEquiv.symm (⟨idx, hidx⟩ : Fin (n * m))
        (false, (List.range θ).flatMap fun t =>
          (List.range allU.length).filterMap fun ui =>
            if hui : ui < allU.length then if h p.1 p.2 (allU[ui]'hui) then some (w0 + t * allU.length + ui) else none
            else none)
      else (false, [])
  let l1And : List (Bool × List ℕ) :=
    (List.range (n * m)).map fun idx =>
      if hidx : idx < n * m then
        let p := finProdFinEquiv.symm (⟨idx, hidx⟩ : Fin (n * m))
        (true, (List.range θ).flatMap fun t =>
          (List.range allU.length).filterMap fun ui =>
            if hui : ui < allU.length then
              if h p.1 p.2 (allU[ui]'hui) then some (w0 + half0 + t * allU.length + ui) else none
            else none)
      else (true, [])
  let l1 : List (Bool × List ℕ) := l1Or ++ l1And; let w2 := w1 + l1.length
  let l2And : List (Bool × List ℕ) :=
    (List.range n).map fun i =>
      if hi : i < n then
        (true, (List.range m).map fun j => if hj : j < m then w1 + (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)).val else w1)
      else (true, [])
  let l2Or : List (Bool × List ℕ) :=
    (List.range n).map fun i =>
      if hi : i < n then
        (false, (List.range m).map fun j =>
          if hj : j < m then w1 + n * m + (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)).val else w1)
      else (false, [])
  let l2 : List (Bool × List ℕ) := l2And ++ l2Or
  have hl1_len : l1.length = 2 * (n * m) := by dsimp only [l1, l1Or, l1And]; simp; omega
  have hl2_len : l2.length = 2 * n := by dsimp only [l2, l2And, l2Or]; simp; omega
  -- Validity of layers 0, 1, 2, rest:
  have hl0_val : ∀ g ∈ l0, ∀ s ∈ g.2, s < 2 * N := by
    intro g hg s hs; simp only [l0, List.mem_append] at hg; rcases hg with hg | hg
    · simp only [l0And, l0AndRow, List.mem_flatMap, List.mem_range, List.mem_map] at hg; obtain ⟨t, ht, u, _, rfl⟩ := hg
      simp only [List.mem_map, List.mem_range] at hs; obtain ⟨j, hj, rfl⟩ := hs
      have htlj : t * L + j < N := lt_of_lt_of_le (mul_add_lt_mul ht hj) hN; simp only [hj, ↓reduceDIte]; split_ifs
      · exact lt_of_lt_of_le htlj (Nat.le_mul_of_pos_left N (by decide))
      · exact (Nat.add_lt_add_left htlj N).trans_eq (by ring)
    · simp only [l0Or, l0OrRow, List.mem_flatMap, List.mem_range, List.mem_map] at hg; obtain ⟨t, ht, u, _, rfl⟩ := hg
      simp only [List.mem_map, List.mem_range] at hs; obtain ⟨j, hj, rfl⟩ := hs
      have htlj : t * L + j < N := lt_of_lt_of_le (mul_add_lt_mul ht hj) hN; simp only [hj, ↓reduceDIte]; split_ifs
      · exact (Nat.add_lt_add_left htlj N).trans_eq (by ring)
      · exact lt_of_lt_of_le htlj (Nat.le_mul_of_pos_left N (by decide))
  have hl1_alt : ∀ g ∈ l1, ∀ s ∈ g.2, 2 * N ≤ s ∧ ∃ hs : s - 2 * N < l0.length, (l0[s - 2 * N]'hs).1 = !g.1 := by
    intro g hg s hs; simp only [l1, List.mem_append] at hg; rcases hg with hg | hg
    · simp only [l1Or, List.mem_map, List.mem_range] at hg; obtain ⟨idx, hidx, rfl⟩ := hg
      simp only [hidx, ↓reduceDIte, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hs ⊢
      obtain ⟨t, ht, ui, hui, hsome⟩ := hs; simp only [hui, ↓reduceDIte] at hsome; split_ifs at hsome with hh
      simp only [Option.some.injEq] at hsome; subst hsome
      have hlt_half : t * allU.length + ui < half0 := by
        dsimp only [half0]
        calc t * allU.length + ui < t * allU.length + allU.length := Nat.add_lt_add_left hui _
          _ = (t + 1) * allU.length := by ring
          _ ≤ θ * allU.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
      have hsub : w0 + t * allU.length + ui - 2 * N = t * allU.length + ui := (by dsimp only [w0]; omega); rw [hsub]
      have hs_lt : t * allU.length + ui < l0.length := by rw [hl0_len]; omega
      refine ⟨by dsimp only [w0]; omega, hs_lt, ?_⟩
      dsimp only [l0]; rw [List.getElem_append_left (by rw [hl0And_len]; exact hlt_half)]
      have hg0 := flatMap_range_getElem θ allU.length l0AndRow
        (fun _ _ => by dsimp only [l0AndRow]; exact List.length_map _) t ui ht hui
        (by change _ < l0And.length; rw [hl0And_len]; exact hlt_half)
      dsimp only [l0And]; rw [hg0]; dsimp only [l0AndRow]; rw [List.getElem_map]; rfl
    · simp only [l1And, List.mem_map, List.mem_range] at hg; obtain ⟨idx, hidx, rfl⟩ := hg
      simp only [hidx, ↓reduceDIte, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hs ⊢
      obtain ⟨t, ht, ui, hui, hsome⟩ := hs; simp only [hui, ↓reduceDIte] at hsome; split_ifs at hsome with hh
      simp only [Option.some.injEq] at hsome; subst hsome
      have hlt_half : t * allU.length + ui < half0 := by
        dsimp only [half0]
        calc t * allU.length + ui < t * allU.length + allU.length := Nat.add_lt_add_left hui _
          _ = (t + 1) * allU.length := by ring
          _ ≤ θ * allU.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
      have hsub : w0 + half0 + t * allU.length + ui - 2 * N = half0 + (t * allU.length + ui) := by
        dsimp only [w0]; omega
      rw [hsub]; have hs_lt : half0 + (t * allU.length + ui) < l0.length := (by rw [hl0_len]; omega)
      refine ⟨by dsimp only [w0]; omega, hs_lt, ?_⟩
      dsimp only [l0]; rw [List.getElem_append_right (by rw [hl0And_len]; omega)]
      have hidx_eq : half0 + (t * allU.length + ui) - l0And.length = t * allU.length + ui := by rw [hl0And_len]; omega
      have hg_eq : l0Or[half0 + (t * allU.length + ui) - l0And.length]'(by
          rw [hidx_eq, hl0Or_len]; exact hlt_half) =
          l0Or[t * allU.length + ui]'(by rw [hl0Or_len]; exact hlt_half) := by congr 1
      rw [hg_eq]
      have hg0 := flatMap_range_getElem θ allU.length l0OrRow
        (fun _ _ => by dsimp only [l0OrRow]; exact List.length_map _) t ui ht hui
        (by change _ < l0Or.length; rw [hl0Or_len]; exact hlt_half)
      dsimp only [l0Or]; rw [hg0]; dsimp only [l0OrRow]; rw [List.getElem_map]; rfl
  have hl1_val : ∀ g ∈ l1, ∀ s ∈ g.2, s < w1 := fun g hg s hs => by
    obtain ⟨hge, hlt, _⟩ := hl1_alt g hg s hs; dsimp only [w1, w0]; omega
  have hl2_val : ∀ g ∈ l2, ∀ s ∈ g.2, w1 ≤ s ∧ s < w2 := by
    intro g hg s hs; simp only [l2, List.mem_append] at hg; rcases hg with hg | hg
    · simp only [l2And, List.mem_map, List.mem_range] at hg; obtain ⟨i, hi, rfl⟩ := hg
      simp only [hi, ↓reduceDIte, List.mem_map, List.mem_range] at hs; obtain ⟨j, hj, rfl⟩ := hs
      simp only [hj, ↓reduceDIte]; have hlt := (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)).isLt
      dsimp only [w2]; rw [hl1_len]; omega
    · simp only [l2Or, List.mem_map, List.mem_range] at hg; obtain ⟨i, hi, rfl⟩ := hg
      simp only [hi, ↓reduceDIte, List.mem_map, List.mem_range] at hs; obtain ⟨j, hj, rfl⟩ := hs
      simp only [hj, ↓reduceDIte]; have hlt := (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)).isLt
      dsimp only [w2]; rw [hl1_len]; omega
  have hrest_val : MixedLayeredCircuit.LayersValid (w2 + l2.length)
      (C.layers.map fun lay => lay.map fun g => (g.1, g.2.map (· + w2))) := by
    rw [hl2_len, ← hC_var]; exact layersValid_shift w2 (2 * C.varCount) C.layers hC_val.1
  have hwires_eq : MixedLayeredCircuit.wiresAfter (2 * N) C'.layers =
      2 * N + 2 * θ * 2 ^ L + 2 * n * m + MixedLayeredCircuit.wiresAfter (2 * n) C.layers := by
    dsimp only [C', composeMixedAndOrAnd, MixedLayeredCircuit.wiresAfter]
    change MixedLayeredCircuit.wiresAfter (w2 + l2.length)
      (C.layers.map fun lay => lay.map fun g => (g.1, g.2.map (· + w2))) = _
    rw [hl2_len, wiresAfter_shift w2 (2 * n) C.layers]
    dsimp only [w2, w1, w0]; rw [hl0_len, hl1_len]; dsimp only [half0]; rw [hallU_len]; ring
  have hC'_val : C'.Valid := by
    refine ⟨⟨hl0_val, hl1_val, fun g hg s hs => (hl2_val g hg s hs).2, hrest_val⟩, ?_⟩
    change C.output + w2 < MixedLayeredCircuit.wiresAfter (2 * N) C'.layers; rw [hwires_eq]
    have hout : C.output < MixedLayeredCircuit.wiresAfter (2 * n) C.layers := by rw [← hC_var]; exact hC_val.2
    dsimp only [w2, w1, w0]; rw [hl0_len, hl1_len]; dsimp only [half0]; rw [hallU_len]; linarith
  have hC'_alt : C'.IsBottomAlternating := by
    refine ⟨hC'_val, ⟨hl1_alt, ?_, ?_⟩⟩
    · intro lay hlay g hg s hs; simp only [List.mem_cons] at hlay; rcases hlay with rfl | hlay
      · exact (hl2_val g hg s hs).1
      · simp only [List.mem_map] at hlay; obtain ⟨lay0, _, rfl⟩ := hlay; simp only [List.mem_map] at hg
        obtain ⟨g0, _, rfl⟩ := hg; simp only [List.mem_map] at hs
        obtain ⟨s0, _, rfl⟩ := hs; change 2 * N + l0.length ≤ s0 + w2; dsimp only [w2, w1, w0]; omega
    · change 2 * N + l0.length ≤ C.output + w2; dsimp only [w2, w1, w0]; omega
  have hbf : C'.bottomFanIn ≤ L := by
    dsimp only [C', composeMixedAndOrAnd, MixedLayeredCircuit.bottomFanIn]
    have hfold : ∀ (ls : List (Bool × List ℕ)) (a : ℕ), a ≤ L → (∀ g ∈ ls, g.2.length ≤ L) →
        ls.foldl (fun acc g => max acc g.2.length) a ≤ L := fun ls => by
      induction ls with
      | nil => intro a ha _; exact ha
      | cons g ls ih =>
          intro a ha hls; rw [List.foldl_cons]
          exact ih _ (max_le ha (hls g (List.mem_cons_self ..))) (fun g' hg' => hls g' (List.mem_cons_of_mem _ hg'))
    exact hfold l0 0 (Nat.zero_le L) fun g hg => by
      simp only [l0, l0And, l0Or, l0AndRow, l0OrRow, List.mem_append, List.mem_flatMap, List.mem_map] at hg
      rcases hg with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
  -- Functional evaluation:
  refine ⟨rfl, hC'_alt, by simp [C', composeMixedAndOrAnd], hbf, hwires_eq, fun x => ?_⟩
  intro X; let base := C'.evalBase (List.ofFn x)
  have hbase_len : base.length = 2 * N := by simp [base, C', composeMixedAndOrAnd, MixedLayeredCircuit.evalBase]; omega
  have hbase_pos : ∀ (r : ℕ) (hr : r < N), OracleCircuit.lookup base r = x ⟨r, hr⟩ := fun r hr => by
    simp only [base, C', composeMixedAndOrAnd, MixedLayeredCircuit.evalBase, OracleCircuit.lookup]
    rw [List.getElem?_append_left (by simp; exact hr), List.getElem?_eq_getElem (by simp; exact hr),
      Option.getD_some, List.getElem_map, List.getElem_range]
    exact lookup_ofFn x r hr
  have hbase_neg : ∀ (r : ℕ) (hr : r < N), OracleCircuit.lookup base (N + r) = !(x ⟨r, hr⟩) := fun r hr => by
    dsimp only [base, C', composeMixedAndOrAnd, MixedLayeredCircuit.evalBase, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by simp; exact hr), Option.getD_some, List.getElem_map, List.getElem_range]
    exact congrArg Bool.not (lookup_ofFn x r hr)
  let e0 := base ++ l0.map (MixedLayeredCircuit.evalGate base)
  have he0_len : e0.length = w1 := by dsimp only [e0, w1, w0]; rw [List.length_append, hbase_len, List.length_map]
  have he0_and : ∀ (t : Fin θ) (ui : ℕ) (hui : ui < allU.length),
      OracleCircuit.lookup e0 (w0 + t.val * allU.length + ui) = decide (X t = allU[ui]'hui) := fun t ui hui => by
    have hlt_half : t.val * allU.length + ui < half0 := by
      dsimp only [half0]
      calc t.val * allU.length + ui < t.val * allU.length + allU.length := Nat.add_lt_add_left hui _
        _ = (t.val + 1) * allU.length := by ring
        _ ≤ θ * allU.length := Nat.mul_le_mul_right _ t.isLt
    have hlt0 : t.val * allU.length + ui < l0.length := (by rw [hl0_len]; omega); dsimp only [e0, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [hbase_len]; dsimp only [w0]; omega), hbase_len]
    have hsub : w0 + t.val * allU.length + ui - 2 * N = t.val * allU.length + ui := by dsimp only [w0]; omega
    rw [hsub, List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt0), Option.getD_some, List.getElem_map]
    dsimp only [l0]; rw [List.getElem_append_left (by rw [hl0And_len]; exact hlt_half)]
    have hg0 := flatMap_range_getElem θ allU.length l0AndRow
      (fun _ _ => by dsimp only [l0AndRow]; exact List.length_map _) t.val ui t.isLt hui
      (by change _ < l0And.length; rw [hl0And_len]; exact hlt_half)
    dsimp only [l0And]; rw [hg0]; dsimp only [l0AndRow]; rw [List.getElem_map]
    simp only [MixedLayeredCircuit.evalGate, ↓reduceIte]; rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    constructor
    · intro hall; funext j; have hm := hall _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
      have htlj : t.val * L + j.val < N := lt_of_lt_of_le (mul_add_lt_mul t.isLt j.isLt) hN
      simp only [j.isLt, ↓reduceDIte] at hm; cases hu : (allU[ui]'hui) j
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        rw [hbase_neg _ htlj] at hm; simpa only [X, Bool.not_eq_true'] using hm
      · simp only [hu, ↓reduceIte] at hm; rw [hbase_pos _ htlj] at hm; exact hm
    · intro heq s hs; simp only [List.mem_map, List.mem_range] at hs; obtain ⟨j, hj, rfl⟩ := hs
      have htlj : t.val * L + j < N := lt_of_lt_of_le (mul_add_lt_mul t.isLt hj) hN; simp only [hj, ↓reduceDIte]
      have hj_eq : X t ⟨j, hj⟩ = (allU[ui]'hui) ⟨j, hj⟩ := congrFun heq ⟨j, hj⟩; cases hu : (allU[ui]'hui) ⟨j, hj⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hbase_neg _ htlj]; dsimp only [X] at hj_eq; rw [hj_eq, hu]; rfl
      · simp only [↓reduceIte]; rw [hbase_pos _ htlj]; dsimp only [X] at hj_eq; rw [hj_eq, hu]
  have he0_or : ∀ (t : Fin θ) (ui : ℕ) (hui : ui < allU.length),
      OracleCircuit.lookup e0 (w0 + half0 + t.val * allU.length + ui) = !(decide (X t = allU[ui]'hui)) :=
    fun t ui hui => by
      have hlt_half : t.val * allU.length + ui < half0 := by
        dsimp only [half0]
        calc t.val * allU.length + ui < t.val * allU.length + allU.length := Nat.add_lt_add_left hui _
          _ = (t.val + 1) * allU.length := by ring
          _ ≤ θ * allU.length := Nat.mul_le_mul_right _ t.isLt
      have hlt0 : half0 + (t.val * allU.length + ui) < l0.length := by rw [hl0_len]; omega
      dsimp only [e0, OracleCircuit.lookup]
      rw [List.getElem?_append_right (by rw [hbase_len]; dsimp only [w0]; omega), hbase_len]
      have hsub : w0 + half0 + t.val * allU.length + ui - 2 * N = half0 + (t.val * allU.length + ui) := by
        dsimp only [w0]; omega
      rw [hsub, List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt0), Option.getD_some, List.getElem_map]
      dsimp only [l0]; rw [List.getElem_append_right (by rw [hl0And_len]; omega)]
      have hidx_eq : half0 + (t.val * allU.length + ui) - l0And.length = t.val * allU.length + ui := by
        rw [hl0And_len]; omega
      have hg_eq : l0Or[half0 + (t.val * allU.length + ui) - l0And.length]'(by
          rw [hidx_eq, hl0Or_len]; exact hlt_half) =
          l0Or[t.val * allU.length + ui]'(by rw [hl0Or_len]; exact hlt_half) := by congr 1
      rw [hg_eq]
      have hg0 := flatMap_range_getElem θ allU.length l0OrRow
        (fun _ _ => by dsimp only [l0OrRow]; exact List.length_map _) t.val ui t.isLt hui
        (by change _ < l0Or.length; rw [hl0Or_len]; exact hlt_half)
      dsimp only [l0Or]; rw [hg0]; dsimp only [l0OrRow]; rw [List.getElem_map]
      simp only [MixedLayeredCircuit.evalGate, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.eq_iff_iff, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨s, hs, ht'⟩ heq; simp only [List.mem_map, List.mem_range] at hs; obtain ⟨j, hj, rfl⟩ := hs
        have htlj : t.val * L + j < N := lt_of_lt_of_le (mul_add_lt_mul t.isLt hj) hN
        simp only [hj, ↓reduceDIte] at ht'; have hj_eq : X t ⟨j, hj⟩ = (allU[ui]'hui) ⟨j, hj⟩ := congrFun heq ⟨j, hj⟩
        cases hu : (allU[ui]'hui) ⟨j, hj⟩
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at ht'
          rw [hbase_pos _ htlj] at ht'; dsimp only [X] at hj_eq; rw [hj_eq, hu] at ht'; cases ht'
        · simp only [hu, ↓reduceIte] at ht'
          rw [hbase_neg _ htlj] at ht'; dsimp only [X] at hj_eq; rw [hj_eq, hu] at ht'; cases ht'
      · intro hne
        have hex : ∃ j : Fin L, X t j ≠ (allU[ui]'hui) j := by by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨j, hjne⟩ := hex; have htlj : t.val * L + j.val < N := lt_of_lt_of_le (mul_add_lt_mul t.isLt j.isLt) hN
        refine ⟨if (allU[ui]'hui) j then N + (t.val * L + j.val) else t.val * L + j.val,
          List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, by simp [j.isLt]⟩, ?_⟩
        cases hu : (allU[ui]'hui) j
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hbase_pos _ htlj]
          dsimp only [X] at hjne; rw [hu] at hjne; cases hxv : x ⟨t.val * L + j.val, htlj⟩
          · exact False.elim (hjne hxv)
          · rfl
        · simp only [↓reduceIte]; rw [hbase_neg _ htlj]
          dsimp only [X] at hjne; rw [hu] at hjne; cases hxv : x ⟨t.val * L + j.val, htlj⟩
          · rfl
          · exact False.elim (hjne hxv)
  let e1 := e0 ++ l1.map (MixedLayeredCircuit.evalGate e0)
  have he1_len : e1.length = w2 := by dsimp only [e1, w2]; rw [List.length_append, he0_len, List.length_map]
  have he1_or : ∀ (i : Fin n) (j : Fin m),
      OracleCircuit.lookup e1 (w1 + (finProdFinEquiv (i, j)).val) =
        decide (∃ t : Fin θ, h i j (X t) = true) := fun i j => by
    let idx := (finProdFinEquiv (i, j)).val; have hidx : idx < n * m := (finProdFinEquiv (i, j)).isLt
    have hlt1 : idx < l1.length := (by rw [hl1_len]; omega); dsimp only [e1, OracleCircuit.lookup]
    have hl1Or_len : l1Or.length = n * m := by simp [l1Or]
    rw [List.getElem?_append_right (by rw [he0_len]; omega), he0_len, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt1), Option.getD_some, List.getElem_map]
    dsimp only [l1]; rw [List.getElem_append_left (by rw [hl1Or_len]; exact hidx)]
    simp only [l1Or, List.getElem_map, List.getElem_range, (finProdFinEquiv (i, j)).isLt, ↓reduceDIte,
      Fin.eta, Equiv.symm_apply_apply]
    simp only [MixedLayeredCircuit.evalGate, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨s, hs, ht'⟩; simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hs
      obtain ⟨t, ht, ui, hui, hsome⟩ := hs; simp only [hui, ↓reduceDIte] at hsome; split_ifs at hsome with hh
      simp only [Option.some.injEq] at hsome; subst hsome; rw [he0_and ⟨t, ht⟩ ui hui, decide_eq_true_iff] at ht'
      exact ⟨⟨t, ht⟩, by rw [ht']; exact hh⟩
    · rintro ⟨t, ht⟩; have hmem : X t ∈ allU := Finset.mem_toList.mpr (Finset.mem_univ (X t))
      obtain ⟨ui, hui, hget⟩ := List.mem_iff_getElem.mp hmem; refine ⟨w0 + t.val * allU.length + ui, ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
        exact ⟨t.val, t.isLt, ui, hui, by simp [hui, hget, ht]⟩
      · rw [he0_and t ui hui, hget, decide_eq_true_iff]
  have he1_and : ∀ (i : Fin n) (j : Fin m),
      OracleCircuit.lookup e1 (w1 + n * m + (finProdFinEquiv (i, j)).val) =
        !(decide (∃ t : Fin θ, h i j (X t) = true)) := fun i j => by
    let idx := (finProdFinEquiv (i, j)).val; have hidx : idx < n * m := (finProdFinEquiv (i, j)).isLt
    have hlt1 : n * m + idx < l1.length := (by rw [hl1_len]; omega); dsimp only [e1, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [he0_len]; omega), he0_len]
    have hsub : w1 + n * m + idx - w1 = n * m + idx := by omega
    have hl1Or_len : l1Or.length = n * m := by simp [l1Or]
    rw [hsub, List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt1), Option.getD_some, List.getElem_map]
    dsimp only [l1]; rw [List.getElem_append_right (by rw [hl1Or_len]; omega)]
    have hidx_sub : n * m + idx - l1Or.length = idx := by rw [hl1Or_len]; omega
    have hg_eq : l1And[n * m + idx - l1Or.length]'(by rw [hidx_sub]; simp [l1And]; exact hidx) =
        l1And[idx]'(by simp [l1And]; exact hidx) := by congr 1
    rw [hg_eq]
    simp only [l1And, idx, List.getElem_map, List.getElem_range, (finProdFinEquiv (i, j)).isLt,
      ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    simp only [MixedLayeredCircuit.evalGate, ↓reduceIte]
    rw [Bool.eq_iff_iff, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro hall ⟨t, ht⟩; have hmem : X t ∈ allU := Finset.mem_toList.mpr (Finset.mem_univ (X t))
      obtain ⟨ui, hui, hget⟩ := List.mem_iff_getElem.mp hmem
      have hs : w0 + half0 + t.val * allU.length + ui ∈ (List.range θ).flatMap fun t =>
          (List.range allU.length).filterMap fun ui =>
            if hui : ui < allU.length then
              if h i j (allU[ui]'hui) then some (w0 + half0 + t * allU.length + ui) else none
            else none := by
        simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
        exact ⟨t.val, t.isLt, ui, hui, by simp [hui, hget, ht]⟩
      have h1 := hall _ hs; rw [he0_or t ui hui, hget] at h1; simp at h1
    · intro hno s hs; simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hs
      obtain ⟨t, ht, ui, hui, hsome⟩ := hs; simp only [hui, ↓reduceDIte] at hsome; split_ifs at hsome with hh
      simp only [Option.some.injEq] at hsome; subst hsome
      rw [he0_or ⟨t, ht⟩ ui hui, Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq; exact hno ⟨⟨t, ht⟩, by rw [heq]; exact hh⟩
  -- Layer 2 equals `C.evalBase (List.ofFn H_X)`:
  let H_X : Fin n → Bool := fun i => decide (∀ j : Fin m, ∃ t : Fin θ, h i j (X t) = true)
  have hl2_eq : l2.map (MixedLayeredCircuit.evalGate e1) = C.evalBase (List.ofFn H_X) := by
    have h1 : l2And.map (MixedLayeredCircuit.evalGate e1) =
        (List.range n).map (OracleCircuit.lookup (List.ofFn H_X)) := by
      refine List.ext_getElem (by simp [l2And]) fun i hi1 hi2 => ?_
      have hi : i < n := by simpa [l2And] using hi1
      simp only [l2And, List.getElem_map, List.getElem_range, hi, ↓reduceDIte, MixedLayeredCircuit.evalGate,
        ↓reduceIte, lookup_ofFn H_X i hi]
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
      constructor
      · intro hall j
        have hm := hall (w1 + (finProdFinEquiv (⟨i, hi⟩, j)).val)
          (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, by simp only [j.isLt, ↓reduceDIte, Fin.eta]⟩)
        rw [he1_or ⟨i, hi⟩ j, decide_eq_true_iff] at hm; exact hm
      · intro hall s hs; simp only [List.mem_map, List.mem_range] at hs; obtain ⟨j, hj, rfl⟩ := hs
        simp only [hj, ↓reduceDIte]; rw [he1_or ⟨i, hi⟩ ⟨j, hj⟩, decide_eq_true_iff]; exact hall ⟨j, hj⟩
    have h2 : l2Or.map (MixedLayeredCircuit.evalGate e1) =
        (List.range n).map (fun i => !(OracleCircuit.lookup (List.ofFn H_X) i)) := by
      refine List.ext_getElem (by simp [l2Or]) fun i hi1 hi2 => ?_
      have hi : i < n := by simpa [l2Or] using hi1
      simp only [l2Or, List.getElem_map, List.getElem_range, hi, ↓reduceDIte, MixedLayeredCircuit.evalGate,
        Bool.false_eq_true, ↓reduceIte, lookup_ofFn H_X i hi]
      rw [Bool.eq_iff_iff, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨s, hs, ht'⟩ hall; simp only [List.mem_map, List.mem_range] at hs; obtain ⟨j, hj, rfl⟩ := hs
        simp only [hj, ↓reduceDIte] at ht'
        rw [he1_and ⟨i, hi⟩ ⟨j, hj⟩, Bool.not_eq_true', decide_eq_false_iff_not] at ht'; exact ht' (hall ⟨j, hj⟩)
      · intro hno
        push Not at hno; obtain ⟨j, hj⟩ := hno
        refine ⟨w1 + n * m + (finProdFinEquiv (⟨i, hi⟩, j)).val,
          List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, by simp only [j.isLt, ↓reduceDIte]⟩, ?_⟩
        rw [he1_and ⟨i, hi⟩ j, Bool.not_eq_true', decide_eq_false_iff_not]; rintro ⟨t, ht⟩; exact hj t ht
    dsimp only [l2, MixedLayeredCircuit.evalBase]; rw [List.map_append, h1, h2, hC_var]
  -- Finish via `evalLayers_shift`:
  dsimp only [MixedLayeredCircuit.eval, C', composeMixedAndOrAnd]
  change OracleCircuit.lookup
    (MixedLayeredCircuit.evalLayers (e1 ++ l2.map (MixedLayeredCircuit.evalGate e1))
      (C.layers.map fun lay => lay.map fun g => (g.1, g.2.map (· + w2)))) (C.output + w2) =
    OracleCircuit.lookup (MixedLayeredCircuit.evalLayers (C.evalBase (List.ofFn H_X)) C.layers) C.output
  rw [hl2_eq, ← he1_len]
  have hcb_len : (C.evalBase (List.ofFn H_X)).length = 2 * C.varCount := by simp [MixedLayeredCircuit.evalBase]; omega
  rw [evalLayers_shift e1 (C.evalBase (List.ofFn H_X)) C.layers (by rw [hcb_len]; exact hC_val.1)]
  dsimp only [OracleCircuit.lookup]
  rw [add_comm, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
/-- Compose a strictly monotone bottom-`AND` `LayeredCircuit` `C` (`C.varCount = n`, `C.IsBottomAndMonotone`) with
the `n`-output Sherstov–Wu compressor map `H(X)_i = ∀ j : Fin m, ∃ t : Fin θ, h i j (X t) = true` on `N ≥ θ * L`
variables by merging the compressor's top `AND_m` layer into `C`'s bottom `AND` layer (`composeMonotoneAndOrAnd`)
and identifying the `2 * N` monotone literals with `MixedLayeredCircuit`'s `N` positive and `N` depth-0 negated
input wires. Produces an `IsBottomAlternating` `MixedLayeredCircuit` of exact depth `C.layers.length + 2` and bottom
fan-in `≤ L`. -/
noncomputable def composeMixedBottomAnd {n m θ L N : ℕ}
    (C : LayeredCircuit) (h : Fin n → Fin m → (Fin L → Bool) → Bool) : MixedLayeredCircuit :=
  let C_mono := composeMonotoneAndOrAnd (θ := θ) (N := N) C h
  { varCount := N
    layers := C_mono.layers.map fun L_lay => L_lay.2.map fun srcs => (L_lay.1, srcs)
    output := C_mono.output }
/-- Exact specification of `composeMixedBottomAnd`: produces an `IsBottomAlternating` `MixedLayeredCircuit` on `N`
variables of exact depth `C.layers.length + 2`, bottom fan-in `≤ L`, and wire count `≤ 2 * N + θ * 2^L + n * m +
size(C)` evaluating to `C.eval (List.ofFn (fun i => decide (∀ j, ∃ t, h i j (X t) = true)))`. -/
theorem composeMixedBottomAnd_spec {n m θ L N : ℕ} (hN : θ * L ≤ N)
    (C : LayeredCircuit) (hC_var : C.varCount = n) (hC : C.IsBottomAndMonotone)
    (h : Fin n → Fin m → (Fin L → Bool) → Bool) :
    let C' := composeMixedBottomAnd (θ := θ) (N := N) C h
    C'.varCount = N ∧ C'.IsBottomAlternating ∧ C'.layers.length = C.layers.length + 2 ∧ C'.bottomFanIn ≤ L ∧
    MixedLayeredCircuit.wiresAfter (2 * N) C'.layers ≤
      2 * N + θ * 2 ^ L + n * m + LayeredCircuit.wiresAfter C.baseWires C.layers ∧
    ∀ x : Fin N → Bool,
      let X : Fin θ → Fin L → Bool := fun t j => x ⟨t.val * L + j.val, lt_of_lt_of_le (mul_add_lt_mul t.isLt j.isLt) hN⟩
      C'.eval (List.ofFn x) =
        C.eval (List.ofFn fun i : Fin n => decide (∀ j : Fin m, ∃ t : Fin θ, h i j (X t) = true)) := by
  classical
  intro C'; let C_mono := composeMonotoneAndOrAnd (θ := θ) (N := N) C h
  obtain ⟨hCm_mono, hCm_dep, hCm_bf, hCm_sz, hCm_ev⟩ := composeMonotoneAndOrAnd_spec hN C hC_var hC h
  let C_neg : LayeredCircuit := { varCount := N, negated := true, layers := C_mono.layers, output := C_mono.output }
  have hbw_eq : C_neg.baseWires = C_mono.baseWires := by
    simp [C_neg, C_mono, composeMonotoneAndOrAnd, LayeredCircuit.baseWires]
  have hCn_val : C_neg.Valid := by
    refine ⟨?_, ?_⟩
    · dsimp only [C_neg]; rw [hbw_eq]; exact hCm_mono.2.1.1
    · dsimp only [C_neg]; rw [hbw_eq]; exact hCm_mono.2.1.2
  have hC'_eq : C' = layeredToMixed C_neg := rfl
  obtain ⟨_, hlm_dep, hlm_val, hlm_bf, hlm_wa, hlm_ev⟩ := layeredToMixed_spec C_neg rfl hCn_val
  have hC'_alt : C'.IsBottomAlternating := by
    refine ⟨hlm_val, ?_⟩
    rcases hC with ⟨_, _, _, hC_lay⟩
    cases hCL : C.layers with
    | nil => rw [hCL] at hC_lay; exact False.elim hC_lay
    | cons bot rest =>
        rcases bot with ⟨isAnd, botGates⟩; dsimp only [C', composeMixedBottomAnd, composeMonotoneAndOrAnd]
        rw [hCL]; dsimp only [List.map_cons]
        let allU : List (Fin L → Bool) := (Finset.univ : Finset (Fin L → Bool)).toList
        let l1 : List (List ℕ) :=
          (List.range θ).flatMap fun t =>
            allU.map fun u =>
              (List.range L).map fun j => if hj : j < L then if u ⟨j, hj⟩ then t * L + j else N + (t * L + j) else 0
        have hl1_len : l1.length = θ * allU.length := by
          dsimp only [l1]; rw [List.length_flatMap]
          simp only [List.length_map, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
        refine ⟨fun g hg s hs => ?_, fun Lay hLay g hg s hs => ?_, ?_⟩
        · obtain ⟨srcs, hsrcs, rfl⟩ := List.mem_map.mp hg; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hsrcs
          rw [List.mem_range] at hidx; simp only [hidx, ↓reduceDIte] at hs
          obtain ⟨t, ht, hm1⟩ := List.mem_flatMap.mp hs; rw [List.mem_range] at ht
          obtain ⟨ui, hui, hsome⟩ := List.mem_filterMap.mp hm1; rw [List.mem_range] at hui
          simp only [hui, ↓reduceDIte] at hsome; split_ifs at hsome with hh
          simp only [Option.some.injEq] at hsome; subst hsome
          have hlt : t * allU.length + ui < (l1.map fun s => (true, s)).length := by
            rw [List.length_map, hl1_len]
            calc t * allU.length + ui < t * allU.length + allU.length := Nat.add_lt_add_left hui _
              _ = (t + 1) * allU.length := by ring
              _ ≤ θ * allU.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
          have hsub : 2 * N + t * allU.length + ui - 2 * N = t * allU.length + ui := (by omega); rw [hsub]
          refine ⟨by omega, hlt, ?_⟩
          rw [List.getElem_map]; rfl
        · rcases List.mem_cons.mp hLay with h1 | h2
          · subst h1; obtain ⟨srcs, hsrcs, rfl⟩ := List.mem_map.mp hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hsrcs
            obtain ⟨i, _, hm1⟩ := List.mem_flatMap.mp hs; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm1
            rw [List.length_map]; exact le_trans (Nat.le_add_right _ (i * m)) (Nat.le_add_right _ j)
          · obtain ⟨Lay1, hLay1, rfl⟩ := List.mem_map.mp h2; obtain ⟨Lay0, _, rfl⟩ := List.mem_map.mp hLay1
            obtain ⟨srcs, hsrcs, rfl⟩ := List.mem_map.mp hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hsrcs
            obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hs; rw [List.length_map]
            exact le_trans (Nat.le_add_right _ (n * m)) (Nat.le_add_right _ (s0 - n))
        · rw [List.length_map]; exact le_trans (Nat.le_add_right _ (n * m)) (Nat.le_add_right _ _)
  refine ⟨rfl, hC'_alt, hlm_dep.trans hCm_dep, hlm_bf.trans_le hCm_bf,
    (hlm_wa.trans (by rw [hbw_eq])).trans_le hCm_sz, fun x => ?_⟩
  intro X; rw [hC'_eq, hlm_ev]
  let xMon : Fin (2 * N) → Bool := fun k => if hk : k.val < N then x ⟨k.val, hk⟩ else !(x ⟨k.val - N, by omega⟩)
  have hbase_eq : C_neg.evalBase (List.ofFn x) = C_mono.evalBase (List.ofFn xMon) := by
    dsimp only [C_neg, C_mono, composeMonotoneAndOrAnd, LayeredCircuit.evalBase]
    simp only [↓reduceIte, Bool.false_eq_true]; refine List.ext_getElem (by simp; omega) fun r hr1 hr2 => ?_
    have hr : r < 2 * N := (by simpa using hr2); rw [List.getElem_map, List.getElem_range, lookup_ofFn xMon r hr]
    by_cases hlt : r < N
    · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_map, List.getElem_range,
        lookup_ofFn x r hlt]
      simp [xMon, hlt]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      rw [lookup_ofFn x (r - N) (by omega)]; simp [xMon, hlt]
  have hev_eq : C_neg.eval (List.ofFn x) = C_mono.eval (List.ofFn xMon) := by
    dsimp only [LayeredCircuit.eval, C_neg]; rw [hbase_eq]
  rw [hev_eq]; exact hCm_ev x
/-- Cartesian list distribution sending `[Cs₁, ..., Cs_d]` to all concatenations `c₁ ++ ... ++ c_d` with `c_r ∈
Cs_r`, used to flatten `OR_m ∘ AND_2` into the bottom two layers at zero extra depth. -/
def distList : List (List (List ℕ)) → List (List ℕ)
  | [] => [[]]
  | Cs :: rest =>
      let tail := distList rest
      Cs.flatMap fun c => tail.map fun t => c ++ t
/-- Wire-index upper bound for `distList`. -/
private theorem distList_wires_valid {W : ℕ} {L : List (List (List ℕ))}
    (hL : ∀ Cs ∈ L, ∀ c ∈ Cs, ∀ s ∈ c, s < W) :
    ∀ cl ∈ distList L, ∀ s ∈ cl, s < W := by
  induction L with
  | nil =>
      intro cl hcl s hs; simp [distList] at hcl; subst hcl; simp at hs
  | cons Cs rest ih =>
      intro cl hcl s hs; simp only [distList, List.mem_flatMap, List.mem_map] at hcl
      obtain ⟨c, hc, t, ht, rfl⟩ := hcl; rcases List.mem_append.mp hs with hsc | hst
      · exact hL Cs (List.mem_cons_self ..) c hc s hsc
      · exact ih (fun Cs' hCs' => hL Cs' (List.mem_cons_of_mem _ hCs')) t ht s hst
/-- Clause-width upper bound for `distList`: if every input clause has width `≤ k`, every output clause has width `≤
k * L.length`. -/
private theorem distList_clause_len {k : ℕ} {L : List (List (List ℕ))}
    (hL : ∀ Cs ∈ L, ∀ c ∈ Cs, c.length ≤ k) :
    ∀ cl ∈ distList L, cl.length ≤ k * L.length := by
  induction L with
  | nil =>
      intro cl hcl; simp [distList] at hcl; subst hcl; simp
  | cons Cs rest ih =>
      intro cl hcl; simp only [distList, List.mem_flatMap, List.mem_map] at hcl; obtain ⟨c, hc, t, ht, rfl⟩ := hcl
      rw [List.length_append, List.length_cons, Nat.mul_succ, add_comm (k * rest.length) k]
      exact Nat.add_le_add (hL Cs (List.mem_cons_self ..) c hc)
        (ih (fun Cs' hCs' => hL Cs' (List.mem_cons_of_mem _ hCs')) t ht)
/-- Total clause-count upper bound for `distList`: if every list in `L` has length `≤ B`, `distList L` has length `≤
B ^ L.length`. -/
private theorem distList_length_le {B : ℕ} {L : List (List (List ℕ))}
    (hL : ∀ Cs ∈ L, Cs.length ≤ B) :
    (distList L).length ≤ B ^ L.length := by
  induction L with
  | nil => simp [distList]
  | cons Cs rest ih =>
      simp only [distList, List.length_flatMap, List.length_map, List.map_const',
        List.sum_replicate, smul_eq_mul, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (hL Cs (List.mem_cons_self ..)) (ih fun Cs' hCs' => hL Cs' (List.mem_cons_of_mem _ hCs'))
/-- Distributive law for `distList` under DNF (`OR` of `AND`s = `AND` of `OR` of `AND`s). -/
private theorem distList_eval_dnf (P : ℕ → Bool) (L : List (List (List ℕ))) :
    (distList L).any (fun cl => cl.all P) = L.all (fun Cs => Cs.any (fun c => c.all P)) := by
  induction L with
  | nil => rfl
  | cons Cs rest ih =>
      simp only [distList, List.any_flatMap, List.any_map, List.all_cons]; rw [← ih]
      have hpull : ∀ xs : List (List ℕ),
          (xs.any fun c => (distList rest).any fun t => (c ++ t).all P) =
            (xs.any (fun c => c.all P) && (distList rest).any (fun t => t.all P)) := by
        intro xs
        induction xs with
        | nil => simp
        | cons c xs ihx =>
            rw [List.any_cons, List.any_cons, ihx]
            have h1 : ((distList rest).any fun t => (c ++ t).all P) =
                (c.all P && (distList rest).any fun t => t.all P) := by
              simp_rw [List.all_append]
              cases c.all P <;> simp
            rw [h1]
            cases c.all P <;> cases xs.any (fun c => c.all P) <;> cases (distList rest).any (fun t => t.all P) <;> rfl
      exact hpull Cs
/-- Distributive law for `distList` under CNF (`AND` of `OR`s = `OR` of `AND` of `OR`s). -/
private theorem distList_eval_cnf (P : ℕ → Bool) (L : List (List (List ℕ))) :
    (distList L).all (fun cl => cl.any P) = L.any (fun Cs => Cs.all (fun c => c.any P)) := by
  induction L with
  | nil => rfl
  | cons Cs rest ih =>
      simp only [distList, List.all_flatMap, List.all_map, List.any_cons]; rw [← ih]
      have hpull : ∀ xs : List (List ℕ),
          (xs.all fun c => (distList rest).all fun t => (c ++ t).any P) =
            (xs.all (fun c => c.any P) || (distList rest).all (fun t => t.any P)) := by
        intro xs
        induction xs with
        | nil => simp
        | cons c xs ihx =>
            rw [List.all_cons, List.all_cons, ihx]
            have h1 : ((distList rest).all fun t => (c ++ t).any P) =
                (c.any P || (distList rest).all fun t => t.any P) := by
              simp_rw [List.any_append]
              cases c.any P <;> simp
            rw [h1]
            cases c.any P <;> cases xs.all (fun c => c.any P) <;> cases (distList rest).all (fun t => t.any P) <;> rfl
      exact hpull Cs
/-- DNF expansion of literal `s < 2 * n` under `y_i = ⋁_{u < m} (a_{i*m+u} ∧ b_{i*m+u})` on `4 * N` base wires
(`0..N-1` for `a`, `N..2*N-1` for `b`, `2*N..3*N-1` for `¬a`, `3*N..4*N-1` for `¬b`). -/
noncomputable def litDNF (N m n s : ℕ) : List (List ℕ) :=
  if s < n then (List.range m).map fun u => [s * m + u, N + (s * m + u)]
  else
    let i := s - n
    ((Finset.univ : Finset (Fin m → Bool)).toList).map fun ch =>
      (List.range m).map fun u =>
        if hu : u < m then if ch ⟨u, hu⟩ then 2 * N + (i * m + u) else 3 * N + (i * m + u)
        else 0
/-- CNF expansion of literal `s < 2 * n` under `y_i = ⋁_{u < m} (a_{i*m+u} ∧ b_{i*m+u})` on `4 * N` base wires. -/
noncomputable def litCNF (N m n s : ℕ) : List (List ℕ) :=
  if s < n then
    ((Finset.univ : Finset (Fin m → Bool)).toList).map fun ch =>
      (List.range m).map fun u =>
        if hu : u < m then if ch ⟨u, hu⟩ then s * m + u else N + (s * m + u)
        else 0
  else
    let i := s - n
    (List.range m).map fun u => [2 * N + (i * m + u), 3 * N + (i * m + u)]
/-- Index bound for slices flattened via `List.flatten`. -/
private theorem flatten_slice_bound {α : Type*} (slices : List (List α))
    {k j : ℕ} (hk : k < slices.length) (hj : j < (slices[k]'hk).length) :
    ((slices.take k).map List.length).sum + j < slices.flatten.length := by
  induction slices generalizing k with
  | nil => simp at hk
  | cons S rest ih =>
      cases k with
      | zero =>
          simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatten_cons, List.length_append]
          simp only [List.getElem_cons_zero] at hj; omega
      | succ k' =>
          have hk' : k' < rest.length := (by simp at hk; omega); simp only [List.getElem_cons_succ] at hj
          have hrec := ih hk' hj
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]; omega
/-- Exact element lookup in `slices.flatten` at prefix offset plus local index `j`. -/
private theorem flatten_slice_getElem {α : Type*} (slices : List (List α))
    {k j : ℕ} (hk : k < slices.length) (hj : j < (slices[k]'hk).length) :
    let sk := slices[k]'hk
    slices.flatten[((slices.take k).map List.length).sum + j]'(flatten_slice_bound slices hk hj) = sk[j]'hj := by
  induction slices generalizing k with
  | nil => simp at hk
  | cons S rest ih =>
      cases k with
      | zero =>
          dsimp only; simp only [List.getElem_cons_zero] at hj ⊢; have hlt : 0 + j < S.length := (by omega)
          simp only [List.take_zero, List.map_nil, List.sum_nil, List.flatten_cons]; rw [List.getElem_append_left hlt]
          simp
      | succ k' =>
          have hk' : k' < rest.length := (by simp at hk; omega); dsimp only
          simp only [List.getElem_cons_succ] at hj ⊢; have hrec := ih hk' hj
          dsimp only at hrec; simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons]
          have hge : S.length ≤ S.length + ((rest.take k').map List.length).sum + j := by omega
          rw [List.getElem_append_right hge]
          have hsub : S.length + ((rest.take k').map List.length).sum + j - S.length =
              ((rest.take k').map List.length).sum + j := by omega
          have hcongr : rest.flatten[S.length + ((rest.take k').map List.length).sum + j - S.length]'(by
              rw [hsub]; exact flatten_slice_bound rest hk' hj) =
              rest.flatten[((rest.take k').map List.length).sum + j]'(flatten_slice_bound rest hk' hj) := by
            congr 1
          rw [hcongr, hrec]
/-- Depth-preserving composition `C ∘ OR_m ∘ AND_2`: transforms any `IsBottomAlternating` `MixedLayeredCircuit` `C`
(`C.varCount = n`) into an `IsBottomAlternating` `MixedLayeredCircuit` on `2 * N` variables (`m * n ≤ N`) of the
**exact same depth** (`C'.layers.length = C.layers.length`), bottom fan-in `≤ max 2 m * C.bottomFanIn`, and gate
count `≤ 4 * N + L0.length * (2^m)^{C.bottomFanIn} + size(C)` evaluating `C` on `i ↦ ⋁_{u < m} (a_{i*m+u} ∧
b_{i*m+u})`. -/
noncomputable def composeOrAnd2 (N m : ℕ) (C : MixedLayeredCircuit) : MixedLayeredCircuit :=
  let n := C.varCount
  match C.layers with
  | L0 :: L1 :: rest =>
      let expandGate (g : Bool × List ℕ) : List (Bool × List ℕ) :=
        let cls := if g.1 then distList (g.2.map (litDNF N m n)) else distList (g.2.map (litCNF N m n))
        cls.map fun cl => (g.1, cl)
      let slices : List (List (Bool × List ℕ)) := L0.map expandGate; let L0' : List (Bool × List ℕ) := slices.flatten
      let sliceOff (k : ℕ) : ℕ := ((slices.take k).map List.length).sum
      let L1' : List (Bool × List ℕ) :=
        L1.map fun g1 =>
          (g1.1, g1.2.flatMap fun s =>
            if hk : s - 2 * n < slices.length then
              (List.range (slices[s - 2 * n]'hk).length).map fun j => 4 * N + sliceOff (s - 2 * n) + j
            else [])
      let w1_old := 2 * n + L0.length; let w1_new := 4 * N + L0'.length
      let shiftRest (s : ℕ) : ℕ := w1_new + (s - w1_old)
      let rest' := rest.map fun Lay => Lay.map fun g => (g.1, g.2.map shiftRest)
      { varCount := 2 * N
        layers := L0' :: L1' :: rest'
        output := shiftRest C.output }
  | _ => { varCount := 2 * N, layers := [], output := 0 }
/-- Monotonicity lower bound `w ≤ wiresAfter w ls`. -/
private theorem mixed_wiresAfter_ge (w : ℕ) (ls : List (List (Bool × List ℕ))) :
    w ≤ MixedLayeredCircuit.wiresAfter w ls := by
  induction ls generalizing w with
  | nil => exact le_rfl
  | cons L ls ih => exact le_trans (Nat.le_add_right w L.length) (ih (w + L.length))
/-- Pointwise congruence on `List.all` restricted to elements `x ∈ l`. -/
private theorem list_all_congr_mem {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
/-- Pointwise congruence on `List.any` restricted to elements `x ∈ l`. -/
private theorem list_any_congr_mem {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.any_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
/-- Every gate in a list `L` has fan-in bounded by `L.foldl (fun acc g => max acc g.2.length) a`. -/
private theorem mem_fanin_le_foldl (L : List (Bool × List ℕ)) (a : ℕ) :
    ∀ g ∈ L, g.2.length ≤ L.foldl (fun acc g' => max acc g'.2.length) a := by
  induction L generalizing a with
  | nil => intro _ h; simp at h
  | cons g₀ L ih =>
      intro g hg; rw [List.foldl_cons]
      have hmax_le : ∀ (ls : List (Bool × List ℕ)) (b : ℕ),
          b ≤ ls.foldl (fun acc g' => max acc g'.2.length) b := fun ls => by
        induction ls with
        | nil => intro _; exact le_rfl
        | cons x ls ih' =>
            intro b; rw [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih' _)
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact le_trans (le_max_right a g.2.length) (hmax_le L _)
      · exact ih (max a g₀.2.length) g hmem
/-- Exact specification of `composeOrAnd2`: preserves `IsBottomAlternating` and **exact depth** (`C'.layers.length =
C.layers.length`), bounds bottom fan-in by `max 2 m * C.bottomFanIn`, bounds total wire count by `4 * N + wiresAfter
(2 * n) C.layers * ((2 ^ m) ^ C.bottomFanIn + 1)`, and evaluates `C` on `i ↦ ⋁_{u < m} (ab (i*m+u) ∧ ab (N +
i*m+u))`. -/
theorem composeOrAnd2_spec {n m N : ℕ} (hN : m * n ≤ N)
    (C : MixedLayeredCircuit) (hC_var : C.varCount = n) (hC_alt : C.IsBottomAlternating) :
    let C' := composeOrAnd2 N m C
    C'.varCount = 2 * N ∧ C'.IsBottomAlternating ∧
    C'.layers.length = C.layers.length ∧ C'.bottomFanIn ≤ max 2 m * C.bottomFanIn ∧
    MixedLayeredCircuit.wiresAfter (4 * N) C'.layers ≤
      4 * N + MixedLayeredCircuit.wiresAfter (2 * n) C.layers * ((2 ^ m) ^ C.bottomFanIn + 1) ∧
    ∀ ab : Fin (2 * N) → Bool,
      C'.eval (List.ofFn ab) =
        C.eval (List.ofFn fun i : Fin n =>
          decide (∃ u : Fin m,
            ab ⟨i.val * m + u.val, by
              have h1 : i.val * m + u.val < n * m := mul_add_lt_mul i.isLt u.isLt
              rw [mul_comm] at hN; omega⟩ = true ∧
            ab ⟨N + (i.val * m + u.val), by
              have h1 : i.val * m + u.val < n * m := mul_add_lt_mul i.isLt u.isLt
              rw [mul_comm] at hN; omega⟩ = true)) := by
  classical
  subst hC_var; intro C'; let n := C.varCount; rcases hC_alt with ⟨hC_val, hC_lay⟩
  cases hCL : C.layers with
  | nil => rw [hCL] at hC_lay; exact False.elim hC_lay
  | cons L0 tail =>
      cases hTL : tail with
      | nil => rw [hCL, hTL] at hC_lay; exact False.elim hC_lay
      | cons L1 rest =>
          rw [hCL, hTL] at hC_lay; rcases hC_lay with ⟨hL1_alt, hrest_ge, hout_ge⟩
          have hnm : n * m ≤ N := by dsimp only [n]; rw [mul_comm]; exact hN
          have hC_lv : MixedLayeredCircuit.LayersValid (2 * n) (L0 :: L1 :: rest) := by
            have := hC_val.1; rwa [hCL, hTL] at this
          have hC_out_lt : C.output < MixedLayeredCircuit.wiresAfter (2 * n) (L0 :: L1 :: rest) := by
            have := hC_val.2; rwa [hCL, hTL] at this
          let expandGate (g : Bool × List ℕ) : List (Bool × List ℕ) :=
            let cls := if g.1 then distList (g.2.map (litDNF N m n)) else distList (g.2.map (litCNF N m n))
            cls.map fun cl => (g.1, cl)
          let slices : List (List (Bool × List ℕ)) := L0.map expandGate
          let L0' : List (Bool × List ℕ) := slices.flatten
          let sliceOff (k : ℕ) : ℕ := ((slices.take k).map List.length).sum
          let L1' : List (Bool × List ℕ) :=
            L1.map fun g1 =>
              (g1.1, g1.2.flatMap fun s =>
                if hk : s - 2 * n < slices.length then
                  (List.range (slices[s - 2 * n]'hk).length).map fun j => 4 * N + sliceOff (s - 2 * n) + j
                else [])
          let w1_old := 2 * n + L0.length; let w1_new := 4 * N + L0'.length
          let shiftRest (s : ℕ) : ℕ := w1_new + (s - w1_old)
          let rest' := rest.map fun Lay => Lay.map fun g => (g.1, g.2.map shiftRest)
          have hC'_def : C' = { varCount := 2 * N, layers := L0' :: L1' :: rest', output := shiftRest C.output } := by
            dsimp only [C', composeOrAnd2]; rw [hCL, hTL]
          have hslices_len : slices.length = L0.length := List.length_map _
          have hL1'_len : L1'.length = L1.length := List.length_map _
          have hlit_valid : ∀ s < 2 * n,
              (∀ c ∈ litDNF N m n s, ∀ w ∈ c, w < 4 * N) ∧ (∀ c ∈ litCNF N m n s, ∀ w ∈ c, w < 4 * N) ∧
              (∀ c ∈ litDNF N m n s, c.length ≤ max 2 m) ∧ (∀ c ∈ litCNF N m n s, c.length ≤ max 2 m) ∧
              (litDNF N m n s).length ≤ 2 ^ m ∧ (litCNF N m n s).length ≤ 2 ^ m := fun s hs => by
            have hm_le_pow : m ≤ 2 ^ m := Nat.lt_two_pow_self.le; by_cases hsn : s < n
            · simp only [litDNF, litCNF, hsn, ↓reduceIte]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro c hc w hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hu
                have hsmu : s * m + u < N := lt_of_lt_of_le (mul_add_lt_mul hsn hu) hnm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> omega
              · intro c hc w hw; obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hc; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
                rw [List.mem_range] at hu; have hsmu : s * m + u < N := lt_of_lt_of_le (mul_add_lt_mul hsn hu) hnm
                simp only [hu, ↓reduceDIte]; cases ch ⟨u, hu⟩
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact (Nat.add_lt_add_left hsmu N).trans_le (by omega)
                · simp only [↓reduceIte]; exact hsmu.trans_le (by omega)
              · intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
              · intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
              · simp [hm_le_pow]
              · simp
            · have hi : s - n < n := (by omega); simp only [litDNF, litCNF, hsn, ↓reduceIte]
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro c hc w hw; obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hc; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
                rw [List.mem_range] at hu; have himu : (s - n) * m + u < N := lt_of_lt_of_le (mul_add_lt_mul hi hu) hnm
                simp only [hu, ↓reduceDIte]; cases ch ⟨u, hu⟩
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact (Nat.add_lt_add_left himu (3 * N)).trans_le (by omega)
                · simp only [↓reduceIte]; exact (Nat.add_lt_add_left himu (2 * N)).trans_le (by omega)
              · intro c hc w hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hu
                have himu : (s - n) * m + u < N := lt_of_lt_of_le (mul_add_lt_mul hi hu) hnm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl
                · exact (Nat.add_lt_add_left himu (2 * N)).trans_le (by omega)
                · exact (Nat.add_lt_add_left himu (3 * N)).trans_le (by omega)
              · intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
              · intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
              · simp
              · simp [hm_le_pow]
          have hL0'_val : ∀ g' ∈ L0', ∀ w ∈ g'.2, w < 4 * N := by
            intro g' hg' w hw; dsimp only [L0', slices] at hg'
            rw [List.mem_flatten] at hg'; obtain ⟨sl, hsl, hgsl⟩ := hg'
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hsl; dsimp only [expandGate] at hgsl
            obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hgsl; have hg_val := hC_lv.1 g hg; cases hpol : g.1
            · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hcl
              refine distList_wires_valid (fun Cs hCs => ?_) cl hcl w hw
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hCs; exact (hlit_valid s (hg_val s hs)).2.1
            · simp only [hpol, ↓reduceIte] at hcl; refine distList_wires_valid (fun Cs hCs => ?_) cl hcl w hw
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hCs; exact (hlit_valid s (hg_val s hs)).1
          have hL1'_alt : ∀ g' ∈ L1', ∀ w ∈ g'.2,
              4 * N ≤ w ∧ ∃ hw : w - 4 * N < L0'.length, (L0'[w - 4 * N]'hw).1 = !g'.1 := by
            intro g' hg' w hw; obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hg'
            obtain ⟨s, hs, hmem⟩ := List.mem_flatMap.mp hw; obtain ⟨hs_ge, hs_lt, hpol_alt⟩ := hL1_alt g1 hg1 s hs
            have hk : s - 2 * n < slices.length := by rw [hslices_len]; exact hs_lt
            simp only [hk, ↓reduceDIte, List.mem_map, List.mem_range] at hmem; obtain ⟨j, hj, rfl⟩ := hmem
            have hbound : sliceOff (s - 2 * n) + j < L0'.length := flatten_slice_bound slices hk hj
            have hsub : 4 * N + sliceOff (s - 2 * n) + j - 4 * N = sliceOff (s - 2 * n) + j := (by omega); rw [hsub]
            refine ⟨by omega, hbound, ?_⟩
            have hget := flatten_slice_getElem slices hk hj; dsimp only [L0', sliceOff]; rw [hget]; dsimp only [slices]
            simp only [List.getElem_map, expandGate]; exact hpol_alt
          have hL1'_val : ∀ g' ∈ L1', ∀ w ∈ g'.2, w < 4 * N + L0'.length := fun g' hg' w hw => by
            obtain ⟨_, hlt, _⟩ := hL1'_alt g' hg' w hw; omega
          have hwa_rest : ∀ (ls : List (List (Bool × List ℕ))) (w : ℕ), w1_old ≤ w →
              MixedLayeredCircuit.wiresAfter (w1_new + (w - w1_old))
                (ls.map fun Lay => Lay.map fun g => (g.1, g.2.map shiftRest)) =
              w1_new + (MixedLayeredCircuit.wiresAfter w ls - w1_old) := fun ls => by
            induction ls with
            | nil => intro _ _; rfl
            | cons Lay ls ih =>
                intro w hw; simp only [List.map_cons, MixedLayeredCircuit.wiresAfter, List.length_map]
                have heq : w1_new + (w - w1_old) + Lay.length = w1_new + (w + Lay.length - w1_old) := by omega
                rw [heq]; exact ih (w + Lay.length) (by omega)
          have hlv_rest : ∀ (ls : List (List (Bool × List ℕ))) (w : ℕ), w1_old ≤ w →
              MixedLayeredCircuit.LayersValid w ls → (∀ Lay ∈ ls, ∀ g ∈ Lay, ∀ s ∈ g.2, w1_old ≤ s) →
              MixedLayeredCircuit.LayersValid (w1_new + (w - w1_old))
                (ls.map fun Lay => Lay.map fun g => (g.1, g.2.map shiftRest)) := fun ls => by
            induction ls with
            | nil => intro _ _ _ _; trivial
            | cons Lay ls ih =>
                intro w hw ⟨hL, hls⟩ hge; refine ⟨fun g' hg' s' hs' => ?_, ?_⟩
                · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg'; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs'
                  have h1 := hL g0 hg0 s0 hs0; have h2 := hge Lay (List.mem_cons_self ..) g0 hg0 s0 hs0
                  dsimp only [shiftRest]; omega
                · rw [List.length_map]
                  have heq : w1_new + (w - w1_old) + Lay.length = w1_new + (w + Lay.length - w1_old) := by omega
                  rw [heq]
                  exact ih (w + Lay.length) (by omega) hls (fun Lay' hLay' => hge Lay' (List.mem_cons_of_mem _ hLay'))
          have h22N : 2 * (2 * N) = 4 * N := by ring
          have hC'_val : C'.Valid := by
            rw [hC'_def]; refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
            · change ∀ g ∈ L0', ∀ s ∈ g.2, s < 2 * (2 * N); rw [h22N]; exact hL0'_val
            · change ∀ g ∈ L1', ∀ s ∈ g.2, s < 2 * (2 * N) + L0'.length; rw [h22N]; exact hL1'_val
            · have heq : 2 * (2 * N) + L0'.length + L1'.length =
                  w1_new + (w1_old + L1.length - w1_old) := by
                dsimp only [w1_new, w1_old]; rw [hL1'_len]; omega
              rw [heq]; exact hlv_rest rest (w1_old + L1.length) (Nat.le_add_right _ _) hC_lv.2.2 hrest_ge
            · dsimp only [MixedLayeredCircuit.wiresAfter]
              have heq : 2 * (2 * N) + L0'.length + L1'.length = w1_new + (w1_old + L1.length - w1_old) := by
                dsimp only [w1_new, w1_old]; rw [hL1'_len]; omega
              rw [heq, hwa_rest rest (w1_old + L1.length) (Nat.le_add_right _ _)]
              dsimp only [MixedLayeredCircuit.wiresAfter] at hC_out_lt
              dsimp only [shiftRest, w1_old] at hC_out_lt hout_ge ⊢; omega
          have hC'_alt : C'.IsBottomAlternating := by
            refine ⟨hC'_val, ?_⟩
            rw [hC'_def]; refine ⟨?_, fun Lay hLay g' hg' s' hs' => ?_, ?_⟩
            · change ∀ g ∈ L1', ∀ s ∈ g.2,
                2 * (2 * N) ≤ s ∧ ∃ hs : s - 2 * (2 * N) < L0'.length, (L0'[s - 2 * (2 * N)]'hs).1 = !g.1
              rw [h22N]; exact hL1'_alt
            · obtain ⟨Lay0, _, rfl⟩ := List.mem_map.mp hLay; obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg'
              obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hs'; dsimp only [shiftRest, w1_new]; omega
            · dsimp only [shiftRest, w1_new]; omega
          have hbf_C : ∀ g ∈ L0, g.2.length ≤ C.bottomFanIn := by
            intro g hg; dsimp only [MixedLayeredCircuit.bottomFanIn]; rw [hCL]; exact mem_fanin_le_foldl L0 0 g hg
          have hbf_C' : C'.bottomFanIn ≤ max 2 m * C.bottomFanIn := by
            rw [hC'_def]; dsimp only [MixedLayeredCircuit.bottomFanIn]
            have hfold : ∀ (ls : List (Bool × List ℕ)) (a : ℕ),
                a ≤ max 2 m * C.bottomFanIn → (∀ g' ∈ ls, g'.2.length ≤ max 2 m * C.bottomFanIn) →
                ls.foldl (fun acc g' => max acc g'.2.length) a ≤ max 2 m * C.bottomFanIn := fun ls => by
              induction ls with
              | nil => intro a ha _; exact ha
              | cons g' ls ih =>
                  intro a ha hls; rw [List.foldl_cons]
                  exact ih _ (max_le ha (hls g' (List.mem_cons_self ..)))
                    (fun g'' hg'' => hls g'' (List.mem_cons_of_mem _ hg''))
            refine hfold L0' 0 (Nat.zero_le _) fun g' hg' => ?_
            dsimp only [L0', slices] at hg'; rw [List.mem_flatten] at hg'
            obtain ⟨sl, hsl, hgsl⟩ := hg'; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hsl
            dsimp only [expandGate] at hgsl; obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hgsl
            have hg_val := hC_lv.1 g hg; have hg_bf := hbf_C g hg; cases hpol : g.1
            · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hcl
              have h1 := distList_clause_len (k := max 2 m) (fun Cs hCs => by
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hCs; exact (hlit_valid s (hg_val s hs)).2.2.2.1) cl hcl
              rw [List.length_map] at h1; exact h1.trans (Nat.mul_le_mul_left _ hg_bf)
            · simp only [hpol, ↓reduceIte] at hcl
              have h1 := distList_clause_len (k := max 2 m) (fun Cs hCs => by
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hCs; exact (hlit_valid s (hg_val s hs)).2.2.1) cl hcl
              rw [List.length_map] at h1; exact h1.trans (Nat.mul_le_mul_left _ hg_bf)
          have hL0'_len_le : L0'.length ≤ L0.length * (2 ^ m) ^ C.bottomFanIn := by
            have hslice_le : ∀ g ∈ L0, (expandGate g).length ≤ (2 ^ m) ^ C.bottomFanIn := fun g hg => by
              dsimp only [expandGate]; rw [List.length_map]; have hg_val := hC_lv.1 g hg; have hg_bf := hbf_C g hg
              have hpow_mono : (2 ^ m) ^ g.2.length ≤ (2 ^ m) ^ C.bottomFanIn :=
                Nat.pow_le_pow_right (Nat.one_le_two_pow) hg_bf
              cases hpol : g.1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have h1 := distList_length_le (B := 2 ^ m) (fun Cs hCs => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hCs; exact (hlit_valid s (hg_val s hs)).2.2.2.2.2)
                rw [List.length_map] at h1; exact h1.trans hpow_mono
              · simp only [↓reduceIte]
                have h1 := distList_length_le (B := 2 ^ m) (fun Cs hCs => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hCs; exact (hlit_valid s (hg_val s hs)).2.2.2.2.1)
                rw [List.length_map] at h1; exact h1.trans hpow_mono
            dsimp only [L0', slices]; rw [List.length_flatten, List.map_map]
            have hsum_le : ∀ (ls : List (Bool × List ℕ)) (B : ℕ),
                (∀ g ∈ ls, (expandGate g).length ≤ B) →
                (ls.map (List.length ∘ expandGate)).sum ≤ ls.length * B := fun ls B => by
              induction ls with
              | nil => intro _; simp
              | cons g ls ih =>
                  intro hls
                  simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons,
                    Nat.succ_mul, add_comm (ls.length * B) B]
                  exact Nat.add_le_add (hls g (List.mem_cons_self ..))
                    (ih fun g' hg' => hls g' (List.mem_cons_of_mem _ hg'))
            exact hsum_le L0 _ hslice_le
          have hwa_le : MixedLayeredCircuit.wiresAfter (4 * N) C'.layers ≤
              4 * N + MixedLayeredCircuit.wiresAfter (2 * C.varCount) (L0 :: L1 :: rest) *
                ((2 ^ m) ^ C.bottomFanIn + 1) := by
            rw [hC'_def]; dsimp only [MixedLayeredCircuit.wiresAfter]
            have heq : 4 * N + L0'.length + L1'.length = w1_new + (w1_old + L1.length - w1_old) := by
              dsimp only [w1_new, w1_old]; rw [hL1'_len]; omega
            rw [heq, hwa_rest rest (w1_old + L1.length) (Nat.le_add_right _ _)]
            set W_old := MixedLayeredCircuit.wiresAfter (2 * C.varCount + L0.length + L1.length) rest
            have hW_ge : 2 * C.varCount + L0.length + L1.length ≤ W_old := mixed_wiresAfter_ge _ rest
            have hL0_le_W : L0.length ≤ W_old := by omega
            have h1 : L0'.length ≤ W_old * (2 ^ m) ^ C.bottomFanIn :=
              hL0'_len_le.trans (Nat.mul_le_mul_right _ hL0_le_W)
            dsimp only [w1_new, w1_old, n]
            calc 4 * N + L0'.length + (W_old - (2 * C.varCount + L0.length))
                ≤ 4 * N + W_old * (2 ^ m) ^ C.bottomFanIn + W_old := by omega
              _ = 4 * N + W_old * ((2 ^ m) ^ C.bottomFanIn + 1) := by ring
          refine ⟨by rw [hC'_def], hC'_alt, by rw [hC'_def]; simp [rest'], hbf_C',
            by simpa only [hCL, hTL] using hwa_le, fun ab => ?_⟩
          let yOut : Fin n → Bool := fun i =>
            decide (∃ u : Fin m,
              ab ⟨i.val * m + u.val, by
                have h1 : i.val * m + u.val < n * m := mul_add_lt_mul i.isLt u.isLt
                omega⟩ = true ∧
              ab ⟨N + (i.val * m + u.val), by
                have h1 : i.val * m + u.val < n * m := mul_add_lt_mul i.isLt u.isLt
                omega⟩ = true)
          let base' := C'.evalBase (List.ofFn ab); let baseC := C.evalBase (List.ofFn yOut)
          have hbase'_len : base'.length = 4 * N := by simp [base', hC'_def, MixedLayeredCircuit.evalBase]; omega
          have hbaseC_len : baseC.length = 2 * n := by simp [baseC, n, MixedLayeredCircuit.evalBase]; omega
          have hbase'_pos : ∀ (r : ℕ) (hr : r < 2 * N),
              OracleCircuit.lookup base' r = ab ⟨r, hr⟩ := fun r hr => by
            dsimp only [base', MixedLayeredCircuit.evalBase, OracleCircuit.lookup]; rw [hC'_def]; dsimp only
            rw [List.getElem?_append_left (by simp; exact hr),
              List.getElem?_eq_getElem (by simp; exact hr), Option.getD_some, List.getElem_map, List.getElem_range]
            exact lookup_ofFn ab r hr
          have hbase'_neg : ∀ (r : ℕ) (hr : r < 2 * N),
              OracleCircuit.lookup base' (2 * N + r) = !(ab ⟨r, hr⟩) := fun r hr => by
            dsimp only [base', MixedLayeredCircuit.evalBase, OracleCircuit.lookup]; rw [hC'_def]; dsimp only
            rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
              Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp; exact hr),
              Option.getD_some, List.getElem_map, List.getElem_range]
            exact congrArg Bool.not (lookup_ofFn ab r hr)
          have hbaseC_pos : ∀ (i : ℕ) (hi : i < n),
              OracleCircuit.lookup baseC i = yOut ⟨i, hi⟩ := fun i hi => by
            dsimp only [baseC, n, MixedLayeredCircuit.evalBase, OracleCircuit.lookup]
            rw [List.getElem?_append_left (by simp; exact hi),
              List.getElem?_eq_getElem (by simp; exact hi), Option.getD_some, List.getElem_map, List.getElem_range]
            exact lookup_ofFn yOut i hi
          have hbaseC_neg : ∀ (i : ℕ) (hi : i < n),
              OracleCircuit.lookup baseC (n + i) = !(yOut ⟨i, hi⟩) := fun i hi => by
            dsimp only [baseC, n, MixedLayeredCircuit.evalBase, OracleCircuit.lookup]
            rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
              Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp; exact hi),
              Option.getD_some, List.getElem_map, List.getElem_range]
            exact congrArg Bool.not (lookup_ofFn yOut i hi)
          have hlitDNF_ev : ∀ s < 2 * n,
              ((litDNF N m n s).any fun c => c.all (OracleCircuit.lookup base')) =
                OracleCircuit.lookup baseC s := fun s hs => by
            by_cases hsn : s < n
            · rw [hbaseC_pos s hsn]; simp only [litDNF, hsn, ↓reduceIte, List.any_map]
              rw [Bool.eq_iff_iff, List.any_eq_true]; dsimp only [yOut]; rw [decide_eq_true_iff]
              constructor
              · rintro ⟨u, hu, hcl⟩; rw [List.mem_range] at hu
                have hsmu : s * m + u < N := lt_of_lt_of_le (mul_add_lt_mul hsn hu) hnm
                dsimp only [Function.comp_apply] at hcl
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hcl
                rw [hbase'_pos (s * m + u) (by omega), hbase'_pos (N + (s * m + u)) (by omega)] at hcl
                exact ⟨⟨u, hu⟩, hcl⟩
              · rintro ⟨u, ha, hb⟩; have hsmu : s * m + u.val < N := lt_of_lt_of_le (mul_add_lt_mul hsn u.isLt) hnm
                refine ⟨u.val, List.mem_range.mpr u.isLt, ?_⟩
                dsimp only [Function.comp_apply]
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
                rw [hbase'_pos (s * m + u.val) (by omega), hbase'_pos (N + (s * m + u.val)) (by omega)]; exact ⟨ha, hb⟩
            · have hi : s - n < n := (by omega); have hseq : s = n + (s - n) := (by omega)
              conv_rhs => rw [hseq, hbaseC_neg (s - n) hi]
              simp only [litDNF, hsn, ↓reduceIte, List.any_map]; rw [Bool.eq_iff_iff, List.any_eq_true]
              dsimp only [yOut]; rw [Bool.not_eq_true', decide_eq_false_iff_not]
              constructor
              · rintro ⟨ch, _, hcl⟩ ⟨u, ha, hb⟩; dsimp only [Function.comp_apply] at hcl; rw [List.all_eq_true] at hcl
                have himu : (s - n) * m + u.val < N := lt_of_lt_of_le (mul_add_lt_mul hi u.isLt) hnm
                have hm := hcl _ (List.mem_map.mpr ⟨u.val, List.mem_range.mpr u.isLt, rfl⟩)
                simp only [u.isLt, ↓reduceDIte, Fin.eta] at hm; cases hch : ch u
                · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hm
                  rw [show 3 * N + ((s - n) * m + u.val) = 2 * N + (N + ((s - n) * m + u.val)) by ring,
                    hbase'_neg (N + ((s - n) * m + u.val)) (by omega)] at hm
                  rw [hb] at hm; cases hm
                · simp only [hch, ↓reduceIte] at hm
                  rw [hbase'_neg ((s - n) * m + u.val) (by omega), ha] at hm; cases hm
              · intro hno
                let ch : Fin m → Bool := fun u =>
                  !(ab ⟨(s - n) * m + u.val, by
                    have : (s - n) * m + u.val < N := lt_of_lt_of_le (mul_add_lt_mul hi u.isLt) hnm
                    omega⟩)
                refine ⟨ch, Finset.mem_toList.mpr (Finset.mem_univ ch), ?_⟩
                dsimp only [Function.comp_apply]; rw [List.all_eq_true]
                intro w hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
                rw [List.mem_range] at hu; have himu : (s - n) * m + u < N := lt_of_lt_of_le (mul_add_lt_mul hi hu) hnm
                simp only [hu, ↓reduceDIte]
                cases ha : ab ⟨(s - n) * m + u, by omega⟩
                · have hch_t : ch ⟨u, hu⟩ = true := (by dsimp only [ch]; rw [ha]; rfl); simp only [hch_t, ↓reduceIte]
                  rw [hbase'_neg ((s - n) * m + u) (by omega), ha]; rfl
                · have hch_f : ch ⟨u, hu⟩ = false := by dsimp only [ch]; rw [ha]; rfl
                  simp only [hch_f, Bool.false_eq_true, ↓reduceIte]
                  rw [show 3 * N + ((s - n) * m + u) = 2 * N + (N + ((s - n) * m + u)) by ring,
                    hbase'_neg (N + ((s - n) * m + u)) (by omega)]
                  cases hb : ab ⟨N + ((s - n) * m + u), by omega⟩
                  · rfl
                  · exact False.elim (hno ⟨⟨u, hu⟩, ha, hb⟩)
          have hlitCNF_ev : ∀ s < 2 * n,
              ((litCNF N m n s).all fun c => c.any (OracleCircuit.lookup base')) =
                OracleCircuit.lookup baseC s := fun s hs => by
            by_cases hsn : s < n
            · rw [hbaseC_pos s hsn]; simp only [litCNF, hsn, ↓reduceIte, List.all_map]
              rw [Bool.eq_iff_iff, List.all_eq_true]; dsimp only [yOut]; rw [decide_eq_true_iff]
              constructor
              · intro hall
                by_contra hno
                let ch : Fin m → Bool := fun u =>
                  !(ab ⟨s * m + u.val, by
                    have : s * m + u.val < N := lt_of_lt_of_le (mul_add_lt_mul hsn u.isLt) hnm
                    omega⟩)
                have hcl := hall ch (Finset.mem_toList.mpr (Finset.mem_univ ch))
                dsimp only [Function.comp_apply] at hcl; rw [List.any_eq_true] at hcl
                obtain ⟨w, hw, hwt⟩ := hcl; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
                rw [List.mem_range] at hu; have hsmu : s * m + u < N := lt_of_lt_of_le (mul_add_lt_mul hsn hu) hnm
                simp only [hu, ↓reduceDIte] at hwt
                cases ha : ab ⟨s * m + u, by omega⟩
                · have hch_t : ch ⟨u, hu⟩ = true := by dsimp only [ch]; rw [ha]; rfl
                  simp only [hch_t, ↓reduceIte] at hwt; rw [hbase'_pos (s * m + u) (by omega), ha] at hwt; cases hwt
                · have hch_f : ch ⟨u, hu⟩ = false := by dsimp only [ch]; rw [ha]; rfl
                  simp only [hch_f, Bool.false_eq_true, ↓reduceIte] at hwt
                  rw [hbase'_pos (N + (s * m + u)) (by omega)] at hwt; exact hno ⟨⟨u, hu⟩, ha, hwt⟩
              · rintro ⟨u, ha, hb⟩ ch _; dsimp only [Function.comp_apply]; rw [List.any_eq_true]
                have hsmu : s * m + u.val < N := lt_of_lt_of_le (mul_add_lt_mul hsn u.isLt) hnm
                refine ⟨if ch u then s * m + u.val else N + (s * m + u.val),
                  List.mem_map.mpr ⟨u.val, List.mem_range.mpr u.isLt, by simp only [u.isLt, ↓reduceDIte, Fin.eta]⟩, ?_⟩
                cases ch u
                · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hbase'_pos (N + (s * m + u.val)) (by omega)]; exact hb
                · simp only [↓reduceIte]; rw [hbase'_pos (s * m + u.val) (by omega)]; exact ha
            · have hi : s - n < n := (by omega); have hseq : s = n + (s - n) := (by omega)
              conv_rhs => rw [hseq, hbaseC_neg (s - n) hi]
              simp only [litCNF, hsn, ↓reduceIte, List.all_map]; rw [Bool.eq_iff_iff, List.all_eq_true]
              dsimp only [yOut]; rw [Bool.not_eq_true', decide_eq_false_iff_not]
              constructor
              · rintro hall ⟨u, ha, hb⟩
                have himu : (s - n) * m + u.val < N := lt_of_lt_of_le (mul_add_lt_mul hi u.isLt) hnm
                have hcl := hall u.val (List.mem_range.mpr u.isLt); dsimp only [Function.comp_apply] at hcl
                simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hcl
                rw [hbase'_neg ((s - n) * m + u.val) (by omega),
                  show 3 * N + ((s - n) * m + u.val) = 2 * N + (N + ((s - n) * m + u.val)) by ring,
                  hbase'_neg (N + ((s - n) * m + u.val)) (by omega), ha, hb] at hcl
                rcases hcl with h | h <;> cases h
              · intro hno u hu; rw [List.mem_range] at hu
                have himu : (s - n) * m + u < N := lt_of_lt_of_le (mul_add_lt_mul hi hu) hnm
                dsimp only [Function.comp_apply]
                simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
                rw [hbase'_neg ((s - n) * m + u) (by omega),
                  show 3 * N + ((s - n) * m + u) = 2 * N + (N + ((s - n) * m + u)) by ring,
                  hbase'_neg (N + ((s - n) * m + u)) (by omega)]
                cases ha : ab ⟨(s - n) * m + u, by omega⟩
                · exact Or.inl rfl
                · cases hb : ab ⟨N + ((s - n) * m + u), by omega⟩
                  · exact Or.inr rfl
                  · exact False.elim (hno ⟨⟨u, hu⟩, ha, hb⟩)
          let e0' := base' ++ L0'.map (MixedLayeredCircuit.evalGate base')
          let e0C := baseC ++ L0.map (MixedLayeredCircuit.evalGate baseC)
          have he0'_len : e0'.length = w1_new := by
            dsimp only [e0', w1_new]; rw [List.length_append, hbase'_len, List.length_map]
          have he0C_len : e0C.length = w1_old := by
            dsimp only [e0C, w1_old]; rw [List.length_append, hbaseC_len, List.length_map]
          have he0'_slice : ∀ (k j : ℕ) (hk : k < slices.length) (hj : j < (slices[k]'hk).length),
              let sk := slices[k]'hk
              OracleCircuit.lookup e0' (4 * N + sliceOff k + j) =
                MixedLayeredCircuit.evalGate base' (sk[j]'hj) := fun k j hk hj => by
            have hlt : sliceOff k + j < L0'.length := flatten_slice_bound slices hk hj
            dsimp only [e0', OracleCircuit.lookup]
            rw [List.getElem?_append_right (by rw [hbase'_len]; omega), hbase'_len]
            have hsub : 4 * N + sliceOff k + j - 4 * N = sliceOff k + j := by omega
            rw [hsub, List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt), Option.getD_some, List.getElem_map]
            have hget := flatten_slice_getElem slices hk hj; dsimp only [L0', sliceOff]; rw [hget]
          have hL1_eq : L1'.map (MixedLayeredCircuit.evalGate e0') = L1.map (MixedLayeredCircuit.evalGate e0C) := by
            dsimp only [L1']; rw [List.map_map]; refine List.map_congr_left fun g1 hg1 => ?_
            dsimp only [Function.comp_apply, MixedLayeredCircuit.evalGate]; cases hpol1 : g1.1
            · simp only [Bool.false_eq_true, ↓reduceIte, List.any_flatMap]; refine list_any_congr_mem fun s hs => ?_
              obtain ⟨hs_ge, hs_lt, hpol_alt⟩ := hL1_alt g1 hg1 s hs; rw [hpol1] at hpol_alt
              have hk : s - 2 * n < slices.length := by rw [hslices_len]; exact hs_lt
              simp only [hk, ↓reduceDIte, List.any_map]
              have hrange_any : ∀ (ls : List (Bool × List ℕ))
                  (heq_ls : ls = slices[s - 2 * n]'hk), ((List.range ls.length).any
                    (OracleCircuit.lookup e0' ∘ fun j => 4 * N + sliceOff (s - 2 * n) + j)) =
                  ls.any (MixedLayeredCircuit.evalGate base') := fun ls heq_ls => by
                rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
                constructor
                · rintro ⟨j, hj, hjt⟩; rw [List.mem_range] at hj
                  have hj' : j < (slices[s - 2 * n]'hk).length := by rwa [← heq_ls]
                  dsimp only [Function.comp_apply] at hjt; rw [he0'_slice (s - 2 * n) j hk hj'] at hjt
                  refine ⟨ls[j]'hj, List.getElem_mem hj, ?_⟩
                  have hge_eq : ls[j]'hj = (let sk := slices[s - 2 * n]'hk; sk[j]'hj') := by subst heq_ls; rfl
                  rw [hge_eq]; exact hjt
                · rintro ⟨g', hg', hgt⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg'
                  have hj' : j < (slices[s - 2 * n]'hk).length := by rwa [← heq_ls]
                  refine ⟨j, List.mem_range.mpr hj, ?_⟩
                  dsimp only [Function.comp_apply]; rw [he0'_slice (s - 2 * n) j hk hj']
                  have hge_eq : (let sk := slices[s - 2 * n]'hk; sk[j]'hj') = ls[j]'hj := by subst heq_ls; rfl
                  rw [hge_eq]; exact hgt
              rw [hrange_any _ rfl]; dsimp only [slices]; rw [List.getElem_map]; set g0 := L0[s - 2 * n]'hs_lt
              have hg0_pol : g0.1 = true := hpol_alt; have hg0_val := hC_lv.1 g0 (List.getElem_mem hs_lt)
              dsimp only [expandGate]; simp only [hg0_pol, ↓reduceIte, List.any_map]
              have hd := distList_eval_dnf (OracleCircuit.lookup base') (g0.2.map (litDNF N m n))
              have hcomp : (MixedLayeredCircuit.evalGate base' ∘ fun cl => (true, cl)) =
                  (fun cl : List ℕ => cl.all (OracleCircuit.lookup base')) :=
                funext fun _ => rfl
              rw [hcomp, hd, List.all_map]
              have hl0_ev : (g0.2.all ((fun Cs : List (List ℕ) =>
                  Cs.any fun c => c.all (OracleCircuit.lookup base')) ∘ litDNF N m n)) =
                  g0.2.all (OracleCircuit.lookup baseC) :=
                list_all_congr_mem fun s0 hs0 => hlitDNF_ev s0 (hg0_val s0 hs0)
              rw [hl0_ev]; dsimp only [e0C, OracleCircuit.lookup]
              rw [List.getElem?_append_right (by rw [hbaseC_len]; exact hs_ge), hbaseC_len,
                List.getElem?_eq_getElem (by rw [List.length_map]; exact hs_lt), Option.getD_some, List.getElem_map]
              simp only [MixedLayeredCircuit.evalGate, g0, hg0_pol, ↓reduceIte]
            · simp only [↓reduceIte, List.all_flatMap]; refine list_all_congr_mem fun s hs => ?_
              obtain ⟨hs_ge, hs_lt, hpol_alt⟩ := hL1_alt g1 hg1 s hs; rw [hpol1] at hpol_alt
              have hk : s - 2 * n < slices.length := by rw [hslices_len]; exact hs_lt
              simp only [hk, ↓reduceDIte, List.all_map]
              have hrange_all : ∀ (ls : List (Bool × List ℕ))
                  (heq_ls : ls = slices[s - 2 * n]'hk), ((List.range ls.length).all
                    (OracleCircuit.lookup e0' ∘ fun j => 4 * N + sliceOff (s - 2 * n) + j)) =
                  ls.all (MixedLayeredCircuit.evalGate base') := fun ls heq_ls => by
                rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
                constructor
                · intro hall g' hg'; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg'
                  have hj' : j < (slices[s - 2 * n]'hk).length := by rwa [← heq_ls]
                  have hjt := hall j (List.mem_range.mpr hj); dsimp only [Function.comp_apply] at hjt
                  rw [he0'_slice (s - 2 * n) j hk hj'] at hjt
                  have hge_eq : ls[j]'hj = (let sk := slices[s - 2 * n]'hk; sk[j]'hj') := by subst heq_ls; rfl
                  rw [hge_eq]; exact hjt
                · intro hall j hj; rw [List.mem_range] at hj
                  have hj' : j < (slices[s - 2 * n]'hk).length := (by rwa [← heq_ls]); dsimp only [Function.comp_apply]
                  rw [he0'_slice (s - 2 * n) j hk hj']; have hjt := hall (ls[j]'hj) (List.getElem_mem hj)
                  have hge_eq : (let sk := slices[s - 2 * n]'hk; sk[j]'hj') = ls[j]'hj := by subst heq_ls; rfl
                  rw [hge_eq]; exact hjt
              rw [hrange_all _ rfl]; dsimp only [slices]; rw [List.getElem_map]; set g0 := L0[s - 2 * n]'hs_lt
              have hg0_pol : g0.1 = false := hpol_alt; have hg0_val := hC_lv.1 g0 (List.getElem_mem hs_lt)
              dsimp only [expandGate]; simp only [hg0_pol, Bool.false_eq_true, ↓reduceIte, List.all_map]
              have hd := distList_eval_cnf (OracleCircuit.lookup base') (g0.2.map (litCNF N m n))
              have hcomp : (MixedLayeredCircuit.evalGate base' ∘ fun cl => (false, cl)) =
                  (fun cl : List ℕ => cl.any (OracleCircuit.lookup base')) :=
                funext fun _ => rfl
              rw [hcomp, hd, List.any_map]
              have hl0_ev : (g0.2.any ((fun Cs : List (List ℕ) =>
                  Cs.all fun c => c.any (OracleCircuit.lookup base')) ∘ litCNF N m n)) =
                  g0.2.any (OracleCircuit.lookup baseC) :=
                list_any_congr_mem fun s0 hs0 => hlitCNF_ev s0 (hg0_val s0 hs0)
              rw [hl0_ev]; dsimp only [e0C, OracleCircuit.lookup]
              rw [List.getElem?_append_right (by rw [hbaseC_len]; exact hs_ge), hbaseC_len,
                List.getElem?_eq_getElem (by rw [List.length_map]; exact hs_lt), Option.getD_some, List.getElem_map]
              simp only [MixedLayeredCircuit.evalGate, g0, hg0_pol, Bool.false_eq_true, ↓reduceIte]
          have hstep_rest : ∀ (ls : List (List (Bool × List ℕ))) (p1 p2 : List Bool),
              w1_old ≤ p2.length → p1.length = w1_new + (p2.length - w1_old) → (∀ s, w1_old ≤ s → s < p2.length →
                OracleCircuit.lookup p1 (shiftRest s) = OracleCircuit.lookup p2 s) →
              MixedLayeredCircuit.LayersValid p2.length ls → (∀ Lay ∈ ls, ∀ g ∈ Lay, ∀ s ∈ g.2, w1_old ≤ s) →
              let o1 := MixedLayeredCircuit.evalLayers p1 (ls.map fun Lay => Lay.map fun g => (g.1, g.2.map shiftRest))
              let o2 := MixedLayeredCircuit.evalLayers p2 ls
              o1.length = w1_new + (o2.length - w1_old) ∧
                ∀ s, w1_old ≤ s → s < o2.length →
                  OracleCircuit.lookup o1 (shiftRest s) = OracleCircuit.lookup o2 s := fun ls => by
            induction ls with
            | nil => intro _ _ _ hlen hm _ _; exact ⟨hlen, hm⟩
            | cons Lay ls ih =>
                intro p1 p2 hwp2 hlen hm ⟨hL, hls⟩ hge; dsimp only
                simp only [List.map_cons, MixedLayeredCircuit.evalLayers]
                have hgate_eq : (Lay.map fun g => (g.1, g.2.map shiftRest)).map
                    (MixedLayeredCircuit.evalGate p1) =
                    Lay.map (MixedLayeredCircuit.evalGate p2) := by
                  rw [List.map_map]; refine List.map_congr_left fun g hg => ?_
                  dsimp only [Function.comp_apply, MixedLayeredCircuit.evalGate]; cases g.1
                  · simp only [Bool.false_eq_true, ↓reduceIte, List.any_map]
                    exact list_any_congr_mem fun s hs => hm s (hge Lay (List.mem_cons_self ..) g hg s hs) (hL g hg s hs)
                  · simp only [↓reduceIte, List.all_map]
                    exact list_all_congr_mem fun s hs => hm s (hge Lay (List.mem_cons_self ..) g hg s hs) (hL g hg s hs)
                rw [hgate_eq]
                refine ih _ _ (by rw [List.length_append]; omega)
                  (by rw [List.length_append, List.length_append, List.length_map]; omega)
                  (fun s hws hslt => ?_)
                  (by rw [List.length_append, List.length_map]; exact hls)
                  (fun Lay' hLay' => hge Lay' (List.mem_cons_of_mem _ hLay'))
                by_cases hsp2 : s < p2.length
                · have hsw : shiftRest s < p1.length := by dsimp only [shiftRest]; omega
                  dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_left hsw, List.getElem?_append_left hsp2]
                  exact hm s hws hsp2
                · have hsw_ge : p1.length ≤ shiftRest s := by dsimp only [shiftRest]; omega
                  have hsub_eq : shiftRest s - p1.length = s - p2.length := by dsimp only [shiftRest]; omega
                  dsimp only [OracleCircuit.lookup]
                  rw [List.getElem?_append_right hsw_ge, hsub_eq, List.getElem?_append_right (Nat.le_of_not_lt hsp2)]
          let e1' := e0' ++ L1'.map (MixedLayeredCircuit.evalGate e0')
          let e1C := e0C ++ L1.map (MixedLayeredCircuit.evalGate e0C)
          have he1'_len : e1'.length = w1_new + L1.length := by
            change (e0' ++ L1'.map (MixedLayeredCircuit.evalGate e0')).length = _
            rw [List.length_append, hL1_eq, he0'_len, List.length_map]
          have he1C_len : e1C.length = w1_old + L1.length := by
            change (e0C ++ L1.map (MixedLayeredCircuit.evalGate e0C)).length = _
            rw [List.length_append, he0C_len, List.length_map]
          have he1_match : ∀ s, w1_old ≤ s → s < e1C.length →
              OracleCircuit.lookup e1' (shiftRest s) = OracleCircuit.lookup e1C s :=
            fun s hws hslt => by
              dsimp only [e1', e1C, shiftRest, OracleCircuit.lookup]
              rw [hL1_eq, List.getElem?_append_right (by rw [he0'_len]; omega), he0'_len,
                Nat.add_sub_cancel_left, List.getElem?_append_right (by rwa [he0C_len])]
              rw [he0C_len]
          have hres := hstep_rest rest e1' e1C
            (by rw [he1C_len]; omega)
            (by rw [he1'_len, he1C_len]; omega)
            he1_match
            (by rw [he1C_len]; exact hC_lv.2.2)
            hrest_ge
          have hout_lt_o2 : C.output < (MixedLayeredCircuit.evalLayers e1C rest).length := by
            rw [mixed_evalLayers_length]; dsimp only [e1C]; rw [List.length_append, he0C_len, List.length_map]
            dsimp only [MixedLayeredCircuit.wiresAfter] at hC_out_lt; exact hC_out_lt
          dsimp only [MixedLayeredCircuit.eval]
          change OracleCircuit.lookup (MixedLayeredCircuit.evalLayers base' C'.layers) C'.output =
            OracleCircuit.lookup (MixedLayeredCircuit.evalLayers baseC C.layers) C.output
          rw [hC'_def, hCL, hTL]; dsimp only [MixedLayeredCircuit.evalLayers]; exact hres.2 C.output hout_ge hout_lt_o2

/-! ## Section 2: Recursive `AC⁰` Smooth Threshold Degree (`Corollary 5.21`, `Theorems 5.22–5.23`) -/
/-- Polynomial-dominates-polylog threshold helper: for any `ε > 0`, `C > 0`, and `B : ℕ`, there exists `X₀ ≥ 2` such
that `C * (1 + Real.log x) ^ B ≤ x ^ ε` for all `x ≥ X₀`. -/
private theorem exists_rpow_ge_mul_log_pow_aux {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) (B : ℕ) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ x : ℝ, (X₀ : ℝ) ≤ x → C * (1 + Real.log x) ^ B ≤ x ^ ε := by
  let δ : ℝ := ε / (2 * ((B : ℝ) + 1)); have hδ : 0 < δ := (by positivity)
  have hlog_bd : ∀ x : ℝ, 1 ≤ x → 1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := fun x hx => by
    have hx_pos : 0 < x := by linarith
    have h1 : δ * Real.log x ≤ x ^ δ := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ); rw [Real.log_rpow hx_pos] at this; linarith
    have h2 : Real.log x ≤ x ^ δ / δ := (le_div_iff₀' hδ).mpr h1; have h3 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
    calc 1 + Real.log x ≤ x ^ δ + x ^ δ / δ := by linarith
      _ = (1 + 1 / δ) * x ^ δ := by ring
  let K : ℝ := C * (1 + 1 / δ) ^ B; have hK : 0 < K := (by positivity)
  let X₀ : ℕ := max 2 (Nat.ceil (K ^ (2 / ε))); refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by have : (2 : ℝ) ≤ (X₀ : ℝ) := (by exact_mod_cast le_max_left 2 _); linarith
  have hx_pos : 0 < x := by linarith
  have hpow_le : (1 + Real.log x) ^ B ≤ (1 + 1 / δ) ^ B * x ^ ((B : ℝ) * δ) := by
    calc (1 + Real.log x) ^ B ≤ ((1 + 1 / δ) * x ^ δ) ^ B :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg hx1]) (hlog_bd x hx1) B
      _ = (1 + 1 / δ) ^ B * (x ^ δ) ^ B := mul_pow _ _ B
      _ = (1 + 1 / δ) ^ B * x ^ ((B : ℝ) * δ) := by
          rw [← Real.rpow_natCast (x ^ δ) B, ← Real.rpow_mul hx_pos.le, mul_comm δ]
  have hK_le : K ≤ x ^ (ε / 2) := by
    have hce : K ^ (2 / ε) ≤ x :=
      (Nat.le_ceil _).trans ((by exact_mod_cast le_max_right 2 _ : (Nat.ceil (K ^ (2 / ε)) : ℝ) ≤ (X₀ : ℝ)).trans hx)
    have hr := Real.rpow_le_rpow (by positivity) hce (show (0 : ℝ) ≤ ε / 2 by positivity)
    rw [← Real.rpow_mul hK.le] at hr; have hmul : (2 / ε) * (ε / 2) = 1 := (by field_simp [hε.ne'])
    rw [hmul, Real.rpow_one] at hr; exact hr
  have hexp_le : ε / 2 + (B : ℝ) * δ ≤ ε := by
    dsimp only [δ]; have hle : (B : ℝ) / ((B : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc ε / 2 + (B : ℝ) * (ε / (2 * ((B : ℝ) + 1))) = ε / 2 + (ε / 2) * ((B : ℝ) / ((B : ℝ) + 1)) := by
          field_simp [show (B : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ ε / 2 + (ε / 2) * 1 := by linarith [mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ ε / 2 by positivity)]
      _ = ε := by ring
  calc C * (1 + Real.log x) ^ B ≤ C * ((1 + 1 / δ) ^ B * x ^ ((B : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left hpow_le hC.le
    _ = K * x ^ ((B : ℝ) * δ) := by dsimp only [K]; ring
    _ ≤ x ^ (ε / 2) * x ^ ((B : ℝ) * δ) := mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = x ^ (ε / 2 + (B : ℝ) * δ) := (Real.rpow_add hx_pos _ _).symm
    _ ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
/-- Bounds on `ℓ = ceilLog2 (n * m + 1)`, `L = 6 * ℓ`, and `θ = N / L` used in Corollary 5.21. -/
private theorem cor521_theta_bounds {N n m ℓ L θ : ℕ} {C κ : ℝ}
    (hℓ_def : ℓ = ceilLog2 (n * m + 1)) (hL_def : L = 6 * ℓ) (hθ_def : θ = N / L)
    (hn2 : 2 ≤ n) (hm1 : 1 ≤ m) (h2nm : 2 * (n * m) ≤ N) (hC1 : 1 ≤ C) (hκ_def : κ = 1 / (200 * C))
    (hnm_prod : (n : ℝ) * (m : ℝ) ≤ κ * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 2)
    (h48 : 48 * (1 + Real.log (N : ℝ)) ≤ (N : ℝ)) :
    1 ≤ ℓ ∧ 1 ≤ θ ∧ 2 * θ ≤ N ∧ ℓ ≤ 2 * (Nat.log 2 N + 1) ∧
    2 ^ L ≤ 64 * (N + 2) ^ 6 ∧ (N : ℝ) / (48 * (1 + Real.log (N : ℝ))) ≤ (θ : ℝ) ∧
    C * ((n * m : ℕ) : ℝ) * (1 + Real.log ((2 * n * m : ℕ) : ℝ)) ≤ (θ : ℝ) := by
  have hN_pos_nat : 0 < N := by have := Nat.mul_pos (by omega : 0 < n) hm1; omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos_nat; have hN_pos : (0 : ℝ) < (N : ℝ) := (by linarith)
  obtain ⟨LN, hLN_def⟩ : ∃ LN : ℝ, LN = 1 + Real.log (N : ℝ) := ⟨_, rfl⟩
  have hLN_ge1 : 1 ≤ LN := (by rw [hLN_def]; linarith [Real.log_nonneg hN_ge1]); have hLN_pos : 0 < LN := (by linarith)
  have hnm_le_N : n * m ≤ N := (by omega); rw [← hLN_def] at hnm_prod h48 ⊢
  have hℓ_pos : 1 ≤ ℓ := by rw [hℓ_def]; exact ceilLog2_succ_pos (Nat.mul_pos (by omega) hm1)
  have hL_ge6 : 6 ≤ L := by rw [hL_def]; omega
  have hℓ_le_logN : ℓ ≤ 2 * (Nat.log 2 N + 1) := by
    rw [hℓ_def]; unfold ceilLog2; have hnm_N2 : n * m + 1 ≤ N ^ 2 := (by nlinarith)
    have hpow : N ^ 2 < 2 ^ (2 * (Nat.log 2 N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      calc N ^ 2 < (2 ^ (Nat.log 2 N + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        _ = 2 ^ (2 * (Nat.log 2 N + 1)) := by rw [← pow_mul, mul_comm]
    exact (Nat.clog_mono_right 2 hnm_N2).trans (Nat.clog_le_of_le_pow hpow.le)
  have h2L_pow : 2 ^ L ≤ 64 * (N + 2) ^ 6 := by
    have hlt1 : 1 < n * m + 1 := by have := Nat.mul_pos (by omega : 0 < n) hm1; omega
    have hprev_lt : 2 ^ (Nat.clog 2 (n * m + 1) - 1) < n * m + 1 := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hlt1
    have hclog_pos : 1 ≤ Nat.clog 2 (n * m + 1) := by rwa [hℓ_def] at hℓ_pos
    have h2ℓ : 2 ^ ℓ ≤ 2 * (N + 2) := by
      rw [hℓ_def]; unfold ceilLog2
      calc 2 ^ Nat.clog 2 (n * m + 1)
          = 2 ^ (Nat.clog 2 (n * m + 1) - 1 + 1) := by rw [Nat.sub_add_cancel hclog_pos]
        _ = 2 * 2 ^ (Nat.clog 2 (n * m + 1) - 1) := pow_succ' 2 _
        _ ≤ 2 * (n * m + 1) := Nat.mul_le_mul_left 2 hprev_lt.le
        _ ≤ 2 * (N + 2) := by omega
    calc 2 ^ L = (2 ^ ℓ) ^ 6 := by rw [hL_def, ← pow_mul, mul_comm]
      _ ≤ (2 * (N + 2)) ^ 6 := Nat.pow_le_pow_left h2ℓ 6
      _ = 64 * (N + 2) ^ 6 := by ring
  have hL_le_24LN : (L : ℝ) ≤ 24 * LN := by
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hnatlog : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h2pow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hlog := Real.log_le_log (by positivity) h2pow; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      linarith [mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg (Nat.log 2 N))]
    have hℓR : (ℓ : ℝ) ≤ 2 * ((Nat.log 2 N : ℝ) + 1) := by exact_mod_cast hℓ_le_logN
    have hLR : (L : ℝ) = 6 * (ℓ : ℝ) := (by rw [hL_def]; push_cast; rfl); rw [hLN_def]; linarith
  have hθ_ge : (N : ℝ) / (48 * LN) ≤ (θ : ℝ) := by
    have h2L_le_N : 2 * L ≤ N := by exact_mod_cast (show 2 * (L : ℝ) ≤ (N : ℝ) by linarith)
    have hN_lt : (N : ℝ) < ((θ + 1 : ℕ) : ℝ) * (L : ℝ) := by
      exact_mod_cast (show N < (θ + 1) * L by
        have := Nat.div_add_mod N L; have := Nat.mod_lt N (by omega : 0 < L); rw [hθ_def]; nlinarith)
    have hθ1' : 1 ≤ θ := by rw [hθ_def]; exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by omega)
    have hθ1R : (1 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hθ1'
    have h2θ : ((θ + 1 : ℕ) : ℝ) ≤ 2 * (θ : ℝ) := by push_cast; linarith
    have hθ_ge_half : (N : ℝ) / (2 * (L : ℝ)) ≤ (θ : ℝ) := by
      have : (N : ℝ) ≤ 2 * (θ : ℝ) * (L : ℝ) := hN_lt.le.trans (mul_le_mul_of_nonneg_right h2θ (Nat.cast_nonneg L))
      rw [div_le_iff₀ (by positivity)]; linarith
    exact (div_le_div_of_nonneg_left hN_pos.le (by positivity) (by linarith)).trans hθ_ge_half
  have h2θ_le_N : 2 * θ ≤ N := by
    have : θ * 6 ≤ N := (by rw [hθ_def]; exact (Nat.mul_le_mul_left _ hL_ge6).trans (Nat.div_mul_le_self N L)); omega
  have hθ1 : 1 ≤ θ := by
    have : (0 : ℝ) < (θ : ℝ) := lt_of_lt_of_le (by positivity) hθ_ge; have : 0 < θ := (by exact_mod_cast this); omega
  have hθ_cond : C * ((n * m : ℕ) : ℝ) * (1 + Real.log ((2 * n * m : ℕ) : ℝ)) ≤ (θ : ℝ) := by
    have h2nm' : 2 * n * m ≤ N := by rw [Nat.mul_assoc]; exact h2nm
    have h2nm_pos' : 1 ≤ 2 * n * m := by rw [Nat.mul_assoc]; exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hm1)
    have h2nm_R : ((2 * n * m : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2nm'
    have h2nm_ge1 : (1 : ℝ) ≤ ((2 * n * m : ℕ) : ℝ) := Nat.one_le_cast.mpr h2nm_pos'
    have hlog_2nm : 1 + Real.log ((2 * n * m : ℕ) : ℝ) ≤ LN := by
      rw [hLN_def]; linarith [Real.log_le_log (by linarith) h2nm_R]
    have hnm_cast : ((n * m : ℕ) : ℝ) ≤ κ * (N : ℝ) / LN ^ 2 := by push_cast; exact hnm_prod
    calc C * ((n * m : ℕ) : ℝ) * (1 + Real.log ((2 * n * m : ℕ) : ℝ))
        ≤ C * (κ * (N : ℝ) / LN ^ 2) * LN :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnm_cast (by linarith)) hlog_2nm
            (by linarith [Real.log_nonneg h2nm_ge1]) (by rw [hκ_def]; positivity)
      _ = (N : ℝ) / (200 * LN) := by rw [hκ_def]; field_simp [hLN_pos.ne', (show C ≠ 0 by linarith)]
      _ ≤ (N : ℝ) / (48 * LN) := div_le_div_of_nonneg_left hN_pos.le (by positivity) (by linarith)
      _ ≤ (θ : ℝ) := hθ_ge
  exact ⟨hℓ_pos, hθ1, h2θ_le_N, hℓ_le_logN, h2L_pow, hθ_ge, hθ_cond⟩
/-- Two-sided `T_prev` sandwich (`T_prev ≤ 4^β · T_next` and lower bound on `⌊c'' · T_prev⌋`) for Corollary 5.21's
recursive parameter selection. -/
private theorem cor521_Tprev_bounds {N n B_b : ℕ}
    {α β c'' κ LN Ln n_r m_r T_prev T_next : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hc''0 : 0 < c'')
    (hc''1 : α = 1 → β = 0 ∧ 1 ≤ c'') (hBb_def : B_b = Nat.ceil β + 1)
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hLN_ge1 : 1 ≤ LN) (hLN_pos : 0 < LN)
    (hLn_ge_quarter : LN / 4 ≤ Ln) (hLn_le_LN : Ln ≤ LN) (hLn_pos : 0 < Ln) (hκ_pos : 0 < κ) (hκ_le1 : κ ≤ 1)
    (hnr_pos : 0 < n_r) (hmr_ge4 : 4 ≤ m_r) (hn_le : (n : ℝ) ≤ n_r) (hn_half : n_r / 2 ≤ (n : ℝ))
    (hn_ge_N14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ))
    (hTp_def : T_prev = (n : ℝ) ^ (1 - α) / Ln ^ β) (hTn_pos : 0 < T_next)
    (hnr_LN_eq : n_r * LN = κ ^ (1 / (1 + α)) * T_next) (hmr_mul_ratio : m_r * (n_r ^ (1 - α) / LN ^ β) = n_r)
    (hX5 : α < 1 → (2 / c'') * LN ^ B_b ≤ (N : ℝ) ^ ((1 - α) / 4)) :
    T_prev ≤ (4 : ℝ) ^ β * T_next ∧ (min 1 c'' / 4) * (n_r ^ (1 - α) / LN ^ β) ≤ (Nat.floor (c'' * T_prev) : ℝ) := by
  have h1a_pos : 0 < 1 + α := by linarith
  have hTprev_ub : T_prev ≤ (4 : ℝ) ^ β * T_next := by
    have hn_pow : (n : ℝ) ^ (1 - α) ≤ n_r ^ (1 - α) := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by linarith)
    have hLn_pow : (LN / 4) ^ β ≤ Ln ^ β := Real.rpow_le_rpow (by positivity) hLn_ge_quarter hβ0
    have h1 : T_prev ≤ n_r ^ (1 - α) / (LN / 4) ^ β := by
      rw [hTp_def]; exact div_le_div₀ (by positivity) hn_pow (by positivity) hLn_pow
    have h2 : n_r ^ (1 - α) / (LN / 4) ^ β = (4 : ℝ) ^ β * (n_r ^ (1 - α) / LN ^ β) := by
      rw [Real.div_rpow hLN_pos.le (by norm_num)]; field_simp [(Real.rpow_pos_of_pos hLN_pos β).ne']
    have hratio_le_nr : n_r ^ (1 - α) / LN ^ β ≤ n_r := by
      conv_rhs => rw [← hmr_mul_ratio]
      exact le_mul_of_one_le_left (by positivity) (show (1 : ℝ) ≤ m_r by linarith)
    have hnr_le_Tnext : n_r ≤ T_next := by
      have hκ_pow : κ ^ (1 / (1 + α)) ≤ 1 := Real.rpow_le_one hκ_pos.le hκ_le1 (by positivity)
      calc n_r ≤ n_r * LN := le_mul_of_one_le_right hnr_pos.le hLN_ge1
        _ = κ ^ (1 / (1 + α)) * T_next := hnr_LN_eq
        _ ≤ 1 * T_next := mul_le_mul_of_nonneg_right hκ_pow hTn_pos.le
        _ = T_next := one_mul _
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left (hratio_le_nr.trans hnr_le_Tnext) (by positivity))
  refine ⟨hTprev_ub, ?_⟩
  by_cases hα_eq1 : α = 1
  · obtain ⟨hβ_eq0, hc1⟩ := hc''1 hα_eq1
    have hTp1 : T_prev = 1 := by rw [hTp_def, hα_eq1, hβ_eq0, sub_self, Real.rpow_zero, Real.rpow_zero, div_one]
    have hrat1 : n_r ^ (1 - α) / LN ^ β = 1 := by rw [hα_eq1, hβ_eq0, sub_self, Real.rpow_zero, Real.rpow_zero, div_one]
    have hfl1 : (1 : ℝ) ≤ (Nat.floor (c'' * T_prev) : ℝ) := by
      have : 1 ≤ Nat.floor (c'' * T_prev) := Nat.one_le_iff_ne_zero.mpr fun hz => by
        have hlt := Nat.lt_floor_add_one (c'' * T_prev); rw [hz, hTp1] at hlt; norm_num at hlt; linarith
      exact_mod_cast this
    rw [hrat1]; linarith [min_le_left (1 : ℝ) c'']
  · have hα_lt1 : α < 1 := lt_of_le_of_ne hα1 hα_eq1
    have hTp_lb : (1 / 2) * (n_r ^ (1 - α) / LN ^ β) ≤ T_prev := by
      have h1 : (n_r / 2) ^ (1 - α) ≤ (n : ℝ) ^ (1 - α) := Real.rpow_le_rpow (by positivity) hn_half (by linarith)
      have h2 : (2 : ℝ) ^ (1 - α) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have h3 : n_r ^ (1 - α) / 2 ≤ (n : ℝ) ^ (1 - α) := by
        rw [Real.div_rpow hnr_pos.le (by norm_num)] at h1
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h2).trans h1
      have h4 : Ln ^ β ≤ LN ^ β := Real.rpow_le_rpow hLn_pos.le hLn_le_LN hβ0; rw [hTp_def]
      calc (1 / 2) * (n_r ^ (1 - α) / LN ^ β) = (n_r ^ (1 - α) / 2) / LN ^ β := by ring
        _ ≤ (n : ℝ) ^ (1 - α) / Ln ^ β := div_le_div₀ (by positivity) h3 (Real.rpow_pos_of_pos hLn_pos β) h4
    have hTp_ge2 : 2 ≤ c'' * T_prev := by
      have h5 := hX5 hα_lt1
      have hLn_Bb : Ln ^ β ≤ LN ^ B_b := by
        rw [← Real.rpow_natCast, hBb_def]
        exact (Real.rpow_le_rpow hLn_pos.le hLn_le_LN hβ0).trans
          (Real.rpow_le_rpow_of_exponent_le hLN_ge1 ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
      have hN_n : (N : ℝ) ^ ((1 - α) / 4) ≤ (n : ℝ) ^ (1 - α) := by
        calc (N : ℝ) ^ ((1 - α) / 4) = ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ (1 - α) := by
              rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
          _ ≤ (n : ℝ) ^ (1 - α) := Real.rpow_le_rpow (by positivity) hn_ge_N14 (by linarith)
      have h6 : (2 / c'') * Ln ^ β ≤ (n : ℝ) ^ (1 - α) :=
        ((mul_le_mul_of_nonneg_left hLn_Bb (by positivity)).trans h5).trans hN_n
      rw [hTp_def, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hLn_pos β)]
      have hmul := mul_le_mul_of_nonneg_left h6 hc''0.le
      have hsimp : c'' * (2 / c'' * Ln ^ β) = 2 * Ln ^ β := (by field_simp [hc''0.ne']); linarith
    have hfl_half : (c'' * T_prev) / 2 ≤ (Nat.floor (c'' * T_prev) : ℝ) := by
      have := Nat.lt_floor_add_one (c'' * T_prev); linarith
    calc (min 1 c'' / 4) * (n_r ^ (1 - α) / LN ^ β)
        ≤ (c'' / 4) * (n_r ^ (1 - α) / LN ^ β) :=
          mul_le_mul_of_nonneg_right (by linarith [min_le_right (1 : ℝ) c'']) (by positivity)
      _ = (c'' / 2) * ((1 / 2) * (n_r ^ (1 - α) / LN ^ β)) := by ring
      _ ≤ (c'' / 2) * T_prev := mul_le_mul_of_nonneg_left hTp_lb (by positivity)
      _ = (c'' * T_prev) / 2 := by ring
      _ ≤ (Nat.floor (c'' * T_prev) : ℝ) := hfl_half
/-- Selection of `d = ⌊c_d · n_r⌋` and verification of Theorem 5.19's degree conditions plus the next-level output
degree and smoothness bounds in Corollary 5.21. -/
private theorem cor521_d_and_smooth_bounds {N n m ℓ θ : ℕ}
    {α β c' c'' C κ c_d LN n_r m_r T_prev T_next : ℝ} (hα0 : 0 < α) (hc'0 : 0 < c') (hc''0 : 0 < c'') (hC1 : 1 ≤ C)
    (hκ_def : κ = 1 / (200 * C)) (hκ_pos : 0 < κ) (hκ_le1 : κ ≤ 1)
    (hcd_def : c_d = min 1 c'' / (8 * C)) (hcd_pos : 0 < c_d) (hcd_le1 : c_d ≤ 1)
    (hN_ge1 : (1 : ℝ) ≤ (N : ℝ)) (hN_pos : (0 : ℝ) < (N : ℝ)) (hLN_def : LN = 1 + Real.log (N : ℝ)) (hLN_pos : 0 < LN)
    (hm1 : 1 ≤ m) (hθ1 : 1 ≤ θ) (h2θ_le_N : 2 * θ ≤ N) (hℓ_def : ℓ = ceilLog2 (n * m + 1))
    (hnr_pos : 0 < n_r) (hmr_pos : 0 < m_r)
    (hn_half : n_r / 2 ≤ (n : ℝ)) (hm_le : (m : ℝ) ≤ m_r) (hm_half : m_r / 2 ≤ (m : ℝ)) (h2cd_nr : 2 / c_d ≤ n_r)
    (hprod_nm : n_r * m_r = κ * (N : ℝ) / LN ^ 2) (hθ_ge : (N : ℝ) / (48 * LN) ≤ (θ : ℝ))
    (hTn_pos : 0 < T_next) (hnr_LN_eq : n_r * LN = κ ^ (1 / (1 + α)) * T_next)
    (hmr_mul_ratio : m_r * (n_r ^ (1 - α) / LN ^ β) = n_r) (hTprev_ub : T_prev ≤ (4 : ℝ) ^ β * T_next)
    (hDf_lb : (min 1 c'' / 4) * (n_r ^ (1 - α) / LN ^ β) ≤ (Nat.floor (c'' * T_prev) : ℝ))
    (hX3 : (4 / κ) * LN ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2)) :
    ∃ d : ℕ,
      1 ≤ d ∧ (d : ℝ) ≤ (1 / C) * ((m * Nat.floor (c'' * T_prev) : ℕ) : ℝ) ∧
      (d : ℝ) ≤ (1 / C) * (θ : ℝ) / (4 * (m : ℝ) * (1 + Real.log ((2 * θ : ℕ) : ℝ))) ∧
      Nat.floor (((c_d / 4) * κ ^ (1 / (1 + α))) * T_next) ≤ d * (ℓ + 1) ∧
      Real.exp (-(c' * (4 : ℝ) ^ β + 30) * T_next) ≤ Real.exp (-c' * T_prev) * ((θ : ℝ) ^ (30 * d))⁻¹ := by
  have h1a_pos : 0 < 1 + α := (by linarith); obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = Nat.floor (c_d * n_r) := ⟨_, rfl⟩
  have hcdn_ge2 : 2 ≤ c_d * n_r := by
    have hmul := mul_le_mul_of_nonneg_left h2cd_nr hcd_pos.le
    have hsimp : c_d * (2 / c_d) = 2 := (by field_simp [hcd_pos.ne']); linarith
  have hd_le : (d : ℝ) ≤ c_d * n_r := hd_def ▸ Nat.floor_le (by positivity)
  have hd_half : (c_d / 2) * n_r ≤ (d : ℝ) := by have := hd_def ▸ Nat.lt_floor_add_one (c_d * n_r); linarith
  have hd1 : 1 ≤ d := by exact_mod_cast (show (1 : ℝ) ≤ (d : ℝ) by linarith)
  have hd_le_nr : (d : ℝ) ≤ n_r := hd_le.trans (mul_le_of_le_one_left hnr_pos.le hcd_le1)
  have hd_cond1 : (d : ℝ) ≤ (1 / C) * ((m * Nat.floor (c'' * T_prev) : ℕ) : ℝ) := by
    push_cast
    calc (d : ℝ) ≤ c_d * n_r := hd_le
      _ = (min 1 c'' / (8 * C)) * (m_r * (n_r ^ (1 - α) / LN ^ β)) := by
          rw [hcd_def, hmr_mul_ratio]
      _ = (1 / C) * ((m_r / 2) * ((min 1 c'' / 4) * (n_r ^ (1 - α) / LN ^ β))) := by ring
      _ ≤ (1 / C) * ((m : ℝ) * (Nat.floor (c'' * T_prev) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hm_half hDf_lb (by positivity) (by positivity)) (by positivity)
  have hd_cond2 : (d : ℝ) ≤ (1 / C) * (θ : ℝ) / (4 * (m : ℝ) * (1 + Real.log ((2 * θ : ℕ) : ℝ))) := by
    have h2θ_ge1 : (1 : ℝ) ≤ ((2 * θ : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_2θ_pos : 0 < 1 + Real.log ((2 * θ : ℕ) : ℝ) := by linarith [Real.log_nonneg h2θ_ge1]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hlog_2θ : 1 + Real.log ((2 * θ : ℕ) : ℝ) ≤ LN := by
      rw [hLN_def]; linarith [Real.log_le_log (by linarith) (Nat.cast_le.mpr h2θ_le_N)]
    have hden_le : 4 * (m : ℝ) * (1 + Real.log ((2 * θ : ℕ) : ℝ)) ≤ 4 * m_r * LN :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hlog_2θ hlog_2θ_pos.le (by positivity)
    have h1 : (1 / C) * ((N : ℝ) / (48 * LN)) / (4 * m_r * LN) ≤
        (1 / C) * (θ : ℝ) / (4 * (m : ℝ) * (1 + Real.log ((2 * θ : ℕ) : ℝ))) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hθ_ge (by positivity)) (by positivity) hden_le
    have h2 : n_r ≤ (1 / C) * ((N : ℝ) / (48 * LN)) / (4 * m_r * LN) := by
      have hN_eq : (N : ℝ) / LN ^ 2 = 200 * C * (n_r * m_r) := by
        rw [hprod_nm, hκ_def]; field_simp [(show C ≠ 0 by linarith), hLN_pos.ne']
      have hrew : (1 / C) * ((N : ℝ) / (48 * LN)) / (4 * m_r * LN) = ((N : ℝ) / LN ^ 2) / (192 * C * m_r) := by
        field_simp [hLN_pos.ne', hmr_pos.ne', (show C ≠ 0 by linarith)]; ring
      rw [hrew, hN_eq]
      have hcan : 200 * C * (n_r * m_r) / (192 * C * m_r) = (200 / 192 : ℝ) * n_r := by
        field_simp [hmr_pos.ne', (show C ≠ 0 by linarith)]
      rw [hcan]; linarith
    exact hd_le_nr.trans (h2.trans h1)
  have hdeg_out : Nat.floor (((c_d / 4) * κ ^ (1 / (1 + α))) * T_next) ≤ d * (ℓ + 1) := by
    have hN_sq : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have h4sqrt : 4 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ n_r * m_r := by
      rw [hprod_nm, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hX3 (show (0 : ℝ) ≤ κ * (N : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      have hlhs : κ * (N : ℝ) ^ ((1 : ℝ) / 2) * (4 / κ * LN ^ 2) =
          4 * (N : ℝ) ^ ((1 : ℝ) / 2) * LN ^ 2 := by field_simp [hκ_pos.ne']
      have hrhs : κ * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = κ * (N : ℝ) := by rw [mul_assoc, ← hN_sq]
      linarith
    have hnm_sqrt : (N : ℝ) ^ ((1 : ℝ) / 2) < (2 : ℝ) ^ ℓ := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) * (m : ℝ) :=
        (by linarith : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (n_r / 2) * (m_r / 2)).trans
          (mul_le_mul hn_half hm_half (by positivity) (Nat.cast_nonneg _))
      have h2 : ((n * m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by
        rw [hℓ_def]; exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n * m + 1)
      push_cast at h2; linarith
    have hℓ1_ge : LN / 2 ≤ (ℓ : ℝ) + 1 := by
      have hlog := Real.log_lt_log (by positivity) hnm_sqrt; rw [Real.log_rpow hN_pos, Real.log_pow] at hlog
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
      have : (ℓ : ℝ) * Real.log 2 ≤ (ℓ : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hlog2_le1
      rw [hLN_def]; linarith
    have hprod_out : ((c_d / 4) * κ ^ (1 / (1 + α))) * T_next ≤ ((d * (ℓ + 1) : ℕ) : ℝ) := by
      push_cast
      calc ((c_d / 4) * κ ^ (1 / (1 + α))) * T_next
          = (c_d / 4) * (κ ^ (1 / (1 + α)) * T_next) := by ring
        _ = (c_d / 4) * (n_r * LN) := by rw [← hnr_LN_eq]
        _ = ((c_d / 2) * n_r) * (LN / 2) := by ring
        _ ≤ (d : ℝ) * ((ℓ : ℝ) + 1) := mul_le_mul hd_half hℓ1_ge (by positivity) (Nat.cast_nonneg d)
    exact Nat.floor_le_of_le hprod_out
  have hsmooth_out : Real.exp (-(c' * (4 : ℝ) ^ β + 30) * T_next) ≤
      Real.exp (-c' * T_prev) * ((θ : ℝ) ^ (30 * d))⁻¹ := by
    have hθ_le_N : (θ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    have hpow_exp : ((θ : ℝ) ^ (30 * d)) ≤ Real.exp (30 * T_next) := by
      calc (θ : ℝ) ^ (30 * d) ≤ (N : ℝ) ^ (30 * d) :=
            pow_le_pow_left₀ (Nat.cast_nonneg θ) hθ_le_N _
        _ = (Real.exp (Real.log (N : ℝ))) ^ (30 * d) := by rw [Real.exp_log hN_pos]
        _ = Real.exp (((30 * d : ℕ) : ℝ) * Real.log (N : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (30 * T_next) := by
            refine Real.exp_le_exp.mpr ?_
            have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
            have hlogN_le : Real.log (N : ℝ) ≤ LN := by rw [hLN_def]; linarith
            have hκ_pow : κ ^ (1 / (1 + α)) ≤ 1 := Real.rpow_le_one hκ_pos.le hκ_le1 (by positivity)
            have h1 : (d : ℝ) * Real.log (N : ℝ) ≤ T_next := by
              calc (d : ℝ) * Real.log (N : ℝ) ≤ n_r * LN :=
                    mul_le_mul hd_le_nr hlogN_le hlogN_nn hnr_pos.le
                _ = κ ^ (1 / (1 + α)) * T_next := hnr_LN_eq
                _ ≤ 1 * T_next := mul_le_mul_of_nonneg_right hκ_pow hTn_pos.le
                _ = T_next := one_mul _
            push_cast; linarith
    have hinv_ge : Real.exp (-30 * T_next) ≤ ((θ : ℝ) ^ (30 * d))⁻¹ := by
      rw [show -30 * T_next = -(30 * T_next) by ring, Real.exp_neg]
      exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr (by omega : 0 < θ)) _) hpow_exp
    have hexp1 : Real.exp (-(c' * (4 : ℝ) ^ β) * T_next) ≤ Real.exp (-c' * T_prev) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hTprev_ub hc'0.le])
    calc Real.exp (-(c' * (4 : ℝ) ^ β + 30) * T_next)
        = Real.exp (-(c' * (4 : ℝ) ^ β) * T_next + (-30 * T_next)) := by congr 1; ring
      _ = Real.exp (-(c' * (4 : ℝ) ^ β) * T_next) * Real.exp (-30 * T_next) := Real.exp_add _ _
      _ ≤ Real.exp (-c' * T_prev) * ((θ : ℝ) ^ (30 * d))⁻¹ :=
          mul_le_mul hexp1 hinv_ge (Real.exp_pos _).le (Real.exp_pos _).le
  exact ⟨d, hd1, hd_cond1, hd_cond2, hdeg_out, hsmooth_out⟩
/-- Analytic parameter generator for Sherstov–Wu Lemma 5.20 and Corollary 5.21: given `α ∈ (0, 1]`, `β ≥ 0`, `c',
c'' > 0` (with `(α = 1 → β = 0 ∧ 1 ≤ c'')`), and Theorem 5.19's constant `C ≥ 1`, produces `N₀ ≥ 132` and `C'_step,
C''_step > 0` such that for every `N ≥ N₀`, there exist `(n, m, d)` satisfying all side conditions of
`sw19_theorem_5_19_boolean_smooth_amplification` and the next-level smooth threshold-degree bounds `exp(-C'_step ·
T_next)` and `⌊C''_step · T_next⌋`. -/
private theorem cor521_step_params {α β c' c'' C : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hc'0 : 0 < c') (hc''0 : 0 < c'') (hc''1 : α = 1 → β = 0 ∧ 1 ≤ c'') (hC1 : 1 ≤ C) :
    ∃ (N₀ : ℕ) (C'_step C''_step : ℝ),
      132 ≤ N₀ ∧ 0 < C'_step ∧ 0 < C''_step ∧ ∀ N : ℕ, N₀ ≤ N →
        ∃ (n m d : ℕ),
          let ℓ := ceilLog2 (n * m + 1); let L := 6 * ℓ
          let θ := N / L; let T_prev := (n : ℝ) ^ (1 - α) / (1 + Real.log (n : ℝ)) ^ β
          let T_next := (N : ℝ) ^ (1 / (1 + α)) / (1 + Real.log (N : ℝ)) ^ ((1 - α + β) / (1 + α))
          2 ≤ n ∧ n ≤ N ∧ 1 ≤ m ∧ n * m ≤ N ∧ 1 ≤ d ∧ ℓ ≤ 2 * (Nat.log 2 N + 1) ∧
          2 ^ L ≤ 64 * (N + 2) ^ 6 ∧ C * ((n * m : ℕ) : ℝ) * (1 + Real.log ((2 * n * m : ℕ) : ℝ)) ≤ (θ : ℝ) ∧
          (d : ℝ) ≤ (1 / C) * ((m * Nat.floor (c'' * T_prev) : ℕ) : ℝ) ∧
          (d : ℝ) ≤ (1 / C) * (θ : ℝ) / (4 * (m : ℝ) * (1 + Real.log ((2 * θ : ℕ) : ℝ))) ∧
          Nat.floor (C''_step * T_next) ≤ d * (ℓ + 1) ∧ Real.exp (-C'_step * T_next) ≤
            Real.exp (-c' * T_prev) * ((θ : ℝ) ^ (30 * d))⁻¹ := by
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = 1 / (200 * C) := ⟨_, rfl⟩; have hκ_pos : 0 < κ := (by rw [hκ_def]; positivity)
  have hκ_le1 : κ ≤ 1 := by rw [hκ_def, div_le_one (by positivity)]; linarith
  have h1a_pos : 0 < 1 + α := (by linarith); obtain ⟨c_d, hcd_def⟩ : ∃ c_d : ℝ, c_d = min 1 c'' / (8 * C) := ⟨_, rfl⟩
  have hcd_pos : 0 < c_d := by rw [hcd_def]; positivity
  have hcd_le1 : c_d ≤ 1 := by rw [hcd_def, div_le_one (by positivity)]; linarith [min_le_left (1 : ℝ) c'']
  obtain ⟨B_2b, hB2b_def⟩ : ∃ B_2b : ℕ, B_2b = Nat.ceil (2 + β) + 1 := ⟨_, rfl⟩
  obtain ⟨B_b, hBb_def⟩ : ∃ B_b : ℕ, B_b = Nat.ceil β + 1 := ⟨_, rfl⟩
  obtain ⟨M_base, hMb_def⟩ : ∃ M_base : ℝ, M_base = max (max 4 ((4 : ℝ) ^ (1 / α))) (2 / c_d) := ⟨_, rfl⟩
  have hMb_ge4 : 4 ≤ M_base := by rw [hMb_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hMb_pos : 0 < M_base := by linarith
  obtain ⟨X1, _, hX1⟩ := exists_rpow_ge_mul_log_pow_aux
    (ε := (1 : ℝ)) (C := M_base ^ (1 + α) / κ) zero_lt_one (by positivity) B_2b
  obtain ⟨X2, _, hX2⟩ := exists_rpow_ge_mul_log_pow_aux
    (ε := (1 : ℝ) / 2) (C := (2 : ℝ) ^ (1 + α) / κ) (by positivity) (by positivity) B_2b
  obtain ⟨X3, _, hX3⟩ := exists_rpow_ge_mul_log_pow_aux
    (ε := (1 : ℝ) / 2) (C := 4 / κ) (by positivity) (by positivity) 2
  obtain ⟨X4, _, hX4⟩ := exists_rpow_ge_mul_log_pow_aux (ε := (1 : ℝ)) (C := 48) zero_lt_one (by positivity) 1
  have hX5_ex : ∃ X5 : ℕ, ∀ x : ℝ, (X5 : ℝ) ≤ x → α < 1 → (2 / c'') * (1 + Real.log x) ^ B_b ≤ x ^ ((1 - α) / 4) := by
    by_cases hlt : α < 1
    · obtain ⟨X5, _, h5⟩ := exists_rpow_ge_mul_log_pow_aux
        (ε := (1 - α) / 4) (C := 2 / c'') (by linarith) (by positivity) B_b
      exact ⟨X5, fun x hx _ => h5 x hx⟩
    · exact ⟨2, fun _ _ h => (hlt h).elim⟩
  obtain ⟨X5, hX5⟩ := hX5_ex
  obtain ⟨N₀, hN0_def⟩ : ∃ N₀ : ℕ, N₀ = max (max (max X1 X2) (max X3 X4)) (max X5 132) := ⟨_, rfl⟩
  have hN0_132 : 132 ≤ N₀ := by rw [hN0_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨N₀, c' * (4 : ℝ) ^ β + 30, (c_d / 4) * κ ^ (1 / (1 + α)),
    hN0_132, by positivity, by positivity, fun N hN => ?_⟩
  have hN132 : 132 ≤ N := hN0_132.trans hN; have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨LN, hLN_def⟩ : ∃ LN : ℝ, LN = 1 + Real.log (N : ℝ) := ⟨_, rfl⟩
  have hLN_ge1 : 1 ≤ LN := (by rw [hLN_def]; linarith [Real.log_nonneg hN_ge1]); have hLN_pos : 0 < LN := (by linarith)
  have hLN_2b : LN ^ (2 + β) ≤ LN ^ B_2b := by
    rw [← Real.rpow_natCast, hB2b_def]
    exact Real.rpow_le_rpow_of_exponent_le hLN_ge1 ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  obtain ⟨base_r, hbase_def⟩ : ∃ base_r : ℝ, base_r = κ * (N : ℝ) / LN ^ (2 + β) := ⟨_, rfl⟩
  have hbase_pos : 0 < base_r := by rw [hbase_def]; positivity
  obtain ⟨n_r, hnr_def⟩ : ∃ n_r : ℝ, n_r = base_r ^ (1 / (1 + α)) := ⟨_, rfl⟩
  have hnr_pos : 0 < n_r := by rw [hnr_def]; exact Real.rpow_pos_of_pos hbase_pos _
  have hnr_pow : n_r ^ (1 + α) = base_r := by
    rw [hnr_def, ← Real.rpow_mul hbase_pos.le, one_div_mul_cancel h1a_pos.ne', Real.rpow_one]
  obtain ⟨m_r, hmr_def⟩ : ∃ m_r : ℝ, m_r = n_r ^ α * LN ^ β := ⟨_, rfl⟩
  have hmr_pos : 0 < m_r := by rw [hmr_def]; positivity
  have hprod_nm : n_r * m_r = κ * (N : ℝ) / LN ^ 2 := by
    rw [hmr_def]
    calc n_r * (n_r ^ α * LN ^ β)
        = (n_r ^ (1 : ℝ) * n_r ^ α) * LN ^ β := by rw [Real.rpow_one]; ring
      _ = n_r ^ (1 + α) * LN ^ β := by rw [← Real.rpow_add hnr_pos]
      _ = (κ * (N : ℝ) / LN ^ (2 + β)) * LN ^ β := by rw [hnr_pow, hbase_def]
      _ = κ * (N : ℝ) / LN ^ 2 := by
          rw [div_mul_eq_mul_div, Real.rpow_add hLN_pos 2 β, Real.rpow_ofNat]
          field_simp [(Real.rpow_pos_of_pos hLN_pos β).ne']
  have hX1_N : (X1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr <|
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hN0_def ▸ hN)
  have hX2_N : (X2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr <|
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hN0_def ▸ hN)
  have hX3_N : (X3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr <|
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans (hN0_def ▸ hN)
  have hX4_N : (X4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr <|
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans (hN0_def ▸ hN)
  have hX5_N : (X5 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr <|
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hN0_def ▸ hN)
  have hnr_ge_Mb : M_base ≤ n_r := by
    have h1 := hX1 (N : ℝ) hX1_N; rw [Real.rpow_one, ← hLN_def] at h1
    have h2 : (M_base ^ (1 + α) / κ) * LN ^ (2 + β) ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hLN_2b (by positivity)).trans h1
    have h3 : M_base ^ (1 + α) ≤ base_r := by
      rw [hbase_def, le_div_iff₀ (Real.rpow_pos_of_pos hLN_pos _)]; have hmul := mul_le_mul_of_nonneg_left h2 hκ_pos.le
      have hsimp : κ * (M_base ^ (1 + α) / κ * LN ^ (2 + β)) =
          M_base ^ (1 + α) * LN ^ (2 + β) := by field_simp [hκ_pos.ne']
      linarith
    have hr := Real.rpow_le_rpow (by positivity) h3 (show (0 : ℝ) ≤ 1 / (1 + α) by positivity)
    rwa [← Real.rpow_mul hMb_pos.le, mul_one_div_cancel h1a_pos.ne', Real.rpow_one, ← hnr_def] at hr
  have hnr_ge4 : 4 ≤ n_r := hMb_ge4.trans hnr_ge_Mb
  have hmr_ge4 : 4 ≤ m_r := by
    have h1 : (4 : ℝ) ^ (1 / α) ≤ n_r := (le_trans (le_max_right _ _) (le_max_left _ _)).trans (hMb_def ▸ hnr_ge_Mb)
    have hr := Real.rpow_le_rpow (by positivity) h1 hα0.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα0.ne', Real.rpow_one] at hr; rw [hmr_def]
    calc (4 : ℝ) = 4 * 1 := by ring
      _ ≤ n_r ^ α * LN ^ β := mul_le_mul hr (Real.one_le_rpow hLN_ge1 hβ0) zero_le_one (by positivity)
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = Nat.floor n_r := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = Nat.floor m_r := ⟨_, rfl⟩
  have hn_le : (n : ℝ) ≤ n_r := hn_def ▸ Nat.floor_le hnr_pos.le
  have hm_le : (m : ℝ) ≤ m_r := hm_def ▸ Nat.floor_le hmr_pos.le
  have hn_half : n_r / 2 ≤ (n : ℝ) := by have := hn_def ▸ Nat.lt_floor_add_one n_r; linarith
  have hm_half : m_r / 2 ≤ (m : ℝ) := by have := hm_def ▸ Nat.lt_floor_add_one m_r; linarith
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by linarith)
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) by linarith)
  have hnm_prod_le : (n : ℝ) * (m : ℝ) ≤ κ * (N : ℝ) / LN ^ 2 :=
    (mul_le_mul hn_le hm_le (Nat.cast_nonneg _) hnr_pos.le).trans_eq hprod_nm
  have h2nm_le_N : 2 * (n * m) ≤ N := by
    have h1 : ((2 * (n * m) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; have hLN2_ge1 : 1 ≤ LN ^ 2 := (by nlinarith)
      have hκ_200 : κ ≤ 1 / 200 := by
        rw [hκ_def]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have hdiv : κ * (N : ℝ) / LN ^ 2 ≤ (1 / 200) * (N : ℝ) :=
        (div_le_self (by positivity) hLN2_ge1).trans (mul_le_mul_of_nonneg_right hκ_200 hN_pos.le)
      linarith
    exact Nat.cast_le.mp h1
  have hnm_le_N : n * m ≤ N := (by omega); have hn_le_N : n ≤ N := (Nat.le_mul_of_pos_right n hm1).trans hnm_le_N
  have hn_ge_N14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) := by
    have h2 := hX2 (N : ℝ) hX2_N; rw [← hLN_def] at h2
    have h3 : ((2 : ℝ) ^ (1 + α) / κ) * LN ^ (2 + β) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      (mul_le_mul_of_nonneg_left hLN_2b (by positivity)).trans h2
    have hN_split : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hbase_ge : (2 : ℝ) ^ (1 + α) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ base_r := by
      rw [hbase_def, le_div_iff₀ (Real.rpow_pos_of_pos hLN_pos _)]
      have hmul := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ κ * (N : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      have hlhs : (2 : ℝ) ^ (1 + α) / κ * LN ^ (2 + β) * (κ * (N : ℝ) ^ ((1 : ℝ) / 2)) =
          (2 : ℝ) ^ (1 + α) * (N : ℝ) ^ ((1 : ℝ) / 2) * LN ^ (2 + β) := by
        field_simp [hκ_pos.ne']
      have hrhs : (N : ℝ) ^ ((1 : ℝ) / 2) * (κ * (N : ℝ) ^ ((1 : ℝ) / 2)) = κ * (N : ℝ) := by
        conv_rhs => rw [hN_split]
        ring
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hbase_ge (show (0 : ℝ) ≤ 1 / (1 + α) by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel h1a_pos.ne', Real.rpow_one,
      ← Real.rpow_mul hN_pos.le, ← hnr_def] at hr
    have hexp_ge : (1 : ℝ) / 4 ≤ (1 / 2) * (1 / (1 + α)) := by
      rw [one_div_mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 / 2) * (1 / (1 + α))) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_ge
    linarith
  obtain ⟨Ln, hLn_def⟩ : ∃ Ln : ℝ, Ln = 1 + Real.log (n : ℝ) := ⟨_, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLn_ge_quarter : LN / 4 ≤ Ln := by
    have hlog := Real.log_le_log (by positivity) hn_ge_N14; rw [Real.log_rpow hN_pos] at hlog
    rw [hLN_def, hLn_def]; linarith
  have hLn_le_LN : Ln ≤ LN := by rw [hLn_def, hLN_def]; linarith [Real.log_le_log hn_pos (Nat.cast_le.mpr hn_le_N)]
  have hLn_pos : 0 < Ln := by linarith
  have h48_N : 48 * (1 + Real.log (N : ℝ)) ≤ (N : ℝ) := by
    have h4 := hX4 (N : ℝ) hX4_N; rwa [Real.rpow_one, pow_one] at h4
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ : ℕ, ℓ = ceilLog2 (n * m + 1) := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = 6 * ℓ := ⟨_, rfl⟩; obtain ⟨θ, hθ_def⟩ : ∃ θ : ℕ, θ = N / L := ⟨_, rfl⟩
  obtain ⟨hℓ_pos, hθ1, h2θ_le_N, hℓ_le_logN, h2L_pow, hθ_ge, hθ_cond⟩ :=
    cor521_theta_bounds hℓ_def hL_def hθ_def hn2 hm1 h2nm_le_N hC1 hκ_def (hLN_def ▸ hnm_prod_le) h48_N
  rw [← hLN_def] at hθ_ge; obtain ⟨T_prev, hTp_def⟩ : ∃ T_prev : ℝ, T_prev = (n : ℝ) ^ (1 - α) / Ln ^ β := ⟨_, rfl⟩
  obtain ⟨T_next, hTn_def⟩ : ∃ T_next : ℝ, T_next = (N : ℝ) ^ (1 / (1 + α)) / LN ^ ((1 - α + β) / (1 + α)) := ⟨_, rfl⟩
  have hTn_pos : 0 < T_next := by rw [hTn_def]; positivity
  have hnr_LN_eq : n_r * LN = κ ^ (1 / (1 + α)) * T_next := by
    rw [hnr_def, hbase_def, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hκ_pos.le hN_pos.le, ← Real.rpow_mul hLN_pos.le]
    have hL_combine : LN / LN ^ ((2 + β) * (1 / (1 + α))) = LN ^ (-(1 - α + β) / (1 + α)) := by
      calc LN / LN ^ ((2 + β) * (1 / (1 + α)))
          = LN ^ (1 : ℝ) / LN ^ ((2 + β) * (1 / (1 + α))) := by rw [Real.rpow_one]
        _ = LN ^ (1 - (2 + β) * (1 / (1 + α))) := (Real.rpow_sub hLN_pos _ _).symm
        _ = LN ^ (-(1 - α + β) / (1 + α)) := by congr 1; field_simp [h1a_pos.ne']; ring
    calc κ ^ (1 / (1 + α)) * (N : ℝ) ^ (1 / (1 + α)) / LN ^ ((2 + β) * (1 / (1 + α))) * LN
        = κ ^ (1 / (1 + α)) * (N : ℝ) ^ (1 / (1 + α)) * (LN / LN ^ ((2 + β) * (1 / (1 + α)))) := by ring
      _ = κ ^ (1 / (1 + α)) * (N : ℝ) ^ (1 / (1 + α)) * LN ^ (-(1 - α + β) / (1 + α)) := by rw [hL_combine]
      _ = κ ^ (1 / (1 + α)) * T_next := by
          rw [hTn_def, show -(1 - α + β) / (1 + α) = -((1 - α + β) / (1 + α)) by ring, Real.rpow_neg hLN_pos.le]
          ring
  have hmr_mul_ratio : m_r * (n_r ^ (1 - α) / LN ^ β) = n_r := by
    rw [hmr_def]; have hne : LN ^ β ≠ 0 := (Real.rpow_pos_of_pos hLN_pos β).ne'
    calc (n_r ^ α * LN ^ β) * (n_r ^ (1 - α) / LN ^ β)
        = (n_r ^ α * n_r ^ (1 - α)) * (LN ^ β / LN ^ β) := by ring
      _ = n_r ^ (α + (1 - α)) * 1 := by rw [← Real.rpow_add hnr_pos, div_self hne]
      _ = n_r := by rw [show α + (1 - α) = 1 by ring, Real.rpow_one, mul_one]
  obtain ⟨hTprev_ub, hDf_lb⟩ := cor521_Tprev_bounds hα0 hα1 hβ0 hc''0 hc''1 hBb_def
    hN_pos hLN_ge1 hLN_pos hLn_ge_quarter hLn_le_LN hLn_pos hκ_pos hκ_le1
    hnr_pos hmr_ge4 hn_le hn_half hn_ge_N14 hTp_def hTn_pos hnr_LN_eq hmr_mul_ratio
    (fun hlt => by have := hX5 (N : ℝ) hX5_N hlt; rwa [← hLN_def] at this)
  have h2cd_nr : 2 / c_d ≤ n_r := (le_max_right _ _).trans (hMb_def ▸ hnr_ge_Mb)
  have hX3_LN : (4 / κ) * LN ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by have := hX3 (N : ℝ) hX3_N; rwa [← hLN_def] at this
  obtain ⟨d, hd1, hd_cond1, hd_cond2, hdeg_out, hsmooth_out⟩ :=
    cor521_d_and_smooth_bounds hα0 hc'0 hc''0 hC1 hκ_def hκ_pos hκ_le1 hcd_def hcd_pos hcd_le1
      hN_ge1 hN_pos hLN_def hLN_pos hm1 hθ1 h2θ_le_N hℓ_def hnr_pos hmr_pos
      hn_half hm_le hm_half h2cd_nr hprod_nm hθ_ge hTn_pos hnr_LN_eq hmr_mul_ratio
      hTprev_ub hDf_lb hX3_LN
  refine ⟨n, m, d, ?_⟩
  dsimp only; rw [← hℓ_def, ← hL_def, ← hθ_def, ← hLn_def, ← hLN_def, ← hTp_def, ← hTn_def]
  exact ⟨hn2, hn_le_N, hm1, hnm_le_N, hd1, hℓ_le_logN, h2L_pow, hθ_cond, hd_cond1, hd_cond2, hdeg_out, hsmooth_out⟩
/-- Shared small-`N` (`2 ≤ N ≤ N₀`, depth `≥ 3`) `dictatorAlt` base case for Corollary 5.21. -/
private theorem cor521_small_N_dictator {N N₀ d_bound E_next : ℕ} {α β C'_out C''_out : ℝ}
    (hN2 : 2 ≤ N) (hN_le : N ≤ N₀) (hd3 : 3 ≤ d_bound) (hE2 : 2 ≤ E_next) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hC'_ge : (1 + Real.log (N₀ : ℝ)) ^ ((1 - α + β) / (1 + α)) ≤ C'_out)
    (hC''_le : C''_out ≤ 1 / (N₀ : ℝ) ^ (1 / (1 + α))) :
    ∃ C_out : MixedLayeredCircuit,
      C_out.varCount = N ∧ C_out.IsBottomAlternating ∧ C_out.layers.length ≤ d_bound ∧
      C_out.bottomFanIn ≤ 12 * (Nat.log 2 N + 1) ∧
      MixedLayeredCircuit.wiresAfter (2 * N) C_out.layers ≤ (N + 2) ^ E_next ∧
      let T_next := (N : ℝ) ^ (1 / (1 + α)) / (1 + Real.log (N : ℝ)) ^ ((1 - α + β) / (1 + α))
      HasSmoothThresholdDegGe (fun x : Fin N → Bool => C_out.eval (List.ofFn x))
        (Real.exp (-C'_out * T_next)) (Nat.floor (C''_out * T_next)) := by
  obtain ⟨hvar, hdep, halt, hbf, hwa, hev⟩ := MixedLayeredCircuit.dictatorAlt_spec (n := N) (by omega)
  have hdep_le : (MixedLayeredCircuit.dictatorAlt N).layers.length ≤ d_bound := hdep ▸ hd3
  have hbf_le : (MixedLayeredCircuit.dictatorAlt N).bottomFanIn ≤ 12 * (Nat.log 2 N + 1) := by
    rw [hbf]; exact le_trans (by decide : 1 ≤ 12 * 1) (Nat.mul_le_mul_left 12 (Nat.succ_pos _))
  refine ⟨MixedLayeredCircuit.dictatorAlt N, hvar, halt, hdep_le, hbf_le, ?_, ?_⟩
  · rw [hwa]; have h1 : 2 * N + 3 ≤ (N + 2) ^ 2 := (by nlinarith); exact h1.trans (Nat.pow_le_pow_right (by omega) hE2)
  · intro T_next; let β_next : ℝ := (1 - α + β) / (1 + α)
    have hβn_nn : 0 ≤ β_next := div_nonneg (by linarith) (by linarith)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hN_le_N0 : (N : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hN_le; have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := (by linarith)
    have hLN_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN_ge1]
    have hLN_le_LN0 : 1 + Real.log (N : ℝ) ≤ 1 + Real.log (N₀ : ℝ) := by
      linarith [Real.log_le_log (by linarith) hN_le_N0]
    have hLN0_pos : 0 < 1 + Real.log (N₀ : ℝ) := by linarith
    have hTn_lb : ((1 + Real.log (N₀ : ℝ)) ^ β_next)⁻¹ ≤ T_next := by
      rw [← one_div]
      exact div_le_div₀ (by positivity) (Real.one_le_rpow hN_ge1 (by positivity))
        (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) hLN_le_LN0 hβn_nn)
    have hC'T_ge1 : 1 ≤ C'_out * T_next := by
      have hpos : 0 < (1 + Real.log (N₀ : ℝ)) ^ β_next := Real.rpow_pos_of_pos hLN0_pos _
      calc (1 : ℝ) = (1 + Real.log (N₀ : ℝ)) ^ β_next * ((1 + Real.log (N₀ : ℝ)) ^ β_next)⁻¹ :=
            (mul_inv_cancel₀ hpos.ne').symm
        _ ≤ C'_out * T_next := mul_le_mul hC'_ge hTn_lb (by positivity) (hpos.le.trans hC'_ge)
    have hexp_half : Real.exp (-C'_out * T_next) ≤ 1 / 2 := by
      have he1 : Real.exp (-C'_out * T_next) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact he1.trans (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2e)
    have hC''T_le1 : C''_out * T_next ≤ 1 := by
      have hTn_ub : T_next ≤ (N₀ : ℝ) ^ (1 / (1 + α)) :=
        (div_le_self (by positivity) (Real.one_le_rpow hLN_ge1 hβn_nn)).trans
          (Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_N0 (by positivity))
      have hpos : 0 < (N₀ : ℝ) ^ (1 / (1 + α)) := Real.rpow_pos_of_pos hN0_pos _
      calc C''_out * T_next
          ≤ (1 / (N₀ : ℝ) ^ (1 / (1 + α))) * (N₀ : ℝ) ^ (1 / (1 + α)) :=
            mul_le_mul hC''_le hTn_ub (by dsimp only [T_next]; positivity) (by positivity)
        _ = 1 := one_div_mul_cancel hpos.ne'
    have hfun_eq : (fun x : Fin N → Bool =>
        (MixedLayeredCircuit.dictatorAlt N).eval (List.ofFn x)) =
        (fun x : Fin N → Bool => x ⟨0, by omega⟩) := funext hev
    rw [hfun_eq]
    have hfl_le1 : Nat.floor (C''_out * T_next) ≤ 1 := Nat.floor_le_of_le (by rw [Nat.cast_one]; exact hC''T_le1)
    exact hasSmoothThresholdDegGe_mono hexp_half hfl_le1 (dictator_hasSmoothThresholdDegGe (n := N) (by omega))
/-- **Corollary 5.21 of Sherstov–Wu (Depth-`+3` Mixed Smooth Threshold-Degree Step):**
Given any `Valid` `MixedLayeredCircuit` family `{C_n}_{n ≥ 2}` of depth `≤ d_prev`, size
`≤ (n + 2) ^ E_prev`, and `exp(-c' · n^{1-α} / (1 + log n)^β)`-smooth threshold degree
`≥ ⌊c'' · n^{1-α} / (1 + log n)^β⌋` (`0 < α ≤ 1`, `0 ≤ β`, `α = 1 → β = 0 ∧ 1 ≤ c''`), constructs
an **`IsBottomAlternating`** `MixedLayeredCircuit` family `{C'_N}_{N ≥ 2}` of depth
`≤ d_prev + 3`, bottom fan-in `≤ 12 * (Nat.log 2 N + 1)`, polynomial size `≤ (N + 2) ^ E_next`,
and `exp(-C' · N^{1/(1+α)} / (1 + log N)^{(1-α+β)/(1+α)})`-smooth threshold degree
`≥ ⌊C'' · N^{1/(1+α)} / (1 + log N)^{(1-α+β)/(1+α)}⌋`. -/
theorem sw19_corollary_5_21_mixed_step {α β c' c'' : ℝ} {d_prev E_prev : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hc'0 : 0 < c') (hc''0 : 0 < c'') (hc''1 : α = 1 → β = 0 ∧ 1 ≤ c'') (_hEp1 : 1 ≤ E_prev)
    (hfam : ∀ n : ℕ, 2 ≤ n →
      ∃ C : MixedLayeredCircuit,
        C.varCount = n ∧ C.Valid ∧ C.layers.length ≤ d_prev ∧
        MixedLayeredCircuit.wiresAfter (2 * n) C.layers ≤ (n + 2) ^ E_prev ∧
        let T := (n : ℝ) ^ (1 - α) / (1 + Real.log (n : ℝ)) ^ β
        HasSmoothThresholdDegGe (fun x : Fin n → Bool => C.eval (List.ofFn x))
          (Real.exp (-c' * T)) (Nat.floor (c'' * T))) :
    ∃ (C' C'' : ℝ) (E_next : ℕ), 0 < C' ∧ 0 < C'' ∧ 1 ≤ E_next ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C_out : MixedLayeredCircuit,
          C_out.varCount = N ∧ C_out.IsBottomAlternating ∧ C_out.layers.length ≤ d_prev + 3 ∧
          C_out.bottomFanIn ≤ 12 * (Nat.log 2 N + 1) ∧
          MixedLayeredCircuit.wiresAfter (2 * N) C_out.layers ≤ (N + 2) ^ E_next ∧
          let T_next := (N : ℝ) ^ (1 / (1 + α)) / (1 + Real.log (N : ℝ)) ^ ((1 - α + β) / (1 + α))
          HasSmoothThresholdDegGe (fun x : Fin N → Bool => C_out.eval (List.ofFn x))
            (Real.exp (-C' * T_next)) (Nat.floor (C'' * T_next)) := by
  classical
  obtain ⟨C_519, hC1, hT519⟩ := sw19_theorem_5_19_boolean_smooth_amplification
  obtain ⟨N₀, C'_step, C''_step, hN₀132, hC's, hC''s, hparams⟩ := cor521_step_params hα0 hα1 hβ0 hc'0 hc''0 hc''1 hC1
  let β_next : ℝ := (1 - α + β) / (1 + α)
  have hβn_nn : 0 ≤ β_next := by dsimp only [β_next]; exact div_nonneg (by linarith) (by linarith)
  let C'_out : ℝ := max C'_step ((1 + Real.log (N₀ : ℝ)) ^ β_next)
  let C''_out : ℝ := min C''_step (1 / (N₀ : ℝ) ^ (1 / (1 + α))); let E_next : ℕ := max E_prev 7 + 1
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hLN0_pos : 0 < 1 + Real.log (N₀ : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N₀ : ℝ) by exact_mod_cast (by omega : 1 ≤ N₀))]
  refine ⟨C'_out, C''_out, E_next,
    lt_of_lt_of_le hC's (le_max_left _ _), lt_min hC''s (by positivity), by dsimp only [E_next]; omega, fun N hN2 => ?_⟩
  by_cases hNbig : N₀ ≤ N
  · obtain ⟨n, m, d, hn2, hn_le_N, hm1, hnm_le_N, hd1, hℓ_log, h2L_pow, hθ_cond,
      hd_c1, hd_c2, hdeg_out, hsmooth_out⟩ := hparams N hNbig
    set ℓ := ceilLog2 (n * m + 1); set L := 6 * ℓ
    set θ := N / L; obtain ⟨C_p, hCp_var, hCp_val, hCp_dep, hCp_sz, hCp_sm⟩ := hfam n hn2
    obtain ⟨G, _, ⟨h, hh_eq⟩, h519_amp⟩ := hT519 (by omega : 1 ≤ n) hm1 hθ_cond
    have hθL : θ * L ≤ N := Nat.div_mul_le_self N L; let C_out := composeMixedAndOrAnd (θ := θ) (N := N) C_p h
    obtain ⟨hCo_var, hCo_alt, hCo_dep, hCo_bf, hCo_wa, hCo_ev⟩ := composeMixedAndOrAnd_spec hθL C_p hCp_var hCp_val h
    refine ⟨C_out, hCo_var, hCo_alt, hCo_dep ▸ Nat.add_le_add_right hCp_dep 3, ?_, ?_, ?_⟩
    · calc C_out.bottomFanIn ≤ L := hCo_bf
        _ = 6 * ℓ := rfl
        _ ≤ 6 * (2 * (Nat.log 2 N + 1)) := Nat.mul_le_mul_left 6 hℓ_log
        _ = 12 * (Nat.log 2 N + 1) := by ring
    · rw [hCo_wa]; have hθ_le : θ ≤ N := Nat.div_le_self N L; have hN132 : 132 ≤ N := le_trans hN₀132 hNbig
      let M_e := max E_prev 7
      have h7_le : (N + 2) ^ 7 ≤ (N + 2) ^ M_e := Nat.pow_le_pow_right (by omega) (le_max_right E_prev 7)
      have hCp_Me : MixedLayeredCircuit.wiresAfter (2 * n) C_p.layers ≤ (N + 2) ^ M_e :=
        hCp_sz.trans ((Nat.pow_le_pow_left (by omega : n + 2 ≤ N + 2) E_prev).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left E_prev 7)))
      have h2θL : 2 * θ * 2 ^ L ≤ 128 * (N + 2) ^ 7 := by
        calc 2 * θ * 2 ^ L ≤ 2 * (N + 2) * (64 * (N + 2) ^ 6) :=
              Nat.mul_le_mul (by omega) h2L_pow
          _ = 128 * (N + 2) ^ 7 := by ring
      have hlin : 2 * N + 2 * n * m ≤ 4 * (N + 2) ^ 7 := by
        have h1 : (N + 2) ^ 1 ≤ (N + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by decide); rw [pow_one] at h1
        have h2 : 2 * N + 2 * (n * m) ≤ 4 * (N + 2) := (by omega); have h3 : 2 * n * m = 2 * (n * m) := (by ring); omega
      calc 2 * N + 2 * θ * 2 ^ L + 2 * n * m +
              MixedLayeredCircuit.wiresAfter (2 * n) C_p.layers
          ≤ 132 * (N + 2) ^ 7 + (N + 2) ^ M_e := by omega
        _ ≤ 132 * (N + 2) ^ M_e + (N + 2) ^ M_e := Nat.add_le_add_right (Nat.mul_le_mul_left _ h7_le) _
        _ = 133 * (N + 2) ^ M_e := by ring
        _ ≤ (N + 2) * (N + 2) ^ M_e := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ E_next := by dsimp only [E_next, M_e]; rw [pow_succ']
    · intro T_next; let T_prev := (n : ℝ) ^ (1 - α) / (1 + Real.log (n : ℝ)) ^ β
      have hTp_nn : 0 ≤ T_prev := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have : 0 < 1 + Real.log (n : ℝ) := (by linarith [Real.log_nonneg this]); dsimp only [T_prev]; positivity
      have hγ0 : 0 ≤ Real.exp (-c' * T_prev) := (Real.exp_pos _).le
      have hγ1 : Real.exp (-c' * T_prev) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hamp := (h519_amp hd1 hγ0 hγ1 hd_c1 hd_c2 (fun z => C_p.eval (List.ofFn z)) hCp_sm).1
      have hpad := hasSmoothThresholdDegGe_pad hθL hamp
      have hfun_eq : (fun x : Fin N → Bool => C_out.eval (List.ofFn x)) =
          (fun x : Fin N → Bool => C_p.eval (List.ofFn fun i : Fin n =>
            SW19MassShiftingAndBoundedMPDualCore.mpStarFun fun j : Fin m =>
              G (fun t k => x ⟨(finProdFinEquiv (t, k)).val,
                lt_of_lt_of_le (finProdFinEquiv (t, k)).isLt hθL⟩)
                (finProdFinEquiv (i, j)))) := by
        funext x; rw [hCo_ev x]; congr 1; congr 1; funext i
        let X : Fin θ → Fin L → Bool := fun t k =>
          x ⟨t.val * L + k.val, lt_of_lt_of_le (mul_add_lt_mul t.isLt k.isLt) hθL⟩
        have hX_eq : (fun t k => x ⟨(finProdFinEquiv (t, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (t, k)).isLt hθL⟩) = X := by
          funext t k; dsimp only [X]; congr 1; exact Fin.ext (by dsimp only [finProdFinEquiv]; simp; ring)
        rw [hX_eq, hh_eq X i]
      rw [hfun_eq]
      have hTn_nn : 0 ≤ T_next := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have h2 : 0 < 1 + Real.log (N : ℝ) := (by linarith [Real.log_nonneg h1]); dsimp only [T_next]; positivity
      have hC'_mono : Real.exp (-C'_out * T_next) ≤ Real.exp (-C'_step * T_next) :=
        Real.exp_le_exp.mpr (by nlinarith [le_max_left C'_step ((1 + Real.log (N₀ : ℝ)) ^ β_next)])
      have hC''_mono : Nat.floor (C''_out * T_next) ≤ Nat.floor (C''_step * T_next) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hTn_nn)
      exact hasSmoothThresholdDegGe_mono (hC'_mono.trans hsmooth_out) (hC''_mono.trans hdeg_out) hpad
  · exact cor521_small_N_dictator hN2 (by omega) (by omega) (by dsimp only [E_next]; omega)
      hα0 hα1 hβ0 (le_max_right _ _) (min_le_right _ _)
/-- **Corollary 5.21 of Sherstov–Wu (Depth-`+2` Monotone Bottom-`AND` Step):**
When the input circuit family `{C_n}_{n ≥ 2}` consists of `IsBottomAndMonotone` `LayeredCircuit`s
of depth `≤ d_prev` (`1 ≤ d_prev`), merging the compressor's top `AND_m` layer into `C_n`'s bottom
`AND` layer (`composeMixedBottomAnd`) produces an **`IsBottomAlternating`** `MixedLayeredCircuit`
family `{C'_N}_{N ≥ 2}` of depth **`≤ d_prev + 2`**, bottom fan-in `≤ 12 * (Nat.log 2 N + 1)`,
polynomial size `≤ (N + 2) ^ E_next`, and matching smooth threshold degree. -/
theorem sw19_corollary_5_21_monotone_step {α β c' c'' : ℝ} {d_prev E_prev : ℕ}
    (_hd1 : 1 ≤ d_prev) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hc'0 : 0 < c') (hc''0 : 0 < c'') (hc''1 : α = 1 → β = 0 ∧ 1 ≤ c'') (_hEp1 : 1 ≤ E_prev)
    (hfam : ∀ n : ℕ, 2 ≤ n →
      ∃ C : LayeredCircuit,
        C.varCount = n ∧ C.IsBottomAndMonotone ∧ C.layers.length ≤ d_prev ∧
        LayeredCircuit.wiresAfter C.baseWires C.layers ≤ (n + 2) ^ E_prev ∧
        let T := (n : ℝ) ^ (1 - α) / (1 + Real.log (n : ℝ)) ^ β
        HasSmoothThresholdDegGe (fun x : Fin n → Bool => C.eval (List.ofFn x))
          (Real.exp (-c' * T)) (Nat.floor (c'' * T))) :
    ∃ (C' C'' : ℝ) (E_next : ℕ), 0 < C' ∧ 0 < C'' ∧ 1 ≤ E_next ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C_out : MixedLayeredCircuit,
          C_out.varCount = N ∧ C_out.IsBottomAlternating ∧ C_out.layers.length ≤ d_prev + 2 ∧
          C_out.bottomFanIn ≤ 12 * (Nat.log 2 N + 1) ∧
          MixedLayeredCircuit.wiresAfter (2 * N) C_out.layers ≤ (N + 2) ^ E_next ∧
          let T_next := (N : ℝ) ^ (1 / (1 + α)) / (1 + Real.log (N : ℝ)) ^ ((1 - α + β) / (1 + α))
          HasSmoothThresholdDegGe (fun x : Fin N → Bool => C_out.eval (List.ofFn x))
            (Real.exp (-C' * T_next)) (Nat.floor (C'' * T_next)) := by
  classical
  obtain ⟨C_519, hC1, hT519⟩ := sw19_theorem_5_19_boolean_smooth_amplification
  obtain ⟨N₀, C'_step, C''_step, hN₀132, hC's, hC''s, hparams⟩ := cor521_step_params hα0 hα1 hβ0 hc'0 hc''0 hc''1 hC1
  let β_next : ℝ := (1 - α + β) / (1 + α); let C'_out : ℝ := max C'_step ((1 + Real.log (N₀ : ℝ)) ^ β_next)
  let C''_out : ℝ := min C''_step (1 / (N₀ : ℝ) ^ (1 / (1 + α))); let E_next : ℕ := max E_prev 7 + 1
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨C'_out, C''_out, E_next,
    lt_of_lt_of_le hC's (le_max_left _ _), lt_min hC''s (by positivity), by dsimp only [E_next]; omega, fun N hN2 => ?_⟩
  by_cases hNbig : N₀ ≤ N
  · obtain ⟨n, m, d, hn2, hn_le_N, hm1, hnm_le_N, hd1', hℓ_log, h2L_pow, hθ_cond,
      hd_c1, hd_c2, hdeg_out, hsmooth_out⟩ := hparams N hNbig
    set ℓ := ceilLog2 (n * m + 1); set L := 6 * ℓ
    set θ := N / L; obtain ⟨C_p, hCp_var, hCp_mono, hCp_dep, hCp_sz, hCp_sm⟩ := hfam n hn2
    obtain ⟨G, _, ⟨h, hh_eq⟩, h519_amp⟩ := hT519 (by omega : 1 ≤ n) hm1 hθ_cond
    have hθL : θ * L ≤ N := Nat.div_mul_le_self N L; let C_out := composeMixedBottomAnd (θ := θ) (N := N) C_p h
    obtain ⟨hCo_var, hCo_alt, hCo_dep, hCo_bf, hCo_wa, hCo_ev⟩ := composeMixedBottomAnd_spec hθL C_p hCp_var hCp_mono h
    refine ⟨C_out, hCo_var, hCo_alt, hCo_dep ▸ Nat.add_le_add_right hCp_dep 2, ?_, ?_, ?_⟩
    · calc C_out.bottomFanIn ≤ L := hCo_bf
        _ = 6 * ℓ := rfl
        _ ≤ 6 * (2 * (Nat.log 2 N + 1)) := Nat.mul_le_mul_left 6 hℓ_log
        _ = 12 * (Nat.log 2 N + 1) := by ring
    · have hθ_le : θ ≤ N := Nat.div_le_self N L; have hN132 : 132 ≤ N := le_trans hN₀132 hNbig; let M_e := max E_prev 7
      have h7_le : (N + 2) ^ 7 ≤ (N + 2) ^ M_e := Nat.pow_le_pow_right (by omega) (le_max_right E_prev 7)
      have hCp_Me : LayeredCircuit.wiresAfter C_p.baseWires C_p.layers ≤ (N + 2) ^ M_e :=
        hCp_sz.trans ((Nat.pow_le_pow_left (by omega : n + 2 ≤ N + 2) E_prev).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left E_prev 7)))
      have hθL_pow : θ * 2 ^ L ≤ 64 * (N + 2) ^ 7 := by
        calc θ * 2 ^ L ≤ (N + 2) * (64 * (N + 2) ^ 6) :=
              Nat.mul_le_mul (by omega) h2L_pow
          _ = 64 * (N + 2) ^ 7 := by ring
      have hlin : 2 * N + n * m ≤ 4 * (N + 2) ^ 7 := by
        have h1 : (N + 2) ^ 1 ≤ (N + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by decide); rw [pow_one] at h1; omega
      calc MixedLayeredCircuit.wiresAfter (2 * N) C_out.layers
          ≤ 2 * N + θ * 2 ^ L + n * m + LayeredCircuit.wiresAfter C_p.baseWires C_p.layers := hCo_wa
        _ ≤ 68 * (N + 2) ^ 7 + (N + 2) ^ M_e := by omega
        _ ≤ 68 * (N + 2) ^ M_e + (N + 2) ^ M_e := Nat.add_le_add_right (Nat.mul_le_mul_left _ h7_le) _
        _ = 69 * (N + 2) ^ M_e := by ring
        _ ≤ (N + 2) * (N + 2) ^ M_e := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ E_next := by dsimp only [E_next, M_e]; rw [pow_succ']
    · intro T_next; let T_prev := (n : ℝ) ^ (1 - α) / (1 + Real.log (n : ℝ)) ^ β
      have hTp_nn : 0 ≤ T_prev := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
        have h2 : 0 < 1 + Real.log (n : ℝ) := (by linarith [Real.log_nonneg h1]); dsimp only [T_prev]; positivity
      have hγ0 : 0 ≤ Real.exp (-c' * T_prev) := (Real.exp_pos _).le
      have hγ1 : Real.exp (-c' * T_prev) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hamp := (h519_amp hd1' hγ0 hγ1 hd_c1 hd_c2 (fun z => C_p.eval (List.ofFn z)) hCp_sm).1
      have hpad := hasSmoothThresholdDegGe_pad hθL hamp
      have hfun_eq : (fun x : Fin N → Bool => C_out.eval (List.ofFn x)) =
          (fun x : Fin N → Bool => C_p.eval (List.ofFn fun i : Fin n =>
            SW19MassShiftingAndBoundedMPDualCore.mpStarFun fun j : Fin m =>
              G (fun t k => x ⟨(finProdFinEquiv (t, k)).val,
                lt_of_lt_of_le (finProdFinEquiv (t, k)).isLt hθL⟩)
                (finProdFinEquiv (i, j)))) := by
        funext x; rw [hCo_ev x]; congr 1; congr 1; funext i
        let X : Fin θ → Fin L → Bool := fun t k =>
          x ⟨t.val * L + k.val, lt_of_lt_of_le (mul_add_lt_mul t.isLt k.isLt) hθL⟩
        have hX_eq : (fun t k => x ⟨(finProdFinEquiv (t, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (t, k)).isLt hθL⟩) = X := by
          funext t k; dsimp only [X]; congr 1; exact Fin.ext (by dsimp only [finProdFinEquiv]; simp; ring)
        rw [hX_eq, hh_eq X i]
      rw [hfun_eq]
      have hTn_nn : 0 ≤ T_next := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
        have h2 : 0 < 1 + Real.log (N : ℝ) := (by linarith [Real.log_nonneg h1]); dsimp only [T_next]; positivity
      have hC'_mono : Real.exp (-C'_out * T_next) ≤ Real.exp (-C'_step * T_next) :=
        Real.exp_le_exp.mpr (by nlinarith [le_max_left C'_step ((1 + Real.log (N₀ : ℝ)) ^ β_next)])
      have hC''_mono : Nat.floor (C''_out * T_next) ≤ Nat.floor (C''_step * T_next) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hTn_nn)
      exact hasSmoothThresholdDegGe_mono (hC'_mono.trans hsmooth_out) (hC''_mono.trans hdeg_out) hpad
  · exact cor521_small_N_dictator hN2 (by omega) (by omega) (by dsimp only [E_next]; omega)
      hα0 hα1 hβ0 (le_max_right _ _) (min_le_right _ _)
/-- Exponent deficit `1 / (k + 1)` in Sherstov–Wu Theorems 5.22, 5.24, and 1.2 (`n^{1 - 1/(k+1)}`). -/
noncomputable def sw19SmoothAlpha3k (k : ℕ) : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
/-- Polylogarithmic exponent `k * (k - 1) / (2 * (k + 1))` in Sherstov–Wu Theorems 5.22, 5.24, and 1.2. -/
noncomputable def sw19SmoothBeta3k (k : ℕ) : ℝ := ((k * (k - 1) : ℕ) : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))
/-- Exponent deficit `2 / (2 * k + 3)` (`= 1 / (k + 1.5)`) in Sherstov–Wu Theorems 5.23, 5.25, and 1.3 (`n^{1 -
2/(2k+3)}`). -/
noncomputable def sw19SmoothAlpha3k1 (k : ℕ) : ℝ := 2 / ((2 * k + 3 : ℕ) : ℝ)
/-- Polylogarithmic exponent `k^2 / (2 * k + 3)` in Sherstov–Wu Theorems 5.23, 5.25, and 1.3. -/
noncomputable def sw19SmoothBeta3k1 (k : ℕ) : ℝ := ((k ^ 2 : ℕ) : ℝ) / ((2 * k + 3 : ℕ) : ℝ)
/-- **Theorem 5.22 of Sherstov–Wu (Smooth Threshold Degree of Depth-`3k` `AC⁰`):**
For every fixed integer `k ≥ 0`, there exist constants `c', c'' > 0` and `E, B ≥ 1` such that for
every `n ≥ 2`, there is an explicit `mod3`-free depth-`≤ 3 * k` `AC0Circuit` `C` on `n` variables
(lowered from an explicit `MixedLayeredCircuit` `M_C` that is `IsBottomAlternating` whenever
`1 ≤ k`, with bottom fan-in `≤ B * (Nat.log 2 n + 1)` and gate count `≤ (n + 2) ^ E`) whose Boolean
function `f_n x = C.eval (List.ofFn x)` has `exp(-c' · T)`-smooth threshold degree `≥ ⌊c'' · T⌋`
for `T = n^{1 - 1/(k+1)} / (1 + log n)^{k(k-1)/(2(k+1))}`. -/
theorem sw19_theorem_5_22_depth_3k_smooth_threshold_deg (k : ℕ) :
    ∃ (c' c'' : ℝ) (E B : ℕ), 0 < c' ∧ 0 < c'' ∧ 1 ≤ E ∧ 1 ≤ B ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ (C : AC0Circuit) (M_C : MixedLayeredCircuit),
          C = M_C.toAC0Circuit ∧ C.varCount = n ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧ C.depth ≤ 3 * k ∧ C.gates.length ≤ (n + 2) ^ E ∧
          M_C.Valid ∧ (1 ≤ k → M_C.IsBottomAlternating) ∧ M_C.layers.length ≤ 3 * k ∧
          M_C.bottomFanIn ≤ B * (Nat.log 2 n + 1) ∧ MixedLayeredCircuit.wiresAfter (2 * n) M_C.layers ≤ (n + 2) ^ E ∧
          let T := (n : ℝ) ^ (1 - sw19SmoothAlpha3k k) / (1 + Real.log (n : ℝ)) ^ (sw19SmoothBeta3k k)
          HasSmoothThresholdDegGe (fun x : Fin n → Bool => C.eval (List.ofFn x))
            (Real.exp (-c' * T)) (Nat.floor (c'' * T)) := by
  have hind : ∀ m : ℕ,
      ∃ (c' c'' : ℝ) (E B : ℕ), 0 < c' ∧ 0 < c'' ∧ (m = 0 → 1 ≤ c'') ∧ 1 ≤ E ∧ 1 ≤ B ∧
        ∀ n : ℕ, 2 ≤ n →
          ∃ M_C : MixedLayeredCircuit,
            M_C.varCount = n ∧ M_C.Valid ∧ (1 ≤ m → M_C.IsBottomAlternating) ∧ M_C.layers.length ≤ 3 * m ∧
            M_C.bottomFanIn ≤ B * (Nat.log 2 n + 1) ∧ MixedLayeredCircuit.wiresAfter (2 * n) M_C.layers ≤ (n + 2) ^ E ∧
            let T := (n : ℝ) ^ (1 - sw19SmoothAlpha3k m) / (1 + Real.log (n : ℝ)) ^ (sw19SmoothBeta3k m)
            HasSmoothThresholdDegGe (fun x : Fin n → Bool => M_C.eval (List.ofFn x))
              (Real.exp (-c' * T)) (Nat.floor (c'' * T)) := fun m => by
    induction m with
    | zero =>
        refine ⟨1, 1, 2, 1, zero_lt_one, zero_lt_one, fun _ => le_rfl, by decide, by decide, fun n hn => ?_⟩
        obtain ⟨hvar, hdep, hval, hbf, hwa, hev⟩ := MixedLayeredCircuit.dictator_spec (n := n) (by omega)
        refine ⟨MixedLayeredCircuit.dictator n, hvar, hval, fun h => by omega,
          by rw [hdep], by rw [hbf]; omega, by rw [hwa]; nlinarith, ?_⟩
        intro T; have hT1 : T = 1 := (by dsimp only [T, sw19SmoothAlpha3k, sw19SmoothBeta3k]; norm_num)
        rw [hT1, mul_one, mul_one, Nat.floor_one]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp_half : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2e
        have hfun : (fun x : Fin n → Bool => (MixedLayeredCircuit.dictator n).eval (List.ofFn x)) =
            (fun x : Fin n → Bool => x ⟨0, by omega⟩) := funext hev
        rw [hfun]
        exact hasSmoothThresholdDegGe_mono hexp_half le_rfl (dictator_hasSmoothThresholdDegGe (n := n) (by omega))
    | succ m ih =>
        obtain ⟨c', c'', E, B, hc'0, hc''0, hc''1, hE1, _, hfam⟩ := ih
        have hα0 : 0 < sw19SmoothAlpha3k m := by dsimp only [sw19SmoothAlpha3k]; positivity
        have hα1 : sw19SmoothAlpha3k m ≤ 1 := by
          dsimp only [sw19SmoothAlpha3k]
          exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by positivity)
        have hβ0 : 0 ≤ sw19SmoothBeta3k m := by dsimp only [sw19SmoothBeta3k]; positivity
        have hα_eq1 : sw19SmoothAlpha3k m = 1 → sw19SmoothBeta3k m = 0 ∧ 1 ≤ c'' := fun h => by
          have hm0 : m = 0 := by
            dsimp only [sw19SmoothAlpha3k] at h
            have h1 : ((m + 1 : ℕ) : ℝ) = 1 := by
              have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := (by positivity); field_simp [hne] at h; linarith
            have : m + 1 = 1 := (by exact_mod_cast h1); omega
          subst hm0; exact ⟨by simp [sw19SmoothBeta3k], hc''1 rfl⟩
        obtain ⟨C', C'', E_next, hC'0, hC''0, hEn1, hnext⟩ :=
          sw19_corollary_5_21_mixed_step hα0 hα1 hβ0 hc'0 hc''0 hα_eq1 hE1
            (fun n hn => by
              obtain ⟨M_C, hv, hval, _, hdep, _, hsz, hsm⟩ := hfam n hn; exact ⟨M_C, hv, hval, hdep, hsz, hsm⟩)
        refine ⟨C', C'', E_next, 12, hC'0, hC''0, fun h => by omega, hEn1, by decide, fun N hN => ?_⟩
        obtain ⟨C_out, hvar, halt, hdep, hbf, hsz, hsm⟩ := hnext N hN
        have hexp1 : 1 / (1 + sw19SmoothAlpha3k m) = 1 - sw19SmoothAlpha3k (m + 1) := by
          dsimp only [sw19SmoothAlpha3k]; have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := (by positivity)
          have h2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := (by positivity); push_cast at h1 h2 ⊢; field_simp [h1, h2]; ring
        have hexp2 : (1 - sw19SmoothAlpha3k m + sw19SmoothBeta3k m) /
            (1 + sw19SmoothAlpha3k m) = sw19SmoothBeta3k (m + 1) := by
          dsimp only [sw19SmoothAlpha3k, sw19SmoothBeta3k]; have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := (by positivity)
          have h2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hnat : 2 * m + m * (m - 1) = (m + 1) * m := by
            cases m with
            | zero => rfl
            | succ r =>
                simp only [Nat.add_sub_cancel]; ring
          have hR : 2 * (m : ℝ) + ((m * (m - 1) : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hnat
          simp only [Nat.add_sub_cancel]; push_cast at h1 h2 hR ⊢; field_simp [h1, h2]; nlinarith
        refine ⟨C_out, hvar, halt.1, fun _ => halt, by omega, hbf, hsz, ?_⟩
        simpa only [hexp1, hexp2] using hsm
  obtain ⟨c', c'', E, B, hc'0, hc''0, _, hE1, hB1, hfam⟩ := hind k
  refine ⟨c', c'', E, B, hc'0, hc''0, hE1, hB1, fun n hn => ?_⟩
  obtain ⟨M_C, hvar, hval, halt, hdep, hbf, hsz, hsm⟩ := hfam n hn
  obtain ⟨hac0_var, hwf, hnomod, hac0_dep, hac0_sz, hac0_ev⟩ := M_C.toAC0Circuit_spec hval
  refine ⟨M_C.toAC0Circuit, M_C, rfl, hac0_var.trans hvar, hwf, hnomod,
    hac0_dep.trans hdep, (by rw [hac0_sz, hvar]; exact hsz), hval, halt, hdep, hbf, hsz, ?_⟩
  have hfun : (fun x : Fin n → Bool => M_C.toAC0Circuit.eval (List.ofFn x)) =
      (fun x : Fin n → Bool => M_C.eval (List.ofFn x)) := funext fun x => hac0_ev (List.ofFn x)
  rw [hfun]; exact hsm
/-- **Theorem 5.23 of Sherstov–Wu (Smooth Threshold Degree of Depth-`(3k + 1)` `AC⁰`):**
For every fixed integer `k ≥ 1`, there exist constants `c', c'' > 0` and `E, B ≥ 1` such that for
every `n ≥ 2`, there is an explicit `mod3`-free depth-`≤ 3 * k + 1` `AC0Circuit` `C` on `n`
variables (lowered from an explicit `IsBottomAlternating` `MixedLayeredCircuit` `M_C` with bottom
fan-in `≤ B * (Nat.log 2 n + 1)` and gate count `≤ (n + 2) ^ E`) whose Boolean function
`f_n x = C.eval (List.ofFn x)` has `exp(-c' · T)`-smooth threshold degree `≥ ⌊c'' · T⌋` for
`T = n^{1 - 2/(2k+3)} / (1 + log n)^{k^2/(2k+3)}`. -/
theorem sw19_theorem_5_23_depth_3k_plus_1_smooth_threshold_deg (k : ℕ) (hk : 1 ≤ k) :
    ∃ (c' c'' : ℝ) (E B : ℕ), 0 < c' ∧ 0 < c'' ∧ 1 ≤ E ∧ 1 ≤ B ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ (C : AC0Circuit) (M_C : MixedLayeredCircuit),
          C = M_C.toAC0Circuit ∧ C.varCount = n ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ 3 * k + 1 ∧ C.gates.length ≤ (n + 2) ^ E ∧ M_C.IsBottomAlternating ∧
          M_C.layers.length ≤ 3 * k + 1 ∧ M_C.bottomFanIn ≤ B * (Nat.log 2 n + 1) ∧
          MixedLayeredCircuit.wiresAfter (2 * n) M_C.layers ≤ (n + 2) ^ E ∧
          let T := (n : ℝ) ^ (1 - sw19SmoothAlpha3k1 k) / (1 + Real.log (n : ℝ)) ^ (sw19SmoothBeta3k1 k)
          HasSmoothThresholdDegGe (fun x : Fin n → Bool => C.eval (List.ofFn x))
            (Real.exp (-c' * T)) (Nat.floor (c'' * T)) := by
  -- Step 1: Depth-`2` `IsBottomAndMonotone` Minsky–Papert dual base family (`α = 2 / 3`, `β = 0`):
  obtain ⟨c_mp, hcmp0, hcmp1, hT51⟩ := sw19_theorem_5_1_mp_smooth_threshold_deg
  have hbase_mp : ∀ n : ℕ, 2 ≤ n →
      ∃ L_C : LayeredCircuit,
        L_C.varCount = n ∧ L_C.IsBottomAndMonotone ∧ L_C.layers.length ≤ 2 ∧
        LayeredCircuit.wiresAfter L_C.baseWires L_C.layers ≤ (n + 2) ^ 2 ∧
        let T := (n : ℝ) ^ (1 - (2 / 3 : ℝ)) / (1 + Real.log (n : ℝ)) ^ (0 : ℝ)
        HasSmoothThresholdDegGe (fun x : Fin n → Bool => L_C.eval (List.ofFn x))
          (Real.exp (-(max (2 * Real.log 12) 1) * T))
          (Nat.floor ((c_mp / 4) * T)) := fun n hn => by
    by_cases hn4 : n < 4
    · obtain ⟨hv, hm, hl, _, hwa, hev⟩ :=
        dictatorLayeredCircuit_spec (n := n) (k := 2) (by omega) (by decide)
      refine ⟨dictatorLayeredCircuit n 2, hv, hm, hl.le, by rw [hwa]; nlinarith, ?_⟩
      intro T
      have hT_eq : T = (n : ℝ) ^ ((1 : ℝ) / 3) := by dsimp only [T]; rw [Real.rpow_zero, div_one]; congr 1; ring
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn4R : (n : ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
      have hT_ge1 : 1 ≤ T := by rw [hT_eq]; exact Real.one_le_rpow hn1R (by positivity)
      have hT_lt2 : T ≤ 2 := by
        rw [hT_eq]
        have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn4R (by positivity)
        have h2 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
          have h48 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (8 : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
          have h82 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact h48.trans_eq h82
        exact h1.trans h2
      have hexp_half : Real.exp (-(max (2 * Real.log 12) 1) * T) ≤ 1 / 2 := by
        have hge1 : 1 ≤ max (2 * Real.log 12) 1 * T :=
          mul_le_mul (le_max_right _ _) hT_ge1 zero_le_one (le_trans zero_le_one (le_max_right _ _)) |>.trans'
            (by norm_num)
        have he1 : Real.exp (-(max (2 * Real.log 12) 1) * T) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact he1.trans (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2e)
      have hfl_le1 : Nat.floor ((c_mp / 4) * T) ≤ 1 := Nat.floor_le_of_le (by nlinarith)
      have hfun : (fun x : Fin n → Bool => (dictatorLayeredCircuit n 2).eval (List.ofFn x)) =
          (fun x : Fin n → Bool => x ⟨0, by omega⟩) := funext hev
      rw [hfun]
      exact hasSmoothThresholdDegGe_mono hexp_half hfl_le1 (dictator_hasSmoothThresholdDegGe (n := n) (by omega))
    · have hn4' : 4 ≤ n := (by omega); let m := Nat.floor (((n : ℝ) / 4) ^ ((1 : ℝ) / 3))
      have hm_le : (m : ℝ) ≤ ((n : ℝ) / 4) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
      have hmn : m * (4 * m ^ 2) ≤ n := by
        have h1 : (m : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) / 4 := by
          calc (m : ℝ) ^ (3 : ℕ) ≤ (((n : ℝ) / 4) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
                pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 3
            _ = (n : ℝ) / 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        exact_mod_cast (show ((m * (4 * m ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith)
      have hm1 : 1 ≤ m := by
        have hge1 : (1 : ℝ) ≤ ((n : ℝ) / 4) ^ ((1 : ℝ) / 3) :=
          Real.one_le_rpow (by
            have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
            linarith) (by positivity)
        have hlt := Nat.lt_floor_add_one (((n : ℝ) / 4) ^ ((1 : ℝ) / 3))
        by_contra h0; have hm0 : m = 0 := by omega
        change ((n : ℝ) / 4) ^ ((1 : ℝ) / 3) < (m : ℝ) + 1 at hlt; rw [hm0] at hlt; norm_num at hlt; linarith
      have hm_ge : (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) := by
        have hlt := Nat.lt_floor_add_one (((n : ℝ) / 4) ^ ((1 : ℝ) / 3))
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hhalf : (((n : ℝ) / 4) ^ ((1 : ℝ) / 3)) / 2 ≤ (m : ℝ) := by linarith
        have h4c : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
          have h48 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (8 : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
          have h82 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact h48.trans_eq h82
        have hdiv : (n : ℝ) ^ ((1 : ℝ) / 3) / 4 ≤ (((n : ℝ) / 4) ^ ((1 : ℝ) / 3)) / 2 := by
          rw [Real.div_rpow (Nat.cast_nonneg n) (by norm_num), div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith [mul_le_mul_of_nonneg_left h4c (show (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) by positivity)]
        linarith
      obtain ⟨hmono, hlen, hwa, hev⟩ := mpDualLayeredCircuit_spec hmn
      have hm_le_n : m ≤ n := le_trans (Nat.le_mul_of_pos_right m (by positivity)) hmn
      refine ⟨mpDualLayeredCircuit n m, rfl, hmono, hlen.le, by rw [hwa]; nlinarith, ?_⟩
      intro T
      have hT_eq : T = (n : ℝ) ^ ((1 : ℝ) / 3) := by dsimp only [T]; rw [Real.rpow_zero, div_one]; congr 1; ring
      let D := Nat.floor ((c_mp / 4) * T)
      have hD_le_cm : (D : ℝ) ≤ c_mp * (m : ℝ) := by
        calc (D : ℝ) ≤ (c_mp / 4) * T := Nat.floor_le (by rw [hT_eq]; positivity)
          _ = c_mp * ((1 / 4) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by rw [hT_eq]; ring
          _ ≤ c_mp * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge hcmp0.le
      have hD_le_m : D ≤ m := by
        have : (D : ℝ) ≤ (m : ℝ) := hD_le_cm.trans (mul_le_of_le_one_left (Nat.cast_nonneg m) hcmp1.le)
        exact_mod_cast this
      have hD_le_sr : (D : ℝ) ≤ c_mp * Real.sqrt ((4 * m ^ 2 : ℕ) : ℝ) := by
        have hsr : Real.sqrt ((4 * m ^ 2 : ℕ) : ℝ) = 2 * (m : ℝ) := by
          rw [show ((4 * m ^ 2 : ℕ) : ℝ) = (2 * (m : ℝ)) ^ 2 by push_cast; ring, Real.sqrt_sq (by positivity)]
        rw [hsr]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have h51 := hT51 m (4 * m ^ 2) D hm1 (by nlinarith) hD_le_m hD_le_sr
      have hmp_eq : (fun z : Fin (m * (4 * m ^ 2)) → Bool =>
          decide (∀ i : Fin m, ∃ j : Fin (4 * m ^ 2), z (finProdFinEquiv (i, j)) = true)) =
          RS10SmoothDualMPPolyCore.mpBool m := by
        funext z; dsimp only [RS10SmoothDualMPPolyCore.mpBool, blockUnflatten]
        have hlt_ij : ∀ (i : Fin m) (j : Fin (4 * m ^ 2)),
            i.val * (4 * m ^ 2) + j.val < m * (4 * m ^ 2) := fun i j => by
          calc i.val * (4 * m ^ 2) + j.val < i.val * (4 * m ^ 2) + 4 * m ^ 2 :=
                Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * (4 * m ^ 2) := (Nat.succ_mul i.val _).symm
            _ ≤ m * (4 * m ^ 2) := Nat.mul_le_mul_right _ i.isLt
        congr 1; refine propext ⟨fun h i => ?_, fun h i => ?_⟩
        · obtain ⟨j, hj⟩ := h i; refine ⟨j, ?_⟩
          have hfin : (⟨i.val * (4 * m ^ 2) + j.val, hlt_ij i j⟩ : Fin (m * (4 * m ^ 2))) =
              finProdFinEquiv (i, j) := Fin.ext (by dsimp only [finProdFinEquiv]; simp; ring)
          rwa [hfin]
        · obtain ⟨j, hj⟩ := h i; refine ⟨j, ?_⟩
          have hfin : finProdFinEquiv (i, j) =
              (⟨i.val * (4 * m ^ 2) + j.val, hlt_ij i j⟩ : Fin (m * (4 * m ^ 2))) :=
            Fin.ext (by dsimp only [finProdFinEquiv]; simp; ring)
          rwa [hfin]
      rw [hmp_eq] at h51
      have h51_dual := hasSmoothThresholdDegGe_pad hmn
        (hasSmoothThresholdDegGe_not (hasSmoothThresholdDegGe_neg_inputs h51))
      have hfun : (fun x : Fin n → Bool => (mpDualLayeredCircuit n m).eval (List.ofFn x)) =
          (fun x : Fin n → Bool =>
            !(RS10SmoothDualMPPolyCore.mpBool m fun p => !x ⟨p.val, lt_of_lt_of_le p.isLt hmn⟩)) := funext hev
      rw [hfun]
      have hm_le_T : (m : ℝ) + 1 ≤ 2 * T := by
        rw [hT_eq]
        have h1 : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
          hm_le.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
        have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by positivity)
        linarith
      have h12_ge : Real.exp (-(max (2 * Real.log 12) 1) * T) ≤ (12 : ℝ) ^ (-(m + 1 : ℤ)) := by
        have h12_eq : (12 : ℝ) ^ (-(m + 1 : ℤ)) = Real.exp (-Real.log 12 * ((m : ℝ) + 1)) := by
          rw [show -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; rfl,
            zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
          congr 1; push_cast; ring
        rw [h12_eq]; refine Real.exp_le_exp.mpr ?_; have hlog12_nn : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
        have h1 : Real.log 12 * ((m : ℝ) + 1) ≤ (2 * Real.log 12) * T := by nlinarith
        have hT_nn : 0 ≤ T := by rw [hT_eq]; positivity
        have h2 : (2 * Real.log 12) * T ≤ max (2 * Real.log 12) 1 * T :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hT_nn
        linarith
      exact hasSmoothThresholdDegGe_mono h12_ge le_rfl h51_dual
  -- Step 2: Apply `+2`-depth `sw19_corollary_5_21_monotone_step` for `k = 1`, then `+3` induction!
  obtain ⟨c'_1, c''_1, E_1, hc'1_0, hc''1_0, hE1_1, hfam1⟩ :=
    sw19_corollary_5_21_monotone_step (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 2 / 3)
      (by norm_num : (2 / 3 : ℝ) ≤ 1) le_rfl (by positivity) (by positivity)
      (fun h => by norm_num at h) (by decide : 1 ≤ 2) hbase_mp
  have hind : ∀ r : ℕ,
      ∃ (c' c'' : ℝ) (E B : ℕ), 0 < c' ∧ 0 < c'' ∧ 1 ≤ E ∧ 1 ≤ B ∧
        ∀ n : ℕ, 2 ≤ n →
          ∃ M_C : MixedLayeredCircuit,
            M_C.varCount = n ∧ M_C.IsBottomAlternating ∧ M_C.layers.length ≤ 3 * (r + 1) + 1 ∧
            M_C.bottomFanIn ≤ B * (Nat.log 2 n + 1) ∧ MixedLayeredCircuit.wiresAfter (2 * n) M_C.layers ≤ (n + 2) ^ E ∧
            let T := (n : ℝ) ^ (1 - sw19SmoothAlpha3k1 (r + 1)) / (1 + Real.log (n : ℝ)) ^ (sw19SmoothBeta3k1 (r + 1))
            HasSmoothThresholdDegGe (fun x : Fin n → Bool => M_C.eval (List.ofFn x))
              (Real.exp (-c' * T)) (Nat.floor (c'' * T)) := fun r => by
    induction r with
    | zero =>
        refine ⟨c'_1, c''_1, E_1, 12, hc'1_0, hc''1_0, hE1_1, by decide, fun n hn => ?_⟩
        obtain ⟨C_out, hvar, halt, hdep, hbf, hsz, hsm⟩ := hfam1 n hn
        have hexp1 : (1 : ℝ) / (1 + 2 / 3) = 1 - sw19SmoothAlpha3k1 1 := by dsimp only [sw19SmoothAlpha3k1]; norm_num
        have hexp2 : ((1 : ℝ) - 2 / 3 + 0) / (1 + 2 / 3) = sw19SmoothBeta3k1 1 := by
          dsimp only [sw19SmoothBeta3k1]; norm_num
        refine ⟨C_out, hvar, halt, by omega, hbf, hsz, ?_⟩
        simpa only [hexp1, hexp2] using hsm
    | succ r ih =>
        obtain ⟨c', c'', E, _, hc'0, hc''0, hE1, _, hfam_r⟩ := ih; let m := r + 1
        have hα0 : 0 < sw19SmoothAlpha3k1 m := by dsimp only [sw19SmoothAlpha3k1]; positivity
        have hα_lt1 : sw19SmoothAlpha3k1 m < 1 := by
          dsimp only [sw19SmoothAlpha3k1]; rw [div_lt_one (by positivity)]
          exact_mod_cast (by omega : 2 < 2 * m + 3)
        have hβ0 : 0 ≤ sw19SmoothBeta3k1 m := by dsimp only [sw19SmoothBeta3k1]; positivity
        obtain ⟨C', C'', E_next, hC'0, hC''0, hEn1, hnext⟩ :=
          sw19_corollary_5_21_mixed_step hα0 hα_lt1.le hβ0 hc'0 hc''0
            (fun h => (hα_lt1.ne h).elim) hE1
            (fun n hn => by
              obtain ⟨M_C, hv, halt, hdep, _, hsz, hsm⟩ := hfam_r n hn; exact ⟨M_C, hv, halt.1, hdep, hsz, hsm⟩)
        refine ⟨C', C'', E_next, 12, hC'0, hC''0, hEn1, by decide, fun N hN => ?_⟩
        obtain ⟨C_out, hvar, halt, hdep, hbf, hsz, hsm⟩ := hnext N hN
        have hexp1 : 1 / (1 + sw19SmoothAlpha3k1 m) = 1 - sw19SmoothAlpha3k1 (m + 1) := by
          dsimp only [sw19SmoothAlpha3k1]; have h1 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := (by positivity)
          have h2 : ((2 * (m + 1) + 3 : ℕ) : ℝ) ≠ 0 := (by positivity); push_cast at h1 h2 ⊢; field_simp [h1, h2]; ring
        have hexp2 : (1 - sw19SmoothAlpha3k1 m + sw19SmoothBeta3k1 m) /
            (1 + sw19SmoothAlpha3k1 m) = sw19SmoothBeta3k1 (m + 1) := by
          dsimp only [sw19SmoothAlpha3k1, sw19SmoothBeta3k1]; have h1 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := (by positivity)
          have h2 : ((2 * (m + 1) + 3 : ℕ) : ℝ) ≠ 0 := (by positivity); push_cast at h1 h2 ⊢; field_simp [h1, h2]; ring
        refine ⟨C_out, hvar, halt, by omega, hbf, hsz, ?_⟩
        simpa only [hexp1, hexp2] using hsm
  obtain ⟨c', c'', E, B, hc'0, hc''0, hE1, hB1, hfam⟩ := hind (k - 1); have hk_eq : (k - 1) + 1 = k := (by omega)
  rw [hk_eq] at hfam; refine ⟨c', c'', E, B, hc'0, hc''0, hE1, hB1, fun n hn => ?_⟩
  obtain ⟨M_C, hvar, halt, hdep, hbf, hsz, hsm⟩ := hfam n hn
  obtain ⟨hac0_var, hwf, hnomod, hac0_dep, hac0_sz, hac0_ev⟩ := M_C.toAC0Circuit_spec halt.1
  refine ⟨M_C.toAC0Circuit, M_C, rfl, hac0_var.trans hvar, hwf, hnomod,
    hac0_dep.trans hdep, (by rw [hac0_sz, hvar]; exact hsz), halt, hdep, hbf, hsz, ?_⟩
  have hfun : (fun x : Fin n → Bool => M_C.toAC0Circuit.eval (List.ofFn x)) =
      (fun x : Fin n → Bool => M_C.eval (List.ofFn x)) := funext fun x => hac0_ev (List.ofFn x)
  rw [hfun]; exact hsm

/-! ## Section 3: Near-Linear `AC⁰` Sign-Rank and `UPP` (`Theorems 5.24–5.25`, `1.2`, `1.3`, `1.5`) -/
/-- Any `HasSmoothThresholdDegGe f γ D` witness with `1 ≤ D` yields an everywhere-`γ`-smooth `IsThresholdDual (sgnFn
f) (D - 1)` witness `ψ z = μ z · sgn (f z)`. -/
private theorem hasSmoothThresholdDegGe_to_thresholdDual {n D : ℕ}
    {f : (Fin n → Bool) → Bool} {γ : ℝ} (hD : 1 ≤ D) (hsm : HasSmoothThresholdDegGe f γ D) :
    ∃ ψ : (Fin n → Bool) → ℝ,
      IsThresholdDual (sgnFn f) (D - 1) ψ ∧ ∀ z : Fin n → Bool, γ / ((2 ^ n : ℕ) : ℝ) ≤ |ψ z| := by
  obtain ⟨μ, hnn, hsum, hlow, horth⟩ := hsm; refine ⟨fun z => μ z * sgn (f z), ⟨?_, ?_, ?_⟩, ?_⟩
  · have habs : ∀ z, |μ z * sgn (f z)| = μ z := fun z => by
      rw [abs_mul, abs_of_nonneg (hnn z), abs_sgn, mul_one]
    simpa only [habs] using hsum
  · intro S hS; exact horth S (by omega)
  · intro z; cases hfz : f z <;> simp [sgnFn, sgn, hfz, hnn z]
  · intro z; rw [abs_mul, abs_of_nonneg (hnn z), abs_sgn, mul_one]; exact hlow z
/-- Sign-rank is monotone under arbitrary row and column pullbacks. -/
private theorem hasSignRankLe_comap {X Y X' Y' : Type} {S : Matrix X Y ℝ} {r : ℕ}
    (φ : X' → X) (ψ : Y' → Y) (h : HasSignRankLe S r) :
    HasSignRankLe (fun x' y' => S (φ x') (ψ y')) r := by
  obtain ⟨u, v, huv⟩ := h; exact ⟨fun x' => u (φ x'), fun y' => v (ψ y'), fun x' y' => huv (φ x') (ψ y')⟩
/-- Concatenation of two `Fin N → Bool` vectors into `Fin (2 * N) → Bool`. -/
private def concatFin {N : ℕ} (a b : Fin N → Bool) : Fin (2 * N) → Bool :=
  fun k => if hk : k.val < N then a ⟨k.val, hk⟩ else b ⟨k.val - N, by omega⟩
/-- `List.ofFn (concatFin a b)` equals `List.ofFn a ++ List.ofFn b`. -/
private theorem ofFn_concatFin {N : ℕ} (a b : Fin N → Bool) :
    List.ofFn (concatFin a b) = List.ofFn a ++ List.ofFn b := by
  refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
  simp only [List.getElem_ofFn, concatFin]; by_cases hk : k < N
  · simp only [hk, ↓reduceDIte]; rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]
  · simp only [hk, ↓reduceDIte]; rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]
/-- Alice's two-party embedding `PMRow n t → (Fin N → Bool)` placing `x_{i, j}` and `¬x_{i, j}` at coordinates `i *
(2 * t) + 2 * j` and `i * (2 * t) + 2 * j + 1`. -/
private def pmEmbedA {n t N : ℕ} (ht : 0 < t) (x : PMRow n t) : Fin N → Bool :=
  fun r =>
    if hr : r.val < (2 * t) * n then
      let q : Fin n := ⟨r.val / (2 * t), Nat.div_lt_of_lt_mul hr⟩; let rem := r.val % (2 * t)
      let j : Fin t := ⟨rem / 2, by have := Nat.mod_lt r.val (by omega : 0 < 2 * t); omega⟩
      if rem % 2 = 0 then x q j else !(x q j)
    else false
/-- Bob's two-party embedding `PMCol n t → (Fin N → Bool)` selecting block index `V_i` and polarity bit `w_i` inside
block `i` of length `2 * t`. -/
private def pmEmbedB {n t N : ℕ} (ht : 0 < t) (vw : PMCol n t) : Fin N → Bool :=
  fun r =>
    if hr : r.val < (2 * t) * n then
      let q : Fin n := ⟨r.val / (2 * t), Nat.div_lt_of_lt_mul hr⟩; let rem := r.val % (2 * t)
      let j : Fin t := ⟨rem / 2, by have := Nat.mod_lt r.val (by omega : 0 < 2 * t); omega⟩
      decide (j = vw.1 q) && (if rem % 2 = 0 then !(vw.2 q) else vw.2 q)
    else false
/-- Applying `OR_{2t} ∘ AND_2` across block `i` to `(pmEmbedA ht x, pmEmbedB ht vw)` recovers `pmExtract x vw i`
exactly (`x_{i, V_i} ⊕ w_i`). -/
private theorem pmEmbed_or_and2_eq {n t N : ℕ} (ht : 0 < t) (hN : (2 * t) * n ≤ N)
    (x : PMRow n t) (vw : PMCol n t) (i : Fin n) :
    decide (∃ u : Fin (2 * t),
      pmEmbedA (N := N) ht x ⟨i.val * (2 * t) + u.val, lt_of_lt_of_le (mul_add_lt_mul' i.isLt u.isLt) hN⟩ = true ∧
      pmEmbedB (N := N) ht vw ⟨i.val * (2 * t) + u.val, lt_of_lt_of_le (mul_add_lt_mul' i.isLt u.isLt) hN⟩ = true) =
    pmExtract x vw i := by
  have hidx_lt : ∀ u : Fin (2 * t), i.val * (2 * t) + u.val < (2 * t) * n := fun u => by
    calc i.val * (2 * t) + u.val < i.val * (2 * t) + 2 * t := Nat.add_lt_add_left u.isLt _
      _ = (2 * t) * (i.val + 1) := by ring
      _ ≤ (2 * t) * n := Nat.mul_le_mul_left _ i.isLt
  have hdiv : ∀ u : Fin (2 * t), (i.val * (2 * t) + u.val) / (2 * t) = i.val := fun u => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * t), Nat.div_eq_of_lt u.isLt, Nat.zero_add]
  have hmod : ∀ u : Fin (2 * t), (i.val * (2 * t) + u.val) % (2 * t) = u.val := fun u => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨u, ha, hb⟩; have hr := hidx_lt u; dsimp only [pmEmbedA, pmEmbedB] at ha hb
    simp only [hr, ↓reduceDIte, hdiv u, hmod u, Fin.eta, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    rcases hb with ⟨hj_eq, hpar_b⟩; rw [hj_eq] at ha; dsimp only [pmExtract]; by_cases hp : u.val % 2 = 0
    · simp only [hp, ↓reduceIte] at ha hpar_b; cases hw : vw.2 i <;> simp_all
    · simp only [hp, ↓reduceIte] at ha hpar_b; cases hx : x i (vw.1 i) <;> simp_all
  · intro hpm; dsimp only [pmExtract] at hpm; cases hw : vw.2 i
    · rw [hw] at hpm; have hx : x i (vw.1 i) = true := (by simpa using hpm)
      let u : Fin (2 * t) := ⟨2 * (vw.1 i).val, by omega⟩
      have hr := hidx_lt u; have hp : u.val % 2 = 0 := (by dsimp only [u]; omega)
      have hj : (⟨u.val / 2, by
          have := Nat.mod_lt (i.val * (2 * t) + u.val) (by omega : 0 < 2 * t); omega⟩ : Fin t) =
          vw.1 i := Fin.ext (by dsimp only [u]; omega)
      refine ⟨u, ?_, ?_⟩
      · dsimp only [pmEmbedA]; simp only [hr, ↓reduceDIte, hdiv u, hmod u, Fin.eta, hp, ↓reduceIte, hj, hx]
      · dsimp only [pmEmbedB]
        simp only [hr, ↓reduceDIte, hdiv u, hmod u, Fin.eta, hj, decide_true, hp, ↓reduceIte,
          hw, Bool.not_false, Bool.and_self]
    · rw [hw] at hpm; have hx : x i (vw.1 i) = false := (by cases hxv : x i (vw.1 i) <;> simp_all)
      let u : Fin (2 * t) := ⟨2 * (vw.1 i).val + 1, by omega⟩
      have hr := hidx_lt u; have hp : u.val % 2 ≠ 0 := (by dsimp only [u]; omega)
      have hj : (⟨u.val / 2, by
          have := Nat.mod_lt (i.val * (2 * t) + u.val) (by omega : 0 < 2 * t); omega⟩ : Fin t) =
          vw.1 i := Fin.ext (by dsimp only [u]; omega)
      refine ⟨u, ?_, ?_⟩
      · dsimp only [pmEmbedA]
        simp only [hr, ↓reduceDIte, hdiv u, hmod u, Fin.eta, hp, ↓reduceIte, hj, hx, Bool.not_false]
      · dsimp only [pmEmbedB]
        simp only [hr, ↓reduceDIte, hdiv u, hmod u, Fin.eta, hj, decide_true, hp, ↓reduceIte, hw, Bool.and_self]
/-- Evaluation and polynomial size bound of `(composeOrAnd2 N (2 * t) M_C).toAC0Circuit` on `List.ofFn (pmEmbedA ht
x) ++ List.ofFn (pmEmbedB ht vw)`. -/
private theorem composeOrAnd2_pmEmbed_spec {n t N D_dep E B : ℕ}
    (hN2 : 2 ≤ N) (ht : 0 < t) (h2tn : (2 * t) * n ≤ N) (hn_le_N : n ≤ N)
    (M_C : MixedLayeredCircuit) (hMC_var : M_C.varCount = n) (hMC_alt : M_C.IsBottomAlternating)
    (hMC_dep : M_C.layers.length ≤ D_dep) (hMC_bf : M_C.bottomFanIn ≤ B * (Nat.log 2 n + 1))
    (hMC_wa : MixedLayeredCircuit.wiresAfter (2 * n) M_C.layers ≤ (n + 2) ^ E) :
    let C := (composeOrAnd2 N (2 * t) M_C).toAC0Circuit
    C.varCount = 2 * N ∧ C.WellFormed ∧ (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
    C.depth ≤ D_dep ∧ C.gates.length ≤ (2 * N + 2) ^ (E + (2 * t) * B + 2) ∧ ∀ (x : PMRow n t) (vw : PMCol n t),
      C.eval (List.ofFn (pmEmbedA (N := N) ht x) ++ List.ofFn (pmEmbedB (N := N) ht vw)) =
        M_C.eval (List.ofFn (pmExtract x vw)) := by
  let M_2N := composeOrAnd2 N (2 * t) M_C
  obtain ⟨h2N_var, h2N_alt, h2N_dep, _, h2N_wa, h2N_ev⟩ := composeOrAnd2_spec h2tn M_C hMC_var hMC_alt
  obtain ⟨hac0_var, hwf, hnomod, hac0_dep, hac0_sz, hac0_ev⟩ := M_2N.toAC0Circuit_spec h2N_alt.1
  have hsz_bound : M_2N.toAC0Circuit.gates.length ≤ (2 * N + 2) ^ (E + (2 * t) * B + 2) := by
    rw [hac0_sz, h2N_var]
    have hbf_N : M_C.bottomFanIn ≤ B * (Nat.log 2 N + 1) :=
      hMC_bf.trans (Nat.mul_le_mul_left B (Nat.add_le_add_right (Nat.log_mono_right hn_le_N) 1))
    have h2pow_log : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N + 2 := by
      rw [pow_succ']; have := Nat.pow_log_le_self 2 (by omega : N ≠ 0); omega
    have hfan_pow : (2 ^ (2 * t)) ^ M_C.bottomFanIn ≤ (2 * N + 2) ^ ((2 * t) * B) := by
      calc (2 ^ (2 * t)) ^ M_C.bottomFanIn ≤ (2 ^ (2 * t)) ^ (B * (Nat.log 2 N + 1)) :=
            Nat.pow_le_pow_right (Nat.one_le_two_pow) hbf_N
        _ = (2 ^ (Nat.log 2 N + 1)) ^ ((2 * t) * B) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (2 * N + 2) ^ ((2 * t) * B) := Nat.pow_le_pow_left h2pow_log _
    have hwa_E : MixedLayeredCircuit.wiresAfter (2 * n) M_C.layers ≤ (2 * N + 2) ^ E :=
      hMC_wa.trans (Nat.pow_le_pow_left (by omega : n + 2 ≤ 2 * N + 2) E)
    have h1_le_mB : 1 ≤ (2 * N + 2) ^ ((2 * t) * B) := Nat.one_le_pow _ _ (by omega)
    calc MixedLayeredCircuit.wiresAfter (2 * (2 * N)) M_2N.layers
        = MixedLayeredCircuit.wiresAfter (4 * N) M_2N.layers := by rw [show 2 * (2 * N) = 4 * N by ring]
      _ ≤ 4 * N + MixedLayeredCircuit.wiresAfter (2 * n) M_C.layers * ((2 ^ (2 * t)) ^ M_C.bottomFanIn + 1) := h2N_wa
      _ ≤ 2 * (2 * N + 2) + (2 * N + 2) ^ E * (2 * (2 * N + 2) ^ ((2 * t) * B)) :=
          Nat.add_le_add (by omega) (Nat.mul_le_mul hwa_E (by omega))
      _ = 2 * (2 * N + 2) + 2 * (2 * N + 2) ^ (E + (2 * t) * B) := by rw [pow_add]; ring
      _ ≤ 2 * ((2 * N + 2) * (2 * N + 2) ^ (E + (2 * t) * B)) +
            2 * ((2 * N + 2) * (2 * N + 2) ^ (E + (2 * t) * B)) :=
          Nat.add_le_add
            (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))))
            (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by omega)))
      _ = 4 * (2 * N + 2) ^ (E + (2 * t) * B + 1) := by rw [pow_succ']; ring
      _ ≤ (2 * N + 2) * (2 * N + 2) ^ (E + (2 * t) * B + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * N + 2) ^ (E + (2 * t) * B + 2) := (pow_succ' (2 * N + 2) (E + (2 * t) * B + 1)).symm
  refine ⟨hac0_var.trans h2N_var, hwf, hnomod, hac0_dep.trans (h2N_dep.trans_le hMC_dep), hsz_bound, fun x vw => ?_⟩
  rw [hac0_ev, ← ofFn_concatFin, h2N_ev]; congr 1; congr 1; funext i; rw [← pmEmbed_or_and2_eq ht h2tn x vw i]
  have hlt_N : ∀ u : Fin (2 * t), i.val * (2 * t) + u.val < N := fun u =>
    lt_of_lt_of_le (mul_add_lt_mul' i.isLt u.isLt) h2tn
  congr 1; refine propext ⟨fun ⟨u, ha, hb⟩ => ⟨u, ?_, ?_⟩, fun ⟨u, ha, hb⟩ => ⟨u, ?_, ?_⟩⟩
  · have hlt := hlt_N u; dsimp only [concatFin] at ha; simp only [hlt, ↓reduceDIte] at ha; exact ha
  · have hnlt : ¬(N + (i.val * (2 * t) + u.val) < N) := by omega
    dsimp only [concatFin] at hb; simp only [hnlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hb; exact hb
  · have hlt := hlt_N u; dsimp only [concatFin]; simp only [hlt, ↓reduceDIte]; exact ha
  · have hnlt : ¬(N + (i.val * (2 * t) + u.val) < N) := by omega
    dsimp only [concatFin]; simp only [hnlt, ↓reduceDIte, Nat.add_sub_cancel_left]; exact hb
/-- Depth-`1` two-party `AND_2` circuit `a_0 ∧ b_0` on `2 * N` inputs (`N ≥ 1`), used for finite base cases `2 ≤ N <
N₀` where sign-rank `≥ 2` is required. -/
private def and2MixedCircuit (N : ℕ) : MixedLayeredCircuit where
  varCount := 2 * N
  layers := [[(true, [0, N])]]
  output := 4 * N
/-- Specification and sign-rank `≥ 2` lower bound for `and2MixedCircuit N` (`1 ≤ N`). -/
private theorem and2MixedCircuit_spec_and_signRank {N : ℕ} (hN : 1 ≤ N) :
    let M := and2MixedCircuit N
    M.Valid ∧ M.varCount = 2 * N ∧ M.layers.length = 1 ∧ MixedLayeredCircuit.wiresAfter (4 * N) M.layers = 4 * N + 1 ∧
    (∀ a b : Fin N → Bool, M.toAC0Circuit.eval (List.ofFn a ++ List.ofFn b) = (a ⟨0, hN⟩ && b ⟨0, hN⟩)) ∧ (∀ r : ℕ,
      HasSignRankLe (fun a b : Fin N → Bool => sgn (M.toAC0Circuit.eval (List.ofFn a ++ List.ofFn b))) r → 2 ≤ r) := by
  have hval : (and2MixedCircuit N).Valid := by
    refine ⟨⟨?_, trivial⟩, ?_⟩
    · dsimp only [and2MixedCircuit]; intro g hg s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl <;> omega
    · dsimp only [and2MixedCircuit, MixedLayeredCircuit.wiresAfter]; simp; omega
  obtain ⟨_, _, _, _, _, hac0_ev⟩ := (and2MixedCircuit N).toAC0Circuit_spec hval
  have hev : ∀ a b : Fin N → Bool,
      (and2MixedCircuit N).toAC0Circuit.eval (List.ofFn a ++ List.ofFn b) = (a ⟨0, hN⟩ && b ⟨0, hN⟩) := fun a b => by
    rw [hac0_ev, ← ofFn_concatFin a b]; let w := List.ofFn (concatFin a b)
    let base := (and2MixedCircuit N).evalBase w; have h0N : 0 < N := hN
    have hbase_len : base.length = 4 * N := by simp [base, and2MixedCircuit, MixedLayeredCircuit.evalBase]; omega
    have hlk0 : OracleCircuit.lookup base 0 = a ⟨0, hN⟩ := by
      dsimp only [base, and2MixedCircuit, MixedLayeredCircuit.evalBase, OracleCircuit.lookup]
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map,
        List.getElem_range, lookup_ofFn (concatFin a b) 0 (by omega)]
      simp only [concatFin, h0N, ↓reduceDIte]
    have hlkN : OracleCircuit.lookup base N = b ⟨0, hN⟩ := by
      dsimp only [base, and2MixedCircuit, MixedLayeredCircuit.evalBase, OracleCircuit.lookup]
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map,
        List.getElem_range, lookup_ofFn (concatFin a b) N (by omega)]
      simp only [concatFin, Nat.lt_irrefl, ↓reduceDIte, Nat.sub_self]
    change OracleCircuit.lookup (base ++ [MixedLayeredCircuit.evalGate base (true, [0, N])]) (4 * N) = _
    dsimp only [MixedLayeredCircuit.evalGate]
    simp only [↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, hlk0, hlkN]; dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [hbase_len]), hbase_len, Nat.sub_self]; rfl
  refine ⟨hval, rfl, rfl, rfl, hev, fun r hsr => ?_⟩
  obtain ⟨u, v, huv⟩ := hsr; let f0 : Fin N → Bool := fun _ => false; let f1 : Fin N → Bool := fun _ => true
  by_contra hlt2
  have hr_le1 : r ≤ 1 := by omega
  interval_cases r
  · have h0 := huv f0 f0; simp [dotProduct] at h0
  · have h00 := huv f0 f0; have h01 := huv f0 f1; have h10 := huv f1 f0; have h11 := huv f1 f1
    dsimp only at h00 h01 h10 h11; rw [hev] at h00 h01 h10 h11; simp [f0, f1, sgn, dotProduct] at h00 h01 h10 h11
    nlinarith [mul_pos (by linarith : 0 < u f0 0 * v f1 0) (by linarith : 0 < u f1 0 * v f0 0),
      mul_neg_of_pos_of_neg (by linarith : 0 < u f0 0 * v f0 0) (by linarith : u f1 0 * v f1 0 < 0)]
/-- **Unified Pattern-Matrix Lifting (`Smooth Threshold Degree` → `AC⁰ Sign-Rank & UPP`):**
Given any `IsBottomAlternating` `MixedLayeredCircuit` family of depth `≤ D_dep` (`1 ≤ D_dep`),
bottom fan-in `≤ B * (Nat.log 2 n + 1)`, size `≤ (n + 2) ^ E`, and
`exp(-c' · n^{1-α} / (1 + log n)^β)`-smooth threshold degree `≥ ⌊c'' · n^{1-α} / (1 + log n)^β⌋`
(`0 < α < 1`, `0 ≤ β`), constructs an explicit `mod3`-free depth-`≤ D_dep` `AC0Circuit` family on
`2 * N` inputs (`N ≥ 2`) of polynomial size `≤ (2 * N + 2) ^ E_out` with sign-rank `≥ exp(c_out · T_N)`
and `UPP` (`PrivComputesPP`) communication complexity `≥ c_out · T_N`. -/
private theorem sw19_lift_smooth_family_to_signRank_upp {α β c' c'' : ℝ} {D_dep E B : ℕ}
    (hD_dep : 1 ≤ D_dep) (_hα0 : 0 < α) (hα_lt1 : α < 1) (hβ0 : 0 ≤ β)
    (hc'0 : 0 < c') (hc''0 : 0 < c'') (_hE1 : 1 ≤ E) (_hB1 : 1 ≤ B)
    (hfam : ∀ n : ℕ, 2 ≤ n →
      ∃ M_C : MixedLayeredCircuit,
        M_C.varCount = n ∧ M_C.IsBottomAlternating ∧ M_C.layers.length ≤ D_dep ∧
        M_C.bottomFanIn ≤ B * (Nat.log 2 n + 1) ∧ MixedLayeredCircuit.wiresAfter (2 * n) M_C.layers ≤ (n + 2) ^ E ∧
        let T := (n : ℝ) ^ (1 - α) / (1 + Real.log (n : ℝ)) ^ β
        HasSmoothThresholdDegGe (fun z : Fin n → Bool => M_C.eval (List.ofFn z))
          (Real.exp (-c' * T)) (Nat.floor (c'' * T))) :
    ∃ (c_out : ℝ) (E_out : ℕ), 0 < c_out ∧ 1 ≤ E_out ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧ (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ D_dep ∧ C.gates.length ≤ (2 * N + 2) ^ E_out ∧
          let F_N : (Fin N → Bool) → (Fin N → Bool) → Bool := fun a b => C.eval (List.ofFn a ++ List.ofFn b)
          let T_N := (N : ℝ) ^ (1 - α) / (1 + Real.log (N : ℝ)) ^ β
          (∀ r : ℕ, HasSignRankLe (fun a b => sgn (F_N a b)) r → Real.exp (c_out * T_N) ≤ (r : ℝ)) ∧
          (∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
            PrivComputesPP P F_N → c_out * T_N ≤ (P.cost : ℝ)) := by
  classical
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ, t = max 2 (Nat.ceil (Real.exp (4 * c' / c'' + 2))) := ⟨_, rfl⟩
  have ht2 : 2 ≤ t := ht_def ▸ le_max_left _ _; have ht_pos : 0 < t := (by omega)
  have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hlog_t : 4 * c' / c'' + 2 ≤ Real.log (t : ℝ) := by
    have hexp_le : Real.exp (4 * c' / c'' + 2) ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (ht_def ▸ le_max_right 2 _))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog_t_nn : 0 ≤ Real.log (t : ℝ) := by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hc'0) hc''0]
  have hgap : c'' / 2 ≤ (c'' / 4) * Real.log (t : ℝ) - c' := by
    have hmul := mul_le_mul_of_nonneg_left hlog_t (show (0 : ℝ) ≤ c'' / 4 by positivity)
    have hsimp : (c'' / 4) * (4 * c' / c'' + 2) = c' + c'' / 2 := (by field_simp [hc''0.ne']; ring); linarith
  obtain ⟨κ_T, hκ_def⟩ : ∃ κ_T : ℝ, κ_T = ((4 * (t : ℝ)) ^ (1 - α))⁻¹ := ⟨_, rfl⟩
  have hκ_pos : 0 < κ_T := by rw [hκ_def]; positivity
  obtain ⟨B_b, hBb_def⟩ : ∃ B_b : ℕ, B_b = Nat.ceil β + 1 := ⟨_, rfl⟩
  obtain ⟨X₀, _, hX₀⟩ := exists_rpow_ge_mul_log_pow_aux
    (ε := 1 - α) (C := (2 / c'') / κ_T) (by linarith) (by positivity) B_b
  obtain ⟨N₀, hN0_def⟩ : ∃ N₀ : ℕ, N₀ = max (4 * t) X₀ := ⟨_, rfl⟩
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by rw [hN0_def]; omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c_out, hc_def⟩ : ∃ c_out : ℝ, c_out = min ((c'' / 2) * κ_T) (Real.log 2 / (N₀ : ℝ) ^ (1 - α)) := ⟨_, rfl⟩
  have hcout_pos : 0 < c_out := by rw [hc_def]; exact lt_min (by positivity) (by positivity)
  obtain ⟨E_out, hEo_def⟩ : ∃ E_out : ℕ, E_out = E + (2 * t) * B + 2 := ⟨_, rfl⟩
  refine ⟨c_out, E_out, hcout_pos, by rw [hEo_def]; omega, fun N hN2 => ?_⟩
  have hupp_of_sr : ∀ (F : (Fin N → Bool) → (Fin N → Bool) → Bool) (T_N : ℝ),
      (∀ r : ℕ, HasSignRankLe (fun a b => sgn (F a b)) r → Real.exp (c_out * T_N) ≤ (r : ℝ)) →
      ∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
        PrivComputesPP P F → c_out * T_N ≤ (P.cost : ℝ) := fun F T_N hsr P hP => by
    have h1 := hsr (2 ^ P.cost) (paturi_simon_signRank_le_two_pow_pp F P hP)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : ((2 ^ P.cost : ℕ) : ℝ) ≤ Real.exp (P.cost : ℝ) := by
      calc ((2 ^ P.cost : ℕ) : ℝ) = (2 : ℝ) ^ P.cost := by push_cast; rfl
        _ ≤ (Real.exp 1) ^ P.cost := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((P.cost : ℝ) * 1) := (Real.exp_nat_mul 1 P.cost).symm
        _ = Real.exp (P.cost : ℝ) := by rw [mul_one]
    exact Real.exp_le_exp.mp (h1.trans hpow)
  by_cases hNbig : N₀ ≤ N
  · have hN_4t : 4 * t ≤ N := (hN0_def ▸ le_max_left (4 * t) X₀).trans hNbig
    have hN_X0 : (X₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((hN0_def ▸ le_max_right (4 * t) X₀).trans hNbig)
    obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = N / (2 * t) := ⟨_, rfl⟩
    have hn2 : 2 ≤ n := by rw [hn_def]; exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr (by omega)
    have h2tn : (2 * t) * n ≤ N := hn_def ▸ Nat.mul_div_le N (2 * t)
    have hn_le_N : n ≤ N := hn_def ▸ Nat.div_le_self N (2 * t)
    obtain ⟨M_C, hMC_var, hMC_alt, hMC_dep, hMC_bf, hMC_wa, hMC_sm⟩ := hfam n hn2
    obtain ⟨hvar_c, hwf, hnomod, hdep_c, hsz_c, hev_pm⟩ :=
      composeOrAnd2_pmEmbed_spec hN2 ht_pos h2tn hn_le_N M_C hMC_var hMC_alt hMC_dep hMC_bf hMC_wa
    refine ⟨(composeOrAnd2 N (2 * t) M_C).toAC0Circuit, hvar_c, hwf, hnomod, hdep_c, hEo_def ▸ hsz_c, ?_⟩
    intro F_N T_N
    have hsr_main : ∀ r : ℕ, HasSignRankLe (fun a b => sgn (F_N a b)) r →
        Real.exp (c_out * T_N) ≤ (r : ℝ) := fun r hsr => by
      obtain ⟨T_n, hTn_def⟩ : ∃ T_n : ℝ, T_n = (n : ℝ) ^ (1 - α) / (1 + Real.log (n : ℝ)) ^ β := ⟨_, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hn_ge_frac : (N : ℝ) / (4 * (t : ℝ)) ≤ (n : ℝ) := by
        have hN_lt : N < 4 * t * n := by
          have h1 := Nat.div_add_mod N (2 * t); have h2 := Nat.mod_lt N (by omega : 0 < 2 * t)
          rw [← hn_def] at h1; nlinarith
        rw [div_le_iff₀ (by positivity)]; have : (N : ℝ) ≤ ((4 * t * n : ℕ) : ℝ) := Nat.cast_le.mpr hN_lt.le
        push_cast at this; linarith
      have hLn_le : 1 + Real.log (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
        linarith [Real.log_le_log hn_pos (Nat.cast_le.mpr hn_le_N)]
      have hLn_pos : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n))]
      have hLN_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN_ge1]
      have hTn_ge : κ_T * T_N ≤ T_n := by
        have hnum : ((N : ℝ) / (4 * (t : ℝ))) ^ (1 - α) ≤ (n : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow (by positivity) hn_ge_frac (by linarith)
        have hden : (1 + Real.log (n : ℝ)) ^ β ≤ (1 + Real.log (N : ℝ)) ^ β := Real.rpow_le_rpow hLn_pos.le hLn_le hβ0
        rw [hTn_def]
        calc κ_T * T_N = ((N : ℝ) ^ (1 - α) / (4 * (t : ℝ)) ^ (1 - α)) / (1 + Real.log (N : ℝ)) ^ β := by
              dsimp only [T_N]; rw [hκ_def]; ring
          _ = ((N : ℝ) / (4 * (t : ℝ))) ^ (1 - α) / (1 + Real.log (N : ℝ)) ^ β := by
              rw [Real.div_rpow hN_pos.le (by positivity)]
          _ ≤ (n : ℝ) ^ (1 - α) / (1 + Real.log (n : ℝ)) ^ β :=
              div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hLn_pos β) hden
      have hcTn_ge2 : 2 ≤ c'' * T_n := by
        have h1 := hX₀ (N : ℝ) hN_X0
        have hLN_Bb : (1 + Real.log (N : ℝ)) ^ β ≤ (1 + Real.log (N : ℝ)) ^ B_b := by
          rw [← Real.rpow_natCast, hBb_def]
          exact Real.rpow_le_rpow_of_exponent_le hLN_ge1 ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
        have h2 : ((2 / c'') / κ_T) * (1 + Real.log (N : ℝ)) ^ β ≤ (N : ℝ) ^ (1 - α) :=
          (mul_le_mul_of_nonneg_left hLN_Bb (by positivity)).trans h1
        have h3 : 2 / c'' ≤ κ_T * T_N := by
          dsimp only [T_N]; rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) β)]
          have hmul := mul_le_mul_of_nonneg_left h2 hκ_pos.le
          have hsimp : κ_T * (2 / c'' / κ_T * (1 + Real.log (N : ℝ)) ^ β) =
              2 / c'' * (1 + Real.log (N : ℝ)) ^ β := by field_simp [hκ_pos.ne']
          linarith
        have h4 : 2 / c'' ≤ T_n := h3.trans hTn_ge; have hmul := mul_le_mul_of_nonneg_left h4 hc''0.le
        have hsimp : c'' * (2 / c'') = 2 := (by field_simp [hc''0.ne']); linarith
      obtain ⟨D, hD_def⟩ : ∃ D : ℕ, D = Nat.floor (c'' * T_n) := ⟨_, rfl⟩
      have hD_half : (c'' / 2) * T_n ≤ (D : ℝ) := by have := hD_def ▸ Nat.lt_floor_add_one (c'' * T_n); linarith
      have hD1 : 1 ≤ D := by exact_mod_cast (show (1 : ℝ) ≤ (D : ℝ) by linarith)
      have hMC_sm' : HasSmoothThresholdDegGe (fun z : Fin n → Bool => M_C.eval (List.ofFn z))
          (Real.exp (-c' * T_n)) D := by
        simpa only [← hTn_def, ← hD_def] using hMC_sm
      obtain ⟨ψ, hdual, hsmooth_ψ⟩ := hasSmoothThresholdDegGe_to_thresholdDual hD1 hMC_sm'
      have hsr_pm : HasSignRankLe
          (fun (x : PMRow n t) (vw : PMCol n t) => sgn (M_C.eval (List.ofFn (pmExtract x vw)))) r := by
        have hc := hasSignRankLe_comap (pmEmbedA (n := n) (N := N) ht_pos) (pmEmbedB (n := n) (N := N) ht_pos) hsr
        simpa only [F_N, hev_pm] using hc
      have hpm_lb := ((sherstov_patternMatrix_smooth_signRank_and_pp_lb ht_pos
        (fun z => M_C.eval (List.ofFn z)) ψ hdual
        ∅ (Real.exp (-c' * T_n)) 0 (Real.exp_pos _) le_rfl (by simp)
        (fun z _ => hsmooth_ψ z)).1 r hsr_pm).2 rfl
      rw [Nat.sub_add_cancel hD1] at hpm_lb
      have hsqrt_t : Real.sqrt ((t : ℝ) ^ D) = Real.exp (((D : ℝ) / 2) * Real.log (t : ℝ)) := by
        have hsq : (Real.exp (((D : ℝ) / 2) * Real.log (t : ℝ))) ^ 2 = (t : ℝ) ^ D := by
          calc (Real.exp (((D : ℝ) / 2) * Real.log (t : ℝ))) ^ 2
              = Real.exp (((2 : ℕ) : ℝ) * (((D : ℝ) / 2) * Real.log (t : ℝ))) := (Real.exp_nat_mul _ 2).symm
            _ = Real.exp ((D : ℝ) * Real.log (t : ℝ)) := by congr 1; push_cast; ring
            _ = (Real.exp (Real.log (t : ℝ))) ^ D := Real.exp_nat_mul (Real.log (t : ℝ)) D
            _ = (t : ℝ) ^ D := by rw [Real.exp_log htR_pos]
        rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
      rw [hsqrt_t, ← Real.exp_add] at hpm_lb; have hTN_nn : 0 ≤ T_N := (by dsimp only [T_N]; positivity)
      have hTn_nn : 0 ≤ T_n := (mul_nonneg hκ_pos.le hTN_nn).trans hTn_ge
      have hexp_le : c_out * T_N ≤ -c' * T_n + ((D : ℝ) / 2) * Real.log (t : ℝ) := by
        have h1 : c_out * T_N ≤ ((c'' / 2) * κ_T) * T_N := mul_le_mul_of_nonneg_right (hc_def ▸ min_le_left _ _) hTN_nn
        have h2 : ((c'' / 2) * κ_T) * T_N ≤ (c'' / 2) * T_n := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTn_ge (by positivity)
        have h3 : (c'' / 2) * T_n ≤ ((c'' / 4) * Real.log (t : ℝ) - c') * T_n := mul_le_mul_of_nonneg_right hgap hTn_nn
        have h4 : ((c'' / 4) * T_n) * Real.log (t : ℝ) ≤ ((D : ℝ) / 2) * Real.log (t : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_t_nn
        linarith
      exact (Real.exp_le_exp.mpr hexp_le).trans hpm_lb
    exact ⟨hsr_main, hupp_of_sr F_N T_N hsr_main⟩
  · obtain ⟨hval, hvar, hdep, hwa, _, hsr2⟩ :=
      and2MixedCircuit_spec_and_signRank (N := N) (by omega)
    obtain ⟨hac0_var, hwf, hnomod, hac0_dep, hac0_sz, _⟩ := (and2MixedCircuit N).toAC0Circuit_spec hval
    have hsz : (and2MixedCircuit N).toAC0Circuit.gates.length ≤ (2 * N + 2) ^ E_out := by
      rw [hac0_sz, hvar, show 2 * (2 * N) = 4 * N by ring, hwa]
      have h1 : 4 * N + 1 ≤ (2 * N + 2) ^ 2 := by nlinarith
      exact h1.trans (Nat.pow_le_pow_right (by omega) (by rw [hEo_def]; omega))
    refine ⟨(and2MixedCircuit N).toAC0Circuit, hac0_var.trans hvar, hwf, hnomod,
      hac0_dep.trans (hdep ▸ hD_dep), hsz, ?_⟩
    intro F_N T_N
    have hsr_small : ∀ r : ℕ, HasSignRankLe (fun a b => sgn (F_N a b)) r →
        Real.exp (c_out * T_N) ≤ (r : ℝ) := fun r hsr => by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (hsr2 r hsr)
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hLN_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN_ge1]
      have hTN_ub : T_N ≤ (N₀ : ℝ) ^ (1 - α) :=
        (div_le_self (by positivity) (Real.one_le_rpow hLN_ge1 hβ0)).trans
          (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr (by omega)) (by linarith))
      have hpos : 0 < (N₀ : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN0_pos _
      have hcT_le : c_out * T_N ≤ Real.log 2 := by
        calc c_out * T_N ≤ (Real.log 2 / (N₀ : ℝ) ^ (1 - α)) * (N₀ : ℝ) ^ (1 - α) :=
              mul_le_mul (hc_def ▸ min_le_right _ _) hTN_ub (by dsimp only [T_N]; positivity) (by positivity)
          _ = Real.log 2 := div_mul_cancel₀ _ hpos.ne'
      calc Real.exp (c_out * T_N) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hcT_le
        _ = 2 := Real.exp_log (by norm_num)
        _ ≤ (r : ℝ) := hr2
    exact ⟨hsr_small, hupp_of_sr F_N T_N hsr_small⟩
/-- **Theorem 5.24 of Sherstov–Wu (Near-Linear Sign-Rank & `UPP` of Depth-`3k` `AC⁰`):**
For every fixed integer `k ≥ 1`, there exist constants `c_k > 0` and `E_k ≥ 1` such that for every
`N ≥ 2`, there is an explicit `mod3`-free depth-`≤ 3 * k` `AC0Circuit` `C` on `2 * N` variables of
polynomial size `C.gates.length ≤ (2 * N + 2) ^ E_k` whose two-party function
`F_N (a, b) = C.eval (List.ofFn a ++ List.ofFn b)` has sign-rank
`≥ exp(c_k · N^{1 - 1/(k+1)} / (1 + log N)^{k(k-1)/(2(k+1))})` and `UPP` (`PP^{cc}`) communication
complexity `≥ c_k · N^{1 - 1/(k+1)} / (1 + log N)^{k(k-1)/(2(k+1))}`. -/
theorem sw19_theorem_5_24_depth_3k_signRank_upp (k : ℕ) (hk : 1 ≤ k) :
    ∃ (c_k : ℝ) (E_k : ℕ), 0 < c_k ∧ 1 ≤ E_k ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧ (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ 3 * k ∧ C.gates.length ≤ (2 * N + 2) ^ E_k ∧
          let F_N : (Fin N → Bool) → (Fin N → Bool) → Bool := fun a b => C.eval (List.ofFn a ++ List.ofFn b)
          let T_N := (N : ℝ) ^ (1 - sw19SmoothAlpha3k k) / (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k k)
          (∀ r : ℕ, HasSignRankLe (fun a b => sgn (F_N a b)) r → Real.exp (c_k * T_N) ≤ (r : ℝ)) ∧
          (∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
            PrivComputesPP P F_N → c_k * T_N ≤ (P.cost : ℝ)) := by
  obtain ⟨c', c'', E, B, hc'0, hc''0, hE1, hB1, h522⟩ := sw19_theorem_5_22_depth_3k_smooth_threshold_deg k
  have hα0 : 0 < sw19SmoothAlpha3k k := by dsimp only [sw19SmoothAlpha3k]; positivity
  have hα_lt1 : sw19SmoothAlpha3k k < 1 := by
    dsimp only [sw19SmoothAlpha3k]; rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 1 < k + 1)
  have hβ0 : 0 ≤ sw19SmoothBeta3k k := by dsimp only [sw19SmoothBeta3k]; positivity
  exact sw19_lift_smooth_family_to_signRank_upp (by omega : 1 ≤ 3 * k)
    hα0 hα_lt1 hβ0 hc'0 hc''0 hE1 hB1
    (fun n hn => by
      obtain ⟨C, M_C, hC_eq, hvar, _, _, _, _, hval, halt, hdep, hbf, hwa, hsm⟩ := h522 n hn
      obtain ⟨hac0_var, _, _, _, _, hac0_ev⟩ := M_C.toAC0Circuit_spec hval
      have hMC_var : M_C.varCount = n := hac0_var.symm.trans (hC_eq ▸ hvar)
      have hfun : (fun z : Fin n → Bool => M_C.eval (List.ofFn z)) =
          (fun z : Fin n → Bool => C.eval (List.ofFn z)) :=
        funext fun z => (hC_eq ▸ hac0_ev (List.ofFn z)).symm
      exact ⟨M_C, hMC_var, halt hk, hdep, hbf, hwa, hfun ▸ hsm⟩)
/-- **Theorem 5.25 of Sherstov–Wu (Near-Linear Sign-Rank & `UPP` of Depth-`(3k + 1)` `AC⁰`):**
For every fixed integer `k ≥ 1`, there exist constants `c_k > 0` and `E_k ≥ 1` such that for every
`N ≥ 2`, there is an explicit `mod3`-free depth-`≤ 3 * k + 1` `AC0Circuit` `C` on `2 * N` variables
of polynomial size `C.gates.length ≤ (2 * N + 2) ^ E_k` whose two-party function
`F_N (a, b) = C.eval (List.ofFn a ++ List.ofFn b)` has sign-rank
`≥ exp(c_k · N^{1 - 2/(2k+3)} / (1 + log N)^{k^2/(2k+3)})` and `UPP` (`PP^{cc}`) communication
complexity `≥ c_k · N^{1 - 2/(2k+3)} / (1 + log N)^{k^2/(2k+3)}`. -/
theorem sw19_theorem_5_25_depth_3k_plus_1_signRank_upp (k : ℕ) (hk : 1 ≤ k) :
    ∃ (c_k : ℝ) (E_k : ℕ), 0 < c_k ∧ 1 ≤ E_k ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧ (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ 3 * k + 1 ∧ C.gates.length ≤ (2 * N + 2) ^ E_k ∧
          let F_N : (Fin N → Bool) → (Fin N → Bool) → Bool := fun a b => C.eval (List.ofFn a ++ List.ofFn b)
          let T_N := (N : ℝ) ^ (1 - sw19SmoothAlpha3k1 k) / (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k1 k)
          (∀ r : ℕ, HasSignRankLe (fun a b => sgn (F_N a b)) r → Real.exp (c_k * T_N) ≤ (r : ℝ)) ∧
          (∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
            PrivComputesPP P F_N → c_k * T_N ≤ (P.cost : ℝ)) := by
  obtain ⟨c', c'', E, B, hc'0, hc''0, hE1, hB1, h523⟩ := sw19_theorem_5_23_depth_3k_plus_1_smooth_threshold_deg k hk
  have hα0 : 0 < sw19SmoothAlpha3k1 k := by dsimp only [sw19SmoothAlpha3k1]; positivity
  have hα_lt1 : sw19SmoothAlpha3k1 k < 1 := by
    dsimp only [sw19SmoothAlpha3k1]; rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 2 < 2 * k + 3)
  have hβ0 : 0 ≤ sw19SmoothBeta3k1 k := by dsimp only [sw19SmoothBeta3k1]; positivity
  exact sw19_lift_smooth_family_to_signRank_upp (by omega : 1 ≤ 3 * k + 1)
    hα0 hα_lt1 hβ0 hc'0 hc''0 hE1 hB1
    (fun n hn => by
      obtain ⟨C, M_C, hC_eq, hvar, _, _, _, _, halt, hdep, hbf, hwa, hsm⟩ := h523 n hn
      obtain ⟨hac0_var, _, _, _, _, hac0_ev⟩ := M_C.toAC0Circuit_spec halt.1
      have hMC_var : M_C.varCount = n := hac0_var.symm.trans (hC_eq ▸ hvar)
      have hfun : (fun z : Fin n → Bool => M_C.eval (List.ofFn z)) =
          (fun z : Fin n → Bool => C.eval (List.ofFn z)) :=
        funext fun z => (hC_eq ▸ hac0_ev (List.ofFn z)).symm
      exact ⟨M_C, hMC_var, halt, hdep, hbf, hwa, hfun ▸ hsm⟩)
/-- **Theorem 1.2 of Sherstov–Wu (Near-Linear `exp(Ω(N^{1 - 1/(k+1)} / polylog N))` `AC⁰` Sign-Rank):**
Every depth `3k` (`k ≥ 1`) admits explicit polynomial-size `mod3`-free `AC⁰` circuits on `2 * N`
inputs (`N ≥ 2`) whose `2^N × 2^N` sign matrix has sign-rank at least
`exp(c_k · N^{1 - 1/(k+1)} / (1 + log N)^{k(k-1)/(2(k+1))})`, breaking the classical `exp(Ω(√N))`
barrier for all `k ≥ 2` and approaching `exp(N^{1 - o(1)})` as `k → ∞`. -/
theorem sw19_theorem_1_2_ac0_signRank (k : ℕ) (hk : 1 ≤ k) :
    ∃ (c_k : ℝ) (E_k : ℕ), 0 < c_k ∧ 1 ≤ E_k ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧ (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ 3 * k ∧ C.gates.length ≤ (2 * N + 2) ^ E_k ∧ ∀ r : ℕ,
            HasSignRankLe (fun a b : Fin N → Bool => sgn (C.eval (List.ofFn a ++ List.ofFn b))) r →
            Real.exp (c_k * ((N : ℝ) ^ (1 - sw19SmoothAlpha3k k) /
              (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k k))) ≤ (r : ℝ) := by
  obtain ⟨c_k, E_k, hc, hE, h524⟩ := sw19_theorem_5_24_depth_3k_signRank_upp k hk
  refine ⟨c_k, E_k, hc, hE, fun N hN => ?_⟩
  obtain ⟨C, hvar, hwf, hnomod, hdep, hsz, hsr, _⟩ := h524 N hN; exact ⟨C, hvar, hwf, hnomod, hdep, hsz, hsr⟩
/-- **Theorem 1.3 of Sherstov–Wu (Depth-`(3k + 1)` `AC⁰` Sign-Rank Breaking `exp(√N)` at Depth 4):**
Every depth `3k + 1` (`k ≥ 1`) admits explicit polynomial-size `mod3`-free `AC⁰` circuits on `2 * N`
inputs (`N ≥ 2`) whose `2^N × 2^N` sign matrix has sign-rank at least
`exp(c_k · N^{1 - 2/(2k+3)} / (1 + log N)^{k^2/(2k+3)})` (in particular `exp(Ω(N^{3/5} / log^{1/5} N))`
already at depth `4`). -/
theorem sw19_theorem_1_3_ac0_signRank (k : ℕ) (hk : 1 ≤ k) :
    ∃ (c_k : ℝ) (E_k : ℕ), 0 < c_k ∧ 1 ≤ E_k ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧ (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ 3 * k + 1 ∧ C.gates.length ≤ (2 * N + 2) ^ E_k ∧ ∀ r : ℕ,
            HasSignRankLe (fun a b : Fin N → Bool => sgn (C.eval (List.ofFn a ++ List.ofFn b))) r →
            Real.exp (c_k * ((N : ℝ) ^ (1 - sw19SmoothAlpha3k1 k) /
              (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k1 k))) ≤ (r : ℝ) := by
  obtain ⟨c_k, E_k, hc, hE, h525⟩ := sw19_theorem_5_25_depth_3k_plus_1_signRank_upp k hk
  refine ⟨c_k, E_k, hc, hE, fun N hN => ?_⟩
  obtain ⟨C, hvar, hwf, hnomod, hdep, hsz, hsr, _⟩ := h525 N hN; exact ⟨C, hvar, hwf, hnomod, hdep, hsz, hsr⟩
/-- **Theorem 1.5 of Sherstov–Wu (Near-Linear `UPP` / `PP^{cc}` Lower Bounds for `AC⁰`):**
For every fixed `k ≥ 1`, explicit polynomial-size `mod3`-free `AC⁰` circuits on `2 * N` inputs
(`N ≥ 2`) achieve unbounded-error (`PrivComputesPP`) communication complexity
`Ω(N^{1 - 1/(k+1)} / (1 + log N)^{k(k-1)/(2(k+1))})` at depth `≤ 3 * k` and
`Ω(N^{1 - 2/(2k+3)} / (1 + log N)^{k^2/(2k+3)})` at depth `≤ 3 * k + 1`. -/
theorem sw19_theorem_1_5_ac0_upp (k : ℕ) (hk : 1 ≤ k) :
    (∃ (c_k : ℝ) (E_k : ℕ), 0 < c_k ∧ 1 ≤ E_k ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧ (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ 3 * k ∧ C.gates.length ≤ (2 * N + 2) ^ E_k ∧
          ∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
            PrivComputesPP P (fun a b => C.eval (List.ofFn a ++ List.ofFn b)) →
            c_k * ((N : ℝ) ^ (1 - sw19SmoothAlpha3k k) /
              (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k k)) ≤ (P.cost : ℝ)) ∧
    (∃ (c_k : ℝ) (E_k : ℕ), 0 < c_k ∧ 1 ≤ E_k ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧ (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ 3 * k + 1 ∧ C.gates.length ≤ (2 * N + 2) ^ E_k ∧
          ∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
            PrivComputesPP P (fun a b => C.eval (List.ofFn a ++ List.ofFn b)) →
            c_k * ((N : ℝ) ^ (1 - sw19SmoothAlpha3k1 k) /
              (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k1 k)) ≤ (P.cost : ℝ)) := by
  constructor
  · obtain ⟨c_k, E_k, hc, hE, h524⟩ := sw19_theorem_5_24_depth_3k_signRank_upp k hk
    refine ⟨c_k, E_k, hc, hE, fun N hN => ?_⟩
    obtain ⟨C, hvar, hwf, hnomod, hdep, hsz, _, hupp⟩ := h524 N hN; exact ⟨C, hvar, hwf, hnomod, hdep, hsz, hupp⟩
  · obtain ⟨c_k, E_k, hc, hE, h525⟩ := sw19_theorem_5_25_depth_3k_plus_1_signRank_upp k hk
    refine ⟨c_k, E_k, hc, hE, fun N hN => ?_⟩
    obtain ⟨C, hvar, hwf, hnomod, hdep, hsz, _, hupp⟩ := h525 N hN; exact ⟨C, hvar, hwf, hnomod, hdep, hsz, hupp⟩

end PNP.SW19AC0SignRankAmplificationCore
