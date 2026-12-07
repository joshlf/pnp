/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Valiant76BenesSwitchNetworkCore
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fan-Out Reduction and Valiant's `O(n log n)` Edge-Universal Graph (`EUG`)

This module formalizes the graph-theoretic core of Leslie G. Valiant's STOC '76 universal
circuit construction (*Universal circuits (Preliminary Report)*, STOC '76, pp. 196–203, 1976,
`doi:10.1145/800113.803649`; cf. I. Wegener, *The Complexity of Boolean Functions*, Ch. 6.2,
1987):

1. **Topologically Ordered Fan-In/Fan-Out-Bounded DAGs (`DAG11`, `DAG22`) & König Splitting:**
   - Concrete topologically ordered DAGs on `Fin n` with in-degree `≤ 1`, out-degree `≤ 1`
     (`DAG11 n`) and with in-degree `≤ 2`, out-degree `≤ 2` (`DAG22 n`).
   - **König Decomposition (`dag22_split_dag11`):** Every `G : DAG22 n` decomposes via
     `konigColor2` into two edge-disjoint graphs `G₀, G₁ : DAG11 n`.
2. **Pole-Splitting / Fan-Out Reduction Lemma (`reduceFanout`):**
   - Any fan-in-2 Boolean circuit `C : BoolCircuit n` of size `s` transforms computably into
     an equivalent fan-in-2, fan-out-2 circuit `reduceFanout C` via greedy unary copy chains
     (`.id` buffer gates) with:
     * Exact semantic preservation (`reduceFanout_eval`: `∀ x, (reduceFanout C).eval x = C.eval x`),
     * Linear size bound (`reduceFanout_size_le`: `(reduceFanout C).size ≤ 3 * C.size`),
     * Out-degree bound (`reduceFanout_outDeg_le_two`: every wire has `wireOutDeg ≤ 2`),
     * Direct extraction into a concrete `DAG22 N` for any `N ≥ n + (reduceFanout C).size`
       (`circuitToDAG22`).
3. **Valiant's Recursive 2-Way Edge-Universal Graph (`U1 k` and `valiantEUG k` / `U2 k`):**
   - `U1 k` is an acyclic graph on `2^k` poles (`in-deg ≤ 1`, `out-deg ≤ 1`) plus `U1Int k`
     internal routing nodes (`in-deg ≤ 2`, `out-deg ≤ 2`), built recursively by pairing
     adjacent poles `(2j, 2j + 1)` into a 10-internal-node superpole gadget (`SPNode`)
     connecting to two copies of `U1 (k - 1)`.
   - `valiantEUG k` (`U2Vert k := Fin (2^k) ⊕ (Bool × U1Int k)`) merges the `2^k` poles of
     two disjoint copies of `U1 k`, achieving:
     * **Exact Closed-Form Size Bound (`card_u2Vert`, `valiantEUG_size_le`):**
       `|V(valiantEUG k)| = (10k - 9) * 2^k ≤ 10 * k * 2^k = O(n log n)` for all `k ≥ 1`.
     * **Strict Topological Ordering (`u2Rank_strict_edge`, `u2Rank_injective`):** every edge
       strictly increases an explicit injective rank `u2Rank : U2Vert k → Nat`.
     * **Bounded Degrees (`u2Parents`):** every vertex (pole or internal) has in-degree `≤ 2`
       by construction and out-degree `≤ 2`.
4. **Edge-Universality Embedding Theorem (`valiantEUG_embeds_every_dag22`):**
   - Recursively proves (`u1_embeds_dag11`) that every `G : DAG11 (2^k)` embeds into `U1 k`
     via directed paths using **only internal vertices** (`U1Int k`) whose interiors are
     pairwise **vertex-disjoint** (hence strictly edge-disjoint).
   - Combining König splitting (`dag22_split_dag11`) with two disjoint copies of `U1 k` proves
     that **every** `G : DAG22 (2^k)` embeds into `valiantEUG k` with pole-preserving vertex
     mapping, pairwise **internal-vertex-disjoint** (hence **edge-disjoint**) directed paths,
     and explicit copy-side routing tags (`side : Fin G.E → Bool`) matching the two incoming
     parent slots of each pole.
-/

set_option autoImplicit false

namespace PNP.Valiant76EdgeUniversalGraphCore

open PNP.Valiant76BenesSwitchNetworkCore

/-! ## Section 1: Topologically Ordered `DAG11` / `DAG22` and König Decomposition -/

/-- A topologically ordered DAG on `Fin n` with `in-deg ≤ 1` and `out-deg ≤ 1`. -/
structure DAG11 (n : Nat) where
  -- Unique outgoing neighbor of vertex `u`, if any.
  next : Fin n → Option (Fin n)
  -- Every directed edge goes strictly forward in `Fin n`.
  lt : ∀ u v : Fin n, next u = some v → u.val < v.val
  -- Every vertex has in-degree at most 1.
  inj : ∀ u₁ u₂ v : Fin n, next u₁ = some v → next u₂ = some v → u₁ = u₂

/-- Unique incoming neighbor of vertex `v` in a `DAG11 n`, if any (computable scan). -/
def DAG11.prev {n : Nat} (G : DAG11 n) (v : Fin n) : Option (Fin n) :=
  (List.finRange n).find? (fun u => decide (G.next u = some v))

/-- `G.prev v = some u` iff `G.next u = some v`. -/
theorem DAG11.prev_eq_some_iff {n : Nat} (G : DAG11 n) (u v : Fin n) :
    G.prev v = some u ↔ G.next u = some v := by
  constructor
  · intro h
    have hsat := List.find?_some h
    simpa [decide_eq_true_eq] using hsat
  · intro h
    cases hp : G.prev v with
    | none =>
      have hnone := List.find?_eq_none.mp hp u (List.mem_finRange u)
      simp [h] at hnone
    | some u' =>
      have hsat : G.next u' = some v := by
        simpa [decide_eq_true_eq] using List.find?_some hp
      exact congrArg some (G.inj u' u v hsat h)

/-- A topologically ordered DAG (multigraph) on `Fin n` with `in-deg ≤ 2` and `out-deg ≤ 2`. -/
structure DAG22 (n : Nat) where
  -- Number of directed edges.
  E : Nat
  -- Source vertex of edge `e`.
  src : Fin E → Fin n
  -- Target vertex of edge `e`.
  dst : Fin E → Fin n
  -- Strict topological ordering: every edge goes strictly forward.
  lt : ∀ e : Fin E, (src e).val < (dst e).val
  -- Every vertex has out-degree at most 2.
  degOut_le_two : ∀ u : Fin n, (Finset.univ.filter fun e : Fin E => src e = u).card ≤ 2
  -- Every vertex has in-degree at most 2.
  degIn_le_two : ∀ v : Fin n, (Finset.univ.filter fun e : Fin E => dst e = v).card ≤ 2

/-- Views a `DAG22 n` as a degree-`≤ 2` bipartite multigraph on `(Fin n, Fin n)`. -/
def DAG22.toBipartiteDeg2 {n : Nat} (G : DAG22 n) : BipartiteDeg2 (Fin n) (Fin n) G.E where
  src := G.src
  dst := G.dst
  degL_le_two := G.degOut_le_two
  degR_le_two := G.degIn_le_two

/-- Extracts the color-`c` subgraph of a `DAG22 n` under `konigColor2` as a `DAG11 n`. -/
def DAG22.colorSlice {n : Nat} (G : DAG22 n) (c : Bool) : DAG11 n where
  next u :=
    match (List.finRange G.E).find? (fun e => decide (konigColor2 G.toBipartiteDeg2 e = c ∧ G.src e = u)) with
    | none => none
    | some e => some (G.dst e)
  lt := by
    intro u v hv
    cases hf : (List.finRange G.E).find?
        (fun e => decide (konigColor2 G.toBipartiteDeg2 e = c ∧ G.src e = u)) with
    | none => rw [hf] at hv; cases hv
    | some e =>
      rw [hf] at hv
      have hv' : G.dst e = v := Option.some.inj hv
      have hsat := List.find?_some hf
      simp only [decide_eq_true_eq] at hsat
      rw [← hv', ← hsat.2]
      exact G.lt e
  inj := by
    intro u₁ u₂ v h1 h2
    have hkonig := konig_bipartite_deg2_coloring G.toBipartiteDeg2
    cases hf1 : (List.finRange G.E).find?
        (fun e => decide (konigColor2 G.toBipartiteDeg2 e = c ∧ G.src e = u₁)) with
    | none => rw [hf1] at h1; cases h1
    | some e₁ =>
      cases hf2 : (List.finRange G.E).find?
          (fun e => decide (konigColor2 G.toBipartiteDeg2 e = c ∧ G.src e = u₂)) with
      | none => rw [hf2] at h2; cases h2
      | some e₂ =>
        rw [hf1] at h1; rw [hf2] at h2
        have h1' : G.dst e₁ = v := Option.some.inj h1
        have h2' : G.dst e₂ = v := Option.some.inj h2
        have hs1 := List.find?_some hf1
        have hs2 := List.find?_some hf2
        simp only [decide_eq_true_eq] at hs1 hs2
        have heq : e₁ = e₂ := by
          by_contra hne
          exact hkonig.2 e₁ e₂ hne (h1'.trans h2'.symm) (hs1.1.trans hs2.1.symm)
        rw [← hs1.2, heq, hs2.2]

/-- **König `DAG22` Splitting Theorem (`dag22_split_dag11`):**
Every edge `e` of `G : DAG22 n` appears in `G.colorSlice (konigColor2 G.toBipartiteDeg2 e)`,
and every edge in `G.colorSlice c` comes from a unique `c`-colored edge of `G`. -/
theorem dag22_split_dag11 {n : Nat} (G : DAG22 n) :
    let col := konigColor2 G.toBipartiteDeg2
    (∀ e : Fin G.E, (G.colorSlice (col e)).next (G.src e) = some (G.dst e)) ∧
    (∀ (c : Bool) (u v : Fin n), (G.colorSlice c).next u = some v →
      ∃ e : Fin G.E, col e = c ∧ G.src e = u ∧ G.dst e = v) := by
  intro col
  have hkonig := konig_bipartite_deg2_coloring G.toBipartiteDeg2
  refine ⟨?_, ?_⟩
  · intro e
    dsimp only [DAG22.colorSlice]
    cases hf : (List.finRange G.E).find?
        (fun e' => decide (col e' = col e ∧ G.src e' = G.src e)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf e (List.mem_finRange e)
      simp at hnone
    | some e' =>
      have hsat := List.find?_some hf
      simp only [decide_eq_true_eq] at hsat
      have heq : e' = e := by
        by_contra hne
        exact hkonig.1 e' e hne hsat.2 hsat.1
      rw [heq]
  · intro c u v hv
    dsimp only [DAG22.colorSlice] at hv
    cases hf : (List.finRange G.E).find?
        (fun e => decide (col e = c ∧ G.src e = u)) with
    | none => rw [hf] at hv; cases hv
    | some e =>
      rw [hf] at hv
      have hv' : G.dst e = v := Option.some.inj hv
      have hsat := List.find?_some hf
      simp only [decide_eq_true_eq] at hsat
      exact ⟨e, hsat.1, hsat.2, hv'⟩

/-! ## Section 2: Pole-Splitting / Fan-Out Reduction Lemma (`size ≤ 3 * s`) -/

/-- Number of input slots of gate `g` that read wire index `u`. -/
def gateUses (g : GateSpec) (u : Nat) : Nat :=
  match g with
  | .const _ => 0
  | .id a => if a == u then 1 else 0
  | .not a => if a == u then 1 else 0
  | .bin _ l r => (if l == u then 1 else 0) + (if r == u then 1 else 0)

/-- Total fan-out (number of consumer input slots) of wire `u` across gate list `gs`. -/
def wireOutDeg (gs : List GateSpec) (u : Nat) : Nat :=
  (gs.map (fun g => gateUses g u)).sum

/-- Appending a single gate `g` increases `wireOutDeg` of wire `u` by `gateUses g u`. -/
theorem wireOutDeg_append_singleton (gs : List GateSpec) (g : GateSpec) (u : Nat) :
    wireOutDeg (gs ++ [g]) u = wireOutDeg gs u + gateUses g u := by
  simp [wireOutDeg, List.map_append, List.sum_append]

/-- In a well-formed gate list `gs` on `n` inputs, any wire `u ≥ n + gs.length` has out-degree `0`. -/
theorem wireOutDeg_eq_zero_of_ge {n : Nat} {gs : List GateSpec} (hwf : CircuitWF n gs)
    {u : Nat} (hu : n + gs.length ≤ u) :
    wireOutDeg gs u = 0 := by
  have hall : ∀ g ∈ gs, gateUses g u = 0 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hgj := hwf j hj
    cases hspec : gs[j] with
    | const _ => simp [gateUses]
    | id a =>
      rw [hspec] at hgj
      simp only [GateWF] at hgj
      have hne : a ≠ u := by omega
      simp [gateUses, hne]
    | not a =>
      rw [hspec] at hgj
      simp only [GateWF] at hgj
      have hne : a ≠ u := by omega
      simp [gateUses, hne]
    | bin _ l r =>
      rw [hspec] at hgj
      simp only [GateWF] at hgj
      have hne1 : l ≠ u := by omega
      have hne2 : r ≠ u := by omega
      simp [gateUses, hne1, hne2]
  unfold wireOutDeg
  have hzero : gs.map (fun g => gateUses g u) = List.replicate gs.length 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hi : i < gs.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_replicate]
      exact hall gs[i] (List.getElem_mem hi)
  rw [hzero]
  simp

/-- Allocates a fresh fan-out-safe wire representing original wire `u`, appending at most one
`.id` buffer gate if the current tap `tap u` already has an outgoing edge or is `reserved`. -/
def allocTapWire (n : Nat) (gs : List GateSpec) (tap : Nat → Nat) (reserved : Option Nat) (u : Nat) :
    List GateSpec × (Nat → Nat) × Nat :=
  let t := tap u
  if wireOutDeg gs t == 0 && reserved != some t then
    (gs, tap, t)
  else
    let c := n + gs.length
    let gs' := gs ++ [.id t]
    let tap' : Nat → Nat := fun w => if w == u then c else tap w
    (gs', tap', c)

/-- State invariant maintained while transforming a circuit gate-by-gate into fan-out-`≤ 2` form. -/
private structure TapInv (n : Nat) (origGs : List GateSpec) (cur : Nat)
    (gs : List GateSpec) (tap : Nat → Nat) : Prop where
  wf : CircuitWF n gs
  outDeg_le_two : ∀ w : Nat, wireOutDeg gs w ≤ 2
  tap_lt : ∀ u < n + cur, tap u < n + gs.length
  tap_inj : ∀ u₁ < n + cur, ∀ u₂ < n + cur, tap u₁ = tap u₂ → u₁ = u₂
  tap_deg_le_one : ∀ u < n + cur, wireOutDeg gs (tap u) ≤ 1
  tap_eval : ∀ (x : Fin n → Bool) (u : Nat), u < n + cur →
    evalWire n gs x (tap u) = evalWire n origGs x u

private theorem allocTapWire_spec {n : Nat} {origGs gs : List GateSpec} {cur u : Nat}
    {tap : Nat → Nat} {reserved : Option Nat}
    (hinv : TapInv n origGs cur gs tap) (hu : u < n + cur)
    (hres : ∀ r, reserved = some r → r < n + gs.length ∧ wireOutDeg gs r = 0) :
    let (gs', tap', w) := allocTapWire n gs tap reserved u
    TapInv n origGs cur gs' tap' ∧
    gs'.length ≤ gs.length + 1 ∧
    w < n + gs'.length ∧
    w = tap' u ∧
    wireOutDeg gs' w = 0 ∧
    reserved ≠ some w ∧
    (∀ r, reserved = some r →
      (r ≠ w) ∧
      (wireOutDeg gs' r ≤ 1) ∧
      (wireOutDeg gs' r = 1 → ∀ v < n + cur, tap' v ≠ r)) ∧
    (∀ (x : Fin n → Bool), evalWire n gs' x w = evalWire n origGs x u) := by
  dsimp only [allocTapWire]
  by_cases hcond : (wireOutDeg gs (tap u) == 0 && reserved != some (tap u)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    refine ⟨hinv, by omega, hinv.tap_lt u hu, trivial, hcond.1, hcond.2, ?_, ?_⟩
    · intro r hr
      have hne : r ≠ tap u := fun h => hcond.2 (by rw [hr, h])
      exact ⟨hne, by rw [(hres r hr).2]; omega, fun h1 => by rw [(hres r hr).2] at h1; omega⟩
    · intro x
      exact hinv.tap_eval x u hu
  · have hcf : (wireOutDeg gs (tap u) == 0 && reserved != some (tap u)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    let c := n + gs.length
    let gs' := gs ++ [.id (tap u)]
    let tap' : Nat → Nat := fun v => if v == u then c else tap v
    have ht_lt : tap u < c := hinv.tap_lt u hu
    have hwf' : CircuitWF n gs' := by
      apply circuitWF_append hinv.wf
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simpa [GateWF, c] using ht_lt
    have houtDeg' : ∀ w : Nat, wireOutDeg gs' w ≤ 2 := by
      intro w
      rw [wireOutDeg_append_singleton]
      by_cases hw : tap u = w
      · subst hw
        have h1 := hinv.tap_deg_le_one u hu
        simp [gateUses]
        omega
      · have h2 := hinv.outDeg_le_two w
        simp [gateUses, hw]
        exact h2
    have hc_deg : wireOutDeg gs' c = 0 := by
      rw [wireOutDeg_append_singleton]
      have h0 : wireOutDeg gs c = 0 := wireOutDeg_eq_zero_of_ge hinv.wf (Nat.le_refl c)
      have hne : tap u ≠ c := by omega
      simp [h0, gateUses, hne]
    have hinv' : TapInv n origGs cur gs' tap' :=
      { wf := hwf'
        outDeg_le_two := houtDeg'
        tap_lt := by
          intro v hv
          dsimp only [tap']
          by_cases hvu : v = u
          · simp [hvu, c, gs']
          · simp only [beq_iff_eq, hvu, ↓reduceIte]
            have := hinv.tap_lt v hv
            simp only [gs', List.length_append, List.length_cons, List.length_nil]
            omega
        tap_inj := by
          intro v₁ hv₁ v₂ hv₂ heq
          dsimp only [tap'] at heq
          by_cases h1 : v₁ = u <;> by_cases h2 : v₂ = u
          · exact h1.trans h2.symm
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv.tap_lt v₂ hv₂
            omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv.tap_lt v₁ hv₁
            omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            exact hinv.tap_inj v₁ hv₁ v₂ hv₂ heq
        tap_deg_le_one := by
          intro v hv
          dsimp only [tap']
          by_cases hvu : v = u
          · simp [hvu, hc_deg]
          · simp only [beq_iff_eq, hvu, ↓reduceIte]
            rw [wireOutDeg_append_singleton]
            have hne : tap u ≠ tap v := fun h => hvu (hinv.tap_inj u hu v hv h).symm
            simp only [gateUses, beq_iff_eq, hne, ↓reduceIte, Nat.add_zero]
            exact hinv.tap_deg_le_one v hv
        tap_eval := by
          intro x v hv
          dsimp only [tap']
          by_cases hvu : v = u
          · subst hvu
            simp only [beq_self_eq_true, ↓reduceIte]
            have hget : gs'[gs.length]? = some (.id (tap v)) := by simp [gs']
            rw [show c = n + gs.length from rfl, evalWire_id hget ht_lt,
              evalWire_append n gs [.id (tap v)] x (tap v) ht_lt, hinv.tap_eval x v hv]
          · simp only [beq_iff_eq, hvu, ↓reduceIte]
            rw [evalWire_append n gs [.id (tap u)] x (tap v) (hinv.tap_lt v hv)]
            exact hinv.tap_eval x v hv }
    refine ⟨hinv', by simp, by simp, by simp, hc_deg, ?_, ?_, ?_⟩
    · intro h
      have hlt := (hres c h).1
      omega
    · intro r hr
      have hrlt := (hres r hr).1
      have hr0 := (hres r hr).2
      refine ⟨by omega, ?_, ?_⟩
      · rw [wireOutDeg_append_singleton, hr0]
        by_cases htr : tap u = r <;> simp [gateUses, htr]
      · intro h1 v hv htv
        rw [wireOutDeg_append_singleton, hr0] at h1
        have htr : tap u = r := by
          by_contra hne
          simp [gateUses, hne] at h1
        by_cases hvu : v = u
        · simp only [beq_iff_eq, hvu, ↓reduceIte] at htv
          omega
        · simp only [beq_iff_eq, hvu, ↓reduceIte] at htv
          exact hvu (hinv.tap_inj v hv u hu (htv.trans htr.symm))
    · intro x
      have hget : gs'[gs.length]? = some (.id (tap u)) := by simp [gs']
      change evalWire n gs' x (n + gs.length) = evalWire n origGs x u
      rw [evalWire_id hget ht_lt,
        evalWire_append n gs [.id (tap u)] x (tap u) ht_lt, hinv.tap_eval x u hu]

/-- Processes a single original gate `g` at original index `n + cur`, updating the fan-out-2 gate
list and tap table with at most 3 gates added (`≤ 2` copy gates + `1` computation gate). -/
def reduceGateStep (n cur : Nat) (gs : List GateSpec) (tap : Nat → Nat) (g : GateSpec) :
    List GateSpec × (Nat → Nat) :=
  match g with
  | .const b =>
      let w := n + gs.length
      (gs ++ [.const b], fun v => if v == n + cur then w else tap v)
  | .id a =>
      let (gs1, tap1, a') := allocTapWire n gs tap none a
      let w := n + gs1.length
      (gs1 ++ [.id a'], fun v => if v == n + cur then w else tap1 v)
  | .not a =>
      let (gs1, tap1, a') := allocTapWire n gs tap none a
      let w := n + gs1.length
      (gs1 ++ [.not a'], fun v => if v == n + cur then w else tap1 v)
  | .bin op l r =>
      let (gs1, tap1, l') := allocTapWire n gs tap none l
      let (gs2, tap2, r') := allocTapWire n gs1 tap1 (some l') r
      let w := n + gs2.length
      (gs2 ++ [.bin op l' r'], fun v => if v == n + cur then w else tap2 v)

private theorem reduceGateStep_spec {n cur : Nat} {origGs gs : List GateSpec}
    {tap : Nat → Nat} {g : GateSpec}
    (hinv : TapInv n origGs cur gs tap)
    (hcur : origGs[cur]? = some g)
    (hgwf : GateWF (n + cur) g) :
    let (gs', tap') := reduceGateStep n cur gs tap g
    TapInv n origGs (cur + 1) gs' tap' ∧ gs'.length ≤ gs.length + 3 := by
  cases g with
  | const b =>
    dsimp only [reduceGateStep]
    let w := n + gs.length
    let gs' := gs ++ [.const b]
    let tap' : Nat → Nat := fun v => if v == n + cur then w else tap v
    have hwf' : CircuitWF n gs' := by
      apply circuitWF_append hinv.wf
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp [GateWF]
    have hdeg_eq : ∀ u, wireOutDeg gs' u = wireOutDeg gs u := by
      intro u; rw [wireOutDeg_append_singleton]; simp [gateUses]
    have hw_deg : wireOutDeg gs' w = 0 := by
      rw [hdeg_eq]; exact wireOutDeg_eq_zero_of_ge hinv.wf (Nat.le_refl w)
    refine ⟨?_, by simp⟩
    exact
      { wf := hwf'
        outDeg_le_two := fun u => by rw [hdeg_eq]; exact hinv.outDeg_le_two u
        tap_lt := by
          intro v hv
          change (if (v == n + cur) = true then w else tap v) < n + gs'.length
          by_cases hveq : v = n + cur
          · simp [hveq, w, gs']
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            have := hinv.tap_lt v (by omega)
            simp only [gs', List.length_append, List.length_cons, List.length_nil]
            omega
        tap_inj := by
          intro v₁ hv₁ v₂ hv₂ heq
          change (if (v₁ == n + cur) = true then w else tap v₁) =
            (if (v₂ == n + cur) = true then w else tap v₂) at heq
          by_cases h1 : v₁ = n + cur <;> by_cases h2 : v₂ = n + cur
          · exact h1.trans h2.symm
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv.tap_lt v₂ (by omega); omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv.tap_lt v₁ (by omega); omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            exact hinv.tap_inj v₁ (by omega) v₂ (by omega) heq
        tap_deg_le_one := by
          intro v hv
          change wireOutDeg gs' (if (v == n + cur) = true then w else tap v) ≤ 1
          by_cases hveq : v = n + cur
          · simp [hveq, hw_deg]
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            rw [hdeg_eq]
            exact hinv.tap_deg_le_one v (by omega)
        tap_eval := by
          intro x v hv
          change evalWire n gs' x (if (v == n + cur) = true then w else tap v) = evalWire n origGs x v
          by_cases hveq : v = n + cur
          · subst hveq
            simp only [beq_self_eq_true, ↓reduceIte]
            have hget : gs'[gs.length]? = some (.const b) := by simp [gs']
            rw [show w = n + gs.length from rfl, evalWire_const hget, evalWire_const hcur]
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            rw [evalWire_append n gs [.const b] x (tap v) (hinv.tap_lt v (by omega))]
            exact hinv.tap_eval x v (by omega) }
  | id a =>
    dsimp only [reduceGateStep]
    simp only [GateWF] at hgwf
    have hsp := allocTapWire_spec hinv hgwf (reserved := none) (fun _ h => by cases h)
    rcases ha : allocTapWire n gs tap none a with ⟨gs1, tap1, a'⟩
    rw [ha] at hsp
    obtain ⟨hinv1, hlen1, ha'_lt, _, ha'_deg0, _, _, ha'_eval⟩ := hsp
    let w := n + gs1.length
    let gs' := gs1 ++ [.id a']
    let tap' : Nat → Nat := fun v => if v == n + cur then w else tap1 v
    have hwf' : CircuitWF n gs' := by
      apply circuitWF_append hinv1.wf
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simpa [GateWF, w] using ha'_lt
    have hw_deg : wireOutDeg gs' w = 0 := by
      rw [wireOutDeg_append_singleton, wireOutDeg_eq_zero_of_ge hinv1.wf (Nat.le_refl w)]
      have hne : a' ≠ w := by omega
      simp [gateUses, hne]
    refine ⟨?_, by simp; omega⟩
    exact
      { wf := hwf'
        outDeg_le_two := by
          intro u
          rw [wireOutDeg_append_singleton]
          by_cases hu : a' = u
          · subst hu; simp [gateUses, ha'_deg0]
          · simp [gateUses, hu]; exact hinv1.outDeg_le_two u
        tap_lt := by
          intro v hv
          change (if (v == n + cur) = true then w else tap1 v) < n + gs'.length
          by_cases hveq : v = n + cur
          · simp [hveq, w, gs']
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            have := hinv1.tap_lt v (by omega)
            simp only [gs', List.length_append, List.length_cons, List.length_nil]; omega
        tap_inj := by
          intro v₁ hv₁ v₂ hv₂ heq
          change (if (v₁ == n + cur) = true then w else tap1 v₁) =
            (if (v₂ == n + cur) = true then w else tap1 v₂) at heq
          by_cases h1 : v₁ = n + cur <;> by_cases h2 : v₂ = n + cur
          · exact h1.trans h2.symm
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv1.tap_lt v₂ (by omega); omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv1.tap_lt v₁ (by omega); omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            exact hinv1.tap_inj v₁ (by omega) v₂ (by omega) heq
        tap_deg_le_one := by
          intro v hv
          change wireOutDeg gs' (if (v == n + cur) = true then w else tap1 v) ≤ 1
          by_cases hveq : v = n + cur
          · simp [hveq, hw_deg]
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            rw [wireOutDeg_append_singleton]
            by_cases hu : a' = tap1 v
            · rw [← hu, ha'_deg0]; simp [gateUses]
            · simp [gateUses, hu]; exact hinv1.tap_deg_le_one v (by omega)
        tap_eval := by
          intro x v hv
          change evalWire n gs' x (if (v == n + cur) = true then w else tap1 v) = evalWire n origGs x v
          by_cases hveq : v = n + cur
          · subst hveq
            simp only [beq_self_eq_true, ↓reduceIte]
            have hget : gs'[gs1.length]? = some (.id a') := by simp [gs']
            rw [show w = n + gs1.length from rfl, evalWire_id hget ha'_lt,
              evalWire_append n gs1 [.id a'] x a' ha'_lt, ha'_eval x, evalWire_id hcur hgwf]
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            rw [evalWire_append n gs1 [.id a'] x (tap1 v) (hinv1.tap_lt v (by omega))]
            exact hinv1.tap_eval x v (by omega) }
  | not a =>
    dsimp only [reduceGateStep]
    simp only [GateWF] at hgwf
    have hsp := allocTapWire_spec hinv hgwf (reserved := none) (fun _ h => by cases h)
    rcases ha : allocTapWire n gs tap none a with ⟨gs1, tap1, a'⟩
    rw [ha] at hsp
    obtain ⟨hinv1, hlen1, ha'_lt, _, ha'_deg0, _, _, ha'_eval⟩ := hsp
    let w := n + gs1.length
    let gs' := gs1 ++ [.not a']
    let tap' : Nat → Nat := fun v => if v == n + cur then w else tap1 v
    have hwf' : CircuitWF n gs' := by
      apply circuitWF_append hinv1.wf
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simpa [GateWF, w] using ha'_lt
    have hw_deg : wireOutDeg gs' w = 0 := by
      rw [wireOutDeg_append_singleton, wireOutDeg_eq_zero_of_ge hinv1.wf (Nat.le_refl w)]
      have hne : a' ≠ w := by omega
      simp [gateUses, hne]
    refine ⟨?_, by simp; omega⟩
    exact
      { wf := hwf'
        outDeg_le_two := by
          intro u
          rw [wireOutDeg_append_singleton]
          by_cases hu : a' = u
          · subst hu; simp [gateUses, ha'_deg0]
          · simp [gateUses, hu]; exact hinv1.outDeg_le_two u
        tap_lt := by
          intro v hv
          change (if (v == n + cur) = true then w else tap1 v) < n + gs'.length
          by_cases hveq : v = n + cur
          · simp [hveq, w, gs']
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            have := hinv1.tap_lt v (by omega)
            simp only [gs', List.length_append, List.length_cons, List.length_nil]; omega
        tap_inj := by
          intro v₁ hv₁ v₂ hv₂ heq
          change (if (v₁ == n + cur) = true then w else tap1 v₁) =
            (if (v₂ == n + cur) = true then w else tap1 v₂) at heq
          by_cases h1 : v₁ = n + cur <;> by_cases h2 : v₂ = n + cur
          · exact h1.trans h2.symm
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv1.tap_lt v₂ (by omega); omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv1.tap_lt v₁ (by omega); omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            exact hinv1.tap_inj v₁ (by omega) v₂ (by omega) heq
        tap_deg_le_one := by
          intro v hv
          change wireOutDeg gs' (if (v == n + cur) = true then w else tap1 v) ≤ 1
          by_cases hveq : v = n + cur
          · simp [hveq, hw_deg]
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            rw [wireOutDeg_append_singleton]
            by_cases hu : a' = tap1 v
            · rw [← hu, ha'_deg0]; simp [gateUses]
            · simp [gateUses, hu]; exact hinv1.tap_deg_le_one v (by omega)
        tap_eval := by
          intro x v hv
          change evalWire n gs' x (if (v == n + cur) = true then w else tap1 v) = evalWire n origGs x v
          by_cases hveq : v = n + cur
          · subst hveq
            simp only [beq_self_eq_true, ↓reduceIte]
            have hget : gs'[gs1.length]? = some (.not a') := by simp [gs']
            rw [show w = n + gs1.length from rfl, evalWire_not hget ha'_lt,
              evalWire_append n gs1 [.not a'] x a' ha'_lt, ha'_eval x, evalWire_not hcur hgwf]
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            rw [evalWire_append n gs1 [.not a'] x (tap1 v) (hinv1.tap_lt v (by omega))]
            exact hinv1.tap_eval x v (by omega) }
  | bin op l r =>
    dsimp only [reduceGateStep]
    simp only [GateWF] at hgwf
    have hsp1 := allocTapWire_spec hinv hgwf.1 (reserved := none) (fun _ h => by cases h)
    rcases hl : allocTapWire n gs tap none l with ⟨gs1, tap1, l'⟩
    rw [hl] at hsp1
    obtain ⟨hinv1, hlen1, hl'_lt, _, hl'_deg0, _, _, hl'_eval⟩ := hsp1
    have hsp2 := allocTapWire_spec hinv1 hgwf.2 (reserved := some l')
      (fun u hu => by cases hu; exact ⟨hl'_lt, hl'_deg0⟩)
    rcases hr : allocTapWire n gs1 tap1 (some l') r with ⟨gs2, tap2, r'⟩
    rw [hr] at hsp2
    obtain ⟨hinv2, hlen2, hr'_lt, _, hr'_deg0, _, hres2, hr'_eval⟩ := hsp2
    obtain ⟨hlr_ne, hl'_deg1, hl'_not_tap⟩ := hres2 l' rfl
    have hgs1_le : gs1.length ≤ gs2.length := by
      dsimp only [allocTapWire] at hr
      split at hr
      · cases hr; exact Nat.le_refl _
      · cases hr; simp
    have hl'_lt2 : l' < n + gs2.length := by omega
    have hl'_eval2 : ∀ x, evalWire n gs2 x l' = evalWire n origGs x l := by
      intro x
      dsimp only [allocTapWire] at hr
      split at hr
      · cases hr; exact hl'_eval x
      · cases hr
        rw [evalWire_append n gs1 [.id (tap1 r)] x l' hl'_lt]
        exact hl'_eval x
    let w := n + gs2.length
    let gs' := gs2 ++ [.bin op l' r']
    let tap' : Nat → Nat := fun v => if v == n + cur then w else tap2 v
    have hwf' : CircuitWF n gs' := by
      apply circuitWF_append hinv2.wf
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      exact ⟨hl'_lt2, hr'_lt⟩
    have hw_deg : wireOutDeg gs' w = 0 := by
      rw [wireOutDeg_append_singleton, wireOutDeg_eq_zero_of_ge hinv2.wf (Nat.le_refl w)]
      have h1 : l' ≠ w := by omega
      have h2 : r' ≠ w := by omega
      simp [gateUses, h1, h2]
    refine ⟨?_, by simp; omega⟩
    exact
      { wf := hwf'
        outDeg_le_two := by
          intro u
          rw [wireOutDeg_append_singleton]
          by_cases hlu : l' = u
          · subst hlu
            simp [gateUses, hlr_ne.symm]
            omega
          · by_cases hru : r' = u
            · subst hru
              simp [gateUses, hlr_ne, hr'_deg0]
            · simp [gateUses, hlu, hru]
              exact hinv2.outDeg_le_two u
        tap_lt := by
          intro v hv
          change (if (v == n + cur) = true then w else tap2 v) < n + gs'.length
          by_cases hveq : v = n + cur
          · simp [hveq, w, gs']
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            have := hinv2.tap_lt v (by omega)
            simp only [gs', List.length_append, List.length_cons, List.length_nil]; omega
        tap_inj := by
          intro v₁ hv₁ v₂ hv₂ heq
          change (if (v₁ == n + cur) = true then w else tap2 v₁) =
            (if (v₂ == n + cur) = true then w else tap2 v₂) at heq
          by_cases h1 : v₁ = n + cur <;> by_cases h2 : v₂ = n + cur
          · exact h1.trans h2.symm
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv2.tap_lt v₂ (by omega); omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            have := hinv2.tap_lt v₁ (by omega); omega
          · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at heq
            exact hinv2.tap_inj v₁ (by omega) v₂ (by omega) heq
        tap_deg_le_one := by
          intro v hv
          change wireOutDeg gs' (if (v == n + cur) = true then w else tap2 v) ≤ 1
          by_cases hveq : v = n + cur
          · simp [hveq, hw_deg]
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            rw [wireOutDeg_append_singleton]
            by_cases hlv : l' = tap2 v
            · have h0 : wireOutDeg gs2 l' = 0 := by
                by_contra hne0
                have h1 : wireOutDeg gs2 l' = 1 := by omega
                exact hl'_not_tap h1 v (by omega) hlv.symm
              rw [← hlv, h0]
              simp [gateUses, hlr_ne.symm]
            · by_cases hrv : r' = tap2 v
              · rw [← hrv, hr'_deg0]
                simp [gateUses, hlr_ne]
              · simp [gateUses, hlv, hrv]
                exact hinv2.tap_deg_le_one v (by omega)
        tap_eval := by
          intro x v hv
          change evalWire n gs' x (if (v == n + cur) = true then w else tap2 v) = evalWire n origGs x v
          by_cases hveq : v = n + cur
          · subst hveq
            simp only [beq_self_eq_true, ↓reduceIte]
            have hget : gs'[gs2.length]? = some (.bin op l' r') := by simp [gs']
            rw [show w = n + gs2.length from rfl, evalWire_bin hget hl'_lt2 hr'_lt,
              evalWire_append n gs2 [.bin op l' r'] x l' hl'_lt2,
              evalWire_append n gs2 [.bin op l' r'] x r' hr'_lt,
              hl'_eval2 x, hr'_eval x, evalWire_bin hcur hgwf.1 hgwf.2]
          · simp only [beq_iff_eq, hveq, ↓reduceIte]
            rw [evalWire_append n gs2 [.bin op l' r'] x (tap2 v) (hinv2.tap_lt v (by omega))]
            exact hinv2.tap_eval x v (by omega) }

/-- Iterative fan-out reduction over the first `k` gates of `origGs`. -/
def reduceFanoutLoop (n : Nat) (origGs : List GateSpec) : Nat → List GateSpec × (Nat → Nat)
  | 0 => ([], id)
  | k + 1 =>
      let (gs, tap) := reduceFanoutLoop n origGs k
      match origGs[k]? with
      | none => (gs, tap)
      | some g => reduceGateStep n k gs tap g

private theorem reduceFanoutLoop_spec {n : Nat} {origGs : List GateSpec} (hwf : CircuitWF n origGs) :
    ∀ k ≤ origGs.length,
      let (gs, tap) := reduceFanoutLoop n origGs k
      TapInv n origGs k gs tap ∧ gs.length ≤ 3 * k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, by simp⟩
    exact
      { wf := fun j hj => by simp at hj
        outDeg_le_two := fun u => by simp [wireOutDeg]
        tap_lt := fun u hu => by simpa using hu
        tap_inj := fun _ _ _ _ h => h
        tap_deg_le_one := fun u _ => by simp [wireOutDeg]
        tap_eval := fun x u hu => by
          have hu' : u < n := by omega
          simp [evalWire_input n _ x u hu'] }
  | succ k ih =>
    intro hle
    have hk : k < origGs.length := by omega
    have hget : origGs[k]? = some origGs[k] := List.getElem?_eq_getElem hk
    have hprev := ih (by omega)
    dsimp only [reduceFanoutLoop]
    rcases hloop : reduceFanoutLoop n origGs k with ⟨gs, tap⟩
    rw [hloop] at hprev
    rw [hget]
    have hstep := reduceGateStep_spec hprev.1 hget (hwf k hk)
    rcases hs : reduceGateStep n k gs tap origGs[k] with ⟨gs', tap'⟩
    rw [hs] at hstep
    simpa [hs] using And.intro hstep.1 (show gs'.length ≤ 3 * (k + 1) by omega)

/-- **Pole-Splitting / Fan-Out Reduction Construction:**
converts any fan-in-2 Boolean circuit `C : BoolCircuit n` of size `s` into a semantically
equivalent fan-in-2, fan-out-2 Boolean circuit of size `≤ 3 * s`. -/
def reduceFanout {n : Nat} (C : BoolCircuit n) : BoolCircuit n :=
  let res := reduceFanoutLoop n C.gates C.gates.length
  have hsp : TapInv n C.gates C.gates.length res.1 res.2 ∧ res.1.length ≤ 3 * C.gates.length :=
    reduceFanoutLoop_spec C.wf C.gates.length (Nat.le_refl _)
  { gates := res.1
    out := res.2 C.out
    wf := hsp.1.wf
    out_lt := hsp.1.tap_lt C.out C.out_lt }

/-- **Fan-Out Reduction Semantic Equivalence:** `reduceFanout C` computes the exact same Boolean
function as `C` on every input `x : Fin n → Bool`. -/
theorem reduceFanout_eval {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) :
    (reduceFanout C).eval x = C.eval x := by
  have hsp := (reduceFanoutLoop_spec C.wf C.gates.length (Nat.le_refl _)).1
  exact hsp.tap_eval x C.out C.out_lt

/-- **Fan-Out Reduction Size Bound:** `(reduceFanout C).size ≤ 3 * C.size`. -/
theorem reduceFanout_size_le {n : Nat} (C : BoolCircuit n) :
    (reduceFanout C).size ≤ 3 * C.size :=
  (reduceFanoutLoop_spec C.wf C.gates.length (Nat.le_refl _)).2

/-- **Fan-Out Reduction Out-Degree Bound:** every wire of `reduceFanout C` has fan-out `≤ 2`. -/
theorem reduceFanout_outDeg_le_two {n : Nat} (C : BoolCircuit n) (u : Nat) :
    wireOutDeg (reduceFanout C).gates u ≤ 2 :=
  (reduceFanoutLoop_spec C.wf C.gates.length (Nat.le_refl _)).1.outDeg_le_two u

/-- Edge list of all consumer dependencies `(src, dst)` of a gate list `gs` on `n` inputs. -/
def circuitEdgesList (n : Nat) (gs : List GateSpec) : List (Nat × Nat) :=
  (List.finRange gs.length).flatMap fun j =>
    let dst := n + j.val
    match gs[j.val] with
    | .const _ => []
    | .id a => [(a, dst)]
    | .not a => [(a, dst)]
    | .bin _ l r => [(l, dst), (r, dst)]

private theorem countP_flatMap_eq_sum {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.countP_append, ih]

private theorem eug_list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem circuitEdgesList_count_src (n : Nat) (gs : List GateSpec) (u : Nat) :
    (circuitEdgesList n gs).countP (fun p : Nat × Nat => p.1 == u) = wireOutDeg gs u := by
  unfold circuitEdgesList wireOutDeg
  rw [countP_flatMap_eq_sum]
  have hmap :
      ((List.finRange gs.length).map fun j =>
        (match gs[j.val] with
         | .const _ => ([] : List (Nat × Nat))
         | .id a => [(a, n + j.val)]
         | .not a => [(a, n + j.val)]
         | .bin _ l r => [(l, n + j.val), (r, n + j.val)]).countP (fun p : Nat × Nat => p.1 == u)) =
      gs.map (fun g => gateUses g u) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < gs.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      cases hspec : gs[i] with
      | const _ => simp [gateUses]
      | id a => by_cases h : a = u <;> simp [gateUses, h]
      | not a => by_cases h : a = u <;> simp [gateUses, h]
      | bin _ l r =>
        by_cases h1 : l = u <;> by_cases h2 : r = u <;> simp [gateUses, h1, h2]
  rw [hmap]

private theorem circuitEdgesList_count_dst (n : Nat) (gs : List GateSpec) (v : Nat) :
    (circuitEdgesList n gs).countP (fun p : Nat × Nat => p.2 == v) ≤ 2 := by
  unfold circuitEdgesList
  rw [countP_flatMap_eq_sum]
  by_cases hv : n ≤ v ∧ v < n + gs.length
  · let j₀ : Fin gs.length := ⟨v - n, by omega⟩
    have hsum :
        ((List.finRange gs.length).map fun j =>
          (match gs[j.val] with
           | .const _ => ([] : List (Nat × Nat))
           | .id a => [(a, n + j.val)]
           | .not a => [(a, n + j.val)]
           | .bin _ l r => [(l, n + j.val), (r, n + j.val)]).countP (fun p : Nat × Nat => p.2 == v)).sum ≤ 2 := by
      have hterm : ∀ j : Fin gs.length,
          (match gs[j.val] with
           | .const _ => ([] : List (Nat × Nat))
           | .id a => [(a, n + j.val)]
           | .not a => [(a, n + j.val)]
           | .bin _ l r => [(l, n + j.val), (r, n + j.val)]).countP (fun p : Nat × Nat => p.2 == v) ≤
          if j = j₀ then 2 else 0 := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          have hv_eq : n + j₀.val = v := by dsimp [j₀]; omega
          cases gs[j₀.val] <;> simp [hv_eq]
        · have hne : n + j.val ≠ v := by
            intro heq
            exact hj (Fin.ext (by dsimp [j₀]; omega))
          cases gs[j.val] <;> simp [hne, hj]
      calc ((List.finRange gs.length).map _).sum
          ≤ ((List.finRange gs.length).map (fun j => if j = j₀ then 2 else 0)).sum :=
            eug_list_sum_map_le _ _ _ (fun j _ => hterm j)
        _ = 2 := by
            have hnodup : (List.finRange gs.length).Nodup := List.nodup_finRange _
            have hmem : j₀ ∈ List.finRange gs.length := List.mem_finRange j₀
            have hcount : (List.finRange gs.length).count j₀ = 1 :=
              List.count_eq_one_of_mem hnodup hmem
            have hmap : ∀ l : List (Fin gs.length),
                (l.map fun j => if j = j₀ then 2 else 0).sum = 2 * l.count j₀ := by
              intro l
              induction l with
              | nil => simp
              | cons a as ih =>
                by_cases ha : a = j₀
                · subst ha; simp [ih, List.count_cons_self]; omega
                · simp [ha, ih]
            rw [hmap, hcount]
    exact hsum
  · have hzero : ∀ j : Fin gs.length,
        (match gs[j.val] with
         | .const _ => ([] : List (Nat × Nat))
         | .id a => [(a, n + j.val)]
         | .not a => [(a, n + j.val)]
         | .bin _ l r => [(l, n + j.val), (r, n + j.val)]).countP (fun p : Nat × Nat => p.2 == v) = 0 := by
      intro j
      have hne : n + j.val ≠ v := by omega
      cases gs[j.val] <;> simp [hne]
    have hle : ((List.finRange gs.length).map _).sum ≤ ((List.finRange gs.length).map (fun _ => 0)).sum :=
      eug_list_sum_map_le _ _ _ (fun j _ => Nat.le_of_eq (hzero j))
    have hsum0 : ((List.finRange gs.length).map (fun _ => 0)).sum = 0 := by simp
    exact Nat.le_trans hle (by rw [hsum0]; exact Nat.zero_le 2)

private theorem circuitEdgesList_wf {n N : Nat} {gs : List GateSpec}
    (hwf : CircuitWF n gs) (hN : n + gs.length ≤ N) :
    ∀ p ∈ circuitEdgesList n gs, p.1 < p.2 ∧ p.2 < N := by
  intro p hp
  simp only [circuitEdgesList, List.mem_flatMap] at hp
  obtain ⟨j, _, hj⟩ := hp
  have hgj := hwf j.val j.isLt
  cases hspec : gs[j.val] with
  | const _ => rw [hspec] at hj; simp at hj
  | id a =>
    rw [hspec] at hj hgj
    simp only [List.mem_singleton] at hj
    subst hj
    exact ⟨hgj, by omega⟩
  | not a =>
    rw [hspec] at hj hgj
    simp only [List.mem_singleton] at hj
    subst hj
    exact ⟨hgj, by omega⟩
  | bin _ l r =>
    rw [hspec] at hj hgj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨hgj.1, by omega⟩
    · exact ⟨hgj.2, by omega⟩

private theorem finset_filter_card_eq_countP {α : Type} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun i : Fin l.length => p l[i.val] = true).card = l.countP p := by
  have hfin : ∀ (m : Nat) (f : Fin m → Bool),
      (Finset.univ.filter fun i : Fin m => f i = true).card = (List.finRange m).countP f := by
    intro m f
    have h1 : (Finset.univ.filter fun i : Fin m => f i = true) =
        ((List.finRange m).filter f).toFinset := by
      ext i
      simp
    rw [h1, List.toFinset_card_of_nodup ((List.nodup_finRange m).filter f), List.countP_eq_length_filter]
  rw [hfin l.length (fun i => p l[i.val])]
  have hmap : l = (List.finRange l.length).map (fun i => l[i.val]) := by
    apply List.ext_getElem <;> simp
  conv_rhs => rw [hmap]
  rw [List.countP_map]
  rfl

/-- Extracts the dependency multigraph of any fan-out-`≤ 2` circuit `C` into a concrete `DAG22 N`
whenever `n + C.size ≤ N`. -/
def circuitToDAG22 {n : Nat} (C : BoolCircuit n) (hout : ∀ u, wireOutDeg C.gates u ≤ 2)
    (N : Nat) (hN : n + C.size ≤ N) : DAG22 N :=
  let es := circuitEdgesList n C.gates
  have hwf_es := circuitEdgesList_wf C.wf hN
  let srcFn : Fin es.length → Fin N :=
    fun e => ⟨es[e.val].1, by have h := hwf_es es[e.val] (List.getElem_mem _); omega⟩
  let dstFn : Fin es.length → Fin N :=
    fun e => ⟨es[e.val].2, (hwf_es es[e.val] (List.getElem_mem _)).2⟩
  { E := es.length
    src := srcFn
    dst := dstFn
    lt := fun e => (hwf_es es[e.val] (List.getElem_mem _)).1
    degOut_le_two := fun u => by
      have hcard := finset_filter_card_eq_countP es (fun p => p.1 == u.val)
      have hfilt : (Finset.univ.filter fun e : Fin es.length => srcFn e = u) =
          (Finset.univ.filter fun e : Fin es.length => (es[e.val].1 == u.val) = true) := by
        ext e; simp [srcFn, Fin.ext_iff]
      rw [hfilt, hcard, circuitEdgesList_count_src]
      exact hout u.val
    degIn_le_two := fun v => by
      have hcard := finset_filter_card_eq_countP es (fun p => p.2 == v.val)
      have hfilt : (Finset.univ.filter fun e : Fin es.length => dstFn e = v) =
          (Finset.univ.filter fun e : Fin es.length => (es[e.val].2 == v.val) = true) := by
        ext e; simp [dstFn, Fin.ext_iff]
      rw [hfilt, hcard]
      exact circuitEdgesList_count_dst n C.gates v.val }

/-! ## Section 3: Valiant's Recursive 2-Way Edge-Universal Graph (`U1` and `valiantEUG`) -/

/-- The 10 internal routing nodes inside each superpole gadget of Valiant's 2-way EUG recursion. -/
inductive SPNode where
  -- Incoming port from recursive copy 0.
  | in0
  -- Incoming port from recursive copy 1.
  | in1
  -- Input merger into even pole `P_{2j}`.
  | p0In
  -- Output splitter leaving even pole `P_{2j}`.
  | p0Out
  -- Input merger feeding odd pole `P_{2j+1}` from copies 0 and 1.
  | y1
  -- Input merger into odd pole `P_{2j+1}` (from `y1` or `p0Out`).
  | p1In
  -- Output splitter routing even pole `P_{2j}` to recursive copies 0 and 1.
  | z0
  -- Output splitter routing odd pole `P_{2j+1}` to recursive copies 0 and 1.
  | z1
  -- Outgoing port to recursive copy 0.
  | out0
  -- Outgoing port to recursive copy 1.
  | out1
  deriving DecidableEq, Repr

/-- Explicit topological slot `0..11` of each `SPNode` within its superpole block
(even pole `P_{2j}` occupies slot `3`, odd pole `P_{2j+1}` occupies slot `7`). -/
def SPNode.slot : SPNode → Nat
  | .in0   => 0
  | .in1   => 1
  | .p0In  => 2
  | .p0Out => 4
  | .y1    => 5
  | .p1In  => 6
  | .z0    => 8
  | .z1    => 9
  | .out0  => 10
  | .out1  => 11

/-- All 10 `SPNode` constructors have distinct slots in `{0,1,2,4,5,6,8,9,10,11} ⊂ {0..15}`. -/
theorem SPNode.slot_injective : Function.Injective SPNode.slot := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- No `SPNode` occupies pole slot `3` or pole slot `7`, and every slot is `< 12`. -/
theorem SPNode.slot_bounds (s : SPNode) : s.slot < 12 ∧ s.slot ≠ 3 ∧ s.slot ≠ 7 := by
  cases s <;> decide

/-- Equivalence `SPNode ≃ Fin 10` certifying exact cardinality `10`. -/
def spNodeEquivFin10 : SPNode ≃ Fin 10 where
  toFun
    | .in0 => ⟨0, by decide⟩
    | .in1 => ⟨1, by decide⟩
    | .p0In => ⟨2, by decide⟩
    | .p0Out => ⟨3, by decide⟩
    | .y1 => ⟨4, by decide⟩
    | .p1In => ⟨5, by decide⟩
    | .z0 => ⟨6, by decide⟩
    | .z1 => ⟨7, by decide⟩
    | .out0 => ⟨8, by decide⟩
    | .out1 => ⟨9, by decide⟩
  invFun i :=
    match i.val with
    | 0 => .in0
    | 1 => .in1
    | 2 => .p0In
    | 3 => .p0Out
    | 4 => .y1
    | 5 => .p1In
    | 6 => .z0
    | 7 => .z1
    | 8 => .out0
    | _ => .out1
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype SPNode := Fintype.ofEquiv (Fin 10) spNodeEquivFin10.symm

/-- `SPNode` has exact cardinality `10`. -/
@[simp] theorem card_spNode : Fintype.card SPNode = 10 := by
  rw [Fintype.card_congr spNodeEquivFin10, Fintype.card_fin]

/-- Internal routing vertices of the single-copy edge-universal graph `U1 k` on `2^k` poles. -/
inductive U1Int : Nat → Type
  -- Internal node copied from recursive sub-copy `side ∈ {false, true}` of `U1 (k + 1)`.
  | copy {k : Nat} (side : Bool) (v : U1Int (k + 1)) : U1Int (k + 2)
  -- Superpole gadget node `node` attached to superpole `j : Fin (2^(k + 1))`.
  | sp {k : Nat} (j : Fin (2 ^ (k + 1))) (node : SPNode) : U1Int (k + 2)
  deriving DecidableEq

/-- Full vertex set of `U1 k`: `2^k` poles (`Sum.inl`) plus internal routing nodes (`Sum.inr`). -/
abbrev U1Vert (k : Nat) : Type := Fin (2 ^ k) ⊕ U1Int k

/-- Internal routing vertices of `valiantEUG k` (`U2 k`): two disjoint copies of `U1Int k`. -/
abbrev U2Int (k : Nat) : Type := Bool × U1Int k

/-- Full vertex set of Valiant's edge-universal graph `valiantEUG k` (`U2 k`) on `2^k` poles:
merges the `2^k` poles of two disjoint copies of `U1 k`. -/
abbrev U2Vert (k : Nat) : Type := Fin (2 ^ k) ⊕ U2Int k

/-- Recursive equivalence characterizing `U1Int (k + 2)`. -/
def u1IntSuccEquiv (k : Nat) :
    U1Int (k + 2) ≃ (Bool × U1Int (k + 1)) ⊕ (Fin (2 ^ (k + 1)) × SPNode) where
  toFun
    | .copy side v => .inl (side, v)
    | .sp j node => .inr (j, node)
  invFun
    | .inl (side, v) => .copy side v
    | .inr (j, node) => .sp j node
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- `U1Int 0` is empty. -/
def u1IntZeroEquiv : U1Int 0 ≃ Empty where
  toFun v := nomatch v
  invFun e := nomatch e
  left_inv v := nomatch v
  right_inv e := nomatch e

/-- `U1Int 1` is empty. -/
def u1IntOneEquiv : U1Int 1 ≃ Empty where
  toFun v := nomatch v
  invFun e := nomatch e
  left_inv v := nomatch v
  right_inv e := nomatch e

/-- Recursive `Fintype` instance for `U1Int k`. -/
@[implicit_reducible] def instFintypeU1Int : (k : Nat) → Fintype (U1Int k)
  | 0 => Fintype.ofEquiv Empty u1IntZeroEquiv.symm
  | 1 => Fintype.ofEquiv Empty u1IntOneEquiv.symm
  | k + 2 =>
      letI : Fintype (U1Int (k + 1)) := instFintypeU1Int (k + 1)
      Fintype.ofEquiv _ (u1IntSuccEquiv k).symm

attribute [instance] instFintypeU1Int

/-- Exact internal vertex count of `U1 k`: for `k ≥ 1`, `|U1Int k| = 5 * (k - 1) * 2^k`. -/
theorem card_u1Int : ∀ k : Nat, 1 ≤ k → Fintype.card (U1Int k) = 5 * (k - 1) * 2 ^ k
  | 0, hk => by omega
  | 1, _ => by
    rw [Fintype.card_congr u1IntOneEquiv, Fintype.card_empty]
    simp
  | k + 2, _ => by
    have ih := card_u1Int (k + 1) (by omega)
    rw [Fintype.card_congr (u1IntSuccEquiv k), Fintype.card_sum, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, card_spNode, ih]
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 2 - 1 = k + 1 := by omega
    rw [hpow, hsub1, hsub2]
    ring

/-- Exact total vertex count of `U1 k`: for `k ≥ 1`, `|U1Vert k| = (5 * k - 4) * 2^k`. -/
theorem card_u1Vert (k : Nat) (hk : 1 ≤ k) :
    Fintype.card (U1Vert k) = (5 * k - 4) * 2 ^ k := by
  rw [Fintype.card_sum, Fintype.card_fin, card_u1Int k hk]
  have h1 : 1 + 5 * (k - 1) = 5 * k - 4 := by omega
  calc 2 ^ k + 5 * (k - 1) * 2 ^ k
      = (1 + 5 * (k - 1)) * 2 ^ k := by ring
    _ = (5 * k - 4) * 2 ^ k := by rw [h1]

/-- Exact internal vertex count of `valiantEUG k` (`U2 k`): `10 * (k - 1) * 2^k` for `k ≥ 1`. -/
theorem card_u2Int (k : Nat) (hk : 1 ≤ k) :
    Fintype.card (U2Int k) = 10 * (k - 1) * 2 ^ k := by
  rw [Fintype.card_prod, Fintype.card_bool, card_u1Int k hk]
  ring

/-- Exact total vertex count of `valiantEUG k` (`U2 k`): `(10 * k - 9) * 2^k` for `k ≥ 1`. -/
theorem card_u2Vert (k : Nat) (hk : 1 ≤ k) :
    Fintype.card (U2Vert k) = (10 * k - 9) * 2 ^ k := by
  rw [Fintype.card_sum, Fintype.card_fin, card_u2Int k hk]
  have h1 : 1 + 10 * (k - 1) = 10 * k - 9 := by omega
  calc 2 ^ k + 10 * (k - 1) * 2 ^ k
      = (1 + 10 * (k - 1)) * 2 ^ k := by ring
    _ = (10 * k - 9) * 2 ^ k := by rw [h1]

/-- **Valiant EUG Size Bound (`valiantEUG_size_le`):**
for every `k ≥ 1` (`n = 2^k` poles), `|V(valiantEUG k)| ≤ 10 * k * 2^k = 10 * n * log₂ n`. -/
theorem valiantEUG_size_le (k : Nat) (hk : 1 ≤ k) :
    Fintype.card (U2Vert k) ≤ 10 * k * 2 ^ k := by
  rw [card_u2Vert k hk]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Even pole `2 * j : Fin (2^(k + 2))` of superpole `j : Fin (2^(k + 1))`. -/
def evenPole {k : Nat} (j : Fin (2 ^ (k + 1))) : Fin (2 ^ (k + 2)) :=
  ⟨2 * j.val, by have := j.isLt; have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1); omega⟩

/-- Odd pole `2 * j + 1 : Fin (2^(k + 2))` of superpole `j : Fin (2^(k + 1))`. -/
def oddPole {k : Nat} (j : Fin (2 ^ (k + 1))) : Fin (2 ^ (k + 2)) :=
  ⟨2 * j.val + 1, by have := j.isLt; have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1); omega⟩

/-- Superpole index `p / 2 : Fin (2^(k + 1))` containing pole `p : Fin (2^(k + 2))`. -/
def poleSuper {k : Nat} (p : Fin (2 ^ (k + 2))) : Fin (2 ^ (k + 1)) :=
  ⟨p.val / 2, by have := p.isLt; have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1); omega⟩

/-- Lifts a parent vertex of level `k + 1` into sub-copy `side` of level `k + 2`:
a pole `j` becomes the outgoing port `out0`/`out1` of superpole `j`. -/
def liftU1Parent {k : Nat} (side : Bool) : U1Vert (k + 1) → U1Vert (k + 2)
  | .inl j => .inr (.sp j (if side then .out1 else .out0))
  | .inr u => .inr (.copy side u)

/-- Unique incoming parent of pole `p` in `U1 k` (each pole has in-degree `≤ 1`). -/
def u1PoleParent : (k : Nat) → Fin (2 ^ k) → Option (U1Vert k)
  | 0, _ => none
  | 1, p => if p.val == 1 then some (.inl ⟨0, by decide⟩) else none
  | k + 2, p =>
      let j := poleSuper p
      if p.val % 2 == 0 then some (.inr (.sp j .p0In)) else some (.inr (.sp j .p1In))

/-- At most 2 incoming parents of each internal routing node of `U1 k` (in-degree `≤ 2`). -/
def u1IntParents : (k : Nat) → U1Int k → Option (U1Vert k) × Option (U1Vert k)
  | 0, v => nomatch v
  | 1, v => nomatch v
  | k + 2, .copy side v =>
      let (pL, pR) := u1IntParents (k + 1) v
      (pL.map (liftU1Parent side), pR.map (liftU1Parent side))
  | k + 2, .sp j .in0 => ((u1PoleParent (k + 1) j).map (liftU1Parent false), none)
  | k + 2, .sp j .in1 => ((u1PoleParent (k + 1) j).map (liftU1Parent true), none)
  | _, .sp j .p0In => (some (.inr (.sp j .in0)), some (.inr (.sp j .in1)))
  | _, .sp j .p0Out => (some (.inl (evenPole j)), none)
  | _, .sp j .y1 => (some (.inr (.sp j .in0)), some (.inr (.sp j .in1)))
  | _, .sp j .p1In => (some (.inr (.sp j .y1)), some (.inr (.sp j .p0Out)))
  | _, .sp j .z0 => (some (.inr (.sp j .p0Out)), none)
  | _, .sp j .z1 => (some (.inl (oddPole j)), none)
  | _, .sp j .out0 => (some (.inr (.sp j .z0)), some (.inr (.sp j .z1)))
  | _, .sp j .out1 => (some (.inr (.sp j .z0)), some (.inr (.sp j .z1)))

/-- Incoming parent pair of any vertex of `U1 k` (poles have at most 1; internal nodes at most 2). -/
def u1Parents (k : Nat) : U1Vert k → Option (U1Vert k) × Option (U1Vert k)
  | .inl p => (u1PoleParent k p, none)
  | .inr u => u1IntParents k u

/-- Directed edge relation of `U1 k`: `u → v` iff `u` is one of `v`'s `≤ 2` parents. -/
def U1Edge (k : Nat) (u v : U1Vert k) : Prop :=
  (u1Parents k v).1 = some u ∨ (u1Parents k v).2 = some u

/-- Lifts a vertex of `U1 k` into copy `side : Bool` of `valiantEUG k` (`U2 k`),
sharing poles `Sum.inl p` across both copies. -/
def liftU1ToU2 {k : Nat} (side : Bool) : U1Vert k → U2Vert k
  | .inl p => .inl p
  | .inr v => .inr (side, v)

/-- Incoming parent pair of every vertex in `valiantEUG k` (`U2 k`):
each pole receives one incoming edge from copy `false` and one from copy `true`;
each internal node lifts its `≤ 2` parents from its own copy. -/
def u2Parents (k : Nat) : U2Vert k → Option (U2Vert k) × Option (U2Vert k)
  | .inl p =>
      ((u1PoleParent k p).map (liftU1ToU2 false), (u1PoleParent k p).map (liftU1ToU2 true))
  | .inr (side, v) =>
      let (pL, pR) := u1IntParents k v
      (pL.map (liftU1ToU2 side), pR.map (liftU1ToU2 side))

/-- Directed edge relation of `valiantEUG k` (`U2 k`): `u → v` iff `u` is one of `v`'s `≤ 2` parents. -/
def U2Edge (k : Nat) (u v : U2Vert k) : Prop :=
  (u2Parents k v).1 = some u ∨ (u2Parents k v).2 = some u

/-- Lifting any `U1Edge k u v` into copy `side` yields a `U2Edge k`. -/
theorem u1Edge_liftU2 {k : Nat} (side : Bool) {u v : U1Vert k} (h : U1Edge k u v) :
    U2Edge k (liftU1ToU2 side u) (liftU1ToU2 side v) := by
  cases v with
  | inl p =>
    simp only [U1Edge, u1Parents] at h
    rcases h with h1 | h2
    · cases side with
      | false => left; simp [u2Parents, liftU1ToU2, h1]
      | true => right; simp [u2Parents, liftU1ToU2, h1]
    · cases h2
  | inr w =>
    simp only [U1Edge, u1Parents] at h
    rcases h with h1 | h2
    · left; simp [u2Parents, liftU1ToU2, h1]
    · right; simp [u2Parents, liftU1ToU2, h2]

/-! ### Strict Topological Ordering (`u1Rank` / `u2Rank`) -/

/-- Strict topological rank on `U1Vert k` assigning every vertex a unique `Nat` increasing along every edge. -/
def u1Rank : (k : Nat) → U1Vert k → Nat
  | 0, _ => 0
  | 1, .inl p => p.val
  | 1, .inr v => nomatch v
  | k + 2, .inl p =>
      16 * u1Rank (k + 1) (.inl (poleSuper p)) + (if p.val % 2 == 0 then 3 else 7)
  | k + 2, .inr (.copy side v) =>
      16 * u1Rank (k + 1) (.inr v) + (if side then 1 else 0)
  | k + 2, .inr (.sp j node) =>
      16 * u1Rank (k + 1) (.inl j) + node.slot

private theorem u1Rank_liftU1Parent_lt {k : Nat} (side : Bool) (u : U1Vert (k + 1)) :
    u1Rank (k + 2) (liftU1Parent side u) < 16 * u1Rank (k + 1) u + 16 := by
  cases u with
  | inl j =>
    cases side <;> simp [liftU1Parent, u1Rank, SPNode.slot]
  | inr v =>
    cases side <;> simp [liftU1Parent, u1Rank]

private theorem u1Rank_liftU1Parent_ge {k : Nat} (side : Bool) (u : U1Vert (k + 1)) :
    16 * u1Rank (k + 1) u ≤ u1Rank (k + 2) (liftU1Parent side u) := by
  cases u with
  | inl j =>
    cases side <;> simp [liftU1Parent, u1Rank, SPNode.slot]
  | inr v =>
    cases side <;> simp [liftU1Parent, u1Rank]

/-- Every directed edge of `U1 k` strictly increases `u1Rank k` (certifying acyclicity). -/
theorem u1Rank_strict_edge : ∀ (k : Nat) (u v : U1Vert k), U1Edge k u v → u1Rank k u < u1Rank k v
  | 0, u, v, h => by
    cases v with
    | inl p => simp [U1Edge, u1Parents, u1PoleParent] at h
    | inr w => exact nomatch w
  | 1, u, v, h => by
    cases v with
    | inr w => exact nomatch w
    | inl p =>
      simp only [U1Edge, u1Parents, u1PoleParent] at h
      rcases h with h1 | h2
      · by_cases hp : p.val = 1
        · simp only [beq_iff_eq, hp, ↓reduceIte, Option.some.injEq] at h1
          subst h1
          simp [u1Rank, hp]
        · simp [beq_iff_eq, hp] at h1
      · cases h2
  | k + 2, u, v, h => by
    cases v with
    | inl p =>
      simp only [U1Edge, u1Parents, u1PoleParent] at h
      rcases h with h1 | h2
      · by_cases hev : p.val % 2 = 0
        · simp only [beq_iff_eq, hev, ↓reduceIte, Option.some.injEq] at h1
          subst h1
          simp [u1Rank, SPNode.slot, hev]
        · simp only [beq_iff_eq, hev, ↓reduceIte, Option.some.injEq] at h1
          subst h1
          simp [u1Rank, SPNode.slot, hev]
      · cases h2
    | inr w =>
      cases w with
      | copy side z =>
        simp only [U1Edge, u1Parents, u1IntParents, Option.map_eq_some_iff] at h
        rcases h with ⟨u', hu', rfl⟩ | ⟨u', hu', rfl⟩
        · have ih := u1Rank_strict_edge (k + 1) u' (.inr z) (Or.inl hu')
          have hlt := u1Rank_liftU1Parent_lt side u'
          simp only [u1Rank]
          omega
        · have ih := u1Rank_strict_edge (k + 1) u' (.inr z) (Or.inr hu')
          have hlt := u1Rank_liftU1Parent_lt side u'
          simp only [u1Rank]
          omega
      | sp j node =>
        cases node with
        | in0 =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.map_eq_some_iff] at h
          rcases h with ⟨u', hu', rfl⟩ | h2
          · have ih := u1Rank_strict_edge (k + 1) u' (.inl j) (Or.inl hu')
            have hlt := u1Rank_liftU1Parent_lt false u'
            simp only [u1Rank, SPNode.slot]
            omega
          · cases h2
        | in1 =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.map_eq_some_iff] at h
          rcases h with ⟨u', hu', rfl⟩ | h2
          · have ih := u1Rank_strict_edge (k + 1) u' (.inl j) (Or.inl hu')
            have hlt := u1Rank_liftU1Parent_lt true u'
            simp only [u1Rank, SPNode.slot]
            omega
          · cases h2
        | p0In =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.some.injEq] at h
          rcases h with rfl | rfl <;> simp [u1Rank, SPNode.slot]
        | p0Out =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.some.injEq] at h
          rcases h with rfl | h2
          · have hsup : poleSuper (evenPole j) = j := Fin.ext (by simp [poleSuper, evenPole])
            have hmod : (evenPole j).val % 2 = 0 := by simp [evenPole]
            simp [u1Rank, SPNode.slot, hsup, hmod]
          · cases h2
        | y1 =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.some.injEq] at h
          rcases h with rfl | rfl <;> simp [u1Rank, SPNode.slot]
        | p1In =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.some.injEq] at h
          rcases h with rfl | rfl <;> simp [u1Rank, SPNode.slot]
        | z0 =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.some.injEq] at h
          rcases h with rfl | h2
          · simp [u1Rank, SPNode.slot]
          · cases h2
        | z1 =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.some.injEq] at h
          rcases h with rfl | h2
          · have hsup : poleSuper (oddPole j) = j := Fin.ext (by simp [poleSuper, oddPole]; omega)
            have hmod : (oddPole j).val % 2 = 1 := by simp [oddPole]
            simp [u1Rank, SPNode.slot, hsup, hmod]
          · cases h2
        | out0 =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.some.injEq] at h
          rcases h with rfl | rfl <;> simp [u1Rank, SPNode.slot]
        | out1 =>
          simp only [U1Edge, u1Parents, u1IntParents, Option.some.injEq] at h
          rcases h with rfl | rfl <;> simp [u1Rank, SPNode.slot]

private def u1ParentVert {k : Nat} : U1Vert (k + 2) → U1Vert (k + 1)
  | .inl p => .inl (poleSuper p)
  | .inr (.copy _ v) => .inr v
  | .inr (.sp j _) => .inl j

private def u1SlotOf {k : Nat} : U1Vert (k + 2) → Nat
  | .inl p => if p.val % 2 == 0 then 3 else 7
  | .inr (.copy side _) => if side then 1 else 0
  | .inr (.sp _ node) => node.slot

/-- `u1Rank k` is strictly injective on `U1Vert k`. -/
theorem u1Rank_injective : ∀ k : Nat, Function.Injective (u1Rank k)
  | 0 => by
    intro a b _
    cases a with
    | inl pa =>
      cases b with
      | inl pb =>
        congr 1; ext; have := pa.isLt; have := pb.isLt; omega
      | inr w => exact nomatch w
    | inr w => exact nomatch w
  | 1 => by
    intro a b h
    cases a with
    | inr w => exact nomatch w
    | inl pa =>
      cases b with
      | inr w => exact nomatch w
      | inl pb =>
        simp only [u1Rank] at h
        exact congrArg Sum.inl (Fin.ext h)
  | k + 2 => by
    have ih := u1Rank_injective (k + 1)
    have hslot_lt : ∀ v : U1Vert (k + 2), u1SlotOf v < 16 := by
      intro v
      rcases v with p | (⟨side, _⟩ | ⟨_, node⟩)
      · simp only [u1SlotOf]; split <;> omega
      · cases side <;> simp [u1SlotOf]
      · have := node.slot_bounds.1; simp only [u1SlotOf]; omega
    have hdecomp : ∀ v : U1Vert (k + 2),
        u1Rank (k + 2) v = 16 * u1Rank (k + 1) (u1ParentVert v) + u1SlotOf v := by
      intro v
      rcases v with p | (⟨side, _⟩ | ⟨_, node⟩) <;> rfl
    intro a b hab
    rw [hdecomp a, hdecomp b] at hab
    have hdiv : u1Rank (k + 1) (u1ParentVert a) = u1Rank (k + 1) (u1ParentVert b) := by
      have ha := hslot_lt a; have hb := hslot_lt b; omega
    have hmod : u1SlotOf a = u1SlotOf b := by
      have ha := hslot_lt a; have hb := hslot_lt b; omega
    have hp := ih hdiv
    rcases a with pa | (⟨sa, va⟩ | ⟨ja, na⟩) <;> rcases b with pb | (⟨sb, vb⟩ | ⟨jb, nb⟩)
    · have hsup : poleSuper pa = poleSuper pb := by simpa [u1ParentVert] using hp
      have hdiv2 : pa.val / 2 = pb.val / 2 := congrArg Fin.val hsup
      have hmod2 : pa.val % 2 = pb.val % 2 := by
        simp only [u1SlotOf] at hmod
        by_cases h1 : pa.val % 2 = 0 <;> by_cases h2 : pb.val % 2 = 0 <;> simp [h1, h2] at hmod <;> omega
      exact congrArg Sum.inl (Fin.ext (by omega))
    · simp [u1ParentVert] at hp
    · have hnb := nb.slot_bounds
      simp only [u1SlotOf] at hmod
      split at hmod <;> omega
    · simp [u1ParentVert] at hp
    · have hv : va = vb := by simpa [u1ParentVert] using hp
      have hs : sa = sb := by
        cases sa <;> cases sb <;> simp only [u1SlotOf] at hmod <;>
          first | rfl | exact absurd hmod (by decide)
      rw [hv, hs]
    · simp [u1ParentVert] at hp
    · have hna := na.slot_bounds
      simp only [u1SlotOf] at hmod
      split at hmod <;> omega
    · simp [u1ParentVert] at hp
    · have hj : ja = jb := by simpa [u1ParentVert] using hp
      have hn : na = nb := SPNode.slot_injective (by simpa [u1SlotOf] using hmod)
      rw [hj, hn]

/-- Strict injective topological rank on `valiantEUG k` (`U2Vert k`). -/
def u2Rank (k : Nat) : U2Vert k → Nat
  | .inl p => 4 * u1Rank k (.inl p)
  | .inr (false, v) => 4 * u1Rank k (.inr v)
  | .inr (true, v) => 4 * u1Rank k (.inr v) + 1

/-- Every directed edge of `valiantEUG k` strictly increases `u2Rank k` (certifying acyclicity). -/
theorem u2Rank_strict_edge (k : Nat) (u v : U2Vert k) (h : U2Edge k u v) :
    u2Rank k u < u2Rank k v := by
  have hlift : ∀ (side : Bool) (w : U1Vert k),
      u2Rank k (liftU1ToU2 side w) ≤ 4 * u1Rank k w + 1 := by
    intro side w
    cases w with
    | inl p => simp [liftU1ToU2, u2Rank]
    | inr z => cases side <;> simp [liftU1ToU2, u2Rank]
  cases v with
  | inl p =>
    simp only [U2Edge, u2Parents, Option.map_eq_some_iff] at h
    rcases h with ⟨u', hu', rfl⟩ | ⟨u', hu', rfl⟩
    · have hlt := u1Rank_strict_edge k u' (.inl p) (Or.inl hu')
      calc u2Rank k (liftU1ToU2 false u') ≤ 4 * u1Rank k u' + 1 := hlift false u'
        _ < 4 * u1Rank k (.inl p) := by omega
    · have hlt := u1Rank_strict_edge k u' (.inl p) (Or.inl hu')
      calc u2Rank k (liftU1ToU2 true u') ≤ 4 * u1Rank k u' + 1 := hlift true u'
        _ < 4 * u1Rank k (.inl p) := by omega
  | inr sv =>
    rcases sv with ⟨side, z⟩
    simp only [U2Edge, u2Parents, Option.map_eq_some_iff] at h
    rcases h with ⟨u', hu', rfl⟩ | ⟨u', hu', rfl⟩
    · have hlt := u1Rank_strict_edge k u' (.inr z) (Or.inl hu')
      have hgt : 4 * u1Rank k (.inr z) ≤ u2Rank k (.inr (side, z)) := by
        cases side <;> simp [u2Rank]
      calc u2Rank k (liftU1ToU2 side u') ≤ 4 * u1Rank k u' + 1 := hlift side u'
        _ < 4 * u1Rank k (.inr z) := by omega
        _ ≤ u2Rank k (.inr (side, z)) := hgt
    · have hlt := u1Rank_strict_edge k u' (.inr z) (Or.inr hu')
      have hgt : 4 * u1Rank k (.inr z) ≤ u2Rank k (.inr (side, z)) := by
        cases side <;> simp [u2Rank]
      calc u2Rank k (liftU1ToU2 side u') ≤ 4 * u1Rank k u' + 1 := hlift side u'
        _ < 4 * u1Rank k (.inr z) := by omega
        _ ≤ u2Rank k (.inr (side, z)) := hgt

private def u2Proj {k : Nat} : U2Vert k → U1Vert k
  | .inl p => .inl p
  | .inr (_, v) => .inr v

private def u2Off {k : Nat} : U2Vert k → Nat
  | .inl _ => 0
  | .inr (false, _) => 0
  | .inr (true, _) => 1

/-- `u2Rank k` is strictly injective on `U2Vert k`. -/
theorem u2Rank_injective (k : Nat) : Function.Injective (u2Rank k) := by
  have hdecomp : ∀ v : U2Vert k, u2Rank k v = 4 * u1Rank k (u2Proj v) + u2Off v := by
    intro v
    rcases v with _ | ⟨b, _⟩
    · rfl
    · cases b <;> rfl
  have hoff : ∀ v : U2Vert k, u2Off v < 4 := by
    intro v
    rcases v with _ | ⟨b, _⟩
    · simp [u2Off]
    · cases b <;> simp [u2Off]
  intro a b hab
  rw [hdecomp a, hdecomp b] at hab
  have hdiv : u1Rank k (u2Proj a) = u1Rank k (u2Proj b) := by
    have ha := hoff a; have hb := hoff b; omega
  have hmod : u2Off a = u2Off b := by
    have ha := hoff a; have hb := hoff b; omega
  have hp := u1Rank_injective k hdiv
  rcases a with pa | ⟨sa, va⟩ <;> rcases b with pb | ⟨sb, vb⟩
  · simpa [u2Proj] using hp
  · simp [u2Proj] at hp
  · simp [u2Proj] at hp
  · have hv : va = vb := by simpa [u2Proj] using hp
    have hs : sa = sb := by
      cases sa <;> cases sb <;> simp only [u2Off] at hmod <;>
        first | rfl | exact absurd hmod (by decide)
    rw [hv, hs]

/-! ## Section 4: Edge-Universality Embedding Theorem (`valiantEUG_embeds_every_dag22`) -/

/-- List of consecutive directed edges `(a, b)` along a vertex sequence. -/
def pathEdges {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: pathEdges (b :: rest)

/-- Predicate stating that every consecutive step in `verts` is an edge of relation `R`. -/
def IsDirectedPath {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ IsDirectedPath R (b :: rest)

/-- Concatenation of two directed paths meeting at `m`. -/
theorem isDirectedPath_append {α : Type} {R : α → α → Prop} {m : α} :
    ∀ (l₁ l₂ : List α),
      IsDirectedPath R (l₁ ++ [m]) → IsDirectedPath R (m :: l₂) →
      IsDirectedPath R (l₁ ++ m :: l₂)
  | [], _, _, h2 => h2
  | [_], _, h1, h2 => ⟨h1.1, h2⟩
  | _ :: b :: rest, l₂, h1, h2 =>
      ⟨h1.1, isDirectedPath_append (b :: rest) l₂ h1.2 h2⟩

/-- Lifting an interior-only directed path in `U1 (k + 1)` into sub-copy `side` of `U1 (k + 2)`:
connects `out_side` of superpole `j₁` to `in_side` of superpole `j₂` via `mid.map (.copy side)`. -/
private theorem lift_u1_interior_path {k : Nat} (side : Bool)
    (j₁ j₂ : Fin (2 ^ (k + 1))) (mid : List (U1Int (k + 1)))
    (hpath : IsDirectedPath (U1Edge (k + 1)) (.inl j₁ :: mid.map .inr ++ [.inl j₂])) :
    IsDirectedPath (U1Edge (k + 2))
      (.inr (.sp j₁ (if side then .out1 else .out0)) ::
        (mid.map (.copy side)).map .inr ++ [.inr (.sp j₂ (if side then .in1 else .in0))]) := by
  have hedge_copy : ∀ (u : U1Vert (k + 1)) (v : U1Int (k + 1)),
      U1Edge (k + 1) u (.inr v) → U1Edge (k + 2) (liftU1Parent side u) (.inr (.copy side v)) := by
    intro u v h
    simp only [U1Edge, u1Parents, u1IntParents] at h ⊢
    rcases h with h1 | h2
    · left; simp [h1]
    · right; simp [h2]
  have hedge_in : ∀ (u : U1Vert (k + 1)) (j : Fin (2 ^ (k + 1))),
      U1Edge (k + 1) u (.inl j) →
      U1Edge (k + 2) (liftU1Parent side u) (.inr (.sp j (if side then .in1 else .in0))) := by
    intro u j h
    simp only [U1Edge, u1Parents] at h
    rcases h with h1 | h2
    · cases side with
      | false => left; simp [u1Parents, u1IntParents, h1]
      | true => left; simp [u1Parents, u1IntParents, h1]
    · cases h2
  have hrec : ∀ (u : U1Vert (k + 1)) (ms : List (U1Int (k + 1))),
      IsDirectedPath (U1Edge (k + 1)) (u :: ms.map .inr ++ [.inl j₂]) →
      IsDirectedPath (U1Edge (k + 2))
        (liftU1Parent side u :: (ms.map (.copy side)).map .inr ++
          [.inr (.sp j₂ (if side then .in1 else .in0))]) := by
    intro u ms
    induction ms generalizing u with
    | nil =>
      intro hp
      exact ⟨hedge_in u j₂ hp.1, trivial⟩
    | cons w ws ih =>
      intro hp
      simp only [List.map_cons, List.cons_append] at hp ⊢
      exact ⟨hedge_copy u w hp.1, ih (.inr w) hp.2⟩
  exact hrec (.inl j₁) mid hpath

/-- An internal-vertex-disjoint embedding of a `DAG11 (2^k)` into `U1 k`:
maps every edge `u → v` to a directed path from pole `.inl u` to pole `.inl v` whose
intermediate vertices are strictly internal (`U1Int k`) and pairwise disjoint across edges. -/
structure U1Embedding (k : Nat) (G : DAG11 (2 ^ k)) where
  -- Strictly internal vertex list along the path for each edge `u → v`.
  mid : ∀ (u v : Fin (2 ^ k)), G.next u = some v → List (U1Int k)
  -- Every assigned path is a valid directed path in `U1 k` from `.inl u` to `.inl v`.
  valid : ∀ (u v : Fin (2 ^ k)) (h : G.next u = some v),
    IsDirectedPath (U1Edge k) (.inl u :: (mid u v h).map .inr ++ [.inl v])
  -- Distinct edges have completely disjoint internal vertex lists.
  disjoint : ∀ (u₁ v₁ u₂ v₂ : Fin (2 ^ k)) (h₁ : G.next u₁ = some v₁) (h₂ : G.next u₂ = some v₂),
    u₁ ≠ u₂ → ∀ w ∈ mid u₁ v₁ h₁, w ∉ mid u₂ v₂ h₂

/-- Contraction of cross-superpole edges of `G : DAG11 (2^(k + 2))` into a `DAG22 (2^(k + 1))`. -/
private def contractDAG11 {k : Nat} (G : DAG11 (2 ^ (k + 2))) :
    { C : DAG22 (2 ^ (k + 1)) //
      ∃ origSrc : Fin C.E → Fin (2 ^ (k + 2)),
        Function.Injective origSrc ∧
        (∀ e : Fin C.E,
          poleSuper (origSrc e) = C.src e ∧
          ∃ v : Fin (2 ^ (k + 2)), G.next (origSrc e) = some v ∧
            poleSuper v = C.dst e ∧ (C.src e).val < (C.dst e).val) ∧
        (∀ (u v : Fin (2 ^ (k + 2))), G.next u = some v →
          (poleSuper u).val < (poleSuper v).val →
          ∃ e : Fin C.E, origSrc e = u) } :=
  let crossList : List (Fin (2 ^ (k + 2))) :=
    (List.finRange (2 ^ (k + 2))).filter fun u =>
      match G.next u with
      | none => false
      | some v => decide ((poleSuper u).val < (poleSuper v).val)
  have hcross_nodup : crossList.Nodup := (List.nodup_finRange _).filter _
  have hcross_mem : ∀ u : Fin (2 ^ (k + 2)), u ∈ crossList ↔
      ∃ v : Fin (2 ^ (k + 2)), G.next u = some v ∧ (poleSuper u).val < (poleSuper v).val := by
    intro u
    simp only [crossList, List.mem_filter, List.mem_finRange, true_and]
    cases hgu : G.next u with
    | none => simp
    | some v => simp
  let origSrc : Fin crossList.length → Fin (2 ^ (k + 2)) := fun e => crossList[e.val]
  have horig_inj : Function.Injective origSrc := by
    intro e₁ e₂ h
    exact (List.nodup_iff_injective_getElem.mp hcross_nodup) h
  have horig_spec : ∀ e : Fin crossList.length,
      ∃ v : Fin (2 ^ (k + 2)), G.next (origSrc e) = some v ∧
        (poleSuper (origSrc e)).val < (poleSuper v).val := by
    intro e
    exact (hcross_mem (origSrc e)).mp (List.getElem_mem _)
  let origDst : Fin crossList.length → Fin (2 ^ (k + 2)) := fun e =>
    match G.next (origSrc e) with
    | some v => v
    | none => origSrc e
  have horigDst_eq : ∀ e : Fin crossList.length,
      G.next (origSrc e) = some (origDst e) ∧
      (poleSuper (origSrc e)).val < (poleSuper (origDst e)).val := by
    intro e
    obtain ⟨v, hv, hlt⟩ := horig_spec e
    simp [origDst, hv, hlt]
  have hdegOut : ∀ j : Fin (2 ^ (k + 1)),
      (Finset.univ.filter fun e : Fin crossList.length => poleSuper (origSrc e) = j).card ≤ 2 := by
    intro j
    let S := Finset.univ.filter (fun e : Fin crossList.length => poleSuper (origSrc e) = j)
    have hsub : S.image origSrc ⊆ ({evenPole j, oddPole j} : Finset (Fin (2 ^ (k + 2)))) := by
      intro u hu
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨e, he, rfl⟩ := hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hdiv : (origSrc e).val / 2 = j.val := congrArg Fin.val he
      rcases Nat.mod_two_eq_zero_or_one (origSrc e).val with hmod | hmod
      · left; exact Fin.ext (by simp [evenPole]; omega)
      · right; exact Fin.ext (by simp [oddPole]; omega)
    have hcard_eq : (S.image origSrc).card = S.card :=
      Finset.card_image_of_injective S horig_inj
    have hcard_pair : ({evenPole j, oddPole j} : Finset (Fin (2 ^ (k + 2)))).card ≤ 2 :=
      Finset.card_le_two
    exact hcard_eq ▸ (Finset.card_le_card hsub).trans hcard_pair
  have hdegIn : ∀ j : Fin (2 ^ (k + 1)),
      (Finset.univ.filter fun e : Fin crossList.length => poleSuper (origDst e) = j).card ≤ 2 := by
    intro j
    let S := Finset.univ.filter (fun e : Fin crossList.length => poleSuper (origDst e) = j)
    have hdst_inj : Function.Injective origDst := by
      intro e₁ e₂ h
      have h1 := (horigDst_eq e₁).1
      have h2 := (horigDst_eq e₂).1
      rw [h] at h1
      exact horig_inj (G.inj _ _ _ h1 h2)
    have hsub : S.image origDst ⊆ ({evenPole j, oddPole j} : Finset (Fin (2 ^ (k + 2)))) := by
      intro v hv
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨e, he, rfl⟩ := hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hdiv : (origDst e).val / 2 = j.val := congrArg Fin.val he
      rcases Nat.mod_two_eq_zero_or_one (origDst e).val with hmod | hmod
      · left; exact Fin.ext (by simp [evenPole]; omega)
      · right; exact Fin.ext (by simp [oddPole]; omega)
    have hcard_eq : (S.image origDst).card = S.card :=
      Finset.card_image_of_injective S hdst_inj
    have hcard_pair : ({evenPole j, oddPole j} : Finset (Fin (2 ^ (k + 2)))).card ≤ 2 :=
      Finset.card_le_two
    exact hcard_eq ▸ (Finset.card_le_card hsub).trans hcard_pair
  let C : DAG22 (2 ^ (k + 1)) :=
    { E := crossList.length
      src := fun e => poleSuper (origSrc e)
      dst := fun e => poleSuper (origDst e)
      lt := fun e => (horigDst_eq e).2
      degOut_le_two := hdegOut
      degIn_le_two := hdegIn }
  ⟨C, origSrc, horig_inj,
   fun e => ⟨rfl, origDst e, (horigDst_eq e).1, rfl, (horigDst_eq e).2⟩,
   fun u v hgu hlt => by
     have hmem : u ∈ crossList := (hcross_mem u).mpr ⟨v, hgu, hlt⟩
     obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
     exact ⟨⟨idx, hidx⟩, heq⟩⟩

private def chooseU1Mid {k : Nat} {C : DAG22 (2 ^ k)}
    (emb0 : U1Embedding k (C.colorSlice false))
    (emb1 : U1Embedding k (C.colorSlice true)) :
    (s : Bool) → (u v : Fin (2 ^ k)) → (C.colorSlice s).next u = some v → List (U1Int k)
  | false, u, v, h => emb0.mid u v h
  | true,  u, v, h => emb1.mid u v h

private theorem chooseU1Mid_valid {k : Nat} {C : DAG22 (2 ^ k)}
    (emb0 : U1Embedding k (C.colorSlice false))
    (emb1 : U1Embedding k (C.colorSlice true))
    (s : Bool) (u v : Fin (2 ^ k)) (h : (C.colorSlice s).next u = some v) :
    IsDirectedPath (U1Edge k) (.inl u :: (chooseU1Mid emb0 emb1 s u v h).map .inr ++ [.inl v]) := by
  cases s with
  | false => exact emb0.valid u v h
  | true => exact emb1.valid u v h

private theorem chooseU1Mid_disjoint {k : Nat} {C : DAG22 (2 ^ k)}
    (emb0 : U1Embedding k (C.colorSlice false))
    (emb1 : U1Embedding k (C.colorSlice true))
    (s₁ s₂ : Bool) (hs : s₁ = s₂) (u₁ v₁ u₂ v₂ : Fin (2 ^ k))
    (h₁ : (C.colorSlice s₁).next u₁ = some v₁) (h₂ : (C.colorSlice s₂).next u₂ = some v₂)
    (hne : u₁ ≠ u₂) (z : U1Int k)
    (hz1 : z ∈ chooseU1Mid emb0 emb1 s₁ u₁ v₁ h₁)
    (hz2 : z ∈ chooseU1Mid emb0 emb1 s₂ u₂ v₂ h₂) : False := by
  subst hs
  cases s₁ with
  | false => exact emb0.disjoint u₁ v₁ u₂ v₂ h₁ h₂ hne z hz1 hz2
  | true => exact emb1.disjoint u₁ v₁ u₂ v₂ h₁ h₂ hne z hz1 hz2

private theorem u1_superpole_cross_path {k : Nat} (s : Bool) (u v : Fin (2 ^ (k + 2)))
    (ms : List (U1Int (k + 1)))
    (hsub : IsDirectedPath (U1Edge (k + 1)) (.inl (poleSuper u) :: ms.map .inr ++ [.inl (poleSuper v)])) :
    let j₁ := poleSuper u
    let j₂ := poleSuper v
    let outNode : SPNode := if s then .out1 else .out0
    let inNode : SPNode := if s then .in1 else .in0
    let pref : List (U1Int (k + 2)) :=
      if u.val % 2 == 0 then [.sp j₁ .p0Out, .sp j₁ .z0, .sp j₁ outNode]
      else [.sp j₁ .z1, .sp j₁ outNode]
    let suff : List (U1Int (k + 2)) :=
      if v.val % 2 == 0 then [.sp j₂ inNode, .sp j₂ .p0In]
      else [.sp j₂ inNode, .sp j₂ .y1, .sp j₂ .p1In]
    IsDirectedPath (U1Edge (k + 2))
      (Sum.inl u :: (pref ++ ms.map (U1Int.copy s) ++ suff).map Sum.inr ++ [Sum.inl v]) := by
  intro j₁ j₂ outNode inNode pref suff
  have hlifted := lift_u1_interior_path s j₁ j₂ ms hsub
  have hsuff : IsDirectedPath (U1Edge (k + 2))
      (Sum.inr (U1Int.sp j₂ inNode) ::
        ((if v.val % 2 == 0 then [U1Int.sp j₂ .p0In] else [U1Int.sp j₂ .y1, U1Int.sp j₂ .p1In]).map Sum.inr ++
          [Sum.inl v])) := by
    by_cases hvev : v.val % 2 = 0
    · simp only [beq_iff_eq, hvev, ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      refine ⟨?_, ?_, trivial⟩
      · cases s
        · left; simp [u1Parents, u1IntParents, inNode]
        · right; simp [u1Parents, u1IntParents, inNode]
      · left; simp [u1Parents, u1PoleParent, hvev, j₂]
    · simp only [beq_iff_eq, hvev, ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      refine ⟨?_, ?_, ?_, trivial⟩
      · cases s
        · left; simp [u1Parents, u1IntParents, inNode]
        · right; simp [u1Parents, u1IntParents, inNode]
      · left; simp [u1Parents, u1IntParents]
      · left; simp [u1Parents, u1PoleParent, hvev, j₂]
  have hmid_suff : IsDirectedPath (U1Edge (k + 2))
      (Sum.inr (U1Int.sp j₁ outNode) ::
        ((ms.map (U1Int.copy s)).map Sum.inr ++ (suff.map Sum.inr ++ [Sum.inl v]))) := by
    have hlifted' : IsDirectedPath (U1Edge (k + 2))
        ((Sum.inr (U1Int.sp j₁ outNode) :: (ms.map (U1Int.copy s)).map Sum.inr) ++
          [Sum.inr (U1Int.sp j₂ inNode)]) := hlifted
    have hcat := isDirectedPath_append
      ((Sum.inr (U1Int.sp j₁ outNode) : U1Vert (k + 2)) :: (ms.map (U1Int.copy s)).map Sum.inr)
      ((if v.val % 2 == 0 then [U1Int.sp j₂ .p0In] else [U1Int.sp j₂ .y1, U1Int.sp j₂ .p1In]).map Sum.inr ++
        [Sum.inl v])
      hlifted' hsuff
    have hsuff_eq : suff.map Sum.inr ++ [Sum.inl v] =
        Sum.inr (U1Int.sp j₂ inNode) ::
          ((if v.val % 2 == 0 then [U1Int.sp j₂ .p0In] else [U1Int.sp j₂ .y1, U1Int.sp j₂ .p1In]).map Sum.inr ++
            [Sum.inl v]) := by
      by_cases hvev : v.val % 2 = 0 <;> simp [suff, hvev]
    rw [hsuff_eq]
    simpa [List.cons_append, List.append_assoc] using hcat
  by_cases huev : u.val % 2 = 0
  · have hu_eq : u = evenPole j₁ := Fin.ext (by simp [evenPole, j₁, poleSuper]; omega)
    have hpref_eq : pref = [.sp j₁ .p0Out, .sp j₁ .z0, .sp j₁ outNode] := by simp [pref, huev]
    rw [hpref_eq]
    simp only [List.map_append, List.map_cons, List.cons_append, List.nil_append, List.append_assoc]
    refine ⟨?_, ?_, ?_, hmid_suff⟩
    · left; simp [u1Parents, u1IntParents, hu_eq]
    · left; simp [u1Parents, u1IntParents]
    · cases s <;> (left; simp [u1Parents, u1IntParents, outNode])
  · have hu_eq : u = oddPole j₁ := Fin.ext (by simp [oddPole, j₁, poleSuper]; omega)
    have hpref_eq : pref = [.sp j₁ .z1, .sp j₁ outNode] := by simp [pref, huev]
    rw [hpref_eq]
    simp only [List.map_append, List.map_cons, List.cons_append, List.nil_append, List.append_assoc]
    refine ⟨?_, ?_, hmid_suff⟩
    · left; simp [u1Parents, u1IntParents, hu_eq]
    · cases s <;> (right; simp [u1Parents, u1IntParents, outNode])

-- Inductive step of `u1_embeds_dag11` lifted out of recursion for fast kernel elaboration.
private noncomputable def u1EmbedStep (k : Nat) (G : DAG11 (2 ^ (k + 2)))
    (ih : ∀ H : DAG11 (2 ^ (k + 1)), U1Embedding (k + 1) H) : U1Embedding (k + 2) G := by
  classical
  let cdata := contractDAG11 G
  let C := cdata.val
  let origSrc := Classical.choose cdata.property
  have horig := Classical.choose_spec cdata.property
  obtain ⟨horig_inj, horig_edge, horig_surj⟩ := horig
  let col : Fin C.E → Bool := konigColor2 C.toBipartiteDeg2
  have hsplit := dag22_split_dag11 C
  let emb0 : U1Embedding (k + 1) (C.colorSlice false) := ih (C.colorSlice false)
  let emb1 : U1Embedding (k + 1) (C.colorSlice true) := ih (C.colorSlice true)
  let sideOf (u v : Fin (2 ^ (k + 2))) (h : G.next u = some v)
      (hlt : (poleSuper u).val < (poleSuper v).val) : Bool :=
    col (Classical.choose (horig_surj u v h hlt))
  have hside_slice : ∀ (u v : Fin (2 ^ (k + 2))) (h : G.next u = some v)
      (hlt : (poleSuper u).val < (poleSuper v).val),
      (C.colorSlice (sideOf u v h hlt)).next (poleSuper u) = some (poleSuper v) := by
    intro u v h hlt
    let e := Classical.choose (horig_surj u v h hlt)
    have he_src : origSrc e = u := Classical.choose_spec (horig_surj u v h hlt)
    obtain ⟨hsrc_e, v', hv', hdst_e, _⟩ := horig_edge e
    have hsrc_e' : poleSuper u = C.src e := by rw [← he_src]; exact hsrc_e
    have hv'' : G.next u = some v' := by rw [← he_src]; exact hv'
    have hv_eq : v' = v := Option.some.inj (hv''.symm.trans h)
    subst hv_eq
    have hs := hsplit.1 e
    rw [← hsrc_e', ← hdst_e] at hs
    exact hs
  let subMidOf (u v : Fin (2 ^ (k + 2))) (h : G.next u = some v)
      (hlt : (poleSuper u).val < (poleSuper v).val) : List (U1Int (k + 1)) :=
    chooseU1Mid emb0 emb1 (sideOf u v h hlt) (poleSuper u) (poleSuper v) (hside_slice u v h hlt)
  let buildMid (u v : Fin (2 ^ (k + 2))) (h : G.next u = some v) : List (U1Int (k + 2)) :=
    let j₁ := poleSuper u
    let j₂ := poleSuper v
    if hlt : j₁.val < j₂.val then
      let s := sideOf u v h hlt
      let outNode : SPNode := if s then .out1 else .out0
      let inNode : SPNode := if s then .in1 else .in0
      let pref : List (U1Int (k + 2)) :=
        if u.val % 2 == 0 then [.sp j₁ .p0Out, .sp j₁ .z0, .sp j₁ outNode]
        else [.sp j₁ .z1, .sp j₁ outNode]
      let suff : List (U1Int (k + 2)) :=
        if v.val % 2 == 0 then [.sp j₂ inNode, .sp j₂ .p0In]
        else [.sp j₂ inNode, .sp j₂ .y1, .sp j₂ .p1In]
      pref ++ (subMidOf u v h hlt).map (.copy s) ++ suff
    else
      [.sp j₁ .p0Out, .sp j₁ .p1In]
  have hsame_sp : ∀ (u v : Fin (2 ^ (k + 2))), G.next u = some v →
      ¬ ((poleSuper u).val < (poleSuper v).val) →
      poleSuper u = poleSuper v ∧ u = evenPole (poleSuper u) ∧ v = oddPole (poleSuper u) := by
    intro u v h hnot
    have huv := G.lt u v h
    have h1 : (poleSuper u).val = u.val / 2 := rfl
    have h2 : (poleSuper v).val = v.val / 2 := rfl
    have hsup_eq : (poleSuper u).val = (poleSuper v).val := by omega
    refine ⟨Fin.ext hsup_eq, Fin.ext (by simp [evenPole, poleSuper]; omega),
      Fin.ext (by simp [oddPole, poleSuper]; omega)⟩
  have hvalid : ∀ (u v : Fin (2 ^ (k + 2))) (h : G.next u = some v),
      IsDirectedPath (U1Edge (k + 2)) (.inl u :: (buildMid u v h).map .inr ++ [.inl v]) := by
    intro u v h
    dsimp only [buildMid]
    by_cases hlt : (poleSuper u).val < (poleSuper v).val
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact u1_superpole_cross_path (sideOf u v h hlt) u v (subMidOf u v h hlt)
        (chooseU1Mid_valid emb0 emb1 _ _ _ _)
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      obtain ⟨hsup, hu_eq, hv_eq⟩ := hsame_sp u v h hlt
      have hv_odd : v.val % 2 = 1 := by rw [hv_eq]; simp [oddPole]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      refine ⟨?_, ?_, ?_, trivial⟩
      · left; simp only [u1Parents, u1IntParents]; rw [← hu_eq]
      · right; simp [u1Parents, u1IntParents]
      · left; simp [u1Parents, u1PoleParent, hv_odd, hsup]
  have hdisj : ∀ (u₁ v₁ u₂ v₂ : Fin (2 ^ (k + 2)))
      (h₁ : G.next u₁ = some v₁) (h₂ : G.next u₂ = some v₂),
      u₁ ≠ u₂ → ∀ w ∈ buildMid u₁ v₁ h₁, w ∉ buildMid u₂ v₂ h₂ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne_u w hw1 hw2
    have hne_v : v₁ ≠ v₂ := fun hv => hne_u (G.inj u₁ u₂ v₁ h₁ (hv ▸ h₂))
    have hsp_disj_cross : ∀ (j : Fin (2 ^ (k + 1))) (nd : SPNode),
        .sp j nd ∈ buildMid u₁ v₁ h₁ → .sp j nd ∈ buildMid u₂ v₂ h₂ → False := by
      intro j nd hm1 hm2
      have hmem_sp : ∀ (u v : Fin (2 ^ (k + 2))) (h : G.next u = some v),
          .sp j nd ∈ buildMid u v h →
          match nd with
          | .p0Out => u = evenPole j
          | .z0 => u = evenPole j
          | .z1 => u = oddPole j
          | .p0In => v = evenPole j
          | .y1 => v = oddPole j
          | .p1In => v = oddPole j
          | .out0 => ∃ hlt : (poleSuper u).val < (poleSuper v).val,
              poleSuper u = j ∧ sideOf u v h hlt = false
          | .out1 => ∃ hlt : (poleSuper u).val < (poleSuper v).val,
              poleSuper u = j ∧ sideOf u v h hlt = true
          | .in0 => ∃ hlt : (poleSuper u).val < (poleSuper v).val,
              poleSuper v = j ∧ sideOf u v h hlt = false
          | .in1 => ∃ hlt : (poleSuper u).val < (poleSuper v).val,
              poleSuper v = j ∧ sideOf u v h hlt = true := by
        intro u v h hm
        dsimp only [buildMid] at hm
        by_cases hlt : (poleSuper u).val < (poleSuper v).val
        · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hm
          simp only [List.mem_append, List.mem_map] at hm
          rcases hm with (hp | ⟨_, _, hc⟩) | hsuf
          · by_cases huev : u.val % 2 = 0
            · simp only [beq_iff_eq, huev, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              have hu_even : u = evenPole (poleSuper u) := Fin.ext (by simp [evenPole, poleSuper]; omega)
              rcases hp with h0 | h1 | h2
              · cases h0; exact hu_even
              · cases h1; exact hu_even
              · cases hside : sideOf u v h hlt <;> rw [hside] at h2 <;>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> cases h2 <;>
                  exact ⟨hlt, rfl, hside⟩
            · simp only [beq_iff_eq, huev, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              have hu_odd : u = oddPole (poleSuper u) := Fin.ext (by simp [oddPole, poleSuper]; omega)
              rcases hp with h0 | h1
              · cases h0; exact hu_odd
              · cases hside : sideOf u v h hlt <;> rw [hside] at h1 <;>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;> cases h1 <;>
                  exact ⟨hlt, rfl, hside⟩
          · cases hc
          · by_cases hvev : v.val % 2 = 0
            · simp only [beq_iff_eq, hvev, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsuf
              have hv_even : v = evenPole (poleSuper v) := Fin.ext (by simp [evenPole, poleSuper]; omega)
              rcases hsuf with h0 | h1
              · cases hside : sideOf u v h hlt <;> rw [hside] at h0 <;>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h0 <;> cases h0 <;>
                  exact ⟨hlt, rfl, hside⟩
              · cases h1; exact hv_even
            · simp only [beq_iff_eq, hvev, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsuf
              have hv_odd : v = oddPole (poleSuper v) := Fin.ext (by simp [oddPole, poleSuper]; omega)
              rcases hsuf with h0 | h1 | h2
              · cases hside : sideOf u v h hlt <;> rw [hside] at h0 <;>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h0 <;> cases h0 <;>
                  exact ⟨hlt, rfl, hside⟩
              · cases h1; exact hv_odd
              · cases h2; exact hv_odd
        · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hm
          obtain ⟨_, hu_eq, hv_eq⟩ := hsame_sp u v h hlt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h0 | h1
          · cases h0; exact hu_eq
          · cases h1; exact hv_eq
      have c1 := hmem_sp u₁ v₁ h₁ hm1
      have c2 := hmem_sp u₂ v₂ h₂ hm2
      have hkonig := konig_bipartite_deg2_coloring C.toBipartiteDeg2
      cases nd with
      | p0Out => exact hne_u (c1.trans c2.symm)
      | z0 => exact hne_u (c1.trans c2.symm)
      | z1 => exact hne_u (c1.trans c2.symm)
      | p0In => exact hne_v (c1.trans c2.symm)
      | y1 => exact hne_v (c1.trans c2.symm)
      | p1In => exact hne_v (c1.trans c2.symm)
      | out0 =>
        obtain ⟨hlt1, hj1, hs1⟩ := c1
        obtain ⟨hlt2, hj2, hs2⟩ := c2
        let e₁ := Classical.choose (horig_surj u₁ v₁ h₁ hlt1)
        let e₂ := Classical.choose (horig_surj u₂ v₂ h₂ hlt2)
        have he1 : origSrc e₁ = u₁ := Classical.choose_spec (horig_surj u₁ v₁ h₁ hlt1)
        have he2 : origSrc e₂ = u₂ := Classical.choose_spec (horig_surj u₂ v₂ h₂ hlt2)
        have hne_e : e₁ ≠ e₂ := fun he => hne_u (by rw [← he1, he, he2])
        have hs1' : poleSuper u₁ = C.src e₁ := by rw [← he1]; exact (horig_edge e₁).1
        have hs2' : poleSuper u₂ = C.src e₂ := by rw [← he2]; exact (horig_edge e₂).1
        have hsrc_eq : C.src e₁ = C.src e₂ := by rw [← hs1', ← hs2', hj1, hj2]
        exact hkonig.1 e₁ e₂ hne_e hsrc_eq (hs1.trans hs2.symm)
      | out1 =>
        obtain ⟨hlt1, hj1, hs1⟩ := c1
        obtain ⟨hlt2, hj2, hs2⟩ := c2
        let e₁ := Classical.choose (horig_surj u₁ v₁ h₁ hlt1)
        let e₂ := Classical.choose (horig_surj u₂ v₂ h₂ hlt2)
        have he1 : origSrc e₁ = u₁ := Classical.choose_spec (horig_surj u₁ v₁ h₁ hlt1)
        have he2 : origSrc e₂ = u₂ := Classical.choose_spec (horig_surj u₂ v₂ h₂ hlt2)
        have hne_e : e₁ ≠ e₂ := fun he => hne_u (by rw [← he1, he, he2])
        have hs1' : poleSuper u₁ = C.src e₁ := by rw [← he1]; exact (horig_edge e₁).1
        have hs2' : poleSuper u₂ = C.src e₂ := by rw [← he2]; exact (horig_edge e₂).1
        have hsrc_eq : C.src e₁ = C.src e₂ := by rw [← hs1', ← hs2', hj1, hj2]
        exact hkonig.1 e₁ e₂ hne_e hsrc_eq (hs1.trans hs2.symm)
      | in0 =>
        obtain ⟨hlt1, hj1, hs1⟩ := c1
        obtain ⟨hlt2, hj2, hs2⟩ := c2
        let e₁ := Classical.choose (horig_surj u₁ v₁ h₁ hlt1)
        let e₂ := Classical.choose (horig_surj u₂ v₂ h₂ hlt2)
        have he1 : origSrc e₁ = u₁ := Classical.choose_spec (horig_surj u₁ v₁ h₁ hlt1)
        have he2 : origSrc e₂ = u₂ := Classical.choose_spec (horig_surj u₂ v₂ h₂ hlt2)
        have hne_e : e₁ ≠ e₂ := fun he => hne_u (by rw [← he1, he, he2])
        obtain ⟨_, v₁', hv₁', hdst1, _⟩ := horig_edge e₁
        obtain ⟨_, v₂', hv₂', hdst2, _⟩ := horig_edge e₂
        have hv1'' : G.next u₁ = some v₁' := by rw [← he1]; exact hv₁'
        have hv2'' : G.next u₂ = some v₂' := by rw [← he2]; exact hv₂'
        have hv1_eq : v₁' = v₁ := Option.some.inj (hv1''.symm.trans h₁)
        have hv2_eq : v₂' = v₂ := Option.some.inj (hv2''.symm.trans h₂)
        have hdst_eq : C.dst e₁ = C.dst e₂ := by
          rw [← hdst1, ← hdst2, hv1_eq, hv2_eq, hj1, hj2]
        exact hkonig.2 e₁ e₂ hne_e hdst_eq (hs1.trans hs2.symm)
      | in1 =>
        obtain ⟨hlt1, hj1, hs1⟩ := c1
        obtain ⟨hlt2, hj2, hs2⟩ := c2
        let e₁ := Classical.choose (horig_surj u₁ v₁ h₁ hlt1)
        let e₂ := Classical.choose (horig_surj u₂ v₂ h₂ hlt2)
        have he1 : origSrc e₁ = u₁ := Classical.choose_spec (horig_surj u₁ v₁ h₁ hlt1)
        have he2 : origSrc e₂ = u₂ := Classical.choose_spec (horig_surj u₂ v₂ h₂ hlt2)
        have hne_e : e₁ ≠ e₂ := fun he => hne_u (by rw [← he1, he, he2])
        obtain ⟨_, v₁', hv₁', hdst1, _⟩ := horig_edge e₁
        obtain ⟨_, v₂', hv₂', hdst2, _⟩ := horig_edge e₂
        have hv1'' : G.next u₁ = some v₁' := by rw [← he1]; exact hv₁'
        have hv2'' : G.next u₂ = some v₂' := by rw [← he2]; exact hv₂'
        have hv1_eq : v₁' = v₁ := Option.some.inj (hv1''.symm.trans h₁)
        have hv2_eq : v₂' = v₂ := Option.some.inj (hv2''.symm.trans h₂)
        have hdst_eq : C.dst e₁ = C.dst e₂ := by
          rw [← hdst1, ← hdst2, hv1_eq, hv2_eq, hj1, hj2]
        exact hkonig.2 e₁ e₂ hne_e hdst_eq (hs1.trans hs2.symm)
    cases w with
    | sp j nd => exact hsp_disj_cross j nd hw1 hw2
    | copy s z =>
      have hmem_copy : ∀ (u v : Fin (2 ^ (k + 2))) (h : G.next u = some v),
          .copy s z ∈ buildMid u v h →
          ∃ hlt : (poleSuper u).val < (poleSuper v).val,
            sideOf u v h hlt = s ∧ z ∈ subMidOf u v h hlt := by
        intro u v h hm
        dsimp only [buildMid] at hm
        by_cases hlt : (poleSuper u).val < (poleSuper v).val
        · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hm
          simp only [List.mem_append, List.mem_map] at hm
          rcases hm with (hp | ⟨z', hz', hceq⟩) | hsuf
          · by_cases huev : u.val % 2 = 0 <;> simp [huev] at hp
          · cases hceq
            exact ⟨hlt, rfl, hz'⟩
          · by_cases hvev : v.val % 2 = 0 <;> simp [hvev] at hsuf
        · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hm
          simp at hm
      obtain ⟨hlt1, hs1, hz1⟩ := hmem_copy u₁ v₁ h₁ hw1
      obtain ⟨hlt2, hs2, hz2⟩ := hmem_copy u₂ v₂ h₂ hw2
      have hne_sup : poleSuper u₁ ≠ poleSuper u₂ := by
        intro hsup_eq
        have hkonig := konig_bipartite_deg2_coloring C.toBipartiteDeg2
        let e₁ := Classical.choose (horig_surj u₁ v₁ h₁ hlt1)
        let e₂ := Classical.choose (horig_surj u₂ v₂ h₂ hlt2)
        have he1 : origSrc e₁ = u₁ := Classical.choose_spec (horig_surj u₁ v₁ h₁ hlt1)
        have he2 : origSrc e₂ = u₂ := Classical.choose_spec (horig_surj u₂ v₂ h₂ hlt2)
        have hne_e : e₁ ≠ e₂ := fun he => hne_u (by rw [← he1, he, he2])
        have hs1' : poleSuper u₁ = C.src e₁ := by rw [← he1]; exact (horig_edge e₁).1
        have hs2' : poleSuper u₂ = C.src e₂ := by rw [← he2]; exact (horig_edge e₂).1
        have hsrc_eq : C.src e₁ = C.src e₂ := by rw [← hs1', ← hs2', hsup_eq]
        exact hkonig.1 e₁ e₂ hne_e hsrc_eq (hs1.trans hs2.symm)
      exact chooseU1Mid_disjoint emb0 emb1 _ _ (hs1.trans hs2.symm) _ _ _ _ _ _ hne_sup z hz1 hz2
  exact { mid := buildMid, valid := hvalid, disjoint := hdisj }

/-- **Recursive Single-Copy Embedding Theorem (`u1_embeds_dag11`):**
every `G : DAG11 (2^k)` embeds into `U1 k` via strictly internal, pairwise vertex-disjoint paths. -/
noncomputable def u1_embeds_dag11 : (k : Nat) → (G : DAG11 (2 ^ k)) → U1Embedding k G
  | 0, G =>
      { mid := fun u v h => by
          have := G.lt u v h; have hu1 : u.val < 1 := u.isLt; have hv1 : v.val < 1 := v.isLt; omega
        valid := fun u v h => by
          have := G.lt u v h; have hu1 : u.val < 1 := u.isLt; have hv1 : v.val < 1 := v.isLt; omega
        disjoint := fun u v _ _ h _ => by
          have := G.lt u v h; have hu1 : u.val < 1 := u.isLt; have hv1 : v.val < 1 := v.isLt; omega }
  | 1, G =>
      { mid := fun _ _ _ => []
        valid := fun u v h => by
          have hlt := G.lt u v h
          have hu_lt : u.val < 2 := u.isLt
          have hv_lt : v.val < 2 := v.isLt
          have hu : u = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
          have hv : v = ⟨1, by decide⟩ := Fin.ext (by dsimp only; omega)
          subst hu; subst hv
          exact ⟨Or.inl (by simp [u1Parents, u1PoleParent]), trivial⟩
        disjoint := fun _ _ _ _ _ _ _ _ hw => by simp at hw }
  | k + 2, G => u1EmbedStep k G (u1_embeds_dag11 (k + 1))

/-- Full embedding certificate of a `DAG22 (2^k)` into `valiantEUG k` (`U2Vert k`). -/
structure EmbedsDAG22 (k : Nat) (G : DAG22 (2 ^ k)) where
  -- Copy assignment (`false` = copy 0 entering parent slot 1, `true` = copy 1 entering slot 2).
  side : Fin G.E → Bool
  -- Strictly internal vertex list in `U2Int k` for each edge `e`.
  mid : Fin G.E → List (U2Int k)
  -- Full directed path `[.inl (G.src e)] ++ (mid e).map .inr ++ [.inl (G.dst e)]` is valid in `U2Edge k`.
  valid : ∀ e : Fin G.E,
    IsDirectedPath (U2Edge k) (Sum.inl (G.src e) :: (mid e).map Sum.inr ++ [Sum.inl (G.dst e)])
  -- Every internal vertex on `mid e` belongs to copy `side e`.
  side_mem : ∀ (e : Fin G.E) (w : U2Int k), w ∈ mid e → w.1 = side e
  -- Last step of path `e` arrives at pole `G.dst e` via the `side e` parent slot of `u2Parents`.
  arrival_slot : ∀ e : Fin G.E,
    let lastVert : U2Vert k := ((mid e).getLast?.map Sum.inr).getD (Sum.inl (G.src e))
    (if side e then (u2Parents k (.inl (G.dst e))).2 else (u2Parents k (.inl (G.dst e))).1) =
      some lastVert
  -- Pairwise internal-vertex-disjointness: distinct edges share NO internal routing nodes.
  internal_disjoint : ∀ e₁ e₂ : Fin G.E, e₁ ≠ e₂ → ∀ w ∈ mid e₁, w ∉ mid e₂
  -- Pairwise directed-multiedge-disjointness in `valiantEUG k`: tagged by copy wire `side e`,
  -- distinct edges of `G` (even parallel multiedges at `k = 1`) use disjoint directed wires.
  wire_disjoint : ∀ e₁ e₂ : Fin G.E, e₁ ≠ e₂ →
    ∀ ed ∈ pathEdges ((Sum.inl (G.src e₁) : U2Vert k) :: (mid e₁).map Sum.inr ++ [Sum.inl (G.dst e₁)]),
      ed ∈ pathEdges ((Sum.inl (G.src e₂) : U2Vert k) :: (mid e₂).map Sum.inr ++ [Sum.inl (G.dst e₂)]) →
      side e₁ ≠ side e₂
  -- Pairwise simple-edge-disjointness whenever `2 ≤ k` or `G` has no parallel multiedges.
  edge_disjoint : (2 ≤ k ∨ ∀ e₁ e₂ : Fin G.E, G.src e₁ = G.src e₂ → G.dst e₁ = G.dst e₂ → e₁ = e₂) →
    ∀ e₁ e₂ : Fin G.E, e₁ ≠ e₂ →
    ∀ ed ∈ pathEdges ((Sum.inl (G.src e₁) : U2Vert k) :: (mid e₁).map Sum.inr ++ [Sum.inl (G.dst e₁)]),
      ed ∉ pathEdges ((Sum.inl (G.src e₂) : U2Vert k) :: (mid e₂).map Sum.inr ++ [Sum.inl (G.dst e₂)])

private theorem lift_u1_to_u2_path {k : Nat} (side : Bool) (u v : Fin (2 ^ k)) (ms : List (U1Int k))
    (h : IsDirectedPath (U1Edge k) (.inl u :: ms.map .inr ++ [.inl v])) :
    IsDirectedPath (U2Edge k) (.inl u :: (ms.map (fun w => (side, w))).map .inr ++ [.inl v]) := by
  have hrec : ∀ (a : U1Vert k) (l : List (U1Int k)),
      IsDirectedPath (U1Edge k) (a :: l.map .inr ++ [.inl v]) →
      IsDirectedPath (U2Edge k) (liftU1ToU2 side a :: (l.map (fun w => (side, w))).map .inr ++ [.inl v]) := by
    intro a l
    induction l generalizing a with
    | nil =>
      intro hp
      exact ⟨u1Edge_liftU2 side hp.1, trivial⟩
    | cons w ws ih =>
      intro hp
      simp only [List.map_cons, List.cons_append] at hp ⊢
      exact ⟨u1Edge_liftU2 side hp.1, ih (.inr w) hp.2⟩
  exact hrec (.inl u) ms h

private theorem last_edge_of_u1_path {k : Nat} (u v : Fin (2 ^ k)) (ms : List (U1Int k))
    (h : IsDirectedPath (U1Edge k) (.inl u :: ms.map .inr ++ [.inl v])) :
    u1PoleParent k v = some ((ms.getLast?.map .inr).getD (.inl u)) := by
  have hrec : ∀ (a : U1Vert k) (l : List (U1Int k)),
      IsDirectedPath (U1Edge k) (a :: l.map .inr ++ [.inl v]) →
      u1PoleParent k v = some ((l.getLast?.map .inr).getD a) := by
    intro a l
    induction l generalizing a with
    | nil =>
      intro hp
      rcases hp.1 with h1 | h2
      · exact h1
      · cases h2
    | cons w ws ih =>
      intro hp
      simp only [List.map_cons, List.cons_append] at hp
      have hsub := ih (.inr w) hp.2
      cases ws with
      | nil => exact hsub
      | cons w' ws' => exact hsub
  exact hrec (.inl u) ms h

private theorem mem_pathEdges_endpoints_or_mid {α β : Type} (u v : α) (ms : List β) (ed : (α ⊕ β) × (α ⊕ β))
    (h : ed ∈ pathEdges (.inl u :: ms.map .inr ++ [.inl v])) :
    (∃ w ∈ ms, ed.1 = .inr w ∨ ed.2 = .inr w) ∨ (ed = (.inl u, .inl v)) := by
  have hrec : ∀ (a : α ⊕ β) (l : List β),
      ed ∈ pathEdges (a :: l.map .inr ++ [.inl v]) →
      (∃ w ∈ l, ed.1 = .inr w ∨ ed.2 = .inr w) ∨ (l = [] ∧ ed = (a, .inl v)) := by
    intro a l
    induction l generalizing a with
    | nil =>
      intro hm
      simp only [List.map_nil, List.cons_append, List.nil_append, pathEdges,
        List.mem_singleton] at hm
      exact Or.inr ⟨rfl, hm⟩
    | cons w ws ih =>
      intro hm
      simp only [List.map_cons, List.cons_append, pathEdges, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · exact Or.inl ⟨w, List.mem_cons_self, Or.inr rfl⟩
      · rcases ih (.inr w) hrest with ⟨w', hw', hside⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨w', List.mem_cons_of_mem w hw', hside⟩
        · exact Or.inl ⟨w, List.mem_cons_self, Or.inl rfl⟩
  rcases hrec (.inl u) ms h with hmid | ⟨_, hed⟩
  · exact Or.inl hmid
  · exact Or.inr hed

private theorem getLast?_lift_u2 {k : Nat} (side : Bool) (u : Fin (2 ^ k)) (ms : List (U1Int k)) :
    ((ms.map (fun w => (side, w))).getLast?.map Sum.inr).getD (Sum.inl u) =
      liftU1ToU2 side ((ms.getLast?.map Sum.inr).getD (Sum.inl u)) := by
  rw [List.getLast?_map]
  cases ms.getLast? with
  | none => rfl
  | some z => rfl

/-- **Flagship Edge-Universality Embedding Theorem (`valiantEUG_embeds_every_dag22`):**
every topologically ordered fan-in-2, fan-out-2 DAG `G : DAG22 (2^k)` embeds into `valiantEUG k`
(`≤ 10 * k * 2^k` vertices) with pole-preserving vertex mapping and pairwise internal-vertex-disjoint
(hence strictly edge-disjoint) directed paths. -/
noncomputable def valiantEUG_embeds_every_dag22 (k : Nat) (G : DAG22 (2 ^ k)) :
    EmbedsDAG22 k G :=
  let col := konigColor2 G.toBipartiteDeg2
  have hkonig := konig_bipartite_deg2_coloring G.toBipartiteDeg2
  have hsplit := dag22_split_dag11 G
  let emb0 : U1Embedding k (G.colorSlice false) := u1_embeds_dag11 k (G.colorSlice false)
  let emb1 : U1Embedding k (G.colorSlice true) := u1_embeds_dag11 k (G.colorSlice true)
  let rawMid (e : Fin G.E) : List (U1Int k) :=
    chooseU1Mid emb0 emb1 (col e) (G.src e) (G.dst e) (hsplit.1 e)
  have hraw_valid : ∀ e : Fin G.E,
      IsDirectedPath (U1Edge k) (.inl (G.src e) :: (rawMid e).map .inr ++ [.inl (G.dst e)]) :=
    fun e => chooseU1Mid_valid emb0 emb1 (col e) (G.src e) (G.dst e) (hsplit.1 e)
  let midU2 (e : Fin G.E) : List (U2Int k) := (rawMid e).map (fun w => (col e, w))
  have hdisj_int : ∀ e₁ e₂ : Fin G.E, e₁ ≠ e₂ → ∀ w ∈ midU2 e₁, w ∉ midU2 e₂ := by
    intro e₁ e₂ hne w hw1 hw2
    simp only [midU2, List.mem_map] at hw1 hw2
    obtain ⟨z₁, hz₁, rfl⟩ := hw1
    obtain ⟨z₂, hz₂, heq⟩ := hw2
    have hcol : col e₁ = col e₂ := (Prod.mk.inj heq).1.symm
    have hz : z₁ = z₂ := (Prod.mk.inj heq).2.symm
    subst hz
    have hsrc_ne : G.src e₁ ≠ G.src e₂ := fun hs => hkonig.1 e₁ e₂ hne hs hcol
    exact chooseU1Mid_disjoint emb0 emb1 _ _ hcol _ _ _ _ _ _ hsrc_ne z₁ hz₁ hz₂
  have hwire_disj : ∀ e₁ e₂ : Fin G.E, e₁ ≠ e₂ →
      ∀ ed ∈ pathEdges ((Sum.inl (G.src e₁) : U2Vert k) :: (midU2 e₁).map Sum.inr ++ [Sum.inl (G.dst e₁)]),
        ed ∈ pathEdges ((Sum.inl (G.src e₂) : U2Vert k) :: (midU2 e₂).map Sum.inr ++ [Sum.inl (G.dst e₂)]) →
        col e₁ ≠ col e₂ := by
    intro e₁ e₂ hne ed hm1 hm2
    have hmem_src : ∀ (a b : Fin (2 ^ k)) (l : List (U2Int k)) (x : U2Int k) (y : U2Vert k),
        (Sum.inr x, y) ∈ pathEdges ((Sum.inl a : U2Vert k) :: l.map Sum.inr ++ [Sum.inl b]) → x ∈ l := by
      intro a b l x y
      have hgo : ∀ (s : U2Vert k) (ms : List (U2Int k)),
          (Sum.inr x, y) ∈ pathEdges (s :: ms.map Sum.inr ++ [Sum.inl b]) → s = Sum.inr x ∨ x ∈ ms := by
        intro s ms
        induction ms generalizing s with
        | nil => intro h; simp [pathEdges] at h; exact Or.inl h.1.symm
        | cons m ms ih =>
          intro h
          simp only [List.map_cons, List.cons_append, pathEdges, List.mem_cons] at h
          rcases h with heq | hrest
          · exact Or.inl (Prod.mk.inj heq).1.symm
          · rcases ih (Sum.inr m) hrest with heq | hmem
            · exact Or.inr (Sum.inr.inj heq ▸ List.mem_cons_self)
            · exact Or.inr (List.mem_cons_of_mem m hmem)
      intro h
      rcases hgo (Sum.inl a) l h with hc | hm
      · cases hc
      · exact hm
    have hmem_dst : ∀ (a b : Fin (2 ^ k)) (l : List (U2Int k)) (x : U2Vert k) (y : U2Int k),
        (x, Sum.inr y) ∈ pathEdges ((Sum.inl a : U2Vert k) :: l.map Sum.inr ++ [Sum.inl b]) → y ∈ l := by
      intro a b l x y
      have hgo : ∀ (s : U2Vert k) (ms : List (U2Int k)),
          (x, Sum.inr y) ∈ pathEdges (s :: ms.map Sum.inr ++ [Sum.inl b]) → y ∈ ms := by
        intro s ms
        induction ms generalizing s with
        | nil => intro h; simp [pathEdges] at h
        | cons m ms ih =>
          intro h
          simp only [List.map_cons, List.cons_append, pathEdges, List.mem_cons] at h
          rcases h with heq | hrest
          · exact Sum.inr.inj (Prod.mk.inj heq).2 ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem m (ih (Sum.inr m) hrest)
      exact hgo (Sum.inl a) l
    rcases mem_pathEdges_endpoints_or_mid (G.src e₁) (G.dst e₁) (midU2 e₁) ed hm1 with
      ⟨w₁, hw₁, hside1⟩ | hed1
    · rcases hside1 with h1 | h1
      · have h1' : (Sum.inr w₁, ed.2) ∈
            pathEdges ((Sum.inl (G.src e₂) : U2Vert k) :: (midU2 e₂).map Sum.inr ++ [Sum.inl (G.dst e₂)]) := by
          simpa [← h1] using hm2
        exact False.elim (hdisj_int e₁ e₂ hne w₁ hw₁ (hmem_src _ _ _ w₁ ed.2 h1'))
      · have h2' : (ed.1, Sum.inr w₁) ∈
            pathEdges ((Sum.inl (G.src e₂) : U2Vert k) :: (midU2 e₂).map Sum.inr ++ [Sum.inl (G.dst e₂)]) := by
          simpa [← h1] using hm2
        exact False.elim (hdisj_int e₁ e₂ hne w₁ hw₁ (hmem_dst _ _ _ ed.1 w₁ h2'))
    · rcases mem_pathEdges_endpoints_or_mid (G.src e₂) (G.dst e₂) (midU2 e₂) ed hm2 with
        ⟨_, _, hside2⟩ | hed2
      · rw [hed1] at hside2
        rcases hside2 with h2 | h2 <;> cases h2
      · have heq := hed1.symm.trans hed2
        have hsrc : G.src e₁ = G.src e₂ := Sum.inl.inj (Prod.mk.inj heq).1
        exact hkonig.1 e₁ e₂ hne hsrc
  have hedge_disj :
      (2 ≤ k ∨ ∀ e₁ e₂ : Fin G.E, G.src e₁ = G.src e₂ → G.dst e₁ = G.dst e₂ → e₁ = e₂) →
      ∀ e₁ e₂ : Fin G.E, e₁ ≠ e₂ →
      ∀ ed ∈ pathEdges ((Sum.inl (G.src e₁) : U2Vert k) :: (midU2 e₁).map Sum.inr ++ [Sum.inl (G.dst e₁)]),
        ed ∉ pathEdges ((Sum.inl (G.src e₂) : U2Vert k) :: (midU2 e₂).map Sum.inr ++ [Sum.inl (G.dst e₂)]) := by
    intro hcond e₁ e₂ hne ed hm1 hm2
    have hmem_src : ∀ (a b : Fin (2 ^ k)) (l : List (U2Int k)) (x : U2Int k) (y : U2Vert k),
        (Sum.inr x, y) ∈ pathEdges ((Sum.inl a : U2Vert k) :: l.map Sum.inr ++ [Sum.inl b]) → x ∈ l := by
      intro a b l x y
      have hgo : ∀ (s : U2Vert k) (ms : List (U2Int k)),
          (Sum.inr x, y) ∈ pathEdges (s :: ms.map Sum.inr ++ [Sum.inl b]) → s = Sum.inr x ∨ x ∈ ms := by
        intro s ms
        induction ms generalizing s with
        | nil => intro h; simp [pathEdges] at h; exact Or.inl h.1.symm
        | cons m ms ih =>
          intro h
          simp only [List.map_cons, List.cons_append, pathEdges, List.mem_cons] at h
          rcases h with heq | hrest
          · exact Or.inl (Prod.mk.inj heq).1.symm
          · rcases ih (Sum.inr m) hrest with heq | hmem
            · exact Or.inr (Sum.inr.inj heq ▸ List.mem_cons_self)
            · exact Or.inr (List.mem_cons_of_mem m hmem)
      intro h
      rcases hgo (Sum.inl a) l h with hc | hm
      · cases hc
      · exact hm
    have hmem_dst : ∀ (a b : Fin (2 ^ k)) (l : List (U2Int k)) (x : U2Vert k) (y : U2Int k),
        (x, Sum.inr y) ∈ pathEdges ((Sum.inl a : U2Vert k) :: l.map Sum.inr ++ [Sum.inl b]) → y ∈ l := by
      intro a b l x y
      have hgo : ∀ (s : U2Vert k) (ms : List (U2Int k)),
          (x, Sum.inr y) ∈ pathEdges (s :: ms.map Sum.inr ++ [Sum.inl b]) → y ∈ ms := by
        intro s ms
        induction ms generalizing s with
        | nil => intro h; simp [pathEdges] at h
        | cons m ms ih =>
          intro h
          simp only [List.map_cons, List.cons_append, pathEdges, List.mem_cons] at h
          rcases h with heq | hrest
          · exact Sum.inr.inj (Prod.mk.inj heq).2 ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem m (ih (Sum.inr m) hrest)
      exact hgo (Sum.inl a) l
    rcases mem_pathEdges_endpoints_or_mid (G.src e₁) (G.dst e₁) (midU2 e₁) ed hm1 with
      ⟨w₁, hw₁, hside1⟩ | hed1
    · rcases hside1 with h1 | h1
      · have h1' : (Sum.inr w₁, ed.2) ∈
            pathEdges ((Sum.inl (G.src e₂) : U2Vert k) :: (midU2 e₂).map Sum.inr ++ [Sum.inl (G.dst e₂)]) := by
          simpa [← h1] using hm2
        exact hdisj_int e₁ e₂ hne w₁ hw₁ (hmem_src _ _ _ w₁ ed.2 h1')
      · have h2' : (ed.1, Sum.inr w₁) ∈
            pathEdges ((Sum.inl (G.src e₂) : U2Vert k) :: (midU2 e₂).map Sum.inr ++ [Sum.inl (G.dst e₂)]) := by
          simpa [← h1] using hm2
        exact hdisj_int e₁ e₂ hne w₁ hw₁ (hmem_dst _ _ _ ed.1 w₁ h2')
    · rcases mem_pathEdges_endpoints_or_mid (G.src e₂) (G.dst e₂) (midU2 e₂) ed hm2 with
        ⟨_, _, hside2⟩ | hed2
      · rw [hed1] at hside2
        rcases hside2 with h2 | h2 <;> cases h2
      · rcases hcond with hk2 | hsimp
        · have hmem_edge : ∀ {α : Type} {R : α → α → Prop} {l : List α} {p : α × α},
              IsDirectedPath R l → p ∈ pathEdges l → R p.1 p.2 := by
            intro α R l p
            induction l with
            | nil => intro _ hp; simp [pathEdges] at hp
            | cons a rest ih =>
              cases rest with
              | nil => intro _ hp; simp [pathEdges] at hp
              | cons b rest' =>
                intro hdp hp
                simp only [pathEdges, List.mem_cons] at hp
                rcases hp with rfl | hrest
                · exact hdp.1
                · exact ih hdp.2 hrest
          have hpath1 := lift_u1_to_u2_path (col e₁) (G.src e₁) (G.dst e₁) (rawMid e₁) (hraw_valid e₁)
          have hedge := hmem_edge hpath1 hm1
          rw [hed1] at hedge
          rcases k with _ | _ | k'
          · omega
          · omega
          · simp only [U2Edge, u2Parents, u1PoleParent] at hedge
            rcases hedge with h1 | h2
            · split at h1 <;> simp [liftU1ToU2] at h1
            · split at h2 <;> simp [liftU1ToU2] at h2
        · have heq := hed1.symm.trans hed2
          exact hne (hsimp e₁ e₂ (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2))
  { side := col
    mid := midU2
    valid := fun e => lift_u1_to_u2_path (col e) (G.src e) (G.dst e) (rawMid e) (hraw_valid e)
    side_mem := fun e w hw => by
      simp only [midU2, List.mem_map] at hw
      obtain ⟨_, _, rfl⟩ := hw
      rfl
    arrival_slot := fun e => by
      have hlast := last_edge_of_u1_path (G.src e) (G.dst e) (rawMid e) (hraw_valid e)
      rw [getLast?_lift_u2 (col e) (G.src e) (rawMid e)]
      cases hc : col e with
      | false => simp [u2Parents, hlast]
      | true => simp [u2Parents, hlast]
    internal_disjoint := hdisj_int
    wire_disjoint := hwire_disj
    edge_disjoint := hedge_disj }

end PNP.Valiant76EdgeUniversalGraphCore
