/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS25CircuitDagBridgeCore
import PNP.KS25DagTrimmingCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log

/-!
# KS '25 Section 4–4.1: Base-`B` Normalization and Confidence Potential `C(z)`

This module formalizes Section 4 (preprocessing normalization, `Equations (8)–(10)`) and
Section 4.1 (`Equations (11)–(13)`, `Lemmas 4.1–4.5`) of Yael Tauman Kalai and Raghuvansh R.
Saxena, *Polynomial Size, Short-Circuit Resilient Circuits for `NC`* (*ITCS 2025*, LIPIcs
Vol. 325, Art. 90, `https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`,
`https://eccc.weizmann.ac.il/report/2025/013/`).

## Main Contents

1. **Explicit Even Base-`B` & Layer Normalization (`Section 4`, `Equations (8)–(10)`):**
   - Defines explicit even base `ksBase s = max 4 (2 * ((Nat.log 2 s + 2) / 2))` satisfying
     `4 ≤ ksBase s`, `ksBase s % 2 = 0`, and `Nat.log 2 s < ksBase s ≤ Nat.log 2 s + 4`.
   - Defines `NormalizedDagProtocol X Y O V B c` capturing `Equations (8)–(10)` with exact output
     depth `D = B ^ (c - 1)`, strict unit-step layering, Alice/Bob parity alternation, and degree-1
     dummy layers whenever `d(v) % B ∈ {0, 1}` or `D ≤ d(v) + 2` (for `d(v) < D`).
   - Constructs `pruneUnusedEdges` and `normalizeDagProtocol` transforming any rectangularly correct
     `DagProtocol` of size `s` and depth `< (Nat.log 2 s) ^ (c₀ - 1)` (`2 ≤ c₀`) into a
     `NormalizedDagProtocol` with base `B = ksBase s`, exponent `c = c₀ + 2`, and size at most
     `(s ^ 2 + s + 1) * B ^ (c₀ + 1)`.
2. **Base-`B` Digits, Confidence Potential `C(z)`, & `Θ` (`Section 4.1`, `Lemmas 4.1–4.5`):**
   - Defines `zTrunc`, `zDigit`, `digitSum`, and `confC` (`Equations (11)–(12)`), proves the exact
     base-`B` scaling law `(c - 1) * confC B c (B * q) = (c ^ B - 1) * confC B c q`, and establishes
     `Lemma 4.1`, `Corollary 4.2`, `Lemma 4.3`, `Corollary 4.4`, and `Lemma 4.5`.
   - Defines `ksNabla` and integer floor `ksTheta` (`Equation (13)`), proving `c ^ c ≤ 4 * (c - 1) ^ c`,
     `1 ≤ ksTheta B c`, `4 * c * c ^ c * ksTheta B c < ksNabla B c * (c - 1) ^ c`, and
     `5 * ksNabla B c ≤ 150 * c * ksTheta B c` for all `4 ≤ B` and `2 ≤ c`.

## References

- Yael Tauman Kalai and Raghuvansh R. Saxena (2025), *Polynomial Size, Short-Circuit Resilient
  Circuits for `NC`*, *ITCS 2025*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18
  (`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.KS25ConfidencePotentialCore

open Classical
open scoped BigOperators
open PNP.KS25CircuitDagBridgeCore
open PNP.KS25DagTrimmingCore

/-! ## Section 1: Explicit Even Base-`B` and DAG-Protocol Layer Normalization (`Equations (8)–(10)`) -/

/-- Explicit even base `B(s) = max 4 (2 * ((⌊log_2 s⌋ + 2) / 2))` replacing informal `log s` in
KS '25 Section 4 so that `4 ≤ B`, `B` is even, and `⌊log_2 s⌋ < B ≤ ⌊log_2 s⌋ + 4`. -/
def ksBase (s : Nat) : Nat :=
  max 4 (2 * ((Nat.log 2 s + 2) / 2))

/-- Arithmetic specification of `ksBase s`: at least `4`, even, strictly above `Nat.log 2 s`, and
at most `Nat.log 2 s + 4`. -/
theorem ksBase_spec (s : Nat) :
    4 ≤ ksBase s ∧
    ksBase s % 2 = 0 ∧
    Nat.log 2 s < ksBase s ∧
    ksBase s ≤ Nat.log 2 s + 4 := by
  unfold ksBase
  omega

/-- Every reachable vertex in a `DagProtocol` has `heightFrom v ≤ depth`. -/
theorem reaches_rt_heightFrom_le_depth {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {v : V} (h : P.Reaches P.rt v) :
    P.heightFrom v ≤ P.depth := by
  rcases h with ⟨p, hne, hch, hhead, hlast⟩
  have h1 := P.heightFrom_last_add_length_le_head p hne hch
  rw [hhead, hlast] at h1
  unfold DagProtocol.depth
  omega

/-- If `(P.rect v).Nonempty`, then `v` is reachable from `P.rt` in `P`. -/
theorem reaches_rt_of_rect_nonempty {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) (hne : (P.rect v).Nonempty) :
    P.Reaches P.rt v := by
  by_cases hrt : v = P.rt
  · subst hrt
    exact P.reaches_refl P.rt
  · obtain ⟨⟨x, y⟩, hxy⟩ := hne
    have hx : x ∈ rectA (P.rect v) := ⟨y, hxy⟩
    obtain ⟨u, y', huv, hmem_u, _⟩ := P.observation_3_2_alice hrt hx
    have _ : P.rank u < P.rank v := P.strict_dag huv
    have hu_reach : P.Reaches P.rt u := reaches_rt_of_rect_nonempty P u ⟨(x, y'), hmem_u⟩
    rcases hu_reach with ⟨p, hp_ne, hp_ch, hp_head, hp_last⟩
    refine ⟨p ++ [v], List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil v []),
      P.isChain_append_cons p hp_ne v [] hp_ch (hp_last ▸ huv) trivial, ?_, by simp⟩
    rw [List.head_append_of_ne_nil hp_ne]
    exact hp_head
termination_by P.rank v

/-- Extract a default output value `o : O` from a maximum-rank sink of any `DagProtocol`. -/
noncomputable def defaultProtocolOut {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) : O :=
  let hex : ∃ v ∈ (Finset.univ : Finset V), ∀ w ∈ (Finset.univ : Finset V), P.rank w ≤ P.rank v :=
    Finset.exists_max_image Finset.univ P.rank ⟨P.rt, Finset.mem_univ P.rt⟩
  let vmax : V := Classical.choose hex
  have hmax : ∀ w : V, P.rank w ≤ P.rank vmax := fun w =>
    (Classical.choose_spec hex).2 w (Finset.mem_univ w)
  match hk : P.kind vmax with
  | .out o => o
  | .alice =>
      False.elim (by
        obtain ⟨w, hw⟩ := P.nonOut_has_out vmax (by simp [hk, DagNodeKind.isOut])
        exact Nat.not_lt.mpr (hmax w) (P.strict_dag hw))
  | .bob =>
      False.elim (by
        obtain ⟨w, hw⟩ := P.nonOut_has_out vmax (by simp [hk, DagNodeKind.isOut])
        exact Nat.not_lt.mpr (hmax w) (P.strict_dag hw))

/-- Normalized DAG-protocol satisfying KS '25 Section 4 `Equations (8)–(10)` with even base
`B ≥ 4`, exponent `c ≥ 2`, and output depth `D = B ^ (c - 1)`. -/
structure NormalizedDagProtocol (X Y O V : Type) [Fintype V] [DecidableEq V] (B c : Nat) where
  -- Underlying `DagProtocol`.
  proto : DagProtocol X Y O V
  -- Exact layer index `d(v) ∈ [0, B ^ (c - 1)]` of each vertex.
  d : V → Nat
  -- Base `B` is at least `4`.
  base_ge_four : 4 ≤ B
  -- Base `B` is even.
  base_even : B % 2 = 0
  -- Exponent `c` is at least `2`.
  c_ge_two : 2 ≤ c
  -- Every vertex has layer at most `B ^ (c - 1)`.
  d_le_top : ∀ v : V, d v ≤ B ^ (c - 1)
  -- Layer `0` consists exclusively of the root `proto.rt`.
  rt_layer : ∀ v : V, d v = 0 ↔ v = proto.rt
  -- Every vertex at layer `1` has an incoming edge from `proto.rt`.
  layer1_from_rt : ∀ v : V, d v = 1 → (proto.rt, v) ∈ proto.edges
  -- `Equation (8)` (Alice): `(u, v) ∈ E` with `u ∈ V_A` implies `(R_u)_B ⊆ (R_v)_B`.
  eq8_alice : ∀ {u v : V}, (u, v) ∈ proto.edges → proto.kind u = .alice →
    rectB (proto.rect u) ⊆ rectB (proto.rect v)
  -- `Equation (8)` (Bob): `(u, v) ∈ E` with `u ∈ V_B` implies `(R_u)_A ⊆ (R_v)_A`.
  eq8_bob : ∀ {u v : V}, (u, v) ∈ proto.edges → proto.kind u = .bob →
    rectA (proto.rect u) ⊆ rectA (proto.rect v)
  -- `Equation (9)` (unit-step edges): every edge increases `d` by `1`.
  eq9_step : ∀ {u v : V}, (u, v) ∈ proto.edges → d v = d u + 1
  -- `Equation (9)` (output sinks): `v ∈ V_O ↔ d(v) = B ^ (c - 1)`.
  eq9_out : ∀ v : V, (proto.kind v).isOut = true ↔ d v = B ^ (c - 1)
  -- `Equation (9)` (Bob parity): `v ∈ V_B ↔ d(v) % 2 = 1`.
  eq9_bob : ∀ v : V, proto.kind v = .bob ↔ d v % 2 = 1
  -- `Equation (10)` (degree-1 dummy layers): non-leaf vertices with `d(v) % B ∈ {0, 1}` or
  -- `d(v) ∈ {D - 2, D - 1}` have out-degree `1`.
  eq10_dummy : ∀ v : V, d v < B ^ (c - 1) →
    (d v % B = 0 ∨ d v % B = 1 ∨ B ^ (c - 1) ≤ d v + 2) →
    (proto.outNeighbors v).card = 1

/-- Top output layer `D = B ^ (c - 1)` of a `NormalizedDagProtocol`. -/
def NormalizedDagProtocol.topLayer {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (_N : NormalizedDagProtocol X Y O V B c) : Nat :=
  B ^ (c - 1)

/-- In a `NormalizedDagProtocol`, `4 ≤ B ^ (c - 1)` and `B ^ (c - 1)` is even (`Equation (9)`). -/
theorem NormalizedDagProtocol.topLayer_ge_four_and_even
    {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) :
    4 ≤ B ^ (c - 1) ∧ (B ^ (c - 1)) % 2 = 0 := by
  have hb : 4 ≤ B := N.base_ge_four
  have hc : 1 ≤ c - 1 := by have := N.c_ge_two; omega
  constructor
  · calc
      4 = 4 ^ 1 := by norm_num
      _ ≤ B ^ 1 := by simp [hb]
      _ ≤ B ^ (c - 1) := Nat.pow_le_pow_right (by omega) hc
  · cases hcm : c - 1 with
    | zero => omega
    | succ k =>
        rw [Nat.pow_succ, Nat.mul_mod, N.base_even, Nat.mul_zero, Nat.zero_mod]

/-- Non-output vertices (`d(v) < B ^ (c - 1)`) belong to `V_A` iff `d(v)` is even (`Equation (9)`). -/
theorem NormalizedDagProtocol.alice_iff_even
    {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {v : V} (hlt : N.d v < B ^ (c - 1)) :
    N.proto.kind v = .alice ↔ N.d v % 2 = 0 := by
  have hnot_out : (N.proto.kind v).isOut = false := by
    by_contra h
    have ht : (N.proto.kind v).isOut = true := Bool.not_eq_false _ |>.mp h
    exact Nat.ne_of_lt hlt ((N.eq9_out v).mp ht)
  have hbob := N.eq9_bob v
  cases hk : N.proto.kind v with
  | alice =>
      simp only [true_iff]
      have hnb : N.d v % 2 ≠ 1 := fun h1 => by
        have := hbob.mpr h1
        rw [hk] at this
        exact nomatch this
      omega
  | bob =>
      simp only [reduceCtorEq, false_iff]
      have h1 : N.d v % 2 = 1 := hbob.mp hk
      omega
  | out o =>
      simp [hk, DagNodeKind.isOut] at hnot_out

/-- In a `NormalizedDagProtocol`, `d(proto.rt) = 0` and `proto.kind proto.rt = .alice`. -/
theorem NormalizedDagProtocol.rt_d_and_kind
    {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) :
    N.d N.proto.rt = 0 ∧ N.proto.kind N.proto.rt = .alice := by
  have hd : N.d N.proto.rt = 0 := (N.rt_layer N.proto.rt).mpr rfl
  have htop : 4 ≤ B ^ (c - 1) := N.topLayer_ge_four_and_even.1
  have hk : N.proto.kind N.proto.rt = .alice :=
    (N.alice_iff_even (by omega)).mpr (by simp [hd])
  exact ⟨hd, hk⟩

/-- If a vertex `v` in a `NormalizedDagProtocol` has out-degree `1` and `(v, w) ∈ proto.edges`,
then `proto.rect v ⊆ proto.rect w`. -/
theorem NormalizedDagProtocol.rect_subset_of_outDeg_one
    {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {v w : V}
    (hcard : (N.proto.outNeighbors v).card = 1) (hvw : (v, w) ∈ N.proto.edges) :
    N.proto.rect v ⊆ N.proto.rect w := by
  intro ⟨x, y⟩ hxy
  have hnot_out : (N.proto.kind v).isOut = false := by
    cases hk : N.proto.kind v with
    | alice => rfl
    | bob => rfl
    | out o => exact absurd hvw (N.proto.out_no_out hk)
  have hmsg_edge : (v, N.proto.msg v x y) ∈ N.proto.edges :=
    N.proto.msg_mem_edges hnot_out x y
  have hw_mem : w ∈ N.proto.outNeighbors v := (N.proto.mem_outNeighbors).mpr hvw
  have hm_mem : N.proto.msg v x y ∈ N.proto.outNeighbors v :=
    (N.proto.mem_outNeighbors).mpr hmsg_edge
  have heq : N.proto.msg v x y = w :=
    Finset.card_le_one.mp (Nat.le_of_eq hcard) _ hm_mem _ hw_mem
  exact N.proto.step_mem_rect hvw hxy heq

/-- Layer `1` in a `NormalizedDagProtocol` contains at most one (in fact, a unique) vertex. -/
theorem NormalizedDagProtocol.layer1_unique
    {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {v₁ v₂ : V}
    (h₁ : N.d v₁ = 1) (h₂ : N.d v₂ = 1) :
    v₁ = v₂ := by
  have hrt_d : N.d N.proto.rt = 0 := N.rt_d_and_kind.1
  have htop : 4 ≤ B ^ (c - 1) := N.topLayer_ge_four_and_even.1
  have hcard : (N.proto.outNeighbors N.proto.rt).card = 1 :=
    N.eq10_dummy N.proto.rt (by omega) (Or.inl (by simp [hrt_d]))
  have hm₁ : v₁ ∈ N.proto.outNeighbors N.proto.rt :=
    (N.proto.mem_outNeighbors).mpr (N.layer1_from_rt v₁ h₁)
  have hm₂ : v₂ ∈ N.proto.outNeighbors N.proto.rt :=
    (N.proto.mem_outNeighbors).mpr (N.layer1_from_rt v₂ h₂)
  exact Finset.card_le_one.mp (Nat.le_of_eq hcard) _ hm₁ _ hm₂

/-- Every vertex `v` with `d(v) < 2` in a `NormalizedDagProtocol` has `proto.rect v = Set.univ`
(used in `Claim 4.15` of Section 4.3). -/
theorem NormalizedDagProtocol.rect_eq_univ_of_d_lt_two
    {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
    (N : NormalizedDagProtocol X Y O V B c) {v : V} (hv : N.d v < 2) :
    N.proto.rect v = Set.univ := by
  by_cases hd0 : N.d v = 0
  · rw [(N.rt_layer v).mp hd0]
    exact N.proto.rect_rt
  · have hd1 : N.d v = 1 := by omega
    have hrt_d : N.d N.proto.rt = 0 := N.rt_d_and_kind.1
    have htop : 4 ≤ B ^ (c - 1) := N.topLayer_ge_four_and_even.1
    have hcard : (N.proto.outNeighbors N.proto.rt).card = 1 :=
      N.eq10_dummy N.proto.rt (by omega) (Or.inl (by simp [hrt_d]))
    have hsub : N.proto.rect N.proto.rt ⊆ N.proto.rect v :=
      N.rect_subset_of_outDeg_one hcard (N.layer1_from_rt v hd1)
    rw [N.proto.rect_rt] at hsub
    exact Set.eq_univ_of_univ_subset hsub

/-- Predicate testing whether an edge `e = (u, v)` is traversed by at least one input pair in
`P.rect u` (or `P.rect u` is empty). -/
def isEdgeUsed {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (e : V × V) : Prop :=
  (P.rect e.1).Nonempty → ∃ p ∈ P.rect e.1, P.msg e.1 p.1 p.2 = e.2

/-- Pruned Alice message function on `P`: redirects inputs `x ∉ (R_v)_A` to a canonical witness
`x₀ ∈ (R_v)_A` whenever `R_v` is nonempty so all messages land in `isEdgeUsed` edges. -/
noncomputable def prunedMsgA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) (x : X) : V :=
  if hne : (P.rect v).Nonempty then
    if x ∈ rectA (P.rect v) then P.msgA v x else P.msgA v (Classical.choose hne).1
  else
    P.msgA v x

/-- Pruned Bob message function on `P`: redirects inputs `y ∉ (R_v)_B` to a canonical witness
`y₀ ∈ (R_v)_B` whenever `R_v` is nonempty so all messages land in `isEdgeUsed` edges. -/
noncomputable def prunedMsgB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) (y : Y) : V :=
  if hne : (P.rect v).Nonempty then
    if y ∈ rectB (P.rect v) then P.msgB v y else P.msgB v (Classical.choose hne).2
  else
    P.msgB v y

/-- One-shot unused-edge pruning (`Section 4`, `Equation (8)` preprocessing): eliminates every edge
`(u, v)` with `R_u ≠ ∅` that is never taken on `R_u`, leaving all vertex rectangles unchanged. -/
noncomputable def pruneUnusedEdges {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) : DagProtocol X Y O V where
  edges := P.edges.filter fun e => isEdgeUsed P e
  kind := P.kind
  rt := P.rt
  msgA := prunedMsgA P
  msgB := prunedMsgB P
  rank := P.rank
  strict_dag := fun huv => P.strict_dag (Finset.mem_filter.mp huv).1
  out_no_out := fun ho huv => P.out_no_out ho (Finset.mem_filter.mp huv).1
  nonOut_has_out := fun v hv => by
    by_cases hne : (P.rect v).Nonempty
    · let p₀ := Classical.choose hne
      have hp₀ : p₀ ∈ P.rect v := Classical.choose_spec hne
      refine ⟨P.msg v p₀.1 p₀.2, Finset.mem_filter.mpr ⟨P.msg_mem_edges hv p₀.1 p₀.2, ?_⟩⟩
      intro _; exact ⟨p₀, hp₀, rfl⟩
    · obtain ⟨w, hw⟩ := P.nonOut_has_out v hv
      exact ⟨w, Finset.mem_filter.mpr ⟨hw, fun h => absurd h hne⟩⟩
  msgA_mem := fun {v} x hk => by
    rw [Finset.mem_filter]
    unfold prunedMsgA
    split
    · next hne =>
        split
        · next hx =>
            refine ⟨P.msgA_mem x hk, fun _ => ?_⟩
            obtain ⟨y, hxy⟩ := hx
            exact ⟨(x, y), hxy, by simp [DagProtocol.msg, hk]⟩
        · have hp₀ : Classical.choose hne ∈ P.rect v := Classical.choose_spec hne
          refine ⟨P.msgA_mem (Classical.choose hne).1 hk, fun _ => ?_⟩
          exact ⟨Classical.choose hne, hp₀, by simp [DagProtocol.msg, hk]⟩
    · next hne =>
        exact ⟨P.msgA_mem x hk, fun h => absurd h hne⟩
  msgB_mem := fun {v} y hk => by
    rw [Finset.mem_filter]
    unfold prunedMsgB
    split
    · next hne =>
        split
        · next hy =>
            refine ⟨P.msgB_mem y hk, fun _ => ?_⟩
            obtain ⟨x, hxy⟩ := hy
            exact ⟨(x, y), hxy, by simp [DagProtocol.msg, hk]⟩
        · have hp₀ : Classical.choose hne ∈ P.rect v := Classical.choose_spec hne
          refine ⟨P.msgB_mem (Classical.choose hne).2 hk, fun _ => ?_⟩
          exact ⟨Classical.choose hne, hp₀, by simp [DagProtocol.msg, hk]⟩
    · next hne =>
        exact ⟨P.msgB_mem y hk, fun h => absurd h hne⟩

/-- On any `(x, y) ∈ P.rect v`, `(pruneUnusedEdges P).msg v x y = P.msg v x y`. -/
theorem pruneUnusedEdges_msg_eq_on_rect {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {v : V} {x : X} {y : Y} (hxy : (x, y) ∈ P.rect v) :
    (pruneUnusedEdges P).msg v x y = P.msg v x y := by
  have hne : (P.rect v).Nonempty := ⟨(x, y), hxy⟩
  have hproj := (P.mem_rect_iff_proj v x y).mp hxy
  unfold DagProtocol.msg pruneUnusedEdges prunedMsgA prunedMsgB
  cases hk : P.kind v with
  | alice => simp [hne, hproj.1]
  | bob => simp [hne, hproj.2]
  | out o => rfl


/-- Unfolding `DagProtocol.rect v` away from `P.rt` as a `rectClosure` over incoming edges. -/
theorem rect_eq_of_ne_rt {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {v : V} (hv : v ≠ P.rt) :
    P.rect v = rectClosure {p : X × Y | ∃ u : V,
      (u, v) ∈ P.edges ∧ p ∈ P.rect u ∧ P.msg u p.1 p.2 = v} := by
  have hdef : P.rect v = rectClosure {p : X × Y | ∃ u' : {w // w ∈ P.inNeighbors v},
      p ∈ P.rect u'.1 ∧ P.msg u'.1 p.1 p.2 = v} := by
    rw [DagProtocol.rect]
    simp [hv]
  rw [hdef]
  congr 1
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred, Subtype.exists, DagProtocol.mem_inNeighbors, exists_prop]

/-- `pruneUnusedEdges P` preserves every vertex rectangle `rect v` identically. -/
theorem pruneUnusedEdges_rect_eq {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) :
    (pruneUnusedEdges P).rect v = P.rect v := by
  by_cases hrt : v = P.rt
  · subst hrt
    change (pruneUnusedEdges P).rect (pruneUnusedEdges P).rt = P.rect P.rt
    simp
  · have hrt₁ : v ≠ (pruneUnusedEdges P).rt := hrt
    have hch : ∀ u : V, (u, v) ∈ P.edges → (pruneUnusedEdges P).rect u = P.rect u :=
      fun u huv => by
        have _ : P.rank u < P.rank v := P.strict_dag huv
        exact pruneUnusedEdges_rect_eq P u
    rw [rect_eq_of_ne_rt (pruneUnusedEdges P) hrt₁, rect_eq_of_ne_rt P hrt]
    congr 1
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred]
    constructor
    · rintro ⟨u, huv₁, hmem₁, hmsg₁⟩
      have huv : (u, v) ∈ P.edges := (Finset.mem_filter.mp huv₁).1
      have hmem : (x, y) ∈ P.rect u := (hch u huv) ▸ hmem₁
      rw [pruneUnusedEdges_msg_eq_on_rect P hmem] at hmsg₁
      exact ⟨u, huv, hmem, hmsg₁⟩
    · rintro ⟨u, huv, hmem, hmsg⟩
      have huv₁ : (u, v) ∈ (pruneUnusedEdges P).edges :=
        Finset.mem_filter.mpr ⟨huv, fun _ => ⟨(x, y), hmem, hmsg⟩⟩
      have hmem₁ : (x, y) ∈ (pruneUnusedEdges P).rect u := (hch u huv).symm ▸ hmem
      refine ⟨u, huv₁, hmem₁, ?_⟩
      rw [pruneUnusedEdges_msg_eq_on_rect P hmem]
      exact hmsg
termination_by P.rank v

/-- `pruneUnusedEdges P` satisfies `Equation (8)` (`eq8_alice` and `eq8_bob`), preserves `size` and
`RectangularCorrect`, and never increases `depth` or `maxOutDeg`. -/
theorem pruneUnusedEdges_spec {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) :
    (pruneUnusedEdges P).size = P.size ∧
    (pruneUnusedEdges P).depth ≤ P.depth ∧
    (pruneUnusedEdges P).maxOutDeg ≤ P.maxOutDeg ∧
    (∀ {u v : V}, (u, v) ∈ (pruneUnusedEdges P).edges → (pruneUnusedEdges P).kind u = .alice →
      rectB ((pruneUnusedEdges P).rect u) ⊆ rectB ((pruneUnusedEdges P).rect v)) ∧
    (∀ {u v : V}, (u, v) ∈ (pruneUnusedEdges P).edges → (pruneUnusedEdges P).kind u = .bob →
      rectA ((pruneUnusedEdges P).rect u) ⊆ rectA ((pruneUnusedEdges P).rect v)) ∧
    (∀ {S : SearchProblem X Y O},
      P.RectangularCorrect S → (pruneUnusedEdges P).RectangularCorrect S) := by
  let P₁ := pruneUnusedEdges P
  have hsub : P₁.edges ⊆ P.edges := Finset.filter_subset _ P.edges
  have hht : ∀ v : V, P₁.heightFrom v ≤ P.heightFrom v := by
    intro v
    induction hr : P.maxRank - P.rank v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      rw [DagProtocol.heightFrom]
      apply Finset.sup_le
      rintro ⟨w, hw⟩ _
      have hvw₁ : (v, w) ∈ P₁.edges := (P₁.mem_outNeighbors).mp hw
      have hvw : (v, w) ∈ P.edges := hsub hvw₁
      have hlt : P.maxRank - P.rank w < k := hr ▸ P.maxRank_sub_lt hvw
      exact Nat.le_trans (Nat.add_le_add_right (ih _ hlt w rfl) 1) (P.heightFrom_add_one_le hvw)
  refine ⟨rfl, hht P.rt, ?_, ?_, ?_, ?_⟩
  · unfold DagProtocol.maxOutDeg
    apply Finset.sup_le
    intro v _
    have ho : P₁.outNeighbors v ⊆ P.outNeighbors v := fun w hw =>
      (P.mem_outNeighbors).mpr (hsub ((P₁.mem_outNeighbors).mp hw))
    exact Nat.le_trans (Finset.card_le_card ho) (P.outDeg_le_maxOutDeg v)
  · intro u v huv₁ hk y ⟨x, hxy⟩
    have hxy_P : (x, y) ∈ P.rect u := (pruneUnusedEdges_rect_eq P u) ▸ hxy
    have hused : isEdgeUsed P (u, v) := (Finset.mem_filter.mp huv₁).2
    obtain ⟨⟨x₁, y₁⟩, hxy₁, hmsg₁⟩ := hused ⟨(x, y), hxy_P⟩
    have hpair : (x₁, y) ∈ P.rect u :=
      (P.mem_rect_iff_proj u x₁ y).mpr ⟨((P.mem_rect_iff_proj u x₁ y₁).mp hxy₁).1,
        ((P.mem_rect_iff_proj u x y).mp hxy_P).2⟩
    have hpair₁ : (x₁, y) ∈ P₁.rect u := (pruneUnusedEdges_rect_eq P u).symm ▸ hpair
    have hmsg_eq : P₁.msg u x₁ y = v := by
      rw [pruneUnusedEdges_msg_eq_on_rect P hpair]
      have hkP : P.kind u = .alice := hk
      simp only [DagProtocol.msg, hkP] at hmsg₁ ⊢
      exact hmsg₁
    exact ⟨x₁, P₁.step_mem_rect huv₁ hpair₁ hmsg_eq⟩
  · intro u v huv₁ hk x ⟨y, hxy⟩
    have hxy_P : (x, y) ∈ P.rect u := (pruneUnusedEdges_rect_eq P u) ▸ hxy
    have hused : isEdgeUsed P (u, v) := (Finset.mem_filter.mp huv₁).2
    obtain ⟨⟨x₁, y₁⟩, hxy₁, hmsg₁⟩ := hused ⟨(x, y), hxy_P⟩
    have hpair : (x, y₁) ∈ P.rect u :=
      (P.mem_rect_iff_proj u x y₁).mpr ⟨((P.mem_rect_iff_proj u x y).mp hxy_P).1,
        ((P.mem_rect_iff_proj u x₁ y₁).mp hxy₁).2⟩
    have hpair₁ : (x, y₁) ∈ P₁.rect u := (pruneUnusedEdges_rect_eq P u).symm ▸ hpair
    have hmsg_eq : P₁.msg u x y₁ = v := by
      rw [pruneUnusedEdges_msg_eq_on_rect P hpair]
      have hkP : P.kind u = .bob := hk
      simp only [DagProtocol.msg, hkP] at hmsg₁ ⊢
      exact hmsg₁
    exact ⟨y₁, P₁.step_mem_rect huv₁ hpair₁ hmsg_eq⟩
  · intro S hrc v o hv x y hmem
    exact hrc v o hv ((pruneUnusedEdges_rect_eq P v) ▸ hmem)

/-- Dummy-layer insertion map `φ_B(l) = B * (l / (B - 2)) + (l % (B - 2)) + 2`, skipping residue
classes `0` and `1` modulo even `B ≥ 4` while preserving parity (`φ_B(l) % 2 = l % 2`). -/
def padLayerMap (B l : Nat) : Nat :=
  B * (l / (B - 2)) + l % (B - 2) + 2

/-- Properties of `padLayerMap B` for even `4 ≤ B`: strict monotonicity, `2 ≤ padLayerMap B l`,
residue `padLayerMap B l % B ∈ [2, B - 1]`, parity preservation, and linear bound `≤ 2 * l + 2`. -/
theorem padLayerMap_spec {B : Nat} (hb : 4 ≤ B) (heven : B % 2 = 0) :
    (∀ {l₁ l₂ : Nat}, l₁ < l₂ → padLayerMap B l₁ < padLayerMap B l₂) ∧
    (∀ l : Nat, 2 ≤ padLayerMap B l) ∧
    (∀ l : Nat, padLayerMap B l % B ≠ 0 ∧ padLayerMap B l % B ≠ 1) ∧
    (∀ l : Nat, padLayerMap B l % 2 = l % 2) ∧
    (∀ l : Nat, padLayerMap B l ≤ 2 * l + 2) := by
  have hm_pos : 0 < B - 2 := by omega
  refine ⟨?_, fun l => by unfold padLayerMap; omega, ?_, ?_, ?_⟩
  · intro l₁ l₂ hlt
    unfold padLayerMap
    have hdiv_le : l₁ / (B - 2) ≤ l₂ / (B - 2) := Nat.div_le_div_right (Nat.le_of_lt hlt)
    have hd₁ : (B - 2) * (l₁ / (B - 2)) + l₁ % (B - 2) = l₁ := Nat.div_add_mod l₁ (B - 2)
    have hd₂ : (B - 2) * (l₂ / (B - 2)) + l₂ % (B - 2) = l₂ := Nat.div_add_mod l₂ (B - 2)
    by_cases heq : l₁ / (B - 2) = l₂ / (B - 2)
    · rw [heq] at hd₁ ⊢; omega
    · have hlt_div : l₁ / (B - 2) + 1 ≤ l₂ / (B - 2) := by omega
      have hmod₁ : l₁ % (B - 2) < B - 2 := Nat.mod_lt l₁ hm_pos
      have hmul : B * (l₁ / (B - 2) + 1) ≤ B * (l₂ / (B - 2)) := Nat.mul_le_mul_left B hlt_div
      have hexp : B * (l₁ / (B - 2) + 1) = B * (l₁ / (B - 2)) + B := by ring
      omega
  · intro l
    unfold padLayerMap
    have hmod_lt : l % (B - 2) < B - 2 := Nat.mod_lt l hm_pos
    have hlt_B : l % (B - 2) + 2 < B := by omega
    have hrew : B * (l / (B - 2)) + l % (B - 2) + 2 = (l % (B - 2) + 2) + B * (l / (B - 2)) := by
      omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_B]
    omega
  · intro l
    unfold padLayerMap
    have hd : (B - 2) * (l / (B - 2)) + l % (B - 2) = l := Nat.div_add_mod l (B - 2)
    have hbm_even : (B - 2) % 2 = 0 := by omega
    have h1 : (B * (l / (B - 2))) % 2 = 0 := by
      rw [Nat.mul_mod, heven, Nat.zero_mul, Nat.zero_mod]
    have h2 : ((B - 2) * (l / (B - 2))) % 2 = 0 := by
      rw [Nat.mul_mod, hbm_even, Nat.zero_mul, Nat.zero_mod]
    omega
  · intro l
    unfold padLayerMap
    have hd : (B - 2) * (l / (B - 2)) + l % (B - 2) = l := Nat.div_add_mod l (B - 2)
    have h2_le : 2 * (l / (B - 2)) ≤ (B - 2) * (l / (B - 2)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hrew : B * (l / (B - 2)) = (B - 2) * (l / (B - 2)) + 2 * (l / (B - 2)) := by
      have hB : (B - 2) + 2 = B := by omega
      calc
        B * (l / (B - 2)) = ((B - 2) + 2) * (l / (B - 2)) := by rw [hB]
        _ = (B - 2) * (l / (B - 2)) + 2 * (l / (B - 2)) := Nat.add_mul _ _ _
    omega

/-- Reachable vertices of `pruneUnusedEdges P₀` from `rt`. -/
abbrev NormAlive {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) : Type :=
  {v : V₀ // (pruneUnusedEdges P₀).Reaches (pruneUnusedEdges P₀).rt v}

/-- Pre-padding parity layer of a reachable vertex in `pruneUnusedEdges P₀`. -/
noncomputable def normParLayer {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) (u : NormAlive P₀) : Nat :=
  if (pruneUnusedEdges P₀).kind u.1 = .bob then
    2 * ((pruneUnusedEdges P₀).depth - (pruneUnusedEdges P₀).heightFrom u.1) + 1
  else
    2 * ((pruneUnusedEdges P₀).depth - (pruneUnusedEdges P₀).heightFrom u.1)

/-- Target normalized layer in `[2, D]` assigned to each reachable vertex of `pruneUnusedEdges P₀`,
where `B = ksBase P₀.size` and `D = B ^ (c₀ + 1)`. -/
noncomputable def normTargetLayer {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) (c₀ : Nat) (u : NormAlive P₀) : Nat :=
  if ((pruneUnusedEdges P₀).kind u.1).isOut then
    ksBase P₀.size ^ (c₀ + 1)
  else
    padLayerMap (ksBase P₀.size) (normParLayer P₀ u)

/-- Key properties of `normTargetLayer P₀ c₀` when `2 ≤ c₀` and
`P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1)`. -/
theorem normTargetLayer_spec {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1)) :
    (∀ u : NormAlive P₀,
      2 ≤ normTargetLayer P₀ c₀ u ∧ normTargetLayer P₀ c₀ u ≤ ksBase P₀.size ^ (c₀ + 1)) ∧
    (∀ u : NormAlive P₀,
      ((pruneUnusedEdges P₀).kind u.1).isOut = true ↔
        normTargetLayer P₀ c₀ u = ksBase P₀.size ^ (c₀ + 1)) ∧
    (∀ u : NormAlive P₀, ((pruneUnusedEdges P₀).kind u.1).isOut = false →
      normTargetLayer P₀ c₀ u + 3 ≤ ksBase P₀.size ^ (c₀ + 1) ∧
      normTargetLayer P₀ c₀ u % ksBase P₀.size ≠ 0 ∧
      normTargetLayer P₀ c₀ u % ksBase P₀.size ≠ 1 ∧
      ((pruneUnusedEdges P₀).kind u.1 = .bob ↔ normTargetLayer P₀ c₀ u % 2 = 1)) ∧
    (∀ u w : NormAlive P₀, (u.1, w.1) ∈ (pruneUnusedEdges P₀).edges →
      normTargetLayer P₀ c₀ u < normTargetLayer P₀ c₀ w) := by
  have ⟨hb4, hbeven, hlog_lt, _⟩ := ksBase_spec P₀.size
  have ⟨hmono, hge2, hmodB, hpar, hlin⟩ := padLayerMap_spec (B := ksBase P₀.size) hb4 hbeven
  have hd₁_le : (pruneUnusedEdges P₀).depth ≤ P₀.depth := (pruneUnusedEdges_spec P₀).2.1
  have hd₁_lt_B : (pruneUnusedEdges P₀).depth < ksBase P₀.size ^ (c₀ - 1) := by
    refine Nat.lt_of_le_of_lt hd₁_le (Nat.lt_of_lt_of_le hdepth ?_)
    exact Nat.pow_le_pow_left (Nat.le_of_lt hlog_lt) (c₀ - 1)
  have hBc₀_ge : 16 ≤ ksBase P₀.size ^ c₀ := by
    calc
      16 = 4 ^ 2 := by norm_num
      _ ≤ ksBase P₀.size ^ 2 := Nat.pow_le_pow_left hb4 2
      _ ≤ ksBase P₀.size ^ c₀ := Nat.pow_le_pow_right (by omega) hc₀
  have hD_ge_4Bc₀ : 4 * ksBase P₀.size ^ c₀ ≤ ksBase P₀.size ^ (c₀ + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm _ (ksBase P₀.size)]
    exact Nat.mul_le_mul_right _ hb4
  have hnonOut_bound : ∀ u : NormAlive P₀, ((pruneUnusedEdges P₀).kind u.1).isOut = false →
      padLayerMap (ksBase P₀.size) (normParLayer P₀ u) + 3 ≤ ksBase P₀.size ^ (c₀ + 1) := by
    intro u _
    have hpar_le : normParLayer P₀ u ≤ 2 * (pruneUnusedEdges P₀).depth + 1 := by
      unfold normParLayer
      have : (pruneUnusedEdges P₀).depth - (pruneUnusedEdges P₀).heightFrom u.1 ≤
          (pruneUnusedEdges P₀).depth := Nat.sub_le _ _
      split <;> omega
    have hpad_le : padLayerMap (ksBase P₀.size) (normParLayer P₀ u) ≤
        4 * ((pruneUnusedEdges P₀).depth + 1) := by
      have := hlin (normParLayer P₀ u)
      omega
    have h4_le_Bc₀ : 4 * ((pruneUnusedEdges P₀).depth + 1) ≤ ksBase P₀.size ^ c₀ := by
      have h1 : (pruneUnusedEdges P₀).depth + 1 ≤ ksBase P₀.size ^ (c₀ - 1) := by omega
      calc
        4 * ((pruneUnusedEdges P₀).depth + 1)
          ≤ ksBase P₀.size * ksBase P₀.size ^ (c₀ - 1) := Nat.mul_le_mul hb4 h1
        _ = ksBase P₀.size ^ (c₀ - 1 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ = ksBase P₀.size ^ c₀ := by congr 1; omega
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    by_cases ho : ((pruneUnusedEdges P₀).kind u.1).isOut = true
    · simp only [normTargetLayer, ho, ↓reduceIte]; omega
    · have hno : ((pruneUnusedEdges P₀).kind u.1).isOut = false := Bool.eq_false_iff.mpr ho
      have hbd := hnonOut_bound u hno
      simp only [normTargetLayer, hno, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hge2 _, by omega⟩
  · intro u
    by_cases ho : ((pruneUnusedEdges P₀).kind u.1).isOut = true
    · simp [normTargetLayer, ho]
    · have hno : ((pruneUnusedEdges P₀).kind u.1).isOut = false := Bool.eq_false_iff.mpr ho
      have hbd := hnonOut_bound u hno
      simp only [normTargetLayer, hno, Bool.false_eq_true, ↓reduceIte, false_iff]
      omega
  · intro u hno
    have hbd := hnonOut_bound u hno
    simp only [normTargetLayer, hno, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hbd, (hmodB _).1, (hmodB _).2, ?_⟩
    rw [hpar]
    unfold normParLayer
    split
    · next hbob => simp [hbob]
    · next hnbob => simp only [hnbob, false_iff]; omega
  · intro u w huw
    have hu_no : ((pruneUnusedEdges P₀).kind u.1).isOut = false := by
      cases hk : (pruneUnusedEdges P₀).kind u.1 with
      | alice => rfl
      | bob => rfl
      | out o => exact absurd huw ((pruneUnusedEdges P₀).out_no_out hk)
    have hu_bd := hnonOut_bound u hu_no
    by_cases hw_o : ((pruneUnusedEdges P₀).kind w.1).isOut = true
    · simp only [normTargetLayer, hu_no, hw_o, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hw_no : ((pruneUnusedEdges P₀).kind w.1).isOut = false := Bool.eq_false_iff.mpr hw_o
      simp only [normTargetLayer, hu_no, hw_no, Bool.false_eq_true, ↓reduceIte]
      apply hmono
      unfold normParLayer
      have hu_ht : (pruneUnusedEdges P₀).heightFrom u.1 ≤ (pruneUnusedEdges P₀).depth :=
        reaches_rt_heightFrom_le_depth (pruneUnusedEdges P₀) u.2
      have hstep : (pruneUnusedEdges P₀).heightFrom w.1 + 1 ≤
          (pruneUnusedEdges P₀).heightFrom u.1 :=
        (pruneUnusedEdges P₀).heightFrom_add_one_le huw
      split <;> split <;> omega

/-- Reachable edges of `pruneUnusedEdges P₀` connecting two `NormAlive` vertices. -/
abbrev NormAliveEdge {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) : Type :=
  {p : NormAlive P₀ × NormAlive P₀ // (p.1.1, p.2.1) ∈ (pruneUnusedEdges P₀).edges}

/-- Root `NormAlive` vertex of `pruneUnusedEdges P₀`. -/
noncomputable def normRtAlive {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) : NormAlive P₀ :=
  ⟨(pruneUnusedEdges P₀).rt, (pruneUnusedEdges P₀).reaches_refl _⟩

/-- Vertex set of `normalizeDagProtocol P₀ c₀`:
- `Sum.inl k`: root-chain dummy relay at layer `k < normTargetLayer P₀ c₀ rt`
- `Sum.inr (Sum.inl u)`: original reachable vertex `u : NormAlive P₀` at `normTargetLayer P₀ c₀ u`
- `Sum.inr (Sum.inr ⟨e, k⟩)`: edge-subdivision dummy relay `k` along edge `e`. -/
abbrev NormV {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) (c₀ : Nat) : Type :=
  Fin (normTargetLayer P₀ c₀ (normRtAlive P₀)) ⊕
    (NormAlive P₀ ⊕
      Sigma fun e : NormAliveEdge P₀ =>
        Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1))

/-- Layer index `d(z)` on `NormV P₀ c₀`. -/
noncomputable def normLayer {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) (c₀ : Nat) : NormV P₀ c₀ → Nat
  | Sum.inl k => k.val
  | Sum.inr (Sum.inl u) => normTargetLayer P₀ c₀ u
  | Sum.inr (Sum.inr ⟨e, k⟩) => normTargetLayer P₀ c₀ e.1.1 + 1 + k.val

/-- Successor of a root-chain vertex `Sum.inl k` in `NormV P₀ c₀`. -/
noncomputable def normNextRoot {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) (c₀ : Nat)
    (k : Fin (normTargetLayer P₀ c₀ (normRtAlive P₀))) : NormV P₀ c₀ :=
  if h : k.val + 1 < normTargetLayer P₀ c₀ (normRtAlive P₀) then
    Sum.inl ⟨k.val + 1, h⟩
  else
    Sum.inr (Sum.inl (normRtAlive P₀))

/-- First step along a `NormAliveEdge` `e` from `Sum.inr (Sum.inl e.1.1)`. -/
noncomputable def normFirstOnEdge {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) (c₀ : Nat) (e : NormAliveEdge P₀) : NormV P₀ c₀ :=
  if h : 0 < normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1 then
    Sum.inr (Sum.inr ⟨e, ⟨0, h⟩⟩)
  else
    Sum.inr (Sum.inl e.1.2)

/-- Successor of an edge-subdivision relay `⟨e, k⟩` in `NormV P₀ c₀`. -/
noncomputable def normNextRelay {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) (c₀ : Nat) (e : NormAliveEdge P₀)
    (k : Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1)) : NormV P₀ c₀ :=
  if h : k.val + 1 < normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1 then
    Sum.inr (Sum.inr ⟨e, ⟨k.val + 1, h⟩⟩)
  else
    Sum.inr (Sum.inl e.1.2)

/-- Extending `Reaches rt u` by one outgoing edge `(u, w)` yields `Reaches rt w`. -/
theorem reaches_step {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {u w : V} (hu : P.Reaches P.rt u) (huw : (u, w) ∈ P.edges) :
    P.Reaches P.rt w := by
  rcases hu with ⟨p, hne, hch, hhead, hlast⟩
  refine ⟨p ++ [w], List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil w []),
    P.isChain_append_cons p hne w [] hch (hlast ▸ huw) trivial, ?_, by simp⟩
  rw [List.head_append_of_ne_nil hne]
  exact hhead

/-- Pattern-matched directed edge relation on `NormV P₀ c₀` (avoiding `Finset.image` WHNF overhead). -/
def normHasEdge {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) (c₀ : Nat) : NormV P₀ c₀ → NormV P₀ c₀ → Prop
  | Sum.inl k, w => w = normNextRoot P₀ c₀ k
  | Sum.inr (Sum.inl u), w =>
      ∃ (v : NormAlive P₀) (huv : (u.1, v.1) ∈ (pruneUnusedEdges P₀).edges),
        w = normFirstOnEdge P₀ c₀ ⟨(u, v), huv⟩
  | Sum.inr (Sum.inr ⟨e, k⟩), w => w = normNextRelay P₀ c₀ e k

/-- Node kind map of `normRawProto P₀ c₀`. -/
noncomputable def normNodeKind {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) (c₀ : Nat) : NormV P₀ c₀ → DagNodeKind O
  | Sum.inl k => if k.val % 2 = 1 then .bob else .alice
  | Sum.inr (Sum.inl u) => (pruneUnusedEdges P₀).kind u.1
  | Sum.inr (Sum.inr ⟨e, k⟩) =>
      if (normTargetLayer P₀ c₀ e.1.1 + 1 + k.val) % 2 = 1 then .bob else .alice

/-- Every `normHasEdge` pair advances `normLayer` by exactly `1`. -/
theorem normHasEdge_step {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1))
    {z₁ z₂ : NormV P₀ c₀} (h : normHasEdge P₀ c₀ z₁ z₂) :
    normLayer P₀ c₀ z₂ = normLayer P₀ c₀ z₁ + 1 := by
  have hspec := normTargetLayer_spec P₀ hc₀ hdepth
  cases z₁ with
  | inl k =>
      subst h
      unfold normNextRoot
      split
      · simp [normLayer]
      · have hklt := k.isLt; simp only [normLayer]; omega
  | inr z₁' =>
      cases z₁' with
      | inl u =>
          rcases h with ⟨v, huv, rfl⟩
          have hlt := hspec.2.2.2 u v huv
          unfold normFirstOnEdge
          split
          · simp [normLayer]
          · next hnot => dsimp at hnot; simp only [normLayer]; omega
      | inr s =>
          rcases s with ⟨e, k⟩
          subst h
          have hlt := hspec.2.2.2 e.1.1 e.1.2 e.2
          unfold normNextRelay
          split
          · simp [normLayer]; omega
          · have hklt := k.isLt; simp only [normLayer]; omega

/-- Underlying normalized `DagProtocol` over `NormV P₀ c₀` before bundling into
`NormalizedDagProtocol`. -/
noncomputable def normRawProto {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1)) :
    DagProtocol X Y O (NormV P₀ c₀) where
  edges := Finset.univ.filter fun p => normHasEdge P₀ c₀ p.1 p.2
  kind := normNodeKind P₀ c₀
  rt := Sum.inl ⟨0, by have := ((normTargetLayer_spec P₀ hc₀ hdepth).1 (normRtAlive P₀)).1; omega⟩
  msgA := fun z x =>
    match z with
    | Sum.inl k => normNextRoot P₀ c₀ k
    | Sum.inr (Sum.inl u) =>
        if hk : (pruneUnusedEdges P₀).kind u.1 = .alice then
          let P₁ := pruneUnusedEdges P₀
          let w : NormAlive P₀ := ⟨P₁.msgA u.1 x, reaches_step P₁ u.2 (P₁.msgA_mem x hk)⟩
          normFirstOnEdge P₀ c₀ ⟨(u, w), P₁.msgA_mem x hk⟩
        else
          z
    | Sum.inr (Sum.inr ⟨e, k⟩) => normNextRelay P₀ c₀ e k
  msgB := fun z y =>
    match z with
    | Sum.inl k => normNextRoot P₀ c₀ k
    | Sum.inr (Sum.inl u) =>
        if hk : (pruneUnusedEdges P₀).kind u.1 = .bob then
          let P₁ := pruneUnusedEdges P₀
          let w : NormAlive P₀ := ⟨P₁.msgB u.1 y, reaches_step P₁ u.2 (P₁.msgB_mem y hk)⟩
          normFirstOnEdge P₀ c₀ ⟨(u, w), P₁.msgB_mem y hk⟩
        else
          z
    | Sum.inr (Sum.inr ⟨e, k⟩) => normNextRelay P₀ c₀ e k
  rank := normLayer P₀ c₀
  strict_dag := fun {u v} huv => by
    have h : normHasEdge P₀ c₀ u v := (Finset.mem_filter.mp huv).2
    have := normHasEdge_step P₀ hc₀ hdepth h
    omega
  out_no_out := fun {z₁ z₂ o} hko hmem => by
    have h := (Finset.mem_filter.mp hmem).2
    cases z₁ with
    | inl k => dsimp [normNodeKind] at hko; split at hko <;> exact nomatch hko
    | inr z₁' =>
        cases z₁' with
        | inl u =>
            rcases h with ⟨v, huv, _⟩
            exact (pruneUnusedEdges P₀).out_no_out hko huv
        | inr s => dsimp [normNodeKind] at hko; split at hko <;> exact nomatch hko
  nonOut_has_out := fun z hz => by
    cases z with
    | inl k =>
        exact ⟨normNextRoot P₀ c₀ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    | inr z' =>
        cases z' with
        | inl u =>
            obtain ⟨w₀, hw₀⟩ := (pruneUnusedEdges P₀).nonOut_has_out u.1 hz
            let v : NormAlive P₀ := ⟨w₀, reaches_step (pruneUnusedEdges P₀) u.2 hw₀⟩
            exact ⟨normFirstOnEdge P₀ c₀ ⟨(u, v), hw₀⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hw₀, rfl⟩⟩⟩
        | inr s =>
            rcases s with ⟨e, k⟩
            exact ⟨normNextRelay P₀ c₀ e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  msgA_mem := fun {z} x hk => by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases z with
    | inl k => rfl
    | inr z' =>
        cases z' with
        | inl u =>
            have hku : (pruneUnusedEdges P₀).kind u.1 = .alice := hk
            simp only [hku, ↓reduceDIte, normHasEdge]
            exact ⟨⟨(pruneUnusedEdges P₀).msgA u.1 x,
              reaches_step (pruneUnusedEdges P₀) u.2
                ((pruneUnusedEdges P₀).msgA_mem x hku)⟩,
              (pruneUnusedEdges P₀).msgA_mem x hku, rfl⟩
        | inr s => rcases s with ⟨e, k⟩; rfl
  msgB_mem := fun {z} y hk => by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases z with
    | inl k => rfl
    | inr z' =>
        cases z' with
        | inl u =>
            have hku : (pruneUnusedEdges P₀).kind u.1 = .bob := hk
            simp only [hku, ↓reduceDIte, normHasEdge]
            exact ⟨⟨(pruneUnusedEdges P₀).msgB u.1 y,
              reaches_step (pruneUnusedEdges P₀) u.2
                ((pruneUnusedEdges P₀).msgB_mem y hku)⟩,
              (pruneUnusedEdges P₀).msgB_mem y hku, rfl⟩
        | inr s => rcases s with ⟨e, k⟩; rfl

/-- Edge membership characterization for `normRawProto`. -/
@[simp] theorem mem_normRawProto_edges {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1))
    {z₁ z₂ : NormV P₀ c₀} :
    (z₁, z₂) ∈ (normRawProto P₀ hc₀ hdepth).edges ↔ normHasEdge P₀ c₀ z₁ z₂ := by
  simp [normRawProto]

/-- Message transition on a root-chain relay `Sum.inl k` in `normRawProto`. -/
theorem normRawProto_msg_root {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1))
    (k : Fin (normTargetLayer P₀ c₀ (normRtAlive P₀))) (x : X) (y : Y) :
    (normRawProto P₀ hc₀ hdepth).msg (Sum.inl k) x y = normNextRoot P₀ c₀ k := by
  unfold DagProtocol.msg
  change (match normNodeKind P₀ c₀ (Sum.inl k) with
    | .alice => normNextRoot P₀ c₀ k
    | .bob => normNextRoot P₀ c₀ k
    | .out _ => Sum.inl k) = normNextRoot P₀ c₀ k
  dsimp [normNodeKind]
  by_cases hodd : k.val % 2 = 1 <;> simp [hodd]

/-- Message transition on an edge-subdivision relay `Sum.inr (Sum.inr ⟨e, k⟩)` in `normRawProto`. -/
theorem normRawProto_msg_relay {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1))
    (e : NormAliveEdge P₀)
    (k : Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1))
    (x : X) (y : Y) :
    (normRawProto P₀ hc₀ hdepth).msg (Sum.inr (Sum.inr ⟨e, k⟩)) x y =
      normNextRelay P₀ c₀ e k := by
  unfold DagProtocol.msg
  change (match normNodeKind P₀ c₀ (Sum.inr (Sum.inr ⟨e, k⟩)) with
    | .alice => normNextRelay P₀ c₀ e k
    | .bob => normNextRelay P₀ c₀ e k
    | .out _ => Sum.inr (Sum.inr ⟨e, k⟩)) = normNextRelay P₀ c₀ e k
  dsimp [normNodeKind]
  by_cases hodd : (normTargetLayer P₀ c₀ e.1.1 + 1 + k.val) % 2 = 1 <;> simp [hodd]

/-- Message transition on an Alice original vertex `Sum.inr (Sum.inl u)` in `normRawProto`. -/
theorem normRawProto_msg_orig_alice {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1))
    (u : NormAlive P₀) (hk : (pruneUnusedEdges P₀).kind u.1 = .alice) (x : X) (y : Y) :
    (normRawProto P₀ hc₀ hdepth).msg (Sum.inr (Sum.inl u)) x y =
      normFirstOnEdge P₀ c₀ ⟨(u, ⟨(pruneUnusedEdges P₀).msgA u.1 x,
        reaches_step (pruneUnusedEdges P₀) u.2 ((pruneUnusedEdges P₀).msgA_mem x hk)⟩),
        (pruneUnusedEdges P₀).msgA_mem x hk⟩ := by
  unfold DagProtocol.msg
  have hkind : (normRawProto P₀ hc₀ hdepth).kind (Sum.inr (Sum.inl u)) = .alice := hk
  rw [hkind]
  change (if hk' : (pruneUnusedEdges P₀).kind u.1 = .alice then
    normFirstOnEdge P₀ c₀ ⟨(u, ⟨(pruneUnusedEdges P₀).msgA u.1 x,
      reaches_step (pruneUnusedEdges P₀) u.2 ((pruneUnusedEdges P₀).msgA_mem x hk')⟩),
      (pruneUnusedEdges P₀).msgA_mem x hk'⟩ else Sum.inr (Sum.inl u)) = _
  simp only [hk, ↓reduceDIte]

/-- Message transition on a Bob original vertex `Sum.inr (Sum.inl u)` in `normRawProto`. -/
theorem normRawProto_msg_orig_bob {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1))
    (u : NormAlive P₀) (hk : (pruneUnusedEdges P₀).kind u.1 = .bob) (x : X) (y : Y) :
    (normRawProto P₀ hc₀ hdepth).msg (Sum.inr (Sum.inl u)) x y =
      normFirstOnEdge P₀ c₀ ⟨(u, ⟨(pruneUnusedEdges P₀).msgB u.1 y,
        reaches_step (pruneUnusedEdges P₀) u.2 ((pruneUnusedEdges P₀).msgB_mem y hk)⟩),
        (pruneUnusedEdges P₀).msgB_mem y hk⟩ := by
  unfold DagProtocol.msg
  have hkind : (normRawProto P₀ hc₀ hdepth).kind (Sum.inr (Sum.inl u)) = .bob := hk
  rw [hkind]
  change (if hk' : (pruneUnusedEdges P₀).kind u.1 = .bob then
    normFirstOnEdge P₀ c₀ ⟨(u, ⟨(pruneUnusedEdges P₀).msgB u.1 y,
      reaches_step (pruneUnusedEdges P₀) u.2 ((pruneUnusedEdges P₀).msgB_mem y hk')⟩),
      (pruneUnusedEdges P₀).msgB_mem y hk'⟩ else Sum.inr (Sum.inl u)) = _
  simp only [hk, ↓reduceDIte]

/-- Exact rectangle characterization for every vertex of `normRawProto`. -/
theorem normRawProto_rect {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1)) :
    (∀ k : Fin (normTargetLayer P₀ c₀ (normRtAlive P₀)),
      (normRawProto P₀ hc₀ hdepth).rect (Sum.inl k) = Set.univ) ∧
    (∀ u : NormAlive P₀,
      (normRawProto P₀ hc₀ hdepth).rect (Sum.inr (Sum.inl u)) = (pruneUnusedEdges P₀).rect u.1) ∧
    (∀ (e : NormAliveEdge P₀)
      (k : Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1)),
      (normRawProto P₀ hc₀ hdepth).rect (Sum.inr (Sum.inr ⟨e, k⟩)) =
        {p : X × Y | p ∈ (pruneUnusedEdges P₀).rect e.1.1.1 ∧
          (pruneUnusedEdges P₀).msg e.1.1.1 p.1 p.2 = e.1.2.1}) := by
  have hspec := normTargetLayer_spec P₀ hc₀ hdepth
  have hrect_root : ∀ k : Fin (normTargetLayer P₀ c₀ (normRtAlive P₀)),
      (normRawProto P₀ hc₀ hdepth).rect (Sum.inl k) = Set.univ := by
    intro ⟨kval, hklt⟩
    induction kval with
    | zero => exact (normRawProto P₀ hc₀ hdepth).rect_rt
    | succ m ih =>
        have hm_lt : m < normTargetLayer P₀ c₀ (normRtAlive P₀) := by omega
        have hnext : normNextRoot P₀ c₀ ⟨m, hm_lt⟩ = Sum.inl ⟨m + 1, hklt⟩ := by
          simp [normNextRoot, hklt]
        have hedge : (Sum.inl ⟨m, hm_lt⟩, Sum.inl ⟨m + 1, hklt⟩) ∈
            (normRawProto P₀ hc₀ hdepth).edges := by
          rw [mem_normRawProto_edges]; exact hnext.symm
        apply Set.eq_univ_of_univ_subset
        intro ⟨x, y⟩ _
        have hmem_m : (x, y) ∈ (normRawProto P₀ hc₀ hdepth).rect (Sum.inl ⟨m, hm_lt⟩) := by
          rw [ih hm_lt]; trivial
        have hmsg_m : (normRawProto P₀ hc₀ hdepth).msg (Sum.inl ⟨m, hm_lt⟩) x y =
            Sum.inl ⟨m + 1, hklt⟩ := by
          rw [normRawProto_msg_root]; exact hnext
        exact (normRawProto P₀ hc₀ hdepth).step_mem_rect hedge hmem_m hmsg_m
  have hrect_orig_and_relay : ∀ (n : Nat) (z : NormV P₀ c₀), normLayer P₀ c₀ z = n →
      (∀ u : NormAlive P₀, z = Sum.inr (Sum.inl u) →
        (normRawProto P₀ hc₀ hdepth).rect z = (pruneUnusedEdges P₀).rect u.1) ∧
      (∀ (e : NormAliveEdge P₀)
        (k : Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1)),
        z = Sum.inr (Sum.inr ⟨e, k⟩) →
        (normRawProto P₀ hc₀ hdepth).rect z =
          {p : X × Y | p ∈ (pruneUnusedEdges P₀).rect e.1.1.1 ∧
            (pruneUnusedEdges P₀).msg e.1.1.1 p.1 p.2 = e.1.2.1}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hzn
      have hne_rt : ∀ z' : NormV P₀ c₀, 0 < normLayer P₀ c₀ z' →
          z' ≠ (normRawProto P₀ hc₀ hdepth).rt := by
        intro z' hpos heq
        rw [heq] at hpos
        simp [normRawProto, normLayer] at hpos
      constructor
      · intro u hzu
        subst hzu
        have hu_ge2 : 2 ≤ normLayer P₀ c₀ (Sum.inr (Sum.inl u)) := (hspec.1 u).1
        have hurt : (Sum.inr (Sum.inl u) : NormV P₀ c₀) ≠ (normRawProto P₀ hc₀ hdepth).rt :=
          hne_rt _ (by omega)
        by_cases h_is_rt : u.1 = (pruneUnusedEdges P₀).rt
        · have hu_eq : u = normRtAlive P₀ := Subtype.ext h_is_rt
          subst hu_eq
          dsimp only [normRtAlive]
          rw [(pruneUnusedEdges P₀).rect_rt]
          apply Set.eq_univ_of_univ_subset
          intro ⟨x, y⟩ _
          let klast : Fin (normTargetLayer P₀ c₀ (normRtAlive P₀)) :=
            ⟨normTargetLayer P₀ c₀ (normRtAlive P₀) - 1, by
              have := (hspec.1 (normRtAlive P₀)).1; omega⟩
          have hnext : normNextRoot P₀ c₀ klast = Sum.inr (Sum.inl (normRtAlive P₀)) := by
            unfold normNextRoot
            have hnot : ¬(klast.val + 1 < normTargetLayer P₀ c₀ (normRtAlive P₀)) := by
              dsimp [klast]; have := (hspec.1 (normRtAlive P₀)).1; omega
            simp [hnot]
          have hedge : (Sum.inl klast, Sum.inr (Sum.inl (normRtAlive P₀))) ∈
              (normRawProto P₀ hc₀ hdepth).edges := by
            rw [mem_normRawProto_edges]; exact hnext.symm
          have hmem_k : (x, y) ∈ (normRawProto P₀ hc₀ hdepth).rect (Sum.inl klast) := by
            rw [hrect_root klast]; trivial
          have hmsg_k : (normRawProto P₀ hc₀ hdepth).msg (Sum.inl klast) x y =
              Sum.inr (Sum.inl (normRtAlive P₀)) := by
            rw [normRawProto_msg_root]; exact hnext
          exact (normRawProto P₀ hc₀ hdepth).step_mem_rect hedge hmem_k hmsg_k
        · rw [rect_eq_of_ne_rt (normRawProto P₀ hc₀ hdepth) hurt,
            rect_eq_of_ne_rt (pruneUnusedEdges P₀) h_is_rt]
          congr 1
          ext ⟨x, y⟩
          simp only [Set.mem_ofPred]
          constructor
          · rintro ⟨zpred, hzpred_edge, hzpred_mem, hzpred_msg⟩
            rw [mem_normRawProto_edges] at hzpred_edge
            have hstep_z := normHasEdge_step P₀ hc₀ hdepth hzpred_edge
            have hzpred_lt : normLayer P₀ c₀ zpred < n := by omega
            cases zpred with
            | inl k =>
                dsimp [normHasEdge] at hzpred_edge
                unfold normNextRoot at hzpred_edge
                split at hzpred_edge
                · exact nomatch hzpred_edge
                · injection hzpred_edge with heq_u
                  injection heq_u with heq_rt
                  have hrt_val : u.1 = (pruneUnusedEdges P₀).rt := congrArg Subtype.val heq_rt
                  exact absurd hrt_val h_is_rt
            | inr zpred' =>
                cases zpred' with
                | inl upred =>
                    rcases hzpred_edge with ⟨vpred, huv_pred, htarget⟩
                    unfold normFirstOnEdge at htarget
                    split at htarget
                    · exact nomatch htarget
                    · injection htarget with heq_u
                      injection heq_u with heq_w
                      subst heq_w
                      have hrect_e := (ih _ hzpred_lt _ rfl).1 upred rfl
                      have hmem_e : (x, y) ∈ (pruneUnusedEdges P₀).rect upred.1 :=
                        hrect_e ▸ hzpred_mem
                      refine ⟨upred.1, huv_pred, hmem_e, ?_⟩
                      cases hk : (pruneUnusedEdges P₀).kind upred.1 with
                      | alice =>
                          rw [normRawProto_msg_orig_alice P₀ hc₀ hdepth upred hk] at hzpred_msg
                          unfold normFirstOnEdge at hzpred_msg
                          split at hzpred_msg
                          · exact nomatch hzpred_msg
                          · injection hzpred_msg with h1
                            injection h1 with h2
                            have h3 : (pruneUnusedEdges P₀).msgA upred.1 x = u.1 := congrArg Subtype.val h2
                            simp [DagProtocol.msg, hk, h3]
                      | bob =>
                          rw [normRawProto_msg_orig_bob P₀ hc₀ hdepth upred hk] at hzpred_msg
                          unfold normFirstOnEdge at hzpred_msg
                          split at hzpred_msg
                          · exact nomatch hzpred_msg
                          · injection hzpred_msg with h1
                            injection h1 with h2
                            have h3 : (pruneUnusedEdges P₀).msgB upred.1 y = u.1 := congrArg Subtype.val h2
                            simp [DagProtocol.msg, hk, h3]
                      | out o => exact absurd huv_pred ((pruneUnusedEdges P₀).out_no_out hk)
                | inr spred =>
                    rcases spred with ⟨e, k⟩
                    dsimp [normHasEdge] at hzpred_edge
                    unfold normNextRelay at hzpred_edge
                    split at hzpred_edge
                    · exact nomatch hzpred_edge
                    · injection hzpred_edge with heq_u
                      injection heq_u with heq_w
                      have hrect_r := (ih _ hzpred_lt _ rfl).2 e k rfl
                      rw [hrect_r] at hzpred_mem
                      exact ⟨e.1.1.1, heq_w.symm ▸ e.2, hzpred_mem.1, heq_w.symm ▸ hzpred_mem.2⟩
          · rintro ⟨u₀, hu₀_edge, hu₀_mem, hu₀_msg⟩
            have hu₀_reach : (pruneUnusedEdges P₀).Reaches (pruneUnusedEdges P₀).rt u₀ :=
              reaches_rt_of_rect_nonempty (pruneUnusedEdges P₀) u₀ ⟨(x, y), hu₀_mem⟩
            let uAlive : NormAlive P₀ := ⟨u₀, hu₀_reach⟩
            let e : NormAliveEdge P₀ := ⟨(uAlive, u), hu₀_edge⟩
            by_cases hpos : 0 < normTargetLayer P₀ c₀ u - normTargetLayer P₀ c₀ uAlive - 1
            · let klast : Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1) :=
                ⟨normTargetLayer P₀ c₀ u - normTargetLayer P₀ c₀ uAlive - 2, by dsimp [e]; omega⟩
              have hnext : normNextRelay P₀ c₀ e klast = Sum.inr (Sum.inl u) := by
                unfold normNextRelay
                have hnot : ¬(klast.val + 1 <
                    normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1) := by
                  dsimp [klast, e]; omega
                simp only [hnot, ↓reduceDIte]; rfl
              have hed : normHasEdge P₀ c₀ (Sum.inr (Sum.inr ⟨e, klast⟩)) (Sum.inr (Sum.inl u)) :=
                hnext.symm
              have hlt_r : normLayer P₀ c₀ (Sum.inr (Sum.inr ⟨e, klast⟩)) < n := by
                have := normHasEdge_step P₀ hc₀ hdepth hed; omega
              have hrect_r := (ih _ hlt_r _ rfl).2 e klast rfl
              refine ⟨Sum.inr (Sum.inr ⟨e, klast⟩),
                (mem_normRawProto_edges P₀ hc₀ hdepth).mpr hed, ?_, ?_⟩
              · rw [hrect_r]; exact ⟨hu₀_mem, hu₀_msg⟩
              · rw [normRawProto_msg_relay]; exact hnext
            · have hfirst : normFirstOnEdge P₀ c₀ e = Sum.inr (Sum.inl u) := by
                unfold normFirstOnEdge; dsimp only [e]; simp only [hpos, ↓reduceDIte]
              have hed : normHasEdge P₀ c₀ (Sum.inr (Sum.inl uAlive)) (Sum.inr (Sum.inl u)) :=
                ⟨u, hu₀_edge, hfirst.symm⟩
              have hlt_s : normLayer P₀ c₀ (Sum.inr (Sum.inl uAlive)) < n := by
                have := normHasEdge_step P₀ hc₀ hdepth hed; omega
              have hrect_s := (ih _ hlt_s _ rfl).1 uAlive rfl
              refine ⟨Sum.inr (Sum.inl uAlive),
                (mem_normRawProto_edges P₀ hc₀ hdepth).mpr hed, hrect_s.symm ▸ hu₀_mem, ?_⟩
              cases hk : (pruneUnusedEdges P₀).kind u₀ with
              | alice =>
                  have hma : (pruneUnusedEdges P₀).msgA u₀ x = u.1 := by
                    simp only [DagProtocol.msg, hk] at hu₀_msg; exact hu₀_msg
                  rw [normRawProto_msg_orig_alice P₀ hc₀ hdepth uAlive hk]
                  have he_eq : (⟨(uAlive, ⟨(pruneUnusedEdges P₀).msgA u₀ x,
                      reaches_step (pruneUnusedEdges P₀) hu₀_reach
                        ((pruneUnusedEdges P₀).msgA_mem x hk)⟩),
                      (pruneUnusedEdges P₀).msgA_mem x hk⟩ : NormAliveEdge P₀) = e := by
                    ext1; ext1
                    · rfl
                    · exact Subtype.ext hma
                  rw [he_eq]; exact hfirst
              | bob =>
                  have hmb : (pruneUnusedEdges P₀).msgB u₀ y = u.1 := by
                    simp only [DagProtocol.msg, hk] at hu₀_msg; exact hu₀_msg
                  rw [normRawProto_msg_orig_bob P₀ hc₀ hdepth uAlive hk]
                  have he_eq : (⟨(uAlive, ⟨(pruneUnusedEdges P₀).msgB u₀ y,
                      reaches_step (pruneUnusedEdges P₀) hu₀_reach
                        ((pruneUnusedEdges P₀).msgB_mem y hk)⟩),
                      (pruneUnusedEdges P₀).msgB_mem y hk⟩ : NormAliveEdge P₀) = e := by
                    ext1; ext1
                    · rfl
                    · exact Subtype.ext hmb
                  rw [he_eq]; exact hfirst
              | out o => exact absurd hu₀_edge ((pruneUnusedEdges P₀).out_no_out hk)
      · intro e k hzr
        subst hzr
        let S_e : Set (X × Y) :=
          {p : X × Y | p ∈ (pruneUnusedEdges P₀).rect e.1.1.1 ∧
            (pruneUnusedEdges P₀).msg e.1.1.1 p.1 p.2 = e.1.2.1}
        have hS_rect : rectClosure S_e = S_e := by
          apply Set.Subset.antisymm
          · rintro ⟨x, y⟩ ⟨⟨y', hxy'_mem, hxy'_msg⟩, ⟨x', hx'y_mem, hx'y_msg⟩⟩
            have hxy_mem : (x, y) ∈ (pruneUnusedEdges P₀).rect e.1.1.1 :=
              ((pruneUnusedEdges P₀).mem_rect_iff_proj e.1.1.1 x y).mpr
                ⟨(((pruneUnusedEdges P₀).mem_rect_iff_proj e.1.1.1 x y').mp hxy'_mem).1,
                 (((pruneUnusedEdges P₀).mem_rect_iff_proj e.1.1.1 x' y).mp hx'y_mem).2⟩
            refine ⟨hxy_mem, ?_⟩
            cases hk : (pruneUnusedEdges P₀).kind e.1.1.1 with
            | alice => simp only [DagProtocol.msg, hk] at hxy'_msg ⊢; exact hxy'_msg
            | bob => simp only [DagProtocol.msg, hk] at hx'y_msg ⊢; exact hx'y_msg
            | out o => exact absurd e.2 ((pruneUnusedEdges P₀).out_no_out hk)
          · exact subset_rectClosure S_e
        have hr_ne_rt : (Sum.inr (Sum.inr ⟨e, k⟩) : NormV P₀ c₀) ≠
            (normRawProto P₀ hc₀ hdepth).rt := by
          apply hne_rt; simp only [normLayer]; omega
        rw [rect_eq_of_ne_rt (normRawProto P₀ hc₀ hdepth) hr_ne_rt]
        suffices hset : {p : X × Y | ∃ u : NormV P₀ c₀,
            (u, Sum.inr (Sum.inr ⟨e, k⟩)) ∈ (normRawProto P₀ hc₀ hdepth).edges ∧
              p ∈ (normRawProto P₀ hc₀ hdepth).rect u ∧
              (normRawProto P₀ hc₀ hdepth).msg u p.1 p.2 = Sum.inr (Sum.inr ⟨e, k⟩)} = S_e by
          rw [hset, hS_rect]
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred, mem_normRawProto_edges]
        by_cases hk0 : k.val = 0
        · have hfirst : normFirstOnEdge P₀ c₀ e = Sum.inr (Sum.inr ⟨e, k⟩) := by
            unfold normFirstOnEdge
            have hpos : 0 < normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1 :=
              Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
            simp only [hpos, ↓reduceDIte, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
            ext; exact hk0.symm
          have hed_0 : normHasEdge P₀ c₀ (Sum.inr (Sum.inl e.1.1)) (Sum.inr (Sum.inr ⟨e, k⟩)) :=
            ⟨e.1.2, e.2, hfirst.symm⟩
          have hlt_0 : normLayer P₀ c₀ (Sum.inr (Sum.inl e.1.1)) < n := by
            have := normHasEdge_step P₀ hc₀ hdepth hed_0; omega
          have hrect_0 := (ih _ hlt_0 _ rfl).1 e.1.1 rfl
          constructor
          · rintro ⟨zpred, hzpred_edge, hzpred_mem, hzpred_msg⟩
            cases zpred with
            | inl kr =>
                dsimp [normHasEdge] at hzpred_edge
                unfold normNextRoot at hzpred_edge
                split at hzpred_edge <;> exact nomatch hzpred_edge
            | inr zpred' =>
                cases zpred' with
                | inl upred =>
                    rcases hzpred_edge with ⟨vpred, huv_pred, htarget⟩
                    unfold normFirstOnEdge at htarget
                    split at htarget
                    · injection htarget with h1
                      injection h1 with h2
                      have he_eq : (⟨(upred, vpred), huv_pred⟩ : NormAliveEdge P₀) = e :=
                        (Sigma.mk.inj_iff.mp h2).1.symm
                      have hupred : upred = e.1.1 := congrArg (fun ed => ed.1.1) he_eq
                      subst hupred
                      have hmem_e : (x, y) ∈ (pruneUnusedEdges P₀).rect e.1.1.1 :=
                        hrect_0 ▸ hzpred_mem
                      refine ⟨hmem_e, ?_⟩
                      cases hk : (pruneUnusedEdges P₀).kind e.1.1.1 with
                      | alice =>
                          rw [normRawProto_msg_orig_alice P₀ hc₀ hdepth e.1.1 hk] at hzpred_msg
                          unfold normFirstOnEdge at hzpred_msg
                          split at hzpred_msg
                          · injection hzpred_msg with ha
                            injection ha with hb
                            have hc := (Sigma.mk.inj_iff.mp hb).1
                            have hd : (pruneUnusedEdges P₀).msgA e.1.1.1 x = e.1.2.1 :=
                              congrArg (fun ed : NormAliveEdge P₀ => ed.1.2.1) hc
                            simp [DagProtocol.msg, hk, hd]
                          · exact nomatch hzpred_msg
                      | bob =>
                          rw [normRawProto_msg_orig_bob P₀ hc₀ hdepth e.1.1 hk] at hzpred_msg
                          unfold normFirstOnEdge at hzpred_msg
                          split at hzpred_msg
                          · injection hzpred_msg with ha
                            injection ha with hb
                            have hc := (Sigma.mk.inj_iff.mp hb).1
                            have hd : (pruneUnusedEdges P₀).msgB e.1.1.1 y = e.1.2.1 :=
                              congrArg (fun ed : NormAliveEdge P₀ => ed.1.2.1) hc
                            simp [DagProtocol.msg, hk, hd]
                          · exact nomatch hzpred_msg
                      | out o => exact absurd e.2 ((pruneUnusedEdges P₀).out_no_out hk)
                    · exact nomatch htarget
                | inr spred =>
                    rcases spred with ⟨e', kr⟩
                    dsimp [normHasEdge] at hzpred_edge
                    unfold normNextRelay at hzpred_edge
                    split at hzpred_edge
                    · injection hzpred_edge with h1
                      injection h1 with h2
                      rcases Sigma.mk.inj_iff.mp h2.symm with ⟨rfl, hfin⟩
                      have hk_eq : kr.val + 1 = k.val := congrArg Fin.val (eq_of_heq hfin)
                      omega
                    · exact nomatch hzpred_edge
          · rintro ⟨hmem_e, hmsg_e⟩
            refine ⟨Sum.inr (Sum.inl e.1.1), hed_0, hrect_0.symm ▸ hmem_e, ?_⟩
            cases hk : (pruneUnusedEdges P₀).kind e.1.1.1 with
            | alice =>
                have hma : (pruneUnusedEdges P₀).msgA e.1.1.1 x = e.1.2.1 := by
                  simp only [DagProtocol.msg, hk] at hmsg_e; exact hmsg_e
                rw [normRawProto_msg_orig_alice P₀ hc₀ hdepth e.1.1 hk]
                have he_eq : (⟨(e.1.1, ⟨(pruneUnusedEdges P₀).msgA e.1.1.1 x,
                    reaches_step (pruneUnusedEdges P₀) e.1.1.2
                      ((pruneUnusedEdges P₀).msgA_mem x hk)⟩),
                    (pruneUnusedEdges P₀).msgA_mem x hk⟩ : NormAliveEdge P₀) = e := by
                  ext1; ext1
                  · rfl
                  · exact Subtype.ext hma
                rw [he_eq]; exact hfirst
            | bob =>
                have hmb : (pruneUnusedEdges P₀).msgB e.1.1.1 y = e.1.2.1 := by
                  simp only [DagProtocol.msg, hk] at hmsg_e; exact hmsg_e
                rw [normRawProto_msg_orig_bob P₀ hc₀ hdepth e.1.1 hk]
                have he_eq : (⟨(e.1.1, ⟨(pruneUnusedEdges P₀).msgB e.1.1.1 y,
                    reaches_step (pruneUnusedEdges P₀) e.1.1.2
                      ((pruneUnusedEdges P₀).msgB_mem y hk)⟩),
                    (pruneUnusedEdges P₀).msgB_mem y hk⟩ : NormAliveEdge P₀) = e := by
                  ext1; ext1
                  · rfl
                  · exact Subtype.ext hmb
                rw [he_eq]; exact hfirst
            | out o => exact absurd e.2 ((pruneUnusedEdges P₀).out_no_out hk)
        · let kprev : Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1) :=
            ⟨k.val - 1, by omega⟩
          have hnext_p : normNextRelay P₀ c₀ e kprev = Sum.inr (Sum.inr ⟨e, k⟩) := by
            unfold normNextRelay
            have hlt_p : kprev.val + 1 <
                normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1 := by
              dsimp [kprev]; omega
            simp only [hlt_p, ↓reduceDIte, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
            ext; dsimp [kprev]; omega
          have hed_p : normHasEdge P₀ c₀ (Sum.inr (Sum.inr ⟨e, kprev⟩))
              (Sum.inr (Sum.inr ⟨e, k⟩)) := hnext_p.symm
          have hlt_p : normLayer P₀ c₀ (Sum.inr (Sum.inr ⟨e, kprev⟩)) < n := by
            have := normHasEdge_step P₀ hc₀ hdepth hed_p; omega
          have hrect_p := (ih _ hlt_p _ rfl).2 e kprev rfl
          constructor
          · rintro ⟨zpred, hzpred_edge, hzpred_mem, _⟩
            cases zpred with
            | inl kr =>
                dsimp [normHasEdge] at hzpred_edge
                unfold normNextRoot at hzpred_edge
                split at hzpred_edge <;> exact nomatch hzpred_edge
            | inr zpred' =>
                cases zpred' with
                | inl upred =>
                    rcases hzpred_edge with ⟨vpred, huv_pred, htarget⟩
                    unfold normFirstOnEdge at htarget
                    split at htarget
                    · injection htarget with h1
                      injection h1 with h2
                      rcases Sigma.mk.inj_iff.mp h2.symm with ⟨rfl, hfin⟩
                      have hk_eq : 0 = k.val := congrArg Fin.val (eq_of_heq hfin)
                      omega
                    · exact nomatch htarget
                | inr spred =>
                    rcases spred with ⟨e', kr⟩
                    dsimp [normHasEdge] at hzpred_edge
                    unfold normNextRelay at hzpred_edge
                    split at hzpred_edge
                    · injection hzpred_edge with h1
                      injection h1 with h2
                      rcases Sigma.mk.inj_iff.mp h2.symm with ⟨rfl, hfin⟩
                      have hk_eq : kr = kprev := by
                        ext
                        have hval : kr.val + 1 = k.val := congrArg Fin.val (eq_of_heq hfin)
                        dsimp [kprev]; omega
                      subst hk_eq
                      rw [hrect_p] at hzpred_mem
                      exact hzpred_mem
                    · exact nomatch hzpred_edge
          · intro hS
            refine ⟨Sum.inr (Sum.inr ⟨e, kprev⟩), hed_p, hrect_p.symm ▸ hS, ?_⟩
            rw [normRawProto_msg_relay]; exact hnext_p
  exact ⟨hrect_root, fun u => (hrect_orig_and_relay _ _ rfl).1 u rfl,
    fun e k => (hrect_orig_and_relay _ _ rfl).2 e k rfl⟩

/-- Full preprocessing normalization (`[KS25-BASEB-NORM]`, KS '25 Section 4 `Equations (8)–(10)`):
transforms any `P₀ : DagProtocol X Y O V₀` with `2 ≤ c₀` and
`P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1)` into a `NormalizedDagProtocol` over `NormV P₀ c₀`
with base `B = ksBase P₀.size` and exponent `c = c₀ + 2`. -/
noncomputable def normalizeDagProtocol {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1)) :
    NormalizedDagProtocol X Y O (NormV P₀ c₀) (ksBase P₀.size) (c₀ + 2) where
  proto := normRawProto P₀ hc₀ hdepth
  d := normLayer P₀ c₀
  base_ge_four := (ksBase_spec P₀.size).1
  base_even := (ksBase_spec P₀.size).2.1
  c_ge_two := by omega
  d_le_top := fun z => by
    have hspec := normTargetLayer_spec P₀ hc₀ hdepth
    change normLayer P₀ c₀ z ≤ ksBase P₀.size ^ (c₀ + 1)
    cases z with
    | inl k =>
        have h1 := (hspec.1 (normRtAlive P₀)).2
        have h2 := k.isLt
        simp only [normLayer]; omega
    | inr z' =>
        cases z' with
        | inl u => exact (hspec.1 u).2
        | inr s =>
            have h1 := (hspec.1 s.1.1.2).2
            have h2 := s.2.isLt
            have h3 := hspec.2.2.2 s.1.1.1 s.1.1.2 s.1.2
            simp only [normLayer]; omega
  rt_layer := fun z => by
    have hspec := normTargetLayer_spec P₀ hc₀ hdepth
    cases z with
    | inl k =>
        simp only [normRawProto, normLayer, Sum.inl.injEq]
        exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    | inr z' =>
        cases z' with
        | inl u =>
            have h1 := (hspec.1 u).1
            simp only [normRawProto, normLayer, reduceCtorEq, iff_false]; omega
        | inr s =>
            have h1 := (hspec.1 s.1.1.1).1
            simp only [normRawProto, normLayer, reduceCtorEq, iff_false]; omega
  layer1_from_rt := fun z hz => by
    have hspec := normTargetLayer_spec P₀ hc₀ hdepth
    have hrt_ge2 : 2 ≤ normTargetLayer P₀ c₀ (normRtAlive P₀) := (hspec.1 (normRtAlive P₀)).1
    cases z with
    | inl k =>
        simp only [normLayer] at hz
        rw [mem_normRawProto_edges]
        change Sum.inl k = normNextRoot P₀ c₀ ⟨0, by omega⟩
        unfold normNextRoot
        split
        · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · next hnot => dsimp at hnot; omega
    | inr z' =>
        cases z' with
        | inl u => have h1 := (hspec.1 u).1; simp only [normLayer] at hz; omega
        | inr s => have h1 := (hspec.1 s.1.1.1).1; simp only [normLayer] at hz; omega
  eq8_alice := fun {z₁ z₂} huv hk => by
    have ⟨_, hrect_orig, hrect_relay⟩ := normRawProto_rect P₀ hc₀ hdepth
    have ⟨_, _, _, heq8A, _, _⟩ := pruneUnusedEdges_spec P₀
    have hed : normHasEdge P₀ c₀ z₁ z₂ := (mem_normRawProto_edges P₀ hc₀ hdepth).mp huv
    cases z₁ with
    | inl k =>
        subst hed
        intro y ⟨x, hxy⟩
        have hmsg' : (normRawProto P₀ hc₀ hdepth).msg (Sum.inl k) x y = normNextRoot P₀ c₀ k := by
          exact normRawProto_msg_root P₀ hc₀ hdepth k x y
        exact ⟨x, (normRawProto P₀ hc₀ hdepth).step_mem_rect huv hxy hmsg'⟩
    | inr z₁' =>
        cases z₁' with
        | inl u =>
            rcases hed with ⟨v, huv₁, rfl⟩
            have hku : (pruneUnusedEdges P₀).kind u.1 = .alice := hk
            let e : NormAliveEdge P₀ := ⟨(u, v), huv₁⟩
            change rectB ((normRawProto P₀ hc₀ hdepth).rect (Sum.inr (Sum.inl u))) ⊆
              rectB ((normRawProto P₀ hc₀ hdepth).rect (normFirstOnEdge P₀ c₀ e))
            unfold normFirstOnEdge
            split
            · next hpos =>
                rw [hrect_orig u, hrect_relay e ⟨0, hpos⟩]
                intro y ⟨x, hxy⟩
                have hxy_P₀ : (x, y) ∈ P₀.rect u.1 := (pruneUnusedEdges_rect_eq P₀ u.1) ▸ hxy
                have hused : isEdgeUsed P₀ (u.1, v.1) := (Finset.mem_filter.mp huv₁).2
                obtain ⟨⟨x₁, y₁⟩, hxy₁_P₀, hmsg₁_P₀⟩ := hused ⟨(x, y), hxy_P₀⟩
                have hxy₁ : (x₁, y₁) ∈ (pruneUnusedEdges P₀).rect u.1 :=
                  (pruneUnusedEdges_rect_eq P₀ u.1).symm ▸ hxy₁_P₀
                have hpair : (x₁, y) ∈ (pruneUnusedEdges P₀).rect u.1 :=
                  ((pruneUnusedEdges P₀).mem_rect_iff_proj _ x₁ y).mpr
                    ⟨(((pruneUnusedEdges P₀).mem_rect_iff_proj _ x₁ y₁).mp hxy₁).1,
                     (((pruneUnusedEdges P₀).mem_rect_iff_proj _ x y).mp hxy).2⟩
                have hmsg_x₁ : (pruneUnusedEdges P₀).msg u.1 x₁ y = v.1 := by
                  have hm₁ : (pruneUnusedEdges P₀).msg u.1 x₁ y₁ = v.1 := by
                    rw [pruneUnusedEdges_msg_eq_on_rect P₀ hxy₁_P₀]; exact hmsg₁_P₀
                  simp only [DagProtocol.msg, hku] at hm₁ ⊢
                  exact hm₁
                exact ⟨x₁, hpair, hmsg_x₁⟩
            · rw [hrect_orig u, hrect_orig v]
              exact heq8A huv₁ hku
        | inr s =>
            rcases s with ⟨e, k⟩
            subst hed
            intro y ⟨x, hxy⟩
            have hmsg' : (normRawProto P₀ hc₀ hdepth).msg (Sum.inr (Sum.inr ⟨e, k⟩)) x y =
                normNextRelay P₀ c₀ e k :=
              normRawProto_msg_relay P₀ hc₀ hdepth e k x y
            exact ⟨x, (normRawProto P₀ hc₀ hdepth).step_mem_rect huv hxy hmsg'⟩
  eq8_bob := fun {z₁ z₂} huv hk => by
    have ⟨_, hrect_orig, hrect_relay⟩ := normRawProto_rect P₀ hc₀ hdepth
    have ⟨_, _, _, _, heq8B, _⟩ := pruneUnusedEdges_spec P₀
    have hed : normHasEdge P₀ c₀ z₁ z₂ := (mem_normRawProto_edges P₀ hc₀ hdepth).mp huv
    cases z₁ with
    | inl k =>
        subst hed
        intro x ⟨y, hxy⟩
        have hmsg' : (normRawProto P₀ hc₀ hdepth).msg (Sum.inl k) x y = normNextRoot P₀ c₀ k := by
          exact normRawProto_msg_root P₀ hc₀ hdepth k x y
        exact ⟨y, (normRawProto P₀ hc₀ hdepth).step_mem_rect huv hxy hmsg'⟩
    | inr z₁' =>
        cases z₁' with
        | inl u =>
            rcases hed with ⟨v, huv₁, rfl⟩
            have hku : (pruneUnusedEdges P₀).kind u.1 = .bob := hk
            let e : NormAliveEdge P₀ := ⟨(u, v), huv₁⟩
            change rectA ((normRawProto P₀ hc₀ hdepth).rect (Sum.inr (Sum.inl u))) ⊆
              rectA ((normRawProto P₀ hc₀ hdepth).rect (normFirstOnEdge P₀ c₀ e))
            unfold normFirstOnEdge
            split
            · next hpos =>
                rw [hrect_orig u, hrect_relay e ⟨0, hpos⟩]
                intro x ⟨y, hxy⟩
                have hxy_P₀ : (x, y) ∈ P₀.rect u.1 := (pruneUnusedEdges_rect_eq P₀ u.1) ▸ hxy
                have hused : isEdgeUsed P₀ (u.1, v.1) := (Finset.mem_filter.mp huv₁).2
                obtain ⟨⟨x₁, y₁⟩, hxy₁_P₀, hmsg₁_P₀⟩ := hused ⟨(x, y), hxy_P₀⟩
                have hxy₁ : (x₁, y₁) ∈ (pruneUnusedEdges P₀).rect u.1 :=
                  (pruneUnusedEdges_rect_eq P₀ u.1).symm ▸ hxy₁_P₀
                have hpair : (x, y₁) ∈ (pruneUnusedEdges P₀).rect u.1 :=
                  ((pruneUnusedEdges P₀).mem_rect_iff_proj _ x y₁).mpr
                    ⟨(((pruneUnusedEdges P₀).mem_rect_iff_proj _ x y).mp hxy).1,
                     (((pruneUnusedEdges P₀).mem_rect_iff_proj _ x₁ y₁).mp hxy₁).2⟩
                have hmsg_y₁ : (pruneUnusedEdges P₀).msg u.1 x y₁ = v.1 := by
                  have hm₁ : (pruneUnusedEdges P₀).msg u.1 x₁ y₁ = v.1 := by
                    rw [pruneUnusedEdges_msg_eq_on_rect P₀ hxy₁_P₀]; exact hmsg₁_P₀
                  simp only [DagProtocol.msg, hku] at hm₁ ⊢
                  exact hm₁
                exact ⟨y₁, hpair, hmsg_y₁⟩
            · rw [hrect_orig u, hrect_orig v]
              exact heq8B huv₁ hku
        | inr s =>
            rcases s with ⟨e, k⟩
            subst hed
            intro x ⟨y, hxy⟩
            have hmsg' : (normRawProto P₀ hc₀ hdepth).msg (Sum.inr (Sum.inr ⟨e, k⟩)) x y =
                normNextRelay P₀ c₀ e k :=
              normRawProto_msg_relay P₀ hc₀ hdepth e k x y
            exact ⟨y, (normRawProto P₀ hc₀ hdepth).step_mem_rect huv hxy hmsg'⟩
  eq9_step := fun huv => normHasEdge_step P₀ hc₀ hdepth ((mem_normRawProto_edges P₀ hc₀ hdepth).mp huv)
  eq9_out := fun z => by
    have hspec := normTargetLayer_spec P₀ hc₀ hdepth
    change (normNodeKind P₀ c₀ z).isOut = true ↔ normLayer P₀ c₀ z = ksBase P₀.size ^ (c₀ + 1)
    cases z with
    | inl k =>
        have h1 := (hspec.1 (normRtAlive P₀)).2
        have h2 := k.isLt
        have hno : (normNodeKind P₀ c₀ (Sum.inl k)).isOut = false := by
          dsimp [normNodeKind]; split <;> rfl
        simp only [hno, Bool.false_eq_true, normLayer, false_iff]; omega
    | inr z' =>
        cases z' with
        | inl u => exact hspec.2.1 u
        | inr s =>
            have h1 := (hspec.1 s.1.1.2).2
            have h2 := s.2.isLt
            have h3 := hspec.2.2.2 s.1.1.1 s.1.1.2 s.1.2
            have hno : (normNodeKind P₀ c₀ (Sum.inr (Sum.inr s))).isOut = false := by
              dsimp [normNodeKind]; split <;> rfl
            simp only [hno, Bool.false_eq_true, normLayer, false_iff]; omega
  eq9_bob := fun z => by
    have hspec := normTargetLayer_spec P₀ hc₀ hdepth
    cases z with
    | inl k =>
        dsimp [normRawProto, normNodeKind, normLayer]
        split <;> simp_all
    | inr z' =>
        cases z' with
        | inl u =>
            by_cases ho : ((pruneUnusedEdges P₀).kind u.1).isOut = true
            · have hd_eq : normTargetLayer P₀ c₀ u = ksBase P₀.size ^ (c₀ + 1) :=
                (hspec.2.1 u).mp ho
              have hDeven : (ksBase P₀.size ^ (c₀ + 1)) % 2 = 0 := by
                rw [Nat.pow_succ, Nat.mul_mod, (ksBase_spec P₀.size).2.1, Nat.mul_zero,
                  Nat.zero_mod]
              have hnb : (pruneUnusedEdges P₀).kind u.1 ≠ .bob := by
                intro hb; rw [hb] at ho; exact nomatch ho
              change (pruneUnusedEdges P₀).kind u.1 = .bob ↔ normTargetLayer P₀ c₀ u % 2 = 1
              rw [hd_eq, hDeven]
              exact ⟨fun h => absurd h hnb, fun h => by omega⟩
            · have hno : ((pruneUnusedEdges P₀).kind u.1).isOut = false :=
                Bool.eq_false_iff.mpr ho
              exact (hspec.2.2.1 u hno).2.2.2
        | inr s =>
            dsimp [normRawProto, normNodeKind, normLayer]
            split <;> simp_all
  eq10_dummy := fun z hlt hcond => by
    have hspec := normTargetLayer_spec P₀ hc₀ hdepth
    change normLayer P₀ c₀ z < ksBase P₀.size ^ (c₀ + 1) at hlt
    cases z with
    | inl k =>
        have hout : (normRawProto P₀ hc₀ hdepth).outNeighbors (Sum.inl k) =
            {normNextRoot P₀ c₀ k} := by
          ext w
          simp [DagProtocol.mem_outNeighbors, normHasEdge]
        rw [hout]; exact Finset.card_singleton _
    | inr z' =>
        cases z' with
        | inl u =>
            have hno : ((pruneUnusedEdges P₀).kind u.1).isOut = false := by
              by_contra h
              have ho : ((pruneUnusedEdges P₀).kind u.1).isOut = true :=
                Bool.not_eq_false _ |>.mp h
              have hd := (hspec.2.1 u).mp ho
              simp only [normLayer] at hlt; omega
            have ⟨_, hm0, hm1, _⟩ := hspec.2.2.1 u hno
            simp only [normLayer] at hcond
            rcases hcond with h0 | h1 | h2
            · exact absurd h0 hm0
            · exact absurd h1 hm1
            · have hbd := (hspec.2.2.1 u hno).1
              change ksBase P₀.size ^ (c₀ + 1) ≤ normTargetLayer P₀ c₀ u + 2 at h2; omega
        | inr s =>
            rcases s with ⟨e, k⟩
            have hout : (normRawProto P₀ hc₀ hdepth).outNeighbors (Sum.inr (Sum.inr ⟨e, k⟩)) =
                {normNextRelay P₀ c₀ e k} := by
              ext w
              simp [DagProtocol.mem_outNeighbors, normHasEdge]
            rw [hout]; exact Finset.card_singleton _

/-- Size, maximum out-degree, and rectangular correctness guarantees of `normalizeDagProtocol`. -/
theorem normalizeDagProtocol_spec {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1)) :
    (normalizeDagProtocol P₀ hc₀ hdepth).proto.size ≤
      (P₀.size ^ 2 + P₀.size + 1) * ksBase P₀.size ^ (c₀ + 1) ∧
    (normalizeDagProtocol P₀ hc₀ hdepth).proto.maxOutDeg ≤ max 1 P₀.maxOutDeg ∧
    (∀ {S : SearchProblem X Y O},
      P₀.RectangularCorrect S → (normalizeDagProtocol P₀ hc₀ hdepth).proto.RectangularCorrect S) := by
  have hspec := normTargetLayer_spec P₀ hc₀ hdepth
  have ⟨_, hrect_orig, _⟩ := normRawProto_rect P₀ hc₀ hdepth
  refine ⟨?_, ?_, ?_⟩
  · unfold DagProtocol.size NormV
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    have hrt_le : normTargetLayer P₀ c₀ (normRtAlive P₀) ≤ ksBase P₀.size ^ (c₀ + 1) :=
      (hspec.1 (normRtAlive P₀)).2
    have halive_le : Fintype.card (NormAlive P₀) ≤ P₀.size := Fintype.card_subtype_le _
    have hD_pos : 1 ≤ ksBase P₀.size ^ (c₀ + 1) := by
      have hb4 := (ksBase_spec P₀.size).1
      exact Nat.one_le_pow _ _ (by omega)
    have halive_le_sD : Fintype.card (NormAlive P₀) ≤ P₀.size * ksBase P₀.size ^ (c₀ + 1) :=
      Nat.le_trans halive_le (Nat.le_mul_of_pos_right P₀.size hD_pos)
    have hsigma_le : (∑ e : NormAliveEdge P₀,
        Fintype.card (Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1))) ≤
        P₀.size ^ 2 * ksBase P₀.size ^ (c₀ + 1) := by
      have hterm : ∀ e : NormAliveEdge P₀,
          Fintype.card (Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1)) ≤
            ksBase P₀.size ^ (c₀ + 1) := by
        intro e
        rw [Fintype.card_fin]
        have := (hspec.1 e.1.2).2
        omega
      calc
        (∑ e : NormAliveEdge P₀,
            Fintype.card (Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1)))
          ≤ ∑ _e : NormAliveEdge P₀, ksBase P₀.size ^ (c₀ + 1) :=
            Finset.sum_le_sum fun e _ => hterm e
        _ = Fintype.card (NormAliveEdge P₀) * ksBase P₀.size ^ (c₀ + 1) := by
            simp [Finset.sum_const, Finset.card_univ]
        _ ≤ Fintype.card (NormAlive P₀ × NormAlive P₀) * ksBase P₀.size ^ (c₀ + 1) :=
            Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
        _ ≤ P₀.size ^ 2 * ksBase P₀.size ^ (c₀ + 1) := by
            rw [Fintype.card_prod, Nat.pow_two]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul halive_le halive_le)
    calc
      normTargetLayer P₀ c₀ (normRtAlive P₀) +
          (Fintype.card (NormAlive P₀) +
            ∑ e : NormAliveEdge P₀,
              Fintype.card (Fin (normTargetLayer P₀ c₀ e.1.2 - normTargetLayer P₀ c₀ e.1.1 - 1)))
        ≤ ksBase P₀.size ^ (c₀ + 1) +
            (P₀.size * ksBase P₀.size ^ (c₀ + 1) + P₀.size ^ 2 * ksBase P₀.size ^ (c₀ + 1)) :=
          Nat.add_le_add hrt_le (Nat.add_le_add halive_le_sD hsigma_le)
      _ = (P₀.size ^ 2 + P₀.size + 1) * ksBase P₀.size ^ (c₀ + 1) := by ring
  · change (normRawProto P₀ hc₀ hdepth).maxOutDeg ≤ max 1 P₀.maxOutDeg
    unfold DagProtocol.maxOutDeg
    apply Finset.sup_le
    intro z _
    cases z with
    | inl k =>
        have hout : (normRawProto P₀ hc₀ hdepth).outNeighbors (Sum.inl k) =
            {normNextRoot P₀ c₀ k} := by
          ext w; simp [DagProtocol.mem_outNeighbors, normHasEdge]
        rw [hout]; simp
    | inr z' =>
        cases z' with
        | inl u =>
            let f : {w : V₀ // w ∈ (pruneUnusedEdges P₀).outNeighbors u.1} → NormV P₀ c₀ :=
              fun w =>
                normFirstOnEdge P₀ c₀ ⟨(u, ⟨w.1, reaches_step (pruneUnusedEdges P₀) u.2
                  (((pruneUnusedEdges P₀).mem_outNeighbors).mp w.2)⟩),
                  ((pruneUnusedEdges P₀).mem_outNeighbors).mp w.2⟩
            have hsub : (normRawProto P₀ hc₀ hdepth).outNeighbors (Sum.inr (Sum.inl u)) ⊆
                ((pruneUnusedEdges P₀).outNeighbors u.1).attach.image f := by
              intro w hw
              rw [DagProtocol.mem_outNeighbors, mem_normRawProto_edges] at hw
              rcases hw with ⟨v, huv₁, rfl⟩
              have hv_out : v.1 ∈ (pruneUnusedEdges P₀).outNeighbors u.1 :=
                ((pruneUnusedEdges P₀).mem_outNeighbors).mpr huv₁
              refine Finset.mem_image.mpr ⟨⟨v.1, hv_out⟩, Finset.mem_attach _ _, ?_⟩
              rfl
            calc
              ((normRawProto P₀ hc₀ hdepth).outNeighbors (Sum.inr (Sum.inl u))).card
                ≤ (((pruneUnusedEdges P₀).outNeighbors u.1).attach.image f).card :=
                  Finset.card_le_card hsub
              _ ≤ ((pruneUnusedEdges P₀).outNeighbors u.1).attach.card := Finset.card_image_le
              _ = ((pruneUnusedEdges P₀).outNeighbors u.1).card := Finset.card_attach
              _ ≤ (pruneUnusedEdges P₀).maxOutDeg := (pruneUnusedEdges P₀).outDeg_le_maxOutDeg u.1
              _ ≤ P₀.maxOutDeg := (pruneUnusedEdges_spec P₀).2.2.1
              _ ≤ max 1 P₀.maxOutDeg := Nat.le_max_right _ _
        | inr s =>
            rcases s with ⟨e, k⟩
            have hout : (normRawProto P₀ hc₀ hdepth).outNeighbors (Sum.inr (Sum.inr ⟨e, k⟩)) =
                {normNextRelay P₀ c₀ e k} := by
              ext w; simp [DagProtocol.mem_outNeighbors, normHasEdge]
            rw [hout]; simp
  · intro S hrc z o hzo x y hxy
    have hrc₁ : (pruneUnusedEdges P₀).RectangularCorrect S :=
      (pruneUnusedEdges_spec P₀).2.2.2.2.2 hrc
    have hisOut : ((normalizeDagProtocol P₀ hc₀ hdepth).proto.kind z).isOut = true := by
      rw [hzo]; rfl
    have hdz : normLayer P₀ c₀ z = ksBase P₀.size ^ (c₀ + 1) :=
      ((normalizeDagProtocol P₀ hc₀ hdepth).eq9_out z).mp hisOut
    cases z with
    | inl k =>
        have h1 := (hspec.1 (normRtAlive P₀)).2
        have h2 := k.isLt
        simp only [normLayer] at hdz; omega
    | inr z' =>
        cases z' with
        | inl u =>
            have hku : (pruneUnusedEdges P₀).kind u.1 = .out o := hzo
            have hxy_orig : (x, y) ∈ (pruneUnusedEdges P₀).rect u.1 := (hrect_orig u) ▸ hxy
            exact hrc₁ u.1 o hku hxy_orig
        | inr s =>
            have h1 := (hspec.1 s.1.1.2).2
            have h2 := s.2.isLt
            have h3 := hspec.2.2.2 s.1.1.1 s.1.1.2 s.1.2
            simp only [normLayer] at hdz; omega

/-! ## Section 2: Base-`B` Digits, Confidence Potential `C(z)`, `Lemmas 4.1–4.5`, and `Θ` -/

/-- Base-`B` truncation `z^(i) = B^i * (z / B^i)` (`KS '25 Section 4.1`, `Equation (11)`). -/
def zTrunc (B z i : Nat) : Nat :=
  B ^ i * (z / B ^ i)

/-- `i`-th base-`B` digit `{z}_i = (z / B^(i - 1)) % B` for `i ≥ 1` (`0` at `i = 0`, `Eq. (11)`). -/
def zDigit (B z i : Nat) : Nat :=
  if i = 0 then 0 else (z / B ^ (i - 1)) % B

/-- At `i = 0`, `zTrunc B z 0 = z`. -/
@[simp] theorem zTrunc_zero (B z : Nat) : zTrunc B z 0 = z := by
  simp [zTrunc]

/-- When `z < B ^ i`, `zTrunc B z i = 0`. -/
theorem zTrunc_of_lt_pow {B z i : Nat} (h : z < B ^ i) : zTrunc B z i = 0 := by
  simp [zTrunc, Nat.div_eq_of_lt h]

/-- `zTrunc B z i ≤ z` for all `B, z, i`. -/
theorem zTrunc_le (B z i : Nat) : zTrunc B z i ≤ z :=
  Nat.mul_div_le z (B ^ i)

/-- `zTrunc B z` is antitone in the truncation index (`i ≤ j → z^(j) ≤ z^(i)`). -/
theorem zTrunc_anti {B z i j : Nat} (hij : i ≤ j) : zTrunc B z j ≤ zTrunc B z i := by
  have hj : j = i + (j - i) := by omega
  rw [hj]
  unfold zTrunc
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_left (B ^ i) (Nat.mul_div_le (z / B ^ i) (B ^ (j - i)))

/-- Nested base-`B` truncation collapses to the coarser index (`i ≤ j → (z^(i))^(j) = z^(j)`). -/
theorem zTrunc_idem {B z i j : Nat} (hb : 1 ≤ B) (hij : i ≤ j) :
    zTrunc B (zTrunc B z i) j = zTrunc B z j := by
  have hj : j = i + (j - i) := by omega
  have hpow_pos : 0 < B ^ i := Nat.pow_pos (by omega)
  unfold zTrunc
  rw [hj, Nat.pow_add]
  congr 1
  rw [← Nat.div_div_eq_div_mul, Nat.mul_div_right (z / B ^ i) hpow_pos, Nat.div_div_eq_div_mul]

/-- `Equation (11)` (`Section 4.1`): `z^(i - 1) = z^(i) + B^(i - 1) * {z}_i` for all `1 ≤ i`. -/
theorem zTrunc_pred_eq_add_digit {B z i : Nat} (hi : 1 ≤ i) :
    zTrunc B z (i - 1) = zTrunc B z i + B ^ (i - 1) * zDigit B z i := by
  have hi_eq : i = (i - 1) + 1 := by omega
  have hne : i ≠ 0 := by omega
  unfold zTrunc zDigit
  simp only [hne, ↓reduceIte]
  conv_rhs => rw [hi_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  set q := z / B ^ (i - 1)
  calc
    B ^ (i - 1) * q = B ^ (i - 1) * (B * (q / B) + q % B) := by rw [Nat.div_add_mod q B]
    _ = B ^ (i - 1) * B * (q / B) + B ^ (i - 1) * (q % B) := by ring

/-- Fuel-indexed structural helper for `digitSum`, enabling kernel reduction via `decide`. -/
def digitSumAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, B, z =>
      if B ≤ 1 ∨ z = 0 then 0 else z % B + digitSumAux fuel B (z / B)

/-- Fuel invariance of `digitSumAux` once `z ≤ fuel`. -/
theorem digitSumAux_eq_of_le (B : Nat) :
    ∀ (fuel₁ fuel₂ z : Nat), z ≤ fuel₁ → z ≤ fuel₂ →
      digitSumAux fuel₁ B z = digitSumAux fuel₂ B z
  | 0, 0, _, _, _ => rfl
  | 0, fuel₂ + 1, z, h1, _ => by
      have hz : z = 0 := by omega
      subst hz; simp [digitSumAux]
  | fuel₁ + 1, 0, z, _, h2 => by
      have hz : z = 0 := by omega
      subst hz; simp [digitSumAux]
  | fuel₁ + 1, fuel₂ + 1, z, h1, h2 => by
      simp only [digitSumAux]
      by_cases hcond : B ≤ 1 ∨ z = 0
      · simp [hcond]
      · simp only [hcond, ↓reduceIte]
        have hlt : z / B < z := Nat.div_lt_self (by omega) (by omega)
        rw [digitSumAux_eq_of_le B fuel₁ fuel₂ (z / B) (by omega) (by omega)]

/-- Base-`B` digit sum `∑_{i > 0} {z}_i` (`digitSumAux z B z`), kernel-computable for `decide`. -/
def digitSum (B z : Nat) : Nat :=
  digitSumAux z B z

/-- `digitSum B 0 = 0`. -/
@[simp] theorem digitSum_zero (B : Nat) : digitSum B 0 = 0 := rfl

/-- Unfolding equation for `digitSum B z` when `2 ≤ B` and `0 < z`. -/
theorem digitSum_pos {B z : Nat} (hb : 2 ≤ B) (hz : 0 < z) :
    digitSum B z = z % B + digitSum B (z / B) := by
  have hz_eq : z = (z - 1) + 1 := by omega
  have hlt : z / B < z := Nat.div_lt_self hz (by omega)
  have hcond : ¬(B ≤ 1 ∨ z = 0) := by omega
  calc
    digitSum B z = digitSumAux ((z - 1) + 1) B z := by
      unfold digitSum; exact digitSumAux_eq_of_le B z ((z - 1) + 1) z (Nat.le_refl _) (by omega)
    _ = z % B + digitSumAux (z - 1) B (z / B) := by simp [digitSumAux, hcond]
    _ = z % B + digitSum B (z / B) := by
      rw [digitSum, digitSumAux_eq_of_le B (z - 1) (z / B) (z / B) (by omega) (Nat.le_refl _)]

/-- Base-`B` decomposition step for `digitSum`: `digitSum B (B * q + r) = r + digitSum B q`
whenever `2 ≤ B` and `r < B`. -/
theorem digitSum_mul_add {B : Nat} (hb : 2 ≤ B) (q r : Nat) (hr : r < B) :
    digitSum B (B * q + r) = r + digitSum B q := by
  by_cases hz : B * q + r = 0
  · have hq : q = 0 := by
      by_contra hq0
      have : B ≤ B * q := Nat.le_mul_of_pos_right B (by omega)
      omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp
  · rw [digitSum_pos hb (by omega)]
    have hmod : (B * q + r) % B = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hdiv : (B * q + r) / B = q := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [hmod, hdiv]

/-- `digitSum B` equals the finite sum `∑_{i=1}^k {z}_i` whenever `z < B ^ k` (`2 ≤ B`). -/
theorem digitSum_eq_sum_zDigit {B : Nat} (hb : 2 ≤ B) :
    ∀ (k z : Nat), z < B ^ k → digitSum B z = ∑ i ∈ Finset.Icc 1 k, zDigit B z i
  | 0, z, hz => by
      have hz0 : z = 0 := by simp at hz; omega
      subst hz0; simp
  | k + 1, z, hz => by
      have hq_lt : z / B < B ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm] at hz
        exact Nat.div_lt_of_lt_mul hz
      have hdecomp : B * (z / B) + z % B = z := Nat.div_add_mod z B
      have hmod_lt : z % B < B := Nat.mod_lt z (by omega)
      have hds : digitSum B z = z % B + digitSum B (z / B) := by
        conv_lhs => rw [← hdecomp]
        exact digitSum_mul_add hb (z / B) (z % B) hmod_lt
      rw [hds, digitSum_eq_sum_zDigit hb k (z / B) hq_lt]
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hd1 : zDigit B z 1 = z % B := by simp [zDigit]
      rw [hd1]
      congr 1
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hj0 : j ≠ 0 := by omega
        have hj1 : j + 1 ≠ 0 := by omega
        simp only [zDigit, hj0, hj1, ↓reduceIte, Nat.add_sub_cancel]
        have hpow : B ^ j = B * B ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Nat.div_div_eq_div_mul]

/-- All `k` digits of `B ^ k - 1` equal `B - 1`, giving `digitSum B (B ^ k - 1) = k * (B - 1)`. -/
theorem digitSum_pow_sub_one {B : Nat} (hb : 2 ≤ B) :
    ∀ k : Nat, digitSum B (B ^ k - 1) = k * (B - 1)
  | 0 => by simp
  | k + 1 => by
      have hpos : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
      have hrew : B ^ (k + 1) - 1 = B * (B ^ k - 1) + (B - 1) := by
        rw [Nat.pow_succ]
        have h1 : B * (B ^ k - 1) = B * B ^ k - B := Nat.mul_sub_one B (B ^ k)
        have h2 : B ≤ B * B ^ k := Nat.le_mul_of_pos_right B hpos
        have h3 : B ^ k * B = B * B ^ k := Nat.mul_comm _ _
        omega
      rw [hrew, digitSum_mul_add hb (B ^ k - 1) (B - 1) (by omega),
        digitSum_pow_sub_one hb k]
      ring

/-- Shifting by `B ^ k` and filling the lower `k` digits with `B - 1` adds `k * (B - 1)` to
`digitSum B`. -/
theorem digitSum_pow_mul_add_pow_sub_one {B : Nat} (hb : 2 ≤ B) :
    ∀ (k m : Nat), digitSum B (B ^ k * m + (B ^ k - 1)) = k * (B - 1) + digitSum B m
  | 0, m => by simp
  | k + 1, m => by
      have hpos : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
      have hrew : B ^ (k + 1) * m + (B ^ (k + 1) - 1) =
          B * (B ^ k * m + (B ^ k - 1)) + (B - 1) := by
        rw [Nat.pow_succ]
        have h1 : B * (B ^ k * m + (B ^ k - 1)) = B * (B ^ k * m) + B * (B ^ k - 1) :=
          Nat.mul_add B _ _
        have h2 : B * (B ^ k - 1) = B * B ^ k - B := Nat.mul_sub_one B (B ^ k)
        have h3 : B ≤ B * B ^ k := Nat.le_mul_of_pos_right B hpos
        have h4 : B ^ k * B * m = B * (B ^ k * m) := by ring
        have h5 : B ^ k * B = B * B ^ k := Nat.mul_comm _ _
        omega
      rw [hrew, digitSum_mul_add hb _ (B - 1) (by omega),
        digitSum_pow_mul_add_pow_sub_one hb k m]
      ring

/-- Confidence potential `C(z)` (`KS '25 Section 4.1`, `Equation (12)`):
`C(0) = 0` and `C(z + 1) = C(z) + c ^ (1 + digitSum B z)`. -/
def confC (B c : Nat) : Nat → Nat
  | 0 => 0
  | z + 1 => confC B c z + c ^ (1 + digitSum B z)

/-- `confC B c 0 = 0`. -/
@[simp] theorem confC_zero (B c : Nat) : confC B c 0 = 0 := rfl

/-- `confC B c 1 = c`. -/
@[simp] theorem confC_one (B c : Nat) : confC B c 1 = c := by
  simp [confC]

/-- Step difference `confC B c (z + 1) - confC B c z = c ^ (1 + digitSum B z)` (`Equation (12)`). -/
theorem confC_succ_sub (B c z : Nat) :
    confC B c (z + 1) - confC B c z = c ^ (1 + digitSum B z) := by
  simp [confC]

/-- Monotonicity of `confC B c` (`z₁ ≤ z₂ → C(z₁) ≤ C(z₂)`). -/
theorem confC_mono {B c : Nat} {z₁ z₂ : Nat} (h : z₁ ≤ z₂) :
    confC B c z₁ ≤ confC B c z₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_add_right (confC B c m) _)

/-- Strict monotonicity of `confC B c` when `1 ≤ c` (`z₁ < z₂ → C(z₁) < C(z₂)`). -/
theorem confC_strictMono {B c : Nat} (hc : 1 ≤ c) {z₁ z₂ : Nat} (h : z₁ < z₂) :
    confC B c z₁ < confC B c z₂ := by
  have h1 : z₁ + 1 ≤ z₂ := h
  have hpos : 0 < c ^ (1 + digitSum B z₁) := Nat.pow_pos (by omega)
  have hlt1 : confC B c z₁ < confC B c (z₁ + 1) := by
    simp only [confC]; omega
  exact Nat.lt_of_lt_of_le hlt1 (confC_mono h1)

/-- Summation expansion `confC B c n = ∑ z ∈ Finset.range n, c ^ (1 + digitSum B z)`. -/
theorem confC_eq_sum_range (B c : Nat) :
    ∀ n : Nat, confC B c n = ∑ z ∈ Finset.range n, c ^ (1 + digitSum B z)
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, ← confC_eq_sum_range B c n]; rfl

/-- Intra-block remainder formula for `confC`: for `d ≤ B`, `2 ≤ B`, `2 ≤ c`,
`(c - 1) * (C(B * q + d) - C(B * q)) = c ^ (1 + digitSum B q) * (c ^ d - 1)`. -/
theorem confC_mul_add_rem {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) (q : Nat) :
    ∀ d : Nat, d ≤ B →
      (c - 1) * (confC B c (B * q + d) - confC B c (B * q)) =
        c ^ (1 + digitSum B q) * (c ^ d - 1)
  | 0, _ => by simp
  | d + 1, hd => by
      have ih := confC_mul_add_rem hb hc q d (by omega)
      have hle : confC B c (B * q) ≤ confC B c (B * q + d) := confC_mono (by omega)
      have hstep : confC B c (B * q + (d + 1)) - confC B c (B * q) =
          (confC B c (B * q + d) - confC B c (B * q)) +
            c ^ (1 + digitSum B q) * c ^ d := by
        have h1 : B * q + (d + 1) = (B * q + d) + 1 := by omega
        rw [h1, confC, digitSum_mul_add hb q d (by omega)]
        have hexp : 1 + (d + digitSum B q) = (1 + digitSum B q) + d := by omega
        rw [hexp, Nat.pow_add]
        omega
      rw [hstep, Nat.mul_add, ih]
      have hcd_pos : 1 ≤ c ^ d := Nat.one_le_pow d c (by omega)
      have hgeom : (c ^ d - 1) + (c - 1) * c ^ d = c ^ (d + 1) - 1 := by
        rw [Nat.pow_succ, Nat.mul_comm (c ^ d) c, Nat.sub_one_mul]
        have hle_mul : c ^ d ≤ c * c ^ d := Nat.le_mul_of_pos_left (c ^ d) (by omega)
        omega
      calc
        c ^ (1 + digitSum B q) * (c ^ d - 1) +
            (c - 1) * (c ^ (1 + digitSum B q) * c ^ d)
          = c ^ (1 + digitSum B q) * ((c ^ d - 1) + (c - 1) * c ^ d) := by ring
        _ = c ^ (1 + digitSum B q) * (c ^ (d + 1) - 1) := by rw [hgeom]

/-- Exact base-`B` scaling law for `confC`: `(c - 1) * C(B * Q) = (c ^ B - 1) * C(Q)`. -/
theorem confC_scale_base {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) :
    ∀ Q : Nat, (c - 1) * confC B c (B * Q) = (c ^ B - 1) * confC B c Q
  | 0 => by simp
  | Q + 1 => by
      have ih := confC_scale_base hb hc Q
      have hrem := confC_mul_add_rem hb hc Q B (Nat.le_refl B)
      have hle : confC B c (B * Q) ≤ confC B c (B * Q + B) := confC_mono (by omega)
      have hsplit : confC B c (B * (Q + 1)) =
          confC B c (B * Q) + (confC B c (B * Q + B) - confC B c (B * Q)) := by
        have : B * (Q + 1) = B * Q + B := by ring
        rw [this]; omega
      rw [hsplit, Nat.mul_add, ih, hrem]
      simp only [confC]
      ring

/-- Iterated `k`-fold scaling law for `confC`:
`(c - 1) ^ k * C(B ^ k * Q) = (c ^ B - 1) ^ k * C(Q)`, yielding in particular the closed form
`(c - 1) ^ k * C(B ^ k) = c * (c ^ B - 1) ^ k` at `Q = 1`. -/
theorem confC_scale_pow {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) :
    ∀ (k Q : Nat), (c - 1) ^ k * confC B c (B ^ k * Q) = (c ^ B - 1) ^ k * confC B c Q
  | 0, Q => by simp
  | k + 1, Q => by
      have ih := confC_scale_pow hb hc k (B * Q)
      have hpow : B ^ (k + 1) * Q = B ^ k * (B * Q) := by rw [Nat.pow_succ]; ring
      rw [hpow, Nat.pow_succ (c - 1) k, Nat.mul_comm ((c - 1) ^ k) (c - 1), Nat.mul_assoc,
        ih, ← Nat.mul_assoc, Nat.mul_comm (c - 1) _, Nat.mul_assoc,
        confC_scale_base hb hc Q, ← Nat.mul_assoc, ← Nat.pow_succ]

/-- Iterated `k`-fold scaling law for differences: for `Q₂ ≤ Q₁`,
`(c - 1) ^ k * (C(B ^ k * Q₁) - C(B ^ k * Q₂)) = (c ^ B - 1) ^ k * (C(Q₁) - C(Q₂))`. -/
theorem confC_scale_pow_sub {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) (k Q₁ Q₂ : Nat) :
    (c - 1) ^ k * (confC B c (B ^ k * Q₁) - confC B c (B ^ k * Q₂)) =
      (c ^ B - 1) ^ k * (confC B c Q₁ - confC B c Q₂) := by
  rw [Nat.mul_sub, Nat.mul_sub, confC_scale_pow hb hc k Q₁, confC_scale_pow hb hc k Q₂]

/-- **`Lemma 4.1` (`ks25_lemma_4_1`, KS '25 Section 4.1, Page 20):**
Exact cleared-denominator base-`B` expansion of `C(z) - C(z^(i))` over digits `1 ≤ j ≤ i`:
`(c - 1)^i * (C(z) - C(z^(i))) = ∑_{j=1}^i (c - 1)^(i - j) * c^(1 + ∑_{i' > j} {z}_{i'}) *
(c^{{z}_j} - 1) * (c^B - 1)^(j - 1)`. -/
theorem ks25_lemma_4_1 {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) (z : Nat) :
    ∀ i : Nat,
      (c - 1) ^ i * (confC B c z - confC B c (zTrunc B z i)) =
        ∑ j ∈ Finset.Icc 1 i,
          (c - 1) ^ (i - j) * c ^ (1 + digitSum B (z / B ^ j)) *
            (c ^ zDigit B z j - 1) * (c ^ B - 1) ^ (j - 1)
  | 0 => by simp
  | i + 1 => by
      have ih := ks25_lemma_4_1 hb hc z i
      have hle₁ : confC B c (zTrunc B z i) ≤ confC B c z := confC_mono (zTrunc_le B z i)
      have hle₂ : confC B c (zTrunc B z (i + 1)) ≤ confC B c (zTrunc B z i) :=
        confC_mono (zTrunc_anti (Nat.le_succ i))
      have hsplit : confC B c z - confC B c (zTrunc B z (i + 1)) =
          (confC B c z - confC B c (zTrunc B z i)) +
            (confC B c (zTrunc B z i) - confC B c (zTrunc B z (i + 1))) := by
        omega
      rw [hsplit, Nat.mul_add]
      have hfirst : (c - 1) ^ (i + 1) * (confC B c z - confC B c (zTrunc B z i)) =
          ∑ j ∈ Finset.Icc 1 i,
            (c - 1) ^ (i + 1 - j) * c ^ (1 + digitSum B (z / B ^ j)) *
              (c ^ zDigit B z j - 1) * (c ^ B - 1) ^ (j - 1) := by
        have hpow : (c - 1) ^ (i + 1) * (confC B c z - confC B c (zTrunc B z i)) =
            (c - 1) * ((c - 1) ^ i * (confC B c z - confC B c (zTrunc B z i))) := by
          rw [Nat.pow_succ]; ring
        rw [hpow, ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ i := (Finset.mem_Icc.mp hj).2
        have hexp : i + 1 - j = (i - j) + 1 := by omega
        rw [hexp, Nat.pow_succ]
        ring
      have hsecond : (c - 1) ^ (i + 1) *
          (confC B c (zTrunc B z i) - confC B c (zTrunc B z (i + 1))) =
          c ^ (1 + digitSum B (z / B ^ (i + 1))) *
            (c ^ zDigit B z (i + 1) - 1) * (c ^ B - 1) ^ i := by
        set Q := z / B ^ i
        have hQ_div : Q / B = z / B ^ (i + 1) := by
          dsimp [Q]
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        have hQ_mod : Q % B = zDigit B z (i + 1) := by
          simp [zDigit, Q]
        have hz_i : zTrunc B z i = B ^ i * Q := rfl
        have hz_i1 : zTrunc B z (i + 1) = B ^ i * (B * (Q / B)) := by
          unfold zTrunc
          rw [hQ_div, Nat.pow_succ]
          ring
        have hQ_le : B * (Q / B) ≤ Q := Nat.mul_div_le Q B
        have hscale := confC_scale_pow_sub hb hc i Q (B * (Q / B))
        rw [hz_i, hz_i1, Nat.pow_succ (c - 1) i, Nat.mul_comm ((c - 1) ^ i) (c - 1),
          Nat.mul_assoc, hscale, ← Nat.mul_assoc, Nat.mul_comm (c - 1) ((c ^ B - 1) ^ i),
          Nat.mul_assoc]
        have hQ_eq : Q = B * (Q / B) + Q % B := (Nat.div_add_mod Q B).symm
        have hrem : (c - 1) * (confC B c Q - confC B c (B * (Q / B))) =
            c ^ (1 + digitSum B (Q / B)) * (c ^ (Q % B) - 1) := by
          have hr := confC_mul_add_rem hb hc (Q / B) (Q % B)
            (Nat.le_of_lt (Nat.mod_lt Q (by omega)))
          rw [← hQ_eq] at hr
          exact hr
        rw [hrem, hQ_div, hQ_mod]
        ring
      have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hfirst, hsecond, hIcc, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel]
      omega

/-- **`Corollary 4.2` (`ks25_corollary_4_2`, KS '25 Section 4.1, Page 21):**
For any `k` with `z < B ^ k`, `(c - 1)^k * C(z)` equals the full finite base-`B` sum over
`1 ≤ j ≤ k`. -/
theorem ks25_corollary_4_2 {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) {z k : Nat} (hz : z < B ^ k) :
    (c - 1) ^ k * confC B c z =
      ∑ j ∈ Finset.Icc 1 k,
        (c - 1) ^ (k - j) * c ^ (1 + digitSum B (z / B ^ j)) *
          (c ^ zDigit B z j - 1) * (c ^ B - 1) ^ (j - 1) := by
  have h := ks25_lemma_4_1 hb hc z k
  rw [zTrunc_of_lt_pow hz, confC_zero, Nat.sub_zero] at h
  exact h

/-- Smallest positive index `i* ≥ 1` acts as `B ^ (i* - 1) ∣ (z + 1)`: if `zDigit B w j = 0` for
all `1 ≤ j < i*` (`1 ≤ i*`, `1 ≤ B`), then `B ^ (i* - 1) ∣ w`. -/
theorem pow_dvd_of_zDigit_eq_zero {B w : Nat} (hb : 1 ≤ B) :
    ∀ k : Nat, (∀ j : Nat, 1 ≤ j → j ≤ k → zDigit B w j = 0) → B ^ k ∣ w
  | 0, _ => by simp
  | k + 1, hzero => by
      have ih : B ^ k ∣ w := pow_dvd_of_zDigit_eq_zero hb k fun j hj1 hjk =>
        hzero j hj1 (Nat.le_succ_of_le hjk)
      obtain ⟨m, rfl⟩ := ih
      have hlast : zDigit B (B ^ k * m) (k + 1) = 0 :=
        hzero (k + 1) (by omega) (Nat.le_refl _)
      simp only [zDigit, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hlast
      have hpow_pos : 0 < B ^ k := Nat.pow_pos (by omega)
      rw [Nat.mul_div_right m hpow_pos] at hlast
      obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hlast
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ]; ring

/-- **`Lemma 4.3` (`ks25_lemma_4_3`, KS '25 Section 4.1, Page 21):**
If `iStar ≥ 1` is the smallest index such that `{z + 1}_{iStar} ≠ 0` (`2 ≤ B`, `2 ≤ c`), then
`(c - 1)^iStar * (C(z) - C(z^(iStar))) ≤ (C(z + 1) - C(z)) * c^iStar`. -/
theorem ks25_lemma_4_3 {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) (z : Nat)
    {iStar : Nat} (hi_pos : 1 ≤ iStar)
    (hi_nz : zDigit B (z + 1) iStar ≠ 0)
    (hi_min : ∀ j : Nat, 1 ≤ j → j < iStar → zDigit B (z + 1) j = 0) :
    (c - 1) ^ iStar * (confC B c z - confC B c (zTrunc B z iStar)) ≤
      (confC B c (z + 1) - confC B c z) * c ^ iStar := by
  set k := iStar - 1
  have hk_eq : iStar = k + 1 := by omega
  have hdvd : B ^ k ∣ (z + 1) :=
    pow_dvd_of_zDigit_eq_zero (by omega) k fun j hj1 hjk => hi_min j hj1 (by omega)
  obtain ⟨m₁, hm₁⟩ := hdvd
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0
    have : m₁ = 0 := by omega
    rw [this, Nat.mul_zero] at hm₁
    omega
  set m := m₁ - 1
  have hm₁_eq : m₁ = m + 1 := by omega
  rw [hm₁_eq] at hm₁
  have hpow_pos : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
  have hz_eq : z = B ^ k * m + (B ^ k - 1) := by
    have : B ^ k * (m + 1) = B ^ k * m + B ^ k := Nat.mul_add (B ^ k) m 1 |>.trans (by simp)
    omega
  have hm1_mod_ne : (m + 1) % B ≠ 0 := by
    intro hmod0
    apply hi_nz
    rw [hk_eq]
    simp only [zDigit, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, hm₁, Nat.mul_div_right (m + 1) hpow_pos]
    exact hmod0
  set d := m % B
  have hd_lt_Bm1 : d + 1 < B := by
    have hd_lt_B : d < B := Nat.mod_lt m (by omega)
    by_contra hge
    have hd_eq : d = B - 1 := by omega
    have hm_decomp : B * (m / B) + d = m := Nat.div_add_mod m B
    have hm1_B : m + 1 = B * (m / B + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hm1_B, Nat.mul_mod_right] at hm1_mod_ne
    exact hm1_mod_ne rfl
  have hz_div_Bk : z / B ^ k = m := by
    rw [hz_eq, Nat.add_comm, Nat.add_mul_div_left _ _ hpow_pos,
      Nat.div_eq_of_lt (by omega : B ^ k - 1 < B ^ k), Nat.zero_add]
  have hzTrunc_eq : zTrunc B z (k + 1) = B ^ k * (B * (m / B)) := by
    unfold zTrunc
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hz_div_Bk]
    ring
  have hCz_le : confC B c z ≤ confC B c (B ^ k * (m + 1)) :=
    confC_mono (by omega : z ≤ B ^ k * (m + 1))
  have hQ_le : B * (m / B) ≤ m + 1 :=
    Nat.le_trans (Nat.mul_div_le m B) (Nat.le_succ m)
  have hds_z : digitSum B z = k * (B - 1) + (d + digitSum B (m / B)) := by
    rw [hz_eq, digitSum_pow_mul_add_pow_sub_one hb k m]
    congr 1
    conv_lhs => rw [← Nat.div_add_mod m B]
    exact digitSum_mul_add hb (m / B) d (by omega)
  rw [confC_succ_sub, hk_eq]
  calc
    (c - 1) ^ (k + 1) * (confC B c z - confC B c (zTrunc B z (k + 1)))
      ≤ (c - 1) ^ (k + 1) * (confC B c (B ^ k * (m + 1)) - confC B c (zTrunc B z (k + 1))) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hCz_le _)
    _ = (c - 1) * ((c - 1) ^ k *
          (confC B c (B ^ k * (m + 1)) - confC B c (B ^ k * (B * (m / B))))) := by
        rw [hzTrunc_eq, Nat.pow_succ]; ring
    _ = (c ^ B - 1) ^ k * ((c - 1) * (confC B c (m + 1) - confC B c (B * (m / B)))) := by
        rw [confC_scale_pow_sub hb hc k (m + 1) (B * (m / B))]; ring
    _ = (c ^ B - 1) ^ k * (c ^ (1 + digitSum B (m / B)) * (c ^ (d + 1) - 1)) := by
        have hm1_decomp : m + 1 = B * (m / B) + (d + 1) := by
          have := Nat.div_add_mod m B; dsimp [d] at *; omega
        conv_lhs => rw [hm1_decomp]
        rw [confC_mul_add_rem hb hc (m / B) (d + 1) (by omega)]
    _ ≤ (c ^ B) ^ k * (c ^ (1 + digitSum B (m / B)) * c ^ (d + 1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _) k)
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = c ^ (B * k + ((1 + digitSum B (m / B)) + (d + 1))) := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ = c ^ (1 + digitSum B z) * c ^ (k + 1) := by
        rw [← Nat.pow_add, hds_z]
        congr 1
        have hBk : B * k = k * (B - 1) + k := by
          have : B = (B - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega

/-- Uniform exponent-`c` corollary of `Lemma 4.3` for `1 ≤ iStar ≤ c`:
`(c - 1)^c * (C(z) - C(z^(iStar))) ≤ (C(z + 1) - C(z)) * c^c`. -/
theorem ks25_lemma_4_3_le_c {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) (z : Nat)
    {iStar : Nat} (hi_pos : 1 ≤ iStar) (hi_le : iStar ≤ c)
    (hi_nz : zDigit B (z + 1) iStar ≠ 0)
    (hi_min : ∀ j : Nat, 1 ≤ j → j < iStar → zDigit B (z + 1) j = 0) :
    (c - 1) ^ c * (confC B c z - confC B c (zTrunc B z iStar)) ≤
      (confC B c (z + 1) - confC B c z) * c ^ c := by
  have h43 := ks25_lemma_4_3 hb hc z hi_pos hi_nz hi_min
  have hpow1 : (c - 1) ^ c = (c - 1) ^ (c - iStar) * (c - 1) ^ iStar := by
    rw [← Nat.pow_add, show (c - iStar) + iStar = c by omega]
  have hpow2 : c ^ (c - iStar) * c ^ iStar = c ^ c := by
    rw [← Nat.pow_add, show (c - iStar) + iStar = c by omega]
  calc
    (c - 1) ^ c * (confC B c z - confC B c (zTrunc B z iStar))
      = (c - 1) ^ (c - iStar) *
          ((c - 1) ^ iStar * (confC B c z - confC B c (zTrunc B z iStar))) := by
        rw [hpow1, Nat.mul_assoc]
    _ ≤ c ^ (c - iStar) * ((confC B c (z + 1) - confC B c z) * c ^ iStar) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le c 1) (c - iStar)) h43
    _ = (confC B c (z + 1) - confC B c z) * c ^ c := by
        calc
          c ^ (c - iStar) * ((confC B c (z + 1) - confC B c z) * c ^ iStar)
            = (confC B c (z + 1) - confC B c z) * (c ^ (c - iStar) * c ^ iStar) := by ring
          _ = (confC B c (z + 1) - confC B c z) * c ^ c := by rw [hpow2]

/-- Elementary pure-`Nat` Bernoulli inequality: `b^k + k * b^(k - 1) ≤ (b + 1)^k` for `1 ≤ k`. -/
theorem bernoulli_nat (b : Nat) :
    ∀ {k : Nat}, 1 ≤ k → b ^ k + k * b ^ (k - 1) ≤ (b + 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := bernoulli_nat b (k := k + 1) (by omega)
      calc
        b ^ (k + 2) + (k + 2) * b ^ (k + 1)
          ≤ b ^ (k + 2) + (k + 2) * b ^ (k + 1) + (k + 1) * b ^ k := Nat.le_add_right _ _
        _ = (b ^ (k + 1) + (k + 1) * b ^ k) * (b + 1) := by
            simp only [Nat.pow_succ]; ring
        _ ≤ (b + 1) ^ (k + 1) * (b + 1) := Nat.mul_le_mul_right (b + 1) ih
        _ = (b + 1) ^ (k + 2) := rfl

/-- Key decreasing-ratio inequality `(m + 2)^(m + 2) * m^(m + 1) ≤ (m + 1)^(m + 1) * (m + 1)^(m + 2)`
for `1 ≤ m`, showing `c ↦ (c / (c - 1))^c` is decreasing on `c ≥ 2`. -/
theorem ratio_pow_decreasing_step {m : Nat} (hm : 1 ≤ m) :
    (m + 2) ^ (m + 2) * m ^ (m + 1) ≤ (m + 1) ^ (m + 1) * (m + 1) ^ (m + 2) := by
  set b := m * (m + 2)
  have hb1 : b + 1 = (m + 1) ^ 2 := by dsimp [b]; ring
  have hbern := bernoulli_nat b (k := m + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hbern
  calc
    (m + 2) ^ (m + 2) * m ^ (m + 1)
      = (m + 2) * b ^ (m + 1) := by
        dsimp [b]
        rw [Nat.pow_succ (m + 2) (m + 1), Nat.mul_pow]
        ring
    _ ≤ (m + 2) * b ^ (m + 1) + b ^ m := Nat.le_add_right _ _
    _ = (m + 1) * b ^ (m + 1) + (b + 1) * b ^ m := by ring
    _ = (m + 1) * (b ^ (m + 1) + (m + 1) * b ^ m) := by
        have hsq : b + 1 = (m + 1) * (m + 1) := by rw [hb1]; ring
        rw [hsq]; ring
    _ ≤ (m + 1) * (b + 1) ^ (m + 1) := Nat.mul_le_mul_left (m + 1) hbern
    _ = (m + 1) ^ (m + 1) * (m + 1) ^ (m + 2) := by
        rw [hb1, ← Nat.pow_mul]
        have : 2 * (m + 1) = (m + 1) + (m + 1) := by ring
        rw [this, Nat.pow_add, Nat.pow_succ (m + 1) (m + 1)]
        ring

/-- For all `2 ≤ c`, `c ^ c ≤ 4 * (c - 1) ^ c` (with equality at `c = 2`, since `(c/(c-1))^c ≤ 4`). -/
theorem pow_self_le_four_mul_sub_one_pow :
    ∀ {c : Nat}, 2 ≤ c → c ^ c ≤ 4 * (c - 1) ^ c
  | 0, hc => by omega
  | 1, hc => by omega
  | 2, _ => by norm_num
  | m + 3, _ => by
      have ih : (m + 2) ^ (m + 2) ≤ 4 * (m + 1) ^ (m + 2) :=
        pow_self_le_four_mul_sub_one_pow (c := m + 2) (by omega)
      have hstep := ratio_pow_decreasing_step (m := m + 1) (by omega)
      have hpos : 0 < (m + 1) ^ (m + 2) := Nat.pow_pos (by omega)
      have hmul : (m + 3) ^ (m + 3) * (m + 1) ^ (m + 2) ≤
          (4 * (m + 2) ^ (m + 3)) * (m + 1) ^ (m + 2) := by
        calc
          (m + 3) ^ (m + 3) * (m + 1) ^ (m + 2)
            ≤ (m + 2) ^ (m + 2) * (m + 2) ^ (m + 3) := hstep
          _ ≤ (4 * (m + 1) ^ (m + 2)) * (m + 2) ^ (m + 3) :=
              Nat.mul_le_mul_right _ ih
          _ = (4 * (m + 2) ^ (m + 3)) * (m + 1) ^ (m + 2) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos

/-- For `1 ≤ k` and `2 ≤ B`, applying `Lemma 4.3` at `z = B^k - 1` (`i* = k + 1`) yields
`(c - 1)^(k + 1) * C(B^k - 1) ≤ c^(1 + k * (B - 1)) * c^(k + 1)`. -/
theorem confC_pow_sub_one_bound {B c k : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) (hk : 1 ≤ k) :
    (c - 1) ^ (k + 1) * confC B c (B ^ k - 1) ≤ c ^ (1 + k * (B - 1)) * c ^ (k + 1) := by
  have hpos : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
  have hsucc : (B ^ k - 1) + 1 = B ^ k := by omega
  have hnz : zDigit B ((B ^ k - 1) + 1) (k + 1) ≠ 0 := by
    rw [hsucc]
    simp [zDigit, Nat.div_self hpos, Nat.mod_eq_of_lt hb]
  have hmin : ∀ j : Nat, 1 ≤ j → j < k + 1 → zDigit B ((B ^ k - 1) + 1) j = 0 := by
    intro j hj1 hjk
    rw [hsucc]
    have hj0 : j ≠ 0 := by omega
    simp only [zDigit, hj0, ↓reduceIte]
    have hsplit : k = (j - 1) + (k - (j - 1)) := by omega
    have hrem_pos : 1 ≤ k - (j - 1) := by omega
    have hpow_eq : B ^ k = B ^ (j - 1) * (B * B ^ (k - (j - 1) - 1)) := by
      conv_lhs => rw [hsplit, Nat.pow_add]
      congr 1
      conv_lhs => rw [show k - (j - 1) = (k - (j - 1) - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hpow_eq, Nat.mul_div_right _ (Nat.pow_pos (by omega)), Nat.mul_mod_right]
  have h43 := ks25_lemma_4_3 hb hc (B ^ k - 1) (iStar := k + 1) (by omega) hnz hmin
  have htrunc0 : zTrunc B (B ^ k - 1) (k + 1) = 0 := by
    apply zTrunc_of_lt_pow
    have : B ^ k < B ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
    omega
  rw [htrunc0, confC_zero, Nat.sub_zero, confC_succ_sub, digitSum_pow_sub_one hb k] at h43
  exact h43

/-- **`Corollary 4.4` (`ks25_corollary_4_4`, KS '25 Section 4.1, Page 22):**
For `2 ≤ B` and `2 ≤ c`, `C(B^c) ≤ 9 * c^(1 + c * (B - 1)) ≤ 30 * c^(c * B)`. -/
theorem ks25_corollary_4_4 {B c : Nat} (hb : 2 ≤ B) (hc : 2 ≤ c) :
    confC B c (B ^ c) ≤ 9 * c ^ (1 + c * (B - 1)) ∧
    confC B c (B ^ c) ≤ 30 * c ^ (c * B) := by
  have hbd := confC_pow_sub_one_bound (B := B) (c := c) (k := c) hb hc (by omega)
  have hc4 : c ^ c ≤ 4 * (c - 1) ^ c := pow_self_le_four_mul_sub_one_pow hc
  have hc2 : c ≤ 2 * (c - 1) := by omega
  have hc_succ : c ^ (c + 1) ≤ 8 * (c - 1) ^ (c + 1) := by
    calc
      c ^ (c + 1) = c ^ c * c := Nat.pow_succ c c
      _ ≤ (4 * (c - 1) ^ c) * (2 * (c - 1)) := Nat.mul_le_mul hc4 hc2
      _ = 8 * (c - 1) ^ (c + 1) := by rw [Nat.pow_succ]; ring
  have hpos : 0 < (c - 1) ^ (c + 1) := Nat.pow_pos (by omega)
  have hmul : (c - 1) ^ (c + 1) * confC B c (B ^ c - 1) ≤
      (c - 1) ^ (c + 1) * (8 * c ^ (1 + c * (B - 1))) := by
    calc
      (c - 1) ^ (c + 1) * confC B c (B ^ c - 1)
        ≤ c ^ (1 + c * (B - 1)) * c ^ (c + 1) := hbd
      _ ≤ c ^ (1 + c * (B - 1)) * (8 * (c - 1) ^ (c + 1)) :=
          Nat.mul_le_mul_left _ hc_succ
      _ = (c - 1) ^ (c + 1) * (8 * c ^ (1 + c * (B - 1))) := by ring
  have hsub1 : confC B c (B ^ c - 1) ≤ 8 * c ^ (1 + c * (B - 1)) :=
    Nat.le_of_mul_le_mul_left hmul hpos
  have hBc_pos : 1 ≤ B ^ c := Nat.one_le_pow c B (by omega)
  have hstep : confC B c (B ^ c) = confC B c (B ^ c - 1) + c ^ (1 + c * (B - 1)) := by
    conv_lhs => rw [show B ^ c = (B ^ c - 1) + 1 by omega]
    rw [confC, digitSum_pow_sub_one hb c]
  have h9 : confC B c (B ^ c) ≤ 9 * c ^ (1 + c * (B - 1)) := by
    rw [hstep]; omega
  refine ⟨h9, ?_⟩
  have hexp_le : 1 + c * (B - 1) ≤ c * B := by
    have : c * B = c * (B - 1) + c := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega]
      ring
    omega
  calc
    confC B c (B ^ c) ≤ 9 * c ^ (1 + c * (B - 1)) := h9
    _ ≤ 30 * c ^ (1 + c * (B - 1)) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 30 * c ^ (c * B) := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_right (by omega) hexp_le)

/--Subtracting `B ^ k` (`k < n`, `2 ≤ B`) from `B ^ n - 1` decreases only the `k`-th digit from
`B - 1` to `B - 2`, giving `digitSum B ((B ^ n - 1) - B ^ k) + 1 = n * (B - 1)`. -/
theorem digitSum_pow_sub_one_sub_pow {B : Nat} (hb : 2 ≤ B) :
    ∀ {n k : Nat}, k < n → digitSum B ((B ^ n - 1) - B ^ k) + 1 = n * (B - 1)
  | 0, _, hk => by omega
  | n + 1, 0, _ => by
      have hpos : 1 ≤ B ^ n := Nat.one_le_pow n B (by omega)
      have hrew : (B ^ (n + 1) - 1) - 1 = B * (B ^ n - 1) + (B - 2) := by
        rw [Nat.pow_succ]
        have h1 : B * (B ^ n - 1) = B * B ^ n - B := Nat.mul_sub_one B (B ^ n)
        have h2 : B ≤ B * B ^ n := Nat.le_mul_of_pos_right B hpos
        have h3 : B ^ n * B = B * B ^ n := Nat.mul_comm _ _
        omega
      simp only [Nat.pow_zero]
      rw [hrew, digitSum_mul_add hb (B ^ n - 1) (B - 2) (by omega),
        digitSum_pow_sub_one hb n]
      have : (B - 2) + 1 = B - 1 := by omega
      have hmul : (n + 1) * (B - 1) = (B - 1) + n * (B - 1) := by ring
      omega
  | n + 1, k + 1, hk => by
      have ih := digitSum_pow_sub_one_sub_pow hb (n := n) (k := k) (by omega)
      have hBk_lt : B ^ k < B ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
      have hrew : (B ^ (n + 1) - 1) - B ^ (k + 1) =
          B * ((B ^ n - 1) - B ^ k) + (B - 1) := by
        simp only [Nat.pow_succ]
        have h1 : B * ((B ^ n - 1) - B ^ k) = B * (B ^ n - 1) - B * B ^ k :=
          Nat.mul_sub B _ _
        have h2 : B * (B ^ n - 1) = B * B ^ n - B := Nat.mul_sub_one B (B ^ n)
        have h3 : B ^ n * B = B * B ^ n := Nat.mul_comm _ _
        have h4 : B ^ k * B = B * B ^ k := Nat.mul_comm _ _
        have h5 : B * B ^ k + B ≤ B * B ^ n := by
          have : B ^ k + 1 ≤ B ^ n := by omega
          calc
            B * B ^ k + B = B * (B ^ k + 1) := by ring
            _ ≤ B * B ^ n := Nat.mul_le_mul_left B this
        omega
      rw [hrew, digitSum_mul_add hb _ (B - 1) (by omega)]
      have hmul : (n + 1) * (B - 1) = (B - 1) + n * (B - 1) := by ring
      omega

/-- **`Lemma 4.5` (`ks25_lemma_4_5`, KS '25 Section 4.1, Page 22):**
For all `3 ≤ B` (in particular every even `B ≥ 4`) and `2 ≤ c`,
`C(B^(c - 1)) ≤ 3 * C(B^(c - 1) - 1)`. -/
theorem ks25_lemma_4_5 {B c : Nat} (hb : 3 ≤ B) (hc : 2 ≤ c) :
    confC B c (B ^ (c - 1)) ≤ 3 * confC B c (B ^ (c - 1) - 1) := by
  set n := c - 1
  have hn : 1 ≤ n := by omega
  let f : Fin n → Nat := fun k => (B ^ n - 1) - B ^ k.val
  have hf_mem : ∀ k : Fin n, f k ∈ Finset.range (B ^ n - 1) := by
    intro k
    rw [Finset.mem_range]
    dsimp [f]
    have hpow_pos : 1 ≤ B ^ k.val := Nat.one_le_pow k.val B (by omega)
    have hlt : B ^ k.val + 1 ≤ B ^ n := by
      have h1 : B ^ (k.val + 1) ≤ B ^ n := Nat.pow_le_pow_right (by omega) k.isLt
      have h2 : 3 * B ^ k.val ≤ B ^ (k.val + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm _ B]
        exact Nat.mul_le_mul_right _ hb
      omega
    omega
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    dsimp [f] at heq
    have hlt₁ : B ^ k₁.val < B ^ n := Nat.pow_lt_pow_right (by omega) k₁.isLt
    have hlt₂ : B ^ k₂.val < B ^ n := Nat.pow_lt_pow_right (by omega) k₂.isLt
    have hpow_eq : B ^ k₁.val = B ^ k₂.val := by omega
    ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h12 | h21
    · exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by omega) h12) hpow_eq
    · exact Nat.ne_of_gt (Nat.pow_lt_pow_right (by omega) h21) hpow_eq
  let S : Finset Nat := Finset.univ.image f
  have hS_sub : S ⊆ Finset.range (B ^ n - 1) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    exact hf_mem k
  have hsum_ge : n * c ^ (n * (B - 1)) ≤ confC B c (B ^ n - 1) := by
    rw [confC_eq_sum_range]
    calc
      n * c ^ (n * (B - 1))
        = ∑ k : Fin n, c ^ (1 + digitSum B (f k)) := by
            have hterm : ∀ k : Fin n, 1 + digitSum B (f k) = n * (B - 1) := fun k => by
              rw [Nat.add_comm]
              exact digitSum_pow_sub_one_sub_pow (by omega) k.isLt
            simp [hterm, Finset.sum_const, Finset.card_univ]
      _ = ∑ z ∈ S, c ^ (1 + digitSum B z) :=
            (Finset.sum_image (f := fun z => c ^ (1 + digitSum B z)) (s := Finset.univ)
              fun a _ b _ h => hf_inj h).symm
      _ ≤ ∑ z ∈ Finset.range (B ^ n - 1), c ^ (1 + digitSum B z) :=
            Finset.sum_le_sum_of_subset hS_sub
  have hBn_pos : 1 ≤ B ^ n := Nat.one_le_pow n B (by omega)
  have hstep : confC B c (B ^ n) = confC B c (B ^ n - 1) + c ^ (1 + n * (B - 1)) := by
    conv_lhs => rw [show B ^ n = (B ^ n - 1) + 1 by omega]
    rw [confC, digitSum_pow_sub_one (by omega) n]
  have h2n : c ≤ 2 * n := by omega
  have hpow_split : c ^ (1 + n * (B - 1)) ≤ 2 * confC B c (B ^ n - 1) := by
    calc
      c ^ (1 + n * (B - 1)) = c * c ^ (n * (B - 1)) := by
        rw [Nat.add_comm 1 _, Nat.pow_succ, Nat.mul_comm]
      _ ≤ (2 * n) * c ^ (n * (B - 1)) := Nat.mul_le_mul_right _ h2n
      _ = 2 * (n * c ^ (n * (B - 1))) := by ring
      _ ≤ 2 * confC B c (B ^ n - 1) := Nat.mul_le_mul_left 2 hsum_ge
  omega

/-- Rewind threshold `∇(B, c) = 4 * C(B^(c - 1) - 1)` (`KS '25 Section 4.1`, `Equation (13)`). -/
def ksNabla (B c : Nat) : Nat :=
  4 * confC B c (B ^ (c - 1) - 1)

/-- Exact integer floor resilience parameter
`Θ(B, c) = ⌊(∇ * (c - 1)^c) / (5 * c * c^c)⌋` (`[KS25-EQ13-THETA]`, `Equation (13)`). -/
def ksTheta (B c : Nat) : Nat :=
  (ksNabla B c * (c - 1) ^ c) / (5 * c * c ^ c)

/-- Lower bound on `confC B c (B^(c - 1) - 1)` for `4 ≤ B, 2 ≤ c` from the final three predecessors
`B^(c - 1) - 4 < B^(c - 1) - 3 < B^(c - 1) - 2 < B^(c - 1) - 1`. -/
theorem confC_top_sub_one_lower_bound {B c : Nat} (hb : 4 ≤ B) (hc : 2 ≤ c) :
    (c ^ 2 + c + 1) * c ^ (c - 1) ≤ confC B c (B ^ (c - 1) - 1) ∧
    c ^ ((c - 1) * (B - 1)) ≤ confC B c (B ^ (c - 1) - 1) := by
  set n := c - 1
  have hn : 1 ≤ n := by omega
  have hBn_ge4 : 4 ≤ B ^ n := by
    calc
      4 = 4 ^ 1 := by norm_num
      _ ≤ B ^ 1 := by simp [hb]
      _ ≤ B ^ n := Nat.pow_le_pow_right (by omega) hn
  have hBn1_ge : 4 ≤ B ^ (n - 1) * B := by
    have : B ^ n = B ^ (n - 1) * B := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hdigit_tail : ∀ r ∈ ({2, 3, 4} : Finset Nat),
      1 + digitSum B (B ^ n - r) = n * (B - 1) - (r - 2) := by
    intro r hr
    have hpos_nm1 : 1 ≤ B ^ (n - 1) := Nat.one_le_pow (n - 1) B (by omega)
    have hrew : B ^ n - r = B * (B ^ (n - 1) - 1) + (B - r) := by
      have hp : B ^ n = B * B ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have h1 : B * (B ^ (n - 1) - 1) = B * B ^ (n - 1) - B := Nat.mul_sub_one B _
      have h2 : B ≤ B * B ^ (n - 1) := Nat.le_mul_of_pos_right B hpos_nm1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      omega
    have hr_lt : B - r < B := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega
    rw [hrew, digitSum_mul_add (by omega) _ (B - r) hr_lt,
      digitSum_pow_sub_one (by omega) (n - 1)]
    have hmul : n * (B - 1) = (B - 1) + (n - 1) * (B - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega]
      ring
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  let z₁ := B ^ n - 2
  let z₂ := B ^ n - 3
  let z₃ := B ^ n - 4
  have hsub : ({z₁, z₂, z₃} : Finset Nat) ⊆ Finset.range (B ^ n - 1) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_range]
    dsimp [z₁, z₂, z₃] at hz
    omega
  have hsum3 : c ^ (n * (B - 1)) + c ^ (n * (B - 1) - 1) + c ^ (n * (B - 1) - 2) ≤
      confC B c (B ^ n - 1) := by
    rw [confC_eq_sum_range]
    have hne12 : z₁ ≠ z₂ := by dsimp [z₁, z₂]; omega
    have hne13 : z₁ ≠ z₃ := by dsimp [z₁, z₃]; omega
    have hne23 : z₂ ≠ z₃ := by dsimp [z₂, z₃]; omega
    have h1 := hdigit_tail 2 (by simp)
    have h2 := hdigit_tail 3 (by simp)
    have h3 := hdigit_tail 4 (by simp)
    calc
      c ^ (n * (B - 1)) + c ^ (n * (B - 1) - 1) + c ^ (n * (B - 1) - 2)
        = ∑ z ∈ ({z₁, z₂, z₃} : Finset Nat), c ^ (1 + digitSum B z) := by
            rw [Finset.sum_insert (by simp [hne12, hne13]),
              Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
            dsimp [z₁, z₂, z₃]
            rw [h1, h2, h3]
            simp [Nat.add_assoc]
      _ ≤ ∑ z ∈ Finset.range (B ^ n - 1), c ^ (1 + digitSum B z) :=
            Finset.sum_le_sum_of_subset hsub
  have hnB_ge : c + 1 ≤ n * (B - 1) := by
    have h3 : 3 * n ≤ n * (B - 1) := by
      rw [Nat.mul_comm 3 n]
      exact Nat.mul_le_mul_left n (by omega)
    omega
  refine ⟨?_, by omega⟩
  have hp1 : c ^ (c + 1) ≤ c ^ (n * (B - 1)) := Nat.pow_le_pow_right (by omega) hnB_ge
  have hp2 : c ^ c ≤ c ^ (n * (B - 1) - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hp3 : c ^ (c - 1) ≤ c ^ (n * (B - 1) - 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hfactor : (c ^ 2 + c + 1) * c ^ (c - 1) = c ^ (c + 1) + c ^ c + c ^ (c - 1) := by
    have hp_c : c ^ c = c ^ (c - 1) * c := by
      rw [← Nat.pow_succ c (c - 1)]
      congr 1; omega
    have hp_c1 : c ^ (c + 1) = c ^ (c - 1) * c ^ 2 := by
      rw [Nat.pow_succ, hp_c]; ring
    rw [hp_c1, hp_c]
    ring
  rw [hfactor]
  omega

/-- **`[KS25-EQ13-THETA]` (`ks25_eq13_theta_spec`, KS '25 Section 4.1, `Equation (13)`):**
For all `4 ≤ B` and `2 ≤ c`:
1. `1 ≤ ksTheta B c`,
2. `4 * c * c^c * ksTheta B c < ksNabla B c * (c - 1)^c` (exact margin needed for `Lemmas 4.11–4.12`),
3. `5 * ksNabla B c ≤ 150 * c * ksTheta B c` (tight at `B = 4, c = 2 => ∇ = 56, Θ = 1, 280 ≤ 300`),
4. `ksNabla B c ≤ 16 * c ^ (1 + (c - 1) * (B - 1))` and `confC B c (B ^ (c - 1)) < ksNabla B c`. -/
theorem ks25_eq13_theta_spec {B c : Nat} (hb : 4 ≤ B) (hc : 2 ≤ c) :
    1 ≤ ksTheta B c ∧
    4 * c * c ^ c * ksTheta B c < ksNabla B c * (c - 1) ^ c ∧
    5 * ksNabla B c ≤ 150 * c * ksTheta B c ∧
    ksNabla B c ≤ 16 * c ^ (1 + (c - 1) * (B - 1)) ∧
    confC B c (B ^ (c - 1)) < ksNabla B c := by
  have ⟨hlow3, hlow1⟩ := confC_top_sub_one_lower_bound hb hc
  have hc4 : c ^ c ≤ 4 * (c - 1) ^ c := pow_self_le_four_mul_sub_one_pow hc
  set N := ksNabla B c * (c - 1) ^ c
  set D := 5 * c * c ^ c
  have hD_pos : 0 < D := by
    dsimp [D]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have h7c : 7 * c ≤ (c ^ 2 + c + 1) * c ^ (c - 1) := by
    have hpow_ge : c ≤ c ^ (c - 1) * c := by
      have : 1 ≤ c ^ (c - 1) := Nat.one_le_pow _ _ (by omega)
      exact Nat.le_mul_of_pos_left c (by omega)
    have hc_pow : c ^ (c - 1) = c * c ^ (c - 2) := by
      conv_lhs => rw [show c - 1 = (c - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hge1 : 1 ≤ c ^ (c - 2) := Nat.one_le_pow _ _ (by omega)
    have h7 : 7 ≤ c ^ 2 + c + 1 := by nlinarith
    calc
      7 * c = 7 * (c * 1) := by ring
      _ ≤ (c ^ 2 + c + 1) * (c * c ^ (c - 2)) :=
          Nat.mul_le_mul h7 (Nat.mul_le_mul_left c hge1)
      _ = (c ^ 2 + c + 1) * c ^ (c - 1) := by rw [← hc_pow]
  have hN_eq : N = confC B c (B ^ (c - 1) - 1) * (4 * (c - 1) ^ c) := by
    dsimp [N, ksNabla]; ring
  have hN_ge_D : D ≤ N := by
    rw [hN_eq]
    calc
      D = (5 * c) * c ^ c := rfl
      _ ≤ (7 * c) * c ^ c := Nat.mul_le_mul_right _ (by omega)
      _ ≤ confC B c (B ^ (c - 1) - 1) * (4 * (c - 1) ^ c) :=
          Nat.mul_le_mul (Nat.le_trans h7c hlow3) hc4
  have hq_pos : 1 ≤ ksTheta B c := (Nat.le_div_iff_mul_le hD_pos).mpr (by simpa using hN_ge_D)
  have h4_lt : 4 * c * c ^ c * ksTheta B c < N := by
    have hcc_pos : 0 < c * c ^ c := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hmul_le : ksTheta B c * D ≤ N := Nat.div_mul_le_self N D
    have hlt_D : 4 * c * c ^ c * ksTheta B c < ksTheta B c * D := by
      dsimp [D]
      have : 4 * (c * c ^ c * ksTheta B c) < 5 * (c * c ^ c * ksTheta B c) := by
        have hpos_prod : 0 < c * c ^ c * ksTheta B c := Nat.mul_pos hcc_pos (by omega)
        omega
      linarith
    exact Nat.lt_of_lt_of_le hlt_D hmul_le
  have h150 : 5 * ksNabla B c ≤ 150 * c * ksTheta B c := by
    by_cases hbc : B = 4 ∧ c = 2
    · rcases hbc with ⟨rfl, rfl⟩
      decide
    · have hq_ge2 : 2 ≤ ksTheta B c := by
        rw [ksTheta, Nat.le_div_iff_mul_le hD_pos]
        change 2 * D ≤ N
        by_cases hc2 : c = 2
        · subst hc2
          have hb5 : 5 ≤ B := by omega
          have hlow_b5 : 24 ≤ confC B 2 (B - 1) := by
            have h16 : 16 ≤ 2 ^ (B - 1) := by
              calc
                16 = 2 ^ 4 := by norm_num
                _ ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have hds3 : 1 + digitSum B (B - 3) = B - 2 := by
              have hrew : B - 3 = B * 0 + (B - 3) := by simp
              rw [hrew, digitSum_mul_add (by omega) 0 (B - 3) (by omega)]
              simp; omega
            have hds2 : 1 + digitSum B (B - 2) = B - 1 := by
              have hrew : B - 2 = B * 0 + (B - 2) := by simp
              rw [hrew, digitSum_mul_add (by omega) 0 (B - 2) (by omega)]
              simp; omega
            have hsub2 : ({B - 3, B - 2} : Finset Nat) ⊆ Finset.range (B - 1) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Finset.mem_range]; omega
            rw [confC_eq_sum_range]
            have hsum2 := Finset.sum_le_sum_of_subset (f := fun z => 2 ^ (1 + digitSum B z)) hsub2
            rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton, hds3, hds2] at hsum2
            have h8 : 8 ≤ 2 ^ (B - 2) := by
              calc
                8 = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ (B - 2) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          dsimp [D, N, ksNabla] at *
          norm_num at *
          omega
        · have hc3 : 3 ≤ c := by omega
          have hnB : c + 1 ≤ (c - 1) * (B - 1) := by
            have : 3 * (c - 1) ≤ (c - 1) * (B - 1) := by
              rw [Nat.mul_comm 3 _]
              exact Nat.mul_le_mul_left (c - 1) (by omega)
            omega
          have hpow_c1 : c ^ (c + 1) ≤ confC B c (B ^ (c - 1) - 1) :=
            Nat.le_trans (Nat.pow_le_pow_right (by omega) hnB) hlow1
          have hcc_27 : 10 ≤ c ^ c := by
            calc
              10 ≤ 3 ^ 3 := by norm_num
              _ ≤ c ^ 3 := Nat.pow_le_pow_left hc3 3
              _ ≤ c ^ c := Nat.pow_le_pow_right (by omega) hc3
          rw [hN_eq]
          calc
            2 * D = 10 * (c * c ^ c) := by dsimp [D]; ring
            _ ≤ c ^ c * (c * c ^ c) := Nat.mul_le_mul_right _ hcc_27
            _ = c ^ (c + 1) * c ^ c := by rw [Nat.pow_succ]; ring
            _ ≤ confC B c (B ^ (c - 1) - 1) * (4 * (c - 1) ^ c) :=
                Nat.mul_le_mul hpow_c1 hc4
      have hN_lt : N < (ksTheta B c + 1) * D := by
        have h1 := Nat.lt_div_mul_add hD_pos (a := N)
        change N < ksTheta B c * D + D at h1
        linarith
      have h2N : 2 * (ksTheta B c + 1) ≤ 3 * ksTheta B c := by omega
      have hsub1_pos : 0 < 2 * (c - 1) ^ c :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hmul30 : ksNabla B c * (2 * (c - 1) ^ c) ≤
          (30 * c * ksTheta B c) * (2 * (c - 1) ^ c) := by
        calc
          ksNabla B c * (2 * (c - 1) ^ c) = 2 * N := by dsimp [N]; ring
          _ ≤ 2 * ((ksTheta B c + 1) * D) := Nat.mul_le_mul_left 2 (Nat.le_of_lt hN_lt)
          _ = (2 * (ksTheta B c + 1)) * D := by ring
          _ ≤ (3 * ksTheta B c) * D := Nat.mul_le_mul_right D h2N
          _ = (15 * c * ksTheta B c) * c ^ c := by dsimp [D]; ring
          _ ≤ (15 * c * ksTheta B c) * (4 * (c - 1) ^ c) :=
              Nat.mul_le_mul_left _ hc4
          _ = (30 * c * ksTheta B c) * (2 * (c - 1) ^ c) := by ring
      have h30 : ksNabla B c ≤ 30 * c * ksTheta B c :=
        Nat.le_of_mul_le_mul_right hmul30 hsub1_pos
      linarith
  have hup : ksNabla B c ≤ 16 * c ^ (1 + (c - 1) * (B - 1)) := by
    have hbd := confC_pow_sub_one_bound (B := B) (c := c) (k := c - 1) (by omega) hc (by omega)
    have hrew : c - 1 + 1 = c := by omega
    rw [hrew] at hbd
    have hpos : 0 < (c - 1) ^ c := Nat.pow_pos (by omega)
    have hmul : (c - 1) ^ c * confC B c (B ^ (c - 1) - 1) ≤
        (c - 1) ^ c * (4 * c ^ (1 + (c - 1) * (B - 1))) := by
      calc
        (c - 1) ^ c * confC B c (B ^ (c - 1) - 1)
          ≤ c ^ (1 + (c - 1) * (B - 1)) * c ^ c := hbd
        _ ≤ c ^ (1 + (c - 1) * (B - 1)) * (4 * (c - 1) ^ c) :=
            Nat.mul_le_mul_left _ hc4
        _ = (c - 1) ^ c * (4 * c ^ (1 + (c - 1) * (B - 1))) := by ring
    have h4_up : confC B c (B ^ (c - 1) - 1) ≤ 4 * c ^ (1 + (c - 1) * (B - 1)) :=
      Nat.le_of_mul_le_mul_left hmul hpos
    unfold ksNabla
    linarith
  have hlt_nabla : confC B c (B ^ (c - 1)) < ksNabla B c := by
    have h45 := ks25_lemma_4_5 (B := B) (c := c) (by omega) hc
    have hpos_c : 0 < confC B c (B ^ (c - 1) - 1) := by
      have : 7 * c ≤ (c ^ 2 + c + 1) * c ^ (c - 1) := h7c
      omega
    unfold ksNabla
    omega
  exact ⟨hq_pos, h4_lt, h150, hup, hlt_nabla⟩

/-- Tight boundary evaluation witness at `B = 4, c = 2` (`[KS25-EQ13-THETA]`):
`C(3) = 14`, `C(4) = 30`, `∇ = 56`, `Θ = 1`, and `5 * ∇ = 280 ≤ 300 = 150 * c * Θ`. -/
theorem ks25_eq13_witness_b4_c2 :
    confC 4 2 3 = 14 ∧
    confC 4 2 4 = 30 ∧
    ksNabla 4 2 = 56 ∧
    ksTheta 4 2 = 1 ∧
    5 * ksNabla 4 2 = 280 := by
  decide

/-- Concrete evaluation witness at `B = 4, c = 3`:
`C(15) = 2613`, `C(16) = 4800`, `∇ = 10452`, and `Θ = 206`. -/
theorem ks25_eq13_witness_b4_c3 :
    confC 4 3 15 = 2613 ∧
    confC 4 3 16 = 4800 ∧
    ksNabla 4 3 = 10452 ∧
    ksTheta 4 3 = 206 := by
  decide


end PNP.KS25ConfidencePotentialCore
