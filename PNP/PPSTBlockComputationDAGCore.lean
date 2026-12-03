/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSIWGraphPebblingHardDAGCore
import PNP.PTCOmegaNOverLogNPebblingLB

/-!
# Bounded-In-Degree Computation DAGs, Valiant Depth Reduction, and PPST Pushdown Segregation

This module develops the graph-theoretic and block-respecting Turing-machine foundations for the
Paul–Pippenger–Szemerédi–Trotter (`FOCS 1983`, `DTIME(n) ⊊ NTIME(n)`) separation:

1. **Bounded-In-Degree Computation DAGs (`CompDAG B d`) & Valiant Depth Reduction:**
   - Directed acyclic graphs on `Fin B` with edge `(u, v)` satisfying `u < v` and `in-degree ≤ d`.
   - Simultaneous `k`-bucket Valiant (`1977`) bit-bucket depth reduction (`valiant_bit_bucket_depth_reduction`):
     for any `G : CompDAG B d` with `B ≤ 2 ^ r` and `k ≤ r`, deleting the tails of the `k` rarest
     most-significant-differing-bit buckets produces `K` with `K.card * r ≤ k * d * B` and reduces
     all `K`-avoiding paths to length `< 2 ^ (r - k)`.
   - Bridge to `BSIWGraphPebblingHardDAGCore.IdxDAG` and `PTCOmegaNOverLogNPebblingLB.PebDAG`,
     yielding `compDAG_valiant_black_pebbling_ub` (`O(B log log B / log B)` black pebbles).
2. **Multi-Pushdown DAGs (`PushdownDAG B r`, class `H_r(B)`) & Non-Crossing Quotient:**
   - Spine `(v - 1, v)` plus `r` non-crossing forward matchings (`u₁ < u₂ < v₁ → v₂ ≤ v₁`).
   - Elementary proofs that every interval quotient preserves non-crossing (`noncrossing_quotient_is_noncrossing`)
     and induces at most `2 * q` active block-pairs per layer (`noncrossing_quotient_card_le`).
3. **Concrete Multi-Tape TM (`DetMultiTapeTM k`) & Block Computation Graph (`blockCompGraph`):**
   - Total absorbing `k`-tape Turing machine semantics (`1 ≤ k`, 4-symbol work alphabet).
   - Partitioning `b * B` steps into `B` phases of length `b` yields a `PushdownDAG B (2 * k)` via
     left- and right-excursion layers (`blockCompGraph_is_pushdownDAG`), together with exact local
     sliding-window determinism (`blockCompGraph_phase_determinism`).
4. **Graph Segregation & Abstract `Σ_4` Block Verification (`SegregatorSigma4GameWins`):**
   - Unconditional soundness and completeness (`segregator_sigma4_sound_complete`) of the 4-alternation
     game verifying a segregated block-computation graph, plus an explicit chain segregator
     (`chain_segregator`).
   - **Honest scope:** General bounded-in-degree DAGs (such as superconcentrators) do not possess
     `(o(B), o(B))` segregators; the Szemerédi–Trotter segregation theorem for `PushdownDAG B r`
     is isolated cleanly as an explicit named interface `HasPushdownSegregator` (with zero custom axioms).

## References

- Wolfgang J. Paul, Nicholas Pippenger, Endre Szemerédi, and William T. Trotter (1983), *On determinism
  versus non-determinism and related problems*, FOCS 1983, pp. 429–438 (`doi:10.1109/sfcs.1983.39`).
- John Hopcroft, Wolfgang Paul, and Leslie Valiant (1977), *On time versus space*, J. ACM 24(2),
  332–337.
- Leslie G. Valiant (1977), *Graph-theoretic arguments in low-level complexity*, MFCS 1977, LNCS 53,
  162–176.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP

namespace PPSTBlockComputationDAGCore

open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.PTCOmegaNOverLogNPebblingLB

/-! ## Section 1: Bounded-In-Degree Computation DAGs (`CompDAG`) -/

/-- A directed acyclic graph on `Fin B` in topological order with in-degree bounded by `d`. -/
structure CompDAG (B d : Nat) where
  -- List of immediate predecessors of each vertex `v : Fin B`.
  preds : Fin B → List (Fin B)
  -- Topological ordering: every predecessor `u` of `v` precedes `v`.
  pred_lt : ∀ v u, u ∈ preds v → u.val < v.val
  -- Bounded fan-in: every vertex has at most `d` predecessors.
  deg_le : ∀ v, (preds v).length ≤ d

/-- The finite set of directed edges `(u, v)` of a `CompDAG`. -/
def CompDAG.edges {B d : Nat} (G : CompDAG B d) : Finset (Fin B × Fin B) :=
  Finset.univ.biUnion (fun v => ((G.preds v).map (fun u => (u, v))).toFinset)

/-- Membership criterion for `CompDAG.edges`. -/
theorem CompDAG.mem_edges {B d : Nat} (G : CompDAG B d) (e : Fin B × Fin B) :
    e ∈ G.edges ↔ e.1 ∈ G.preds e.2 := by
  obtain ⟨u, v⟩ := e
  simp only [CompDAG.edges, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨w, x, hx, rfl, rfl⟩
    exact hx
  · intro hu
    exact ⟨v, u, hu, rfl, rfl⟩

/-- Every edge `(u, v)` in a `CompDAG` satisfies `u.val < v.val`. -/
theorem CompDAG.lt_of_mem_edges {B d : Nat} (G : CompDAG B d) {e : Fin B × Fin B}
    (he : e ∈ G.edges) : e.1.val < e.2.val :=
  G.pred_lt e.2 e.1 ((G.mem_edges e).mp he)

/-- A `CompDAG B d` has at most `d * B` directed edges. -/
theorem CompDAG.card_edges_le {B d : Nat} (G : CompDAG B d) : G.edges.card ≤ d * B := by
  unfold CompDAG.edges
  refine le_trans Finset.card_biUnion_le ?_
  have hterm : ∀ v : Fin B,
      (((G.preds v).map (fun u => (u, v))).toFinset).card ≤ d := by
    intro v
    refine le_trans (List.toFinset_card_le _) ?_
    rw [List.length_map]
    exact G.deg_le v
  refine le_trans (Finset.sum_le_sum (fun v _ => hterm v)) ?_
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]

/-- Directed path of `len` edges avoiding cut set `K` on all edge tails. -/
inductive AvoidPath {B d : Nat} (G : CompDAG B d) (K : Finset (Fin B)) :
    Nat → Fin B → Fin B → Prop
  -- Zero-edge reflexive path from `v` to `v`.
  | refl (v : Fin B) : AvoidPath G K 0 v v
  -- Prepend a `K`-avoiding edge `(u, w)` (`u ∉ K`) before a path of length `n` from `w` to `v`.
  | step {n : Nat} {u w v : Fin B} :
      u ∈ G.preds w → u ∉ K → AvoidPath G K n w v → AvoidPath G K (n + 1) u v

/-- A `CompDAG` cut height `(K, D, ht)`: `ht` is `< D` and strictly increases along non-cut edges. -/
def CompDAG.IsCutHeight {B d : Nat} (G : CompDAG B d) (K : Finset (Fin B))
    (D : Nat) (ht : Fin B → Nat) : Prop :=
  (∀ v, ht v < D) ∧ ∀ v u, u ∈ G.preds v → u ∉ K → ht u < ht v

/-- Any `CompDAG.IsCutHeight` certifies that `K`-avoiding paths have strictly fewer than `D` edges. -/
theorem CompDAG.avoidPath_len_lt {B d : Nat} (G : CompDAG B d) {K : Finset (Fin B)}
    {D : Nat} {ht : Fin B → Nat} (hcut : G.IsCutHeight K D ht) :
    ∀ {n : Nat} {u v : Fin B}, AvoidPath G K n u v → ht u + n ≤ ht v ∧ n < D := by
  intro n u v hp
  induction hp with
  | refl w =>
      exact ⟨Nat.le_refl _, Nat.zero_lt_of_lt (hcut.1 w)⟩
  | @step n' u w v huw huK _ ih =>
      have hinc : ht u < ht w := hcut.2 w u huw huK
      have hbound : ht u + (n' + 1) ≤ ht v := by omega
      have hD : n' + 1 < D := by
        have hvD := hcut.1 v
        omega
      exact ⟨hbound, hD⟩

/-- View any `CompDAG B d` as a `BSIWGraphPebblingHardDAGCore.IdxDAG`. -/
def compDAGToIdxDAG {B d : Nat} (G : CompDAG B d) : IdxDAG where
  size := B
  preds v := if h : v < B then (G.preds ⟨v, h⟩).map Fin.val else []
  pred_lt := by
    intro v hv u hu
    simp only [hv, ↓reduceDIte, List.mem_map] at hu
    rcases hu with ⟨u', hu', rfl⟩
    exact G.pred_lt ⟨v, hv⟩ u' hu'

/-- Every vertex in `compDAGToIdxDAG G` has at most `d` predecessors. -/
theorem compDAGToIdxDAG_deg_le {B d : Nat} (G : CompDAG B d) (v : Nat) :
    ((compDAGToIdxDAG G).preds v).length ≤ d := by
  unfold compDAGToIdxDAG
  dsimp only
  split
  · rw [List.length_map]
    exact G.deg_le _
  · exact Nat.zero_le d

/-- Bridge `BSIWGraphPebblingHardDAGCore.valiant_depth_reduction` to `CompDAG B d`. -/
theorem compDAG_valiant_depth_reduction {B d : Nat} (G : CompDAG B d)
    (r : Nat) (hB : B ≤ 2 ^ r) (s : Nat) (hs : s ≤ r) :
    ∃ (K : Finset (Fin B)) (ht : Fin B → Nat),
      K.card * (r - s + 1) ≤ s * (d * B) ∧ G.IsCutHeight K (2 ^ (r - s)) ht := by
  obtain ⟨K0, ht0, hcard0, hcut0⟩ :=
    BSIWGraphPebblingHardDAGCore.valiant_depth_reduction (compDAGToIdxDAG G) r hB s hs
  let K : Finset (Fin B) := Finset.univ.filter (fun v => v.val ∈ K0)
  have hKcard : K.card ≤ K0.card := by
    have himg : K.image Fin.val ⊆ K0 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.mp hv).2
    calc K.card = (K.image Fin.val).card := (Finset.card_image_of_injective K Fin.val_injective).symm
      _ ≤ K0.card := Finset.card_le_card himg
  refine ⟨K, fun v => ht0 v.val, ?_, ?_⟩
  · have hedges : (compDAGToIdxDAG G).edges.card ≤ d * B :=
      (compDAGToIdxDAG G).card_edges_le d (compDAGToIdxDAG_deg_le G)
    calc K.card * (r - s + 1) ≤ K0.card * (r - s + 1) := Nat.mul_le_mul_right _ hKcard
      _ ≤ s * (compDAGToIdxDAG G).edges.card := hcard0
      _ ≤ s * (d * B) := Nat.mul_le_mul_left _ hedges
  · refine ⟨fun v => hcut0.1 v.val, fun v u hu huK => ?_⟩
    have huK0 : u.val ∉ K0 := fun h => huK (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    have hu' : u.val ∈ (compDAGToIdxDAG G).preds v.val := by
      unfold compDAGToIdxDAG
      dsimp only
      simp only [v.isLt, ↓reduceDIte, List.mem_map]
      exact ⟨u, hu, rfl⟩
    exact hcut0.2 v.val v.isLt u.val hu' huK0

/-- Predecessor pair in `compDAGToPebDAG G` for a vertex `v : Fin (B + 1)`. -/
private def pebParentsAux {B : Nat} (G : CompDAG B 2) (v : Fin (B + 1)) :
    Option (Fin (B + 1) × Fin (B + 1)) :=
  if hv0 : v.val = 0 then none
  else
    let orig : Fin B := ⟨v.val - 1, by omega⟩
    match G.preds orig with
    | [] => none
    | [u] => some (⟨0, Nat.zero_lt_succ B⟩, ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩)
    | u :: w :: _ =>
        if u = w then
          some (⟨0, Nat.zero_lt_succ B⟩, ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩)
        else
          some (⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩, ⟨w.val + 1, Nat.succ_lt_succ w.isLt⟩)

private theorem pebParentsAux_acyclic {B : Nat} (G : CompDAG B 2)
    (v u w : Fin (B + 1)) (hpar : pebParentsAux G v = some (u, w)) :
    u.val < v.val ∧ w.val < v.val := by
  unfold pebParentsAux at hpar
  by_cases hv0 : v.val = 0
  · simp [hv0] at hpar
  · rw [dite_eq_right_of_eq_false (eq_false hv0)] at hpar
    have hvpos : 0 < v.val := Nat.pos_of_ne_zero hv0
    let orig : Fin B := ⟨v.val - 1, by omega⟩
    change (match G.preds orig with
      | [] => none
      | [u'] => some (⟨0, Nat.zero_lt_succ B⟩, ⟨u'.val + 1, Nat.succ_lt_succ u'.isLt⟩)
      | u' :: w' :: _ =>
          if u' = w' then
            some (⟨0, Nat.zero_lt_succ B⟩, ⟨u'.val + 1, Nat.succ_lt_succ u'.isLt⟩)
          else
            some (⟨u'.val + 1, Nat.succ_lt_succ u'.isLt⟩,
              ⟨w'.val + 1, Nat.succ_lt_succ w'.isLt⟩)) = some (u, w) at hpar
    cases h : G.preds orig with
    | nil => simp [h] at hpar
    | cons a rest =>
        cases rest with
        | nil =>
            simp only [h, Option.some.injEq, Prod.mk.injEq] at hpar
            rcases hpar with ⟨rfl, rfl⟩
            have ha := G.pred_lt orig a (by simp [h])
            simp only [orig] at ha
            exact ⟨hvpos, by simp only; omega⟩
        | cons b rest2 =>
            simp only [h] at hpar
            by_cases hab : a = b
            · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpar
              rcases hpar with ⟨rfl, rfl⟩
              have ha := G.pred_lt orig a (by simp [h])
              simp only [orig] at ha
              exact ⟨hvpos, by simp only; omega⟩
            · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpar
              rcases hpar with ⟨rfl, rfl⟩
              have ha := G.pred_lt orig a (by simp [h])
              have hb := G.pred_lt orig b (by simp [h])
              simp only [orig] at ha hb
              exact ⟨by simp only; omega, by simp only; omega⟩

private theorem pebParentsAux_distinct {B : Nat} (G : CompDAG B 2)
    (v u w : Fin (B + 1)) (hpar : pebParentsAux G v = some (u, w)) :
    u ≠ w := by
  unfold pebParentsAux at hpar
  by_cases hv0 : v.val = 0
  · simp [hv0] at hpar
  · rw [dite_eq_right_of_eq_false (eq_false hv0)] at hpar
    let orig : Fin B := ⟨v.val - 1, by omega⟩
    change (match G.preds orig with
      | [] => none
      | [u'] => some (⟨0, Nat.zero_lt_succ B⟩, ⟨u'.val + 1, Nat.succ_lt_succ u'.isLt⟩)
      | u' :: w' :: _ =>
          if u' = w' then
            some (⟨0, Nat.zero_lt_succ B⟩, ⟨u'.val + 1, Nat.succ_lt_succ u'.isLt⟩)
          else
            some (⟨u'.val + 1, Nat.succ_lt_succ u'.isLt⟩,
              ⟨w'.val + 1, Nat.succ_lt_succ w'.isLt⟩)) = some (u, w) at hpar
    cases h : G.preds orig with
    | nil => simp [h] at hpar
    | cons a rest =>
        cases rest with
        | nil =>
            simp only [h, Option.some.injEq, Prod.mk.injEq] at hpar
            rcases hpar with ⟨rfl, rfl⟩
            exact Fin.ne_of_val_ne (by simp)
        | cons b rest2 =>
            simp only [h] at hpar
            by_cases hab : a = b
            · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpar
              rcases hpar with ⟨rfl, rfl⟩
              exact Fin.ne_of_val_ne (by simp)
            · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpar
              rcases hpar with ⟨rfl, rfl⟩
              exact Fin.ne_of_val_ne (fun heq => hab (Fin.ext (by simp only at heq; omega)))

/-- Embed any fan-in-`2` `CompDAG B 2` into a `PebDAG` with `B + 1` vertices (`0` acts as an
auxiliary dummy source so single-parent and repeated-parent vertices satisfy `distinct_parents`). -/
def compDAGToPebDAG {B : Nat} (G : CompDAG B 2) : PebDAG where
  numVerts := B + 1
  hasVert := Nat.succ_le_succ (Nat.zero_le B)
  sink := ⟨B, Nat.lt_succ_self B⟩
  parents := pebParentsAux G
  acyclic := pebParentsAux_acyclic G
  distinct_parents := pebParentsAux_distinct G

/-- Non-dummy predecessors in `pebToIdxDAG (compDAGToPebDAG G)` correspond to predecessors in `G`. -/
theorem pebToIdxDAG_compDAGToPebDAG_preds {B : Nat} (G : CompDAG B 2)
    (v : Nat) (hv : v < B + 1) (u : Nat)
    (hu : u ∈ (pebToIdxDAG (compDAGToPebDAG G)).preds v) :
    u = 0 ∨ ∃ u' : Fin B, u'.val + 1 = u ∧ ∃ hv' : v - 1 < B,
      0 < v ∧ u' ∈ G.preds ⟨v - 1, hv'⟩ := by
  dsimp only [pebToIdxDAG, pebPreds, compDAGToPebDAG] at hu
  rw [dite_eq_left_of_eq_true (eq_true hv)] at hu
  unfold pebParentsAux at hu
  by_cases hv0 : v = 0
  · simp [hv0] at hu
  · rw [dite_eq_right_of_eq_false (eq_false hv0)] at hu
    have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
    have hv' : v - 1 < B := by omega
    cases h : G.preds ⟨v - 1, hv'⟩ with
    | nil => simp [h] at hu
    | cons a rest =>
        cases rest with
        | nil =>
            simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨a, rfl, hv', hvpos, by simp [h]⟩
        | cons b rest2 =>
            simp only [h] at hu
            by_cases hab : a = b
            · simp only [hab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr ⟨b, rfl, hv', hvpos, by simp [h, hab]⟩
            · simp only [hab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact Or.inr ⟨a, rfl, hv', hvpos, by simp [h]⟩
              · exact Or.inr ⟨b, rfl, hv', hvpos, by simp [h]⟩

/-- A `CompDAG` cut height on a fan-in-`2` DAG compiles directly to a black pebbling. -/
theorem compDAG_cut_height_blackPebblable {B : Nat} (G : CompDAG B 2)
    {K : Finset (Fin B)} {D : Nat} {ht : Fin B → Nat} (hcut : G.IsCutHeight K D ht) :
    BlackPebblable (compDAGToPebDAG G) (K.card + (D + 1)) := by
  let K0 : Finset Nat := K.image (fun x => x.val + 1)
  let ht0 : Nat → Nat := fun v =>
    if v = 0 then 0
    else if hv : v - 1 < B then ht ⟨v - 1, hv⟩ + 1 else 0
  have hcut0 : BSIWGraphPebblingHardDAGCore.IsCutHeight (pebToIdxDAG (compDAGToPebDAG G))
      K0 (D + 1) ht0 := by
    refine ⟨fun v => ?_, fun v hv u hu huK0 => ?_⟩
    · dsimp only [ht0]
      split_ifs with h0 hv1
      · exact Nat.zero_lt_succ D
      · exact Nat.succ_lt_succ (hcut.1 ⟨v - 1, hv1⟩)
      · exact Nat.zero_lt_succ D
    · change v < B + 1 at hv
      have hu_lt := (pebToIdxDAG (compDAGToPebDAG G)).pred_lt v hv u hu
      have hvpos : 0 < v := by omega
      have hv0 : v ≠ 0 := Nat.ne_of_gt hvpos
      have hv' : v - 1 < B := by omega
      rcases pebToIdxDAG_compDAGToPebDAG_preds G v hv u hu with
        rfl | ⟨u', rfl, _, _, huG⟩
      · dsimp only [ht0]
        simp only [↓reduceIte, hv0, hv', ↓reduceDIte]
        omega
      · have huK : u' ∉ K := fun h => huK0 (Finset.mem_image.mpr ⟨u', h, rfl⟩)
        have huv := hcut.2 ⟨v - 1, hv'⟩ u' huG huK
        have hu0 : u'.val + 1 ≠ 0 := Nat.succ_ne_zero _
        have hu_sub : (u'.val + 1) - 1 < B := by simp [u'.isLt]
        dsimp only [ht0]
        simp only [hu0, hv0, hu_sub, hv', ↓reduceIte, ↓reduceDIte]
        exact Nat.succ_lt_succ (by
          have heq : (⟨(u'.val + 1) - 1, hu_sub⟩ : Fin B) = u' := Fin.ext (by simp)
          rw [heq]
          exact huv)
  have hpeb := pebDAG_cut_height_blackPebblable (compDAGToPebDAG G) K0 (D + 1) ht0 hcut0
  have hcard : K0.card = K.card :=
    Finset.card_image_of_injective K (fun a b h => Fin.ext (by omega))
  rw [← hcard]
  exact hpeb

/-- **Valiant black pebbling upper bound (`O(B log log B / log B)` on fan-in-2 `CompDAG`s).** -/
theorem compDAG_valiant_black_pebbling_ub {B : Nat} (G : CompDAG B 2)
    (r : Nat) (hr : B + 1 ≤ 2 ^ r) (s : Nat) (hs : s ≤ r) :
    ∃ k : Nat, k * (r - s + 1) ≤ 2 * s * (B + 1) ∧
      BlackPebblable (compDAGToPebDAG G) (k + 2 ^ (r - s)) :=
  pebDAG_valiant_black_pebbling_ub (compDAGToPebDAG G) r hr s hs

/-! ## Section 2: Valiant (1977) Simultaneous Bit-Bucket Depth Reduction -/

/-- Bit `k` (`0` or `1`) of natural number `x`. -/
def bitAt (x k : Nat) : Nat := (x / 2 ^ k) % 2

/-- Every extracted bit is strictly below `2`. -/
theorem bitAt_lt_two (x k : Nat) : bitAt x k < 2 :=
  Nat.mod_lt _ (by decide)

/-- Compress `n` bits starting at offset `off`, omitting positions in `I`. -/
def filterBits (off : Nat) : Nat → Finset Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, I, a =>
      let hi := filterBits (off + 1) n I a
      if off ∈ I then hi else 2 * hi + bitAt a off

private theorem filter_ico_split (off n : Nat) (I : Finset Nat) :
    (I.filter (fun j => off ≤ j ∧ j < off + (n + 1))).card =
      (if off ∈ I then 1 else 0) +
        (I.filter (fun j => off + 1 ≤ j ∧ j < off + 1 + n)).card := by
  let S1 := I.filter (fun j => off ≤ j ∧ j < off + (n + 1))
  let S2 := I.filter (fun j => off + 1 ≤ j ∧ j < off + 1 + n)
  have hdisj : off ∉ S2 := by
    simp only [S2, Finset.mem_filter]
    omega
  by_cases hmem : off ∈ I
  · have hEq : S1 = insert off S2 := by
      ext j
      simp only [S1, S2, Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hjI, hj1, hj2⟩
        by_cases hj0 : j = off
        · exact Or.inl hj0
        · exact Or.inr ⟨hjI, by omega, by omega⟩
      · rintro (rfl | ⟨hjI, hj1, hj2⟩)
        · exact ⟨hmem, le_rfl, by omega⟩
        · exact ⟨hjI, by omega, by omega⟩
    simp only [hmem, ↓reduceIte]
    change S1.card = 1 + S2.card
    rw [hEq, Finset.card_insert_of_notMem hdisj, Nat.add_comm]
  · have hEq : S1 = S2 := by
      ext j
      simp only [S1, S2, Finset.mem_filter]
      constructor
      · intro ⟨hjI, hj1, hj2⟩
        have hne : j ≠ off := fun h => hmem (h ▸ hjI)
        exact ⟨hjI, by omega, by omega⟩
      · intro ⟨hjI, hj1, hj2⟩
        exact ⟨hjI, by omega, by omega⟩
    simp only [hmem, ↓reduceIte, Nat.zero_add]
    exact congrArg Finset.card hEq

private theorem filter_ico_card_le (off n : Nat) (I : Finset Nat) :
    (I.filter (fun j => off ≤ j ∧ j < off + n)).card ≤ n := by
  have hsub : I.filter (fun j => off ≤ j ∧ j < off + n) ⊆ Finset.Ico off (off + n) := by
    intro j hj
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
  calc (I.filter (fun j => off ≤ j ∧ j < off + n)).card
      ≤ (Finset.Ico off (off + n)).card := Finset.card_le_card hsub
    _ = n := by simp [Nat.card_Ico]

/-- Deleting `|I ∩ [off, off + n)|` bit positions produces a value `< 2 ^ (n - deleted)`. -/
theorem filterBits_lt (off n : Nat) (I : Finset Nat) (a : Nat) :
    filterBits off n I a < 2 ^ (n - (I.filter (fun j => off ≤ j ∧ j < off + n)).card) := by
  induction n generalizing off with
  | zero =>
      simp [filterBits]
  | succ n ih =>
      unfold filterBits
      dsimp only
      have hsplit := filter_ico_split off n I
      have hle2 := filter_ico_card_le (off + 1) n I
      have hhi := ih (off + 1)
      by_cases hmem : off ∈ I
      · simp only [hmem, ↓reduceIte]
        rw [hsplit]
        simp only [hmem, ↓reduceIte]
        have hpow : n + 1 - (1 + (I.filter (fun j => off + 1 ≤ j ∧ j < off + 1 + n)).card) =
            n - (I.filter (fun j => off + 1 ≤ j ∧ j < off + 1 + n)).card := by omega
        rw [hpow]
        exact hhi
      · simp only [hmem, ↓reduceIte]
        rw [hsplit]
        simp only [hmem, ↓reduceIte, Nat.zero_add]
        have hpow : n + 1 - (I.filter (fun j => off + 1 ≤ j ∧ j < off + 1 + n)).card =
            (n - (I.filter (fun j => off + 1 ≤ j ∧ j < off + 1 + n)).card) + 1 := by omega
        rw [hpow, pow_succ']
        have hbit : bitAt a off < 2 := bitAt_lt_two a off
        omega

/-- `filterBits` depends only on unmasked bit positions in `[off, off + n)`. -/
theorem filterBits_eq_of_bitAt_eq (off n : Nat) (I : Finset Nat) (a b : Nat)
    (heq : ∀ j, off ≤ j → j < off + n → j ∉ I → bitAt a j = bitAt b j) :
    filterBits off n I a = filterBits off n I b := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
      unfold filterBits
      dsimp only
      have hhi : filterBits (off + 1) n I a = filterBits (off + 1) n I b :=
        ih (off + 1) (fun j hj1 hj2 hjI => heq j (by omega) (by omega) hjI)
      rw [hhi]
      split_ifs with hmem
      · rfl
      · have hb0 : bitAt a off = bitAt b off := heq off le_rfl (by omega) hmem
        rw [hb0]

/-- Preserving the highest differing bit preserves strict numerical inequality. -/
theorem filterBits_lt_of_msb (off n : Nat) (I : Finset Nat) (a b i : Nat)
    (hi1 : off ≤ i) (hi2 : i < off + n) (hiI : i ∉ I)
    (hbit : bitAt a i < bitAt b i)
    (habove : ∀ j, i < j → j < off + n → bitAt a j = bitAt b j) :
    filterBits off n I a < filterBits off n I b := by
  induction n generalizing off with
  | zero => omega
  | succ n ih =>
      unfold filterBits
      dsimp only
      by_cases hieq : i = off
      · subst hieq
        simp only [hiI, ↓reduceIte]
        have hhi : filterBits (i + 1) n I a = filterBits (i + 1) n I b :=
          filterBits_eq_of_bitAt_eq (i + 1) n I a b
            (fun j hj1 hj2 _ => habove j (by omega) (by omega))
        rw [hhi]
        omega
      · have hhi : filterBits (off + 1) n I a < filterBits (off + 1) n I b :=
          ih (off + 1) (by omega) (by omega)
            (fun j hj1 hj2 => habove j hj1 (by omega))
        split_ifs
        · exact hhi
        · have ha : bitAt a off < 2 := bitAt_lt_two a off
          have hb : bitAt b off < 2 := bitAt_lt_two b off
          omega

/-- Above `edgeType a b`, `bitAt a j = bitAt b j`, and at `edgeType a b`, `bitAt a < bitAt b`. -/
theorem bitAt_edgeType_spec {a b r : Nat} (hab : a < b) (hb : b < 2 ^ r) :
    edgeType a b < r ∧
      bitAt a (edgeType a b) < bitAt b (edgeType a b) ∧
      ∀ j, edgeType a b < j → bitAt a j = bitAt b j := by
  have hlt : edgeType a b < r := edgeType_lt hab hb
  let i := edgeType a b
  have hdiv : a / 2 ^ (i + 1) = b / 2 ^ (i + 1) := edgeType_spec a b
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := pow_succ 2 i
  have hqa : (a / 2 ^ i) / 2 = a / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, ← hpow]
  have hqb : (b / 2 ^ i) / 2 = b / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, ← hpow]
  have hqeq : (a / 2 ^ i) / 2 = (b / 2 ^ i) / 2 := by rw [hqa, hqb, hdiv]
  have hne : a / 2 ^ i ≠ b / 2 ^ i := by
    by_cases hi0 : i = 0
    · simp only [hi0, pow_zero, Nat.div_one]; omega
    · have hmin : i - 1 < i := by omega
      have := edgeType_min (a := a) (b := b) (j := i - 1) hmin
      have he : i - 1 + 1 = i := by omega
      rwa [he] at this
  have hle : a / 2 ^ i ≤ b / 2 ^ i := Nat.div_le_div_right (le_of_lt hab)
  have hbit_lt : bitAt a i < bitAt b i := by
    unfold bitAt
    omega
  refine ⟨hlt, hbit_lt, fun j hj => ?_⟩
  have hdivj : a / 2 ^ j = b / 2 ^ j := div_pow_eq_of_le (by omega) hdiv
  unfold bitAt
  rw [hdivj]

/-- **Rarest-`k`-buckets pigeonhole lemma.** Given non-negative weights `w : Fin r → Nat` and `k ≤ r`,
there exists a subset `I` of size `k` whose total weight satisfies `r * ∑ i ∈ I, w i ≤ k * ∑ i, w i`. -/
theorem exists_rarest_buckets (r k : Nat) (hk : k ≤ r) (w : Fin r → Nat) :
    ∃ I : Finset (Fin r), I.card = k ∧ r * ∑ i ∈ I, w i ≤ k * ∑ i : Fin r, w i := by
  let P : Finset (Finset (Fin r)) := (Finset.univ : Finset (Fin r)).powersetCard k
  obtain ⟨S0, hS0sub, hS0card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin r))) (by simpa using hk)
  have hPne : P.Nonempty := ⟨S0, Finset.mem_powersetCard.mpr ⟨hS0sub, hS0card⟩⟩
  obtain ⟨I, hIP, hImin⟩ := Finset.exists_min_image P (fun S => ∑ i ∈ S, w i) hPne
  have hIcard : I.card = k := (Finset.mem_powersetCard.mp hIP).2
  refine ⟨I, hIcard, ?_⟩
  have hswap : ∀ i ∈ I, ∀ j ∈ (Finset.univ \ I), w i ≤ w j := by
    intro i hi j hj
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    let I' := insert j (I.erase i)
    have hj' : j ∉ I.erase i := fun h => hjI (Finset.mem_of_mem_erase h)
    have hI'card : I'.card = k := by
      rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi, hIcard]
      have hpos : 0 < k := by rw [← hIcard]; exact Finset.card_pos.mpr ⟨i, hi⟩
      omega
    have hI'P : I' ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI'card⟩
    have hle := hImin I' hI'P
    have hsum1 : ∑ x ∈ I', w x = w j + ∑ x ∈ I.erase i, w x :=
      Finset.sum_insert hj'
    have hsum2 : ∑ x ∈ I, w x = w i + ∑ x ∈ I.erase i, w x :=
      (Finset.add_sum_erase I w hi).symm
    omega
  let J := (Finset.univ : Finset (Fin r)) \ I
  have hJcard : J.card = r - k := by
    dsimp only [J]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hIcard]
  have hpair : ∀ i ∈ I, J.card * w i ≤ ∑ j ∈ J, w j := by
    intro i hi
    calc J.card * w i = ∑ _j ∈ J, w i := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ J, w j := Finset.sum_le_sum (fun j hj => hswap i hi j hj)
  have hsum : J.card * ∑ i ∈ I, w i ≤ I.card * ∑ j ∈ J, w j := by
    calc J.card * ∑ i ∈ I, w i
        = ∑ i ∈ I, J.card * w i := by rw [Finset.mul_sum]
      _ ≤ ∑ _i ∈ I, ∑ j ∈ J, w j := Finset.sum_le_sum hpair
      _ = I.card * ∑ j ∈ J, w j := by rw [Finset.sum_const, smul_eq_mul]
  have hsplit : ∑ i : Fin r, w i = (∑ i ∈ I, w i) + ∑ j ∈ J, w j := by
    have hsd := Finset.sum_sdiff (Finset.subset_univ I) (f := w)
    change (∑ j ∈ J, w j) + ∑ i ∈ I, w i = ∑ i : Fin r, w i at hsd
    omega
  rw [hIcard, hJcard] at hsum
  calc r * ∑ i ∈ I, w i
      = ((r - k) + k) * ∑ i ∈ I, w i := by rw [Nat.sub_add_cancel hk]
    _ = (r - k) * ∑ i ∈ I, w i + k * ∑ i ∈ I, w i := Nat.add_mul _ _ _
    _ ≤ k * ∑ j ∈ J, w j + k * ∑ i ∈ I, w i := Nat.add_le_add_right hsum _
    _ = k * ((∑ i ∈ I, w i) + ∑ j ∈ J, w j) := by rw [Nat.mul_add, Nat.add_comm]
    _ = k * ∑ i : Fin r, w i := by rw [← hsplit]

/-- **Valiant (1977) Simultaneous Bit-Bucket Depth Reduction.**
For every `G : CompDAG B d` with `B ≤ 2 ^ r` and every `k ≤ r`, deleting the tails of the `k`
rarest `edgeType` bit-buckets yields a cut set `K` with `K.card * r ≤ k * G.edges.card`
(hence `≤ k * d * B`) and a cut height `< 2 ^ (r - k)`, bounding every `K`-avoiding path to
strictly fewer than `2 ^ (r - k)` edges. -/
theorem valiant_bit_bucket_depth_reduction {B d : Nat} (G : CompDAG B d)
    (r : Nat) (hB : B ≤ 2 ^ r) (k : Nat) (hk : k ≤ r) :
    ∃ (K : Finset (Fin B)) (ht : Fin B → Nat),
      K.card * r ≤ k * G.edges.card ∧
      K.card * r ≤ k * (d * B) ∧
      G.IsCutHeight K (2 ^ (r - k)) ht ∧
      ∀ {n : Nat} {u v : Fin B}, AvoidPath G K n u v → n < 2 ^ (r - k) := by
  let buck : Fin r → Finset (Fin B × Fin B) :=
    fun i => G.edges.filter (fun e => edgeType e.1.val e.2.val = i.val)
  obtain ⟨I, hIcard, hIsum⟩ := exists_rarest_buckets r k hk (fun i => (buck i).card)
  let K : Finset (Fin B) := I.biUnion (fun i => (buck i).image Prod.fst)
  let INat : Finset Nat := I.image Fin.val
  have hINat_card : INat.card = k := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, hIcard]
  have hINat_sub : INat.filter (fun j => 0 ≤ j ∧ j < 0 + r) = INat := by
    apply Finset.filter_true_of_mem
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
    exact ⟨Nat.zero_le _, by simp [i.isLt]⟩
  let ht : Fin B → Nat := fun v => filterBits 0 r INat v.val
  have hKcard : K.card ≤ ∑ i ∈ I, (buck i).card := by
    calc K.card ≤ ∑ i ∈ I, ((buck i).image Prod.fst).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ I, (buck i).card := Finset.sum_le_sum (fun i _ => Finset.card_image_le)
  have hpart : ∑ i : Fin r, (buck i).card ≤ G.edges.card := by
    have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        ∀ j ∈ (Finset.univ : Finset (Fin r)), i ≠ j → Disjoint (buck i) (buck j) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro e hei hej
      have h1 := (Finset.mem_filter.mp hei).2
      have h2 := (Finset.mem_filter.mp hej).2
      exact hij (Fin.ext (by omega))
    rw [← Finset.card_biUnion hdisj]
    apply Finset.card_le_card
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    exact (Finset.mem_filter.mp hei).1
  have hKedges : K.card * r ≤ k * G.edges.card := by
    calc K.card * r ≤ (∑ i ∈ I, (buck i).card) * r := Nat.mul_le_mul_right r hKcard
      _ = r * ∑ i ∈ I, (buck i).card := Nat.mul_comm _ _
      _ ≤ k * ∑ i : Fin r, (buck i).card := hIsum
      _ ≤ k * G.edges.card := Nat.mul_le_mul_left k hpart
  have hKdB : K.card * r ≤ k * (d * B) :=
    le_trans hKedges (Nat.mul_le_mul_left k G.card_edges_le)
  have hcut : G.IsCutHeight K (2 ^ (r - k)) ht := by
    refine ⟨fun v => ?_, fun v u hu huK => ?_⟩
    · have hfb := filterBits_lt 0 r INat v.val
      dsimp only [ht]
      rw [hINat_sub, hINat_card] at hfb
      exact hfb
    · have huv : u.val < v.val := G.pred_lt v u hu
      have hv_lt : v.val < 2 ^ r := lt_of_lt_of_le v.isLt hB
      obtain ⟨hlt, hbit, habove⟩ := bitAt_edgeType_spec huv hv_lt
      have hnotI : edgeType u.val v.val ∉ INat := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, hiI, hieq⟩
        apply huK
        apply Finset.mem_biUnion.mpr
        refine ⟨i, hiI, Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨(G.mem_edges (u, v)).mpr hu, hieq.symm⟩
      exact filterBits_lt_of_msb 0 r INat u.val v.val (edgeType u.val v.val)
        (Nat.zero_le _) (by simpa using hlt) hnotI hbit
        (fun j hj1 _ => habove j hj1)
  exact ⟨K, ht, hKedges, hKdB, hcut, fun hp => (G.avoidPath_len_lt hcut hp).2⟩

/-- Simultaneous bit-bucket depth reduction compiles to a black pebbling of `compDAGToPebDAG`. -/
theorem compDAG_simultaneous_black_pebbling_ub {B : Nat} (G : CompDAG B 2)
    (r : Nat) (hr : B ≤ 2 ^ r) (k : Nat) (hk : k ≤ r) :
    ∃ K : Finset (Fin B),
      K.card * r ≤ k * (2 * B) ∧
      BlackPebblable (compDAGToPebDAG G) (K.card + (2 ^ (r - k) + 1)) := by
  obtain ⟨K, _, _, hKdB, hcut, _⟩ := valiant_bit_bucket_depth_reduction G r hr k hk
  exact ⟨K, hKdB, compDAG_cut_height_blackPebblable G hcut⟩

/-! ## Section 3: Multi-Pushdown DAGs (`PushdownDAG`, Class `H_r(B)`) & Non-Crossing Quotient -/

/-- A single non-crossing forward matching layer on `Fin B`: every vertex has out-degree `≤ 1` and
in-degree `≤ 1`, edges go forward (`u < v`), and no two edges cross (`u₁ < u₂ < v₁ → v₂ ≤ v₁`). -/
structure NonCrossingLayer (B : Nat) where
  -- Optional unique forward edge target `next u = some v` with `u < v`.
  next : Fin B → Option (Fin B)
  -- Forward orientation: every edge goes to a strictly larger index.
  lt_of_some : ∀ {u v : Fin B}, next u = some v → u.val < v.val
  -- Bounded in-degree `≤ 1`: targets are unique.
  inj : ∀ {u₁ u₂ v : Fin B}, next u₁ = some v → next u₂ = some v → u₁ = u₂
  -- Non-crossing LIFO property: `u₁ < u₂ < v₁` and `(u₁, v₁), (u₂, v₂)` implies `v₂ ≤ v₁`.
  noncrossing : ∀ {u₁ u₂ v₁ v₂ : Fin B},
    u₁.val < u₂.val → next u₁ = some v₁ → next u₂ = some v₂ →
    u₂.val < v₁.val → v₂.val ≤ v₁.val

/-- Unique incoming predecessor in a `NonCrossingLayer` for `v : Fin B`, if any. -/
noncomputable def NonCrossingLayer.prevOpt {B : Nat} (L : NonCrossingLayer B) (v : Fin B) :
    Option (Fin B) :=
  by
    classical
    exact ((Finset.univ : Finset (Fin B)).filter (fun u => L.next u = some v)).toList.head?

/-- Specification of `NonCrossingLayer.prevOpt`. -/
theorem NonCrossingLayer.prevOpt_spec {B : Nat} (L : NonCrossingLayer B) (u v : Fin B) :
    L.prevOpt v = some u ↔ L.next u = some v := by
  classical
  let S : Finset (Fin B) := (Finset.univ : Finset (Fin B)).filter (fun x => L.next x = some v)
  have hS : ∀ x, x ∈ S ↔ L.next x = some v := by
    intro x; simp [S]
  change S.toList.head? = some u ↔ L.next u = some v
  constructor
  · intro h
    have hmem : u ∈ S.toList := List.mem_of_head? h
    exact (hS u).mp (Finset.mem_toList.mp hmem)
  · intro huv
    have huS : u ∈ S := (hS u).mpr huv
    have hsing : ∀ x ∈ S, x = u := fun x hx => L.inj ((hS x).mp hx) huv
    cases hlist : S.toList with
    | nil =>
        have hmem : u ∈ S.toList := Finset.mem_toList.mpr huS
        rw [hlist] at hmem
        simp at hmem
    | cons a rest =>
        have haS : a ∈ S := Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_self)
        have haeq : a = u := hsing a haS
        simp [haeq]

/-- A multi-pushdown DAG `G ∈ H_r(B)`: control spine `(v - 1, v)` plus `r` non-crossing layers. -/
structure PushdownDAG (B r : Nat) where
  -- The `r` non-crossing forward matching layers.
  layers : Fin r → NonCrossingLayer B

private def spinePredList (B : Nat) (v : Fin B) : List (Fin B) :=
  if h : 0 < v.val then [⟨v.val - 1, by omega⟩] else []

private theorem mem_spinePredList {B : Nat} (u v : Fin B) :
    u ∈ spinePredList B v ↔ 0 < v.val ∧ u.val + 1 = v.val := by
  unfold spinePredList
  by_cases h : 0 < v.val
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro heq; have hv := congrArg Fin.val heq; simp only at hv; exact ⟨h, by omega⟩
    · intro ⟨_, huv⟩; exact Fin.ext (by simp only; omega)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hv; exact absurd hv h

private theorem spinePredList_length_le {B : Nat} (v : Fin B) : (spinePredList B v).length ≤ 1 := by
  unfold spinePredList
  by_cases h : 0 < v.val <;> simp [h]

/-- Compile a `PushdownDAG B r` into a `CompDAG B (r + 1)` (`1` spine edge + `r` layer edges). -/
noncomputable def PushdownDAG.toCompDAG {B r : Nat} (G : PushdownDAG B r) : CompDAG B (r + 1) where
  preds v := spinePredList B v ++ (List.finRange r).filterMap (fun j => (G.layers j).prevOpt v)
  pred_lt := by
    intro v u hu
    simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and] at hu
    rcases hu with hsp | ⟨j, hj⟩
    · have hsp' := (mem_spinePredList u v).mp hsp
      omega
    · exact (G.layers j).lt_of_some ((G.layers j).prevOpt_spec u v |>.mp hj)
  deg_le := by
    intro v
    rw [List.length_append]
    have h1 := spinePredList_length_le v
    have h2 : ((List.finRange r).filterMap (fun j => (G.layers j).prevOpt v)).length ≤
        (List.finRange r).length :=
      List.length_filterMap_le (f := fun j => (G.layers j).prevOpt v) (l := List.finRange r)
    rw [List.length_finRange] at h2
    omega

/-- Edge membership characterization for `PushdownDAG.toCompDAG`. -/
theorem PushdownDAG.mem_preds_iff {B r : Nat} (G : PushdownDAG B r) (u v : Fin B) :
    u ∈ G.toCompDAG.preds v ↔
      (0 < v.val ∧ u.val + 1 = v.val) ∨ ∃ j : Fin r, (G.layers j).next u = some v := by
  unfold PushdownDAG.toCompDAG
  dsimp only
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro (hsp | ⟨j, hj⟩)
    · exact Or.inl ((mem_spinePredList u v).mp hsp)
    · exact Or.inr ⟨j, (G.layers j).prevOpt_spec u v |>.mp hj⟩
  · rintro (hsp | ⟨j, hj⟩)
    · exact Or.inl ((mem_spinePredList u v).mpr hsp)
    · exact Or.inr ⟨j, (G.layers j).prevOpt_spec u v |>.mpr hj⟩

/-- Set of strictly forward quotient block-pairs `(a, b)` induced by a non-crossing layer under a
monotone block assignment `blk : Fin B → Fin q`. -/
noncomputable def quotientActivePairs {B q : Nat} (L : NonCrossingLayer B)
    (blk : Fin B → Fin q) : Finset (Fin q × Fin q) :=
  by
    classical
    exact (Finset.univ : Finset (Fin q × Fin q)).filter (fun p =>
      p.1.val < p.2.val ∧ ∃ u v : Fin B, L.next u = some v ∧ blk u = p.1 ∧ blk v = p.2)

/-- **Non-crossing quotient invariant.** Under any monotone block projection `blk`, the induced
inter-block relation `quotientActivePairs L blk` still forbids `a₁ < a₂ < b₁ < b₂`. -/
theorem noncrossing_quotient_is_noncrossing {B q : Nat} (L : NonCrossingLayer B)
    (blk : Fin B → Fin q) (hmono : ∀ {x y : Fin B}, blk x < blk y → x.val < y.val)
    {a₁ a₂ b₁ b₂ : Fin q}
    (h₁ : (a₁, b₁) ∈ quotientActivePairs L blk)
    (h₂ : (a₂, b₂) ∈ quotientActivePairs L blk)
    (ha : a₁.val < a₂.val) (hab : a₂.val < b₁.val) :
    b₂.val ≤ b₁.val := by
  classical
  obtain ⟨_, u₁, v₁, huv₁, hu₁, hv₁⟩ := (Finset.mem_filter.mp h₁).2
  obtain ⟨_, u₂, v₂, huv₂, hu₂, hv₂⟩ := (Finset.mem_filter.mp h₂).2
  have hu₁₂ : u₁.val < u₂.val := hmono (by rw [hu₁, hu₂]; exact ha)
  have hu₂v₁ : u₂.val < v₁.val := hmono (by rw [hu₂, hv₁]; exact hab)
  have hv₂₁ : v₂.val ≤ v₁.val := L.noncrossing hu₁₂ huv₁ huv₂ hu₂v₁
  by_contra hlt
  have hbv : b₁.val < b₂.val := Nat.lt_of_not_le hlt
  have hv₁₂ : v₁.val < v₂.val := hmono (by rw [hv₁, hv₂]; exact hbv)
  omega

/-- **Quotient sparsity lemma (`≤ 2 * q`).** Every non-crossing layer on `B` vertices projected onto
`q` monotone blocks induces at most `2 * q` distinct strictly forward block pairs `(a, b)`. -/
theorem noncrossing_quotient_card_le {B q : Nat} (L : NonCrossingLayer B)
    (blk : Fin B → Fin q) (hmono : ∀ {x y : Fin B}, blk x < blk y → x.val < y.val) :
    (quotientActivePairs L blk).card ≤ 2 * q := by
  classical
  let A := quotientActivePairs L blk
  let MaxB : Finset (Fin q × Fin q) :=
    A.filter (fun p => ∀ b' : Fin q, (p.1, b') ∈ A → b'.val ≤ p.2.val)
  let MinA : Finset (Fin q × Fin q) :=
    A.filter (fun p => ∀ a' : Fin q, (a', p.2) ∈ A → p.1.val ≤ a'.val)
  have hcov : A ⊆ MaxB ∪ MinA := by
    intro ⟨a, b⟩ hp
    rw [Finset.mem_union]
    by_cases hM : ∀ b' : Fin q, (a, b') ∈ A → b'.val ≤ b.val
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hM⟩)
    · right
      refine Finset.mem_filter.mpr ⟨hp, fun a' ha' => ?_⟩
      by_contra hlt
      have haa' : a'.val < a.val := Nat.lt_of_not_le hlt
      push Not at hM
      obtain ⟨b', hb', _⟩ := hM
      have hab : a.val < b.val := (Finset.mem_filter.mp hp).2.1
      have hcontr : b'.val ≤ b.val :=
        noncrossing_quotient_is_noncrossing L blk hmono ha' hb' haa' hab
      omega
  have hMax_card : MaxB.card ≤ q := by
    have hinj : (MaxB : Set (Fin q × Fin q)).InjOn Prod.fst := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      subst heq
      have h1A := (Finset.mem_filter.mp h₁).1
      have h1M := (Finset.mem_filter.mp h₁).2
      have h2A := (Finset.mem_filter.mp h₂).1
      have h2M := (Finset.mem_filter.mp h₂).2
      have hle1 := h1M b₂ h2A
      have hle2 := h2M b₁ h1A
      exact Prod.ext rfl (Fin.ext (le_antisymm hle2 hle1))
    calc MaxB.card = (MaxB.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = q := Finset.card_fin q
  have hMin_card : MinA.card ≤ q := by
    have hinj : (MinA : Set (Fin q × Fin q)).InjOn Prod.snd := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      subst heq
      have h1A := (Finset.mem_filter.mp h₁).1
      have h1M := (Finset.mem_filter.mp h₁).2
      have h2A := (Finset.mem_filter.mp h₂).1
      have h2M := (Finset.mem_filter.mp h₂).2
      have hle1 := h1M a₂ h2A
      have hle2 := h2M a₁ h1A
      exact Prod.ext (Fin.ext (le_antisymm hle1 hle2)) rfl
    calc MinA.card = (MinA.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = q := Finset.card_fin q
  calc A.card ≤ (MaxB ∪ MinA).card := Finset.card_le_card hcov
    _ ≤ MaxB.card + MinA.card := Finset.card_union_le _ _
    _ ≤ q + q := Nat.add_le_add hMax_card hMin_card
    _ = 2 * q := by omega

/-! ## Section 4: Concrete Multi-Tape TM Model (`DetMultiTapeTM k`) & Block Computation Graph -/

/-- Work-tape alphabet for multi-tape Turing machines: blank, `0`, `1`, and sentinel mark. -/
inductive Sym : Type
  | blank : Sym
  | zero : Sym
  | one : Sym
  | mark : Sym
  deriving DecidableEq, Repr

/-- Convert a Boolean bit to its tape symbol. -/
def Sym.ofBool : Bool → Sym
  | false => Sym.zero
  | true => Sym.one

/-- Binary words as lists of Booleans. -/
abbrev Word := List Bool

/-- Tape head movement direction. -/
inductive Move : Type
  | left : Move
  | stay : Move
  | right : Move
  deriving DecidableEq, Repr

/-- Integer delta of a head movement. -/
def Move.delta : Move → Int
  | Move.left => -1
  | Move.stay => 0
  | Move.right => 1

/-- Bounded displacement `|Move.delta m| ≤ 1`. -/
theorem Move.abs_delta_le (m : Move) : -1 ≤ m.delta ∧ m.delta ≤ 1 := by
  cases m <;> simp [Move.delta]

/-- Concrete deterministic `k`-tape Turing machine with absorbing halt states. -/
structure DetMultiTapeTM (k : Nat) where
  -- Number of control states (always `≥ 1` via `init`).
  numStates : Nat
  -- Initial control state.
  init : Fin numStates
  -- Halting output predicate (`none` = running, `some b` = halting with answer `b`).
  haltOut : Fin numStates → Option Bool
  -- Deterministic transition function mapping state and `k` scanned symbols to next state and actions.
  trans : Fin numStates → (Fin k → Sym) → Fin numStates × (Fin k → Sym × Move)

/-- Runtime configuration of a `k`-tape TM: control state, head positions in `ℤ`, and tapes `ℤ → Sym`. -/
structure TMConfig (k : Nat) (Q : Nat) where
  -- Current control state.
  state : Fin Q
  -- Current head coordinates on each of the `k` tapes.
  heads : Fin k → Int
  -- Current tape contents indexed by integer cell position.
  tapes : Fin k → Int → Sym

/-- Initial input symbol at integer cell `i` on tape `0`. -/
def initInputCell (x : Word) (i : Int) : Sym :=
  if 0 ≤ i then
    match x[i.toNat]? with
    | some b => Sym.ofBool b
    | none => Sym.blank
  else Sym.blank

/-- Initial configuration of `M : DetMultiTapeTM k` on input `x` (when `1 ≤ k`). -/
def DetMultiTapeTM.initCfg {k : Nat} (M : DetMultiTapeTM k) (x : Word) :
    TMConfig k M.numStates where
  state := M.init
  heads := fun _ => 0
  tapes j i := if j.val = 0 then initInputCell x i else Sym.blank

/-- Single transition step of `M`, absorbing once `haltOut cfg.state` is `some _`. -/
def DetMultiTapeTM.step {k : Nat} (M : DetMultiTapeTM k) (cfg : TMConfig k M.numStates) :
    TMConfig k M.numStates :=
  if (M.haltOut cfg.state).isSome then cfg
  else
    let read : Fin k → Sym := fun j => cfg.tapes j (cfg.heads j)
    let act := M.trans cfg.state read
    { state := act.1
      heads := fun j => cfg.heads j + (act.2 j).2.delta
      tapes := fun j pos =>
        if pos = cfg.heads j then (act.2 j).1 else cfg.tapes j pos }

/-- Configuration of `M` after `t` steps on input `x`. -/
def DetMultiTapeTM.run {k : Nat} (M : DetMultiTapeTM k) (x : Word) (t : Nat) :
    TMConfig k M.numStates :=
  (M.step)^[t] (M.initCfg x)

/-- Observation of halting output on a configuration. -/
def DetMultiTapeTM.observe {k : Nat} (M : DetMultiTapeTM k) (cfg : TMConfig k M.numStates) :
    Option Bool :=
  M.haltOut cfg.state

/-- Stepping preserves any already-halted configuration. -/
theorem DetMultiTapeTM.step_of_halted {k : Nat} (M : DetMultiTapeTM k)
    {cfg : TMConfig k M.numStates} {b : Bool} (h : M.observe cfg = some b) :
    M.step cfg = cfg := by
  unfold DetMultiTapeTM.step
  unfold DetMultiTapeTM.observe at h
  simp [h]

/-- Once halted at step `t₀`, `M` remains at the identical configuration for all `t ≥ t₀`. -/
theorem DetMultiTapeTM.iterate_step_of_halted {k : Nat} (M : DetMultiTapeTM k)
    {cfg : TMConfig k M.numStates} {b : Bool} (h : M.observe cfg = some b) (n : Nat) :
    (M.step)^[n] cfg = cfg := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, M.step_of_halted h]

/-- Halting is monotone in step budget `t₁ ≤ t₂`. -/
theorem DetMultiTapeTM.run_mono {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) {b : Bool}
    (h : M.observe (M.run x t₁) = some b) :
    M.run x t₂ = M.run x t₁ := by
  have hadd : t₂ = (t₂ - t₁) + t₁ := by omega
  unfold DetMultiTapeTM.run
  rw [hadd, Function.iterate_add_apply]
  exact M.iterate_step_of_halted h (t₂ - t₁)

/-- `M` decides language `L` within time bound `T : Nat → Nat`. -/
def DecidesIn {k : Nat} (M : DetMultiTapeTM k) (L : Word → Bool) (T : Nat → Nat) : Prop :=
  ∀ x : Word, M.observe (M.run x (T x.length)) = some (L x)

/-- Swap accepting and rejecting halting states of `M`. -/
def invertTM {k : Nat} (M : DetMultiTapeTM k) : DetMultiTapeTM k where
  numStates := M.numStates
  init := M.init
  haltOut s := (M.haltOut s).map Bool.not
  trans := M.trans

/-- `invertTM M` computes the exact same configurations as `M` at every step `t`. -/
theorem invertTM_step_eq {k : Nat} (M : DetMultiTapeTM k) (cfg : TMConfig k M.numStates) :
    (invertTM M).step cfg = M.step cfg := by
  unfold DetMultiTapeTM.step invertTM
  simp

/-- `invertTM M` matches `M` after `t` steps on any input `x`. -/
theorem invertTM_run_eq {k : Nat} (M : DetMultiTapeTM k) (x : Word) (t : Nat) :
    (invertTM M).run x t = M.run x t := by
  unfold DetMultiTapeTM.run
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, invertTM_step_eq]

/-- `invertTM M` decides the complement language `! L` in the exact same step bound `T`. -/
theorem invertTM_decides {k : Nat} {M : DetMultiTapeTM k} {L : Word → Bool} {T : Nat → Nat}
    (h : DecidesIn M L T) :
    DecidesIn (invertTM M) (fun x => ! L x) T := by
  intro x
  change ((invertTM M).haltOut ((invertTM M).run x (T x.length)).state) = some (! L x)
  rw [invertTM_run_eq]
  change ((M.haltOut (M.run x (T x.length)).state).map Bool.not) = some (! L x)
  have hx := h x
  unfold DetMultiTapeTM.observe at hx
  rw [hx]
  rfl

/-! ### Block-Respecting Partition of `DetMultiTapeTM k` (`PushdownDAG B (2 * k)`) -/

/-- Head move per step is bounded by `1` cell on every tape. -/
theorem DetMultiTapeTM.step_head_diff_le {k : Nat} (M : DetMultiTapeTM k)
    (cfg : TMConfig k M.numStates) (j : Fin k) :
    cfg.heads j - 1 ≤ (M.step cfg).heads j ∧ (M.step cfg).heads j ≤ cfg.heads j + 1 := by
  unfold DetMultiTapeTM.step
  split_ifs
  · omega
  · dsimp only
    have hm := Move.abs_delta_le ((M.trans cfg.state (fun j' => cfg.tapes j' (cfg.heads j'))).2 j).2
    omega

/-- After `s` steps, every tape head has moved by at most `s` cells. -/
theorem DetMultiTapeTM.iterate_head_diff_le {k : Nat} (M : DetMultiTapeTM k)
    (cfg : TMConfig k M.numStates) (s : Nat) (j : Fin k) :
    cfg.heads j - (s : Int) ≤ ((M.step)^[s] cfg).heads j ∧
      ((M.step)^[s] cfg).heads j ≤ cfg.heads j + (s : Int) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Function.iterate_succ_apply']
      have h1 := M.step_head_diff_le ((M.step)^[s] cfg) j
      omega

/-- Block index `p / b` of tape position `p : Int` for block size `b ≥ 1`. -/
def blkOfPos (b : Nat) (p : Int) : Int := p / (b : Int)

/-- Moving at most `b` cells shifts `blkOfPos b` by at most `1` block. -/
theorem blkOfPos_step_diff_le {b : Nat} (hb : 1 ≤ b) {p q : Int}
    (hlo : p - (b : Int) ≤ q) (hhi : q ≤ p + (b : Int)) :
    blkOfPos b p - 1 ≤ blkOfPos b q ∧ blkOfPos b q ≤ blkOfPos b p + 1 := by
  unfold blkOfPos
  have hbpos : (0 : Int) < (b : Int) := Int.natCast_pos.mpr hb
  have h1 : (p - (b : Int)) / (b : Int) = p / (b : Int) - 1 := by
    rw [Int.sub_ediv_of_dvd _ dvd_rfl, Int.ediv_self (ne_of_gt hbpos)]
  have h2 : (p + (b : Int)) / (b : Int) = p / (b : Int) + 1 := by
    rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (ne_of_gt hbpos)]
  constructor
  · rw [← h1]
    exact Int.ediv_le_ediv hbpos hlo
  · rw [← h2]
    exact Int.ediv_le_ediv hbpos hhi

/-- Head block sequence `h_t` of tape `j` at phase `t` (`t * b` steps). -/
def phaseHeadBlk {k : Nat} (M : DetMultiTapeTM k) (x : Word) (b : Nat) (j : Fin k) (t : Nat) :
    Int :=
  blkOfPos b ((M.run x (t * b)).heads j)

/-- Between consecutive phases `t` and `t + 1`, `phaseHeadBlk` changes by at most `1`. -/
theorem phaseHeadBlk_step_le {k : Nat} (M : DetMultiTapeTM k) (x : Word) {b : Nat}
    (hb : 1 ≤ b) (j : Fin k) (t : Nat) :
    phaseHeadBlk M x b j t - 1 ≤ phaseHeadBlk M x b j (t + 1) ∧
      phaseHeadBlk M x b j (t + 1) ≤ phaseHeadBlk M x b j t + 1 := by
  unfold phaseHeadBlk
  have hmul : (t + 1) * b = b + t * b := by ring
  unfold DetMultiTapeTM.run
  rw [hmul, Function.iterate_add_apply]
  have hdiff := M.iterate_head_diff_le ((M.step)^[t * b] (M.initCfg x)) b j
  exact blkOfPos_step_diff_le hb hdiff.1 hdiff.2

/-- Left-excursion relation on a unit-step integer trajectory `c : Nat → Int`: phase `u` jumps forward
to phase `t` (`u + 1 < t`) across a strict leftward excursion (`c z ≤ tgt - 2` for `u < z < t`) to the
block `tgt = c t + 1` entered rightward at `t` (`c t = c (t - 1) + 1`). -/
def IsLeftExc (c : Nat → Int) (u t : Nat) : Prop :=
  u + 1 < t ∧
    c t = c (t - 1) + 1 ∧
    (c u - (c t + 1) = -1 ∨ c u - (c t + 1) = 0 ∨ c u - (c t + 1) = 1) ∧
    ∀ z, u < z → z < t → c z ≤ (c t + 1) - 2

/-- Right-excursion relation on a unit-step integer trajectory `c`: phase `u` jumps forward to `t`
across a strict rightward excursion (`c z ≥ tgt + 2` for `u < z < t`) to `tgt = c t - 1`. -/
def IsRightExc (c : Nat → Int) (u t : Nat) : Prop :=
  u + 1 < t ∧
    c t = c (t - 1) - 1 ∧
    (c u - (c t - 1) = -1 ∨ c u - (c t - 1) = 0 ∨ c u - (c t - 1) = 1) ∧
    ∀ z, u < z → z < t → (c t - 1) + 2 ≤ c z

private theorem isLeftExc_endpoints (c : Nat → Int)
    (hstep : ∀ t, c t - 1 ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1)
    {u t : Nat} (h : IsLeftExc c u t) :
    c u = c t ∧ c (u + 1) = c u - 1 := by
  rcases h with ⟨hut, _, hclose, hz⟩
  have h1 := hz (u + 1) (by omega) hut
  have hs := hstep u
  omega

private theorem isRightExc_endpoints (c : Nat → Int)
    (hstep : ∀ t, c t - 1 ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1)
    {u t : Nat} (h : IsRightExc c u t) :
    c u = c t ∧ c (u + 1) = c u + 1 := by
  rcases h with ⟨hut, _, hclose, hz⟩
  have h1 := hz (u + 1) (by omega) hut
  have hs := hstep u
  omega

/-- Left excursions form a non-crossing forward matching layer. -/
noncomputable def leftExcLayer (B : Nat) (c : Nat → Int)
    (hstep : ∀ t, c t - 1 ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1) :
    NonCrossingLayer B where
  next u :=
    letI := Classical.propDecidable
    ((Finset.univ : Finset (Fin B)).filter (fun t => IsLeftExc c u.val t.val)).toList.head?
  lt_of_some := by
    classical
    intro u v huv
    have hmem : v ∈ ((Finset.univ : Finset (Fin B)).filter (fun t => IsLeftExc c u.val t.val)).toList :=
      List.mem_of_head? huv
    have hfil := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    exact Nat.lt_trans (Nat.lt_succ_self u.val) hfil.1
  inj := by
    classical
    intro u₁ u₂ v h₁ h₂
    have hm₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h₁))).2
    have hm₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h₂))).2
    by_contra hne
    have hneq : u₁.val ≠ u₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hneq with hlt | hlt
    · have hz := hm₁.2.2.2 u₂.val hlt (Nat.lt_trans (Nat.lt_succ_self _) hm₂.1)
      have hm₂c := hm₂.2.2.1
      omega
    · have hz := hm₂.2.2.2 u₁.val hlt (Nat.lt_trans (Nat.lt_succ_self _) hm₁.1)
      have hm₁c := hm₁.2.2.1
      omega
  noncrossing := by
    classical
    intro u₁ u₂ v₁ v₂ hu₁₂ h₁ h₂ hu₂v₁
    have hm₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h₁))).2
    have hm₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h₂))).2
    have he₁ := isLeftExc_endpoints c hstep hm₁
    have he₂ := isLeftExc_endpoints c hstep hm₂
    by_contra hlt
    have hv₁₂ : v₁.val < v₂.val := Nat.lt_of_not_le hlt
    have hcz₁ : c u₂.val ≤ c v₁.val - 1 := by
      have := hm₁.2.2.2 u₂.val hu₁₂ hu₂v₁
      omega
    have hcz₂ : c v₁.val ≤ c v₂.val - 1 := by
      have := hm₂.2.2.2 v₁.val hu₂v₁ hv₁₂
      omega
    omega

/-- Right excursions form a non-crossing forward matching layer. -/
noncomputable def rightExcLayer (B : Nat) (c : Nat → Int)
    (hstep : ∀ t, c t - 1 ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1) :
    NonCrossingLayer B where
  next u :=
    letI := Classical.propDecidable
    ((Finset.univ : Finset (Fin B)).filter (fun t => IsRightExc c u.val t.val)).toList.head?
  lt_of_some := by
    classical
    intro u v huv
    have hmem : v ∈ ((Finset.univ : Finset (Fin B)).filter (fun t => IsRightExc c u.val t.val)).toList :=
      List.mem_of_head? huv
    have hfil := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    exact Nat.lt_trans (Nat.lt_succ_self u.val) hfil.1
  inj := by
    classical
    intro u₁ u₂ v h₁ h₂
    have hm₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h₁))).2
    have hm₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h₂))).2
    by_contra hne
    have hneq : u₁.val ≠ u₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hneq with hlt | hlt
    · have hz := hm₁.2.2.2 u₂.val hlt (Nat.lt_trans (Nat.lt_succ_self _) hm₂.1)
      have hm₂c := hm₂.2.2.1
      omega
    · have hz := hm₂.2.2.2 u₁.val hlt (Nat.lt_trans (Nat.lt_succ_self _) hm₁.1)
      have hm₁c := hm₁.2.2.1
      omega
  noncrossing := by
    classical
    intro u₁ u₂ v₁ v₂ hu₁₂ h₁ h₂ hu₂v₁
    have hm₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h₁))).2
    have hm₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h₂))).2
    have he₁ := isRightExc_endpoints c hstep hm₁
    have he₂ := isRightExc_endpoints c hstep hm₂
    by_contra hlt
    have hv₁₂ : v₁.val < v₂.val := Nat.lt_of_not_le hlt
    have hcz₁ : c v₁.val + 1 ≤ c u₂.val := by
      have := hm₁.2.2.2 u₂.val hu₁₂ hu₂v₁
      omega
    have hcz₂ : c v₂.val + 1 ≤ c v₁.val := by
      have := hm₂.2.2.2 v₁.val hu₂v₁ hv₁₂
      omega
    omega

/-- Edge specification for `leftExcLayer`: `u ↦ v` iff `IsLeftExc c u.val v.val`. -/
theorem leftExcLayer_next_iff (B : Nat) (c : Nat → Int)
    (hstep : ∀ t, c t - 1 ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1) (u v : Fin B) :
    (leftExcLayer B c hstep).next u = some v ↔ IsLeftExc c u.val v.val := by
  classical
  let S := (Finset.univ : Finset (Fin B)).filter (fun t => IsLeftExc c u.val t.val)
  have hsing : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂
    have h₁ := (Finset.mem_filter.mp ht₁).2
    have h₂ := (Finset.mem_filter.mp ht₂).2
    have he₁ := isLeftExc_endpoints c hstep h₁
    have he₂ := isLeftExc_endpoints c hstep h₂
    by_contra hne
    have hneq : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hneq with hlt | hlt
    · have hz := h₂.2.2.2 t₁.val (Nat.lt_trans (Nat.lt_succ_self _) h₁.1) hlt
      omega
    · have hz := h₁.2.2.2 t₂.val (Nat.lt_trans (Nat.lt_succ_self _) h₂.1) hlt
      omega
  change S.toList.head? = some v ↔ IsLeftExc c u.val v.val
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h))).2
  · intro hv
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    cases hlist : S.toList with
    | nil =>
        have hmem : v ∈ S.toList := Finset.mem_toList.mpr hvS
        rw [hlist] at hmem
        simp at hmem
    | cons a rest =>
        have haS : a ∈ S := Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_self)
        have haeq : a = v := hsing a haS v hvS
        simp [haeq]

/-- Edge specification for `rightExcLayer`: `u ↦ v` iff `IsRightExc c u.val v.val`. -/
theorem rightExcLayer_next_iff (B : Nat) (c : Nat → Int)
    (hstep : ∀ t, c t - 1 ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1) (u v : Fin B) :
    (rightExcLayer B c hstep).next u = some v ↔ IsRightExc c u.val v.val := by
  classical
  let S := (Finset.univ : Finset (Fin B)).filter (fun t => IsRightExc c u.val t.val)
  have hsing : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂
    have h₁ := (Finset.mem_filter.mp ht₁).2
    have h₂ := (Finset.mem_filter.mp ht₂).2
    have he₁ := isRightExc_endpoints c hstep h₁
    have he₂ := isRightExc_endpoints c hstep h₂
    by_contra hne
    have hneq : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hneq with hlt | hlt
    · have hz := h₂.2.2.2 t₁.val (Nat.lt_trans (Nat.lt_succ_self _) h₁.1) hlt
      omega
    · have hz := h₁.2.2.2 t₂.val (Nat.lt_trans (Nat.lt_succ_self _) h₂.1) hlt
      omega
  change S.toList.head? = some v ↔ IsRightExc c u.val v.val
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? h))).2
  · intro hv
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    cases hlist : S.toList with
    | nil =>
        have hmem : v ∈ S.toList := Finset.mem_toList.mpr hvS
        rw [hlist] at hmem
        simp at hmem
    | cons a rest =>
        have haS : a ∈ S := Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_self)
        have haeq : a = v := hsing a haS v hvS
        simp [haeq]

/-- **Block-respecting computation graph (`blockCompGraph M x hb B`).**
Constructs a `PushdownDAG B (2 * k)` (`2 * k` non-crossing excursion layers + spine, in-degree
`≤ 2 * k + 1`) recording all data dependencies across `b`-step phases of `M` on `x`. -/
noncomputable def blockCompGraph {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    {b : Nat} (hb : 1 ≤ b) (B : Nat) : PushdownDAG B (2 * k) where
  layers l :=
    let j : Fin k := ⟨l.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    if l.val % 2 = 0 then
      leftExcLayer B (phaseHeadBlk M x b j) (phaseHeadBlk_step_le M x hb j)
    else
      rightExcLayer B (phaseHeadBlk M x b j) (phaseHeadBlk_step_le M x hb j)

/-- `blockCompGraph M x hb B` compiles into a `CompDAG B (2 * k + 1)` with all `PushdownDAG` laws. -/
noncomputable def blockCompGraphDAG {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    {b : Nat} (hb : 1 ≤ b) (B : Nat) : CompDAG B (2 * k + 1) :=
  (blockCompGraph M x hb B).toCompDAG

/-- Theorem confirming `blockCompGraph` forms a valid `PushdownDAG B (2 * k)` of in-degree
`≤ 2 * k + 1`. -/
theorem blockCompGraph_is_pushdownDAG {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    {b : Nat} (hb : 1 ≤ b) (B : Nat) :
    (∀ v, ((blockCompGraphDAG M x hb B).preds v).length ≤ 2 * k + 1) ∧
    (∀ v u, u ∈ (blockCompGraphDAG M x hb B).preds v → u.val < v.val) :=
  ⟨(blockCompGraphDAG M x hb B).deg_le, (blockCompGraphDAG M x hb B).pred_lt⟩

/-- Discrete IVT lemma for unit-step trajectories avoiding `[tgt - 1, tgt + 1]` on `(u, t)`. -/
private theorem unit_step_ivt_left (c : Nat → Int)
    (hstep : ∀ t, c t - 1 ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1)
    {u t : Nat} (_hut : u + 1 < t) {tgt : Int}
    (ht1 : c (t - 1) ≤ tgt - 2)
    (hmiss : ∀ z, u < z → z < t → ¬ (tgt - 1 ≤ c z ∧ c z ≤ tgt + 1)) :
    ∀ z, u < z → z < t → c z ≤ tgt - 2 := by
  intro z hzu hzt
  obtain ⟨d, hd⟩ : ∃ d, z + d = t - 1 := ⟨t - 1 - z, by omega⟩
  induction d generalizing z with
  | zero =>
      have heq : z = t - 1 := by omega
      rwa [heq]
  | succ d ih =>
      have hnext := ih (z + 1) (by omega) (by omega) (by omega)
      have hs := hstep z
      have hm := hmiss z hzu hzt
      omega

private theorem unit_step_ivt_right (c : Nat → Int)
    (hstep : ∀ t, c t - 1 ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1)
    {u t : Nat} (_hut : u + 1 < t) {tgt : Int}
    (ht1 : tgt + 2 ≤ c (t - 1))
    (hmiss : ∀ z, u < z → z < t → ¬ (tgt - 1 ≤ c z ∧ c z ≤ tgt + 1)) :
    ∀ z, u < z → z < t → tgt + 2 ≤ c z := by
  intro z hzu hzt
  obtain ⟨d, hd⟩ : ∃ d, z + d = t - 1 := ⟨t - 1 - z, by omega⟩
  induction d generalizing z with
  | zero =>
      have heq : z = t - 1 := by omega
      rwa [heq]
  | succ d ih =>
      have hnext := ih (z + 1) (by omega) (by omega) (by omega)
      have hs := hstep z
      have hm := hmiss z hzu hzt
      omega

/-- Every block `tgt` touched at phase `t` (`|tgt - c t| ≤ 1`) was either never touched earlier,
touched at `t - 1` (spine), or last touched at `u` connected directly via `blockCompGraph`. -/
theorem blockCompGraph_target_source {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    {b : Nat} (hb : 1 ≤ b) (B : Nat) (t : Fin B) (j : Fin k) (tgt : Int)
    (htgt : phaseHeadBlk M x b j t.val - 1 ≤ tgt ∧ tgt ≤ phaseHeadBlk M x b j t.val + 1) :
    (∀ z < t.val, ¬ (tgt - 1 ≤ phaseHeadBlk M x b j z ∧ phaseHeadBlk M x b j z ≤ tgt + 1)) ∨
    (0 < t.val ∧ tgt - 1 ≤ phaseHeadBlk M x b j (t.val - 1) ∧
      phaseHeadBlk M x b j (t.val - 1) ≤ tgt + 1) ∨
    ∃ u : Fin B, u ∈ (blockCompGraphDAG M x hb B).preds t ∧ u.val + 1 < t.val ∧
      (tgt - 1 ≤ phaseHeadBlk M x b j u.val ∧ phaseHeadBlk M x b j u.val ≤ tgt + 1) ∧
      (∀ z, u.val < z → z < t.val →
        ¬ (tgt - 1 ≤ phaseHeadBlk M x b j z ∧ phaseHeadBlk M x b j z ≤ tgt + 1)) := by
  classical
  have hstep := phaseHeadBlk_step_le M x hb j
  by_cases hnever : ∀ z < t.val,
      ¬ (tgt - 1 ≤ phaseHeadBlk M x b j z ∧ phaseHeadBlk M x b j z ≤ tgt + 1)
  · exact Or.inl hnever
  · push Not at hnever
    obtain ⟨z₀, hz₀t, hz₀⟩ := hnever
    have ht0 : 0 < t.val := by omega
    by_cases hprev : tgt - 1 ≤ phaseHeadBlk M x b j (t.val - 1) ∧
        phaseHeadBlk M x b j (t.val - 1) ≤ tgt + 1
    · exact Or.inr (Or.inl ⟨ht0, hprev.1, hprev.2⟩)
    · let S := (Finset.range t.val).filter
        (fun z => tgt - 1 ≤ phaseHeadBlk M x b j z ∧ phaseHeadBlk M x b j z ≤ tgt + 1)
      have hSne : S.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz₀t, hz₀⟩⟩
      let u0 := S.max' hSne
      have hu0_mem := Finset.max'_mem S hSne
      have hu0_range : u0 < t.val := Finset.mem_range.mp (Finset.mem_filter.mp hu0_mem).1
      have hu0_touch : tgt - 1 ≤ phaseHeadBlk M x b j u0 ∧
          phaseHeadBlk M x b j u0 ≤ tgt + 1 := (Finset.mem_filter.mp hu0_mem).2
      have hu0_lt1 : u0 + 1 < t.val := by
        by_contra hge
        have heq : u0 = t.val - 1 := by omega
        rw [heq] at hu0_touch
        exact hprev hu0_touch
      have hmiss : ∀ z, u0 < z → z < t.val →
          ¬ (tgt - 1 ≤ phaseHeadBlk M x b j z ∧ phaseHeadBlk M x b j z ≤ tgt + 1) := by
        intro z hzu hzt htouch
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzt, htouch⟩
        have hle := Finset.le_max' S z hzS
        omega
      have ht1_miss := hmiss (t.val - 1) (by omega) (by omega)
      have hs_last := hstep (t.val - 1)
      have ht_eq : (t.val - 1) + 1 = t.val := by omega
      rw [ht_eq] at hs_last
      let u : Fin B := ⟨u0, Nat.lt_trans hu0_range t.isLt⟩
      right; right
      refine ⟨u, ?_, hu0_lt1, hu0_touch, hmiss⟩
      rw [blockCompGraphDAG, PushdownDAG.mem_preds_iff]
      right
      rcases lt_or_gt_of_ne (show phaseHeadBlk M x b j (t.val - 1) ≠ tgt by
          intro h; exact ht1_miss (by omega)) with hbelow | habove
      · have hct1 : phaseHeadBlk M x b j (t.val - 1) ≤ tgt - 2 := by omega
        have htgt_eq : tgt = phaseHeadBlk M x b j t.val + 1 := by omega
        have hct_inc : phaseHeadBlk M x b j t.val = phaseHeadBlk M x b j (t.val - 1) + 1 := by omega
        have hivt := unit_step_ivt_left (phaseHeadBlk M x b j) hstep hu0_lt1 hct1 hmiss
        have hleft : IsLeftExc (phaseHeadBlk M x b j) u0 t.val := by
          refine ⟨hu0_lt1, hct_inc, ?_, fun z hzu hzt => ?_⟩
          · rw [← htgt_eq]; omega
          · rw [← htgt_eq]; exact hivt z hzu hzt
        refine ⟨⟨2 * j.val, by omega⟩, ?_⟩
        unfold blockCompGraph
        dsimp only
        have hmod : (2 * j.val) % 2 = 0 := by omega
        have hjval : (2 * j.val) / 2 = j.val := Nat.mul_div_cancel_left j.val (by decide)
        have hdiv : (⟨(2 * j.val) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) = j :=
          Fin.ext hjval
        simp only [hmod, ↓reduceIte, hdiv]
        rw [leftExcLayer_next_iff]
        exact hleft
      · have hct1 : tgt + 2 ≤ phaseHeadBlk M x b j (t.val - 1) := by omega
        have htgt_eq : tgt = phaseHeadBlk M x b j t.val - 1 := by omega
        have hct_dec : phaseHeadBlk M x b j t.val = phaseHeadBlk M x b j (t.val - 1) - 1 := by omega
        have hivt := unit_step_ivt_right (phaseHeadBlk M x b j) hstep hu0_lt1 hct1 hmiss
        have hright : IsRightExc (phaseHeadBlk M x b j) u0 t.val := by
          refine ⟨hu0_lt1, hct_dec, ?_, fun z hzu hzt => ?_⟩
          · rw [← htgt_eq]; omega
          · rw [← htgt_eq]; exact hivt z hzu hzt
        refine ⟨⟨2 * j.val + 1, by omega⟩, ?_⟩
        unfold blockCompGraph
        dsimp only
        have hmod : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
        have hjval : (2 * j.val + 1) / 2 = j.val := by omega
        have hdiv : (⟨(2 * j.val + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) = j :=
          Fin.ext hjval
        simp only [hmod, ↓reduceIte, hdiv]
        rw [rightExcLayer_next_iff]
        exact hright

/-- A single-block chunk of `b` tape symbols (`Fin b → Sym`). -/
abbrev BlockChunk (b : Nat) := Fin b → Sym

/-- Extract block `c : Int` of length `b` from tape function `tape : Int → Sym`. -/
def readBlock (b : Nat) (tape : Int → Sym) (c : Int) : BlockChunk b :=
  fun off => tape (c * (b : Int) + (off.val : Int))

/-- Initial input block on tape `j` at block index `c`. -/
def initBlock {k : Nat} (x : Word) (b : Nat) (j : Fin k) (c : Int) : BlockChunk b :=
  fun off =>
    if j.val = 0 then initInputCell x (c * (b : Int) + (off.val : Int)) else Sym.blank

/-- Local `3`-block sliding window around head block `h` on each of `k` tapes. -/
def ThreeBlockWin (k b : Nat) := Fin k → Int → BlockChunk b

/-- Complete local snapshot at the boundary of phase `t` (`t * b` steps). -/
structure PhaseSnap {k : Nat} (M : DetMultiTapeTM k) (b : Nat) where
  -- Control state.
  state : Fin M.numStates
  -- Tape head coordinates.
  heads : Fin k → Int
  -- Local tape chunks (only `{h - 1, h, h + 1}` around `blkOfPos b (heads j)` are meaningful).
  chunks : Fin k → Int → BlockChunk b

/-- Extract the local `PhaseSnap` directly from a full TM configuration. -/
def snapOfCfg {k : Nat} (M : DetMultiTapeTM k) (b : Nat) (cfg : TMConfig k M.numStates) :
    PhaseSnap M b where
  state := cfg.state
  heads := cfg.heads
  chunks j := readBlock b (cfg.tapes j)

/-- Splice a `PhaseSnap` back into a full configuration (cells outside the active `3`-block window
are never accessed during the `b`-step phase). -/
def localCfgOfSnap {k : Nat} (M : DetMultiTapeTM k) {b : Nat} (hb : 1 ≤ b)
    (snap : PhaseSnap M b) : TMConfig k M.numStates where
  state := snap.state
  heads := snap.heads
  tapes j pos := snap.chunks j (blkOfPos b pos) ⟨(pos % (b : Int)).toNat, by
    have hbpos : (0 : Int) < (b : Int) := Int.natCast_pos.mpr hb
    have h1 := Int.emod_nonneg pos (ne_of_gt hbpos)
    have h2 := Int.emod_lt_of_pos pos hbpos
    omega⟩

/-- On any cell `pos`, `readBlock` composed with `blkOfPos b pos` recovers the exact symbol. -/
theorem readBlock_recover {b : Nat} (hb : 1 ≤ b) (tape : Int → Sym) (pos : Int) :
    readBlock b tape (blkOfPos b pos) ⟨(pos % (b : Int)).toNat, by
      have hbpos : (0 : Int) < (b : Int) := Int.natCast_pos.mpr hb
      have h1 := Int.emod_nonneg pos (ne_of_gt hbpos)
      have h2 := Int.emod_lt_of_pos pos hbpos
      omega⟩ = tape pos := by
  unfold readBlock blkOfPos
  dsimp only
  have hbpos : (0 : Int) < (b : Int) := Int.natCast_pos.mpr hb
  have h1 := Int.emod_nonneg pos (ne_of_gt hbpos)
  have heq : (pos / (b : Int)) * (b : Int) + ((pos % (b : Int)).toNat : Int) = pos := by
    have hdef : pos % (b : Int) = pos - (b : Int) * (pos / (b : Int)) := Int.emod_def pos (b : Int)
    have hcast : ((pos % (b : Int)).toNat : Int) = pos % (b : Int) := Int.toNat_of_nonneg h1
    rw [hcast, hdef, Int.mul_comm]
    omega
  rw [heq]

/-- Two `TMConfig`s agreeing on `state`, `heads`, and the `± 1` block window around `heads` produce
identical next `t` steps on `state`, `heads`, and all blocks within `± 1` of `baseH`. -/
theorem local_window_step_invariant {k : Nat} (M : DetMultiTapeTM k) {b : Nat} (_hb : 1 ≤ b)
    (c₁ c₂ : TMConfig k M.numStates) (baseH : Fin k → Int) (t : Nat)
    (hst : c₁.state = c₂.state)
    (hhd : c₁.heads = c₂.heads)
    (htp : ∀ j pos,
      blkOfPos b pos = baseH j - 1 ∨ blkOfPos b pos = baseH j ∨ blkOfPos b pos = baseH j + 1 →
      c₁.tapes j pos = c₂.tapes j pos)
    (hwin : ∀ t' ≤ t, ∀ j,
      blkOfPos b (((M.step)^[t'] c₁).heads j) = baseH j - 1 ∨
      blkOfPos b (((M.step)^[t'] c₁).heads j) = baseH j ∨
      blkOfPos b (((M.step)^[t'] c₁).heads j) = baseH j + 1) :
    ((M.step)^[t] c₁).state = ((M.step)^[t] c₂).state ∧
    ((M.step)^[t] c₁).heads = ((M.step)^[t] c₂).heads ∧
    ∀ j pos,
      (blkOfPos b pos = baseH j - 1 ∨ blkOfPos b pos = baseH j ∨ blkOfPos b pos = baseH j + 1) →
      ((M.step)^[t] c₁).tapes j pos = ((M.step)^[t] c₂).tapes j pos := by
  induction t with
  | zero =>
      exact ⟨hst, hhd, htp⟩
  | succ t ih =>
      obtain ⟨ihSt, ihHd, ihTp⟩ := ih (fun t' ht' j => hwin t' (by omega) j)
      have hread : (fun j => ((M.step)^[t] c₁).tapes j (((M.step)^[t] c₁).heads j)) =
          (fun j => ((M.step)^[t] c₂).tapes j (((M.step)^[t] c₂).heads j)) := by
        funext j
        have hwj := hwin t (by omega) j
        have heq_hd : ((M.step)^[t] c₁).heads j = ((M.step)^[t] c₂).heads j := congrFun ihHd j
        rw [← heq_hd]
        exact ihTp j (((M.step)^[t] c₁).heads j) hwj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set c₁' := (M.step)^[t] c₁
      set c₂' := (M.step)^[t] c₂
      change (M.step c₁').state = (M.step c₂').state ∧
        (M.step c₁').heads = (M.step c₂').heads ∧
        ∀ j pos,
          (blkOfPos b pos = baseH j - 1 ∨ blkOfPos b pos = baseH j ∨ blkOfPos b pos = baseH j + 1) →
          (M.step c₁').tapes j pos = (M.step c₂').tapes j pos
      unfold DetMultiTapeTM.step
      rw [ihSt]
      split_ifs with hhalt
      · exact ⟨ihSt, ihHd, ihTp⟩
      · refine ⟨?_, ?_, ?_⟩
        · dsimp only; rw [hread]
        · funext j; dsimp only; rw [congrFun ihHd j, hread]
        · intro j pos hpos
          dsimp only
          rw [congrFun ihHd j, hread]
          split_ifs
          · rfl
          · exact ihTp j pos hpos

/-- Any phase step stays strictly within `{baseH - 1, baseH, baseH + 1}` for all `t ≤ b`. -/
theorem phase_stays_in_three_blocks {k : Nat} (M : DetMultiTapeTM k) {b : Nat} (hb : 1 ≤ b)
    (cfg : TMConfig k M.numStates) (t : Nat) (ht : t ≤ b) (j : Fin k) :
    blkOfPos b (((M.step)^[t] cfg).heads j) = blkOfPos b (cfg.heads j) - 1 ∨
    blkOfPos b (((M.step)^[t] cfg).heads j) = blkOfPos b (cfg.heads j) ∨
    blkOfPos b (((M.step)^[t] cfg).heads j) = blkOfPos b (cfg.heads j) + 1 := by
  have hdiff := M.iterate_head_diff_le cfg t j
  have h1 : cfg.heads j - (b : Int) ≤ ((M.step)^[t] cfg).heads j := by omega
  have h2 : ((M.step)^[t] cfg).heads j ≤ cfg.heads j + (b : Int) := by omega
  have hblk := blkOfPos_step_diff_le hb h1 h2
  omega

/-- Cells strictly outside `{baseH - 1, baseH, baseH + 1}` are never modified during `b` steps. -/
theorem phase_preserves_outside_blocks {k : Nat} (M : DetMultiTapeTM k) {b : Nat} (hb : 1 ≤ b)
    (cfg : TMConfig k M.numStates) (t : Nat) (ht : t < b) (j : Fin k) (pos : Int)
    (hout : blkOfPos b pos ≠ blkOfPos b (cfg.heads j) - 1 ∧
            blkOfPos b pos ≠ blkOfPos b (cfg.heads j) ∧
            blkOfPos b pos ≠ blkOfPos b (cfg.heads j) + 1) :
    ((M.step)^[t + 1] cfg).tapes j pos = cfg.tapes j pos := by
  induction t with
  | zero =>
      rw [Function.iterate_one]
      unfold DetMultiTapeTM.step
      by_cases hhalt : (M.haltOut cfg.state).isSome = true
      · simp [hhalt]
      · simp only [hhalt, ↓reduceIte]
        have hne : pos ≠ cfg.heads j := fun h => by
          subst h
          exact hout.2.1 rfl
        simp [hne]
  | succ t ih =>
      have ht' : t < b := by omega
      have hih := ih ht'
      rw [Function.iterate_succ_apply']
      let st := (M.step)^[t + 1] cfg
      have hst_blk := phase_stays_in_three_blocks M hb cfg (t + 1) (by omega) j
      have hne : pos ≠ st.heads j := by
        intro h
        subst h
        rcases hst_blk with h1 | h2 | h3
        · exact hout.1 h1
        · exact hout.2.1 h2
        · exact hout.2.2 h3
      change (M.step st).tapes j pos = cfg.tapes j pos
      unfold DetMultiTapeTM.step
      split_ifs with hhalt
      · exact hih
      · dsimp only
        simp only [hne, ↓reduceIte]
        exact hih

/-- Assemble the local `PhaseSnap` for phase `t` from its inputs. -/
def assemblePhaseSnap {k : Nat} (M : DetMultiTapeTM k) {b : Nat}
    (state : Fin M.numStates) (heads : Fin k → Int)
    (prevOut : Fin k → Int → BlockChunk b) : PhaseSnap M b where
  state := state
  heads := heads
  chunks := prevOut

/-- Local deterministic phase evaluator for `b` steps from a local `PhaseSnap`. -/
def localPhaseEval {k : Nat} (M : DetMultiTapeTM k) {b : Nat} (hb : 1 ≤ b)
    (snap : PhaseSnap M b) : PhaseSnap M b :=
  snapOfCfg M b ((M.step)^[b] (localCfgOfSnap M hb snap))

/-- **Exact local phase determinism (`blockCompGraph_phase_determinism`).**
At every phase `t : Fin B`, assembling the local `± 1` head-block windows purely from the
preceding phase and `blockCompGraphDAG` predecessors deterministically computes `M.run x ((t + 1) * b)`
on `(state, heads)` and on every active block `tgt` touched at phase `t`. -/
theorem blockCompGraph_phase_determinism {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    {b : Nat} (hb : 1 ≤ b) (B : Nat) (t : Fin B)
    (inSnap : PhaseSnap M b)
    (hst : inSnap.state = (M.run x (t.val * b)).state)
    (hhd : inSnap.heads = (M.run x (t.val * b)).heads)
    (hwin : ∀ j (tgt : Int),
      phaseHeadBlk M x b j t.val - 1 ≤ tgt → tgt ≤ phaseHeadBlk M x b j t.val + 1 →
      inSnap.chunks j tgt = readBlock b ((M.run x (t.val * b)).tapes j) tgt) :
    let out := localPhaseEval M hb inSnap
    let trueNext := M.run x ((t.val + 1) * b)
    out.state = trueNext.state ∧
    out.heads = trueNext.heads ∧
    ∀ j (tgt : Int),
      phaseHeadBlk M x b j t.val - 1 ≤ tgt → tgt ≤ phaseHeadBlk M x b j t.val + 1 →
      out.chunks j tgt = readBlock b (trueNext.tapes j) tgt := by
  have hbpos : (0 : Int) < (b : Int) := Int.natCast_pos.mpr hb
  let cTrue := M.run x (t.val * b)
  let cLoc := localCfgOfSnap M hb inSnap
  have hloc_tp : ∀ j pos,
      blkOfPos b pos = phaseHeadBlk M x b j t.val - 1 ∨
      blkOfPos b pos = phaseHeadBlk M x b j t.val ∨
      blkOfPos b pos = phaseHeadBlk M x b j t.val + 1 →
      cTrue.tapes j pos = cLoc.tapes j pos := by
    intro j pos hpos
    have hlo : phaseHeadBlk M x b j t.val - 1 ≤ blkOfPos b pos := by omega
    have hhi : blkOfPos b pos ≤ phaseHeadBlk M x b j t.val + 1 := by omega
    have hchunk := hwin j (blkOfPos b pos) hlo hhi
    unfold cLoc localCfgOfSnap
    dsimp only
    rw [hchunk, readBlock_recover hb]
  have hinv := local_window_step_invariant M hb cTrue cLoc (fun j => phaseHeadBlk M x b j t.val)
    b hst.symm hhd.symm hloc_tp (fun t' ht' j =>
      phase_stays_in_three_blocks M hb cTrue t' ht' j)
  have hnext : M.run x ((t.val + 1) * b) = (M.step)^[b] cTrue := by
    change (M.step)^[(t.val + 1) * b] (M.initCfg x) = (M.step)^[b] ((M.step)^[t.val * b] (M.initCfg x))
    have hm : (t.val + 1) * b = b + t.val * b := by ring
    rw [hm, Function.iterate_add_apply]
  dsimp only
  rw [hnext]
  refine ⟨hinv.1.symm, hinv.2.1.symm, fun j tgt hlo hhi => ?_⟩
  funext off
  unfold localPhaseEval snapOfCfg readBlock
  dsimp only
  have hblk_cell : blkOfPos b (tgt * (b : Int) + (off.val : Int)) = tgt := by
    unfold blkOfPos
    rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (ne_of_gt hbpos),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr off.isLt), Int.add_zero]
  have hpos : blkOfPos b (tgt * (b : Int) + (off.val : Int)) = phaseHeadBlk M x b j t.val - 1 ∨
      blkOfPos b (tgt * (b : Int) + (off.val : Int)) = phaseHeadBlk M x b j t.val ∨
      blkOfPos b (tgt * (b : Int) + (off.val : Int)) = phaseHeadBlk M x b j t.val + 1 := by
    rw [hblk_cell]; omega
  exact (hinv.2.2 j (tgt * (b : Int) + (off.val : Int)) hpos).symm

/-- Whenever a block `tgt` has no visit on `[u, t)` (`u ≤ t`), its true tape chunk at phase `t`
equals its chunk at phase `u`. -/
theorem block_unchanged_between_visits {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    {b : Nat} (hb : 1 ≤ b) (j : Fin k) (tgt : Int) (u t : Nat) (hut : u ≤ t)
    (hmiss : ∀ z, u ≤ z → z < t →
      ¬ (phaseHeadBlk M x b j z - 1 ≤ tgt ∧ tgt ≤ phaseHeadBlk M x b j z + 1)) :
    readBlock b ((M.run x (t * b)).tapes j) tgt =
      readBlock b ((M.run x (u * b)).tapes j) tgt := by
  obtain ⟨d, rfl⟩ : ∃ d, t = u + d := ⟨t - u, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
      have hprev := ih (by omega) (fun z hz1 hz2 => hmiss z hz1 (by omega))
      rw [← hprev]
      funext off
      unfold readBlock
      have hmul : (u + (d + 1)) * b = b + (u + d) * b := by ring
      unfold DetMultiTapeTM.run
      rw [hmul, Function.iterate_add_apply]
      have hb1 : (b - 1) + 1 = b := by omega
      have hmz := hmiss (u + d) (by omega) (by omega)
      have hbpos : (0 : Int) < (b : Int) := Int.natCast_pos.mpr hb
      have hblk_cell : blkOfPos b (tgt * (b : Int) + (off.val : Int)) = tgt := by
        unfold blkOfPos
        rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (ne_of_gt hbpos),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr off.isLt), Int.add_zero]
      have hout : blkOfPos b (tgt * (b : Int) + (off.val : Int)) ≠
          blkOfPos b (((M.step)^[(u + d) * b] (M.initCfg x)).heads j) - 1 ∧
          blkOfPos b (tgt * (b : Int) + (off.val : Int)) ≠
          blkOfPos b (((M.step)^[(u + d) * b] (M.initCfg x)).heads j) ∧
          blkOfPos b (tgt * (b : Int) + (off.val : Int)) ≠
          blkOfPos b (((M.step)^[(u + d) * b] (M.initCfg x)).heads j) + 1 := by
        rw [hblk_cell]
        unfold phaseHeadBlk DetMultiTapeTM.run at hmz
        omega
      have hp := phase_preserves_outside_blocks M hb ((M.step)^[(u + d) * b] (M.initCfg x))
        (b - 1) (by omega) j (tgt * (b : Int) + (off.val : Int)) hout
      rwa [hb1] at hp

/-! ## Section 5: Graph Segregation (`IsSegregator`, `HasPushdownSegregator`) & `Σ_4` Game -/

/-- Decidable `J`-avoiding ancestor closure `Anc G J v`: vertices `u ∉ J` reaching `v` in `G` via
intermediate vertices outside `J`. -/
noncomputable def Anc {B d : Nat} (G : CompDAG B d) (J : Finset (Fin B)) (v : Fin B) :
    Finset (Fin B) :=
  by
    classical
    exact (Finset.univ : Finset (Fin B)).filter (fun u => u ∉ J ∧ ∃ n, AvoidPath G J n u v)

/-- Membership in `Anc G J v`. -/
theorem mem_Anc_iff {B d : Nat} (G : CompDAG B d) (J : Finset (Fin B)) (u v : Fin B) :
    u ∈ Anc G J v ↔ u ∉ J ∧ ∃ n, AvoidPath G J n u v := by
  classical
  simp [Anc]

/-- If `w ∈ Anc G J v`, `u ∈ G.preds w`, and `u ∉ J`, then `u ∈ Anc G J v`. -/
theorem Anc_pred_closed {B d : Nat} (G : CompDAG B d) (J : Finset (Fin B))
    {u w v : Fin B} (hw : w ∈ Anc G J v) (huw : u ∈ G.preds w) (huJ : u ∉ J) :
    u ∈ Anc G J v := by
  obtain ⟨_, n, hp⟩ := (mem_Anc_iff G J w v).mp hw
  exact (mem_Anc_iff G J u v).mpr ⟨huJ, n + 1, AvoidPath.step huw huJ hp⟩

/-- Immediate non-cut predecessors of `v` lie in `Anc G J v`. -/
theorem Anc_of_pred {B d : Nat} (G : CompDAG B d) (J : Finset (Fin B))
    {u v : Fin B} (huv : u ∈ G.preds v) (huJ : u ∉ J) :
    u ∈ Anc G J v :=
  (mem_Anc_iff G J u v).mpr ⟨huJ, 1, AvoidPath.step huv huJ (AvoidPath.refl v)⟩

/-- Every `J`-avoiding ancestor of `v` comes either from `v` (if `v ∉ J`) or via a non-cut
predecessor `w ∈ G.preds v \ J`, bounding `(Anc G J v).card ≤ sAnc + d * sAnc`. -/
theorem Anc_card_le_of_notMem {B d : Nat} (G : CompDAG B d) (J : Finset (Fin B))
    (sAnc : Nat) (hJ : ∀ w : Fin B, w ∉ J → (Anc G J w).card ≤ sAnc) (v : Fin B) :
    (Anc G J v).card ≤ sAnc + d * sAnc := by
  classical
  by_cases hv : v ∉ J
  · exact le_trans (hJ v hv) (Nat.le_add_right sAnc _)
  · let P := (G.preds v).toFinset.filter (fun w => w ∉ J)
    have hstep_pred : ∀ n (u z : Fin B), AvoidPath G J n u z → u ∉ J → z ∈ J →
        ∃ w ∈ (G.preds z).toFinset.filter (fun x => x ∉ J), ∃ n', AvoidPath G J n' u w := by
      intro n
      induction n with
      | zero =>
          intro u z hp huJ hzJ
          cases hp
          exact absurd hzJ huJ
      | succ n ih =>
          intro u z hp huJ hzJ
          cases hp with
          | @step _ _ a _ h_ua huJ' hp' =>
              cases hp' with
              | refl _ =>
                  exact ⟨u, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h_ua, huJ⟩,
                    0, AvoidPath.refl u⟩
              | @step _ _ b _ h_bc haJ' hp'' =>
                  obtain ⟨w, hwP, n', hpath⟩ :=
                    ih a z (AvoidPath.step h_bc haJ' hp'') haJ' hzJ
                  exact ⟨w, hwP, n' + 1, AvoidPath.step h_ua huJ' hpath⟩
    have hsub : Anc G J v ⊆ P.biUnion (fun w => Anc G J w) := by
      intro u hu
      obtain ⟨huJ, n, hp⟩ := (mem_Anc_iff G J u v).mp hu
      have hvJ : v ∈ J := not_not.mp hv
      obtain ⟨w, hwP, n', hpath⟩ := hstep_pred n u v hp huJ hvJ
      exact Finset.mem_biUnion.mpr ⟨w, hwP, (mem_Anc_iff G J u w).mpr ⟨huJ, n', hpath⟩⟩
    have hPcard : P.card ≤ d :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (le_trans (List.toFinset_card_le _) (G.deg_le v))
    have hsum : (P.biUnion (fun w => Anc G J w)).card ≤ d * sAnc := by
      calc (P.biUnion (fun w => Anc G J w)).card
          ≤ ∑ w ∈ P, (Anc G J w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ P, sAnc := Finset.sum_le_sum (fun w hw => hJ w (Finset.mem_filter.mp hw).2)
        _ = P.card * sAnc := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ d * sAnc := Nat.mul_le_mul_right sAnc hPcard
    exact le_trans (Finset.card_le_card hsub) (le_trans hsum (Nat.le_add_left _ _))

/-- A `CompDAG` segregator `(J, sCut, sAnc)`: `|J| ≤ sCut` and every vertex `v` has at most
`sAnc` `J`-avoiding ancestors. -/
def IsSegregator {B d : Nat} (G : CompDAG B d) (J : Finset (Fin B))
    (sCut sAnc : Nat) : Prop :=
  J.card ≤ sCut ∧ ∀ v : Fin B, (Anc G J v).card ≤ sAnc

/-- Unconditional segregator for chain-structured DAGs (`∀ u ∈ preds v, u.val + 1 = v.val`):
periodic checkpoints every `m` vertices (`v % m = 0`) yield `|J| ≤ B / m + 1` and `|Anc| ≤ m`. -/
theorem chain_segregator {B : Nat} (G : CompDAG B 1)
    (hchain : ∀ v u, u ∈ G.preds v → u.val + 1 = v.val)
    (m : Nat) (hm : 1 ≤ m) :
    ∃ J : Finset (Fin B), IsSegregator G J (B / m + 1) m := by
  let J : Finset (Fin B) := (Finset.univ : Finset (Fin B)).filter (fun v => v.val % m = 0)
  refine ⟨J, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos B with rfl | hBpos
    · have : J = ∅ := Finset.eq_empty_of_forall_notMem (fun v => Fin.elim0 v)
      simp [this]
    · let F := Finset.range (B / m + 1)
      let g : Nat → Fin B := fun q => ⟨min (q * m) (B - 1), by omega⟩
      have himg : J ⊆ F.image g := by
        intro v hv
        have hvm : v.val % m = 0 := (Finset.mem_filter.mp hv).2
        have hq : v.val / m < B / m + 1 := by
          have : v.val / m ≤ B / m := Nat.div_le_div_right (le_of_lt v.isLt)
          omega
        refine Finset.mem_image.mpr ⟨v.val / m, Finset.mem_range.mpr hq, Fin.ext ?_⟩
        dsimp only [g]
        have hmul : (v.val / m) * m = v.val := by
          have := Nat.div_add_mod v.val m
          rw [hvm, Nat.add_zero] at this
          linarith
        rw [hmul, min_eq_left (by omega)]
      calc J.card ≤ (F.image g).card := Finset.card_le_card himg
        _ ≤ F.card := Finset.card_image_le
        _ = B / m + 1 := Finset.card_range _
  · intro v
    have hpath : ∀ {n : Nat} {u x : Fin B}, AvoidPath G J n u x →
        u.val + n = x.val ∧ ∀ z, u.val ≤ z → z < x.val → z % m ≠ 0 := by
      intro n u x hp
      induction hp with
      | refl w => exact ⟨rfl, fun z hz1 hz2 => by omega⟩
      | @step n' a w x haw haJ _ ih =>
          have hstep : a.val + 1 = w.val := hchain w a haw
          have ha0 : a.val % m ≠ 0 := fun hz =>
            haJ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hz⟩)
          refine ⟨by omega, fun z hz1 hz2 => ?_⟩
          by_cases hza : z = a.val
          · subst hza; exact ha0
          · exact ih.2 z (by omega) hz2
    have hn_lt : ∀ {n : Nat} {u x : Fin B}, AvoidPath G J n u x → n < m := by
      intro n u x hp
      by_contra hge
      have hm_le : m ≤ n := by omega
      obtain ⟨heq, hno⟩ := hpath hp
      have hdiv : ∃ q, u.val ≤ q * m ∧ q * m < x.val := by
        by_cases hm0 : u.val % m = 0
        · have h1 := Nat.div_add_mod u.val m
          rw [hm0, Nat.add_zero] at h1
          exact ⟨u.val / m, by rw [Nat.mul_comm]; omega, by rw [Nat.mul_comm]; omega⟩
        · have h1 := Nat.div_add_mod u.val m
          have h2 := Nat.mod_lt u.val hm
          have hlo : u.val ≤ (u.val / m + 1) * m := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
          have hhi : (u.val / m + 1) * m < x.val := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
          exact ⟨u.val / m + 1, hlo, hhi⟩
      obtain ⟨q, hq1, hq2⟩ := hdiv
      exact hno (q * m) hq1 hq2 (Nat.mul_mod_left q m)
    have hsub : Anc G J v ⊆
        (Finset.range m).image (fun n => ⟨v.val - n, by omega⟩) := by
      intro u hu
      obtain ⟨_, n, hp⟩ := (mem_Anc_iff G J u v).mp hu
      obtain ⟨heq, _⟩ := hpath hp
      have hlt := hn_lt hp
      refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hlt, Fin.ext ?_⟩
      dsimp only
      omega
    calc (Anc G J v).card
        ≤ ((Finset.range m).image (fun n => (⟨v.val - n, by omega⟩ : Fin B))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range m

/-- Explicit hypothesis interface for Paul–Pippenger–Szemerédi–Trotter (`1983`) Theorem `2.1`:
every multi-pushdown DAG `G : PushdownDAG B r` (`H_r(B)`) possesses a segregator whose cut size and
avoiding-ancestor bound beat `B` by an explicit unbounded growth factor `rate B`. -/
structure HasPushdownSegregator where
  -- Unbounded segregator denominator `rate B → ∞`.
  rate : Nat → Nat
  -- `rate` diverges to infinity.
  rate_unbounded : ∀ M : Nat, ∃ B₀ : Nat, ∀ B, B₀ ≤ B → M ≤ rate B
  -- Multiplicative constant on cut set size `(constCut * (r + 1) * B) / rate B`.
  constCut : Nat
  -- Multiplicative constant on maximum avoiding-ancestor count `(constAnc * (r + 1) * B) / rate B`.
  constAnc : Nat
  -- PPST segregation theorem on `PushdownDAG B r`.
  segregate : ∀ {B r : Nat} (G : PushdownDAG B r),
    ∃ J : Finset (Fin B),
      J.card * rate B ≤ constCut * (r + 1) * B ∧
      ∀ v : Fin B, (Anc G.toCompDAG J v).card * rate B ≤ constAnc * (r + 1) * B

/-! ### Section 5B: Sound and Complete `Σ_4` Block-Segregation Game (`SegregatorSigma4GameWins`) -/

/-- Extended head-block trajectory outside `Fin B` for `trajPushdownDAG`. -/
private def trajExt {k : Nat} (B : Nat) (hdBlk : Fin B → Fin k → Int) (j : Fin k) (t : Nat) : Int :=
  if h : t < B then hdBlk ⟨t, h⟩ j
  else if hB : 0 < B then hdBlk ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩ j else 0

private theorem trajExt_step {k : Nat} (B : Nat) (hdBlk : Fin B → Fin k → Int)
    (hstep : ∀ j (t : Nat), (ht : t + 1 < B) →
      hdBlk ⟨t, Nat.lt_of_succ_lt ht⟩ j - 1 ≤ hdBlk ⟨t + 1, ht⟩ j ∧
      hdBlk ⟨t + 1, ht⟩ j ≤ hdBlk ⟨t, Nat.lt_of_succ_lt ht⟩ j + 1)
    (j : Fin k) (t : Nat) :
    trajExt B hdBlk j t - 1 ≤ trajExt B hdBlk j (t + 1) ∧
      trajExt B hdBlk j (t + 1) ≤ trajExt B hdBlk j t + 1 := by
  unfold trajExt
  by_cases h1 : t + 1 < B
  · have h0 : t < B := Nat.lt_of_succ_lt h1
    simp only [h0, h1, ↓reduceDIte]
    exact hstep j t h1
  · by_cases h0 : t < B
    · have hteq : t = B - 1 := by omega
      have hB : 0 < B := by omega
      simp only [h0, h1, hB, ↓reduceDIte]
      have hfe : (⟨t, h0⟩ : Fin B) = ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩ := Fin.ext hteq
      rw [hfe]
      omega
    · by_cases hB : 0 < B
      · simp only [h0, h1, hB, ↓reduceDIte]
        omega
      · simp only [h0, h1, hB, ↓reduceDIte]
        omega

/-- Head-block trajectory graph `trajPushdownDAG B hdBlk` defined solely from a unit-step
trajectory `hdBlk : Fin B → Fin k → Int`. -/
noncomputable def trajPushdownDAG {k : Nat} (B : Nat) (hdBlk : Fin B → Fin k → Int)
    (hstep : ∀ j (t : Nat), (ht : t + 1 < B) →
      hdBlk ⟨t, Nat.lt_of_succ_lt ht⟩ j - 1 ≤ hdBlk ⟨t + 1, ht⟩ j ∧
      hdBlk ⟨t + 1, ht⟩ j ≤ hdBlk ⟨t, Nat.lt_of_succ_lt ht⟩ j + 1) :
    PushdownDAG B (2 * k) where
  layers l :=
    let j : Fin k := ⟨l.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    if l.val % 2 = 0 then leftExcLayer B (trajExt B hdBlk j) (trajExt_step B hdBlk hstep j)
    else rightExcLayer B (trajExt B hdBlk j) (trajExt_step B hdBlk hstep j)

/-- Trajectory validity predicate for a candidate head-block skeleton `hdBlk : Fin B → Fin k → Int`:
starts at block `0` and moves by at most `1` block per phase. -/
def ValidHeadTraj {k : Nat} (B : Nat) (hB : 1 ≤ B) (hdBlk : Fin B → Fin k → Int) : Prop :=
  (∀ j, hdBlk ⟨0, hB⟩ j = 0) ∧
  ∀ j (t : Nat) (ht : t + 1 < B),
    hdBlk ⟨t, Nat.lt_of_succ_lt ht⟩ j - 1 ≤ hdBlk ⟨t + 1, ht⟩ j ∧
    hdBlk ⟨t + 1, ht⟩ j ≤ hdBlk ⟨t, Nat.lt_of_succ_lt ht⟩ j + 1

/-- Local consistency check for phase `w : Fin B` against candidate skeleton `hdBlk` and
predecessor outputs `(J, jOut, S, locOut)`. -/
def LocalPhaseConsistent {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    (b B : Nat) (hb : 1 ≤ b) (_hB : 1 ≤ B)
    (hdBlk : Fin B → Fin k → Int)
    (G : CompDAG B (2 * k + 1))
    (J S : Finset (Fin B))
    (jOut locIn locOut : Fin B → PhaseSnap M b)
    (w : Fin B) : Prop :=
  (∀ j, blkOfPos b ((locIn w).heads j) = hdBlk w j) ∧
  locOut w = localPhaseEval M hb (locIn w) ∧
  ((w.val = 0 → (locIn w).state = M.init ∧ (locIn w).heads = fun _ => 0) ∧
   (∀ h0 : 0 < w.val,
     let prev : Fin B := ⟨w.val - 1, by omega⟩
     let src := if prev ∈ J then jOut prev else locOut prev
     (prev ∈ J ∨ prev ∈ S) ∧
     (locIn w).state = src.state ∧
     (locIn w).heads = src.heads)) ∧
  (∀ j (tgt : Int), hdBlk w j - 1 ≤ tgt → tgt ≤ hdBlk w j + 1 →
    (w.val = 0 ∧ (locIn w).chunks j tgt = initBlock x b j tgt) ∨
    ((∀ z < w.val, ∃ hz : z < B, ¬ (tgt - 1 ≤ hdBlk ⟨z, hz⟩ j ∧ hdBlk ⟨z, hz⟩ j ≤ tgt + 1)) ∧
      (locIn w).chunks j tgt = initBlock x b j tgt) ∨
    (∃ h0 : 0 < w.val,
      let prev : Fin B := ⟨w.val - 1, by omega⟩
      let src := if prev ∈ J then jOut prev else locOut prev
      (prev ∈ J ∨ prev ∈ S) ∧
      tgt - 1 ≤ hdBlk prev j ∧ hdBlk prev j ≤ tgt + 1 ∧
      (locIn w).chunks j tgt = src.chunks j tgt) ∨
    (∃ u : Fin B, u ∈ G.preds w ∧ u.val + 1 < w.val ∧
      (u ∈ J ∨ u ∈ S) ∧
      tgt - 1 ≤ hdBlk u j ∧ hdBlk u j ≤ tgt + 1 ∧
      (∀ z, u.val < z → z < w.val → ∃ hz : z < B,
        ¬ (tgt - 1 ≤ hdBlk ⟨z, hz⟩ j ∧ hdBlk ⟨z, hz⟩ j ≤ tgt + 1)) ∧
      (locIn w).chunks j tgt = (if u ∈ J then jOut u else locOut u).chunks j tgt))

/-- **`Σ_4` Block-Segregation Game (`SegregatorSigma4GameWins`):**
`∃₁ (J, hdBlk, jOut)` (`|J| ≤ sCut`), `∀₂ v ∈ insert last J`, `∃₃ (S, locIn, locOut)`
(`|S| ≤ sAnc`, `S ∩ J = ∅`, `G \ J`-predecessor-closed), `∀₄ w ∈ insert v S`,
`LocalPhaseConsistent` holds (plus `v ∈ J → locOut v = jOut v` and accepting final state). -/
def SegregatorSigma4GameWins {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    (b B : Nat) (hb : 1 ≤ b) (hB : 1 ≤ B) (sCut sAnc : Nat) : Prop :=
  let last : Fin B := ⟨B - 1, by omega⟩
  ∃ (J : Finset (Fin B)) (hdBlk : Fin B → Fin k → Int)
    (htraj : ValidHeadTraj B hB hdBlk) (jOut : Fin B → PhaseSnap M b),
    J.card ≤ sCut ∧
    M.observe (TMConfig.mk (jOut last).state (jOut last).heads (fun _ _ => Sym.blank)) = some true ∧
    ∀ v : Fin B, (v ∈ J ∨ v = last) →
      let G := (trajPushdownDAG B hdBlk htraj.2).toCompDAG
      ∃ (S : Finset (Fin B)) (locIn locOut : Fin B → PhaseSnap M b),
        S.card ≤ sAnc ∧
        v ∉ S ∧
        (∀ u ∈ S, u ∉ J ∧ u.val < v.val) ∧
        (∀ w ∈ insert v S, ∀ u ∈ G.preds w, u ∉ J → u ∈ S) ∧
        (v ∈ J → locOut v = jOut v) ∧
        (v = last → locOut v = jOut last) ∧
        ∀ w ∈ insert v S, LocalPhaseConsistent M x b B hb hB hdBlk G J S jOut locIn locOut w

/-- Equivalence between `trajPushdownDAG` at `phaseHeadBlk` and `blockCompGraphDAG` on predicates. -/
theorem trajPushdownDAG_preds_iff_blockCompGraph {k : Nat} (M : DetMultiTapeTM k) (x : Word)
    (b B : Nat) (hb : 1 ≤ b) (hB : 1 ≤ B)
    (htraj : ValidHeadTraj B hB (fun t j => phaseHeadBlk M x b j t.val))
    (u v : Fin B) :
    u ∈ (trajPushdownDAG B (fun t j => phaseHeadBlk M x b j t.val) htraj.2).toCompDAG.preds v ↔
      u ∈ (blockCompGraphDAG M x hb B).preds v := by
  classical
  let hdBlk : Fin B → Fin k → Int := fun t j => phaseHeadBlk M x b j t.val
  let G1 := trajPushdownDAG B hdBlk htraj.2
  let G2 := blockCompGraph M x hb B
  rw [G1.mem_preds_iff, blockCompGraphDAG, G2.mem_preds_iff]
  apply or_congr Iff.rfl
  apply exists_congr
  intro l
  dsimp only [G1, G2, trajPushdownDAG, blockCompGraph]
  have hext : ∀ (j : Fin k) (z : Nat), z < B →
      trajExt B hdBlk j z = phaseHeadBlk M x b j z := by
    intro j z hz
    simp [trajExt, hz, hdBlk]
  by_cases hl : l.val % 2 = 0
  · simp only [hl, ↓reduceIte]
    rw [leftExcLayer_next_iff, leftExcLayer_next_iff]
    constructor <;> rintro ⟨h1, h2, h3, hz⟩ <;> refine ⟨h1, ?_, ?_, fun z hzu hzv => ?_⟩
    · simpa [hext _ v.val v.isLt, hext _ (v.val - 1) (by omega)] using h2
    · simpa [hext _ u.val u.isLt, hext _ v.val v.isLt] using h3
    · simpa [hext _ z (by omega), hext _ v.val v.isLt] using hz z hzu hzv
    · simpa [hext _ v.val v.isLt, hext _ (v.val - 1) (by omega)] using h2
    · simpa [hext _ u.val u.isLt, hext _ v.val v.isLt] using h3
    · simpa [hext _ z (by omega), hext _ v.val v.isLt] using hz z hzu hzv
  · simp only [hl, ↓reduceIte]
    rw [rightExcLayer_next_iff, rightExcLayer_next_iff]
    constructor <;> rintro ⟨h1, h2, h3, hz⟩ <;> refine ⟨h1, ?_, ?_, fun z hzu hzv => ?_⟩
    · simpa [hext _ v.val v.isLt, hext _ (v.val - 1) (by omega)] using h2
    · simpa [hext _ u.val u.isLt, hext _ v.val v.isLt] using h3
    · simpa [hext _ z (by omega), hext _ v.val v.isLt] using hz z hzu hzv
    · simpa [hext _ v.val v.isLt, hext _ (v.val - 1) (by omega)] using h2
    · simpa [hext _ u.val u.isLt, hext _ v.val v.isLt] using h3
    · simpa [hext _ z (by omega), hext _ v.val v.isLt] using hz z hzu hzv

private theorem avoidPath_map {B d : Nat} {G1 G2 : CompDAG B d}
    (hGeq : ∀ u w : Fin B, u ∈ G1.preds w → u ∈ G2.preds w)
    {J : Finset (Fin B)} {n : Nat} {u v : Fin B} (hp : AvoidPath G1 J n u v) :
    AvoidPath G2 J n u v := by
  induction hp with
  | refl w => exact AvoidPath.refl w
  | @step _ a w z haw haJ _ ih => exact AvoidPath.step (hGeq a w haw) haJ ih

private theorem avoidPath_end_le {B d : Nat} {G : CompDAG B d} {J : Finset (Fin B)}
    {n : Nat} {u v : Fin B} (hp : AvoidPath G J n u v) : u.val ≤ v.val := by
  induction hp with
  | refl _ => exact le_rfl
  | step haw _ _ ih => exact le_trans (le_of_lt (G.pred_lt _ _ haw)) ih

/-- **Unconditional Soundness & Completeness of `SegregatorSigma4GameWins`.**
Given any segregator budget `(sCut, sAnc)` realized on `blockCompGraph M x hb B`, `M` halts
accepting on `x` in `B * b` steps if and only if `SegregatorSigma4GameWins M x b B hb hB sCut sAnc`. -/
theorem segregator_sigma4_sound_complete {k : Nat} (_hk : 1 ≤ k) (M : DetMultiTapeTM k) (x : Word)
    (b B : Nat) (hb : 1 ≤ b) (hB : 1 ≤ B) (sCut sAnc : Nat)
    (hseg : ∃ J : Finset (Fin B), IsSegregator (blockCompGraphDAG M x hb B) J sCut sAnc) :
    M.observe (M.run x (B * b)) = some true ↔
      SegregatorSigma4GameWins M x b B hb hB sCut sAnc := by
  classical
  let last : Fin B := ⟨B - 1, by omega⟩
  constructor
  · intro hacc
    obtain ⟨J, hJcut, hJanc⟩ := hseg
    let hdBlk : Fin B → Fin k → Int := fun t j => phaseHeadBlk M x b j t.val
    have htraj : ValidHeadTraj B hB hdBlk := by
      refine ⟨fun j => ?_, fun j t _ => phaseHeadBlk_step_le M x hb j t⟩
      dsimp only [hdBlk]
      unfold phaseHeadBlk DetMultiTapeTM.run DetMultiTapeTM.initCfg blkOfPos
      simp only [Nat.zero_mul, Function.iterate_zero, id_eq]
      exact Int.zero_ediv (b : Int)
    let jOut : Fin B → PhaseSnap M b := fun t => snapOfCfg M b (M.run x ((t.val + 1) * b))
    refine ⟨J, hdBlk, htraj, jOut, hJcut, ?_, fun v _ => ?_⟩
    · have heqB : (last.val + 1) * b = B * b := by dsimp [last]; rw [Nat.sub_add_cancel hB]
      change M.haltOut (jOut last).state = some true
      dsimp only [jOut, snapOfCfg]
      rw [heqB]
      exact hacc
    · let P1 := trajPushdownDAG B hdBlk htraj.2
      let G1 := P1.toCompDAG
      let G2 := blockCompGraphDAG M x hb B
      have hGeq : ∀ u w : Fin B, u ∈ G1.preds w ↔ u ∈ G2.preds w :=
        fun u w => trajPushdownDAG_preds_iff_blockCompGraph M x b B hb hB htraj u w
      have hAnc_sub : ∀ u : Fin B, u ∈ Anc G1 J v → u ∈ Anc G2 J v := by
        intro u hu
        obtain ⟨huJ, n, hp⟩ := (mem_Anc_iff G1 J u v).mp hu
        exact (mem_Anc_iff G2 J u v).mpr ⟨huJ, n, avoidPath_map (fun a w h => (hGeq a w).mp h) hp⟩
      let S : Finset (Fin B) := (Anc G1 J v).erase v
      have hS_sub : S ⊆ Anc G2 J v :=
        Finset.Subset.trans (Finset.erase_subset v _) (fun u hu => hAnc_sub u hu)
      have hScard : S.card ≤ sAnc := le_trans (Finset.card_le_card hS_sub) (hJanc v)
      let locIn : Fin B → PhaseSnap M b := fun w => snapOfCfg M b (M.run x (w.val * b))
      let locOut : Fin B → PhaseSnap M b := fun w => snapOfCfg M b (M.run x ((w.val + 1) * b))
      refine ⟨S, locIn, locOut, hScard, Finset.notMem_erase v _, fun u hu => ?_,
        fun w hw u hu huJ => ?_, fun _ => rfl, fun heq => by subst heq; rfl, fun w hw => ?_⟩
      · obtain ⟨hne, huA⟩ := Finset.mem_erase.mp hu
        obtain ⟨huJ, n, hp⟩ := (mem_Anc_iff G1 J u v).mp huA
        refine ⟨huJ, ?_⟩
        cases hp with
        | refl _ => exact absurd rfl hne
        | @step _ _ z _ haz _ hp' =>
            have hlt1 : u.val < z.val := G1.pred_lt z u haz
            have hle2 : z.val ≤ v.val := avoidPath_end_le hp'
            omega
      · have hne_uv : u ≠ v := by
          have hwv : w.val ≤ v.val := by
            rcases Finset.mem_insert.mp hw with rfl | hwS
            · exact le_rfl
            · obtain ⟨_, hmem⟩ := Finset.mem_erase.mp hwS
              obtain ⟨_, _, hp⟩ := (mem_Anc_iff G1 J w v).mp hmem
              exact avoidPath_end_le hp
          have huv := G1.pred_lt w u hu
          intro hsub
          have : u.val = v.val := congrArg Fin.val hsub
          omega
        refine Finset.mem_erase.mpr ⟨hne_uv, ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact Anc_of_pred G1 J hu huJ
        · exact Anc_pred_closed G1 J (Finset.erase_subset v _ hwS) hu huJ
      · refine ⟨fun j => rfl, ?_, ⟨fun hw0 => ?_, fun h0 => ?_⟩, fun j tgt hlo hhi => ?_⟩
        · have hloc_eq : localCfgOfSnap M hb (locIn w) = M.run x (w.val * b) := by
            rcases hcfg : M.run x (w.val * b) with ⟨st, hd, tp⟩
            simp only [localCfgOfSnap, locIn, snapOfCfg, hcfg]
            congr 1
            funext j pos
            exact readBlock_recover hb (tp j) pos
          unfold localPhaseEval locOut
          rw [hloc_eq]
          unfold DetMultiTapeTM.run
          have hm : (w.val + 1) * b = b + w.val * b := by ring
          rw [hm, Function.iterate_add_apply]
        · unfold locIn snapOfCfg DetMultiTapeTM.run DetMultiTapeTM.initCfg
          simp [hw0]
        · let prev : Fin B := ⟨w.val - 1, by omega⟩
          have hpspine : prev ∈ G1.preds w :=
            (P1.mem_preds_iff prev w).mpr (Or.inl ⟨h0, by change (w.val - 1) + 1 = w.val; omega⟩)
          have hmem : prev ∈ J ∨ prev ∈ S := by
            by_cases hpJ : prev ∈ J
            · exact Or.inl hpJ
            · right
              have hne_pv : prev ≠ v := Fin.ne_of_val_ne (by
                change w.val - 1 ≠ v.val
                have := G1.pred_lt w prev hpspine
                change w.val - 1 < w.val at this
                have hwv : w.val ≤ v.val := by
                  rcases Finset.mem_insert.mp hw with rfl | hwS
                  · exact le_rfl
                  · obtain ⟨_, _, hpath⟩ :=
                      (mem_Anc_iff G1 J w v).mp (Finset.erase_subset v _ hwS)
                    exact avoidPath_end_le hpath
                omega)
              refine Finset.mem_erase.mpr ⟨hne_pv, ?_⟩
              rcases Finset.mem_insert.mp hw with rfl | hwS
              · exact Anc_of_pred G1 J hpspine hpJ
              · exact Anc_pred_closed G1 J (Finset.erase_subset v _ hwS) hpspine hpJ
          have hsrc : (if prev ∈ J then jOut prev else locOut prev) =
              snapOfCfg M b (M.run x (w.val * b)) := by
            have hmul : (prev.val + 1) * b = w.val * b := by
              change (w.val - 1 + 1) * b = w.val * b
              rw [Nat.sub_add_cancel h0]
            split_ifs <;> simp only [jOut, locOut, hmul]
          refine ⟨hmem, ?_, ?_⟩
          · rw [hsrc]
          · rw [hsrc]
        · rcases Nat.eq_zero_or_pos w.val with hw0 | hwpos
          · left
            refine ⟨hw0, ?_⟩
            funext off
            unfold locIn snapOfCfg readBlock initBlock DetMultiTapeTM.run DetMultiTapeTM.initCfg
            simp [hw0]
          · have hsrc_blk := blockCompGraph_target_source M x hb B w j tgt ⟨hlo, hhi⟩
            rcases hsrc_blk with hnever | ⟨h0, hp1, hp2⟩ | ⟨u, huG2, hu_lt, hu_touch, hmiss⟩
            · right; left
              refine ⟨fun z hz => ⟨by omega, hnever z hz⟩, ?_⟩
              have heq0 := block_unchanged_between_visits M x hb j tgt 0 w.val (Nat.zero_le _)
                (fun z _ hzw => by have := hnever z hzw; omega)
              unfold locIn snapOfCfg
              dsimp only
              rw [heq0]
              unfold readBlock initBlock DetMultiTapeTM.run DetMultiTapeTM.initCfg
              simp only [Nat.zero_mul, Function.iterate_zero, id_eq]
            · right; right; left
              let prev : Fin B := ⟨w.val - 1, by omega⟩
              have hpspine : prev ∈ G1.preds w :=
                (P1.mem_preds_iff prev w).mpr (Or.inl ⟨h0, by change (w.val - 1) + 1 = w.val; omega⟩)
              have hmem : prev ∈ J ∨ prev ∈ S := by
                by_cases hpJ : prev ∈ J
                · exact Or.inl hpJ
                · right
                  have hne_pv : prev ≠ v := Fin.ne_of_val_ne (by
                    have hwv : w.val ≤ v.val := by
                      rcases Finset.mem_insert.mp hw with rfl | hwS
                      · exact le_rfl
                      · obtain ⟨_, _, hp⟩ := (mem_Anc_iff G1 J w v).mp (Finset.erase_subset v _ hwS)
                        exact avoidPath_end_le hp
                    change w.val - 1 ≠ v.val
                    omega)
                  refine Finset.mem_erase.mpr ⟨hne_pv, ?_⟩
                  rcases Finset.mem_insert.mp hw with rfl | hwS
                  · exact Anc_of_pred G1 J hpspine hpJ
                  · exact Anc_pred_closed G1 J (Finset.erase_subset v _ hwS) hpspine hpJ
              have hw_eq : (w.val - 1 + 1) * b = w.val * b := by rw [Nat.sub_add_cancel h0]
              refine ⟨h0, hmem, hp1, hp2, ?_⟩
              split_ifs <;> simp only [locIn, jOut, locOut, snapOfCfg, prev, hw_eq]
            · right; right; right
              have huG1 : u ∈ G1.preds w := (hGeq u w).mpr huG2
              have hmem : u ∈ J ∨ u ∈ S := by
                by_cases huJ : u ∈ J
                · exact Or.inl huJ
                · right
                  have hne_uv : u ≠ v := Fin.ne_of_val_ne (by
                    have hwv : w.val ≤ v.val := by
                      rcases Finset.mem_insert.mp hw with rfl | hwS
                      · exact le_rfl
                      · obtain ⟨_, _, hp⟩ := (mem_Anc_iff G1 J w v).mp (Finset.erase_subset v _ hwS)
                        exact avoidPath_end_le hp
                    have huv := G1.pred_lt w u huG1
                    omega)
                  refine Finset.mem_erase.mpr ⟨hne_uv, ?_⟩
                  rcases Finset.mem_insert.mp hw with rfl | hwS
                  · exact Anc_of_pred G1 J huG1 huJ
                  · exact Anc_pred_closed G1 J (Finset.erase_subset v _ hwS) huG1 huJ
              refine ⟨u, huG1, hu_lt, hmem, hu_touch.1, hu_touch.2, fun z hzu hzw =>
                ⟨by omega, hmiss z hzu hzw⟩, ?_⟩
              have heq_u := block_unchanged_between_visits M x hb j tgt (u.val + 1) w.val
                (by omega) (fun z hz1 hz2 => by have := hmiss z (by omega) hz2; omega)
              have hch : locIn w = snapOfCfg M b (M.run x (w.val * b)) := rfl
              rw [hch]
              dsimp only [snapOfCfg]
              rw [heq_u]
              split_ifs <;> rfl
  · rintro ⟨J, hdBlk, htraj, jOut, _, hobs, hforAll⟩
    let P := trajPushdownDAG B hdBlk htraj.2
    let G := P.toCompDAG
    have hreach : ∀ t : Fin B, ∃ v : Fin B, (v ∈ J ∨ v = last) ∧
        ∀ (S : Finset (Fin B)) (locIn locOut : Fin B → PhaseSnap M b),
          (v ∉ S) →
          (∀ w ∈ insert v S, ∀ u ∈ G.preds w, u ∉ J → u ∈ S) →
          t ∈ insert v S := by
      intro t
      obtain ⟨d, hd⟩ : ∃ d, t.val + d = B - 1 := ⟨B - 1 - t.val, by omega⟩
      induction d generalizing t with
      | zero =>
          have hteq : t = last := Fin.ext (by dsimp [last]; omega)
          refine ⟨last, Or.inr rfl, fun S _ _ _ _ => ?_⟩
          rw [hteq]; exact Finset.mem_insert_self _ _
      | succ d ih =>
          have hlt : t.val + 1 < B := by omega
          let t1 : Fin B := ⟨t.val + 1, hlt⟩
          by_cases htJ : t ∈ J
          · refine ⟨t, Or.inl htJ, fun S _ _ _ _ => Finset.mem_insert_self _ _⟩
          · obtain ⟨v, hv, hvreach⟩ := ih t1 (by dsimp [t1]; omega)
            refine ⟨v, hv, fun S locIn locOut hvS hclosed => ?_⟩
            have ht1_mem := hvreach S locIn locOut hvS hclosed
            have hspine : t ∈ G.preds t1 :=
              (P.mem_preds_iff t t1).mpr (Or.inl ⟨by dsimp [t1]; omega, rfl⟩)
            exact Finset.mem_insert_of_mem (hclosed t1 ht1_mem t hspine htJ)
    let AgreeAt : Nat → PhaseSnap M b → Prop := fun t snap =>
      let cfg := M.run x ((t + 1) * b)
      snap.state = cfg.state ∧
      snap.heads = cfg.heads ∧
      ∀ j tgt, phaseHeadBlk M x b j t - 1 ≤ tgt → tgt ≤ phaseHeadBlk M x b j t + 1 →
        snap.chunks j tgt = readBlock b (cfg.tapes j) tgt
    have hind : ∀ t : Nat, ∀ ht : t < B,
        (∀ j, hdBlk ⟨t, ht⟩ j = phaseHeadBlk M x b j t) ∧
        (⟨t, ht⟩ ∈ J → AgreeAt t (jOut ⟨t, ht⟩)) ∧
        (∀ v (_hv : v ∈ J ∨ v = last) S locIn locOut,
          S.card ≤ sAnc → v ∉ S →
          (∀ u ∈ S, u ∉ J ∧ u.val < v.val) →
          (∀ w ∈ insert v S, ∀ u ∈ G.preds w, u ∉ J → u ∈ S) →
          (v ∈ J → locOut v = jOut v) →
          (v = last → locOut v = jOut last) →
          (∀ w ∈ insert v S, LocalPhaseConsistent M x b B hb hB hdBlk G J S jOut locIn locOut w) →
          ⟨t, ht⟩ ∈ insert v S →
          AgreeAt t (locOut ⟨t, ht⟩)) := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
          intro ht
          let wt : Fin B := ⟨t, ht⟩
          have hd_eq : ∀ j, hdBlk wt j = phaseHeadBlk M x b j t := by
            rcases Nat.eq_zero_or_pos t with rfl | ht0
            · intro j
              rw [htraj.1 j]
              unfold phaseHeadBlk DetMultiTapeTM.run DetMultiTapeTM.initCfg blkOfPos
              simp only [Nat.zero_mul, Function.iterate_zero, id_eq]
              exact (Int.zero_ediv (b : Int)).symm
            · have ihprev := ih (t - 1) (by omega) (by omega)
              obtain ⟨v', hv', hv'reach⟩ := hreach wt
              obtain ⟨S', locIn', locOut', hSc', hvS', hSJ', hcl', hjv', hlv', hcon'⟩ :=
                hforAll v' hv'
              have hwt_mem := hv'reach S' locIn' locOut' hvS' hcl'
              have hcon_wt := hcon' wt hwt_mem
              have hprev_eq := hcon_wt.2.2.1.2 ht0
              dsimp only at hprev_eq
              obtain ⟨_, _, hhd_p⟩ := hprev_eq
              let prev : Fin B := ⟨t - 1, by omega⟩
              have hAg_prev : AgreeAt (t - 1) (if prev ∈ J then jOut prev else locOut' prev) := by
                by_cases hpJ : prev ∈ J
                · simp only [hpJ, ↓reduceIte]; exact ihprev.2.1 hpJ
                · simp only [hpJ, ↓reduceIte]
                  have hp_spine : prev ∈ G.preds wt :=
                    (P.mem_preds_iff prev wt).mpr (Or.inl ⟨ht0, by change t - 1 + 1 = t; omega⟩)
                  have hp_mem : prev ∈ insert v' S' :=
                    Finset.mem_insert_of_mem (hcl' wt hwt_mem prev hp_spine hpJ)
                  exact ihprev.2.2 v' hv' S' locIn' locOut' hSc' hvS' hSJ' hcl' hjv' hlv' hcon'
                    hp_mem
              have hmul : ((t - 1) + 1) * b = t * b := by rw [Nat.sub_add_cancel ht0]
              intro j
              rw [← hcon_wt.1 j, hhd_p]
              unfold phaseHeadBlk
              dsimp only [AgreeAt] at hAg_prev
              rw [hAg_prev.2.1, hmul]
          have hloc_agree : ∀ v (_hv : v ∈ J ∨ v = last) S locIn locOut,
              S.card ≤ sAnc → v ∉ S →
              (∀ u ∈ S, u ∉ J ∧ u.val < v.val) →
              (∀ w ∈ insert v S, ∀ u ∈ G.preds w, u ∉ J → u ∈ S) →
              (v ∈ J → locOut v = jOut v) →
              (v = last → locOut v = jOut last) →
              (∀ w ∈ insert v S, LocalPhaseConsistent M x b B hb hB hdBlk G J S jOut locIn locOut w) →
              wt ∈ insert v S →
              AgreeAt t (locOut wt) := by
            intro v hv S locIn locOut _ _ _ hcl _ _ hcon hwt
            have hc := hcon wt hwt
            have hst_in : (locIn wt).state = (M.run x (t * b)).state := by
              rcases Nat.eq_zero_or_pos t with rfl | ht0
              · rw [hc.2.2.1.1 rfl |>.1]; simp [DetMultiTapeTM.run, DetMultiTapeTM.initCfg]
              · obtain ⟨_, hst_p, _⟩ := hc.2.2.1.2 ht0
                let prev : Fin B := ⟨t - 1, by omega⟩
                have ihprev := ih (t - 1) (by omega) (by omega)
                have hAg_prev : AgreeAt (t - 1) (if prev ∈ J then jOut prev else locOut prev) := by
                  by_cases hpJ : prev ∈ J
                  · simp only [hpJ, ↓reduceIte]; exact ihprev.2.1 hpJ
                  · simp only [hpJ, ↓reduceIte]
                    have hp_sp : prev ∈ G.preds wt :=
                      (P.mem_preds_iff prev wt).mpr (Or.inl ⟨ht0, by change t - 1 + 1 = t; omega⟩)
                    exact ihprev.2.2 v hv S locIn locOut ‹_› ‹_› ‹_› hcl ‹_› ‹_› hcon
                      (Finset.mem_insert_of_mem (hcl wt hwt prev hp_sp hpJ))
                have hmul : ((t - 1) + 1) * b = t * b := by rw [Nat.sub_add_cancel ht0]
                rw [hst_p, hAg_prev.1, hmul]
            have hhd_in : (locIn wt).heads = (M.run x (t * b)).heads := by
              rcases Nat.eq_zero_or_pos t with rfl | ht0
              · rw [hc.2.2.1.1 rfl |>.2]; simp [DetMultiTapeTM.run, DetMultiTapeTM.initCfg]
              · obtain ⟨_, _, hhd_p⟩ := hc.2.2.1.2 ht0
                let prev : Fin B := ⟨t - 1, by omega⟩
                have ihprev := ih (t - 1) (by omega) (by omega)
                have hAg_prev : AgreeAt (t - 1) (if prev ∈ J then jOut prev else locOut prev) := by
                  by_cases hpJ : prev ∈ J
                  · simp only [hpJ, ↓reduceIte]; exact ihprev.2.1 hpJ
                  · simp only [hpJ, ↓reduceIte]
                    have hp_sp : prev ∈ G.preds wt :=
                      (P.mem_preds_iff prev wt).mpr (Or.inl ⟨ht0, by change t - 1 + 1 = t; omega⟩)
                    exact ihprev.2.2 v hv S locIn locOut ‹_› ‹_› ‹_› hcl ‹_› ‹_› hcon
                      (Finset.mem_insert_of_mem (hcl wt hwt prev hp_sp hpJ))
                have hmul : ((t - 1) + 1) * b = t * b := by rw [Nat.sub_add_cancel ht0]
                rw [hhd_p, hAg_prev.2.1, hmul]
            have hwin_in : ∀ j tgt, phaseHeadBlk M x b j t - 1 ≤ tgt →
                tgt ≤ phaseHeadBlk M x b j t + 1 →
                (locIn wt).chunks j tgt = readBlock b ((M.run x (t * b)).tapes j) tgt := by
              intro j tgt hlo hhi
              have hlo' : hdBlk wt j - 1 ≤ tgt := by rw [hd_eq j]; exact hlo
              have hhi' : tgt ≤ hdBlk wt j + 1 := by rw [hd_eq j]; exact hhi
              rcases hc.2.2.2 j tgt hlo' hhi' with
                ⟨hw0, hch⟩ | ⟨hnev, hch⟩ | ⟨h0, _, hp1, hp2, hch⟩ |
                ⟨u, huG, _, _, hu1, hu2, hmiss, hch⟩
              · have ht0 : t = 0 := hw0
                rw [hch, ht0]
                unfold initBlock readBlock DetMultiTapeTM.run DetMultiTapeTM.initCfg
                simp only [Nat.zero_mul, Function.iterate_zero, id_eq]
              · have hmiss_true : ∀ z < t,
                    ¬ (phaseHeadBlk M x b j z - 1 ≤ tgt ∧ tgt ≤ phaseHeadBlk M x b j z + 1) := by
                  intro z hzt
                  obtain ⟨hz, hnot⟩ := hnev z hzt
                  have hzd := (ih z hzt (by omega)).1 j
                  intro hbad
                  apply hnot
                  rw [hzd]
                  omega
                have heq0 := block_unchanged_between_visits M x hb j tgt 0 t (Nat.zero_le _)
                  (fun z _ hzt => hmiss_true z hzt)
                rw [hch, heq0]
                unfold readBlock initBlock DetMultiTapeTM.run DetMultiTapeTM.initCfg
                simp only [Nat.zero_mul, Function.iterate_zero, id_eq]
              · have ht0 : 0 < t := h0
                let prev : Fin B := ⟨t - 1, by omega⟩
                have ihprev := ih (t - 1) (by omega) (by omega)
                have hAg_prev : AgreeAt (t - 1) (if prev ∈ J then jOut prev else locOut prev) := by
                  by_cases hpJ : prev ∈ J
                  · simp only [hpJ, ↓reduceIte]; exact ihprev.2.1 hpJ
                  · simp only [hpJ, ↓reduceIte]
                    have hp_sp : prev ∈ G.preds wt :=
                      (P.mem_preds_iff prev wt).mpr (Or.inl ⟨ht0, by change t - 1 + 1 = t; omega⟩)
                    exact ihprev.2.2 v hv S locIn locOut ‹_› ‹_› ‹_› hcl ‹_› ‹_› hcon
                      (Finset.mem_insert_of_mem (hcl wt hwt prev hp_sp hpJ))
                have hpd : hdBlk ⟨t - 1, by omega⟩ j = phaseHeadBlk M x b j (t - 1) := ihprev.1 j
                have hp1' : tgt - 1 ≤ hdBlk ⟨t - 1, by omega⟩ j := hp1
                have hp2' : hdBlk ⟨t - 1, by omega⟩ j ≤ tgt + 1 := hp2
                have hmul : ((t - 1) + 1) * b = t * b := by rw [Nat.sub_add_cancel ht0]
                have hchunk_eq := hAg_prev.2.2 j tgt
                  (by rw [← hpd]; omega)
                  (by rw [← hpd]; omega)
                rw [hch, hchunk_eq, hmul]
              · have hu_lt : u.val < t := G.pred_lt wt u huG
                have ihu := ih u.val hu_lt u.isLt
                have hAg_u : AgreeAt u.val (if u ∈ J then jOut u else locOut u) := by
                  by_cases huJ : u ∈ J
                  · simp only [huJ, ↓reduceIte]; exact ihu.2.1 huJ
                  · simp only [huJ, ↓reduceIte]
                    exact ihu.2.2 v hv S locIn locOut ‹_› ‹_› ‹_› hcl ‹_› ‹_› hcon
                      (Finset.mem_insert_of_mem (hcl wt hwt u huG huJ))
                have hud : hdBlk u j = phaseHeadBlk M x b j u.val := by
                  have hfe : (⟨u.val, u.isLt⟩ : Fin B) = u := Fin.ext rfl
                  rw [← hfe]
                  exact ihu.1 j
                have hchunk_eq := hAg_u.2.2 j tgt
                  (by rw [← hud]; omega) (by rw [← hud]; omega)
                have hmiss_true : ∀ z, u.val + 1 ≤ z → z < t →
                    ¬ (phaseHeadBlk M x b j z - 1 ≤ tgt ∧ tgt ≤ phaseHeadBlk M x b j z + 1) := by
                  intro z hz1 hz2
                  obtain ⟨hz, hnot⟩ := hmiss z hz1 hz2
                  have hzd := (ih z hz2 (by omega)).1 j
                  intro hbad
                  apply hnot
                  rw [hzd]
                  omega
                have heq_u := block_unchanged_between_visits M x hb j tgt (u.val + 1) t
                  (by omega) hmiss_true
                rw [hch, hchunk_eq, ← heq_u]
            have hdet := blockCompGraph_phase_determinism M x hb B wt (locIn wt) hst_in hhd_in hwin_in
            dsimp only [AgreeAt]
            rw [hc.2.1]
            exact hdet
          refine ⟨hd_eq, fun hwtJ => ?_, hloc_agree⟩
          obtain ⟨S, locIn, locOut, hSc, hvS, hSJ, hcl, hjv, hlv, hcon⟩ := hforAll wt (Or.inl hwtJ)
          have hAg := hloc_agree wt (Or.inl hwtJ) S locIn locOut hSc hvS hSJ hcl hjv hlv hcon
            (Finset.mem_insert_self _ _)
          rwa [← hjv hwtJ]
    obtain ⟨S, locIn, locOut, hSc, hvS, hSJ, hcl, hjv, hlv, hcon⟩ := hforAll last (Or.inr rfl)
    have hAg_last := (hind (B - 1) (by omega)).2.2 last (Or.inr rfl) S locIn locOut
      hSc hvS hSJ hcl hjv hlv hcon (Finset.mem_insert_self _ _)
    have heqB : ((B - 1) + 1) * b = B * b := by rw [Nat.sub_add_cancel hB]
    have hst_last : (jOut last).state = (M.run x (B * b)).state := by
      rw [← hlv rfl, ← heqB]
      exact hAg_last.1
    unfold DetMultiTapeTM.observe at hobs ⊢
    dsimp only at hobs
    rwa [← hst_last]

end PPSTBlockComputationDAGCore

end PNP
