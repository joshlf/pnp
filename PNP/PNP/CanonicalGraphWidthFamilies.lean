/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphBranchWidthAndTreeWidthCore

/-!
# Canonical Graph Width Families: Forests, Brambles, and 2D/3D Grids

This module develops constructive tree-width, branch-width, and cut-expansion results over
`PNP.GraphBranchWidthAndTreeWidthCore`:

1. **Interval-Chain Tree Decompositions (`Section 1`):**
   - `mkChainBagTree` and `mkChainBagTree_localRI_of_interval`: shared interval-property engine
     yielding running intersection (`LocalRI`) across linear decompositions.

2. **Forests & Acyclic Graphs (`Section 2`):**
   - `NoBacktrackTrail` and `IsAcyclicGraph`: finite graph acyclicity (ruling out both simple
     cycles and parallel-edge 2-cycles).
   - Constructive leaf-peeling (`forest_tw_le_one`, `forest_bw_le_two`): every acyclic graph has
     `tw ≤ 1` and `bw ≤ 2`.

3. **Seymour–Thomas Brambles (`Section 3`):**
   - `HyperWalk`, `HyperConnected`, `HyperTouches`, `Bramble`, and `Bramble.HasOrderAtLeast`.
   - Hitting-bag theorem `bramble_bag_hits_all` and weak duality `bramble_hitting_le_tw_plus_one`.

4. **Canonical Graph, Strip, and Grid Families (`Section 4`):**
   - `pathGraph` (`tw ≤ 1`, `bw ≤ 2`), `cycleGraph` (`tw ≤ 2`, `bw ≤ 3`).
   - `rectGridGraph`, `stripGraph`, `grid2Graph`: bounded degree `≤ 4`, `tw(rectGridGraph rows cols) ≤ rows`,
     exact `grid2Graph_tw_exact` (`tw = m` for `m ≥ 2`), and `grid2Graph_bw_bounds`.
   - `grid3Graph`: bounded degree `≤ 6`, `tw(grid3Graph m) ≤ m * m`, and balanced cut expansion
     `grid3_expansion` (`m^2 / 9 ≤ |cutEdges S|`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CanonicalGraphWidthFamilies

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.GraphBranchWidthAndTreeWidthCore

/-! ## Section 1: List Helpers & Linear Interval-Chain `BagTree` Engine -/

private theorem memBool_eq_true_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => nomatch h)⟩
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem memBool_eq_false_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false =>
      exact ⟨(fun _ h => by have := memBool_eq_true_iff.mpr h; rw [hm] at this; cases this),
        (fun _ => rfl)⟩
  | true =>
      exact ⟨(fun h => by cases h), (fun h => False.elim (h (memBool_eq_true_iff.mp hm)))⟩

private theorem foldl_max_le_local {α : Type} (f : α → Nat) (M : Nat) (xs : List α) (init : Nat)
    (hi : init ≤ M) (h : ∀ x ∈ xs, f x ≤ M) :
    xs.foldl (fun m x => max m (f x)) init ≤ M := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
      dsimp only [List.foldl_cons]
      exact ih (max init (f x)) (Nat.max_le.mpr ⟨hi, h x List.mem_cons_self⟩)
        (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem le_foldl_max_of_mem_local {α : Type} (f : α → Nat) (xs : List α) :
    ∀ (init : Nat) {x : α}, x ∈ xs → f x ≤ xs.foldl (fun m y => max m (f y)) init := by
  induction xs with
  | nil => intro _ _ hx; cases hx
  | cons y ys ih =>
      intro init x hx
      have hmono : ∀ (zs : List α) (a : Nat), a ≤ zs.foldl (fun m z => max m (f z)) a := by
        intro zs
        induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs ihz =>
            intro a
            exact Nat.le_trans (Nat.le_max_left a (f z)) (ihz _)
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hy
      · exact Nat.le_trans (Nat.le_max_right init (f x)) (hmono ys _)
      · exact ih _ hy

private theorem mem_canonSubset_local {n : Nat} (p : Fin n → Bool) (v : Fin n) :
    v ∈ (List.finRange n).filter p ↔ p v = true := by
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun hv => ⟨List.mem_finRange v, hv⟩⟩

/-- Construct a linear chain `BagTree` from a list of vertex bags. -/
def mkChainBagTree {numV : Nat} : List (List (Fin numV)) → BagTree numV
  | [] => .node [] []
  | [b] => .node b []
  | b :: b2 :: bs => .node b [mkChainBagTree (b2 :: bs)]

/-- Root bag of `mkChainBagTree (b :: bs)` is `b`. -/
theorem mkChainBagTree_cons_bag {numV : Nat} (b : List (Fin numV)) (bs : List (List (Fin numV))) :
    (mkChainBagTree (b :: bs)).bag = b := by
  cases bs <;> rfl

/-- `maxBagCard` of `mkChainBagTree bags` is bounded by `M` whenever every bag has card `≤ M`. -/
theorem mkChainBagTree_maxBagCard_le {numV : Nat} (M : Nat) (bags : List (List (Fin numV)))
    (hb : ∀ b ∈ bags, bagCard b ≤ M) :
    (mkChainBagTree bags).maxBagCard ≤ M := by
  induction bags with
  | nil =>
      dsimp only [mkChainBagTree]
      rw [BagTree.maxBagCard_node]
      simp only [bagCard, dedupLits, List.length_nil, List.foldl_nil, Nat.max_zero]
      exact Nat.zero_le M
  | cons b bs ih =>
      cases bs with
      | nil =>
          dsimp only [mkChainBagTree]
          rw [BagTree.maxBagCard_node]
          have hb0 := hb b List.mem_cons_self
          simpa using hb0
      | cons b2 bs2 =>
          dsimp only [mkChainBagTree]
          rw [BagTree.maxBagCard_node]
          have hb0 := hb b List.mem_cons_self
          have ih' := ih (fun x hx => hb x (List.mem_cons_of_mem b hx))
          simpa [Nat.max_le] using And.intro hb0 ih'

/-- Vertex occurrence in `mkChainBagTree bags` matches membership in at least one bag. -/
theorem mkChainBagTree_hasVert_iff {numV : Nat} (bags : List (List (Fin numV))) (v : Fin numV) :
    (mkChainBagTree bags).hasVert v = true ↔ ∃ b ∈ bags, v ∈ b := by
  induction bags with
  | nil =>
      dsimp only [mkChainBagTree]
      rw [BagTree.hasVert_node]
      simp [memBool_eq_true_iff]
  | cons b bs ih =>
      cases bs with
      | nil =>
          dsimp only [mkChainBagTree]
          rw [BagTree.hasVert_node]
          simp [memBool_eq_true_iff]
      | cons b2 bs2 =>
          dsimp only [mkChainBagTree]
          rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_cons, List.any_nil,
            Bool.or_false, memBool_eq_true_iff, ih]
          exact ⟨fun h => h.elim (fun h1 => ⟨b, List.mem_cons_self, h1⟩)
              (fun ⟨x, hx, hv⟩ => ⟨x, List.mem_cons_of_mem b hx, hv⟩),
            fun ⟨x, hx, hv⟩ => (List.mem_cons.mp hx).elim
              (fun heq => Or.inl (heq ▸ hv)) (fun hxs => Or.inr ⟨x, hxs, hv⟩)⟩

/-- If some bag in `bags` contains all incident vertices of `e`, `mkChainBagTree bags` covers `e`. -/
theorem mkChainBagTree_coversHyperedge_of_mem (H : FiniteHypergraph)
    (bags : List (List (Fin H.numV))) (e : Fin H.numE)
    (hmem : ∃ b ∈ bags, ∀ v : Fin H.numV, H.inc e v = true → v ∈ b) :
    (mkChainBagTree bags).coversHyperedge H e = true := by
  have hall : ∀ b : List (Fin H.numV),
      (∀ v : Fin H.numV, H.inc e v = true → v ∈ b) →
      (H.incVerts e).all (fun v => memBool v b) = true := fun b hsub => by
    rw [List.all_eq_true]
    intro v hv
    dsimp only [FiniteHypergraph.incVerts] at hv
    exact memBool_eq_true_iff.mpr (hsub v (mem_canonSubset_local _ _ |>.mp hv))
  induction bags with
  | nil => obtain ⟨_, hm, _⟩ := hmem; cases hm
  | cons b bs ih =>
      obtain ⟨x, hx, hxsub⟩ := hmem
      cases bs with
      | nil =>
          obtain rfl := List.mem_singleton.mp hx
          dsimp only [mkChainBagTree]
          rw [BagTree.coversHyperedge_node, Bool.or_eq_true]
          exact Or.inl (hall x hxsub)
      | cons b2 bs2 =>
          dsimp only [mkChainBagTree]
          rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.any_cons,
            List.any_nil, Bool.or_false]
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact Or.inl (hall x hxsub)
          · exact Or.inr (ih ⟨x, hrest, hxsub⟩)

private theorem mkChainBagTree_localRI_offset {numV : Nat} (v : Fin numV) :
    ∀ (bags : List (List (Fin numV))) (off lo hi : Nat),
      (∀ (j : Nat) (hj : j < bags.length), v ∈ bags[j] ↔ lo ≤ off + j ∧ off + j ≤ hi) →
      (mkChainBagTree bags).LocalRI v
  | [], _, _, _, _ => by
      dsimp only [mkChainBagTree]
      rw [BagTree.localRI_node]
      exact ⟨(fun _ h => False.elim (List.not_mem_nil h)),
        (fun _ h => False.elim (List.not_mem_nil h)),
        (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
  | [b], _, _, _, _ => by
      dsimp only [mkChainBagTree]
      rw [BagTree.localRI_node]
      exact ⟨(fun _ h => False.elim (List.not_mem_nil h)),
        (fun _ h => False.elim (List.not_mem_nil h)),
        (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
  | b :: b2 :: bs, off, lo, hi, hint => by
      let tail := b2 :: bs
      let bbs := b :: tail
      have hint' : ∀ (j : Nat) (hj : j < tail.length),
          v ∈ tail[j] ↔ lo ≤ (off + 1) + j ∧ (off + 1) + j ≤ hi := fun j hj => by
        have hlt : j + 1 < bbs.length := Nat.succ_lt_succ hj
        have h := hint (j + 1) hlt
        dsimp only [bbs, List.getElem_cons_succ] at h
        have heq : off + (j + 1) = off + 1 + j := by omega
        rw [← heq]
        exact h
      have hch_ri := mkChainBagTree_localRI_offset v (b2 :: bs) (off + 1) lo hi hint'
      dsimp only [mkChainBagTree]
      rw [BagTree.localRI_node]
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        obtain rfl := List.mem_singleton.mp hc
        exact hch_ri
      · intro c hc hvb hvc
        obtain rfl := List.mem_singleton.mp hc
        rw [mkChainBagTree_hasVert_iff] at hvc
        obtain ⟨x, hx, hvx⟩ := hvc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hb0 : lo ≤ off + 0 ∧ off + 0 ≤ hi :=
          (hint 0 (Nat.zero_lt_succ _)).mp hvb
        have hxj : lo ≤ off + 1 + j ∧ off + 1 + j ≤ hi := (hint' j hj).mp hvx
        have hb2 : lo ≤ off + 1 + 0 ∧ off + 1 + 0 ≤ hi := by omega
        have hmem2 : v ∈ b2 := (hint' 0 (Nat.zero_lt_succ _)).mpr hb2
        rw [mkChainBagTree_cons_bag]
        exact hmem2
      · intro i j hi_lt hj_lt hne
        simp only [List.length_cons, List.length_nil] at hi_lt hj_lt
        omega

/-- Interval condition gives `LocalRI v` for `mkChainBagTree bags`. -/
theorem mkChainBagTree_localRI_of_interval {numV : Nat} (v : Fin numV)
    (bags : List (List (Fin numV))) (lo hi : Nat)
    (hint : ∀ (j : Nat) (hj : j < bags.length), v ∈ bags[j] ↔ lo ≤ j ∧ j ≤ hi) :
    (mkChainBagTree bags).LocalRI v :=
  mkChainBagTree_localRI_offset v bags 0 lo hi (fun j hj => by simpa only [Nat.zero_add] using hint j hj)

/-! ## Section 2: Forests & Acyclic Graphs (`tw ≤ 1`, `bw ≤ 2`) -/

/-- Adjacent vertex pair along hyperedge/graph edge `e` in `G`. -/
def EdgeStep (G : TseitinGraph) (e : Fin G.numE) (u v : Fin G.numV) : Prop :=
  ((G.endpoints e).1 = u ∧ (G.endpoints e).2 = v) ∨
  ((G.endpoints e).2 = u ∧ (G.endpoints e).1 = v)

/-- Non-backtracking edge trail from `u` to `v`: consecutive edges along the walk never
immediately repeat the same edge `e`. -/
inductive NoBacktrackTrail (G : TseitinGraph) : List (Fin G.numE) → Fin G.numV → Fin G.numV → Prop
  | nil (v : Fin G.numV) : NoBacktrackTrail G [] v v
  | cons (e : Fin G.numE) (es : List (Fin G.numE)) (u w v : Fin G.numV) :
      EdgeStep G e u w →
      (match es.head? with | none => True | some e' => e ≠ e') →
      NoBacktrackTrail G es w v →
      NoBacktrackTrail G (e :: es) u v

/-- Acyclic `TseitinGraph`: no non-empty non-backtracking closed trail (rules out both simple
cycles and multi-edge 2-cycles). -/
def IsAcyclicGraph (G : TseitinGraph) : Prop :=
  ∀ (es : List (Fin G.numE)) (v : Fin G.numV), es ≠ [] → NoBacktrackTrail G es v v → False

/-- Induced incident edges of `v` whose both endpoints lie in `S`. -/
def inducedIncEdges (G : TseitinGraph) (S : List (Fin G.numV)) (v : Fin G.numV) : List (Fin G.numE) :=
  (incEdges G v).filter fun e => decide ((G.endpoints e).1 ∈ S && (G.endpoints e).2 ∈ S)

private theorem noBacktrackTrail_subslice_len (G : TseitinGraph) (es : List (Fin G.numE))
    (verts : List (Fin G.numV)) (hlen : verts.length = es.length + 1)
    (hstep : ∀ (p : Nat) (hp : p < es.length),
      EdgeStep G es[p] (verts[p]'(by rw [hlen]; exact Nat.lt_succ_of_lt hp))
        (verts[p + 1]'(by rw [hlen]; exact Nat.succ_lt_succ hp)))
    (hnb : ∀ (p : Nat) (hp : p + 1 < es.length), es[p] ≠ es[p + 1]) :
    ∀ (len a b : Nat) (_hdiff : b - a = len) (hab : a ≤ b) (hb : b < verts.length),
      NoBacktrackTrail G ((es.drop a).take (b - a))
        (verts[a]'(Nat.lt_of_le_of_lt hab hb)) (verts[b]'hb)
  | 0, a, b, hdiff, _, hb => by
      have heq : a = b := by omega
      subst heq
      rw [Nat.sub_self, List.take_zero]
      exact NoBacktrackTrail.nil _
  | d + 1, a, b, hdiff, hab, hb => by
      have ha_lt_b : a < b := by omega
      have ha_e : a < es.length := by rw [hlen] at hb; omega
      have hdrop : es.drop a = es[a] :: es.drop (a + 1) := List.drop_eq_getElem_cons ha_e
      rw [hdiff, hdrop, List.take_succ_cons]
      have ha1_v : a + 1 < verts.length := by omega
      have hstep_a := hstep a ha_e
      have hih := noBacktrackTrail_subslice_len G es verts hlen hstep hnb d (a + 1) b
        (by omega) ha_lt_b hb
      have hsub_eq : b - (a + 1) = d := by omega
      rw [hsub_eq] at hih
      refine NoBacktrackTrail.cons es[a] ((es.drop (a + 1)).take d)
        (verts[a]'(Nat.lt_of_le_of_lt hab hb)) (verts[a + 1]'ha1_v) (verts[b]'hb)
        hstep_a ?_ hih
      cases hd : d with
      | zero => simp [List.take_zero]
      | succ d' =>
          have ha1_e : a + 1 < es.length := by rw [hlen] at hb; omega
          have hdrop1 : es.drop (a + 1) = es[a + 1] :: es.drop (a + 2) :=
            List.drop_eq_getElem_cons ha1_e
          rw [hdrop1, List.take_succ_cons]
          exact hnb a ha1_e

private theorem noBacktrackTrail_subslice (G : TseitinGraph) (es : List (Fin G.numE))
    (verts : List (Fin G.numV)) (hlen : verts.length = es.length + 1)
    (hstep : ∀ (p : Nat) (hp : p < es.length),
      EdgeStep G es[p] (verts[p]'(by rw [hlen]; exact Nat.lt_succ_of_lt hp))
        (verts[p + 1]'(by rw [hlen]; exact Nat.succ_lt_succ hp)))
    (hnb : ∀ (p : Nat) (hp : p + 1 < es.length), es[p] ≠ es[p + 1])
    (a b : Nat) (hab : a < b) (hb : b < verts.length) :
    NoBacktrackTrail G ((es.drop a).take (b - a))
      (verts[a]'(Nat.lt_trans hab hb)) (verts[b]'hb) :=
  noBacktrackTrail_subslice_len G es verts hlen hstep hnb (b - a) a b rfl (Nat.le_of_lt hab) hb

private theorem exists_dup_indices {α : Type} :
    ∀ (xs : List α), ¬xs.Nodup →
      ∃ (a b : Nat) (hab : a < b) (hb : b < xs.length), xs[a]'(Nat.lt_trans hab hb) = xs[b]'hb
  | [], h => absurd List.nodup_nil h
  | x :: xs, h => by
      by_cases hmem : x ∈ xs
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
        exact ⟨0, j + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj, rfl⟩
      · have hxs : ¬xs.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨hmem, hnd⟩)
        obtain ⟨a, b, hab, hb, heq⟩ := exists_dup_indices xs hxs
        exact ⟨a + 1, b + 1, Nat.succ_lt_succ hab, Nat.succ_lt_succ hb, heq⟩

private theorem extend_walk_of_deg_ge_two (G : TseitinGraph) (S : List (Fin G.numV))
    (hdeg : ∀ v ∈ S, 2 ≤ (inducedIncEdges G S v).length) :
    ∀ (k : Nat) (v₀ : Fin G.numV), v₀ ∈ S →
      ∃ (es : List (Fin G.numE)) (verts : List (Fin G.numV))
        (he_len : es.length = k) (hv_len : verts.length = k + 1),
        (∀ x ∈ verts, x ∈ S) ∧
        (∀ (p : Nat) (hp : p < es.length),
          EdgeStep G es[p] (verts[p]'(by rw [hv_len, ← he_len]; exact Nat.lt_succ_of_lt hp))
            (verts[p + 1]'(by rw [hv_len, ← he_len]; exact Nat.succ_lt_succ hp))) ∧
        (∀ (p : Nat) (hp : p + 1 < es.length), es[p] ≠ es[p + 1])
  | 0, v₀, hv₀ =>
      ⟨[], [v₀], rfl, rfl, fun _ hx => (List.mem_singleton.mp hx) ▸ hv₀,
        fun _ hp => False.elim (Nat.not_lt_zero _ hp),
        fun _ hp => False.elim (Nat.not_lt_zero _ hp)⟩
  | k + 1, v₀, hv₀ => by
      obtain ⟨es, verts, he_len, hv_len, hsub, hstep, hnb⟩ :=
        extend_walk_of_deg_ge_two G S hdeg k v₀ hv₀
      have hk_last : verts.length - 1 < verts.length := by omega
      let u := verts[verts.length - 1]'hk_last
      have hu : u ∈ S := hsub u (List.getElem_mem hk_last)
      have hdu := hdeg u hu
      have hnd_u : (inducedIncEdges G S u).Nodup := (incEdges_nodup G u).filter _
      obtain ⟨e_next, he_ind, he_ne_last⟩ :
          ∃ e ∈ inducedIncEdges G S u, ∀ e_last, es[es.length - 1]? = some e_last → e ≠ e_last := by
        cases hes : es[es.length - 1]? with
        | none =>
            cases hind_u : inducedIncEdges G S u with
            | nil => rw [hind_u] at hdu; simp at hdu
            | cons e _ => exact ⟨e, List.mem_cons_self, fun _ h => by cases h⟩
        | some e_last =>
            let avail := (inducedIncEdges G S u).filter fun e => decide (e ≠ e_last)
            have hav_ne : avail ≠ [] := by
              intro hnil
              have hle_single : ∀ e ∈ inducedIncEdges G S u, e ∈ [e_last] := by
                intro e he
                by_contra hne
                have he_av : e ∈ avail :=
                  List.mem_filter.mpr ⟨he, decide_eq_true fun h => hne (List.mem_singleton.mpr h)⟩
                rw [hnil] at he_av; cases he_av
              have hle1 := nodup_length_le_of_subset _ [e_last] hnd_u hle_single
              simp only [List.length_singleton] at hle1
              omega
            cases hav : avail with
            | nil => exact False.elim (hav_ne hav)
            | cons e _ =>
                have he_av : e ∈ avail := by rw [hav]; exact List.mem_cons_self
                obtain ⟨he_i, he_f⟩ := List.mem_filter.mp he_av
                exact ⟨e, he_i, fun el hsome => by
                  have h_eq : e_last = el := Option.some.inj hsome
                  exact h_eq ▸ of_decide_eq_true he_f⟩
      obtain ⟨he_inc, he_both⟩ := List.mem_filter.mp he_ind
      have hb12 := (Bool.and_eq_true _ _).mp (of_decide_eq_true he_both)
      have hep := (incEdges_mem_iff G u e_next).mp he_inc
      let w : Fin G.numV :=
        if (G.endpoints e_next).1 = u then (G.endpoints e_next).2 else (G.endpoints e_next).1
      have hw : w ∈ S := by
        dsimp only [w]
        split_ifs
        · exact of_decide_eq_true hb12.2
        · exact of_decide_eq_true hb12.1
      have hw_step : EdgeStep G e_next u w := by
        dsimp only [w, EdgeStep]
        split_ifs with h1
        · exact Or.inl ⟨h1, rfl⟩
        · exact Or.inr ⟨hep.elim (fun h => absurd h h1) id, rfl⟩
      refine ⟨es ++ [e_next], verts ++ [w], by simp [he_len], by simp [hv_len], ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hsub x h
        · exact (List.mem_singleton.mp h) ▸ hw
      · intro p hp
        simp only [List.length_append, List.length_singleton] at hp
        by_cases hp_lt : p < es.length
        · have hp1_lt : p + 1 < verts.length := by omega
          rw [List.getElem_append_left hp_lt,
            List.getElem_append_left (by omega : p < verts.length),
            List.getElem_append_left hp1_lt]
          exact hstep p hp_lt
        · have hpeq : p = es.length := by omega
          subst hpeq
          have hpv : es.length = verts.length - 1 := by omega
          rw [List.getElem_append_right (Nat.le_refl _)]
          rw [List.getElem_append_left (by omega : es.length < verts.length)]
          rw [List.getElem_append_right (by omega : verts.length ≤ es.length + 1)]
          have hz1 : es.length - es.length = 0 := Nat.sub_self _
          have hz2 : es.length + 1 - verts.length = 0 := by omega
          simp only [hz1, hz2, List.getElem_cons_zero]
          have heq_u : verts[es.length] = u := by
            dsimp only [u]; congr 1
          rw [heq_u]
          exact hw_step
      · intro p hp
        simp only [List.length_append, List.length_singleton] at hp
        by_cases hp1_lt : p + 1 < es.length
        · rw [List.getElem_append_left (by omega : p < es.length),
            List.getElem_append_left hp1_lt]
          exact hnb p hp1_lt
        · have hpeq : p + 1 = es.length := by omega
          have hp_lt : p < es.length := by omega
          rw [List.getElem_append_left hp_lt, List.getElem_append_right (by omega : es.length ≤ p + 1)]
          have hz : p + 1 - es.length = 0 := by omega
          simp only [hz, List.getElem_cons_zero]
          have hsome : es[es.length - 1]? = some es[p] := by
            have hpeq' : es.length - 1 = p := by omega
            rw [hpeq', List.getElem?_eq_getElem hp_lt]
          exact (he_ne_last es[p] hsome).symm

/-- **Leaf existence in finite acyclic graphs:** every non-empty duplicate-free vertex subset
`S` in an `IsAcyclicGraph G` contains a vertex of induced degree at most `1`. -/
theorem acyclic_has_leaf_in_subset (G : TseitinGraph) (hacyc : IsAcyclicGraph G)
    (S : List (Fin G.numV)) (hS_nd : S.Nodup) (hS_ne : S ≠ []) :
    ∃ v ∈ S, (inducedIncEdges G S v).length ≤ 1 := by
  by_contra hno
  have hdeg : ∀ v ∈ S, 2 ≤ (inducedIncEdges G S v).length := fun v hv => by
    have hlt : ¬(inducedIncEdges G S v).length ≤ 1 := fun h => hno ⟨v, hv, h⟩
    omega
  obtain ⟨v₀, hv₀⟩ : ∃ v, v ∈ S := by
    cases S with
    | nil => exact False.elim (hS_ne rfl)
    | cons x _ => exact ⟨x, List.mem_cons_self⟩
  obtain ⟨es, verts, he_len, hv_len, hsub, hstep, hnb⟩ :=
    extend_walk_of_deg_ge_two G S hdeg S.length v₀ hv₀
  have hnot_nd : ¬verts.Nodup := fun hnd => by
    have hle := nodup_length_le_of_subset verts S hnd hsub
    omega
  obtain ⟨a, b, hab, hb, heq⟩ := exists_dup_indices verts hnot_nd
  have htr := noBacktrackTrail_subslice G es verts (by omega) hstep hnb a b hab hb
  rw [← heq] at htr
  have hne_nil : (es.drop a).take (b - a) ≠ [] := by
    intro hnil
    have hl := congrArg List.length hnil
    rw [List.length_take, List.length_drop, List.length_nil] at hl
    omega
  exact hacyc _ _ hne_nil htr

mutual
  private def attachChildAt {numV : Nat} (anchor : Fin numV) (child : BagTree numV) :
      BagTree numV → BagTree numV
    | .node bag children =>
        if memBool anchor bag then .node bag (child :: children)
        else .node bag (attachChildAtList anchor child children)

  private def attachChildAtList {numV : Nat} (anchor : Fin numV) (child : BagTree numV) :
      List (BagTree numV) → List (BagTree numV)
    | [] => []
    | c :: cs =>
        if c.hasVert anchor then attachChildAt anchor child c :: cs
        else c :: attachChildAtList anchor child cs
end

private theorem attachChildAt_maxBagCard_aux {numV : Nat} (anchor : Fin numV) (child : BagTree numV)
    (M : Nat) (hc : child.maxBagCard ≤ M) :
    ∀ (sz : Nat) (t : BagTree numV), t.treeSize ≤ sz → t.maxBagCard ≤ M →
      (attachChildAt anchor child t).maxBagCard ≤ M
  | 0, .node _ children, hsz, _ => by
      dsimp only [BagTree.treeSize] at hsz; omega
  | sz + 1, .node bag children, hsz, ht => by
      rw [BagTree.maxBagCard_node] at ht
      have hbag := Nat.le_trans (Nat.le_max_left _ _) ht
      have hch : ∀ c ∈ children, c.maxBagCard ≤ M := fun c hmem =>
        Nat.le_trans (le_foldl_max_of_mem_local BagTree.maxBagCard children 0 hmem)
          (Nat.le_trans (Nat.le_max_right _ _) ht)
      have hch_sz : ∀ c ∈ children, c.treeSize ≤ sz := fun c hmem => by
        have hlt := BagTree.treeSize_lt_of_mem (bag := bag) hmem
        omega
      dsimp only [attachChildAt]
      split_ifs
      · rw [BagTree.maxBagCard_node]
        refine Nat.max_le.mpr ⟨hbag, foldl_max_le_local BagTree.maxBagCard M (child :: children) 0
          (Nat.zero_le M) ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hc
        · exact hch x hrest
      · rw [BagTree.maxBagCard_node]
        refine Nat.max_le.mpr ⟨hbag, foldl_max_le_local BagTree.maxBagCard M _ 0 (Nat.zero_le M) ?_⟩
        have hlist : ∀ cs : List (BagTree numV),
            (∀ c ∈ cs, c.treeSize ≤ sz) →
            (∀ c ∈ cs, c.maxBagCard ≤ M) →
            ∀ x ∈ attachChildAtList anchor child cs, x.maxBagCard ≤ M := by
          intro cs hcs_sz hcs x hx
          induction cs with
          | nil => cases hx
          | cons y ys ih =>
              dsimp only [attachChildAtList] at hx
              split_ifs at hx
              · rcases List.mem_cons.mp hx with rfl | hys
                · exact attachChildAt_maxBagCard_aux anchor child M hc sz y
                    (hcs_sz y List.mem_cons_self) (hcs y List.mem_cons_self)
                · exact hcs x (List.mem_cons_of_mem y hys)
              · rcases List.mem_cons.mp hx with rfl | hys
                · exact hcs x List.mem_cons_self
                · exact ih (fun z hz => hcs_sz z (List.mem_cons_of_mem y hz))
                    (fun z hz => hcs z (List.mem_cons_of_mem y hz)) hys
        exact hlist children hch_sz hch

private theorem attachChildAt_maxBagCard {numV : Nat} (anchor : Fin numV) (child : BagTree numV)
    (M : Nat) (hc : child.maxBagCard ≤ M) (t : BagTree numV) (ht : t.maxBagCard ≤ M) :
    (attachChildAt anchor child t).maxBagCard ≤ M :=
  attachChildAt_maxBagCard_aux anchor child M hc t.treeSize t (Nat.le_refl _) ht

private theorem attachChildAt_hasVert_aux {numV : Nat} (anchor : Fin numV) (child : BagTree numV) :
    ∀ (sz : Nat) (t : BagTree numV), t.treeSize ≤ sz → t.hasVert anchor = true →
      ∀ v : Fin numV,
        (attachChildAt anchor child t).hasVert v = (t.hasVert v || child.hasVert v)
  | 0, .node _ _, hsz, _, _ => by
      dsimp only [BagTree.treeSize] at hsz; omega
  | sz + 1, .node bag children, hsz, hanc, v => by
      have hch_sz : ∀ c ∈ children, c.treeSize ≤ sz := fun c hmem => by
        have hlt := BagTree.treeSize_lt_of_mem (bag := bag) hmem
        omega
      dsimp only [attachChildAt]
      split_ifs with hb
      · rw [BagTree.hasVert_node, BagTree.hasVert_node, List.any_cons]
        cases memBool v bag <;> cases child.hasVert v <;>
          cases children.any (BagTree.hasVert v) <;> rfl
      · have hanc_ch : children.any (BagTree.hasVert anchor) = true := by
          rw [BagTree.hasVert_node, Bool.or_eq_true] at hanc
          exact hanc.elim (fun h => False.elim (hb h)) id
        have hlist : ∀ cs : List (BagTree numV),
            (∀ c ∈ cs, c.treeSize ≤ sz) →
            cs.any (BagTree.hasVert anchor) = true →
            (attachChildAtList anchor child cs).any (BagTree.hasVert v) =
              (cs.any (BagTree.hasVert v) || child.hasVert v) := by
          intro cs hcs_sz hcs
          induction cs with
          | nil => simp at hcs
          | cons y ys ih =>
              dsimp only [attachChildAtList]
              split_ifs with hy
              · rw [List.any_cons, List.any_cons,
                  attachChildAt_hasVert_aux anchor child sz y (hcs_sz y List.mem_cons_self) hy v]
                cases y.hasVert v <;> cases child.hasVert v <;>
                  cases ys.any (BagTree.hasVert v) <;> rfl
              · have hys : ys.any (BagTree.hasVert anchor) = true := by
                  rw [List.any_cons, Bool.or_eq_true] at hcs
                  exact hcs.elim (fun h => False.elim (hy h)) id
                rw [List.any_cons, List.any_cons,
                  ih (fun z hz => hcs_sz z (List.mem_cons_of_mem y hz)) hys]
                cases y.hasVert v <;> cases child.hasVert v <;>
                  cases ys.any (BagTree.hasVert v) <;> rfl
        rw [BagTree.hasVert_node, BagTree.hasVert_node, hlist children hch_sz hanc_ch, Bool.or_assoc]

private theorem attachChildAt_hasVert {numV : Nat} (anchor : Fin numV) (child : BagTree numV)
    (t : BagTree numV) (hanc : t.hasVert anchor = true) (v : Fin numV) :
    (attachChildAt anchor child t).hasVert v = (t.hasVert v || child.hasVert v) :=
  attachChildAt_hasVert_aux anchor child t.treeSize t (Nat.le_refl _) hanc v

private theorem attachChildAt_covers_aux (H : FiniteHypergraph) (anchor : Fin H.numV)
    (child : BagTree H.numV) (e : Fin H.numE) :
    ∀ (sz : Nat) (t : BagTree H.numV), t.treeSize ≤ sz →
      t.hasVert anchor = true →
      (t.coversHyperedge H e = true ∨ child.coversHyperedge H e = true) →
      (attachChildAt anchor child t).coversHyperedge H e = true
  | 0, .node _ _, hsz, _, _ => by
      dsimp only [BagTree.treeSize] at hsz; omega
  | sz + 1, .node bag children, hsz, hanc, hor => by
      have hch_sz : ∀ c ∈ children, c.treeSize ≤ sz := fun c hmem => by
        have hlt := BagTree.treeSize_lt_of_mem (bag := bag) hmem
        omega
      dsimp only [attachChildAt]
      split_ifs with hb
      · rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.any_cons, Bool.or_eq_true]
        rcases hor with ht | hc
        · rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at ht
          exact ht.elim Or.inl (fun h => Or.inr (Or.inr h))
        · exact Or.inr (Or.inl hc)
      · have hanc_ch : children.any (BagTree.hasVert anchor) = true := by
          rw [BagTree.hasVert_node, Bool.or_eq_true] at hanc
          exact hanc.elim (fun h => False.elim (hb h)) id
        rw [BagTree.coversHyperedge_node, Bool.or_eq_true]
        have hlist_left : ∀ cs : List (BagTree H.numV),
            (∀ c ∈ cs, c.treeSize ≤ sz) →
            cs.any (BagTree.coversHyperedge H e) = true →
            (attachChildAtList anchor child cs).any (BagTree.coversHyperedge H e) = true := by
          intro cs hcs_sz hcs
          induction cs with
          | nil => simp at hcs
          | cons y ys ih =>
              dsimp only [attachChildAtList]
              split_ifs with hy
              · rw [List.any_cons, Bool.or_eq_true] at hcs ⊢
                exact hcs.elim (fun hyc => Or.inl
                    (attachChildAt_covers_aux H anchor child e sz y
                      (hcs_sz y List.mem_cons_self) hy (Or.inl hyc)))
                  Or.inr
              · rw [List.any_cons, Bool.or_eq_true] at hcs ⊢
                exact hcs.elim Or.inl
                  (fun hys => Or.inr (ih (fun z hz => hcs_sz z (List.mem_cons_of_mem y hz)) hys))
        have hlist_right : ∀ cs : List (BagTree H.numV),
            (∀ c ∈ cs, c.treeSize ≤ sz) →
            cs.any (BagTree.hasVert anchor) = true →
            child.coversHyperedge H e = true →
            (attachChildAtList anchor child cs).any (BagTree.coversHyperedge H e) = true := by
          intro cs hcs_sz hcs hc
          induction cs with
          | nil => simp at hcs
          | cons y ys ih =>
              dsimp only [attachChildAtList]
              split_ifs with hy
              · rw [List.any_cons, Bool.or_eq_true]
                exact Or.inl (attachChildAt_covers_aux H anchor child e sz y
                  (hcs_sz y List.mem_cons_self) hy (Or.inr hc))
              · have hys : ys.any (BagTree.hasVert anchor) = true := by
                  rw [List.any_cons, Bool.or_eq_true] at hcs
                  exact hcs.elim (fun h => False.elim (hy h)) id
                rw [List.any_cons, Bool.or_eq_true]
                exact Or.inr (ih (fun z hz => hcs_sz z (List.mem_cons_of_mem y hz)) hys)
        rcases hor with ht | hc
        · rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at ht
          exact ht.elim Or.inl (fun h => Or.inr (hlist_left children hch_sz h))
        · exact Or.inr (hlist_right children hch_sz hanc_ch hc)

private theorem attachChildAt_covers (H : FiniteHypergraph) (anchor : Fin H.numV)
    (child : BagTree H.numV) (e : Fin H.numE) (t : BagTree H.numV)
    (hanc : t.hasVert anchor = true)
    (hor : t.coversHyperedge H e = true ∨ child.coversHyperedge H e = true) :
    (attachChildAt anchor child t).coversHyperedge H e = true :=
  attachChildAt_covers_aux H anchor child e t.treeSize t (Nat.le_refl _) hanc hor

private theorem attachChildAt_root_bag {numV : Nat} (anchor : Fin numV) (child : BagTree numV)
    (t : BagTree numV) : (attachChildAt anchor child t).bag = t.bag := by
  cases t with
  | node bag children =>
      dsimp only [attachChildAt]
      split_ifs <;> rfl

private theorem attachChildAt_hasVert_list {numV : Nat} (anchor : Fin numV) (child : BagTree numV)
    (v : Fin numV) :
    ∀ (zs : List (BagTree numV)) (z : BagTree numV), z ∈ attachChildAtList anchor child zs →
      z.hasVert v = true → (∃ c ∈ zs, c.hasVert v = true) ∨ child.hasVert v = true
  | [], _, hz, _ => False.elim (List.not_mem_nil hz)
  | w :: ws, z, hz, hzv => by
      dsimp only [attachChildAtList] at hz
      split_ifs at hz with hw
      · rcases List.mem_cons.mp hz with rfl | hws
        · rw [attachChildAt_hasVert anchor child w hw v, Bool.or_eq_true] at hzv
          exact hzv.elim (fun h => Or.inl ⟨w, List.mem_cons_self, h⟩) Or.inr
        · exact Or.inl ⟨z, List.mem_cons_of_mem w hws, hzv⟩
      · rcases List.mem_cons.mp hz with heq | hws
        · exact Or.inl ⟨w, List.mem_cons_self, heq ▸ hzv⟩
        · exact (attachChildAt_hasVert_list anchor child v ws z hws hzv).elim
            (fun ⟨c, hc, hcv⟩ => Or.inl ⟨c, List.mem_cons_of_mem w hc, hcv⟩) Or.inr

private theorem attachChildAt_localRI_aux {numV : Nat} (anchor : Fin numV) (child : BagTree numV)
    (hc_ri : ∀ v : Fin numV, child.LocalRI v)
    (hc_anc : child.hasVert anchor = true → anchor ∈ child.bag) :
    ∀ (sz : Nat) (t : BagTree numV),
      t.treeSize ≤ sz →
      t.hasVert anchor = true →
      (∀ v : Fin numV, t.LocalRI v) →
      (∀ v : Fin numV, child.hasVert v = true → t.hasVert v = true → v = anchor) →
      ∀ v : Fin numV, (attachChildAt anchor child t).LocalRI v
  | 0, .node _ _, hsz, _, _, _, _ => by
      dsimp only [BagTree.treeSize] at hsz; omega
  | sz + 1, .node bag children, hsz, hanc, ht_ri, hdisj, v => by
      have hch_sz : ∀ c ∈ children, c.treeSize ≤ sz := fun c hmem => by
        have hlt := BagTree.treeSize_lt_of_mem (bag := bag) hmem
        omega
      dsimp only [attachChildAt]
      split_ifs with hb
      · rw [BagTree.localRI_node]
        have hroot_ri := (BagTree.localRI_node v bag children).mp (ht_ri v)
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hch
          · exact hc_ri v
          · exact hroot_ri.1 c hch
        · intro c hc hvb hvc
          rcases List.mem_cons.mp hc with rfl | hch
          · have htv : (BagTree.node bag children).hasVert v = true := by
              rw [BagTree.hasVert_node, Bool.or_eq_true]
              exact Or.inl (memBool_eq_true_iff.mpr hvb)
            have hveq : v = anchor := hdisj v hvc htv
            subst hveq
            exact hc_anc hvc
          · exact hroot_ri.2.1 c hch hvb hvc
        · intro i j hi hj hne h1 h2
          cases i with
          | zero =>
              cases j with
              | zero => exact False.elim (hne rfl)
              | succ j' =>
                  have hj' : j' < children.length := Nat.lt_of_succ_lt_succ hj
                  have htv : (BagTree.node bag children).hasVert v = true := by
                    rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
                    exact Or.inr ⟨children[j'], List.getElem_mem hj', h2⟩
                  have hveq := hdisj v h1 htv
                  exact hveq ▸ (memBool_eq_true_iff.mp hb)
          | succ i' =>
              cases j with
              | zero =>
                  have hi' : i' < children.length := Nat.lt_of_succ_lt_succ hi
                  have htv : (BagTree.node bag children).hasVert v = true := by
                    rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
                    exact Or.inr ⟨children[i'], List.getElem_mem hi', h1⟩
                  have hveq := hdisj v h2 htv
                  exact hveq ▸ (memBool_eq_true_iff.mp hb)
              | succ j' =>
                  exact hroot_ri.2.2 i' j' (Nat.lt_of_succ_lt_succ hi)
                    (Nat.lt_of_succ_lt_succ hj) (by omega) h1 h2
      · have hanc_n : anchor ∉ bag := memBool_eq_false_iff.mp (Bool.eq_false_iff.mpr hb)
        have hroot_ri := (BagTree.localRI_node v bag children).mp (ht_ri v)
        have hchildren_ri : ∀ c ∈ children, ∀ u : Fin numV, c.LocalRI u := fun c hc u =>
          ((BagTree.localRI_node u bag children).mp (ht_ri u)).1 c hc
        have hchildren_disj : ∀ c ∈ children, ∀ u : Fin numV,
            child.hasVert u = true → c.hasVert u = true → u = anchor := fun c hc u hcu hcc => by
          apply hdisj u hcu
          rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
          exact Or.inr ⟨c, hc, hcc⟩
        have hlist_spec : ∀ cs : List (BagTree numV),
            (∀ c ∈ cs, c.treeSize ≤ sz) →
            (∀ c ∈ cs, ∀ u : Fin numV, c.LocalRI u) →
            (∀ c ∈ cs, v ∈ bag → c.hasVert v = true → v ∈ c.bag) →
            (∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
              ∀ u : Fin numV, cs[i].hasVert u = true → cs[j].hasVert u = true → u ∈ bag) →
            (∀ c ∈ cs, ∀ u : Fin numV, child.hasVert u = true → c.hasVert u = true → u = anchor) →
            (∀ c ∈ cs, ∀ u : Fin numV, c.hasVert u = true →
              (BagTree.node bag children).hasVert u = true) →
            let cs' := attachChildAtList anchor child cs
            (∀ c ∈ cs', c.LocalRI v) ∧
            (∀ c ∈ cs', v ∈ bag → c.hasVert v = true → v ∈ c.bag) ∧
            (∀ (i j : Nat) (hi : i < cs'.length) (hj : j < cs'.length), i ≠ j →
              cs'[i].hasVert v = true → cs'[j].hasVert v = true → v ∈ bag) := by
          intro cs hcs_sz hcs_ri hcs_down hcs_join hcs_d hcs_in
          induction cs with
          | nil =>
              exact ⟨fun _ h => False.elim (List.not_mem_nil h),
                fun _ h => False.elim (List.not_mem_nil h),
                fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
          | cons y ys ih =>
              dsimp only [attachChildAtList]
              split_ifs with hy
              · refine ⟨?_, ?_, ?_⟩
                · intro c hc
                  rcases List.mem_cons.mp hc with rfl | hys
                  · exact attachChildAt_localRI_aux anchor child hc_ri hc_anc sz y
                      (hcs_sz y List.mem_cons_self) hy
                      (hcs_ri y List.mem_cons_self) (hcs_d y List.mem_cons_self) v
                  · exact hcs_ri c (List.mem_cons_of_mem y hys) v
                · intro c hc hvb hvc
                  rcases List.mem_cons.mp hc with rfl | hys
                  · rw [attachChildAt_root_bag]
                    rw [attachChildAt_hasVert anchor child y hy v, Bool.or_eq_true] at hvc
                    rcases hvc with hvy | hvc'
                    · exact hcs_down y List.mem_cons_self hvb hvy
                    · exfalso
                      have hveq : v = anchor := hdisj v hvc' (by
                        rw [BagTree.hasVert_node, Bool.or_eq_true]
                        exact Or.inl (memBool_eq_true_iff.mpr hvb))
                      exact hanc_n (hveq ▸ hvb)
                  · exact hcs_down c (List.mem_cons_of_mem y hys) hvb hvc
                · intro i j hi hj hne h1 h2
                  cases i with
                  | zero =>
                      cases j with
                      | zero => exact False.elim (hne rfl)
                      | succ j' =>
                          have hj' : j' < ys.length := Nat.lt_of_succ_lt_succ hj
                          rw [List.getElem_cons_zero] at h1
                          rw [List.getElem_cons_succ] at h2
                          rw [attachChildAt_hasVert anchor child y hy v, Bool.or_eq_true] at h1
                          rcases h1 with h1y | h1c
                          · exact hcs_join 0 (j' + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj')
                              (Nat.zero_ne_add_one j') v h1y h2
                          · have hveq : v = anchor := hdisj v h1c
                              (hcs_in ys[j'] (List.mem_cons_of_mem y (List.getElem_mem hj')) v h2)
                            have h2a : ys[j'].hasVert anchor = true := hveq ▸ h2
                            have han := hcs_join 0 (j' + 1) (Nat.zero_lt_succ _)
                              (Nat.succ_lt_succ hj') (Nat.zero_ne_add_one j') anchor hy h2a
                            exact False.elim (hanc_n han)
                  | succ i' =>
                      cases j with
                      | zero =>
                          have hi' : i' < ys.length := Nat.lt_of_succ_lt_succ hi
                          rw [List.getElem_cons_succ] at h1
                          rw [List.getElem_cons_zero] at h2
                          rw [attachChildAt_hasVert anchor child y hy v, Bool.or_eq_true] at h2
                          rcases h2 with h2y | h2c
                          · exact hcs_join (i' + 1) 0 (Nat.succ_lt_succ hi') (Nat.zero_lt_succ _)
                              (Nat.add_one_ne_zero i') v h1 h2y
                          · have hveq : v = anchor := hdisj v h2c
                              (hcs_in ys[i'] (List.mem_cons_of_mem y (List.getElem_mem hi')) v h1)
                            have h1a : ys[i'].hasVert anchor = true := hveq ▸ h1
                            have han := hcs_join (i' + 1) 0 (Nat.succ_lt_succ hi')
                              (Nat.zero_lt_succ _) (Nat.add_one_ne_zero i') anchor h1a hy
                            exact False.elim (hanc_n han)
                      | succ j' =>
                          exact hcs_join (i' + 1) (j' + 1) (Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hi))
                            (Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hj)) (by omega) v h1 h2
              · obtain ⟨ih1, ih2, ih3⟩ := ih
                  (fun c hc => hcs_sz c (List.mem_cons_of_mem y hc))
                  (fun c hc => hcs_ri c (List.mem_cons_of_mem y hc))
                  (fun c hc => hcs_down c (List.mem_cons_of_mem y hc))
                  (fun i j hi hj hne u h1 h2 =>
                    hcs_join (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
                      (by omega) u h1 h2)
                  (fun c hc => hcs_d c (List.mem_cons_of_mem y hc))
                  (fun c hc => hcs_in c (List.mem_cons_of_mem y hc))
                refine ⟨?_, ?_, ?_⟩
                · intro c hc
                  rcases List.mem_cons.mp hc with rfl | hys
                  · exact hcs_ri c List.mem_cons_self v
                  · exact ih1 c hys
                · intro c hc hvb hvc
                  rcases List.mem_cons.mp hc with rfl | hys
                  · exact hcs_down c List.mem_cons_self hvb hvc
                  · exact ih2 c hys hvb hvc
                · intro i j hi hj hne h1 h2
                  cases i with
                  | zero =>
                      cases j with
                      | zero => exact False.elim (hne rfl)
                      | succ j' =>
                          have hj' : j' < (attachChildAtList anchor child ys).length :=
                            Nat.lt_of_succ_lt_succ hj
                          rw [List.getElem_cons_zero] at h1
                          rw [List.getElem_cons_succ] at h2
                          have hmem_v : ∃ c ∈ ys, c.hasVert v = true := by
                            rcases attachChildAt_hasVert_list anchor child v ys _
                                (List.getElem_mem hj') h2 with ⟨c, hc, hcv⟩ | hcv
                            · exact ⟨c, hc, hcv⟩
                            · have hveq : v = anchor := hdisj v hcv
                                (hcs_in y List.mem_cons_self v h1)
                              exact False.elim (hy (hveq ▸ h1))
                          obtain ⟨c, hc, hcv⟩ := hmem_v
                          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
                          exact hcs_join 0 (m + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hm)
                            (Nat.zero_ne_add_one m) v h1 hcv
                  | succ i' =>
                      cases j with
                      | zero =>
                          have hi' : i' < (attachChildAtList anchor child ys).length :=
                            Nat.lt_of_succ_lt_succ hi
                          rw [List.getElem_cons_succ] at h1
                          rw [List.getElem_cons_zero] at h2
                          have hmem_v : ∃ c ∈ ys, c.hasVert v = true := by
                            rcases attachChildAt_hasVert_list anchor child v ys _
                                (List.getElem_mem hi') h1 with ⟨c, hc, hcv⟩ | hcv
                            · exact ⟨c, hc, hcv⟩
                            · have hveq : v = anchor := hdisj v hcv
                                (hcs_in y List.mem_cons_self v h2)
                              exact False.elim (hy (hveq ▸ h2))
                          obtain ⟨c, hc, hcv⟩ := hmem_v
                          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
                          exact hcs_join (m + 1) 0 (Nat.succ_lt_succ hm) (Nat.zero_lt_succ _)
                            (Nat.add_one_ne_zero m) v hcv h2
                      | succ j' =>
                          exact ih3 i' j' (Nat.lt_of_succ_lt_succ hi)
                            (Nat.lt_of_succ_lt_succ hj) (by omega) h1 h2
        rw [BagTree.localRI_node]
        exact hlist_spec children hch_sz hchildren_ri hroot_ri.2.1
          (fun i j hi hj hne u =>
            ((BagTree.localRI_node u bag children).mp (ht_ri u)).2.2 i j hi hj hne)
          hchildren_disj
          (fun c hc u hcu => by
            rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
            exact Or.inr ⟨c, hc, hcu⟩)

private theorem attachChildAt_localRI {numV : Nat} (anchor : Fin numV) (child : BagTree numV)
    (hc_ri : ∀ v : Fin numV, child.LocalRI v)
    (hc_anc : child.hasVert anchor = true → anchor ∈ child.bag)
    (t : BagTree numV) (hanc : t.hasVert anchor = true) (ht_ri : ∀ v : Fin numV, t.LocalRI v)
    (hdisj : ∀ v : Fin numV, child.hasVert v = true → t.hasVert v = true → v = anchor) :
    ∀ v : Fin numV, (attachChildAt anchor child t).LocalRI v :=
  attachChildAt_localRI_aux anchor child hc_ri hc_anc t.treeSize t (Nat.le_refl _) hanc ht_ri hdisj

private theorem length_filter_ne_of_mem {α : Type} [DecidableEq α] (v : α) :
    ∀ (xs : List α), xs.Nodup → v ∈ xs →
      (xs.filter fun x => decide (x ≠ v)).length = xs.length - 1
  | [], _, hv => False.elim (List.not_mem_nil hv)
  | x :: xs, hnd, hv => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons]
      by_cases hxv : x = v
      · subst hxv
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hkeep : ∀ y ∈ xs, decide (y ≠ x) = true := fun y hy =>
          decide_eq_true fun h => hx_nin (h ▸ hy)
        rw [List.filter_eq_self.mpr hkeep, List.length_cons, Nat.add_sub_cancel]
      · simp only [ne_eq, decide_eq_true hxv, ↓reduceIte, List.length_cons]
        have hvs : v ∈ xs := (List.mem_cons.mp hv).elim (fun h => absurd h.symm hxv) id
        have hpos := List.length_pos_of_mem hvs
        rw [length_filter_ne_of_mem v xs hxs_nd hvs]
        omega

private theorem coversHyperedge_tseitin_node (G : TseitinGraph) (e : Fin G.numE)
    (bag : List (Fin G.numV)) (children : List (BagTree G.numV)) :
    (BagTree.node bag children).coversHyperedge (tseitinToHypergraph G) e =
      (((tseitinToHypergraph G).incVerts e).all (fun v => memBool v bag) ||
        children.any (BagTree.coversHyperedge (tseitinToHypergraph G) e)) :=
  BagTree.coversHyperedge_node (tseitinToHypergraph G) e bag children

private theorem coversHyperedge_cons_child {H : FiniteHypergraph} (e : Fin H.numE)
    (bag : List (Fin H.numV)) (c : BagTree H.numV) (children : List (BagTree H.numV))
    (hc : (BagTree.node bag children).coversHyperedge H e = true) :
    (BagTree.node bag (c :: children)).coversHyperedge H e = true := by
  rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hc ⊢
  exact hc.elim Or.inl (fun h => Or.inr (by rw [List.any_cons, h, Bool.or_true]))

private theorem forest_peel_exists (G : TseitinGraph) (hacyc : IsAcyclicGraph G) :
    ∀ (n : Nat) (S : List (Fin G.numV)), S.Nodup → S.length = n →
      ∃ t : BagTree G.numV,
        t.maxBagCard ≤ 2 ∧
        (∀ v : Fin G.numV, t.hasVert v = true ↔ v ∈ S) ∧
        (∀ e : Fin G.numE, (G.endpoints e).1 ∈ S → (G.endpoints e).2 ∈ S →
          t.coversHyperedge (tseitinToHypergraph G) e = true) ∧
        (∀ v : Fin G.numV, t.LocalRI v)
  | 0, S, _, hlen => by
      have hnil : S = [] := List.length_eq_zero_iff.mp hlen
      subst hnil
      refine ⟨.node [] [], ?_, ?_, ?_, ?_⟩
      · rw [BagTree.maxBagCard_node]
        simp only [bagCard, dedupLits, List.length_nil, List.foldl_nil, Nat.max_zero]
        exact Nat.zero_le 2
      · intro v; rw [BagTree.hasVert_node]; simp [memBool_eq_true_iff]
      · intro e h1; cases h1
      · intro v; rw [BagTree.localRI_node]
        exact ⟨(fun _ h => False.elim (List.not_mem_nil h)),
          (fun _ h => False.elim (List.not_mem_nil h)),
          (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
  | k + 1, S, hS_nd, hlen => by
      have hne : S ≠ [] := by intro h; rw [h] at hlen; cases hlen
      obtain ⟨v, hvS, hv_deg⟩ := acyclic_has_leaf_in_subset G hacyc S hS_nd hne
      let S' := S.filter fun x => decide (x ≠ v)
      have hS'_nd : S'.Nodup := hS_nd.filter _
      have hS'_iff : ∀ x : Fin G.numV, x ∈ S' ↔ x ∈ S ∧ x ≠ v := fun x => by
        dsimp only [S']
        rw [List.mem_filter, decide_eq_true_eq]
      have hS'_len : S'.length = k := by
        rw [length_filter_ne_of_mem v S hS_nd hvS, hlen, Nat.add_sub_cancel]
      obtain ⟨t', ht'_max, ht'_has, ht'_cov, ht'_ri⟩ :=
        forest_peel_exists G hacyc k S' hS'_nd hS'_len
      have hv_not : t'.hasVert v = false :=
        Bool.eq_false_iff.mpr fun h => ((hS'_iff v).mp ((ht'_has v).mp h)).2 rfl
      cases hind : inducedIncEdges G S v with
      | nil =>
          cases t' with
          | node bag children =>
              let res : BagTree G.numV := .node bag (.node [v] [] :: children)
              have hres_has : ∀ u : Fin G.numV, res.hasVert u = true ↔ u ∈ S := fun u => by
                dsimp only [res]
                rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_cons, Bool.or_eq_true]
                have horig : (BagTree.node bag children).hasVert u = true ↔ u ∈ S' := ht'_has u
                rw [BagTree.hasVert_node, Bool.or_eq_true] at horig
                constructor
                · rintro (hb | hc | hch)
                  · exact (hS'_iff u).mp (horig.mp (Or.inl hb)) |>.1
                  · rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                      memBool_eq_true_iff, List.mem_singleton] at hc
                    exact hc ▸ hvS
                  · exact (hS'_iff u).mp (horig.mp (Or.inr hch)) |>.1
                · intro huS
                  by_cases huv : u = v
                  · subst huv; right; left
                    rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                      memBool_eq_true_iff, List.mem_singleton]
                  · rcases horig.mpr ((hS'_iff u).mpr ⟨huS, huv⟩) with hb | hch
                    · exact Or.inl hb
                    · exact Or.inr (Or.inr hch)
              refine ⟨res, ?_, hres_has, ?_, ?_⟩
              · rw [BagTree.maxBagCard_node] at ht'_max ⊢
                have hbag := Nat.le_trans (Nat.le_max_left _ _) ht'_max
                refine Nat.max_le.mpr ⟨hbag, foldl_max_le_local BagTree.maxBagCard 2 _ 0
                  (Nat.zero_le 2) fun c hc => ?_⟩
                rcases List.mem_cons.mp hc with rfl | hch
                · rw [BagTree.maxBagCard_node]
                  simp only [bagCard, List.foldl_nil, Nat.max_zero]
                  exact Nat.le_trans (length_dedupLits_le [v]) (by simp)
                · exact Nat.le_trans (le_foldl_max_of_mem_local BagTree.maxBagCard children 0 hch)
                    (Nat.le_trans (Nat.le_max_right _ _) ht'_max)
              · intro e he1 he2
                let e' : Fin (tseitinToHypergraph G).numE := e
                have he1' : (G.endpoints e).1 ∈ S' := (hS'_iff _).mpr ⟨he1, fun h1 => by
                  have hmem : e ∈ inducedIncEdges G S v := List.mem_filter.mpr
                    ⟨(incEdges_mem_iff G v e).mpr (Or.inl h1),
                      decide_eq_true ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true he1, decide_eq_true he2⟩)⟩
                  rw [hind] at hmem; cases hmem⟩
                have he2' : (G.endpoints e).2 ∈ S' := (hS'_iff _).mpr ⟨he2, fun h2 => by
                  have hmem : e ∈ inducedIncEdges G S v := List.mem_filter.mpr
                    ⟨(incEdges_mem_iff G v e).mpr (Or.inr h2),
                      decide_eq_true ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true he1, decide_eq_true he2⟩)⟩
                  rw [hind] at hmem; cases hmem⟩
                have hc : (BagTree.node bag children).coversHyperedge (tseitinToHypergraph G) e' = true :=
                  ht'_cov e he1' he2'
                exact coversHyperedge_cons_child (H := tseitinToHypergraph G) e' bag (.node [v] [])
                  children hc
              · intro u
                dsimp only [res]
                rw [BagTree.localRI_node]
                have hroot := (BagTree.localRI_node u bag children).mp (ht'_ri u)
                refine ⟨?_, ?_, ?_⟩
                · intro c hc
                  rcases List.mem_cons.mp hc with rfl | hch
                  · rw [BagTree.localRI_node]
                    exact ⟨(fun _ h => False.elim (List.not_mem_nil h)),
                      (fun _ h => False.elim (List.not_mem_nil h)),
                      (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
                  · exact hroot.1 c hch
                · intro c hc hub huc
                  rcases List.mem_cons.mp hc with rfl | hch
                  · rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                      memBool_eq_true_iff, List.mem_singleton] at huc
                    subst huc
                    have htv : (BagTree.node bag children).hasVert u = true := by
                      rw [BagTree.hasVert_node, Bool.or_eq_true]
                      exact Or.inl (memBool_eq_true_iff.mpr hub)
                    rw [ht'_has u] at htv
                    exact False.elim (((hS'_iff u).mp htv).2 rfl)
                  · exact hroot.2.1 c hch hub huc
                · intro i j hi hj hne h1 h2
                  cases i with
                  | zero =>
                      cases j with
                      | zero => exact False.elim (hne rfl)
                      | succ j' =>
                          have hj' : j' < children.length := Nat.lt_of_succ_lt_succ hj
                          rw [List.getElem_cons_zero] at h1
                          rw [List.getElem_cons_succ] at h2
                          rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                            memBool_eq_true_iff, List.mem_singleton] at h1
                          subst h1
                          have htv : (BagTree.node bag children).hasVert u = true := by
                            rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
                            exact Or.inr ⟨children[j'], List.getElem_mem hj', h2⟩
                          rw [ht'_has u] at htv
                          exact False.elim (((hS'_iff u).mp htv).2 rfl)
                  | succ i' =>
                      cases j with
                      | zero =>
                          have hi' : i' < children.length := Nat.lt_of_succ_lt_succ hi
                          rw [List.getElem_cons_succ] at h1
                          rw [List.getElem_cons_zero] at h2
                          rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                            memBool_eq_true_iff, List.mem_singleton] at h2
                          subst h2
                          have htv : (BagTree.node bag children).hasVert u = true := by
                            rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
                            exact Or.inr ⟨children[i'], List.getElem_mem hi', h1⟩
                          rw [ht'_has u] at htv
                          exact False.elim (((hS'_iff u).mp htv).2 rfl)
                      | succ j' =>
                          exact hroot.2.2 i' j' (Nat.lt_of_succ_lt_succ hi)
                            (Nat.lt_of_succ_lt_succ hj) (by omega) h1 h2
      | cons e0 rest =>
          have hrest_nil : rest = [] := by
            rw [hind, List.length_cons] at hv_deg
            exact List.length_eq_zero_iff.mp (by omega)
          subst hrest_nil
          have he0_mem : e0 ∈ inducedIncEdges G S v := by rw [hind]; exact List.mem_cons_self
          obtain ⟨he0_inc, he0_both⟩ := List.mem_filter.mp he0_mem
          have hb12 := (Bool.and_eq_true _ _).mp (of_decide_eq_true he0_both)
          have he0_ep := (incEdges_mem_iff G v e0).mp he0_inc
          let w : Fin G.numV :=
            if (G.endpoints e0).1 = v then (G.endpoints e0).2 else (G.endpoints e0).1
          have hwS : w ∈ S := by
            dsimp only [w]
            split_ifs
            · exact of_decide_eq_true hb12.2
            · exact of_decide_eq_true hb12.1
          have hw_ne_v : w ≠ v := by
            dsimp only [w]
            have hnsl := G.no_self_loop e0
            split_ifs with h1
            · intro h2; exact hnsl (h1.trans h2.symm)
            · exact h1
          have hwS' : w ∈ S' := (hS'_iff w).mpr ⟨hwS, hw_ne_v⟩
          have hw_t' : t'.hasVert w = true := (ht'_has w).mpr hwS'
          let child : BagTree G.numV := .node [v, w] []
          have hc_max : child.maxBagCard ≤ 2 := by
            dsimp only [child]
            rw [BagTree.maxBagCard_node]
            simp only [bagCard, List.foldl_nil, Nat.max_zero]
            exact Nat.le_trans (length_dedupLits_le [v, w]) (by simp)
          have hc_ri : ∀ u : Fin G.numV, child.LocalRI u := fun u => by
            dsimp only [child]
            rw [BagTree.localRI_node]
            exact ⟨(fun _ h => False.elim (List.not_mem_nil h)),
              (fun _ h => False.elim (List.not_mem_nil h)),
              (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
          have hc_has : ∀ u : Fin G.numV, child.hasVert u = true ↔ u = v ∨ u = w := fun u => by
            dsimp only [child]
            rw [BagTree.hasVert_node, List.any_nil, Bool.or_false, memBool_eq_true_iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
          have hc_anc : child.hasVert w = true → w ∈ child.bag := fun _ => by
            dsimp only [child, BagTree.bag]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          have hc_disj : ∀ u : Fin G.numV, child.hasVert u = true → t'.hasVert u = true → u = w :=
            fun u hcu htu => by
              rcases (hc_has u).mp hcu with rfl | rfl
              · rw [hv_not] at htu; cases htu
              · rfl
          have hc_cov_e0 : child.coversHyperedge (tseitinToHypergraph G) e0 = true := by
            dsimp only [child]
            rw [coversHyperedge_tseitin_node, Bool.or_eq_true, List.all_eq_true]
            left
            intro u hu
            let u' : Fin G.numV := u
            have hu0 : u' ∈ canonSubset G.numV
                (fun v => decide ((G.endpoints e0).1 = v) || decide ((G.endpoints e0).2 = v)) := hu
            dsimp only [canonSubset] at hu0
            rw [mem_canonSubset_local, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hu0
            have hu' : (G.endpoints e0).1 = u' ∨ (G.endpoints e0).2 = u' := hu0
            have huvw : u' = v ∨ u' = w := by
              dsimp only [w]
              split_ifs with h1
              · rcases hu' with ha | hb
                · exact Or.inl (ha.symm.trans h1)
                · exact Or.inr hb.symm
              · rcases hu' with ha | hb
                · exact Or.inr ha.symm
                · exact Or.inl (hb.symm.trans (he0_ep.elim (fun h => absurd h h1) id))
            exact memBool_eq_true_iff.mpr (huvw.elim (fun h => h ▸ List.mem_cons_self)
              (fun h => List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)))
          let res := attachChildAt w child t'
          refine ⟨res, attachChildAt_maxBagCard w child 2 hc_max t' ht'_max, ?_, ?_, ?_⟩
          · intro u
            rw [attachChildAt_hasVert w child t' hw_t' u, Bool.or_eq_true, ht'_has u, hc_has u]
            exact ⟨fun h => h.elim (fun hs => ((hS'_iff u).mp hs).1)
                (fun hvw => hvw.elim (· ▸ hvS) (· ▸ hwS)),
              fun huS => by
                by_cases huv : u = v
                · exact Or.inr (Or.inl huv)
                · exact Or.inl ((hS'_iff u).mpr ⟨huS, huv⟩)⟩
          · intro e he1 he2
            by_cases he1v : (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v
            · have he_ind : e ∈ inducedIncEdges G S v := List.mem_filter.mpr
                ⟨(incEdges_mem_iff G v e).mpr he1v,
                  decide_eq_true ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true he1, decide_eq_true he2⟩)⟩
              rw [hind] at he_ind
              obtain rfl := List.mem_singleton.mp he_ind
              exact attachChildAt_covers (tseitinToHypergraph G) w child e t' hw_t' (Or.inr hc_cov_e0)
            · have he1' : (G.endpoints e).1 ∈ S' := (hS'_iff _).mpr ⟨he1, fun h => he1v (Or.inl h)⟩
              have he2' : (G.endpoints e).2 ∈ S' := (hS'_iff _).mpr ⟨he2, fun h => he1v (Or.inr h)⟩
              exact attachChildAt_covers (tseitinToHypergraph G) w child e t' hw_t'
                (Or.inl (ht'_cov e he1' he2'))
          · exact attachChildAt_localRI w child hc_ri hc_anc t' hw_t' ht'_ri hc_disj

/-- **Forest / acyclic graph tree-width (`tw ≤ 1`):**
Every acyclic `TseitinGraph G` admits a tree decomposition of width at most `1`. -/
theorem forest_tw_le_one {G : TseitinGraph} (hacyc : IsAcyclicGraph G) :
    HasTreeWidth (tseitinToHypergraph G) 1 := by
  obtain ⟨t, ht_max, ht_has, ht_cov, ht_ri⟩ :=
    forest_peel_exists G hacyc G.numV (List.finRange G.numV)
      (List.nodup_finRange G.numV) (List.length_finRange)
  let t' : BagTree (tseitinToHypergraph G).numV := t
  have hmax : t'.maxBagCard ≤ 2 := ht_max
  refine ⟨{
    root := t'
    vert_covered := fun v => (ht_has v).mpr (List.mem_finRange v)
    edge_covered := fun e => ht_cov e (List.mem_finRange _) (List.mem_finRange _)
    running_intersection := ht_ri
  }, ?_⟩
  dsimp only [TreeDecomp.width]
  omega

/-- **Forest / acyclic graph branch-width (`bw ≤ 2`):**
Every acyclic `TseitinGraph G` admits a branch decomposition of width at most `2`. -/
theorem forest_bw_le_two {G : TseitinGraph} (hacyc : IsAcyclicGraph G) :
    HasBranchWidth (tseitinToHypergraph G) 2 :=
  bw_le_tw_plus_one (forest_tw_le_one hacyc)

/-! ## Section 3: Seymour–Thomas Brambles & Hitting-Set Treewidth Lower Bound -/

/-- Walk inside a vertex subset `S` of a `FiniteHypergraph` `H`, stepping along incident
hyperedges whose consecutive endpoints stay in `S`. -/
inductive HyperWalk (H : FiniteHypergraph) (S : List (Fin H.numV)) : Fin H.numV → Fin H.numV → Prop
  | refl (v : Fin H.numV) : v ∈ S → HyperWalk H S v v
  | step (u w v : Fin H.numV) (e : Fin H.numE) :
      u ∈ S → w ∈ S → H.inc e u = true → H.inc e w = true →
      HyperWalk H S w v → HyperWalk H S u v

/-- A vertex list `S` in `H` is connected when it is non-empty and all pairs in `S` are linked
by a `HyperWalk H S`. -/
def HyperConnected (H : FiniteHypergraph) (S : List (Fin H.numV)) : Prop :=
  S ≠ [] ∧ ∀ u ∈ S, ∀ v ∈ S, HyperWalk H S u v

/-- Two vertex sets `S₁` and `S₂` touch in `H` if they intersect or some hyperedge `e` of `H`
meets both `S₁` and `S₂`. -/
def HyperTouches (H : FiniteHypergraph) (S₁ S₂ : List (Fin H.numV)) : Prop :=
  (∃ v : Fin H.numV, v ∈ S₁ ∧ v ∈ S₂) ∨
  (∃ (e : Fin H.numE) (u w : Fin H.numV),
    u ∈ S₁ ∧ w ∈ S₂ ∧ H.inc e u = true ∧ H.inc e w = true)

/-- A bramble in `H`: a collection of pairwise-touching connected vertex sets (Seymour–Thomas
characterization of treewidth). -/
structure Bramble (H : FiniteHypergraph) where
  -- Member vertex sets of the bramble.
  sets : List (List (Fin H.numV))
  -- Every member set is non-empty and hypergraph-connected.
  connected : ∀ S ∈ sets, HyperConnected H S
  -- Every pair of member sets touches in `H`.
  touches : ∀ S₁ ∈ sets, ∀ S₂ ∈ sets, HyperTouches H S₁ S₂

/-- A vertex set `X` hits bramble `B` if `X` intersects every member set `S ∈ B.sets`. -/
def Bramble.Hits {H : FiniteHypergraph} (B : Bramble H) (X : List (Fin H.numV)) : Prop :=
  ∀ S ∈ B.sets, ∃ v : Fin H.numV, v ∈ S ∧ v ∈ X

/-- Bramble `B` has order at least `k` if every hitting set `X` has deduplicated cardinality
`bagCard X ≥ k`. -/
def Bramble.HasOrderAtLeast {H : FiniteHypergraph} (B : Bramble H) (k : Nat) : Prop :=
  ∀ X : List (Fin H.numV), B.Hits X → k ≤ bagCard X

/-- Predicate asserting that `bag` appears as a node bag somewhere inside `t`. -/
inductive BagTree.IsBagOf {numV : Nat} (bag : List (Fin numV)) : BagTree numV → Prop
  | here (children : List (BagTree numV)) : BagTree.IsBagOf bag (.node bag children)
  | child (rootBag : List (Fin numV)) (c : BagTree numV) (children : List (BagTree numV)) :
      c ∈ children → BagTree.IsBagOf bag c → BagTree.IsBagOf bag (.node rootBag children)

/-- Any bag inside `t` has deduplicated cardinality bounded by `t.maxBagCard`. -/
theorem BagTree.isBagOf_card_le {numV : Nat} {bag : List (Fin numV)} {t : BagTree numV}
    (hb : BagTree.IsBagOf bag t) :
    bagCard bag ≤ t.maxBagCard := by
  induction hb with
  | here children =>
      rw [BagTree.maxBagCard_node]
      exact Nat.le_max_left _ _
  | child rootBag c children hc _ ih =>
      rw [BagTree.maxBagCard_node]
      exact Nat.le_trans ih (Nat.le_trans (le_foldl_max_of_mem_local BagTree.maxBagCard children 0 hc)
        (Nat.le_max_right _ _))

private theorem bramble_walk_preserve_child (H : FiniteHypergraph) (S : List (Fin H.numV))
    (c : BagTree H.numV) (outside' : Fin H.numV → Bool)
    (hc_edge : ∀ e : Fin H.numE,
      (∃ v : Fin H.numV, H.inc e v = true ∧ c.hasVert v = true ∧ outside' v = false) →
      c.coversHyperedge H e = true)
    (hstep_out : ∀ b ∈ S, c.hasVert b = true → outside' b = false)
    {a u : Fin H.numV} (hw : HyperWalk H S a u)
    (hca : c.hasVert a = true) (houta : outside' a = false) :
    c.hasVert u = true ∧ outside' u = false := by
  induction hw with
  | refl _ _ => exact ⟨hca, houta⟩
  | step x y z e _ hy hx hy_inc rest ih =>
      have hcov : c.coversHyperedge H e = true := hc_edge e ⟨x, hx, hca, houta⟩
      have hcy : c.hasVert y = true := BagTree.hasVert_of_coversHyperedge H e c hcov y hy_inc
      have houty : outside' y = false := hstep_out y hy hcy
      exact ih hcy houty

private theorem brambleDescend (H : FiniteHypergraph) (B : Bramble H)
    (sz : Nat) (t : BagTree H.numV) (outside : Fin H.numV → Bool)
    (hsz : t.treeSize ≤ sz)
    (ht_ri : ∀ v : Fin H.numV, t.LocalRI v)
    (ht_sep : ∀ v : Fin H.numV, t.hasVert v = true → outside v = true → v ∈ t.bag)
    (ht_edge : ∀ e : Fin H.numE,
      (∃ v : Fin H.numV, H.inc e v = true ∧ t.hasVert v = true ∧ outside v = false) →
      t.coversHyperedge H e = true)
    (ht_bram : ∀ S ∈ B.sets,
      (∀ v ∈ S, t.hasVert v = true ∧ outside v = false) ∨
      (∃ v ∈ S, outside v = true ∧ v ∈ t.bag)) :
    ∃ bag : List (Fin H.numV), BagTree.IsBagOf bag t ∧ B.Hits bag := by
  cases t with
  | node bag children =>
      by_cases hhit : B.Hits bag
      · exact ⟨bag, BagTree.IsBagOf.here children, hhit⟩
      · have hnot : ∃ S₀ ∈ B.sets, ∀ v ∈ S₀, v ∉ bag := by
          by_contra hno
          apply hhit
          intro S hS
          by_contra hnone
          exact hno ⟨S, hS, fun v hv hvb => hnone ⟨v, hv, hvb⟩⟩
        obtain ⟨S₀, hS₀_mem, hS₀_not_bag⟩ := hnot
        have hS₀_in : ∀ v ∈ S₀, (BagTree.node bag children).hasVert v = true ∧ outside v = false :=
          (ht_bram S₀ hS₀_mem).elim id
            (fun ⟨v, hv, _, hvb⟩ => False.elim (hS₀_not_bag v hv hvb))
        obtain ⟨hS₀_ne, hS₀_conn⟩ := B.connected S₀ hS₀_mem
        obtain ⟨v₀, hv₀⟩ : ∃ v, v ∈ S₀ := by
          cases S₀ with
          | nil => exact False.elim (hS₀_ne rfl)
          | cons x _ => exact ⟨x, List.mem_cons_self⟩
        have hv₀_has : (BagTree.node bag children).hasVert v₀ = true := (hS₀_in v₀ hv₀).1
        have hv₀_nbag : v₀ ∉ bag := hS₀_not_bag v₀ hv₀
        rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_eq_true_iff, List.any_eq_true] at hv₀_has
        obtain ⟨c₀, hc₀_mem, hc₀_v₀⟩ :=
          hv₀_has.elim (fun h => False.elim (hv₀_nbag h)) id
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₀_mem
        let c := children[i]
        let outside' : Fin H.numV → Bool := fun v =>
          outside v || memBool v bag ||
            ((List.finRange children.length).any fun j =>
              decide (j.val ≠ i) && (children[j.val]).hasVert v)
        have hc_lt : c.treeSize < (BagTree.node bag children).treeSize :=
          BagTree.treeSize_lt_of_mem (List.getElem_mem hi)
        have hsz_pos : 0 < sz := by omega
        have hc_ri : ∀ v : Fin H.numV, c.LocalRI v := fun v =>
          ((BagTree.localRI_node v bag children).mp (ht_ri v)).1 c (List.getElem_mem hi)
        have h_in_bag_of_out : ∀ v : Fin H.numV, c.hasVert v = true → outside' v = true → v ∈ bag := by
          intro v hcv hout'
          dsimp only [outside'] at hout'
          rw [Bool.or_eq_true, Bool.or_eq_true, memBool_eq_true_iff, List.any_eq_true] at hout'
          rcases hout' with (hout | hvbag) | ⟨j, _, hj⟩
          · have htv : (BagTree.node bag children).hasVert v = true := by
              rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
              exact Or.inr ⟨c, List.getElem_mem hi, hcv⟩
            exact ht_sep v htv hout
          · exact hvbag
          · rw [Bool.and_eq_true, decide_eq_true_eq] at hj
            exact ((BagTree.localRI_node v bag children).mp (ht_ri v)).2.2
              j.val i j.isLt hi hj.1 hj.2 hcv
        have hc_sep : ∀ v : Fin H.numV, c.hasVert v = true → outside' v = true → v ∈ c.bag := by
          intro v hcv hout'
          exact ((BagTree.localRI_node v bag children).mp (ht_ri v)).2.1
            c (List.getElem_mem hi) (h_in_bag_of_out v hcv hout') hcv
        have hout'_false_iff : ∀ v : Fin H.numV,
            outside' v = false →
            outside v = false ∧ v ∉ bag ∧
              ∀ (j : Nat) (hj : j < children.length), j ≠ i → (children[j]).hasVert v = false := by
          intro v hout'
          have h1 : outside v = false ∧ v ∉ bag := by
            refine ⟨Bool.eq_false_iff.mpr fun h => ?_, fun h => ?_⟩
            · have ht : outside' v = true := by dsimp only [outside']; simp [h]
              rw [hout'] at ht; cases ht
            · have ht : outside' v = true := by
                dsimp only [outside']
                simp [memBool_eq_true_iff.mpr h]
              rw [hout'] at ht; cases ht
          refine ⟨h1.1, h1.2, fun j hj hne => Bool.eq_false_iff.mpr fun hjv => ?_⟩
          have ht : outside' v = true := by
            dsimp only [outside']
            rw [Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true]
            exact Or.inr ⟨⟨j, hj⟩, List.mem_finRange _,
              (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hne, hjv⟩⟩
          rw [hout'] at ht; cases ht
        have hc_edge : ∀ e : Fin H.numE,
            (∃ v : Fin H.numV, H.inc e v = true ∧ c.hasVert v = true ∧ outside' v = false) →
            c.coversHyperedge H e = true := by
          intro e ⟨v, hev, hcv, hout'⟩
          obtain ⟨hout_v, hv_nbag, hv_no_sib⟩ := hout'_false_iff v hout'
          have htv : (BagTree.node bag children).hasVert v = true := by
            rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
            exact Or.inr ⟨c, List.getElem_mem hi, hcv⟩
          have hcov := ht_edge e ⟨v, hev, htv, hout_v⟩
          rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hcov
          rcases hcov with hbag_cov | hch_cov
          · rw [List.all_eq_true] at hbag_cov
            have hv_inc : v ∈ H.incVerts e := by
              dsimp only [FiniteHypergraph.incVerts]
              rw [mem_canonSubset]
              exact hev
            exact False.elim (hv_nbag (memBool_eq_true_iff.mp (hbag_cov v hv_inc)))
          · rw [List.any_eq_true] at hch_cov
            obtain ⟨cj, hcj_mem, hcj_cov⟩ := hch_cov
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcj_mem
            by_cases hji : j = i
            · subst hji; exact hcj_cov
            · have hvj := BagTree.hasVert_of_coversHyperedge H e children[j] hcj_cov v hev
              rw [hv_no_sib j hj hji] at hvj
              cases hvj
        have hS₀_out'_false : ∀ u ∈ S₀, c.hasVert u = true → outside' u = false := by
          intro u hu hcu
          exact Bool.eq_false_iff.mpr fun hout' =>
            hS₀_not_bag u hu (h_in_bag_of_out u hcu hout')
        have hv₀_out' : outside' v₀ = false := hS₀_out'_false v₀ hv₀ hc₀_v₀
        have hS₀_child : ∀ u ∈ S₀, c.hasVert u = true ∧ outside' u = false := fun u hu =>
          bramble_walk_preserve_child H S₀ c outside' hc_edge hS₀_out'_false
            (hS₀_conn v₀ hv₀ u hu) hc₀_v₀ hv₀_out'
        have hc_bram : ∀ S ∈ B.sets,
            (∀ v ∈ S, c.hasVert v = true ∧ outside' v = false) ∨
            (∃ v ∈ S, outside' v = true ∧ v ∈ c.bag) := by
          intro S hS
          by_cases hex : ∃ v ∈ S, outside' v = true ∧ v ∈ c.bag
          · exact Or.inr hex
          · have hhit_S : ∃ w ∈ S, c.hasVert w = true ∧ outside' w = false := by
              rcases B.touches S₀ hS₀_mem S hS with ⟨w, hw0, hwS⟩ | ⟨e, u, w, hu0, hwS, heu, hew⟩
              · exact ⟨w, hwS, hS₀_child w hw0⟩
              · have hcu := hS₀_child u hu0
                have hcov := hc_edge e ⟨u, heu, hcu.1, hcu.2⟩
                have hcw := BagTree.hasVert_of_coversHyperedge H e c hcov w hew
                have hout'w : outside' w = false := Bool.eq_false_iff.mpr fun hout =>
                  hex ⟨w, hwS, hout, hc_sep w hcw hout⟩
                exact ⟨w, hwS, hcw, hout'w⟩
            obtain ⟨w, hwS, hcw, hout'w⟩ := hhit_S
            have hconn := (B.connected S hS).2
            refine Or.inl fun u hu => ?_
            exact bramble_walk_preserve_child H S c outside' hc_edge
              (fun b hb hcb => Bool.eq_false_iff.mpr fun hout =>
                hex ⟨b, hb, hout, hc_sep b hcb hout⟩)
              (hconn w hwS u hu) hcw hout'w
        obtain ⟨res, hres_bag, hres_hit⟩ :=
          brambleDescend H B (sz - 1) c outside' (by omega) hc_ri hc_sep hc_edge hc_bram
        exact ⟨res, BagTree.IsBagOf.child bag c children (List.getElem_mem hi) hres_bag, hres_hit⟩
termination_by sz

/-- **Seymour–Thomas hitting lemma:** every valid tree decomposition of `H` contains at least
one bag that intersects every member set of any bramble `B` in `H`. -/
theorem bramble_bag_hits_all {H : FiniteHypergraph} (B : Bramble H) (td : TreeDecomp H) :
    ∃ bag : List (Fin H.numV), BagTree.IsBagOf bag td.root ∧ B.Hits bag :=
  brambleDescend H B td.root.treeSize td.root (fun _ => false) (Nat.le_refl _)
    td.running_intersection
    (fun _ _ h => by cases h)
    (fun e _ => td.edge_covered e)
    (fun S _ => Or.inl fun v _ => ⟨td.vert_covered v, rfl⟩)

/-- **Seymour–Thomas treewidth lower bound:** if `H` has a bramble of order at least `k` and
treewidth at most `w`, then `k ≤ w + 1`. -/
theorem bramble_hitting_le_tw_plus_one {H : FiniteHypergraph} {B : Bramble H} {k w : Nat}
    (hord : B.HasOrderAtLeast k) (htw : HasTreeWidth H w) :
    k ≤ w + 1 := by
  obtain ⟨td, htd⟩ := htw
  obtain ⟨bag, hbag, hhits⟩ := bramble_bag_hits_all B td
  have hk_bag : k ≤ bagCard bag := hord bag hhits
  have hbag_max : bagCard bag ≤ td.root.maxBagCard := BagTree.isBagOf_card_le hbag
  dsimp only [TreeDecomp.width] at htd
  omega

/-! ## Section 4: Canonical Graph Families & Exact Width Bounds -/

private theorem div_lt_of_lt_mul_right {a b c : Nat} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm b c))

private theorem div_mul_add_eq (a b m : Nat) (hb : b < m) : (a * m + b) / m = a := by
  rw [Nat.mul_comm a m, Nat.mul_add_div (by omega) a b, Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem mod_mul_add_eq (a b m : Nat) (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem graphHyperWalk_refl (V E : Nat) (endpoints : Fin E → Fin V × Fin V)
    (no_loop : ∀ e : Fin E, (endpoints e).1 ≠ (endpoints e).2)
    (S : List (Fin V)) (v : Fin V) (hv : v ∈ S) :
    HyperWalk (tseitinToHypergraph ⟨V, E, endpoints, no_loop⟩) S v v := by
  let H := tseitinToHypergraph ⟨V, E, endpoints, no_loop⟩
  let SH : List (Fin H.numV) := S
  let vH : Fin H.numV := v
  exact HyperWalk.refl (H := H) (S := SH) vH hv

private theorem graphHyperWalk_step (V E : Nat) (endpoints : Fin E → Fin V × Fin V)
    (no_loop : ∀ e : Fin E, (endpoints e).1 ≠ (endpoints e).2)
    (S : List (Fin V)) (u w v : Fin V) (e : Fin E) (hu : u ∈ S) (hw : w ∈ S)
    (h1 : (endpoints e).1 = u ∨ (endpoints e).2 = u)
    (h2 : (endpoints e).1 = w ∨ (endpoints e).2 = w)
    (hrest : HyperWalk (tseitinToHypergraph ⟨V, E, endpoints, no_loop⟩) S w v) :
    HyperWalk (tseitinToHypergraph ⟨V, E, endpoints, no_loop⟩) S u v := by
  let H := tseitinToHypergraph ⟨V, E, endpoints, no_loop⟩
  let SH : List (Fin H.numV) := S
  let uH : Fin H.numV := u
  let wH : Fin H.numV := w
  let vH : Fin H.numV := v
  let eH : Fin H.numE := e
  have h1' : H.inc eH uH = true := by
    dsimp only [H, tseitinToHypergraph]
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact h1
  have h2' : H.inc eH wH = true := by
    dsimp only [H, tseitinToHypergraph]
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact h2
  exact HyperWalk.step (H := H) (S := SH) uH wH vH eH hu hw h1' h2' hrest

private theorem hasTreeWidth_of_mkChain (V E : Nat)
    (endpoints : Fin E → Fin V × Fin V)
    (no_loop : ∀ e : Fin E, (endpoints e).1 ≠ (endpoints e).2)
    (w : Nat) (bags : List (List (Fin V)))
    (hmax : ∀ b ∈ bags, bagCard b ≤ w + 1)
    (hvert : ∀ v : Fin V, ∃ b ∈ bags, v ∈ b)
    (hedge : ∀ e : Fin E, ∃ b ∈ bags, (endpoints e).1 ∈ b ∧ (endpoints e).2 ∈ b)
    (hri : ∀ v : Fin V, ∃ lo hi : Nat,
      ∀ (j : Nat) (hj : j < bags.length), v ∈ bags[j] ↔ lo ≤ j ∧ j ≤ hi) :
    HasTreeWidth (tseitinToHypergraph ⟨V, E, endpoints, no_loop⟩) w := by
  let G : TseitinGraph := ⟨V, E, endpoints, no_loop⟩
  let root0 : BagTree V := mkChainBagTree bags
  have hmax0 : root0.maxBagCard ≤ w + 1 := mkChainBagTree_maxBagCard_le (w + 1) bags hmax
  have hvert0 : ∀ v : Fin V, root0.hasVert v = true := fun v =>
    (mkChainBagTree_hasVert_iff bags v).mpr (hvert v)
  have hri0 : ∀ v : Fin V, root0.LocalRI v := fun v => by
    obtain ⟨lo, hi, h⟩ := hri v
    exact mkChainBagTree_localRI_of_interval v bags lo hi h
  have hedge0 : ∀ e : Fin E,
      BagTree.coversHyperedge (tseitinToHypergraph G) e root0 = true := fun e => by
    let eH : Fin (tseitinToHypergraph G).numE := e
    let bagsH : List (List (Fin (tseitinToHypergraph G).numV)) := bags
    change BagTree.coversHyperedge (tseitinToHypergraph G) eH (mkChainBagTree bagsH) = true
    refine mkChainBagTree_coversHyperedge_of_mem (tseitinToHypergraph G) bagsH eH ?_
    obtain ⟨b, hb_mem, hb1, hb2⟩ := hedge e
    refine ⟨b, hb_mem, fun v hv => ?_⟩
    let vV : Fin V := v
    change (decide ((endpoints e).1 = vV) || decide ((endpoints e).2 = vV)) = true at hv
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
    rcases hv with h1 | h2
    · exact show vV ∈ b from h1 ▸ hb1
    · exact show vV ∈ b from h2 ▸ hb2
  refine ⟨{
    root := root0
    vert_covered := hvert0
    edge_covered := hedge0
    running_intersection := hri0
  }, ?_⟩
  change root0.maxBagCard - 1 ≤ w
  omega

/-- Endpoint map for `pathGraph n`. -/
def pathEndpoints (n : Nat) (e : Fin (n - 1)) : Fin n × Fin n :=
  (⟨e.val, by omega⟩, ⟨e.val + 1, by omega⟩)

private theorem pathEndpoints_no_loop (n : Nat) (e : Fin (n - 1)) :
    (pathEndpoints n e).1 ≠ (pathEndpoints n e).2 := fun h => by
  have := congrArg Fin.val h
  dsimp only [pathEndpoints] at this
  omega

/-- Path graph `P_n` on `n` vertices `0, 1, ..., n - 1` with `n - 1` edges `(i, i + 1)`. -/
def pathGraph (n : Nat) : TseitinGraph :=
  ⟨n, n - 1, pathEndpoints n, pathEndpoints_no_loop n⟩

private theorem noBacktrackTrail_nil_eq {G : TseitinGraph} {u v : Fin G.numV} :
    NoBacktrackTrail G [] u v → u = v
  | .nil _ => rfl

private theorem noBacktrackTrail_head_step {G : TseitinGraph} {e : Fin G.numE}
    {es : List (Fin G.numE)} {u v : Fin G.numV} :
    NoBacktrackTrail G (e :: es) u v → (G.endpoints e).1 = u ∨ (G.endpoints e).2 = u
  | .cons _ _ _ _ _ hstep _ _ =>
      hstep.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

private theorem path_trail_monotone (n : Nat) :
    ∀ (es : List (Fin (n - 1))) (u v : Fin n),
      NoBacktrackTrail (pathGraph n) es u v →
      match es with
      | [] => u = v
      | e :: _ => (u.val = e.val → u.val < v.val) ∧ (u.val = e.val + 1 → v.val < u.val)
  | [], _, _, .nil _ => rfl
  | [e], u, v, .cons _ _ _ w _ hstep _ hrest => by
      have hwv : w = v := noBacktrackTrail_nil_eq hrest
      subst hwv
      have hup_or_dn : (u.val = e.val ∧ w.val = e.val + 1) ∨
          (u.val = e.val + 1 ∧ w.val = e.val) := by
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨congrArg Fin.val h1.symm, congrArg Fin.val h2.symm⟩
        · right; exact ⟨congrArg Fin.val h1.symm, congrArg Fin.val h2.symm⟩
      constructor <;> intro hu <;> rcases hup_or_dn with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  | e :: e2 :: rest, u, v, .cons _ _ _ w _ hstep hnb hrest => by
      have hup_or_dn : (u.val = e.val ∧ w.val = e.val + 1) ∨
          (u.val = e.val + 1 ∧ w.val = e.val) := by
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨congrArg Fin.val h1.symm, congrArg Fin.val h2.symm⟩
        · right; exact ⟨congrArg Fin.val h1.symm, congrArg Fin.val h2.symm⟩
      have hne : e ≠ e2 := hnb
      obtain ⟨ih_up, ih_dn⟩ := path_trail_monotone n (e2 :: rest) w v hrest
      have hw_up_or_dn : w.val = e2.val ∨ w.val = e2.val + 1 := by
        rcases noBacktrackTrail_head_step hrest with h1 | h1
        · left; exact congrArg Fin.val h1.symm
        · right; exact congrArg Fin.val h1.symm
      constructor
      · intro hu
        have hw_eq : w.val = e.val + 1 := by
          rcases hup_or_dn with ⟨_, hb⟩ | ⟨ha, _⟩ <;> omega
        have hw_e2 : w.val = e2.val := by
          rcases hw_up_or_dn with h | h
          · exact h
          · exact False.elim (hne (Fin.ext (by omega)))
        have := ih_up hw_e2
        omega
      · intro hu
        have hw_eq : w.val = e.val := by
          rcases hup_or_dn with ⟨ha, _⟩ | ⟨_, hb⟩ <;> omega
        have hw_e2 : w.val = e2.val + 1 := by
          rcases hw_up_or_dn with h | h
          · exact False.elim (hne (Fin.ext (by omega)))
          · exact h
        have := ih_dn hw_e2
        omega

/-- Every path graph `P_n` is acyclic. -/
theorem pathGraph_acyclic (n : Nat) : IsAcyclicGraph (pathGraph n) := by
  intro es v hne htr
  cases htr with
  | nil => exact hne rfl
  | cons e rest _ w _ hstep hnb hrest =>
      have hm := path_trail_monotone n (e :: rest) v v
        (NoBacktrackTrail.cons e rest v w v hstep hnb hrest)
      dsimp only at hm
      rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hlt := hm.1 (congrArg Fin.val h1.symm)
        omega
      · have hlt := hm.2 (congrArg Fin.val h1.symm)
        omega

/-- Canonical interval-chain bags of size `≤ 2` for `pathGraph n`. -/
def pathBags (n : Nat) : List (List (Fin n)) :=
  if h : n = 0 then []
  else if h1 : n = 1 then [[⟨0, by omega⟩]]
  else List.ofFn fun j : Fin (n - 1) => [⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩]

/-- Path graph `P_n` has treewidth at most `1`. -/
theorem pathGraph_tw_le_one (n : Nat) :
    HasTreeWidth (tseitinToHypergraph (pathGraph n)) 1 := by
  by_cases h0 : n = 0
  · subst h0
    exact hasTreeWidth_of_mkChain 0 (0 - 1) (pathEndpoints 0) (pathEndpoints_no_loop 0) 1 []
      (fun _ h => by cases h) (fun v => Fin.elim0 v)
      (fun e => by exfalso; exact Fin.elim0 e) (fun v => Fin.elim0 v)
  · by_cases h1 : n = 1
    · subst h1
      let bags : List (List (Fin 1)) := [[⟨0, Nat.zero_lt_one⟩]]
      refine hasTreeWidth_of_mkChain 1 (1 - 1) (pathEndpoints 1) (pathEndpoints_no_loop 1) 1 bags
        ?_ ?_ ?_ ?_
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact Nat.le_trans (length_dedupLits_le _) (by simp)
      · intro v
        refine ⟨[⟨0, Nat.zero_lt_one⟩], List.mem_cons_self, ?_⟩
        have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        exact hv ▸ List.mem_cons_self
      · intro e
        exfalso; exact Fin.elim0 e
      · intro v
        refine ⟨0, 0, fun j hj => ?_⟩
        simp only [bags, List.length_singleton] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        simp [bags, hv]
    · have hn2 : 2 ≤ n := by omega
      let bags : List (List (Fin n)) :=
        List.ofFn fun j : Fin (n - 1) => [⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩]
      refine hasTreeWidth_of_mkChain n (n - 1) (pathEndpoints n) (pathEndpoints_no_loop n) 1 bags
        ?_ ?_ ?_ ?_
      · intro b hb
        rw [List.mem_ofFn] at hb
        obtain ⟨j, rfl⟩ := hb
        exact Nat.le_trans (length_dedupLits_le _) (by simp)
      · intro v
        have hvlt := v.isLt
        by_cases hv : v.val < n - 1
        · refine ⟨bags[v.val]'(by simp [bags]; omega), List.getElem_mem _, ?_⟩
          simp only [bags, List.getElem_ofFn]
          exact List.mem_cons_self
        · refine ⟨bags[n - 2]'(by simp [bags]; omega), List.getElem_mem _, ?_⟩
          simp only [bags, List.getElem_ofFn]
          refine List.mem_cons_of_mem _ (List.mem_singleton.mpr (Fin.ext ?_))
          dsimp only
          omega
      · intro e
        refine ⟨bags[e.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
        simp only [bags, List.getElem_ofFn, pathEndpoints]
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · intro v
        have hvlt := v.isLt
        refine ⟨v.val - 1, v.val, fun j hj => ?_⟩
        simp only [bags, List.length_ofFn] at hj
        simp only [bags, List.getElem_ofFn, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false]
        constructor
        · rintro (h | h) <;> have hval := congrArg Fin.val h <;> dsimp only at hval <;> omega
        · rintro ⟨hla, hlb⟩
          by_cases hveq : v.val = j
          · exact Or.inl (Fin.ext hveq)
          · refine Or.inr (Fin.ext ?_)
            dsimp only
            omega

/-- Path graph `P_n` has branchwidth at most `2`. -/
theorem pathGraph_bw_le_two (n : Nat) :
    HasBranchWidth (tseitinToHypergraph (pathGraph n)) 2 :=
  bw_le_tw_plus_one (pathGraph_tw_le_one n)

/-- Path graph `P_n` has exact treewidth `1` for every `n ≥ 2`. -/
theorem pathGraph_tw_exact (n : Nat) (hn : 2 ≤ n) :
    treeWidth (tseitinToHypergraph (pathGraph n)) = 1 := by
  have hle : treeWidth (tseitinToHypergraph (pathGraph n)) ≤ 1 :=
    treeWidth_le_of_hasTreeWidth (pathGraph_tw_le_one n)
  let G := pathGraph n
  let H := tseitinToHypergraph G
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let e0 : Fin (n - 1) := ⟨0, by omega⟩
  let v0H : Fin H.numV := v0
  let v1H : Fin H.numV := v1
  let e0H : Fin H.numE := e0
  have he0_0 : H.inc e0H v0H = true := by
    show (decide ((pathEndpoints n e0).1 = v0) ||
      decide ((pathEndpoints n e0).2 = v0)) = true
    dsimp only [pathEndpoints, v0, e0]
    simp
  have he0_1 : H.inc e0H v1H = true := by
    show (decide ((pathEndpoints n e0).1 = v1) ||
      decide ((pathEndpoints n e0).2 = v1)) = true
    dsimp only [pathEndpoints, v1, e0]
    simp
  let B : Bramble H := {
    sets := [[v0H], [v1H]]
    connected := fun S hS => by
      rcases List.mem_cons.mp hS with rfl | hrest
      · refine ⟨by simp, fun u hu v hv => ?_⟩
        obtain rfl := List.mem_singleton.mp hu
        obtain rfl := List.mem_singleton.mp hv
        exact HyperWalk.refl v0H List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hrest
        refine ⟨by simp, fun u hu v hv => ?_⟩
        obtain rfl := List.mem_singleton.mp hu
        obtain rfl := List.mem_singleton.mp hv
        exact HyperWalk.refl v1H List.mem_cons_self
    touches := fun S1 hS1 S2 hS2 => by
      rcases List.mem_cons.mp hS1 with rfl | h1 <;> rcases List.mem_cons.mp hS2 with rfl | h2
      · exact Or.inl ⟨v0H, List.mem_cons_self, List.mem_cons_self⟩
      · obtain rfl := List.mem_singleton.mp h2
        exact Or.inr ⟨e0H, v0H, v1H, List.mem_cons_self, List.mem_cons_self, he0_0, he0_1⟩
      · obtain rfl := List.mem_singleton.mp h1
        exact Or.inr ⟨e0H, v1H, v0H, List.mem_cons_self, List.mem_cons_self, he0_1, he0_0⟩
      · obtain rfl := List.mem_singleton.mp h1
        obtain rfl := List.mem_singleton.mp h2
        exact Or.inl ⟨v1H, List.mem_cons_self, List.mem_cons_self⟩
  }
  have hord : B.HasOrderAtLeast 2 := by
    intro X hhits
    obtain ⟨a, haS, haX⟩ := hhits [v0H] List.mem_cons_self
    obtain ⟨b, hbS, hbX⟩ := hhits [v1H] (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain rfl := List.mem_singleton.mp haS
    obtain rfl := List.mem_singleton.mp hbS
    have h0d : v0H ∈ dedupLits X := mem_dedupLits.mpr haX
    have h1d : v1H ∈ dedupLits X := mem_dedupLits.mpr hbX
    have hne : v0H ≠ v1H := fun h => by
      have := congrArg Fin.val h
      simp [v0H, v1H, v0, v1] at this
    exact list_inj_length_le [v0H, v1H] (dedupLits X)
      (by simp [hne]) (fun x => x) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h0d
        · obtain rfl := List.mem_singleton.mp hx; exact h1d)
      (fun _ _ _ _ h => h)
  have hge2 : 2 ≤ treeWidth H + 1 :=
    bramble_hitting_le_tw_plus_one hord (hasTreeWidth_treeWidth H)
  change 2 ≤ treeWidth (tseitinToHypergraph (pathGraph n)) + 1 at hge2
  omega

/-- Endpoint map for `cycleGraph n`. -/
def cycleEndpoints (n : Nat) (e : Fin (if n ≤ 1 then 0 else n)) : Fin n × Fin n :=
  if h : n ≤ 1 then
    False.elim (by have := e.isLt; simp [h] at this)
  else
    have he : e.val < n := by simpa [h] using e.isLt
    (⟨e.val, he⟩, ⟨(e.val + 1) % n, Nat.mod_lt _ (by omega)⟩)

private theorem cycleEndpoints_no_loop (n : Nat) (e : Fin (if n ≤ 1 then 0 else n)) :
    (cycleEndpoints n e).1 ≠ (cycleEndpoints n e).2 := by
  by_cases h : n ≤ 1
  · exfalso; have := e.isLt; simp [h] at this
  · dsimp only [cycleEndpoints]
    rw [dite_eq_right h]
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have he : e.val < n := by simpa [h] using e.isLt
    by_cases he1 : e.val + 1 < n
    · rw [Nat.mod_eq_of_lt he1] at hval; omega
    · have hmod : e.val + 1 = n := by omega
      rw [hmod, Nat.mod_self] at hval
      omega

/-- Cycle graph `C_n` on `n` vertices `0, ..., n - 1` with edges `(i, (i + 1) % n)` for
`n ≥ 2` (empty edge set for `n ≤ 1`). -/
def cycleGraph (n : Nat) : TseitinGraph :=
  ⟨n, if n ≤ 1 then 0 else n, cycleEndpoints n, cycleEndpoints_no_loop n⟩

/-- Cycle graph `C_n` has treewidth at most `2` for every `n : Nat`. -/
theorem cycleGraph_tw_le_two (n : Nat) :
    HasTreeWidth (tseitinToHypergraph (cycleGraph n)) 2 := by
  by_cases h0 : n = 0
  · subst h0
    exact hasTreeWidth_of_mkChain 0 (if 0 ≤ 1 then 0 else 0)
      (cycleEndpoints 0) (cycleEndpoints_no_loop 0) 2 []
      (fun _ h => by cases h) (fun v => Fin.elim0 v)
      (fun e => by exfalso; exact Fin.elim0 e) (fun v => Fin.elim0 v)
  · have hn : 0 < n := Nat.pos_of_ne_zero h0
    let z : Fin n := ⟨0, hn⟩
    let bags : List (List (Fin n)) :=
      List.ofFn fun j : Fin n => [z, j, ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩]
    refine hasTreeWidth_of_mkChain n (if n ≤ 1 then 0 else n)
      (cycleEndpoints n) (cycleEndpoints_no_loop n) 2 bags ?_ ?_ ?_ ?_
    · intro b hb
      rw [List.mem_ofFn] at hb
      obtain ⟨j, rfl⟩ := hb
      exact Nat.le_trans (length_dedupLits_le _) (by simp)
    · intro v
      refine ⟨bags[v.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
      simp only [bags, List.getElem_ofFn]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · intro e
      by_cases hn1 : n ≤ 1
      · exfalso; have := e.isLt; simp [hn1] at this
      · have he : e.val < n := by simpa [hn1] using e.isLt
        refine ⟨bags[e.val]'(by simp [bags, he]), List.getElem_mem _, ?_⟩
        simp only [bags, List.getElem_ofFn, cycleEndpoints, dite_eq_right hn1]
        exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · intro v
      have hvlt := v.isLt
      let lo := if v.val = 0 then 0 else v.val - 1
      let hi := if v.val = 0 then n - 1 else v.val
      refine ⟨lo, hi, fun j hj => ?_⟩
      simp only [bags, List.length_ofFn] at hj
      simp only [bags, List.getElem_ofFn, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false]
      by_cases hv0 : v.val = 0
      · have hvz : v = z := Fin.ext hv0
        dsimp only [lo, hi]
        rw [ite_eq_left hv0, ite_eq_left hv0]
        simp [hvz, hv0, Nat.le_sub_one_of_lt hj]
      · constructor
        · rintro (h | h | h)
          · have hval := congrArg Fin.val h; dsimp only [z] at hval; exact False.elim (hv0 hval)
          · have hval := congrArg Fin.val h; dsimp only at hval
            dsimp only [lo, hi]; rw [ite_eq_right hv0, ite_eq_right hv0]
            omega
          · have hval := congrArg Fin.val h; dsimp only at hval
            by_cases hj1 : j + 1 < n
            · rw [Nat.mod_eq_of_lt hj1] at hval
              dsimp only [lo, hi]; rw [ite_eq_right hv0, ite_eq_right hv0]
              omega
            · have hjn : j + 1 = n := by omega
              rw [hjn, Nat.mod_self] at hval
              exact False.elim (hv0 hval)
        · rintro ⟨hla, hlb⟩
          dsimp only [lo, hi] at hla hlb
          rw [ite_eq_right hv0] at hla hlb
          by_cases hjv : j = v.val
          · exact Or.inr (Or.inl (Fin.ext hjv.symm))
          · have hjn : j + 1 = v.val := by omega
            right; right
            apply Fin.ext
            dsimp only
            rw [hjn, Nat.mod_eq_of_lt hvlt]

/-- Cycle graph `C_n` has branchwidth at most `3` for every `n : Nat`. -/
theorem cycleGraph_bw_le_three (n : Nat) :
    HasBranchWidth (tseitinToHypergraph (cycleGraph n)) 3 :=
  bw_le_tw_plus_one (cycleGraph_tw_le_two n)

/-- Vertex `(r, c)` inside a `rows × cols` rectangular grid `TseitinGraph`. -/
def rectGridVert (rows cols r c : Nat) (hr : r < rows) (hc : c < cols) : Fin (rows * cols) :=
  ⟨r * cols + c, by
    have h1 : r * cols + c < r * cols + cols := Nat.add_lt_add_left hc (r * cols)
    have h2 : r * cols + cols = (r + 1) * cols := (Nat.succ_mul r cols).symm
    have h3 : (r + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hr
    omega⟩

private theorem rectGridVert_inj {rows cols r1 c1 r2 c2 : Nat}
    {hr1 : r1 < rows} {hc1 : c1 < cols} {hr2 : r2 < rows} {hc2 : c2 < cols}
    (heq : rectGridVert rows cols r1 c1 hr1 hc1 = rectGridVert rows cols r2 c2 hr2 hc2) :
    r1 = r2 ∧ c1 = c2 := by
  have hval : r1 * cols + c1 = r2 * cols + c2 := congrArg Fin.val heq
  exact ⟨(div_mul_add_eq r1 c1 cols hc1).symm.trans
      ((congrArg (· / cols) hval).trans (div_mul_add_eq r2 c2 cols hc2)),
    (mod_mul_add_eq r1 c1 cols hc1).symm.trans
      ((congrArg (· % cols) hval).trans (mod_mul_add_eq r2 c2 cols hc2))⟩

/-- Endpoint map for `rectGridGraph rows cols`. -/
def rectGridEndpoints (rows cols : Nat)
    (e : Fin (rows * (cols - 1) + (rows - 1) * cols)) :
    Fin (rows * cols) × Fin (rows * cols) :=
  if h : e.val < rows * (cols - 1) then
    have hcpos : 0 < cols - 1 := by
      by_contra hc0
      have hce : cols - 1 = 0 := by omega
      have he0 := Nat.lt_of_lt_of_eq h (by rw [hce, Nat.mul_zero])
      exact Nat.not_lt_zero _ he0
    let r := e.val / (cols - 1)
    let c := e.val % (cols - 1)
    have hr : r < rows := div_lt_of_lt_mul_right h
    have hc1 : c + 1 < cols := by
      have hc : c < cols - 1 := Nat.mod_lt _ hcpos
      omega
    (rectGridVert rows cols r c hr (by omega),
     rectGridVert rows cols r (c + 1) hr hc1)
  else
    have he' : e.val - rows * (cols - 1) < (rows - 1) * cols := by have := e.isLt; omega
    have hcpos : 0 < cols := by
      by_contra hc0
      have hce : cols = 0 := by omega
      have h0 := Nat.lt_of_lt_of_eq he' (by rw [hce, Nat.mul_zero])
      exact Nat.not_lt_zero _ h0
    have hrows : 0 < rows := by
      by_contra hr0
      have hrz : rows = 0 := by omega
      simp [hrz] at he'
    let r := (e.val - rows * (cols - 1)) / cols
    let c := (e.val - rows * (cols - 1)) % cols
    have hr : (e.val - rows * (cols - 1)) / cols < rows - 1 := div_lt_of_lt_mul_right he'
    have hr1 : r + 1 < rows := by dsimp only [r]; omega
    have hc : c < cols := Nat.mod_lt _ hcpos
    (rectGridVert rows cols r c (by dsimp only [r]; omega) hc,
     rectGridVert rows cols (r + 1) c hr1 hc)

private theorem rectGridEndpoints_no_loop (rows cols : Nat)
    (e : Fin (rows * (cols - 1) + (rows - 1) * cols)) :
    (rectGridEndpoints rows cols e).1 ≠ (rectGridEndpoints rows cols e).2 := by
  dsimp only [rectGridEndpoints]
  split_ifs with h
  · intro heq
    dsimp only at heq
    obtain ⟨_, h2⟩ := rectGridVert_inj heq
    omega
  · intro heq
    dsimp only at heq
    obtain ⟨h1, _⟩ := rectGridVert_inj heq
    omega

/-- Rectangular `rows × cols` grid graph on `rows * cols` vertices with horizontal and vertical
grid edges. -/
def rectGridGraph (rows cols : Nat) : TseitinGraph :=
  ⟨rows * cols, rows * (cols - 1) + (rows - 1) * cols,
    rectGridEndpoints rows cols, rectGridEndpoints_no_loop rows cols⟩

/-- Thin `k × n` grid strip (`k` rows, `n` columns). -/
abbrev stripGraph (k n : Nat) : TseitinGraph := rectGridGraph k n

/-- Square `m × m` two-dimensional grid graph. -/
abbrev grid2Graph (m : Nat) : TseitinGraph := rectGridGraph m m

private def rectGridBag (rows cols c' r' : Nat) (hc : c' + 1 < cols) (hr : r' < rows) :
    List (Fin (rows * cols)) :=
  (List.ofFn fun idx : Fin (rows - r') =>
    rectGridVert rows cols (r' + idx.val) c' (by omega) (by omega)) ++
  (List.ofFn fun idx : Fin (r' + 1) =>
    rectGridVert rows cols idx.val (c' + 1) (by omega) hc)

private theorem rectGridBag_length (rows cols c' r' : Nat) (hc : c' + 1 < cols) (hr : r' < rows) :
    (rectGridBag rows cols c' r' hc hr).length = rows + 1 := by
  dsimp only [rectGridBag]
  rw [List.length_append, List.length_ofFn, List.length_ofFn]
  omega

private theorem mem_rectGridBag_iff (rows cols c' r' r c : Nat)
    (hc' : c' + 1 < cols) (hr' : r' < rows) (hr : r < rows) (hc : c < cols) :
    rectGridVert rows cols r c hr hc ∈ rectGridBag rows cols c' r' hc' hr' ↔
      (c = c' ∧ r' ≤ r) ∨ (c = c' + 1 ∧ r ≤ r') := by
  dsimp only [rectGridBag]
  rw [List.mem_append, List.mem_ofFn, List.mem_ofFn]
  constructor
  · rintro (⟨idx, hidx⟩ | ⟨idx, hidx⟩)
    · obtain ⟨hreq, hceq⟩ := rectGridVert_inj hidx
      left
      exact ⟨hceq.symm, by omega⟩
    · obtain ⟨hreq, hceq⟩ := rectGridVert_inj hidx
      right
      exact ⟨hceq.symm, by omega⟩
  · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩)
    · left
      refine ⟨⟨r - r', by omega⟩, ?_⟩
      apply Fin.ext
      dsimp only [rectGridVert]
      have hsum : r' + (r - r') = r := by omega
      rw [hsum]
    · right
      refine ⟨⟨r, by omega⟩, ?_⟩
      rfl

private theorem rectGrid_vert_decode (rows cols : Nat) (hcols : 0 < cols) (v : Fin (rows * cols)) :
    let r := v.val / cols
    let c := v.val % cols
    ∃ (hr : r < rows) (hc : c < cols), v = rectGridVert rows cols r c hr hc := by
  refine ⟨div_lt_of_lt_mul_right v.isLt, Nat.mod_lt _ hcols, ?_⟩
  apply Fin.ext
  dsimp only [rectGridVert]
  exact (Nat.div_add_mod' v.val cols).symm

private theorem rectGrid_interval_aux (rows cols r c j c' r' : Nat)
    (_hrows : 0 < rows) (hcols2 : 2 ≤ cols) (hr : r < rows) (hc : c < cols)
    (hj_eq : c' * rows + r' = j) (hr'_lt : r' < rows) (hc'_lt : c' < cols - 1) :
    (c = c' ∧ r' ≤ r) ∨ (c = c' + 1 ∧ r ≤ r') ↔
      (if c = 0 then 0 else (c - 1) * rows + r) ≤ j ∧
      j ≤ (if c + 1 = cols then (cols - 1) * rows - 1 else c * rows + r) := by
  have hlt_next : c' * rows + r' < (c' + 1) * rows := by
    have h1 : c' * rows + r' < c' * rows + rows := Nat.add_lt_add_left hr'_lt _
    have h2 : c' * rows + rows = (c' + 1) * rows := by rw [Nat.succ_mul]
    omega
  constructor
  · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩)
    · constructor
      · by_cases hcz : c = 0
        · rw [ite_eq_left hcz]
          exact Nat.zero_le _
        · rw [ite_eq_right hcz]
          have h1 : (c - 1) * rows + r ≤ (c - 1) * rows + rows :=
            Nat.add_le_add_left (Nat.le_of_lt hr) _
          have h2 : (c - 1) * rows + rows = c * rows := by
            have hs : (c - 1).succ = c := by omega
            have := Nat.succ_mul (c - 1) rows
            rw [hs] at this; exact this.symm
          omega
      · have hne : c + 1 ≠ cols := by omega
        rw [ite_eq_right hne]
        omega
    · constructor
      · have hne : c' + 1 ≠ 0 := Nat.succ_ne_zero _
        rw [ite_eq_right hne, Nat.add_sub_cancel]
        omega
      · by_cases hct : c' + 1 + 1 = cols
        · rw [ite_eq_left hct]
          have h3 : (c' + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
          omega
        · rw [ite_eq_right hct]
          omega
  · rintro ⟨hlo, hhi⟩
    have hnot_lt : ¬ c < c' := by
      intro hlt
      have hne : c + 1 ≠ cols := by omega
      rw [ite_eq_right hne] at hhi
      have h1 : c * rows + r < c * rows + rows := Nat.add_lt_add_left hr _
      have h2 : c * rows + rows = (c + 1) * rows := by rw [Nat.succ_mul]
      have h3 : (c + 1) * rows ≤ c' * rows := Nat.mul_le_mul_right rows hlt
      omega
    have hnot_gt : ¬ c' + 1 < c := by
      intro hgt
      have hcne : c ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le (c' + 1)) hgt)
      rw [ite_eq_right hcne] at hlo
      have h3 : (c' + 1) * rows ≤ (c - 1) * rows := Nat.mul_le_mul_right rows (by omega)
      omega
    have hcases : c = c' ∨ c = c' + 1 := by omega
    rcases hcases with rfl | rfl
    · left
      have hne : c + 1 ≠ cols := by omega
      rw [ite_eq_right hne] at hhi
      exact ⟨rfl, by omega⟩
    · right
      have hne : c' + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [ite_eq_right hne, Nat.add_sub_cancel] at hlo
      exact ⟨rfl, by omega⟩

private theorem rectGrid_interval_iff (rows cols r c j : Nat)
    (hrows : 0 < rows) (hcols2 : 2 ≤ cols) (hr : r < rows) (hc : c < cols)
    (hj : j < (cols - 1) * rows) :
    (c = j / rows ∧ j % rows ≤ r) ∨ (c = j / rows + 1 ∧ r ≤ j % rows) ↔
      (if c = 0 then 0 else (c - 1) * rows + r) ≤ j ∧
      j ≤ (if c + 1 = cols then (cols - 1) * rows - 1 else c * rows + r) :=
  rectGrid_interval_aux rows cols r c j (j / rows) (j % rows) hrows hcols2 hr hc
    (Nat.div_add_mod' j rows) (Nat.mod_lt j hrows) (div_lt_of_lt_mul_right hj)

/-- Rectangular `rows × cols` grid has treewidth at most `rows`. -/
theorem rectGridGraph_tw_le (rows cols : Nat) :
    HasTreeWidth (tseitinToHypergraph (rectGridGraph rows cols)) rows := by
  by_cases hrc : rows = 0 ∨ cols = 0
  · have hnumV : rows * cols = 0 := by rcases hrc with rfl | rfl <;> simp
    have hnumE : rows * (cols - 1) + (rows - 1) * cols = 0 := by rcases hrc with rfl | rfl <;> simp
    exact hasTreeWidth_of_mkChain (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
      (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) rows []
      (fun _ h => by cases h)
      (fun v => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq v.isLt hnumV)))
      (fun e => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.isLt hnumE)))
      (fun v => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq v.isLt hnumV)))
  · have hrows : 0 < rows := Nat.pos_of_ne_zero (fun h => hrc (Or.inl h))
    have hcols : 0 < cols := Nat.pos_of_ne_zero (fun h => hrc (Or.inr h))
    by_cases hc1 : cols = 1
    · subst hc1
      let allV : List (Fin (rows * 1)) := List.finRange (rows * 1)
      refine hasTreeWidth_of_mkChain (rows * 1) (rows * (1 - 1) + (rows - 1) * 1)
        (rectGridEndpoints rows 1) (rectGridEndpoints_no_loop rows 1) rows [allV] ?_ ?_ ?_ ?_
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        have hlen : bagCard allV ≤ rows := by
          refine Nat.le_trans (length_dedupLits_le allV) ?_
          simp [allV]
        omega
      · intro v
        exact ⟨allV, List.mem_cons_self, List.mem_finRange _⟩
      · intro e
        exact ⟨allV, List.mem_cons_self, List.mem_finRange _, List.mem_finRange _⟩
      · intro v
        refine ⟨0, 0, fun j hj => ?_⟩
        simp only [List.length_singleton] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp [allV]
    · have hcols2 : 2 ≤ cols := by omega
      let total : Nat := (cols - 1) * rows
      let bags : List (List (Fin (rows * cols))) := List.ofFn fun j : Fin total =>
        let c' := j.val / rows
        let r' := j.val % rows
        have hjlt : j.val < (cols - 1) * rows := j.isLt
        have hc'1 : c' + 1 < cols := by
          have hc' : c' < cols - 1 := div_lt_of_lt_mul_right hjlt
          omega
        rectGridBag rows cols c' r' hc'1 (Nat.mod_lt _ hrows)
      refine hasTreeWidth_of_mkChain (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
        (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) rows bags ?_ ?_ ?_ ?_
      · intro b hb
        rw [List.mem_ofFn] at hb
        obtain ⟨j, rfl⟩ := hb
        exact Nat.le_trans (length_dedupLits_le _) (by rw [rectGridBag_length])
      · intro v
        obtain ⟨hr, hc, hv_eq⟩ := rectGrid_vert_decode rows cols hcols v
        rw [hv_eq]
        let r := v.val / cols
        let c := v.val % cols
        by_cases hcm : c + 1 < cols
        · let j : Fin total := ⟨c * rows + r, by
            have h1 : c * rows + r < c * rows + rows := Nat.add_lt_add_left hr _
            have h2 : c * rows + rows = (c + 1) * rows := (Nat.succ_mul c rows).symm
            have h3 : (c + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
            omega⟩
          refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
          simp only [bags, List.getElem_ofFn]
          have hdiv : j.val / rows = c := div_mul_add_eq c r rows hr
          have hmod : j.val % rows = r := mod_mul_add_eq c r rows hr
          rw [mem_rectGridBag_iff, hdiv, hmod]
          exact Or.inl ⟨rfl, Nat.le_refl _⟩
        · let c' := cols - 2
          let j : Fin total := ⟨c' * rows + r, by
            have h1 : c' * rows + r < c' * rows + rows := Nat.add_lt_add_left hr _
            have h2 : c' * rows + rows = (c' + 1) * rows := (Nat.succ_mul c' rows).symm
            have h3 : (c' + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
            omega⟩
          refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
          simp only [bags, List.getElem_ofFn]
          have hdiv : j.val / rows = c' := div_mul_add_eq c' r rows hr
          have hmod : j.val % rows = r := mod_mul_add_eq c' r rows hr
          rw [mem_rectGridBag_iff, hdiv, hmod]
          exact Or.inr ⟨by dsimp only [c']; omega, Nat.le_refl _⟩
      · intro e
        dsimp only [rectGridEndpoints]
        split_ifs with heh
        · let r := e.val / (cols - 1)
          let c := e.val % (cols - 1)
          have hcpos : 0 < cols - 1 := by omega
          have hr : r < rows := div_lt_of_lt_mul_right heh
          have hc1 : c + 1 < cols := by have := Nat.mod_lt e.val hcpos; omega
          let j : Fin total := ⟨c * rows + r, by
            have h1 : c * rows + r < c * rows + rows := Nat.add_lt_add_left hr _
            have h2 : c * rows + rows = (c + 1) * rows := (Nat.succ_mul c rows).symm
            have h3 : (c + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
            omega⟩
          refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
          simp only [bags, List.getElem_ofFn]
          have hdiv : j.val / rows = c := div_mul_add_eq c r rows hr
          have hmod : j.val % rows = r := mod_mul_add_eq c r rows hr
          constructor
          · rw [mem_rectGridBag_iff, hdiv, hmod]; exact Or.inl ⟨rfl, Nat.le_refl _⟩
          · rw [mem_rectGridBag_iff, hdiv, hmod]; exact Or.inr ⟨rfl, Nat.le_refl _⟩
        · have he' : e.val - rows * (cols - 1) < (rows - 1) * cols := by have := e.isLt; omega
          let r := (e.val - rows * (cols - 1)) / cols
          let c := (e.val - rows * (cols - 1)) % cols
          have hr_lt : (e.val - rows * (cols - 1)) / cols < rows - 1 := div_lt_of_lt_mul_right he'
          have hr1 : r + 1 < rows := by dsimp only [r]; omega
          have hc : c < cols := Nat.mod_lt _ hcols
          by_cases hcm : c + 1 < cols
          · let j : Fin total := ⟨c * rows, by
              have h3 : (c + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
              have h2 : c * rows < (c + 1) * rows := by rw [Nat.succ_mul]; omega
              omega⟩
            refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
            simp only [bags, List.getElem_ofFn]
            have hdiv : j.val / rows = c := by
              dsimp only [j]; simpa only [Nat.add_zero] using div_mul_add_eq c 0 rows hrows
            have hmod : j.val % rows = 0 := by
              dsimp only [j]; simpa only [Nat.add_zero] using mod_mul_add_eq c 0 rows hrows
            constructor
            · rw [mem_rectGridBag_iff, hdiv, hmod]; exact Or.inl ⟨rfl, Nat.zero_le _⟩
            · rw [mem_rectGridBag_iff, hdiv, hmod]; exact Or.inl ⟨rfl, Nat.zero_le _⟩
          · let c' := cols - 2
            let j : Fin total := ⟨c' * rows + (rows - 1), by
              have h1 : c' * rows + (rows - 1) < c' * rows + rows := Nat.add_lt_add_left (by omega) _
              have h2 : c' * rows + rows = (c' + 1) * rows := (Nat.succ_mul c' rows).symm
              have h3 : (c' + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
              omega⟩
            refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
            simp only [bags, List.getElem_ofFn]
            have hdiv : j.val / rows = c' := div_mul_add_eq c' (rows - 1) rows (by omega)
            have hmod : j.val % rows = rows - 1 := mod_mul_add_eq c' (rows - 1) rows (by omega)
            constructor
            · rw [mem_rectGridBag_iff, hdiv, hmod]
              exact Or.inr ⟨by dsimp only [c']; omega, by omega⟩
            · rw [mem_rectGridBag_iff, hdiv, hmod]
              exact Or.inr ⟨by dsimp only [c']; omega, by omega⟩
      · intro v
        obtain ⟨hr, hc, hv_eq⟩ := rectGrid_vert_decode rows cols hcols v
        let r := v.val / cols
        let c := v.val % cols
        let lo := if c = 0 then 0 else (c - 1) * rows + r
        let hi := if c + 1 = cols then (cols - 1) * rows - 1 else c * rows + r
        refine ⟨lo, hi, fun j hj => ?_⟩
        simp only [bags, List.length_ofFn] at hj
        dsimp only [total] at hj
        simp only [bags, List.getElem_ofFn]
        rw [hv_eq, mem_rectGridBag_iff]
        exact rectGrid_interval_iff rows cols r c j hrows hcols2 hr hc hj

/-- Thin `k × n` grid strip has treewidth at most `k`. -/
theorem stripGraph_tw_le (k n : Nat) :
    HasTreeWidth (tseitinToHypergraph (stripGraph k n)) k :=
  rectGridGraph_tw_le k n

/-- Thin `k × n` grid strip has branchwidth at most `k + 1`. -/
theorem stripGraph_bw_le (k n : Nat) :
    HasBranchWidth (tseitinToHypergraph (stripGraph k n)) (k + 1) :=
  bw_le_tw_plus_one (stripGraph_tw_le k n)

/-- Square `m × m` two-dimensional grid has treewidth at most `m`. -/
theorem grid2Graph_tw_le (m : Nat) :
    HasTreeWidth (tseitinToHypergraph (grid2Graph m)) m :=
  rectGridGraph_tw_le m m

private theorem rectGrid_horiz_endpoints (rows cols r c : Nat) (hr : r < rows) (hc : c + 1 < cols) :
    let e : Fin (rows * (cols - 1) + (rows - 1) * cols) := ⟨r * (cols - 1) + c, by
      have h1 : r * (cols - 1) + c < r * (cols - 1) + (cols - 1) :=
        Nat.add_lt_add_left (by omega) _
      have h2 : r * (cols - 1) + (cols - 1) = (r + 1) * (cols - 1) :=
        (Nat.succ_mul r (cols - 1)).symm
      have h3 : (r + 1) * (cols - 1) ≤ rows * (cols - 1) :=
        Nat.mul_le_mul_right (cols - 1) hr
      omega⟩
    (rectGridEndpoints rows cols e).1 = rectGridVert rows cols r c hr (by omega) ∧
    (rectGridEndpoints rows cols e).2 = rectGridVert rows cols r (c + 1) hr hc := by
  intro e
  have he_lt : e.val < rows * (cols - 1) := by
    have h1 : r * (cols - 1) + c < r * (cols - 1) + (cols - 1) :=
      Nat.add_lt_add_left (by omega) _
    have h2 : r * (cols - 1) + (cols - 1) = (r + 1) * (cols - 1) :=
      (Nat.succ_mul r (cols - 1)).symm
    have h3 : (r + 1) * (cols - 1) ≤ rows * (cols - 1) :=
      Nat.mul_le_mul_right (cols - 1) hr
    dsimp only [e]; omega
  have hdiv : e.val / (cols - 1) = r := by
    dsimp only [e]; exact div_mul_add_eq r c (cols - 1) (by omega)
  have hmod : e.val % (cols - 1) = c := by
    dsimp only [e]; exact mod_mul_add_eq r c (cols - 1) (by omega)
  constructor
  · dsimp only [rectGridEndpoints]
    rw [dite_eq_left he_lt]
    apply Fin.ext; dsimp only [rectGridVert]; rw [hdiv, hmod]
  · dsimp only [rectGridEndpoints]
    rw [dite_eq_left he_lt]
    apply Fin.ext; dsimp only [rectGridVert]; rw [hdiv, hmod]

private theorem rectGrid_vert_endpoints (rows cols r c : Nat) (hr : r + 1 < rows) (hc : c < cols) :
    let e : Fin (rows * (cols - 1) + (rows - 1) * cols) :=
      ⟨rows * (cols - 1) + (r * cols + c), by
        have h1 : r * cols + c < r * cols + cols := Nat.add_lt_add_left hc _
        have h2 : r * cols + cols = (r + 1) * cols := (Nat.succ_mul r cols).symm
        have h3 : (r + 1) * cols ≤ (rows - 1) * cols := Nat.mul_le_mul_right cols (by omega)
        omega⟩
    (rectGridEndpoints rows cols e).1 = rectGridVert rows cols r c (by omega) hc ∧
    (rectGridEndpoints rows cols e).2 = rectGridVert rows cols (r + 1) c hr hc := by
  intro e
  have hnot_lt : ¬ e.val < rows * (cols - 1) := by dsimp only [e]; omega
  have hsub : e.val - rows * (cols - 1) = r * cols + c := by dsimp only [e]; omega
  have hdiv : (e.val - rows * (cols - 1)) / cols = r := by
    rw [hsub]; exact div_mul_add_eq r c cols hc
  have hmod : (e.val - rows * (cols - 1)) % cols = c := by
    rw [hsub]; exact mod_mul_add_eq r c cols hc
  constructor
  · dsimp only [rectGridEndpoints]
    rw [dite_eq_right hnot_lt]
    apply Fin.ext; dsimp only [rectGridVert]; rw [hdiv, hmod]
  · dsimp only [rectGridEndpoints]
    rw [dite_eq_right hnot_lt]
    apply Fin.ext; dsimp only [rectGridVert]; rw [hdiv, hmod]

private theorem rectGrid_row_walk_up {rows cols : Nat} (S : List (Fin (rows * cols)))
    (r : Nat) (hr : r < rows) (lim : Nat) (hlim : lim ≤ cols)
    (hS : ∀ (j : Nat) (hj : j < lim),
      rectGridVert rows cols r j hr (Nat.lt_of_lt_of_le hj hlim) ∈ S) :
    ∀ (d a b : Nat) (ha : a < lim) (hb : b < lim), b = a + d →
      HyperWalk (tseitinToHypergraph (rectGridGraph rows cols)) S
        (rectGridVert rows cols r a hr (Nat.lt_of_lt_of_le ha hlim))
        (rectGridVert rows cols r b hr (Nat.lt_of_lt_of_le hb hlim))
  | 0, a, b, ha, hb, heq => by
      have : a = b := by omega
      subst this
      exact graphHyperWalk_refl (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
        (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) S _ (hS a ha)
  | d + 1, a, b, ha, hb, heq => by
      have ha1 : a + 1 < lim := by omega
      obtain ⟨he1, he2⟩ := rectGrid_horiz_endpoints rows cols r a hr (Nat.lt_of_lt_of_le ha1 hlim)
      exact graphHyperWalk_step (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
        (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) S _ _ _ _
        (hS a ha) (hS (a + 1) ha1) (Or.inl he1) (Or.inr he2)
        (rectGrid_row_walk_up S r hr lim hlim hS d (a + 1) b ha1 hb (by omega))

private theorem rectGrid_row_walk_down {rows cols : Nat} (S : List (Fin (rows * cols)))
    (r : Nat) (hr : r < rows) (lim : Nat) (hlim : lim ≤ cols)
    (hS : ∀ (j : Nat) (hj : j < lim),
      rectGridVert rows cols r j hr (Nat.lt_of_lt_of_le hj hlim) ∈ S) :
    ∀ (d a b : Nat) (ha : a < lim) (hb : b < lim), a = b + d →
      HyperWalk (tseitinToHypergraph (rectGridGraph rows cols)) S
        (rectGridVert rows cols r a hr (Nat.lt_of_lt_of_le ha hlim))
        (rectGridVert rows cols r b hr (Nat.lt_of_lt_of_le hb hlim))
  | 0, a, b, ha, hb, heq => by
      have : a = b := by omega
      subst this
      exact graphHyperWalk_refl (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
        (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) S _ (hS a ha)
  | d + 1, a, b, ha, hb, heq => by
      have ha1 : a - 1 < lim := by omega
      have ha_eq : a - 1 + 1 = a := by omega
      have hlt1 : a - 1 + 1 < cols := by rw [ha_eq]; exact Nat.lt_of_lt_of_le ha hlim
      obtain ⟨he1, he2⟩ := rectGrid_horiz_endpoints rows cols r (a - 1) hr hlt1
      have h1 : rectGridVert rows cols r (a - 1 + 1) hr hlt1 =
          rectGridVert rows cols r a hr (Nat.lt_of_lt_of_le ha hlim) := by congr 1
      exact graphHyperWalk_step (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
        (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) S _ _ _ _
        (hS a ha) (hS (a - 1) ha1) (Or.inr (he2.trans h1)) (Or.inl he1)
        (rectGrid_row_walk_down S r hr lim hlim hS d (a - 1) b ha1 hb (by omega))

private theorem rectGrid_row_walk {rows cols : Nat} (S : List (Fin (rows * cols)))
    (r : Nat) (hr : r < rows) (lim : Nat) (hlim : lim ≤ cols)
    (hS : ∀ (j : Nat) (hj : j < lim),
      rectGridVert rows cols r j hr (Nat.lt_of_lt_of_le hj hlim) ∈ S) :
    ∀ (a b : Nat) (ha : a < lim) (hb : b < lim),
      HyperWalk (tseitinToHypergraph (rectGridGraph rows cols)) S
        (rectGridVert rows cols r a hr (Nat.lt_of_lt_of_le ha hlim))
        (rectGridVert rows cols r b hr (Nat.lt_of_lt_of_le hb hlim)) := fun a b ha hb => by
  by_cases hab : a ≤ b
  · exact rectGrid_row_walk_up S r hr lim hlim hS (b - a) a b ha hb (by omega)
  · exact rectGrid_row_walk_down S r hr lim hlim hS (a - b) a b ha hb (by omega)

private theorem rectGrid_col_walk_up {rows cols : Nat} (S : List (Fin (rows * cols)))
    (c : Nat) (hc : c < cols) (lim : Nat) (hlim : lim ≤ rows)
    (hS : ∀ (i : Nat) (hi : i < lim),
      rectGridVert rows cols i c (Nat.lt_of_lt_of_le hi hlim) hc ∈ S) :
    ∀ (d a b : Nat) (ha : a < lim) (hb : b < lim), b = a + d →
      HyperWalk (tseitinToHypergraph (rectGridGraph rows cols)) S
        (rectGridVert rows cols a c (Nat.lt_of_lt_of_le ha hlim) hc)
        (rectGridVert rows cols b c (Nat.lt_of_lt_of_le hb hlim) hc)
  | 0, a, b, ha, hb, heq => by
      have : a = b := by omega
      subst this
      exact graphHyperWalk_refl (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
        (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) S _ (hS a ha)
  | d + 1, a, b, ha, hb, heq => by
      have ha1 : a + 1 < lim := by omega
      obtain ⟨he1, he2⟩ := rectGrid_vert_endpoints rows cols a c (Nat.lt_of_lt_of_le ha1 hlim) hc
      exact graphHyperWalk_step (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
        (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) S _ _ _ _
        (hS a ha) (hS (a + 1) ha1) (Or.inl he1) (Or.inr he2)
        (rectGrid_col_walk_up S c hc lim hlim hS d (a + 1) b ha1 hb (by omega))

private theorem rectGrid_col_walk_down {rows cols : Nat} (S : List (Fin (rows * cols)))
    (c : Nat) (hc : c < cols) (lim : Nat) (hlim : lim ≤ rows)
    (hS : ∀ (i : Nat) (hi : i < lim),
      rectGridVert rows cols i c (Nat.lt_of_lt_of_le hi hlim) hc ∈ S) :
    ∀ (d a b : Nat) (ha : a < lim) (hb : b < lim), a = b + d →
      HyperWalk (tseitinToHypergraph (rectGridGraph rows cols)) S
        (rectGridVert rows cols a c (Nat.lt_of_lt_of_le ha hlim) hc)
        (rectGridVert rows cols b c (Nat.lt_of_lt_of_le hb hlim) hc)
  | 0, a, b, ha, hb, heq => by
      have : a = b := by omega
      subst this
      exact graphHyperWalk_refl (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
        (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) S _ (hS a ha)
  | d + 1, a, b, ha, hb, heq => by
      have ha1 : a - 1 < lim := by omega
      have ha_eq : a - 1 + 1 = a := by omega
      have hlt1 : a - 1 + 1 < rows := by rw [ha_eq]; exact Nat.lt_of_lt_of_le ha hlim
      obtain ⟨he1, he2⟩ := rectGrid_vert_endpoints rows cols (a - 1) c hlt1 hc
      have h1 : rectGridVert rows cols (a - 1 + 1) c hlt1 hc =
          rectGridVert rows cols a c (Nat.lt_of_lt_of_le ha hlim) hc := by congr 1
      exact graphHyperWalk_step (rows * cols) (rows * (cols - 1) + (rows - 1) * cols)
        (rectGridEndpoints rows cols) (rectGridEndpoints_no_loop rows cols) S _ _ _ _
        (hS a ha) (hS (a - 1) ha1) (Or.inr (he2.trans h1)) (Or.inl he1)
        (rectGrid_col_walk_down S c hc lim hlim hS d (a - 1) b ha1 hb (by omega))

private theorem rectGrid_col_walk {rows cols : Nat} (S : List (Fin (rows * cols)))
    (c : Nat) (hc : c < cols) (lim : Nat) (hlim : lim ≤ rows)
    (hS : ∀ (i : Nat) (hi : i < lim),
      rectGridVert rows cols i c (Nat.lt_of_lt_of_le hi hlim) hc ∈ S) :
    ∀ (a b : Nat) (ha : a < lim) (hb : b < lim),
      HyperWalk (tseitinToHypergraph (rectGridGraph rows cols)) S
        (rectGridVert rows cols a c (Nat.lt_of_lt_of_le ha hlim) hc)
        (rectGridVert rows cols b c (Nat.lt_of_lt_of_le hb hlim) hc) := fun a b ha hb => by
  by_cases hab : a ≤ b
  · exact rectGrid_col_walk_up S c hc lim hlim hS (b - a) a b ha hb (by omega)
  · exact rectGrid_col_walk_down S c hc lim hlim hS (a - b) a b ha hb (by omega)

/-- Transitivity of `HyperWalk H S`. -/
theorem HyperWalk.trans {H : FiniteHypergraph} {S : List (Fin H.numV)} {u w v : Fin H.numV}
    (h1 : HyperWalk H S u w) (h2 : HyperWalk H S w v) :
    HyperWalk H S u v := by
  induction h1 with
  | refl _ _ => exact h2
  | step a b c e ha hb hae hbe _ ih => exact HyperWalk.step a b v e ha hb hae hbe (ih h2)

/-- Symmetry of `HyperWalk H S`. -/
theorem HyperWalk.symm {H : FiniteHypergraph} {S : List (Fin H.numV)} {u v : Fin H.numV}
    (h : HyperWalk H S u v) :
    HyperWalk H S v u := by
  induction h with
  | refl a ha => exact HyperWalk.refl a ha
  | step a b c e ha hb hae hbe _ ih =>
      exact ih.trans (HyperWalk.step b a a e hb ha hbe hae (HyperWalk.refl a ha))

private theorem graphTouches_of_edge (V E : Nat) (endpoints : Fin E → Fin V × Fin V)
    (no_loop : ∀ e : Fin E, (endpoints e).1 ≠ (endpoints e).2)
    (S1 S2 : List (Fin V)) (e : Fin E) (u w : Fin V)
    (hu : u ∈ S1) (hw : w ∈ S2)
    (h1 : (endpoints e).1 = u ∨ (endpoints e).2 = u)
    (h2 : (endpoints e).1 = w ∨ (endpoints e).2 = w) :
    HyperTouches (tseitinToHypergraph ⟨V, E, endpoints, no_loop⟩) S1 S2 := by
  let H := tseitinToHypergraph ⟨V, E, endpoints, no_loop⟩
  let S1H : List (Fin H.numV) := S1
  let S2H : List (Fin H.numV) := S2
  let uH : Fin H.numV := u
  let wH : Fin H.numV := w
  let eH : Fin H.numE := e
  have h1' : H.inc eH uH = true := by
    dsimp only [H, tseitinToHypergraph]
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h1
  have h2' : H.inc eH wH = true := by
    dsimp only [H, tseitinToHypergraph]
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h2
  exact Or.inr ⟨eH, uH, wH, hu, hw, h1', h2'⟩

private def grid2BrambleCross (m r c : Nat) (hr : r < m - 1) (hc : c < m - 1) :
    List (Fin (m * m)) :=
  (List.ofFn fun j : Fin (m - 1) =>
    rectGridVert m m r j.val (Nat.lt_of_lt_of_le hr (Nat.sub_le m 1)) (by omega)) ++
  (List.ofFn fun i : Fin (m - 1) =>
    rectGridVert m m i.val c (by omega) (Nat.lt_of_lt_of_le hc (Nat.sub_le m 1)))

private def grid2BrambleBot (m : Nat) (hm : 2 ≤ m) : List (Fin (m * m)) :=
  List.ofFn fun j : Fin m => rectGridVert m m (m - 1) j.val (by omega) j.isLt

private def grid2BrambleRight (m : Nat) (hm : 2 ≤ m) : List (Fin (m * m)) :=
  List.ofFn fun i : Fin (m - 1) => rectGridVert m m i.val (m - 1) (by omega) (by omega)

private theorem grid2BrambleCross_connected (m r c : Nat) (hr : r < m - 1) (hc : c < m - 1) :
    HyperConnected (tseitinToHypergraph (grid2Graph m)) (grid2BrambleCross m r c hr hc) := by
  let S := grid2BrambleCross m r c hr hc
  have hrm : r < m := Nat.lt_of_lt_of_le hr (Nat.sub_le m 1)
  have hcm : c < m := Nat.lt_of_lt_of_le hc (Nat.sub_le m 1)
  have hrow_mem : ∀ (j : Nat) (hj : j < m - 1),
      rectGridVert m m r j hrm (by omega) ∈ S := fun j hj =>
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩)
  have hcol_mem : ∀ (i : Nat) (hi : i < m - 1),
      rectGridVert m m i c (by omega) hcm ∈ S := fun i hi =>
    List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩)
  have hcenter : ∀ x ∈ S,
      HyperWalk (tseitinToHypergraph (grid2Graph m)) S x (rectGridVert m m r c hrm hcm) := by
    intro x hx
    dsimp only [S, grid2BrambleCross] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      exact rectGrid_row_walk S r hrm (m - 1) (Nat.sub_le m 1) hrow_mem j.val c j.isLt hc
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact rectGrid_col_walk S c hcm (m - 1) (Nat.sub_le m 1) hcol_mem i.val r i.isLt hr
  refine ⟨?_, fun u hu v hv => (hcenter u hu).trans (hcenter v hv).symm⟩
  intro hnil
  have hmem := hrow_mem 0 (by omega)
  dsimp only [S] at hmem
  rw [hnil] at hmem
  cases hmem

/-- Canonical cross-plus-border bramble of order `m + 1` in the `m × m` two-dimensional grid
(`2 ≤ m`). -/
def grid2_bramble (m : Nat) (hm : 2 ≤ m) : Bramble (tseitinToHypergraph (grid2Graph m)) :=
  let k := m - 1
  let crossSets : List (List (Fin (m * m))) :=
    (prodList (List.finRange k) (List.finRange k)).map fun p =>
      grid2BrambleCross m p.1.val p.2.val p.1.isLt p.2.isLt
  let bot := grid2BrambleBot m hm
  let rgt := grid2BrambleRight m hm
  let sets : List (List (Fin (m * m))) := crossSets ++ [bot, rgt]
  let H := tseitinToHypergraph (grid2Graph m)
  let setsH : List (List (Fin H.numV)) := sets
  {
    sets := setsH
    connected := fun S hS => by
      have hS0 : S ∈ sets := hS
      dsimp only [sets] at hS0
      rcases List.mem_append.mp hS0 with hcr | hbr
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hcr
        exact grid2BrambleCross_connected m p.1.val p.2.val p.1.isLt p.2.isLt
      · rcases List.mem_cons.mp hbr with rfl | hrest
        · have hbot_mem : ∀ (j : Nat) (hj : j < m),
              rectGridVert m m (m - 1) j (by omega) hj ∈ bot := fun j hj =>
            List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩
          refine ⟨?_, fun u hu v hv => ?_⟩
          · intro hnil
            have hmem := hbot_mem 0 (by omega)
            rw [hnil] at hmem; cases hmem
          · dsimp only [bot, grid2BrambleBot] at hu hv
            obtain ⟨ju, rfl⟩ := List.mem_ofFn.mp hu
            obtain ⟨jv, rfl⟩ := List.mem_ofFn.mp hv
            exact rectGrid_row_walk bot (m - 1) (by omega) m (Nat.le_refl m)
              hbot_mem ju.val jv.val ju.isLt jv.isLt
        · obtain rfl := List.mem_singleton.mp hrest
          have hrgt_mem : ∀ (i : Nat) (hi : i < m - 1),
              rectGridVert m m i (m - 1) (by omega) (by omega) ∈ rgt := fun i hi =>
            List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
          refine ⟨?_, fun u hu v hv => ?_⟩
          · intro hnil
            have hmem := hrgt_mem 0 (by omega)
            rw [hnil] at hmem; cases hmem
          · dsimp only [rgt, grid2BrambleRight] at hu hv
            obtain ⟨iu, rfl⟩ := List.mem_ofFn.mp hu
            obtain ⟨iv, rfl⟩ := List.mem_ofFn.mp hv
            exact rectGrid_col_walk rgt (m - 1) (by omega) (m - 1) (by omega)
              hrgt_mem iu.val iv.val iu.isLt iv.isLt
    touches := fun S1 hS1 S2 hS2 => by
      have cross_bot : ∀ (r c : Nat) (hr : r < k) (hc : c < k),
          HyperTouches H (grid2BrambleCross m r c hr hc) bot := fun r c hr hc => by
        obtain ⟨he1, he2⟩ := rectGrid_vert_endpoints m m (m - 2) c (by omega) (by omega)
        have h1 : rectGridVert m m (m - 2) c (by omega) (by omega) ∈
            grid2BrambleCross m r c hr hc :=
          List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨m - 2, by omega⟩, rfl⟩)
        have h2 : rectGridVert m m (m - 2 + 1) c (by omega) (by omega) ∈ bot := by
          refine List.mem_ofFn.mpr ⟨⟨c, by omega⟩, ?_⟩
          have hs : m - 2 + 1 = m - 1 := by omega
          apply Fin.ext; dsimp only [rectGridVert]; rw [hs]
        exact graphTouches_of_edge (m * m) (m * (m - 1) + (m - 1) * m)
          (rectGridEndpoints m m) (rectGridEndpoints_no_loop m m) _ _ _ _ _
          h1 h2 (Or.inl he1) (Or.inr he2)
      have cross_rgt : ∀ (r c : Nat) (hr : r < k) (hc : c < k),
          HyperTouches H (grid2BrambleCross m r c hr hc) rgt := fun r c hr hc => by
        obtain ⟨he1, he2⟩ := rectGrid_horiz_endpoints m m r (m - 2) (by omega) (by omega)
        have h1 : rectGridVert m m r (m - 2) (by omega) (by omega) ∈
            grid2BrambleCross m r c hr hc :=
          List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨m - 2, by omega⟩, rfl⟩)
        have h2 : rectGridVert m m r (m - 2 + 1) (by omega) (by omega) ∈ rgt := by
          refine List.mem_ofFn.mpr ⟨⟨r, by omega⟩, ?_⟩
          have hs : m - 2 + 1 = m - 1 := by omega
          apply Fin.ext; dsimp only [rectGridVert]; rw [hs]
        exact graphTouches_of_edge (m * m) (m * (m - 1) + (m - 1) * m)
          (rectGridEndpoints m m) (rectGridEndpoints_no_loop m m) _ _ _ _ _
          h1 h2 (Or.inl he1) (Or.inr he2)
      have bot_rgt : HyperTouches H bot rgt := by
        obtain ⟨he1, he2⟩ := rectGrid_vert_endpoints m m (m - 2) (m - 1) (by omega) (by omega)
        have h1 : rectGridVert m m (m - 2 + 1) (m - 1) (by omega) (by omega) ∈ bot := by
          refine List.mem_ofFn.mpr ⟨⟨m - 1, by omega⟩, ?_⟩
          have hs : m - 2 + 1 = m - 1 := by omega
          apply Fin.ext; dsimp only [rectGridVert]; rw [hs]
        have h2 : rectGridVert m m (m - 2) (m - 1) (by omega) (by omega) ∈ rgt :=
          List.mem_ofFn.mpr ⟨⟨m - 2, by omega⟩, rfl⟩
        exact graphTouches_of_edge (m * m) (m * (m - 1) + (m - 1) * m)
          (rectGridEndpoints m m) (rectGridEndpoints_no_loop m m) _ _ _ _ _
          h1 h2 (Or.inr he2) (Or.inl he1)
      have sym_touches : ∀ A B : List (Fin H.numV), HyperTouches H A B → HyperTouches H B A := by
        intro A B ht
        rcases ht with ⟨v, hv1, hv2⟩ | ⟨e, u, w, hu, hw, heu, hew⟩
        · exact Or.inl ⟨v, hv2, hv1⟩
        · exact Or.inr ⟨e, w, u, hw, hu, hew, heu⟩
      have hS1' : S1 ∈ sets := hS1
      have hS2' : S2 ∈ sets := hS2
      dsimp only [sets] at hS1' hS2'
      rcases List.mem_append.mp hS1' with hcr1 | hbr1 <;>
        rcases List.mem_append.mp hS2' with hcr2 | hbr2
      · obtain ⟨p1, _, rfl⟩ := List.mem_map.mp hcr1
        obtain ⟨p2, _, rfl⟩ := List.mem_map.mp hcr2
        refine Or.inl ⟨rectGridVert m m p1.1.val p2.2.val (by omega) (by omega), ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨p2.2, rfl⟩)
        · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨p1.1, rfl⟩)
      · obtain ⟨p1, _, rfl⟩ := List.mem_map.mp hcr1
        rcases List.mem_cons.mp hbr2 with rfl | hr2
        · exact cross_bot p1.1.val p1.2.val p1.1.isLt p1.2.isLt
        · obtain rfl := List.mem_singleton.mp hr2
          exact cross_rgt p1.1.val p1.2.val p1.1.isLt p1.2.isLt
      · obtain ⟨p2, _, rfl⟩ := List.mem_map.mp hcr2
        rcases List.mem_cons.mp hbr1 with rfl | hr1
        · exact sym_touches _ _ (cross_bot p2.1.val p2.2.val p2.1.isLt p2.2.isLt)
        · obtain rfl := List.mem_singleton.mp hr1
          exact sym_touches _ _ (cross_rgt p2.1.val p2.2.val p2.1.isLt p2.2.isLt)
      · rcases List.mem_cons.mp hbr1 with rfl | hr1 <;>
          rcases List.mem_cons.mp hbr2 with rfl | hr2
        · exact Or.inl ⟨rectGridVert m m (m - 1) 0 (by omega) (by omega),
            List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩⟩
        · obtain rfl := List.mem_singleton.mp hr2
          exact bot_rgt
        · obtain rfl := List.mem_singleton.mp hr1
          exact sym_touches _ _ bot_rgt
        · obtain rfl := List.mem_singleton.mp hr1
          obtain rfl := List.mem_singleton.mp hr2
          exact Or.inl ⟨rectGridVert m m 0 (m - 1) (by omega) (by omega),
            List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩⟩
  }

private theorem grid2_bramble_card_helper (m : Nat) (hm : 2 ≤ m) (X0 : List (Fin (m * m)))
    (jb : Fin m) (ir : Fin (m - 1))
    (hjb : rectGridVert m m (m - 1) jb.val (by omega) jb.isLt ∈ X0)
    (hir : rectGridVert m m ir.val (m - 1) (by omega) (by omega) ∈ X0)
    (f : Fin (m - 1) → Fin (m - 1) × Fin (m - 1))
    (hf_mem : ∀ a : Fin (m - 1),
      rectGridVert m m (f a).1.val (f a).2.val
        (Nat.lt_of_lt_of_le (f a).1.isLt (Nat.sub_le m 1))
        (Nat.lt_of_lt_of_le (f a).2.isLt (Nat.sub_le m 1)) ∈ X0)
    (hf_inj : ∀ a1 a2 : Fin (m - 1), (f a1).1 = (f a2).1 → (f a1).2 = (f a2).2 → a1 = a2) :
    m + 1 ≤ (dedupLits X0).length := by
  let k := m - 1
  let vb := rectGridVert m m (m - 1) jb.val (by omega) jb.isLt
  let vr := rectGridVert m m ir.val (m - 1) (by omega) (by omega)
  let φ : Fin (k + 2) → Fin (m * m) := fun a =>
    if ha : a.val < k then
      let p := f ⟨a.val, ha⟩
      rectGridVert m m p.1.val p.2.val
        (Nat.lt_of_lt_of_le p.1.isLt (Nat.sub_le m 1))
        (Nat.lt_of_lt_of_le p.2.isLt (Nat.sub_le m 1))
    else if a.val = k then vb else vr
  have hφ_mem : ∀ a ∈ List.finRange (k + 2), φ a ∈ dedupLits X0 := fun a _ => by
    dsimp only [φ]
    by_cases ha : a.val < k
    · rw [dite_eq_left ha]
      exact mem_dedupLits.mpr (hf_mem ⟨a.val, ha⟩)
    · rw [dite_eq_right ha]
      by_cases hka : a.val = k
      · rw [ite_eq_left hka]; exact mem_dedupLits.mpr hjb
      · rw [ite_eq_right hka]; exact mem_dedupLits.mpr hir
  have hφ_inj : ∀ a1 ∈ List.finRange (k + 2), ∀ a2 ∈ List.finRange (k + 2),
      φ a1 = φ a2 → a1 = a2 := fun a1 _ a2 _ heq => by
    dsimp only [φ] at heq
    by_cases h1 : a1.val < k <;> by_cases h2 : a2.val < k
    · rw [dite_eq_left h1, dite_eq_left h2] at heq
      obtain ⟨hr, hc⟩ := rectGridVert_inj heq
      have heq' := hf_inj ⟨a1.val, h1⟩ ⟨a2.val, h2⟩ (Fin.ext hr) (Fin.ext hc)
      exact Fin.ext (@congrArg (Fin k) Nat ⟨a1.val, h1⟩ ⟨a2.val, h2⟩ Fin.val heq')
    · rw [dite_eq_left h1, dite_eq_right h2] at heq
      by_cases h2k : a2.val = k
      · rw [ite_eq_left h2k] at heq
        obtain ⟨hr, _⟩ := rectGridVert_inj heq
        have := (f ⟨a1.val, h1⟩).1.isLt
        omega
      · rw [ite_eq_right h2k] at heq
        obtain ⟨_, hc⟩ := rectGridVert_inj heq
        have := (f ⟨a1.val, h1⟩).2.isLt
        omega
    · rw [dite_eq_right h1, dite_eq_left h2] at heq
      by_cases h1k : a1.val = k
      · rw [ite_eq_left h1k] at heq
        obtain ⟨hr, _⟩ := rectGridVert_inj heq
        have := (f ⟨a2.val, h2⟩).1.isLt
        omega
      · rw [ite_eq_right h1k] at heq
        obtain ⟨_, hc⟩ := rectGridVert_inj heq
        have := (f ⟨a2.val, h2⟩).2.isLt
        omega
    · rw [dite_eq_right h1, dite_eq_right h2] at heq
      by_cases h1k : a1.val = k <;> by_cases h2k : a2.val = k
      · exact Fin.ext (by omega)
      · rw [ite_eq_left h1k, ite_eq_right h2k] at heq
        obtain ⟨hr, _⟩ := rectGridVert_inj heq
        have := ir.isLt
        omega
      · rw [ite_eq_right h1k, ite_eq_left h2k] at heq
        obtain ⟨hr, _⟩ := rectGridVert_inj heq
        have := ir.isLt
        omega
      · exact Fin.ext (by omega)
  have hle := list_inj_length_le (List.finRange (k + 2)) (dedupLits X0)
    (List.nodup_finRange _) φ hφ_mem hφ_inj
  rw [List.length_finRange] at hle
  omega

/-- Canonical `grid2_bramble m` has order at least `m + 1`. -/
theorem grid2_bramble_order (m : Nat) (hm : 2 ≤ m) :
    (grid2_bramble m hm).HasOrderAtLeast (m + 1) := by
  intro X hhits
  let X0 : List (Fin (m * m)) := X
  let k := m - 1
  have hbot_mem : grid2BrambleBot m hm ∈ (grid2_bramble m hm).sets :=
    List.mem_append_right _ List.mem_cons_self
  have hrgt_mem : grid2BrambleRight m hm ∈ (grid2_bramble m hm).sets :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨vb, hvb_mem, hvb_X⟩ := hhits (grid2BrambleBot m hm) hbot_mem
  obtain ⟨jb, hjb_eq⟩ := List.mem_ofFn.mp hvb_mem
  have hjb : rectGridVert m m (m - 1) jb.val (by omega) jb.isLt ∈ X0 := hjb_eq ▸ hvb_X
  obtain ⟨vr, hvr_mem, hvr_X⟩ := hhits (grid2BrambleRight m hm) hrgt_mem
  obtain ⟨ir, hir_eq⟩ := List.mem_ofFn.mp hvr_mem
  have hir : rectGridVert m m ir.val (m - 1) (by omega) (by omega) ∈ X0 := hir_eq ▸ hvr_X
  have hcross_mem : ∀ r c : Fin k, grid2BrambleCross m r.val c.val r.isLt c.isLt ∈
      (grid2_bramble m hm).sets := fun r c =>
    List.mem_append_left _ (List.mem_map.mpr ⟨(r, c), mem_prodList.mpr
      ⟨List.mem_finRange r, List.mem_finRange c⟩, rfl⟩)
  have hcard_eq : bagCard X = (dedupLits X0).length := rfl
  rw [hcard_eq]
  by_cases hrow : ∀ r : Fin k, ∃ j : Fin k,
      rectGridVert m m r.val j.val (by omega) (by omega) ∈ X0
  · exact grid2_bramble_card_helper m hm X0 jb ir hjb hir
      (fun a => (a, Classical.choose (hrow a)))
      (fun a => Classical.choose_spec (hrow a))
      (fun _ _ h _ => h)
  · have hno : ∃ r0 : Fin k, ∀ j : Fin k,
        rectGridVert m m r0.val j.val (by omega) (by omega) ∉ X0 := by
      by_contra hcon
      apply hrow
      intro r
      by_contra hr0
      exact hcon ⟨r, fun j hj => hr0 ⟨j, hj⟩⟩
    obtain ⟨r0, hr0⟩ := hno
    have hcol : ∀ c : Fin k, ∃ i : Fin k,
        rectGridVert m m i.val c.val (by omega) (by omega) ∈ X0 := fun c => by
      obtain ⟨v, hv_mem, hv_X⟩ := hhits (grid2BrambleCross m r0.val c.val r0.isLt c.isLt)
        (hcross_mem r0 c)
      dsimp only [grid2BrambleCross] at hv_mem
      rcases List.mem_append.mp hv_mem with hr_m | hc_m
      · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hr_m
        exact False.elim (hr0 j (hj ▸ hv_X))
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc_m
        exact ⟨i, hi ▸ hv_X⟩
    exact grid2_bramble_card_helper m hm X0 jb ir hjb hir
      (fun a => (Classical.choose (hcol a), a))
      (fun a => Classical.choose_spec (hcol a))
      (fun _ _ _ h => h)

/-- **Exact treewidth of the `m × m` two-dimensional grid (`tw = m` for `m ≥ 2`):** -/
theorem grid2Graph_tw_exact (m : Nat) (hm : 2 ≤ m) :
    treeWidth (tseitinToHypergraph (grid2Graph m)) = m := by
  have hle : treeWidth (tseitinToHypergraph (grid2Graph m)) ≤ m :=
    treeWidth_le_of_hasTreeWidth (grid2Graph_tw_le m)
  have hge : m + 1 ≤ treeWidth (tseitinToHypergraph (grid2Graph m)) + 1 :=
    bramble_hitting_le_tw_plus_one (grid2_bramble_order m hm)
      (hasTreeWidth_treeWidth (tseitinToHypergraph (grid2Graph m)))
  omega

/-- **Branchwidth sandwich for the `m × m` grid (`2 ≤ m`):**
`2 * (m + 1) ≤ 3 * bw(G_m)` and `bw(G_m) ≤ m + 1`. -/
theorem grid2Graph_bw_bounds (m : Nat) (hm : 2 ≤ m) :
    2 * (m + 1) ≤ 3 * branchWidth (tseitinToHypergraph (grid2Graph m)) ∧
    branchWidth (tseitinToHypergraph (grid2Graph m)) ≤ m + 1 := by
  let H := tseitinToHypergraph (grid2Graph m)
  have hup : branchWidth H ≤ m + 1 :=
    branchWidth_le_of_hasBranchWidth (bw_le_tw_plus_one (grid2Graph_tw_le m))
  have htw_bw : HasTreeWidth H (max 1 (3 * branchWidth H / 2 - 1)) :=
    graph_tw_le_three_halves_bw (grid2Graph m) (hasBranchWidth_branchWidth H)
  have hle_tw := treeWidth_le_of_hasTreeWidth htw_bw
  rw [grid2Graph_tw_exact m hm] at hle_tw
  have hdiv_ge : m + 1 ≤ 3 * branchWidth H / 2 := by omega
  have hmul : 2 * (m + 1) ≤ 2 * (3 * branchWidth H / 2) := Nat.mul_le_mul_left 2 hdiv_ge
  have hdiv_le : 2 * (3 * branchWidth H / 2) ≤ 3 * branchWidth H := by omega
  exact ⟨Nat.le_trans hmul hdiv_le, hup⟩

private theorem grid3_pair_lt {m a b : Nat} (ha : a < m) (hb : b < m) : a * m + b < m * m := by
  have h1 : a * m + b < a * m + m := Nat.add_lt_add_left hb _
  have h2 : a * m + m = (a + 1) * m := (Nat.succ_mul a m).symm
  have h3 : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m ha
  omega

private theorem grid3_block_lt {m t a b : Nat} (ht : t < m - 1) (ha : a < m) (hb : b < m) :
    t * (m * m) + (a * m + b) < (m - 1) * (m * m) := by
  have h1 : t * (m * m) + (a * m + b) < t * (m * m) + m * m :=
    Nat.add_lt_add_left (grid3_pair_lt ha hb) _
  have h2 : t * (m * m) + m * m = (t + 1) * (m * m) := (Nat.succ_mul t (m * m)).symm
  have h3 : (t + 1) * (m * m) ≤ (m - 1) * (m * m) := Nat.mul_le_mul_right (m * m) ht
  omega

/-- Vertex `(x, y, z)` in the `m × m × m` three-dimensional grid graph `grid3Graph m`. -/
def grid3Vert (m x y z : Nat) (hx : x < m) (hy : y < m) (hz : z < m) : Fin (m * m * m) :=
  rectGridVert (m * m) m (y * m + z) x (grid3_pair_lt hy hz) hx

private theorem grid3Vert_inj {m x1 y1 z1 x2 y2 z2 : Nat}
    {hx1 : x1 < m} {hy1 : y1 < m} {hz1 : z1 < m}
    {hx2 : x2 < m} {hy2 : y2 < m} {hz2 : z2 < m}
    (heq : grid3Vert m x1 y1 z1 hx1 hy1 hz1 = grid3Vert m x2 y2 z2 hx2 hy2 hz2) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
  obtain ⟨hyz, hx⟩ := rectGridVert_inj heq
  have hy : y1 = y2 :=
    (div_mul_add_eq y1 z1 m hz1).symm.trans
      ((congrArg (· / m) hyz).trans (div_mul_add_eq y2 z2 m hz2))
  have hz : z1 = z2 :=
    (mod_mul_add_eq y1 z1 m hz1).symm.trans
      ((congrArg (· % m) hyz).trans (mod_mul_add_eq y2 z2 m hz2))
  exact ⟨hx, hy, hz⟩

private theorem grid3_edge_bounds {m t : Nat} (ht : t < (m - 1) * (m * m)) :
    0 < m ∧ 0 < m * m ∧ t / (m * m) + 1 < m ∧
      (t % (m * m)) / m < m ∧ (t % (m * m)) % m < m := by
  have hm_sub : 0 < m - 1 := by
    by_contra h0
    have hz : m - 1 = 0 := by omega
    have hlt := Nat.lt_of_lt_of_eq ht (by rw [hz, Nat.zero_mul])
    exact Nat.not_lt_zero _ hlt
  have hm : 0 < m := by omega
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have h1 : t / (m * m) < m - 1 := div_lt_of_lt_mul_right ht
  have hrem : t % (m * m) < m * m := Nat.mod_lt _ hm2
  have h2 : (t % (m * m)) / m < m := div_lt_of_lt_mul_right hrem
  have h3 : (t % (m * m)) % m < m := Nat.mod_lt _ hm
  exact ⟨hm, hm2, by omega, h2, h3⟩

/-- Endpoint map for `grid3Graph m`. -/
def grid3Endpoints (m : Nat) (e : Fin (3 * ((m - 1) * (m * m)))) :
    Fin (m * m * m) × Fin (m * m * m) :=
  let block := (m - 1) * (m * m)
  if h1 : e.val < block then
    have hb := grid3_edge_bounds h1
    let x := e.val / (m * m)
    let rem := e.val % (m * m)
    let y := rem / m
    let z := rem % m
    (grid3Vert m x y z (by dsimp only [x]; omega) hb.2.2.2.1 hb.2.2.2.2,
     grid3Vert m (x + 1) y z hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2)
  else if h2 : e.val < 2 * block then
    have hlt : e.val - block < block := by omega
    have hb := grid3_edge_bounds hlt
    let y := (e.val - block) / (m * m)
    let rem := (e.val - block) % (m * m)
    let x := rem / m
    let z := rem % m
    (grid3Vert m x y z hb.2.2.2.1 (by dsimp only [y]; omega) hb.2.2.2.2,
     grid3Vert m x (y + 1) z hb.2.2.2.1 hb.2.2.1 hb.2.2.2.2)
  else
    have hlt : e.val - 2 * block < block := by have := e.isLt; dsimp only [block]; omega
    have hb := grid3_edge_bounds hlt
    let z := (e.val - 2 * block) / (m * m)
    let rem := (e.val - 2 * block) % (m * m)
    let x := rem / m
    let y := rem % m
    (grid3Vert m x y z hb.2.2.2.1 hb.2.2.2.2 (by dsimp only [z]; omega),
     grid3Vert m x y (z + 1) hb.2.2.2.1 hb.2.2.2.2 hb.2.2.1)

private theorem grid3Endpoints_no_loop (m : Nat) (e : Fin (3 * ((m - 1) * (m * m)))) :
    (grid3Endpoints m e).1 ≠ (grid3Endpoints m e).2 := by
  dsimp only [grid3Endpoints]
  split_ifs with h1 h2
  · intro heq; dsimp only at heq; obtain ⟨hx, _⟩ := grid3Vert_inj heq; omega
  · intro heq; dsimp only at heq; obtain ⟨_, hy, _⟩ := grid3Vert_inj heq; omega
  · intro heq; dsimp only at heq; obtain ⟨_, _, hz⟩ := grid3Vert_inj heq; omega

/-- Three-dimensional `m × m × m` grid graph on `m^3` vertices with axis-aligned edges along
all three coordinate axes. -/
def grid3Graph (m : Nat) : TseitinGraph :=
  ⟨m * m * m, 3 * ((m - 1) * (m * m)), grid3Endpoints m, grid3Endpoints_no_loop m⟩

/-- Three-dimensional `m × m × m` grid has treewidth at most `m * m`. -/
theorem grid3Graph_tw_le (m : Nat) :
    HasTreeWidth (tseitinToHypergraph (grid3Graph m)) (m * m) := by
  by_cases hm0 : m = 0
  · subst hm0
    exact hasTreeWidth_of_mkChain (0 * 0 * 0) (3 * ((0 - 1) * (0 * 0)))
      (grid3Endpoints 0) (grid3Endpoints_no_loop 0) (0 * 0) []
      (fun _ h => by cases h)
      (fun v => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq v.isLt (by simp))))
      (fun e => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.isLt (by simp))))
      (fun v => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq v.isLt (by simp))))
  · by_cases hm1 : m = 1
    · subst hm1
      let allV : List (Fin (1 * 1 * 1)) := List.finRange (1 * 1 * 1)
      refine hasTreeWidth_of_mkChain (1 * 1 * 1) (3 * ((1 - 1) * (1 * 1)))
        (grid3Endpoints 1) (grid3Endpoints_no_loop 1) (1 * 1) [allV] ?_ ?_ ?_ ?_
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact Nat.le_trans (length_dedupLits_le allV) (by simp [allV])
      · intro v
        exact ⟨allV, List.mem_cons_self, List.mem_finRange _⟩
      · intro e
        exfalso; have := e.isLt; simp at this
      · intro v
        refine ⟨0, 0, fun j hj => ?_⟩
        simp only [List.length_singleton] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp [allV]
    · have hm2 : 2 ≤ m := by omega
      have hm_pos : 0 < m := by omega
      let rows := m * m
      let cols := m
      have hrows : 0 < rows := Nat.mul_pos hm_pos hm_pos
      let total : Nat := (cols - 1) * rows
      let bags : List (List (Fin (m * m * m))) := List.ofFn fun j : Fin total =>
        let c' := j.val / rows
        let r' := j.val % rows
        have hjlt : j.val < (cols - 1) * rows := j.isLt
        have hc'1 : c' + 1 < cols := by
          have hc' : c' < cols - 1 := div_lt_of_lt_mul_right hjlt
          omega
        rectGridBag rows cols c' r' hc'1 (Nat.mod_lt _ hrows)
      refine hasTreeWidth_of_mkChain (m * m * m) (3 * ((m - 1) * (m * m)))
        (grid3Endpoints m) (grid3Endpoints_no_loop m) (m * m) bags ?_ ?_ ?_ ?_
      · intro b hb
        rw [List.mem_ofFn] at hb
        obtain ⟨j, rfl⟩ := hb
        exact Nat.le_trans (length_dedupLits_le _) (by rw [rectGridBag_length])
      · intro v
        obtain ⟨hr, hc, hv_eq⟩ := rectGrid_vert_decode rows cols hm_pos v
        rw [hv_eq]
        let r := v.val / cols
        let c := v.val % cols
        by_cases hcm : c + 1 < cols
        · let j : Fin total := ⟨c * rows + r, by
            have h1 : c * rows + r < c * rows + rows := Nat.add_lt_add_left hr _
            have h2 : c * rows + rows = (c + 1) * rows := (Nat.succ_mul c rows).symm
            have h3 : (c + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
            omega⟩
          refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
          simp only [bags, List.getElem_ofFn]
          have hdiv : j.val / rows = c := div_mul_add_eq c r rows hr
          have hmod : j.val % rows = r := mod_mul_add_eq c r rows hr
          rw [mem_rectGridBag_iff, hdiv, hmod]
          exact Or.inl ⟨rfl, Nat.le_refl _⟩
        · let c' := cols - 2
          let j : Fin total := ⟨c' * rows + r, by
            have h1 : c' * rows + r < c' * rows + rows := Nat.add_lt_add_left hr _
            have h2 : c' * rows + rows = (c' + 1) * rows := (Nat.succ_mul c' rows).symm
            have h3 : (c' + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
            omega⟩
          refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
          simp only [bags, List.getElem_ofFn]
          have hdiv : j.val / rows = c' := div_mul_add_eq c' r rows hr
          have hmod : j.val % rows = r := mod_mul_add_eq c' r rows hr
          rw [mem_rectGridBag_iff, hdiv, hmod]
          exact Or.inr ⟨by dsimp only [c']; omega, Nat.le_refl _⟩
      · intro e
        have mem_col_same : ∀ (x idx1 idx2 : Nat) (hx : x < m) (hi1 : idx1 < rows) (hi2 : idx2 < rows),
            ∃ b ∈ bags,
              rectGridVert rows cols idx1 x hi1 hx ∈ b ∧
              rectGridVert rows cols idx2 x hi2 hx ∈ b := by
          intro x idx1 idx2 hx hi1 hi2
          by_cases hxm : x + 1 < cols
          · let j : Fin total := ⟨x * rows, by
              have h3 : (x + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
              have h2 : x * rows < (x + 1) * rows := by rw [Nat.succ_mul]; omega
              omega⟩
            refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
            simp only [bags, List.getElem_ofFn]
            have hdiv : j.val / rows = x := by
              dsimp only [j]; simpa only [Nat.add_zero] using div_mul_add_eq x 0 rows hrows
            have hmod : j.val % rows = 0 := by
              dsimp only [j]; simpa only [Nat.add_zero] using mod_mul_add_eq x 0 rows hrows
            constructor
            · rw [mem_rectGridBag_iff, hdiv, hmod]; exact Or.inl ⟨rfl, Nat.zero_le _⟩
            · rw [mem_rectGridBag_iff, hdiv, hmod]; exact Or.inl ⟨rfl, Nat.zero_le _⟩
          · let c' := cols - 2
            let j : Fin total := ⟨c' * rows + (rows - 1), by
              have h1 : c' * rows + (rows - 1) < c' * rows + rows := Nat.add_lt_add_left (by omega) _
              have h2 : c' * rows + rows = (c' + 1) * rows := (Nat.succ_mul c' rows).symm
              have h3 : (c' + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
              omega⟩
            refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
            simp only [bags, List.getElem_ofFn]
            have hdiv : j.val / rows = c' := div_mul_add_eq c' (rows - 1) rows (by omega)
            have hmod : j.val % rows = rows - 1 := mod_mul_add_eq c' (rows - 1) rows (by omega)
            constructor
            · rw [mem_rectGridBag_iff, hdiv, hmod]
              exact Or.inr ⟨by dsimp only [c']; omega, by omega⟩
            · rw [mem_rectGridBag_iff, hdiv, hmod]
              exact Or.inr ⟨by dsimp only [c']; omega, by omega⟩
        dsimp only [grid3Endpoints]
        split_ifs with he1 he2
        · let x := e.val / (m * m)
          let idx := e.val % (m * m)
          have hb := grid3_edge_bounds he1
          have hx : x < cols - 1 := div_lt_of_lt_mul_right he1
          have hidx : idx < rows := Nat.mod_lt _ hrows
          let j : Fin total := ⟨x * rows + idx, by
            have h1 : x * rows + idx < x * rows + rows := Nat.add_lt_add_left hidx _
            have h2 : x * rows + rows = (x + 1) * rows := (Nat.succ_mul x rows).symm
            have h3 : (x + 1) * rows ≤ (cols - 1) * rows := Nat.mul_le_mul_right rows (by omega)
            omega⟩
          refine ⟨bags[j.val]'(by simp [bags]), List.getElem_mem _, ?_⟩
          simp only [bags, List.getElem_ofFn]
          have hdiv : j.val / rows = x := div_mul_add_eq x idx rows hidx
          have hmod : j.val % rows = idx := mod_mul_add_eq x idx rows hidx
          have hid_eq : (idx / m) * m + idx % m = idx := Nat.div_add_mod' idx m
          dsimp only [grid3Vert]
          constructor
          · rw [mem_rectGridBag_iff, hdiv, hmod]
            exact Or.inl ⟨rfl, Nat.le_of_eq hid_eq.symm⟩
          · rw [mem_rectGridBag_iff, hdiv, hmod]
            exact Or.inr ⟨rfl, Nat.le_of_eq hid_eq⟩
        · have hsub_lt : e.val - (m - 1) * (m * m) < (m - 1) * (m * m) := by omega
          have hb := grid3_edge_bounds hsub_lt
          let rem := (e.val - (m - 1) * (m * m)) % (m * m)
          let t := (e.val - (m - 1) * (m * m)) / (m * m)
          exact mem_col_same (rem / m) (t * m + rem % m) ((t + 1) * m + rem % m)
            hb.2.2.2.1 (grid3_pair_lt (by omega) hb.2.2.2.2)
            (grid3_pair_lt hb.2.2.1 hb.2.2.2.2)
        · have hsub_lt : e.val - 2 * ((m - 1) * (m * m)) < (m - 1) * (m * m) := by
            have := e.isLt; omega
          have hb := grid3_edge_bounds hsub_lt
          let rem := (e.val - 2 * ((m - 1) * (m * m))) % (m * m)
          let t := (e.val - 2 * ((m - 1) * (m * m))) / (m * m)
          exact mem_col_same (rem / m) ((rem % m) * m + t) ((rem % m) * m + (t + 1))
            hb.2.2.2.1 (grid3_pair_lt hb.2.2.2.2 (by omega))
            (grid3_pair_lt hb.2.2.2.2 hb.2.2.1)
      · intro v
        obtain ⟨hr, hc, hv_eq⟩ := rectGrid_vert_decode rows cols hm_pos v
        let r := v.val / cols
        let c := v.val % cols
        let lo := if c = 0 then 0 else (c - 1) * rows + r
        let hi := if c + 1 = cols then (cols - 1) * rows - 1 else c * rows + r
        refine ⟨lo, hi, fun j hj => ?_⟩
        simp only [bags, List.length_ofFn] at hj
        dsimp only [total] at hj
        simp only [bags, List.getElem_ofFn]
        rw [hv_eq, mem_rectGridBag_iff]
        exact rectGrid_interval_iff rows cols r c j hrows hm2 hr hc hj

private theorem fin_filter_split_len {N : Nat} (p : Fin N → Bool) :
    ∀ xs : List (Fin N), (xs.filter p).length + (xs.filter fun v => !p v).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := fin_filter_split_len p xs
      cases hx : p x <;> simp [List.filter_cons, hx] <;> omega

private theorem finRange_compl_length (N : Nat) (S : List (Fin N)) (hnd : S.Nodup) :
    S.length + ((List.finRange N).filter fun v => !memBool v S).length = N := by
  let S_in := (List.finRange N).filter fun v => memBool v S
  have h1 : S_in.length ≤ S.length :=
    list_inj_length_le S_in S ((List.nodup_finRange N).filter _) id
      (fun v hv => memBool_eq_true_iff.mp (List.mem_filter.mp hv).2) (fun _ _ _ _ h => h)
  have h2 : S.length ≤ S_in.length := list_inj_length_le S S_in hnd id
    (fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, memBool_eq_true_iff.mpr hv⟩)
    (fun _ _ _ _ h => h)
  have hlen : S_in.length = S.length := Nat.le_antisymm h1 h2
  have hsum : S_in.length + ((List.finRange N).filter fun v => !memBool v S).length = N := by
    have hs := fin_filter_split_len (fun v => memBool v S) (List.finRange N)
    rw [List.length_finRange] at hs
    exact hs
  omega

private theorem exists_crossing_1d_up (m : Nat) (P : Fin m → Bool) :
    ∀ (d a b : Nat) (ha : a < m) (hb : b < m), b = a + d →
      P ⟨a, ha⟩ = true → P ⟨b, hb⟩ = false →
      ∃ t : Fin (m - 1), P ⟨t.val, by omega⟩ != P ⟨t.val + 1, by omega⟩
  | 0, a, b, ha, hb, heq, hpa, hpb => by
      have : a = b := by omega
      subst this
      rw [hpa] at hpb
      cases hpb
  | d + 1, a, b, ha, hb, heq, hpa, hpb => by
      have ha1 : a + 1 < m := by omega
      cases hp1 : P ⟨a + 1, ha1⟩ with
      | false =>
          refine ⟨⟨a, by omega⟩, ?_⟩
          simp [hpa, hp1]
      | true =>
          exact exists_crossing_1d_up m P d (a + 1) b ha1 hb (by omega) hp1 hpb

private theorem exists_crossing_1d_down (m : Nat) (P : Fin m → Bool) :
    ∀ (d a b : Nat) (ha : a < m) (hb : b < m), a = b + d →
      P ⟨a, ha⟩ = true → P ⟨b, hb⟩ = false →
      ∃ t : Fin (m - 1), P ⟨t.val, by omega⟩ != P ⟨t.val + 1, by omega⟩
  | 0, a, b, ha, hb, heq, hpa, hpb => by
      have : a = b := by omega
      subst this
      rw [hpa] at hpb
      cases hpb
  | d + 1, a, b, ha, hb, heq, hpa, hpb => by
      have ha1 : a - 1 < m := by omega
      cases hp1 : P ⟨a - 1, ha1⟩ with
      | false =>
          refine ⟨⟨a - 1, by omega⟩, ?_⟩
          have hae : a - 1 + 1 = a := by omega
          have heq_fin : (⟨a - 1 + 1, by omega⟩ : Fin m) = ⟨a, ha⟩ := Fin.ext hae
          simp [hp1, heq_fin, hpa]
      | true =>
          exact exists_crossing_1d_down m P d (a - 1) b ha1 hb (by omega) hp1 hpb

private def findCrossing1D (m : Nat) (P : Fin m → Bool) : Option (Fin (m - 1)) :=
  (List.finRange (m - 1)).find? fun t => P ⟨t.val, by omega⟩ != P ⟨t.val + 1, by omega⟩

private theorem findCrossing1D_spec (m : Nat) (P : Fin m → Bool) (a b : Nat)
    (ha : a < m) (hb : b < m) (hpa : P ⟨a, ha⟩ = true) (hpb : P ⟨b, hb⟩ = false) :
    ∃ t : Fin (m - 1), findCrossing1D m P = some t ∧
      P ⟨t.val, by omega⟩ ≠ P ⟨t.val + 1, by omega⟩ := by
  have hex : ∃ t : Fin (m - 1), P ⟨t.val, by omega⟩ != P ⟨t.val + 1, by omega⟩ := by
    by_cases hab : a ≤ b
    · exact exists_crossing_1d_up m P (b - a) a b ha hb (by omega) hpa hpb
    · exact exists_crossing_1d_down m P (a - b) a b ha hb (by omega) hpa hpb
  cases hfind : findCrossing1D m P with
  | none =>
      exfalso
      obtain ⟨t, ht⟩ := hex
      have hnone := List.find?_eq_none.mp hfind t (List.mem_finRange t)
      rw [ht] at hnone
      exact False.elim (hnone rfl)
  | some t =>
      have hsome := List.find?_some hfind
      refine ⟨t, rfl, ?_⟩
      intro heq
      rw [heq] at hsome
      simp at hsome

private def grid3CrossEdge (axis : Fin 3) (m t a b : Nat)
    (ht : t < m - 1) (ha : a < m) (hb : b < m) : Fin (3 * ((m - 1) * (m * m))) :=
  ⟨axis.val * ((m - 1) * (m * m)) + (t * (m * m) + (a * m + b)), by
    have hlt := grid3_block_lt ht ha hb
    have hax : axis.val ≤ 2 := by omega
    have hmul : axis.val * ((m - 1) * (m * m)) ≤ 2 * ((m - 1) * (m * m)) :=
      Nat.mul_le_mul_right _ hax
    omega⟩

private theorem grid3CrossEdge_endpoints (axis : Fin 3) (m t a b : Nat)
    (ht : t < m - 1) (ha : a < m) (hb : b < m) :
    let e := grid3CrossEdge axis m t a b ht ha hb
    match axis with
    | ⟨0, _⟩ => (grid3Endpoints m e).1 = grid3Vert m t a b (by omega) ha hb ∧
                (grid3Endpoints m e).2 = grid3Vert m (t + 1) a b (by omega) ha hb
    | ⟨1, _⟩ => (grid3Endpoints m e).1 = grid3Vert m a t b ha (by omega) hb ∧
                (grid3Endpoints m e).2 = grid3Vert m a (t + 1) b ha (by omega) hb
    | ⟨2, _⟩ => (grid3Endpoints m e).1 = grid3Vert m a b t ha hb (by omega) ∧
                (grid3Endpoints m e).2 = grid3Vert m a b (t + 1) ha hb (by omega) := by
  have h1 := grid3_pair_lt ha hb
  have hblk := grid3_block_lt ht ha hb
  rcases axis with ⟨_ | _ | _ | k, hk⟩
  · intro e
    have he_lt : e.val < (m - 1) * (m * m) := by dsimp only [e, grid3CrossEdge]; omega
    have hrem : e.val % (m * m) = a * m + b := by
      dsimp only [e, grid3CrossEdge]; simpa using mod_mul_add_eq t (a * m + b) (m * m) h1
    have hdiv_t : e.val / (m * m) = t := by
      dsimp only [e, grid3CrossEdge]; simpa using div_mul_add_eq t (a * m + b) (m * m) h1
    have hdiv_a : (e.val % (m * m)) / m = a := by rw [hrem]; exact div_mul_add_eq a b m hb
    have hmod_b : (e.val % (m * m)) % m = b := by rw [hrem]; exact mod_mul_add_eq a b m hb
    constructor <;> (dsimp only [grid3Endpoints]; rw [dite_eq_left he_lt]; apply Fin.ext
                     dsimp only [grid3Vert, rectGridVert]; rw [hdiv_t, hdiv_a, hmod_b])
  · intro e
    have hnot1 : ¬ e.val < (m - 1) * (m * m) := by dsimp only [e, grid3CrossEdge]; omega
    have hlt2 : e.val < 2 * ((m - 1) * (m * m)) := by dsimp only [e, grid3CrossEdge]; omega
    have hsub : e.val - (m - 1) * (m * m) = t * (m * m) + (a * m + b) := by
      dsimp only [e, grid3CrossEdge]; omega
    have hrem : (e.val - (m - 1) * (m * m)) % (m * m) = a * m + b := by
      rw [hsub]; exact mod_mul_add_eq t (a * m + b) (m * m) h1
    have hdiv_t : (e.val - (m - 1) * (m * m)) / (m * m) = t := by
      rw [hsub]; exact div_mul_add_eq t (a * m + b) (m * m) h1
    have hdiv_a : ((e.val - (m - 1) * (m * m)) % (m * m)) / m = a := by
      rw [hrem]; exact div_mul_add_eq a b m hb
    have hmod_b : ((e.val - (m - 1) * (m * m)) % (m * m)) % m = b := by
      rw [hrem]; exact mod_mul_add_eq a b m hb
    constructor <;> (dsimp only [grid3Endpoints]; rw [dite_eq_right hnot1, dite_eq_left hlt2]
                     apply Fin.ext; dsimp only [grid3Vert, rectGridVert]; rw [hdiv_t, hdiv_a, hmod_b])
  · intro e
    have hnot1 : ¬ e.val < (m - 1) * (m * m) := by dsimp only [e, grid3CrossEdge]; omega
    have hnot2 : ¬ e.val < 2 * ((m - 1) * (m * m)) := by dsimp only [e, grid3CrossEdge]; omega
    have hsub : e.val - 2 * ((m - 1) * (m * m)) = t * (m * m) + (a * m + b) := by
      dsimp only [e, grid3CrossEdge]; omega
    have hrem : (e.val - 2 * ((m - 1) * (m * m))) % (m * m) = a * m + b := by
      rw [hsub]; exact mod_mul_add_eq t (a * m + b) (m * m) h1
    have hdiv_t : (e.val - 2 * ((m - 1) * (m * m))) / (m * m) = t := by
      rw [hsub]; exact div_mul_add_eq t (a * m + b) (m * m) h1
    have hdiv_a : ((e.val - 2 * ((m - 1) * (m * m))) % (m * m)) / m = a := by
      rw [hrem]; exact div_mul_add_eq a b m hb
    have hmod_b : ((e.val - 2 * ((m - 1) * (m * m))) % (m * m)) % m = b := by
      rw [hrem]; exact mod_mul_add_eq a b m hb
    constructor <;> (dsimp only [grid3Endpoints]; rw [dite_eq_right hnot1, dite_eq_right hnot2]
                     apply Fin.ext; dsimp only [grid3Vert, rectGridVert]; rw [hdiv_t, hdiv_a, hmod_b])
  · exact absurd hk (by omega)

private def decodeGrid3Cut (m : Nat) :
    Fin (3 * ((m - 1) * (m * m))) × Fin m × Fin m × Fin m × Fin m →
      Fin (m * m * m) × Fin (m * m * m)
  | (e, p1, p2, p3, p4) =>
      let block := (m - 1) * (m * m)
      if h1 : e.val < block then
        have hb := grid3_edge_bounds h1
        let rem := e.val % (m * m)
        (grid3Vert m p1.val (rem / m) (rem % m) p1.isLt hb.2.2.2.1 hb.2.2.2.2,
         grid3Vert m p2.val p3.val p4.val p2.isLt p3.isLt p4.isLt)
      else if h2 : e.val < 2 * block then
        have hlt : e.val - block < block := by omega
        have hb := grid3_edge_bounds hlt
        let rem := (e.val - block) % (m * m)
        (grid3Vert m p1.val p2.val (rem % m) p1.isLt p2.isLt hb.2.2.2.2,
         grid3Vert m (rem / m) p3.val p4.val hb.2.2.2.1 p3.isLt p4.isLt)
      else
        have hlt : e.val - 2 * block < block := by have := e.isLt; dsimp only [block]; omega
        have hb := grid3_edge_bounds hlt
        let rem := (e.val - 2 * block) % (m * m)
        (grid3Vert m p1.val p2.val p3.val p1.isLt p2.isLt p3.isLt,
         grid3Vert m (rem / m) (rem % m) p4.val hb.2.2.2.1 hb.2.2.2.2 p4.isLt)

private theorem decodeGrid3Cut_eq (axis : Fin 3) (m t x y z x' y' z' : Nat)
    (ht : t < m - 1) (hx : x < m) (hy : y < m) (hz : z < m)
    (hx' : x' < m) (hy' : y' < m) (hz' : z' < m) :
    match axis with
    | ⟨0, _⟩ =>
        decodeGrid3Cut m (grid3CrossEdge ⟨0, by decide⟩ m t y z ht hy hz,
          ⟨x, hx⟩, ⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩) =
        (grid3Vert m x y z hx hy hz, grid3Vert m x' y' z' hx' hy' hz')
    | ⟨1, _⟩ =>
        decodeGrid3Cut m (grid3CrossEdge ⟨1, by decide⟩ m t x' z ht hx' hz,
          ⟨x, hx⟩, ⟨y, hy⟩, ⟨y', hy'⟩, ⟨z', hz'⟩) =
        (grid3Vert m x y z hx hy hz, grid3Vert m x' y' z' hx' hy' hz')
    | ⟨2, _⟩ =>
        decodeGrid3Cut m (grid3CrossEdge ⟨2, by decide⟩ m t x' y' ht hx' hy',
          ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨z', hz'⟩) =
        (grid3Vert m x y z hx hy hz, grid3Vert m x' y' z' hx' hy' hz') := by
  rcases axis with ⟨_ | _ | _ | k, hk⟩
  · have h1 := grid3_pair_lt hy hz
    have hblk := grid3_block_lt ht hy hz
    let e := grid3CrossEdge ⟨0, by decide⟩ m t y z ht hy hz
    have he_lt : e.val < (m - 1) * (m * m) := by dsimp only [e, grid3CrossEdge]; omega
    have hrem : e.val % (m * m) = y * m + z := by
      dsimp only [e, grid3CrossEdge]; simpa using mod_mul_add_eq t (y * m + z) (m * m) h1
    have hy_eq : (e.val % (m * m)) / m = y := by rw [hrem]; exact div_mul_add_eq y z m hz
    have hz_eq : (e.val % (m * m)) % m = z := by rw [hrem]; exact mod_mul_add_eq y z m hz
    dsimp only [decodeGrid3Cut]
    rw [dite_eq_left he_lt]
    congr 1; apply Fin.ext; dsimp only [grid3Vert, rectGridVert]; rw [hy_eq, hz_eq]
  · have h1 := grid3_pair_lt hx' hz
    have hblk := grid3_block_lt ht hx' hz
    let e := grid3CrossEdge ⟨1, by decide⟩ m t x' z ht hx' hz
    have hnot1 : ¬ e.val < (m - 1) * (m * m) := by dsimp only [e, grid3CrossEdge]; omega
    have hlt2 : e.val < 2 * ((m - 1) * (m * m)) := by dsimp only [e, grid3CrossEdge]; omega
    have hsub : e.val - (m - 1) * (m * m) = t * (m * m) + (x' * m + z) := by
      dsimp only [e, grid3CrossEdge]; omega
    have hrem : (e.val - (m - 1) * (m * m)) % (m * m) = x' * m + z := by
      rw [hsub]; exact mod_mul_add_eq t (x' * m + z) (m * m) h1
    have hx_eq : ((e.val - (m - 1) * (m * m)) % (m * m)) / m = x' := by
      rw [hrem]; exact div_mul_add_eq x' z m hz
    have hz_eq : ((e.val - (m - 1) * (m * m)) % (m * m)) % m = z := by
      rw [hrem]; exact mod_mul_add_eq x' z m hz
    dsimp only [decodeGrid3Cut]
    rw [dite_eq_right hnot1, dite_eq_left hlt2]
    congr 1
    · apply Fin.ext; dsimp only [grid3Vert, rectGridVert]; rw [hz_eq]
    · apply Fin.ext; dsimp only [grid3Vert, rectGridVert]; rw [hx_eq]
  · have h1 := grid3_pair_lt hx' hy'
    have hblk := grid3_block_lt ht hx' hy'
    let e := grid3CrossEdge ⟨2, by decide⟩ m t x' y' ht hx' hy'
    have hnot1 : ¬ e.val < (m - 1) * (m * m) := by dsimp only [e, grid3CrossEdge]; omega
    have hnot2 : ¬ e.val < 2 * ((m - 1) * (m * m)) := by dsimp only [e, grid3CrossEdge]; omega
    have hsub : e.val - 2 * ((m - 1) * (m * m)) = t * (m * m) + (x' * m + y') := by
      dsimp only [e, grid3CrossEdge]; omega
    have hrem : (e.val - 2 * ((m - 1) * (m * m))) % (m * m) = x' * m + y' := by
      rw [hsub]; exact mod_mul_add_eq t (x' * m + y') (m * m) h1
    have hx_eq : ((e.val - 2 * ((m - 1) * (m * m))) % (m * m)) / m = x' := by
      rw [hrem]; exact div_mul_add_eq x' y' m hy'
    have hy_eq : ((e.val - 2 * ((m - 1) * (m * m))) % (m * m)) % m = y' := by
      rw [hrem]; exact mod_mul_add_eq x' y' m hy'
    dsimp only [decodeGrid3Cut]
    rw [dite_eq_right hnot1, dite_eq_right hnot2]
    congr 1; apply Fin.ext; dsimp only [grid3Vert, rectGridVert]; rw [hx_eq, hy_eq]
  · exact absurd hk (by omega)

private theorem grid3_vert_decode (m : Nat) (hm : 0 < m) (v : Fin (m * m * m)) :
    let x := v.val % m
    let rem := v.val / m
    let y := rem / m
    let z := rem % m
    ∃ (hx : x < m) (hy : y < m) (hz : z < m), v = grid3Vert m x y z hx hy hz := by
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have hrem : v.val / m < m * m := div_lt_of_lt_mul_right v.isLt
  have hy : (v.val / m) / m < m := div_lt_of_lt_mul_right hrem
  have hz : (v.val / m) % m < m := Nat.mod_lt _ hm
  have hx : v.val % m < m := Nat.mod_lt _ hm
  refine ⟨hx, hy, hz, ?_⟩
  apply Fin.ext
  dsimp only [grid3Vert, rectGridVert]
  have h1 : ((v.val / m) / m) * m + (v.val / m) % m = v.val / m := Nat.div_add_mod' (v.val / m) m
  have h2 : (v.val / m) * m + v.val % m = v.val := Nat.div_add_mod' v.val m
  rw [h1, h2]

private theorem grid3_cut_arith (m s : Nat) (hm : 2 ≤ m)
    (hlo : m * m * m / 3 ≤ s) (hhi : s ≤ 2 * (m * m * m) / 3) :
    m * m * m * (m * m * m) ≤ 9 * (s * (m * m * m - s)) := by
  let N := m * m * m
  have hN8 : 8 ≤ N := by
    have h1 : 2 * 2 ≤ m * m := Nat.mul_le_mul hm hm
    have h2 : 4 * 2 ≤ m * m * m := Nat.mul_le_mul h1 hm
    exact h2
  have hs_lo : N - 2 ≤ 3 * s := by omega
  have hs_hi : 3 * s ≤ 2 * N := by omega
  have hs_le : s ≤ N := by omega
  have hprod : N * N ≤ (3 * s) * (3 * (N - s)) := by
    by_cases hmid : N ≤ 3 * s
    · let d := 3 * s - N
      have h3s : 3 * s = N + d := by omega
      have h3ns : 3 * (N - s) = 2 * N - d := by omega
      have hd : d ≤ N := by omega
      rw [h3s, h3ns]
      have h_id : (N + d) * (2 * N - d) ≥ N * N := by
        have h_low : N ≤ N + d := by omega
        have h_hi : N ≤ 2 * N - d := by omega
        exact Nat.mul_le_mul h_low h_hi
      exact h_id
    · have h_n2 : N ≤ 2 * (N - 2) := by omega
      have h_le1 : N ≤ 2 * (3 * s) := by omega
      have h_n_ge : 2 * N ≤ 3 * (N - s) := by omega
      have h_sq1 : N * N ≤ (N - 2) * (2 * N) := by
        have hmul := Nat.mul_le_mul_right N h_n2
        rw [Nat.mul_assoc 2 (N - 2) N, Nat.mul_left_comm 2 (N - 2) N] at hmul
        exact hmul
      have h_sq2 : (N - 2) * (2 * N) ≤ (3 * s) * (3 * (N - s)) :=
        Nat.mul_le_mul hs_lo h_n_ge
      exact Nat.le_trans h_sq1 h_sq2
  have h9 : (3 * s) * (3 * (N - s)) = 9 * (s * (N - s)) := by
    rw [Nat.mul_assoc 3 s _, Nat.mul_left_comm s 3 _, ← Nat.mul_assoc 3 3 _]
  dsimp only [N] at hprod h9
  rw [h9] at hprod
  exact hprod

/-- **Balanced 3D grid edge expansion:** every vertex subset `S` of `grid3Graph m` containing
between `1/3` and `2/3` of all `m^3` vertices has at least `m^2 / 9` boundary edges. -/
theorem grid3_expansion (m : Nat) (S : List (Fin (grid3Graph m).numV))
    (hS_nd : S.Nodup)
    (hlo : m * m * m / 3 ≤ S.length) (hhi : S.length ≤ 2 * (m * m * m) / 3) :
    (m * m) / 9 ≤ (cutEdges (grid3Graph m) S).length := by
  by_cases hm2 : m < 2
  · have hz : m * m / 9 = 0 := by
      have : m ≤ 1 := by omega
      have hle1 : m * m ≤ 1 := Nat.mul_le_mul this this
      omega
    rw [hz]
    exact Nat.zero_le _
  · have hm : 2 ≤ m := by omega
    have hm_pos : 0 < m := by omega
    let S0 : List (Fin (m * m * m)) := S
    let S_compl : List (Fin (m * m * m)) := (List.finRange (m * m * m)).filter fun v => !memBool v S0
    have hS0_nd : S0.Nodup := hS_nd
    have hcompl_nd : S_compl.Nodup := (List.nodup_finRange _).filter _
    have hcompl_len : S0.length + S_compl.length = m * m * m :=
      finRange_compl_length (m * m * m) S0 hS0_nd
    let fFin := List.finRange m
    let cutL : List (Fin (3 * ((m - 1) * (m * m)))) := cutEdges (grid3Graph m) S
    let target := prodList cutL (prodList fFin (prodList fFin (prodList fFin fFin)))
    let φ : Fin (m * m * m) × Fin (m * m * m) →
        Fin (3 * ((m - 1) * (m * m))) × Fin m × Fin m × Fin m × Fin m := fun (u, v) =>
      let x := u.val % m; let y := (u.val / m) / m; let z := (u.val / m) % m
      let x' := v.val % m; let y' := (v.val / m) / m; let z' := (v.val / m) % m
      let dflt : Fin (3 * ((m - 1) * (m * m))) × Fin m × Fin m × Fin m × Fin m :=
        (⟨0, by have hm1 : 0 < m - 1 := by omega
                have hpos := Nat.mul_pos hm1 (Nat.mul_pos hm_pos hm_pos)
                omega⟩,
         ⟨0, hm_pos⟩, ⟨0, hm_pos⟩, ⟨0, hm_pos⟩, ⟨0, hm_pos⟩)
      if hx : x < m ∧ y < m ∧ z < m ∧ x' < m ∧ y' < m ∧ z' < m then
        let v1 := grid3Vert m x' y z hx.2.2.2.1 hx.2.1 hx.2.2.1
        let v2 := grid3Vert m x' y' z hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.1
        if !memBool v1 S0 then
          match findCrossing1D m
              (fun t => memBool (grid3Vert m t.val y z t.isLt hx.2.1 hx.2.2.1) S0) with
          | some t => (grid3CrossEdge ⟨0, by decide⟩ m t.val y z t.isLt hx.2.1 hx.2.2.1,
              ⟨x, hx.1⟩, ⟨x', hx.2.2.2.1⟩, ⟨y', hx.2.2.2.2.1⟩, ⟨z', hx.2.2.2.2.2⟩)
          | none => dflt
        else if !memBool v2 S0 then
          match findCrossing1D m
              (fun t => memBool (grid3Vert m x' t.val z hx.2.2.2.1 t.isLt hx.2.2.1) S0) with
          | some t => (grid3CrossEdge ⟨1, by decide⟩ m t.val x' z t.isLt hx.2.2.2.1 hx.2.2.1,
              ⟨x, hx.1⟩, ⟨y, hx.2.1⟩, ⟨y', hx.2.2.2.2.1⟩, ⟨z', hx.2.2.2.2.2⟩)
          | none => dflt
        else
          match findCrossing1D m
              (fun t => memBool (grid3Vert m x' y' t.val hx.2.2.2.1 hx.2.2.2.2.1 t.isLt) S0) with
          | some t =>
              (grid3CrossEdge ⟨2, by decide⟩ m t.val x' y' t.isLt hx.2.2.2.1 hx.2.2.2.2.1,
              ⟨x, hx.1⟩, ⟨y, hx.2.1⟩, ⟨z, hx.2.2.1⟩, ⟨z', hx.2.2.2.2.2⟩)
          | none => dflt
      else
        dflt
    have hcut_of_diff : ∀ (e : Fin (3 * ((m - 1) * (m * m))))
        (a b : Fin (m * m * m)),
        (grid3Endpoints m e).1 = a → (grid3Endpoints m e).2 = b →
        memBool a S0 ≠ memBool b S0 →
        e ∈ cutL := by
      intro e a b h1 h2 hdiff
      let eG : Fin (grid3Graph m).numE := e
      change eG ∈ cutEdges (grid3Graph m) S
      rw [cutEdges_mem_iff]
      cases ha : memBool a S0 <;> cases hb : memBool b S0
      · rw [ha, hb] at hdiff; exact False.elim (hdiff rfl)
      · right
        refine ⟨?_, ?_⟩
        · have : ((grid3Graph m).endpoints eG).1 = a := h1
          rw [this]; exact (memBool_eq_false_iff.mp ha)
        · have : ((grid3Graph m).endpoints eG).2 = b := h2
          rw [this]; exact memBool_eq_true_iff.mp hb
      · left
        refine ⟨?_, ?_⟩
        · have : ((grid3Graph m).endpoints eG).1 = a := h1
          rw [this]; exact memBool_eq_true_iff.mp ha
        · have : ((grid3Graph m).endpoints eG).2 = b := h2
          rw [this]; exact (memBool_eq_false_iff.mp hb)
      · rw [ha, hb] at hdiff; exact False.elim (hdiff rfl)
    have hφ_prop : ∀ p ∈ prodList S0 S_compl,
        φ p ∈ target ∧ decodeGrid3Cut m (φ p) = p := by
      intro p hp
      obtain ⟨huS, hvC⟩ := mem_prodList.mp hp
      have hu_mem : p.1 ∈ S0 := huS
      have hv_nmem : p.2 ∉ S0 := memBool_eq_false_iff.mp (by
        have hfilt := (List.mem_filter.mp hvC).2
        simpa using hfilt)
      have hu_b : memBool p.1 S0 = true := memBool_eq_true_iff.mpr hu_mem
      have hv_b : memBool p.2 S0 = false := memBool_eq_false_iff.mpr hv_nmem
      obtain ⟨hx, hy, hz, hu_eq⟩ := grid3_vert_decode m hm_pos p.1
      obtain ⟨hx', hy', hz', hv_eq⟩ := grid3_vert_decode m hm_pos p.2
      have hall : p.1.val % m < m ∧ (p.1.val / m) / m < m ∧ (p.1.val / m) % m < m ∧
          p.2.val % m < m ∧ (p.2.val / m) / m < m ∧ (p.2.val / m) % m < m :=
        ⟨hx, hy, hz, hx', hy', hz'⟩
      let x := p.1.val % m; let y := (p.1.val / m) / m; let z := (p.1.val / m) % m
      let x' := p.2.val % m; let y' := (p.2.val / m) / m; let z' := (p.2.val / m) % m
      let v1 := grid3Vert m x' y z hx' hy hz
      let v2 := grid3Vert m x' y' z hx' hy' hz
      have hquad : ∀ a b c d : Fin m,
          (a, b, c, d) ∈ prodList fFin (prodList fFin (prodList fFin fFin)) := fun a b c d =>
        mem_prodList.mpr ⟨List.mem_finRange a, mem_prodList.mpr ⟨List.mem_finRange b,
          mem_prodList.mpr ⟨List.mem_finRange c, List.mem_finRange d⟩⟩⟩
      dsimp only [φ]
      rw [dite_eq_left hall]
      by_cases hv1 : memBool v1 S0 = false
      · have hv1_not : (!memBool v1 S0) = true := by rw [hv1]; rfl
        rw [ite_eq_left hv1_not]
        obtain ⟨t, hfind, hdiff⟩ := findCrossing1D_spec m
          (fun t => memBool (grid3Vert m t.val y z t.isLt hy hz) S0) x x' hx hx'
          ((congrArg (fun q => memBool q S0) hu_eq).symm.trans hu_b) (by exact hv1)
        rw [hfind]
        dsimp only
        obtain ⟨he1, he2⟩ := grid3CrossEdge_endpoints ⟨0, by decide⟩ m t.val y z t.isLt hy hz
        have hcut := hcut_of_diff (grid3CrossEdge ⟨0, by decide⟩ m t.val y z t.isLt hy hz) _ _
          he1 he2 hdiff
        refine ⟨mem_prodList.mpr ⟨hcut, hquad _ _ _ _⟩, ?_⟩
        rw [decodeGrid3Cut_eq ⟨0, by decide⟩]
        exact Prod.ext hu_eq.symm hv_eq.symm
      · have hv1_t : memBool v1 S0 = true := by
          cases h : memBool v1 S0 with | true => rfl | false => exact absurd h hv1
        have hv1_f : (!memBool v1 S0) = false := by rw [hv1_t]; rfl
        rw [ite_eq_right (by rw [hv1_f]; exact Bool.false_ne_true)]
        by_cases hv2 : memBool v2 S0 = false
        · have hv2_not : (!memBool v2 S0) = true := by rw [hv2]; rfl
          rw [ite_eq_left hv2_not]
          obtain ⟨t, hfind, hdiff⟩ := findCrossing1D_spec m
            (fun t => memBool (grid3Vert m x' t.val z hx' t.isLt hz) S0) y y' hy hy'
            (by exact hv1_t) (by exact hv2)
          rw [hfind]
          dsimp only
          obtain ⟨he1, he2⟩ :=
            grid3CrossEdge_endpoints ⟨1, by decide⟩ m t.val x' z t.isLt hx' hz
          have hcut := hcut_of_diff (grid3CrossEdge ⟨1, by decide⟩ m t.val x' z t.isLt hx' hz)
            _ _ he1 he2 hdiff
          refine ⟨mem_prodList.mpr ⟨hcut, hquad _ _ _ _⟩, ?_⟩
          rw [decodeGrid3Cut_eq ⟨1, by decide⟩]
          exact Prod.ext hu_eq.symm hv_eq.symm
        · have hv2_t : memBool v2 S0 = true := by
            cases h : memBool v2 S0 with | true => rfl | false => exact absurd h hv2
          have hv2_f : (!memBool v2 S0) = false := by rw [hv2_t]; rfl
          rw [ite_eq_right (by rw [hv2_f]; exact Bool.false_ne_true)]
          obtain ⟨t, hfind, hdiff⟩ := findCrossing1D_spec m
            (fun t => memBool (grid3Vert m x' y' t.val hx' hy' t.isLt) S0) z z' hz hz'
            (by exact hv2_t) ((congrArg (fun q => memBool q S0) hv_eq).symm.trans hv_b)
          rw [hfind]
          dsimp only
          obtain ⟨he1, he2⟩ :=
            grid3CrossEdge_endpoints ⟨2, by decide⟩ m t.val x' y' t.isLt hx' hy'
          have hcut := hcut_of_diff (grid3CrossEdge ⟨2, by decide⟩ m t.val x' y' t.isLt hx' hy')
            _ _ he1 he2 hdiff
          refine ⟨mem_prodList.mpr ⟨hcut, hquad _ _ _ _⟩, ?_⟩
          rw [decodeGrid3Cut_eq ⟨2, by decide⟩]
          exact Prod.ext hu_eq.symm hv_eq.symm
    have hinj : ∀ p1 ∈ prodList S0 S_compl, ∀ p2 ∈ prodList S0 S_compl,
        φ p1 = φ p2 → p1 = p2 := fun p1 hp1 p2 hp2 heq => by
      have h1 := (hφ_prop p1 hp1).2
      have h2 := (hφ_prop p2 hp2).2
      rw [← h1, ← h2, heq]
    have hle := list_inj_length_le (prodList S0 S_compl) target
      (nodup_prodList hS0_nd hcompl_nd) φ (fun p hp => (hφ_prop p hp).1) hinj
    dsimp only [target] at hle
    rw [prodList_length, prodList_length, prodList_length, prodList_length,
      prodList_length] at hle
    dsimp only [cutL] at hle
    have hfFin_len : fFin.length = m := List.length_finRange
    rw [hfFin_len] at hle
    have hS0_len : S0.length = S.length := rfl
    have hcomp_eq : S_compl.length = m * m * m - S.length := by omega
    rw [hS0_len, hcomp_eq] at hle
    have harith := grid3_cut_arith m S.length hm hlo hhi
    have hpow : m * m * m * (m * m * m) = (m * m) * (m * (m * (m * m))) := by
      simp only [Nat.mul_assoc]
    have hm4_pos : 0 < m * (m * (m * m)) :=
      Nat.mul_pos hm_pos (Nat.mul_pos hm_pos (Nat.mul_pos hm_pos hm_pos))
    have hmul9 : (m * m) * (m * (m * (m * m))) ≤
        (9 * (cutEdges (grid3Graph m) S).length) * (m * (m * (m * m))) := by
      have h9le : 9 * (S.length * (m * m * m - S.length)) ≤
          9 * ((cutEdges (grid3Graph m) S).length * (m * (m * (m * m)))) :=
        Nat.mul_le_mul_left 9 hle
      rw [hpow] at harith
      rw [← Nat.mul_assoc 9 (cutEdges (grid3Graph m) S).length _] at h9le
      exact Nat.le_trans harith h9le
    have hm2_le : m * m ≤ 9 * (cutEdges (grid3Graph m) S).length :=
      Nat.le_of_mul_le_mul_right hmul9 hm4_pos
    exact Nat.div_le_of_le_mul hm2_le

end PNP.CanonicalGraphWidthFamilies

