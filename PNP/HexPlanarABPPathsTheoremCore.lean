/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HexPlanarABPEquivCore

/-!
# Exact Path Bijection, `matPerm_abpToPlanarBip`, & `SPM(planar) = VBP` (`FKL '07/'10`, `AJMV '98`)

This module finishes the `VBP ⊆ SPM(planar)` and `SPM(planar) = VBP` equivalence over every
commutative ring `[CommRing F]` (`FKL '07/'10`, *WG '07*, `doi:10.1007/978-3-540-77120-3_13`,
`arXiv:0705.3751`; *Theory Comput. Syst.* 2010, `doi:10.1007/s00224-009-9241-3`; *AJMV '98*,
`doi:10.1016/S0304-3975(97)00227-2`; Malod & Portier '08, `doi:10.1016/j.jco.2006.09.006`):

1. **Path Main-Cycle Reconstruction (`nonLeaky_orbitList_eq_pathMainSlots`):**
   - Proves deterministic uniqueness of outgoing non-self, non-intra-hexagon edges from segment
     and crossing ports (`rawEdge_unique_out_of_seg_or_hex`), recovering a unique directed source-to-sink
     path `p ∈ abpPathsTo A (A.V - 1)` from any non-leaky valid matching `σ`.
2. **Exact Non-Leaky Bijection & `matPerm_abpToPlanarBip`:**
   - Classifies every visited crossing (`Equiv.swap (other01 q) 2`, edge weight `1`) and unvisited
     crossing (`unvisPerm k` for `k : Fin 3`, weights `{1, 1, -1}` summing to `1`), evaluating
     `matPerm ((abpToPlanarBip A).weightMat ι x) = A.eval ι x` via `Fintype.prod_sum`.
3. **Global Complexity Equivalence & Constructive Witness:**
   - Proves `inVBP_subset_inSPMPlanar`, `inVBP_iff_inSPMPlanar` (`InSPMPlanar F P ↔ InVBP F P`),
     and the choice-free `decide` witness `planar_abp_decide_witness`.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.HexPlanarABPPathsTheoremCore

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.WeaklySkewAndABPEquivCore
open PNP.MahajanVinayDetCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.PlanarBipartiteMatchingsCore
open PNP.HexCrossoverPlanarMatchingCore
open PNP.HexPlanarGeometryCore
open PNP.HexPlanarKasteleynSignCore
open PNP.HexPlanarABPEquivCore

/-! ## Section 1: Main-Path Slot Chains, Out-Edge Uniqueness, & Path Recovery -/

/-- Canonical cyclic list of `SideSlot` vertices visited along ABP path `p`. -/
def pathMainSlots {F : Type} {n : Nat} (A : NormABP F n)
    (p : List (Fin A.edges.length)) :
    List (SideSlot A.V A.edges.length (normCrossings A).length) :=
  .back :: (p.reverse.flatMap fun k =>
    .v ⟨A.edges[k.val].v, (A.wf _ (List.getElem_mem k.isLt)).2⟩ :: wireSlots A k) ++
  [.v ⟨0, by have := A.hV; omega⟩]

private def chainBlocks {F : Type} {n : Nat} (A : NormABP F n) :
    List (Fin A.edges.length) → List (SideSlot A.V A.edges.length (normCrossings A).length)
  | rs =>
      (rs.flatMap fun k =>
        .v ⟨A.edges[k.val].v, (A.wf _ (List.getElem_mem k.isLt)).2⟩ :: wireSlots A k) ++
      [.v ⟨0, by have := A.hV; omega⟩]

private def slotLabel {F : Type} [CommRing F] {n V C : Nat} (A : NormABP F n)
    (u : SideSlot V A.edges.length C) : ABPLabel F n :=
  match u with
  | .seg k s => if s.val = 0 then A.edges[k.val].label else .const 1
  | _ => .const 1

private theorem cyclePerm_apply_last_gen {m : Nat} :
    ∀ (h : Fin m) (t : List (Fin m)), (h :: t).Nodup →
      let ht := h :: t
      cyclePerm ht (ht[t.length]'(by simp [ht])) = h
  | _, [], _ => rfl
  | h, b :: r, hnd => by
      have ih := cyclePerm_apply_last_gen b r (List.nodup_cons.mp hnd).2
      dsimp only [cyclePerm]
      let br := b :: r
      change Equiv.swap h b (cyclePerm br (br[r.length]'(by simp [br]))) = h
      rw [ih, Equiv.swap_apply_right]

private theorem adjPairs_cons_mem {α : Type} (u : α) :
    ∀ (xs : List α) (q : α × α), q ∈ adjPairs xs → q ∈ adjPairs (u :: xs)
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | a :: b :: xs, q, h => List.mem_cons_of_mem _ h

private theorem adjPairs_mem_sides {α : Type} :
    ∀ (l : List α) (q : α × α), q ∈ adjPairs l → q.1 ∈ l ∧ q.2 ∈ l
  | [], _, h => by simp [adjPairs] at h
  | [_], _, h => by simp [adjPairs] at h
  | a :: b :: xs, q, h => by
      dsimp only [adjPairs] at h
      rcases List.mem_cons.mp h with rfl | hrest
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := adjPairs_mem_sides (b :: xs) q hrest
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private theorem adjPairs_exists_getElem {α : Type} :
    ∀ (l : List α) (q : α × α), q ∈ adjPairs l →
      ∃ (t : Nat) (ht : t + 1 < l.length),
        q = (l[t]'(Nat.lt_of_succ_lt ht), l[t + 1]'ht)
  | [], _, h => by simp [adjPairs] at h
  | [_], _, h => by simp [adjPairs] at h
  | a :: b :: xs, q, h => by
      dsimp only [adjPairs] at h
      rcases List.mem_cons.mp h with rfl | hrest
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := adjPairs_exists_getElem (b :: xs) q hrest
        exact ⟨t + 1, by simp at ht ⊢; omega, rfl⟩

private theorem adjPairs_map_fst_nodup {α : Type} :
    ∀ l : List α, l.Nodup → ((adjPairs l).map Prod.fst).Nodup
  | [], _ => by simp [adjPairs]
  | [_], _ => by simp [adjPairs]
  | a :: b :: xs, hnd => by
      obtain ⟨ha, hbs⟩ := List.nodup_cons.mp hnd
      dsimp only [adjPairs]
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, adjPairs_map_fst_nodup (b :: xs) hbs⟩
      rcases List.mem_map.mp hm with ⟨pr, hpr, heq⟩
      have heq' : pr.1 = a := heq
      rw [← heq'] at ha
      exact ha (adjPairs_mem_sides (b :: xs) pr hpr).1

private theorem list_prod_single_none {α S : Type} [DecidableEq α] [CommMonoid S]
    (val : S) (q : α) :
    ∀ (rs : List α), q ∉ rs →
      (rs.map fun pr => if pr = q then val else (1 : S)).prod = 1
  | [], _ => by simp
  | r :: rs, hq => by
      have hqr : r ≠ q := fun h => hq (by rw [h]; exact List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, ite_eq_right hqr,
        list_prod_single_none val q rs (fun h => hq (List.mem_cons_of_mem r h)), mul_one]

private theorem list_prod_single_exc {α S : Type} [DecidableEq α] [CommMonoid S]
    (val : S) :
    ∀ (ps : List α) (target : α), ps.Nodup → target ∈ ps →
      (ps.map fun pr => if pr = target then val else (1 : S)).prod = val
  | [], _, _, h => by cases h
  | q :: qs, target, hnd, hmem => by
      obtain ⟨hq, hqs⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rw [ite_eq_left rfl, list_prod_single_none val target qs hq, mul_one]
      · have hne : q ≠ target := fun h => hq (by rw [h]; exact hrest)
        rw [ite_eq_right hne, list_prod_single_exc val qs target hqs hrest, one_mul]

private theorem wireEdge_step_prod {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (A : NormABP F n) (ι : F →+* S) (x : Fin n → S) (k : Fin A.edges.length)
    (uk : SideSlot A.V A.edges.length (normCrossings A).length)
    (huk : uk = .v ⟨A.edges[k.val].u,
      Nat.lt_trans (A.wf _ (List.getElem_mem k.isLt)).1 (A.wf _ (List.getElem_mem k.isLt)).2⟩) :
    let hwf := A.wf _ (List.getElem_mem k.isLt)
    let segList := [.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k ++ [uk]
    ((adjPairs segList).map fun pr =>
      (bipEdgeLabel (abpBipEdges A (normCrossings A)) (sideToFin pr.1) (sideToFin pr.2)).eval ι x).prod =
    A.edges[k.val].label.eval ι x := by
  have hwf := A.wf _ (List.getElem_mem k.isLt)
  let segList := [.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k ++ [uk]
  have hnd : segList.Nodup := by
    have hnd_w := (wireSlots_props A k).1
    have h1 : uk ∉ wireSlots A k := fun hm => by
      rw [huk] at hm
      rcases (wireSlots_props A k).2.2.2.1 _ hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
    have h2 : SideSlot.v ⟨A.edges[k.val].v, hwf.2⟩ ∉ wireSlots A k := fun hm => by
      rcases (wireSlots_props A k).2.2.2.1 _ hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
    have hne : SideSlot.v ⟨A.edges[k.val].v, hwf.2⟩ ≠ uk := fun h => by
      rw [huk] at h
      have hv := congrArg Fin.val (SideSlot.v.inj h)
      dsimp only at hv; omega
    dsimp only [segList]
    rw [List.nodup_append, List.singleton_append, List.nodup_cons]
    refine ⟨⟨h2, hnd_w⟩, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton.mp hb] at heq; subst heq
    rcases List.mem_cons.mp ha with h | h
    · exact hne h.symm
    · exact h1 h
  have hmem0 : (.seg k 0, uk) ∈ adjPairs segList := by
    dsimp only [segList]
    have hw_last := (wireSlots_props A k).2.2.1
    have hw_ne : wireSlots A k ≠ [] := by intro h; rw [h] at hw_last; cases hw_last
    obtain ⟨hd, tl, hwt⟩ := List.exists_cons_of_ne_nil hw_ne
    have hgl : (hd :: tl).getLast (List.cons_ne_nil _ _) = .seg k 0 := by
      rw [← Option.some_inj, ← List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), ← hwt]
      exact hw_last
    have hlast_adj : ∀ (u : SideSlot A.V A.edges.length (normCrossings A).length)
        (xs : List (SideSlot A.V A.edges.length (normCrossings A).length))
        (hxs : xs ≠ []) (w : SideSlot A.V A.edges.length (normCrossings A).length),
        (xs.getLast hxs, w) ∈ adjPairs (u :: xs ++ [w]) := by
      intro u xs hxs w
      induction xs generalizing u with
      | nil => exact absurd rfl hxs
      | cons a as iha =>
          cases as with
          | nil => simp [adjPairs]
          | cons b bs => exact List.mem_cons_of_mem _ (iha a (List.cons_ne_nil _ _))
    rw [hwt]
    simpa [hgl, List.cons_append] using
      hlast_adj (.v ⟨A.edges[k.val].v, hwf.2⟩) (hd :: tl) (List.cons_ne_nil _ _) uk
  have hnod_p := adjPairs_map_fst_nodup segList hnd
  have hexact : ∀ pr ∈ adjPairs segList,
      (bipEdgeLabel (abpBipEdges A (normCrossings A)) (sideToFin pr.1) (sideToFin pr.2)).eval ι x =
      if pr = (.seg k 0, uk) then A.edges[k.val].label.eval ι x else 1 := by
    intro pr hpr
    have hpr' : pr ∈ adjPairs ([.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k ++
        [.v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩]) := by
      simpa [segList, huk] using hpr
    obtain ⟨e, he, hu, hv, hl⟩ := (wireSlots_props A k).2.2.2.2 pr hpr'
    have hbl := bipEdgeLabel_eq_of_mem A _ e he
    rw [hu, hv] at hbl; rw [hbl, hl]
    by_cases hp1 : pr.1 = .seg k 0
    · rw [ite_eq_left hp1]
      have hpeq : pr = (.seg k 0, uk) := by
        generalize adjPairs segList = ps at hnod_p hpr hmem0
        clear hbl hl he hu hv hpr' hnd segList hwf huk
        induction ps with
        | nil => cases hpr
        | cons q qs ihq =>
            rw [List.map_cons, List.nodup_cons] at hnod_p
            rcases List.mem_cons.mp hpr with rfl | hr <;>
            rcases List.mem_cons.mp hmem0 with h0 | h0
            · exact h0.symm
            · exact absurd (hp1 ▸ List.mem_map.mpr ⟨(.seg k 0, uk), h0, rfl⟩) hnod_p.1
            · exact absurd (h0 ▸ hp1.symm ▸ List.mem_map.mpr ⟨pr, hr, rfl⟩) hnod_p.1
            · exact ihq hnod_p.2 hr h0
      rw [ite_eq_left hpeq]
    · rw [ite_eq_right hp1, ite_eq_right (fun h => hp1 (congrArg Prod.fst h))]
      simp [ABPLabel.eval]
  exact (congrArg List.prod (List.map_congr_left hexact)).trans
    (list_prod_single_exc (A.edges[k.val].label.eval ι x) _ (.seg k 0, uk)
      (hnod_p.of_map Prod.fst) hmem0)

private theorem chainBlocks_step_props {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length)
    (uk : SideSlot A.V A.edges.length (normCrossings A).length)
    (huk : uk = .v ⟨A.edges[k.val].u,
      Nat.lt_trans (A.wf _ (List.getElem_mem k.isLt)).1 (A.wf _ (List.getElem_mem k.isLt)).2⟩) :
    let hwf := A.wf _ (List.getElem_mem k.isLt)
    ∀ p ∈ adjPairs ([.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k ++ [uk]),
      ∃ e ∈ abpRawEdges A (normCrossings A),
        e.u = p.1 ∧ e.v = p.2 ∧ e.label = slotLabel A p.1 := by
  intro hwf p hp
  have hp' : p ∈ adjPairs ([.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k ++
      [.v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩]) := by
    simpa [huk] using hp
  obtain ⟨e, he, hu, hv, hl⟩ := (wireSlots_props A k).2.2.2.2 p hp'
  refine ⟨e, he, hu, hv, ?_⟩
  rw [hl]
  have hp1_mem := (adjPairs_mem_sides _ p hp').1
  by_cases hseg : p.1 = .seg k 0
  · rw [ite_eq_left hseg, hseg]; rfl
  · rw [ite_eq_right hseg]
    cases hp1_eq : p.1 with
    | v _ | back | hex _ _ => rfl
    | seg k1 s1 =>
        dsimp only [slotLabel]
        have hs0_f : s1.val ≠ 0 := by
          intro hs0
          have hs_eq : s1 = 0 := Fin.ext hs0
          subst hs_eq
          have hsk : k1 = k := by
            simp only [List.mem_append, List.mem_singleton] at hp1_mem
            rcases hp1_mem with (h1 | h1) | h1
            · rw [h1] at hp1_eq; cases hp1_eq
            · rcases (wireSlots_props A k).2.2.2.1 (.seg k1 0) (hp1_eq ▸ h1) with
                ⟨_, hs⟩ | ⟨_, hs, _⟩ | ⟨_, hs, _⟩
              · exact (SideSlot.seg.inj hs).1
              · cases hs
              · cases hs
            · rw [h1] at hp1_eq; cases hp1_eq
          subst hsk; exact hseg hp1_eq
        rw [ite_eq_right hs0_f]

private theorem chainBlocks_props {F : Type} [CommRing F] {n : Nat} (A : NormABP F n) :
    ∀ (rs : List (Fin A.edges.length)) (_hne : rs ≠ []),
      (∀ pr ∈ adjPairs rs, A.edges[pr.2.val].v = A.edges[pr.1.val].u) →
      (∀ l, rs.getLast? = some l → A.edges[l.val].u = 0) →
      (chainBlocks A rs).head? =
        (rs.head?.map fun k =>
          SideSlot.v ⟨A.edges[k.val].v, (A.wf _ (List.getElem_mem k.isLt)).2⟩) ∧
      (chainBlocks A rs).getLast? = some (.v ⟨0, by have := A.hV; omega⟩) ∧
      ∀ p ∈ adjPairs (chainBlocks A rs),
        ∃ e ∈ abpRawEdges A (normCrossings A),
          e.u = p.1 ∧ e.v = p.2 ∧ e.label = slotLabel A p.1
  | [], hne, _, _ => absurd rfl hne
  | [k], _, _, hlast => by
      have hu0 : A.edges[k.val].u = 0 := hlast k rfl
      have hwf := A.wf _ (List.getElem_mem k.isLt)
      let v0 : SideSlot A.V A.edges.length (normCrossings A).length :=
        .v ⟨0, by have := A.hV; omega⟩
      have hv0 : v0 = .v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩ :=
        congrArg SideSlot.v (Fin.ext hu0.symm)
      have hcb : chainBlocks A [k] =
          ([.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k) ++ [v0] := by
        simp [chainBlocks, v0, List.cons_append]
      refine ⟨rfl, ?_, fun p hp => ?_⟩
      · rw [hcb, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      · rw [hcb] at hp
        exact chainBlocks_step_props A k v0 hv0 p hp
  | k :: k' :: rest, _, hadj, hlast => by
      have ih := chainBlocks_props A (k' :: rest) (List.cons_ne_nil _ _)
        (fun pr hpr => hadj pr (List.mem_cons_of_mem _ hpr))
        (fun l hl => hlast l (by simpa using hl))
      have huv : A.edges[k'.val].v = A.edges[k.val].u := hadj (k, k') List.mem_cons_self
      have hwf := A.wf _ (List.getElem_mem k.isLt)
      have hwf' := A.wf _ (List.getElem_mem k'.isLt)
      let uk : SideSlot A.V A.edges.length (normCrossings A).length :=
        .v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩
      have huk_eq : SideSlot.v ⟨A.edges[k'.val].v, hwf'.2⟩ = uk := by
        congr 1; exact Fin.ext huv
      have hcb_split : chainBlocks A (k :: k' :: rest) =
          ([.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k) ++
            (uk :: (wireSlots A k' ++ chainBlocks A rest)) := by
        simp [chainBlocks, huk_eq, List.flatMap_cons, List.cons_append, List.append_assoc]
      have hcb_tail : chainBlocks A (k' :: rest) =
          uk :: (wireSlots A k' ++ chainBlocks A rest) := by
        simp [chainBlocks, huk_eq, List.flatMap_cons, List.cons_append, List.append_assoc]
      refine ⟨?_, ?_, fun p hp => ?_⟩
      · rw [hcb_split]; rfl
      · dsimp only [chainBlocks]
        rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      · rw [hcb_split] at hp
        rcases mem_adjPairs_append ([.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k)
            uk (wireSlots A k' ++ chainBlocks A rest) p hp with h1 | h2
        · exact chainBlocks_step_props A k uk rfl p h1
        · rw [← hcb_tail] at h2
          exact ih.2.2 p h2

private theorem wireSlot_hex_bounds {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) {c : Fin (normCrossings A).length} {q : Fin 3}
    (hq : SideSlot.hex c q ∈ wireSlots A k) :
    let S := vertStride A.edges.length
    let cs := normCrossings A
    let cr := cs[c.val]'c.isLt
    A.edges[k.val].u * S + 20 ≤ crossX A cr ∧ crossX A cr + 10 ≤ A.edges[k.val].v * S := by
  have hwf := A.wf _ (List.getElem_mem k.isLt)
  have hk_lt : k.val < A.edges.length := k.isLt
  have hxlt := edgeXp_lt_edgeXq A k
  have hv1 : 1 ≤ A.edges[k.val].v := by omega
  have hmul : A.edges[k.val].v * vertStride A.edges.length =
      (A.edges[k.val].v - 1) * vertStride A.edges.length + vertStride A.edges.length := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hv1]
  have hxp_lo : A.edges[k.val].u * vertStride A.edges.length + 20 ≤ edgeXp A k := by
    dsimp only [edgeXp, vertStride]; omega
  have hxq_hi : edgeXq A k + 10 ≤ A.edges[k.val].v * vertStride A.edges.length := by
    dsimp only [edgeXq, vertStride] at hmul ⊢; omega
  have hws := (wireSlots_props A k).2.2.2.1 (.hex c q) hq
  rcases hws with ⟨_, hbad⟩ | ⟨c', hceq, hck⟩ | ⟨c', hceq, hci⟩
  · cases hbad
  · obtain ⟨rfl, _⟩ := SideSlot.hex.inj hceq
    let cs := normCrossings A
    change A.edges[k.val].u * vertStride A.edges.length + 20 ≤ crossX A cs[c.val] ∧
      crossX A cs[c.val] + 10 ≤ A.edges[k.val].v * vertStride A.edges.length
    dsimp only [crossX]
    have hck' : cs[c.val].k = k := hck
    rw [hck']
    cases cs[c.val].isDrop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · obtain ⟨rfl, _⟩ := SideSlot.hex.inj hceq
    let cs := normCrossings A
    have hbd := normCrossings_crossX_bounds A c
    have hci' : (cs[c.val]).i = k := hci
    dsimp only [cs] at hci'
    dsimp only at hbd
    change edgeXp A (cs[c.val]).i < crossX A (cs[c.val]) ∧
      crossX A (cs[c.val]) < edgeXq A (cs[c.val]).i at hbd
    rw [hci'] at hbd
    change A.edges[k.val].u * vertStride A.edges.length + 20 ≤ crossX A (cs[c.val]) ∧
      crossX A (cs[c.val]) + 10 ≤ A.edges[k.val].v * vertStride A.edges.length
    omega

private theorem wireSlot_hex_same_eq {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) {c : Fin (normCrossings A).length} {q₁ q₂ : Fin 3}
    (h1 : SideSlot.hex c q₁ ∈ wireSlots A k) (h2 : SideSlot.hex c q₂ ∈ wireSlots A k) :
    q₁ = q₂ := by
  let cs := normCrossings A
  have hik : cs[c.val].i.val < cs[c.val].k.val := cs[c.val].hik
  have hws1 := (wireSlots_props A k).2.2.2.1 (.hex c q₁) h1
  have hws2 := (wireSlots_props A k).2.2.2.1 (.hex c q₂) h2
  rcases hws1 with ⟨_, hb⟩ | ⟨c1, he1, hk1⟩ | ⟨c1, he1, hi1⟩ <;>
  rcases hws2 with ⟨_, hb2⟩ | ⟨c2, he2, hk2⟩ | ⟨c2, he2, hi2⟩
  · cases hb
  · cases hb
  · cases hb
  · cases hb2
  · obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj he1; obtain ⟨_, rfl⟩ := SideSlot.hex.inj he2; rfl
  · obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj he1; obtain ⟨hcc, rfl⟩ := SideSlot.hex.inj he2
    subst hcc
    have hik1 : cs[c.val].i = k := hi2
    have hik2 : cs[c.val].k = k := hk1
    rw [hik1, hik2] at hik; exact absurd rfl hik.ne
  · cases hb2
  · obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj he1; obtain ⟨hcc, rfl⟩ := SideSlot.hex.inj he2
    subst hcc
    have hik1 : cs[c.val].i = k := hi1
    have hik2 : cs[c.val].k = k := hk2
    rw [hik1, hik2] at hik; exact absurd rfl hik.ne
  · obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj he1; obtain ⟨_, rfl⟩ := SideSlot.hex.inj he2; rfl

private theorem rev_chain_adjPairs {F : Type} {n : Nat} (A : NormABP F n)
    {p : List (Fin A.edges.length)}
    (hp : ∀ pr ∈ adjPairs p, A.edges[pr.1.val].v = A.edges[pr.2.val].u) :
    ∀ pr ∈ adjPairs p.reverse, A.edges[pr.2.val].v = A.edges[pr.1.val].u := by
  have hrev_mem : ∀ (xs : List (Fin A.edges.length)) pr,
      pr ∈ adjPairs xs.reverse → (pr.2, pr.1) ∈ adjPairs xs := by
    intro xs pr hpr
    induction xs generalizing pr with
    | nil => simp [adjPairs] at hpr
    | cons a as ih =>
        cases as with
        | nil => simp [adjPairs] at hpr
        | cons b bs =>
            have hr : (a :: b :: bs).reverse = (b :: bs).reverse ++ [a] := by simp
            rw [hr] at hpr
            rcases adjPairs_append_pair (b :: bs).reverse a pr (by simp) hpr with h1 | ⟨hlast, h2⟩
            · exact List.mem_cons_of_mem _ (ih pr h1)
            · have hrev_gl : (b :: bs).reverse.getLast? = some b := by
                rw [List.getLast?_reverse]; rfl
              have hp1 : b = pr.1 := Option.some.inj (hrev_gl.symm.trans hlast)
              have heq : (pr.2, pr.1) = (a, b) := Prod.ext h2 hp1.symm
              rw [heq]; exact List.mem_cons_self
  intro pr hpr
  exact hp (pr.2, pr.1) (hrev_mem p pr hpr)

private theorem adjPairs_tail_bound {F : Type} {n : Nat} (A : NormABP F n) :
    ∀ (rs : List (Fin A.edges.length)),
      (∀ pr ∈ adjPairs rs, A.edges[pr.2.val].v = A.edges[pr.1.val].u) →
      match rs with
      | [] => True
      | k :: ks => ∀ k' ∈ ks, A.edges[k'.val].v ≤ A.edges[k.val].u
  | [], _ => trivial
  | [_], _ => fun _ h => by cases h
  | k :: k' :: ks, hadj => by
      have ih := adjPairs_tail_bound A (k' :: ks) fun pr hpr =>
        hadj pr (List.mem_cons_of_mem _ hpr)
      have huv : A.edges[k'.val].v = A.edges[k.val].u := hadj (k, k') List.mem_cons_self
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_of_eq huv
      · have hwf := A.wf _ (List.getElem_mem k'.isLt)
        exact le_trans (ih z hz') (huv ▸ le_of_lt hwf.1)

private theorem chainBlocks_cons {F : Type} {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) (ks : List (Fin A.edges.length)) :
    chainBlocks A (k :: ks) =
      .v ⟨A.edges[k.val].v, (A.wf _ (List.getElem_mem k.isLt)).2⟩ ::
        (wireSlots A k ++ chainBlocks A ks) := by
  simp only [chainBlocks, List.flatMap_cons, List.cons_append, List.append_assoc]

private theorem chainBlocks_no_back {F : Type} [CommRing F] {n : Nat} (A : NormABP F n) :
    ∀ (rs : List (Fin A.edges.length)) (s : SideSlot A.V A.edges.length (normCrossings A).length),
      s ∈ chainBlocks A rs → s ≠ .back
  | [], _, hs => by
      simp only [chainBlocks, List.flatMap_nil, List.nil_append, List.mem_singleton] at hs
      rw [hs]; intro hb; cases hb
  | k :: ks, s, hs => by
      rw [chainBlocks_cons] at hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · intro hb; cases hb
      · rcases List.mem_append.mp hs' with h1 | h1
        · rcases (wireSlots_props A k).2.2.2.1 s h1 with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
            (rw [h]; intro hb; cases hb)
        · exact chainBlocks_no_back A ks s h1

private theorem chainBlocks_v_mem {F : Type} [CommRing F] {n : Nat} (A : NormABP F n) :
    ∀ (rs : List (Fin A.edges.length))
      (s : SideSlot A.V A.edges.length (normCrossings A).length) (s' : Fin A.V),
      s ∈ chainBlocks A rs → s = .v s' →
      (∃ k ∈ rs, s'.val = A.edges[k.val].v) ∨ s'.val = 0
  | [], s, s', hs, h => by
      simp only [chainBlocks, List.flatMap_nil, List.nil_append, List.mem_singleton] at hs
      rw [hs] at h; obtain rfl := SideSlot.v.inj h; exact Or.inr rfl
  | k :: ks, s, s', hs, h => by
      rw [chainBlocks_cons] at hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · obtain rfl := SideSlot.v.inj h; exact Or.inl ⟨k, List.mem_cons_self, rfl⟩
      · rcases List.mem_append.mp hs' with h1 | h1
        · rcases (wireSlots_props A k).2.2.2.1 s h1 with ⟨_, he⟩ | ⟨_, he, _⟩ | ⟨_, he, _⟩ <;>
            (rw [h] at he; cases he)
        · rcases chainBlocks_v_mem A ks s s' h1 h with ⟨k', hk', hkv⟩ | hv0
          · exact Or.inl ⟨k', List.mem_cons_of_mem _ hk', hkv⟩
          · exact Or.inr hv0

private theorem chainBlocks_no_cross_hex {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) {c : Fin (normCrossings A).length} {q₁ q₂ : Fin 3}
    (hq1 : .hex c q₁ ∈ wireSlots A k) :
    ∀ (rs : List (Fin A.edges.length)),
      (∀ k' ∈ rs, A.edges[k'.val].v ≤ A.edges[k.val].u) →
      .hex c q₂ ∈ chainBlocks A rs → False
  | [], _, hb => by
      simp only [chainBlocks, List.flatMap_nil, List.nil_append, List.mem_singleton] at hb
      cases hb
  | k' :: ks', hle, hb => by
      rw [chainBlocks_cons] at hb
      rcases List.mem_cons.mp hb with hc | hb'
      · cases hc
      · rcases List.mem_append.mp hb' with h1 | h2
        · have hb1 := wireSlot_hex_bounds A k hq1
          have hb2 := wireSlot_hex_bounds A k' h1
          have hk' := hle k' List.mem_cons_self
          have hmul_bd : A.edges[k'.val].v * vertStride A.edges.length ≤
              A.edges[k.val].u * vertStride A.edges.length :=
            Nat.mul_le_mul_right _ hk'
          dsimp only at hb1 hb2; omega
        · exact chainBlocks_no_cross_hex A k hq1 ks' (fun z hz => hle z (List.mem_cons_of_mem _ hz)) h2

private theorem chainBlocks_no_seg_lt {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) (s : Fin 4) :
    ∀ (rs : List (Fin A.edges.length)),
      (∀ k' ∈ rs, A.edges[k'.val].v ≤ A.edges[k.val].u) →
      SideSlot.seg k s ∈ chainBlocks A rs → False
  | [], _, hs => by
      simp only [chainBlocks, List.flatMap_nil, List.nil_append, List.mem_singleton] at hs
      cases hs
  | k' :: ks', hle, hs => by
      rw [chainBlocks_cons] at hs
      rcases List.mem_cons.mp hs with hc | hs'
      · cases hc
      · rcases List.mem_append.mp hs' with h1 | h2
        · rcases (wireSlots_props A k').2.2.2.1 _ h1 with ⟨_, hseg⟩ | ⟨_, hseg, _⟩ | ⟨_, hseg, _⟩
          · have hk_eq : k = k' := (SideSlot.seg.inj hseg).1
            have hwf := A.wf _ (List.getElem_mem k.isLt)
            have hk' := hle k' List.mem_cons_self
            subst hk_eq; omega
          · cases hseg
          · cases hseg
        · exact chainBlocks_no_seg_lt A k s ks' (fun z hz => hle z (List.mem_cons_of_mem _ hz)) h2

private theorem adjPairs_mem_cons {α : Type} (x : α) :
    ∀ (xs : List α) {p : α × α}, p ∈ adjPairs xs → p ∈ adjPairs (x :: xs)
  | [], _, h => by simp [adjPairs] at h
  | _ :: _, _, h => List.mem_cons_of_mem _ h

private theorem chainBlocks_disjoint_props {F : Type} [CommRing F] {n : Nat} (A : NormABP F n) :
    ∀ (rs : List (Fin A.edges.length)),
      (∀ pr ∈ adjPairs rs, A.edges[pr.2.val].v = A.edges[pr.1.val].u) →
      (chainBlocks A rs).Nodup ∧
      (∀ s ∈ chainBlocks A rs, s ≠ .back) ∧
      (∀ c q₁ q₂, .hex c q₁ ∈ chainBlocks A rs → .hex c q₂ ∈ chainBlocks A rs →
        q₁ = q₂ ∧ q₁.val < 2) ∧
      (∀ s ∈ chainBlocks A rs, ∀ s', s = .v s' →
        (∃ k ∈ rs, s'.val = A.edges[k.val].v) ∨ s'.val = 0)
  | [], _ => by
      refine ⟨List.nodup_singleton _, fun s hs => chainBlocks_no_back A [] s hs,
        fun _ _ _ h _ => ?_, fun s hs s' heq => chainBlocks_v_mem A [] s s' hs heq⟩
      simp only [chainBlocks, List.flatMap_nil, List.nil_append, List.mem_singleton] at h
      cases h
  | k :: ks, hadj => by
      have ih := chainBlocks_disjoint_props A ks fun pr hpr =>
        hadj pr (adjPairs_mem_cons k ks hpr)
      have htail_bd := adjPairs_tail_bound A (k :: ks) hadj
      dsimp only at htail_bd
      have hwf := A.wf _ (List.getElem_mem k.isLt)
      have hmem_cb : ∀ s ∈ wireSlots A k, s ≠ .v ⟨A.edges[k.val].v, hwf.2⟩ := by
        intro s hs heq
        rcases (wireSlots_props A k).2.2.2.1 s hs with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
          (rw [heq] at h; cases h)
      have hmem_tail_v : ∀ s ∈ chainBlocks A ks, s ≠ .v ⟨A.edges[k.val].v, hwf.2⟩ := by
        intro s hs heq
        rcases chainBlocks_v_mem A ks s ⟨A.edges[k.val].v, hwf.2⟩ hs heq with ⟨k', hk', hkv⟩ | hv0
        · dsimp only at hkv
          have hbd := htail_bd k' hk'
          omega
        · dsimp only at hv0
          omega
      have hdisj_wks : ∀ s, s ∈ wireSlots A k → s ∉ chainBlocks A ks := by
        intro s hs1 hs2
        rcases (wireSlots_props A k).2.2.2.1 s hs1 with ⟨s', rfl⟩ | ⟨c, rfl, _⟩ | ⟨c, rfl, _⟩
        · exact chainBlocks_no_seg_lt A k s' ks htail_bd hs2
        · exact chainBlocks_no_cross_hex A k hs1 ks htail_bd hs2
        · exact chainBlocks_no_cross_hex A k hs1 ks htail_bd hs2
      have hnd_app : (wireSlots A k ++ chainBlocks A ks).Nodup :=
        List.nodup_append.mpr ⟨(wireSlots_props A k).1, ih.1, fun a ha b hb heq =>
          hdisj_wks a ha (heq ▸ hb)⟩
      have hnd_all : (chainBlocks A (k :: ks)).Nodup := by
        rw [chainBlocks_cons, List.nodup_cons]
        refine ⟨fun h => ?_, hnd_app⟩
        rcases List.mem_append.mp h with h1 | h1
        · exact hmem_cb _ h1 rfl
        · exact hmem_tail_v _ h1 rfl
      refine ⟨hnd_all, fun s hs => chainBlocks_no_back A (k :: ks) s hs, fun c q₁ q₂ h1 h2 => ?_,
        fun s hs s' h => chainBlocks_v_mem A (k :: ks) s s' hs h⟩
      have hport2 : ∀ q, .hex c q ∈ wireSlots A k → q.val < 2 := fun q hq => by
        rcases (wireSlots_props A k).2.2.2.1 _ hq with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
        · cases h
        · rw [(SideSlot.hex.inj h).2]; decide
        · rw [(SideSlot.hex.inj h).2]; decide
      rw [chainBlocks_cons] at h1 h2
      rcases List.mem_cons.mp h1 with h1_hd | h1_tl
      · cases h1_hd
      · rcases List.mem_cons.mp h2 with h2_hd | h2_tl
        · cases h2_hd
        · rcases List.mem_append.mp h1_tl with h1a | h1b <;>
          rcases List.mem_append.mp h2_tl with h2a | h2b
          · exact ⟨wireSlot_hex_same_eq A k h1a h2a, hport2 _ h1a⟩
          · exact False.elim (chainBlocks_no_cross_hex A k h1a ks htail_bd h2b)
          · exact False.elim (chainBlocks_no_cross_hex A k h2a ks htail_bd h1b)
          · exact ih.2.2.1 c q₁ q₂ h1b h2b

private theorem chainBlocks_edge_prod {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (A : NormABP F n) (ι : F →+* S) (x : Fin n → S) :
    ∀ (rs : List (Fin A.edges.length)) (_hne : rs ≠ []),
      (∀ pr ∈ adjPairs rs, A.edges[pr.2.val].v = A.edges[pr.1.val].u) →
      (∀ l, rs.getLast? = some l → A.edges[l.val].u = 0) →
      ((adjPairs (chainBlocks A rs)).map fun pr =>
        (bipEdgeLabel (abpBipEdges A (normCrossings A)) (sideToFin pr.1) (sideToFin pr.2)).eval ι x).prod =
      (rs.map fun k => A.edges[k.val].label.eval ι x).prod
  | [], hne, _, _ => absurd rfl hne
  | [k], _, _, hlast => by
      have hu0 : A.edges[k.val].u = 0 := hlast k rfl
      have hwf := A.wf _ (List.getElem_mem k.isLt)
      let v0 : SideSlot A.V A.edges.length (normCrossings A).length :=
        .v ⟨0, by have := A.hV; omega⟩
      have hv0 : v0 = .v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩ :=
        congrArg SideSlot.v (Fin.ext hu0.symm)
      have hcb1 : chainBlocks A [k] =
          [.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k ++ [v0] := by
        simp [chainBlocks, v0, List.cons_append]
      rw [hcb1, wireEdge_step_prod A ι x k v0 hv0]
      simp
  | k :: k' :: rest, _, hadj, hlast => by
      have ih := chainBlocks_edge_prod A ι x (k' :: rest) (List.cons_ne_nil _ _)
        (fun pr hpr => hadj pr (List.mem_cons_of_mem _ hpr))
        (fun l hl => hlast l (by simpa using hl))
      have huv : A.edges[k'.val].v = A.edges[k.val].u := hadj (k, k') List.mem_cons_self
      have hwf := A.wf _ (List.getElem_mem k.isLt)
      have hwf' := A.wf _ (List.getElem_mem k'.isLt)
      let uk : SideSlot A.V A.edges.length (normCrossings A).length :=
        .v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩
      have huk_eq : SideSlot.v ⟨A.edges[k'.val].v, hwf'.2⟩ = uk := by
        congr 1; exact Fin.ext huv
      have hcb_split : chainBlocks A (k :: k' :: rest) =
          ([.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k) ++
            (uk :: (wireSlots A k' ++ chainBlocks A rest)) := by
        simp [chainBlocks, huk_eq, List.flatMap_cons, List.cons_append, List.append_assoc]
      have hcb_tail : chainBlocks A (k' :: rest) =
          uk :: (wireSlots A k' ++ chainBlocks A rest) := by
        simp [chainBlocks, huk_eq, List.flatMap_cons, List.cons_append, List.append_assoc]
      have hadj_split : ∀ {α : Type} (xs : List α) (y : α) (ys : List α) (f : α × α → S),
          ((adjPairs (xs ++ y :: ys)).map f).prod =
          ((adjPairs (xs ++ [y])).map f).prod * ((adjPairs (y :: ys)).map f).prod := by
        intro α xs y ys f
        induction xs with
        | nil => simp [adjPairs]
        | cons a as iha =>
            cases as with
            | nil => simp [adjPairs]
            | cons b bs =>
                dsimp only [List.cons_append, adjPairs] at iha ⊢
                rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, iha, mul_assoc]
      rw [hcb_split, hadj_split, ← hcb_tail, ih, wireEdge_step_prod A ι x k uk rfl]
      simp

private theorem pathMainSlots_props {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (A : NormABP F n) (ι : F →+* S) (x : Fin n → S)
    {p : List (Fin A.edges.length)} (hp : p ∈ abpPathsTo A (A.V - 1)) :
    let ms := pathMainSlots A p
    ms.Nodup ∧ 3 ≤ ms.length ∧
    ms.head? = some .back ∧
    ms.getLast? = some (.v ⟨0, by have := A.hV; omega⟩) ∧
    (∀ pr ∈ adjPairs ms, ∃ e ∈ abpRawEdges A (normCrossings A),
      e.u = pr.1 ∧ e.v = pr.2 ∧ sameHex pr.1 pr.2 = false) ∧
    (∀ c : Fin (normCrossings A).length, ∀ q₁ q₂ : Fin 3,
      .hex c q₁ ∈ ms → .hex c q₂ ∈ ms → q₁ = q₂ ∧ q₁.val < 2) ∧
    ((adjPairs ms).map fun pr =>
      (bipEdgeLabel (abpBipEdges A (normCrossings A)) (sideToFin pr.1) (sideToFin pr.2)).eval ι x).prod =
      pathProd A ι x p := by
  intro ms
  obtain ⟨hne, hk0, k0, kl, _, hkl_eq, _, hvV⟩ := abpPathsTo_last_v A hp
  obtain ⟨_, _, _, _, hp_ch, hp_ep⟩ := (abpPathsTo_props A (A.V - 1)).2 p hp
  have hrev_adj : ∀ pr ∈ adjPairs p.reverse, A.edges[pr.2.val].v = A.edges[pr.1.val].u :=
    rev_chain_adjPairs A hp_ch
  have hrev_ne : p.reverse ≠ [] := by simpa using hne
  have hrev_last : ∀ l, p.reverse.getLast? = some l → A.edges[l.val].u = 0 := fun l hl => by
    obtain ⟨k0', _, hhead, _, hu0', _⟩ := hp_ep hne
    rw [List.getLast?_reverse] at hl
    have heq : k0' = l := Option.some.inj (hhead.symm.trans hl)
    rw [← heq]; exact hu0'
  have hcb_props := chainBlocks_props A p.reverse hrev_ne hrev_adj hrev_last
  have hdt := chainBlocks_disjoint_props A p.reverse hrev_adj
  have hms_eq : ms = .back :: chainBlocks A p.reverse := rfl
  have hrev_head : p.reverse.head? = some kl := by
    rw [List.head?_reverse, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hk0 Nat.one_pos)]
    exact congrArg some hkl_eq
  have hcb_head : (chainBlocks A p.reverse).head? =
      some (.v ⟨A.V - 1, by have := A.hV; omega⟩) := by
    rw [hcb_props.1, hrev_head]
    dsimp only [Option.map]; congr 2; exact Fin.ext hvV
  have hcb_ne : chainBlocks A p.reverse ≠ [] := by
    intro h; rw [h] at hcb_head; cases hcb_head
  obtain ⟨hd_cb, tl_cb, hcb_decomp⟩ := List.exists_cons_of_ne_nil hcb_ne
  have hhd_eq : hd_cb = .v ⟨A.V - 1, by have := A.hV; omega⟩ := by
    rw [hcb_decomp] at hcb_head; exact Option.some.inj hcb_head
  have hnd_ms : ms.Nodup := by
    rw [hms_eq, List.nodup_cons]
    exact ⟨fun hm => hdt.2.1 .back hm rfl, hdt.1⟩
  have h3_ms : 3 ≤ ms.length := by
    have htl_ne : tl_cb ≠ [] := by
      intro h
      rw [hcb_decomp, h] at hcb_props
      have hl' := hcb_props.2.1
      rw [hhd_eq] at hl'
      simp only [List.getLast?_singleton, Option.some.injEq] at hl'
      have hV := A.hV
      have hv := congrArg Fin.val (SideSlot.v.inj hl')
      dsimp only at hv; omega
    obtain ⟨a2, as2, htl_decomp⟩ := List.exists_cons_of_ne_nil htl_ne
    rw [hms_eq, hcb_decomp, htl_decomp]; simp
  have hlast_ms : ms.getLast? = some (.v ⟨0, by have := A.hV; omega⟩) := by
    rw [hms_eq, hcb_decomp]
    change (hd_cb :: tl_cb).getLast? = some (.v ⟨0, by have := A.hV; omega⟩)
    rw [← hcb_decomp]; exact hcb_props.2.1
  have hadj_ms : ∀ pr ∈ adjPairs ms, ∃ e ∈ abpRawEdges A (normCrossings A),
      e.u = pr.1 ∧ e.v = pr.2 ∧ sameHex pr.1 pr.2 = false := by
    intro pr hpr
    rw [hms_eq, hcb_decomp, adjPairs] at hpr
    rcases List.mem_cons.mp hpr with rfl | hrest
    · rw [hhd_eq]
      let s0 : Int := if A.V % 2 = 0 then 1 else -1
      have hs0 : s0 = 1 ∨ s0 = -1 := by dsimp only [s0]; split_ifs <;> simp
      refine ⟨⟨.back, .v ⟨A.V - 1, by have := A.hV; omega⟩, s0, hs0, .const 1⟩, ?_, rfl, rfl, rfl⟩
      dsimp only [abpRawEdges]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    · rw [← hcb_decomp] at hrest
      obtain ⟨e, he, hu, hv, _⟩ := hcb_props.2.2 pr hrest
      refine ⟨e, he, hu, hv, ?_⟩
      cases hsh : sameHex pr.1 pr.2 with
      | false => rfl
      | true =>
          exfalso
          rcases (sameHex_iff _ _).mp hsh with ⟨c, a, b, h1, h2⟩
          obtain ⟨hneq, _⟩ := hdt.2.2.1 c a b
            (h1 ▸ (adjPairs_mem_sides _ pr hrest).1)
            (h2 ▸ (adjPairs_mem_sides _ pr hrest).2)
          subst hneq
          obtain ⟨t, ht, htp⟩ := adjPairs_exists_getElem _ pr hrest
          let cb := chainBlocks A p.reverse
          have h12 : cb[t]'(Nat.lt_of_succ_lt ht) = cb[t + 1]'ht := by
            dsimp only [cb]
            rw [← (Prod.mk.inj htp).1, ← (Prod.mk.inj htp).2, h1, h2]
          have hinj := List.nodup_iff_injective_getElem.mp hdt.1
            (a₁ := ⟨t, Nat.lt_of_succ_lt ht⟩) (a₂ := ⟨t + 1, ht⟩) h12
          have hv := congrArg Fin.val hinj; dsimp only at hv; omega
  have hhex_ms : ∀ c q₁ q₂, .hex c q₁ ∈ ms → .hex c q₂ ∈ ms → q₁ = q₂ ∧ q₁.val < 2 := by
    intro c q₁ q₂ h1 h2
    rw [hms_eq] at h1 h2
    rcases List.mem_cons.mp h1 with h | h1'
    · cases h
    · rcases List.mem_cons.mp h2 with h | h2'
      · cases h
      · exact hdt.2.2.1 c q₁ q₂ h1' h2'
  have hprod_ms :
      ((adjPairs ms).map fun pr =>
        (bipEdgeLabel (abpBipEdges A (normCrossings A)) (sideToFin pr.1) (sideToFin pr.2)).eval ι x).prod =
      pathProd A ι x p := by
    have hfirst_val :
        (bipEdgeLabel (abpBipEdges A (normCrossings A))
          (sideToFin .back) (sideToFin hd_cb)).eval ι x = 1 := by
      rw [hhd_eq]
      let s0 : Int := if A.V % 2 = 0 then 1 else -1
      have hs0 : s0 = 1 ∨ s0 = -1 := by dsimp only [s0]; split_ifs <;> simp
      have he : (⟨.back, .v ⟨A.V - 1, by have := A.hV; omega⟩, s0, hs0, .const 1⟩ :
          RawBipEdge F n A.V A.edges.length (normCrossings A).length) ∈
          abpRawEdges A (normCrossings A) := by
        dsimp only [abpRawEdges]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      rw [bipEdgeLabel_eq_of_mem A _ _ he]
      simp [ABPLabel.eval]
    rw [hms_eq, hcb_decomp, adjPairs, List.map_cons, List.prod_cons, hfirst_val, one_mul,
      ← hcb_decomp, chainBlocks_edge_prod A ι x p.reverse hrev_ne hrev_adj hrev_last]
    dsimp only [pathProd]
    exact ((List.reverse_perm p).map fun k => A.edges[k.val].label.eval ι x).prod_eq
  exact ⟨hnd_ms, h3_ms, rfl, hlast_ms, hadj_ms, hhex_ms, hprod_ms⟩

private def slotSegZero? {V E C : Nat} : SideSlot V E C → Option (Fin E)
  | .seg k s => if s.val = 0 then some k else none
  | _ => none

private theorem pathMainSlots_inj {F : Type} {n : Nat} (A : NormABP F n)
    {p₁ p₂ : List (Fin A.edges.length)}
    (h : (pathMainSlots A p₁).map sideToFin = (pathMainSlots A p₂).map sideToFin) :
    p₁ = p₂ := by
  let ext : Fin (sideCard A.V A.edges.length (normCrossings A).length) → Option (Fin A.edges.length) :=
    fun x => slotSegZero? (finToSide x)
  have hext_side : ∀ s : SideSlot A.V A.edges.length (normCrossings A).length,
      ext (sideToFin s) = slotSegZero? s := fun s => by
    dsimp only [ext]; rw [finToSide_sideToFin]
  have hfm_chain : ∀ pPort (ls : List (Fin (normCrossings A).length)),
      ((wireChainSlots (V := A.V) (E := A.edges.length) pPort ls).map sideToFin).filterMap ext = [] := by
    intro pPort ls
    rw [List.filterMap_map]
    refine List.filterMap_eq_nil_iff.mpr fun s hs => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs
    simp [hext_side, slotSegZero?]
  have hfm_wire : ∀ k : Fin A.edges.length,
      ((wireSlots A k).map sideToFin).filterMap ext = [k] := fun k => by
    dsimp only [wireSlots]
    simp only [List.map_append, List.map_cons, List.map_nil, List.filterMap_append,
      List.filterMap_cons, List.filterMap_nil, hfm_chain, List.append_nil]
    simp [hext_side, slotSegZero?]
  have hfm_path : ∀ p : List (Fin A.edges.length),
      ((pathMainSlots A p).map sideToFin).filterMap ext = p.reverse := fun p => by
    dsimp only [pathMainSlots]
    simp only [List.map_cons, List.map_append, List.map_nil, List.filterMap_cons,
      List.filterMap_append, List.filterMap_nil]
    rw [show ext (sideToFin (.back : SideSlot A.V A.edges.length (normCrossings A).length)) = none by
        simp [hext_side, slotSegZero?],
      show ext (sideToFin (.v ⟨0, by have := A.hV; omega⟩ :
        SideSlot A.V A.edges.length (normCrossings A).length)) = none by
        simp [hext_side, slotSegZero?]]
    simp only [List.append_nil]
    clear h
    induction p.reverse with
    | nil => simp
    | cons k ks ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.filterMap_append,
          List.filterMap_cons]
        rw [show ext (sideToFin (.v ⟨A.edges[k.val].v, (A.wf _ (List.getElem_mem k.isLt)).2⟩)) = none by
            simp [hext_side, slotSegZero?],
          hfm_wire k, ih, List.singleton_append]
  have hrev := congrArg (List.filterMap ext) h
  rw [hfm_path p₁, hfm_path p₂] at hrev
  exact List.reverse_inj.mp hrev

private theorem chainCrossings_u_unique {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) :
    ∀ (ls : List (Fin C)) (w0 : SideSlot V E C), ls.Nodup →
      ∀ {e₁ e₂ : RawBipEdge F n V E C},
        e₁ ∈ (chainCrossings pPort w0 ls).1 →
        e₂ ∈ (chainCrossings pPort w0 ls).1 →
        e₁.u = e₂.u → e₁.v = e₂.v
  | [], _, _, _, _, h1, _, _ => by simp [chainCrossings] at h1
  | c :: cs, w0, hnd, e₁, e₂, h1, h2, hu => by
      obtain ⟨hc_nin, hcs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [chainCrossings] at h1 h2
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · obtain ⟨c', hc', hu2, _⟩ := chainCrossings_mem_cases pPort (.hex c pPort) cs h2'
        rw [hu2] at hu
        exact absurd ((SideSlot.hex.inj hu).1 ▸ hc') hc_nin
      · obtain ⟨c', hc', hu1, _⟩ := chainCrossings_mem_cases pPort (.hex c pPort) cs h1'
        rw [hu1] at hu
        exact absurd ((SideSlot.hex.inj hu).1.symm ▸ hc') hc_nin
      · exact chainCrossings_u_unique pPort cs (.hex c pPort) hcs_nd h1' h2' hu

private theorem wireEdges_seg_out {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) {e : RawBipEdge F n A.V A.edges.length (normCrossings A).length}
    (he : e ∈ wireEdgesOfEdge A (normCrossings A) k) (hne : e.u ≠ e.v)
    {s : Fin 4} (hs : e.u = .seg k s) :
    let hwf := A.wf _ (List.getElem_mem k.isLt)
    let cs := normCrossings A
    e.v =
      if s = 0 then .v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩
      else if s = 1 then
        (chainCrossings (F := F) (n := n) (1 : Fin 3) (.seg k 0) (riserCrossIdxs A cs k)).2
      else if s = 2 then
        (chainCrossings (F := F) (n := n) (0 : Fin 3) (.seg k 1) (trackCrossIdxs A cs k)).2
      else
        (chainCrossings (F := F) (n := n) (1 : Fin 3) (.seg k 2) (dropCrossIdxs A cs k)).2 := by
  dsimp only [wireEdgesOfEdge] at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
      (rfl | rfl | rfl)
  · obtain ⟨_, hs0⟩ := SideSlot.seg.inj hs; subst hs0; rfl
  · exact absurd rfl hne
  · obtain ⟨_, _, hu, _⟩ := chainCrossings_mem_cases 1 (.seg k 0) _ h_r
    rw [hu] at hs; cases hs
  · obtain ⟨_, hs1⟩ := SideSlot.seg.inj hs; subst hs1; rfl
  · exact absurd rfl hne
  · obtain ⟨_, _, hu, _⟩ := chainCrossings_mem_cases 0 (.seg k 1) _ h_t
    rw [hu] at hs; cases hs
  · obtain ⟨_, hs2⟩ := SideSlot.seg.inj hs; subst hs2; rfl
  · exact absurd rfl hne
  · obtain ⟨_, _, hu, _⟩ := chainCrossings_mem_cases 1 (.seg k 2) _ h_d
    rw [hu] at hs; cases hs
  · obtain ⟨_, hs3⟩ := SideSlot.seg.inj hs; subst hs3; rfl
  · exact absurd rfl hne
  · cases hs

private theorem rawEdge_unique_out_of_seg_or_hex {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {e₁ e₂ : RawBipEdge F n A.V A.edges.length (normCrossings A).length}
    (he1 : e₁ ∈ abpRawEdges A (normCrossings A)) (he2 : e₂ ∈ abpRawEdges A (normCrossings A))
    (hu : e₁.u = e₂.u) (hne1 : e₁.u ≠ e₁.v) (hne2 : e₂.u ≠ e₂.v)
    (hnh1 : ∀ c a b, ¬ (e₁.u = .hex c a ∧ e₁.v = .hex c b))
    (hnh2 : ∀ c a b, ¬ (e₂.u = .hex c a ∧ e₂.v = .hex c b))
    (hsh : (∃ k s, e₁.u = .seg k s) ∨ (∃ c p, e₁.u = .hex c p)) :
    e₁.v = e₂.v := by
  let cs := normCrossings A
  have hr_nd : ∀ k, (riserCrossIdxs A cs k).Nodup := fun _ => (List.nodup_finRange _).filter _
  have ht_nd : ∀ k, (trackCrossIdxs A cs k).Nodup := fun _ =>
    (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have hd_nd : ∀ k, (dropCrossIdxs A cs k).Nodup := fun _ =>
    List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
  have hmem_wire : ∀ {e : RawBipEdge F n A.V A.edges.length cs.length},
      e ∈ abpRawEdges A cs → e.u ≠ e.v →
      (∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b)) →
      ((∃ k s, e.u = .seg k s) ∨ (∃ c p, e.u = .hex c p)) →
      ∃ k : Fin A.edges.length, e ∈ wireEdgesOfEdge A cs k ∧
        ((∃ s : Fin 4, e.u = .seg k s) ∨
          (∃ c : Fin cs.length,
            (e.u = .hex c 1 ∧ cs[c.val].k = k ∧ cs[c.val].isDrop = false ∧
              e ∈ (chainCrossings 1 (.seg k 0) (riserCrossIdxs A cs k)).1) ∨
            (e.u = .hex c 0 ∧ cs[c.val].i = k ∧
              e ∈ (chainCrossings 0 (.seg k 1) (trackCrossIdxs A cs k)).1) ∨
            (e.u = .hex c 1 ∧ cs[c.val].k = k ∧ cs[c.val].isDrop = true ∧
              e ∈ (chainCrossings 1 (.seg k 2) (dropCrossIdxs A cs k)).1))) := by
    intro e he hne hnh hty
    dsimp only [abpRawEdges] at he
    simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
    rcases he with (((⟨v, hv⟩ | (rfl | rfl | rfl)) | ⟨c, hc⟩) | ⟨k, hk⟩)
    · split_ifs at hv; cases Option.some.inj hv
      rcases hty with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · rcases hty with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · rcases hty with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · rcases hty with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact False.elim (hnh c _ _ ⟨rfl, rfl⟩)
    · refine ⟨k, hk, ?_⟩
      dsimp only [wireEdgesOfEdge] at hk
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
          (rfl | rfl | rfl)
      · exact Or.inl ⟨0, rfl⟩
      · exact absurd rfl hne
      · obtain ⟨c, hc, hu', _, _, _⟩ := chainCrossings_mem_cases 1 (.seg k 0) _ h_r
        simp only [riserCrossIdxs, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and] at hc
        exact Or.inr ⟨c, Or.inl ⟨hu', hc.1, hc.2, h_r⟩⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact absurd rfl hne
      · obtain ⟨c, hc, hu', _, _, _⟩ := chainCrossings_mem_cases 0 (.seg k 1) _ h_t
        have hc' := (List.mergeSort_perm _ _).mem_iff.mp hc
        simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hc'
        exact Or.inr ⟨c, Or.inr (Or.inl ⟨hu', hc', h_t⟩)⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact absurd rfl hne
      · obtain ⟨c, hc, hu', _, _, _⟩ := chainCrossings_mem_cases 1 (.seg k 2) _ h_d
        simp only [dropCrossIdxs, List.mem_reverse, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and] at hc
        exact Or.inr ⟨c, Or.inr (Or.inr ⟨hu', hc.1, hc.2, h_d⟩)⟩
      · exact Or.inl ⟨3, rfl⟩
      · exact absurd rfl hne
      · rcases hty with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hty2 : (∃ k s, e₂.u = .seg k s) ∨ (∃ c p, e₂.u = .hex c p) := by
    rcases hsh with ⟨k, s, hk⟩ | ⟨c, p, hc⟩
    · exact Or.inl ⟨k, s, hu ▸ hk⟩
    · exact Or.inr ⟨c, p, hu ▸ hc⟩
  obtain ⟨k₁, hk1, hcl1⟩ := hmem_wire he1 hne1 hnh1 hsh
  obtain ⟨k₂, hk2, hcl2⟩ := hmem_wire he2 hne2 hnh2 hty2
  rcases hcl1 with ⟨s₁, hs1⟩ | ⟨c₁, (⟨h1u, h1k, h1d, h1m⟩ | ⟨h1u, h1i, h1m⟩ | ⟨h1u, h1k, h1d, h1m⟩)⟩ <;>
  rcases hcl2 with ⟨s₂, hs2⟩ | ⟨c₂, (⟨h2u, h2k, h2d, h2m⟩ | ⟨h2u, h2i, h2m⟩ | ⟨h2u, h2k, h2d, h2m⟩)⟩
  · rw [hs1, hs2] at hu
    obtain ⟨rfl, rfl⟩ := SideSlot.seg.inj hu
    exact (wireEdges_seg_out A k₁ hk1 hne1 hs1).trans (wireEdges_seg_out A k₁ hk2 hne2 hs2).symm
  · rw [hs1, h2u] at hu; cases hu
  · rw [hs1, h2u] at hu; cases hu
  · rw [hs1, h2u] at hu; cases hu
  · rw [h1u, hs2] at hu; cases hu
  · rw [h1u, h2u] at hu
    obtain ⟨rfl, _⟩ := SideSlot.hex.inj hu
    have hk_eq : k₁ = k₂ := h1k.symm.trans h2k
    subst hk_eq
    exact chainCrossings_u_unique 1 (riserCrossIdxs A cs k₁) (.seg k₁ 0) (hr_nd k₁)
      h1m h2m (h1u.trans h2u.symm)
  · rw [h1u, h2u] at hu; cases (SideSlot.hex.inj hu).2
  · rw [h1u, h2u] at hu
    obtain ⟨rfl, _⟩ := SideSlot.hex.inj hu
    rw [h1d] at h2d; cases h2d
  · rw [h1u, hs2] at hu; cases hu
  · rw [h1u, h2u] at hu; cases (SideSlot.hex.inj hu).2
  · rw [h1u, h2u] at hu
    obtain ⟨rfl, _⟩ := SideSlot.hex.inj hu
    have hk_eq : k₁ = k₂ := h1i.symm.trans h2i
    subst hk_eq
    exact chainCrossings_u_unique 0 (trackCrossIdxs A cs k₁) (.seg k₁ 1) (ht_nd k₁)
      h1m h2m (h1u.trans h2u.symm)
  · rw [h1u, h2u] at hu; cases (SideSlot.hex.inj hu).2
  · rw [h1u, hs2] at hu; cases hu
  · rw [h1u, h2u] at hu
    obtain ⟨rfl, _⟩ := SideSlot.hex.inj hu
    rw [h1d] at h2d; cases h2d
  · rw [h1u, h2u] at hu; cases (SideSlot.hex.inj hu).2
  · rw [h1u, h2u] at hu
    obtain ⟨rfl, _⟩ := SideSlot.hex.inj hu
    have hk_eq : k₁ = k₂ := h1k.symm.trans h2k
    subst hk_eq
    exact chainCrossings_u_unique 1 (dropCrossIdxs A cs k₁) (.seg k₁ 2) (hd_nd k₁)
      h1m h2m (h1u.trans h2u.symm)

private theorem nonLeaky_hv_out {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (v : Fin A.V) (e : RawBipEdge F n A.V A.edges.length (normCrossings A).length)
    (he : e ∈ abpRawEdges A (normCrossings A)) (hu : e.u = .v v) (hns : e.v ≠ .v v)
    (hnb : e.v ≠ .back) :
    ∃ k : Fin A.edges.length, A.edges[k.val].v = v.val ∧ e.v = .seg k 3 := by
  dsimp only [abpRawEdges] at he
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
  rcases he with (((⟨v', hv'⟩ | (rfl | rfl | rfl)) | ⟨c, hc⟩) | ⟨k, hk⟩)
  · split_ifs at hv'
    obtain rfl := Option.some.inj hv'
    exact absurd hu hns
  · cases hu
  · cases hu
  · exact absurd rfl hnb
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hu
  · dsimp only [wireEdgesOfEdge] at hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
        (rfl | rfl | rfl)
    · cases hu
    · cases hu
    · obtain ⟨_, _, h_u, _⟩ := chainCrossings_mem_cases 1 (.seg k 0) _ h_r; rw [h_u] at hu; cases hu
    · cases hu
    · cases hu
    · obtain ⟨_, _, h_u, _⟩ := chainCrossings_mem_cases 0 (.seg k 1) _ h_t; rw [h_u] at hu; cases hu
    · cases hu
    · cases hu
    · obtain ⟨_, _, h_u, _⟩ := chainCrossings_mem_cases 1 (.seg k 2) _ h_d; rw [h_u] at hu; cases hu
    · cases hu
    · cases hu
    · exact ⟨k, congrArg Fin.val (SideSlot.v.inj hu), rfl⟩

private theorem nonLeaky_no_sameHex_step {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length (normCrossings A).length)))
    (hpres : ValidPerm A σ) (hnl : ¬ IsLeaky A σ) :
    let ml := orbitList σ (sideToFin .back)
    ∀ t (ht : t + 1 < ml.length),
      sameHex (finToSide (ml[t]'(Nat.lt_of_succ_lt ht))) (finToSide (ml[t + 1]'ht)) = false := by
  intro ml t ht
  have hget : ∀ (k : Nat) (hk : k < ml.length), ml[k]'hk = (σ ^ k) (sideToFin .back) :=
    fun k _ => by simp only [ml, orbitList, List.getElem_map, List.getElem_range]
  have hstep : ∀ i (hi : i + 1 < ml.length), ml[i + 1]'hi = σ (ml[i]'(Nat.lt_of_succ_lt hi)) :=
    fun i hi => by rw [hget (i + 1) hi, hget i (Nat.lt_of_succ_lt hi), pow_succ', Equiv.Perm.mul_apply]
  cases hsh : sameHex (finToSide (ml[t]'(Nat.lt_of_succ_lt ht))) (finToSide (ml[t + 1]'ht)) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, a, b, hta, htb⟩ := (sameHex_iff _ _).mp hsh
      cases hopt : (getHexVisit A rfl σ hpres c).1 with
      | none =>
          exact (getHexVisit A rfl σ hpres c).2 hopt a
            (by rw [← hta, sideToFin_finToSide]; exact List.getElem_mem _)
      | some s =>
          rcases s with ⟨⟨qIn, pOut⟩, iMin, iMax, hiMin, hiMax, hspec⟩
          have hqp : qIn = pOut := by
            by_contra hne
            exact hnl ⟨hpres, c, qIn, pOut, ⟨iMin, iMax, hiMin, hiMax, hspec⟩, hopt, hne⟩
          subst hqp
          have hw1 := (hspec.2.2.2.2.2.2.2.1 t (Nat.lt_of_succ_lt ht)).mp ⟨a, hta⟩
          have hw2 := (hspec.2.2.2.2.2.2.2.1 (t + 1) ht).mp ⟨b, htb⟩
          have hi_lt : iMin + 1 ≤ iMax := by omega
          obtain ⟨p', hp'⟩ := (hspec.2.2.2.2.2.2.2.1 (iMin + 1) (by omega)).mpr ⟨by omega, hi_lt⟩
          have hnext : σ (sideToFin (.hex c qIn)) = ml[iMin + 1]'(by omega) := by
            have hq_eq : sideToFin (.hex c qIn) = ml[iMin]'hiMin := by
              rw [← hspec.2.2.2.2.2.1, sideToFin_finToSide]
            rw [hq_eq, ← hstep iMin (by omega)]
          have hsh' := hspec.2.2.2.2.2.2.2.2.1
          rw [hnext, hp'] at hsh'
          simp [sameHex] at hsh'

private theorem getElem_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length) :
    l₁[i]'h1 = l₂[i]'h2 := by
  subst h; rfl

private def wireTargetSlots {F : Type} {n : Nat} (A : NormABP F n) (k : Fin A.edges.length) :
    List (SideSlot A.V A.edges.length (normCrossings A).length) :=
  wireSlots A k ++ [.v ⟨A.edges[k.val].u,
    Nat.lt_trans (A.wf _ (List.getElem_mem k.isLt)).1 (A.wf _ (List.getElem_mem k.isLt)).2⟩]

private theorem wireTargetSlots_adj {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length)
    (ws : List (SideSlot A.V A.edges.length (normCrossings A).length))
    (hws : ws = wireTargetSlots A k) :
    ws.Nodup ∧
    ∀ (j : Nat) (hj : j + 1 < ws.length),
      ∃ e ∈ abpRawEdges A (normCrossings A),
        e.u = ws[j]'(Nat.lt_of_succ_lt hj) ∧ e.v = ws[j + 1]'hj ∧
        e.u ≠ e.v ∧
        (∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b)) ∧
        ((∃ k' s', e.u = .seg k' s') ∨ (∃ c p, e.u = .hex c p)) := by
  let cs := normCrossings A
  have hwf := A.wf _ (List.getElem_mem k.isLt)
  have hws_nd : ws.Nodup := by
    have hnd_w := (wireSlots_props A k).1
    have hnot : SideSlot.v (V := A.V) (E := A.edges.length) (C := cs.length)
        ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩ ∉ wireSlots A k := fun hm => by
      rcases (wireSlots_props A k).2.2.2.1 _ hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
    rw [hws]; dsimp only [wireTargetSlots]
    exact List.nodup_append.mpr ⟨hnd_w, List.nodup_singleton _, fun a ha b hb heq =>
      hnot ((List.mem_singleton.mp hb ▸ heq) ▸ ha)⟩
  refine ⟨hws_nd, fun j hj => ?_⟩
  have hmem_p : (ws[j]'(Nat.lt_of_succ_lt hj), ws[j + 1]'hj) ∈
      adjPairs ([.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k ++
        [.v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩]) := by
    have hp0 := adjPairs_getElem ws j hj
    have hcons : ([.v ⟨A.edges[k.val].v, hwf.2⟩] ++ wireSlots A k ++
        [.v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩]) =
        .v ⟨A.edges[k.val].v, hwf.2⟩ :: ws := by
      rw [hws]; dsimp only [wireTargetSlots]; simp
    rw [hcons]
    exact adjPairs_cons_mem _ ws _ hp0
  obtain ⟨e, he, hu, hv, _⟩ := (wireSlots_props A k).2.2.2.2 _ hmem_p
  dsimp only at hu hv
  have hne_uv : e.u ≠ e.v := fun heq => by
    rw [hu, hv] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hws_nd
      (a₁ := ⟨j, Nat.lt_of_succ_lt hj⟩) (a₂ := ⟨j + 1, hj⟩) heq
    have hval := congrArg Fin.val hinj; dsimp only at hval; omega
  obtain ⟨wk, hwk⟩ : ∃ wk, wk = wireSlots A k := ⟨wireSlots A k, rfl⟩
  have hws_app : ws = wk ++ [.v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩] := by
    rw [hws, hwk]; rfl
  have hlen_ws : ws.length = wk.length + 1 := by
    rw [hws_app, List.length_append, List.length_singleton]
  have hty : (∃ k' s', e.u = .seg k' s') ∨ (∃ c p, e.u = .hex c p) := by
    have hj_w : j < wk.length := by omega
    have hm_j : ws[j]'(Nat.lt_of_succ_lt hj) ∈ wk := by
      have heq_w : ws[j]'(Nat.lt_of_succ_lt hj) = wk[j]'hj_w :=
        (getElem_eq_of_eq hws_app j _ (by rw [List.length_append]; omega)).trans
          (List.getElem_append_left hj_w)
      rw [heq_w]; exact List.getElem_mem _
    rw [hu]
    rw [hwk] at hm_j
    rcases (wireSlots_props A k).2.2.2.1 _ hm_j with ⟨s', heq⟩ | ⟨c, heq, _⟩ | ⟨c, heq, _⟩
    · exact Or.inl ⟨k, s', heq⟩
    · exact Or.inr ⟨c, 1, heq⟩
    · exact Or.inr ⟨c, 0, heq⟩
  have hnh : ∀ c a b, ¬ (e.u = .hex c a ∧ e.v = .hex c b) := fun c a b ⟨h1, h2⟩ => by
    have hj_w : j < wk.length := by omega
    have hm_j : ws[j]'(Nat.lt_of_succ_lt hj) ∈ wk := by
      have heq_w : ws[j]'(Nat.lt_of_succ_lt hj) = wk[j]'hj_w :=
        (getElem_eq_of_eq hws_app j _ (by rw [List.length_append]; omega)).trans
          (List.getElem_append_left hj_w)
      rw [heq_w]; exact List.getElem_mem _
    rw [← hu, hwk] at hm_j
    by_cases hj1 : j + 1 < wk.length
    · have hm_j1 : ws[j + 1]'hj ∈ wk := by
        have heq_w : ws[j + 1]'hj = wk[j + 1]'hj1 :=
          (getElem_eq_of_eq hws_app (j + 1) _ (by rw [List.length_append]; omega)).trans
            (List.getElem_append_left hj1)
        rw [heq_w]; exact List.getElem_mem _
      rw [← hv, hwk] at hm_j1
      have hqb := wireSlot_hex_same_eq A k (h1 ▸ hm_j) (h2 ▸ hm_j1)
      rw [hqb] at h1
      exact hne_uv (h1.trans h2.symm)
    · have hj1_eq : j + 1 = wk.length := by omega
      have heq_uk : ws[j + 1]'hj =
          .v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩ := by
        refine (getElem_eq_of_eq hws_app (j + 1) _
          (by rw [List.length_append, List.length_singleton]; omega)).trans ?_
        rw [List.getElem_append_right (by omega)]
        simp [hj1_eq]
      exact False.elim (by cases (h2.symm.trans (hv.trans heq_uk)))
  exact ⟨e, he, hu, hv, hne_uv, hnh, hty⟩

private theorem nonLeaky_follow_wire {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length (normCrossings A).length)))
    (hpres : ValidPerm A σ) (hnl : ¬ IsLeaky A σ)
    (k : Fin A.edges.length) (t0 : Nat)
    (ml : List (Fin (sideCard A.V A.edges.length (normCrossings A).length)))
    (hml : ml = orbitList σ (sideToFin .back))
    (ht0 : t0 + 1 < ml.length)
    (hseg : finToSide ((σ ^ (t0 + 1)) (sideToFin .back)) = .seg k 3)
    (ws : List (SideSlot A.V A.edges.length (normCrossings A).length))
    (hws : ws = wireTargetSlots A k) :
    ∀ (j : Nat) (hj : j < ws.length), ∃ hlt : t0 + 1 + j < ml.length,
      ml[t0 + 1 + j]'hlt = sideToFin (ws[j]'hj) := by
  let cs := normCrossings A
  obtain ⟨hnd_ml, _, _, _, _, _, _⟩ := orbitList_props σ (sideToFin .back)
  obtain ⟨_, _, _, hlast_ml, _, _⟩ := mainList_props A rfl σ hpres
  rw [← hml] at hnd_ml hlast_ml
  have hget : ∀ (i : Nat) (hi : i < ml.length), ml[i]'hi = (σ ^ i) (sideToFin .back) :=
    fun i _ => by subst hml; simp only [orbitList, List.getElem_map, List.getElem_range]
  have hk3 : finToSide (ml[t0 + 1]'ht0) = .seg k 3 := by
    rw [hget (t0 + 1) ht0, hseg]
  have hstep : ∀ i (hi : i + 1 < ml.length), ml[i + 1]'hi = σ (ml[i]'(Nat.lt_of_succ_lt hi)) :=
    fun i hi => by rw [hget (i + 1) hi, hget i (Nat.lt_of_succ_lt hi), pow_succ', Equiv.Perm.mul_apply]
  have hno_same := nonLeaky_no_sameHex_step A σ hpres hnl
  rw [← hml] at hno_same
  have hml_ne : ∀ (t₁ t₂ : Nat) (h1 : t₁ < ml.length) (h2 : t₂ < ml.length),
      t₁ ≠ t₂ → ml[t₁]'h1 ≠ ml[t₂]'h2 := fun t₁ t₂ h1 h2 hne heq =>
    hne (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_ml
      (a₁ := ⟨t₁, h1⟩) (a₂ := ⟨t₂, h2⟩) heq))
  have hws_adj := (wireTargetSlots_adj A k ws hws).2
  obtain ⟨wk, hwk⟩ : ∃ wk, wk = wireSlots A k := ⟨wireSlots A k, rfl⟩
  have hwf := A.wf _ (List.getElem_mem k.isLt)
  have hws_app : ws = wk ++ [.v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩] := by
    rw [hws, wireTargetSlots, ← hwk]
  have hws_head : ws[0]'(by rw [hws_app, List.length_append, List.length_singleton]; omega) =
      .seg k 3 := by
    have hh := (wireSlots_props A k).2.1
    rw [← hwk] at hh
    have hne : wk ≠ [] := fun h => by rw [h] at hh; cases hh
    obtain ⟨a, as, hwk_c⟩ := List.exists_cons_of_ne_nil hne
    have ha0 : a = .seg k 3 := Option.some.inj (by simpa [hwk_c] using hh)
    subst ha0
    have hcons : ws = .seg k 3 :: (as ++ [.v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩]) := by
      rw [hws_app, hwk_c]; rfl
    have hpos : 0 < (.seg k 3 :: (as ++ [.v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩]) :
        List (SideSlot A.V A.edges.length (normCrossings A).length)).length := by simp
    exact (getElem_eq_of_eq hcons 0 _ hpos).trans rfl
  have hlen_ws : ws.length = wk.length + 1 := by
    rw [hws_app, List.length_append, List.length_singleton]
  intro j
  induction j with
  | zero =>
      intro hj
      refine ⟨ht0, ?_⟩
      change ml[t0 + 1]'ht0 = sideToFin (ws[0]'hj)
      rw [hws_head, ← hk3, sideToFin_finToSide]
  | succ j ih =>
      intro hj1
      obtain ⟨hlt, hmeq⟩ := ih (Nat.lt_of_succ_lt hj1)
      have hnot_last : t0 + 1 + j ≠ ml.length - 1 := by
        intro hlast
        have heqv : ml[t0 + 1 + j]'hlt = sideToFin (.v ⟨0, by have := A.hV; omega⟩) := by
          have h1 : ml[t0 + 1 + j]'hlt = ml[ml.length - 1]'(by omega) := by congr 1
          rw [h1, hlast_ml (by omega)]
        rw [hmeq] at heqv
        have hweqv := sideToFin_inj heqv
        have hj_w : j < wk.length := by omega
        have hmem_w : ws[j]'(Nat.lt_of_succ_lt hj1) ∈ wk := by
          have heq_w : ws[j]'(Nat.lt_of_succ_lt hj1) = wk[j]'hj_w :=
            (getElem_eq_of_eq hws_app j _ (by rw [List.length_append]; omega)).trans
              (List.getElem_append_left hj_w)
          rw [heq_w]; exact List.getElem_mem _
        rw [hweqv, hwk] at hmem_w
        rcases (wireSlots_props A k).2.2.2.1 _ hmem_w with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
      have hlt1 : t0 + 1 + (j + 1) < ml.length := by omega
      refine ⟨hlt1, ?_⟩
      obtain ⟨e₀, he₀, hu₀, hv₀, hne₀, hnh₀, hty₀⟩ := hws_adj j hj1
      obtain ⟨eσ, heσ, huσ, hvσ⟩ := rawEdgeOfPerm A cs σ hpres (ws[j]'(Nat.lt_of_succ_lt hj1))
      have hnxt_eq : σ (sideToFin (ws[j]'(Nat.lt_of_succ_lt hj1))) =
          ml[t0 + 1 + (j + 1)]'hlt1 := by
        rw [← hmeq, ← hstep (t0 + 1 + j) (by simpa [Nat.add_assoc] using hlt1)]
        congr 1
      have hvσ' : eσ.v = finToSide (ml[t0 + 1 + (j + 1)]'hlt1) := by
        rw [hvσ, hnxt_eq]
      have hne_σ : eσ.u ≠ eσ.v := fun h => by
        rw [huσ, hvσ'] at h
        have heqs : sideToFin (ws[j]'(Nat.lt_of_succ_lt hj1)) = ml[t0 + 1 + (j + 1)]'hlt1 := by
          have := congrArg sideToFin h
          simp only [sideToFin_finToSide] at this
          exact this
        rw [← hmeq] at heqs
        exact hml_ne (t0 + 1 + j) (t0 + 1 + (j + 1)) hlt hlt1 (by omega) heqs
      have hnh_σ : ∀ c a b, ¬ (eσ.u = .hex c a ∧ eσ.v = .hex c b) := fun c a b ⟨h1, h2⟩ => by
        rw [huσ] at h1; rw [hvσ'] at h2
        have hsh := hno_same (t0 + 1 + j) (by simpa [Nat.add_assoc] using hlt1)
        have h1' : finToSide (ml[t0 + 1 + j]'hlt) = .hex c a := by rw [hmeq, finToSide_sideToFin, h1]
        have h2' : finToSide (ml[t0 + 1 + j + 1]'(by simpa [Nat.add_assoc] using hlt1)) =
            .hex c b := by
          simpa [Nat.add_assoc] using h2
        rw [h1', h2'] at hsh; simp [sameHex] at hsh
      have hev_eq := rawEdge_unique_out_of_seg_or_hex A he₀ heσ (hu₀.trans huσ.symm)
        hne₀ hne_σ hnh₀ hnh_σ hty₀
      rw [← hv₀, hev_eq, hvσ', sideToFin_finToSide]

private theorem nonLeaky_follow_wire_split {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length (normCrossings A).length)))
    (hpres : ValidPerm A σ) (hnl : ¬ IsLeaky A σ)
    (k : Fin A.edges.length) (t0 : Nat)
    (ml : List (Fin (sideCard A.V A.edges.length (normCrossings A).length)))
    (hml : ml = orbitList σ (sideToFin .back))
    (ht0 : t0 + 1 < ml.length)
    (hseg : finToSide ((σ ^ (t0 + 1)) (sideToFin .back)) = .seg k 3)
    (wk : List (SideSlot A.V A.edges.length (normCrossings A).length))
    (hwk : wk = wireSlots A k) :
    (∀ (j : Nat) (hj : j < wk.length), ∃ hlt : t0 + 1 + j < ml.length,
      ml[t0 + 1 + j]'hlt = sideToFin (wk[j]'hj)) ∧
    ∃ hlt : t0 + 1 + wk.length < ml.length,
      ml[t0 + 1 + wk.length]'hlt = sideToFin (.v ⟨A.edges[k.val].u,
        Nat.lt_trans (A.wf _ (List.getElem_mem k.isLt)).1 (A.wf _ (List.getElem_mem k.isLt)).2⟩) := by
  have hwf := A.wf _ (List.getElem_mem k.isLt)
  let uk : SideSlot A.V A.edges.length (normCrossings A).length :=
    .v ⟨A.edges[k.val].u, Nat.lt_trans hwf.1 hwf.2⟩
  have hws_app : wk ++ [uk] = wireTargetSlots A k := by
    rw [hwk]; rfl
  have hfw := nonLeaky_follow_wire A σ hpres hnl k t0 ml hml ht0 hseg (wk ++ [uk]) hws_app
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj' : j < (wk ++ [uk]).length := by rw [List.length_append, List.length_singleton]; omega
    obtain ⟨hlt, hmeq⟩ := hfw j hj'
    refine ⟨hlt, ?_⟩
    rwa [List.getElem_append_left hj] at hmeq
  · have hW' : wk.length < (wk ++ [uk]).length := by
      rw [List.length_append, List.length_singleton]; omega
    obtain ⟨hlt, hmeq⟩ := hfw wk.length hW'
    refine ⟨hlt, ?_⟩
    rw [List.getElem_append_right (le_refl _)] at hmeq
    simpa using hmeq

private theorem nonLeaky_orbitList_eq_pathMainSlots {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length (normCrossings A).length)))
    (hpres : ValidPerm A σ) (hnl : ¬ IsLeaky A σ) :
    ∃ p ∈ abpPathsTo A (A.V - 1),
      orbitList σ (sideToFin .back) = (pathMainSlots A p).map sideToFin := by
  let cs := normCrossings A
  let ml := orbitList σ (sideToFin .back)
  obtain ⟨hnd_ml, _, _, _, _, _, _⟩ := orbitList_props σ (sideToFin .back)
  obtain ⟨_, hm0, hm1, hlast_ml, _, _⟩ := mainList_props A rfl σ hpres
  have hget : ∀ (k : Nat) (hk : k < ml.length), ml[k]'hk = (σ ^ k) (sideToFin .back) :=
    fun k _ => by simp only [ml, orbitList, List.getElem_map, List.getElem_range]
  have hstep : ∀ t (ht : t + 1 < ml.length), ml[t + 1]'ht = σ (ml[t]'(Nat.lt_of_succ_lt ht)) :=
    fun t ht => by rw [hget (t + 1) ht, hget t (Nat.lt_of_succ_lt ht), pow_succ', Equiv.Perm.mul_apply]
  have hml_ne : ∀ (t₁ t₂ : Nat) (h1 : t₁ < ml.length) (h2 : t₂ < ml.length),
      t₁ ≠ t₂ → ml[t₁]'h1 ≠ ml[t₂]'h2 := fun t₁ t₂ h1 h2 hne heq =>
    hne (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_ml
      (a₁ := ⟨t₁, h1⟩) (a₂ := ⟨t₂, h2⟩) heq))
  have hextract : ∀ (v : Nat) (hv : v < A.V) (t0 : Nat) (ht0 : t0 < ml.length),
      1 ≤ t0 →
      finToSide (ml[t0]'ht0) = .v ⟨v, hv⟩ →
      ∃ rs : List (Fin A.edges.length),
        rs.reverse ∈ abpPathsTo A v ∧
        ml.drop t0 = (chainBlocks A rs).map sideToFin := by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih =>
        intro hv t0 ht0 _ hmv
        by_cases hv0 : v = 0
        · subst hv0
          have ht_last : t0 = ml.length - 1 := by
            by_contra hne
            have heqv : ml[t0]'ht0 = ml[ml.length - 1]'(by omega) := by
              rw [hlast_ml (by omega), ← hmv, sideToFin_finToSide]
            exact hml_ne t0 (ml.length - 1) ht0 (by omega) hne heqv
          refine ⟨[], ?_, ?_⟩
          · rw [List.reverse_nil, abpPathsTo]; simp
          · subst ht_last
            rw [List.drop_eq_getElem_cons ht0]
            have hdnil : ml.drop (ml.length - 1 + 1) = [] := by
              rw [List.drop_eq_nil_iff]; omega
            rw [hdnil, show ml[ml.length - 1]'ht0 = sideToFin (.v ⟨0, hv⟩) by
              rw [← hmv, sideToFin_finToSide]]
            simp [chainBlocks]
        · have ht_lt_last : t0 < ml.length - 1 := by
            by_contra hge
            have heq : t0 = ml.length - 1 := by omega
            have heqv : ml[t0]'ht0 = ml[ml.length - 1]'(by omega) := by congr 1
            rw [hlast_ml (by omega)] at heqv
            have hcon := congrArg finToSide heqv
            rw [hmv, finToSide_sideToFin] at hcon
            exact hv0 (congrArg Fin.val (SideSlot.v.inj hcon))
          have ht01 : t0 + 1 < ml.length := by omega
          obtain ⟨eσ, heσ, huσ, hvσ⟩ := rawEdgeOfPerm A cs σ hpres (.v ⟨v, hv⟩)
          have hnxt_eq : σ (sideToFin (.v ⟨v, hv⟩)) = ml[t0 + 1]'ht01 := by
            rw [← hmv, sideToFin_finToSide, ← hstep t0 ht01]
          have hvσ' : eσ.v = finToSide (ml[t0 + 1]'ht01) := by rw [hvσ, hnxt_eq]
          have hne_v : eσ.v ≠ .v ⟨v, hv⟩ := fun h => by
            rw [hvσ'] at h
            have heqv := congrArg sideToFin h
            rw [sideToFin_finToSide, ← hmv, sideToFin_finToSide] at heqv
            exact hml_ne (t0 + 1) t0 ht01 ht0 (by omega) heqv
          have hnb : eσ.v ≠ .back := fun h => by
            rw [hvσ'] at h
            have heqb := congrArg sideToFin h
            rw [sideToFin_finToSide, ← hm0 (by omega)] at heqb
            exact hml_ne (t0 + 1) 0 ht01 (by omega) (by omega) heqb
          obtain ⟨k, hkv, hk3⟩ := nonLeaky_hv_out A ⟨v, hv⟩ eσ heσ huσ hne_v hnb
          have hk3' : finToSide ((σ ^ (t0 + 1)) (sideToFin .back)) = .seg k 3 := by
            rw [← hget (t0 + 1) ht01]
            exact hk3 ▸ hvσ'.symm
          have hwf := A.wf _ (List.getElem_mem k.isLt)
          obtain ⟨wk, hwk⟩ : ∃ wk, wk = wireSlots A k := ⟨wireSlots A k, rfl⟩
          obtain ⟨hf_slot, ht', hm_u⟩ :=
            nonLeaky_follow_wire_split A σ hpres hnl k t0 ml rfl ht01 hk3' wk hwk
          have hu_lt : A.edges[k.val].u < v := by
            have hv' : A.edges[k.val].v = v := hkv
            omega
          obtain ⟨rs', hrs'_p, hrs'_drop⟩ := ih A.edges[k.val].u hu_lt (Nat.lt_trans hwf.1 hwf.2)
            (t0 + 1 + wk.length) ht' (by omega) (by rw [hm_u, finToSide_sideToFin])
          refine ⟨k :: rs', ?_, ?_⟩
          · rw [List.reverse_cons, abpPathsTo]
            refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, ?_, ?_⟩)
            · exact List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hkv⟩
            · rw [dite_eq_left hu_lt]
              exact List.mem_map.mpr ⟨rs'.reverse, hrs'_p, rfl⟩
          · have hpfx_eq : (ml.drop t0).take (1 + wk.length) =
                ((SideSlot.v ⟨A.edges[k.val].v, hwf.2⟩ :: wk).map sideToFin) := by
              refine List.ext_getElem ?_ fun j hj1 hj2 => ?_
              · rw [List.length_take, List.length_drop, List.length_map, List.length_cons]
                have hle : t0 + 1 + wk.length ≤ ml.length := ht'.le
                change min (1 + wk.length) (ml.length - t0) = wk.length + 1
                omega
              · have hj1' : j < 1 + wk.length := by
                  rw [List.length_take] at hj1
                  exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
                rw [List.getElem_take, List.getElem_drop, List.getElem_map]
                cases j with
                | zero =>
                    have heq0 : ml[t0]'ht0 = sideToFin (.v ⟨A.edges[k.val].v, hwf.2⟩) := by
                      have : (⟨v, hv⟩ : Fin A.V) = ⟨A.edges[k.val].v, hwf.2⟩ := Fin.ext hkv.symm
                      rw [← this, ← hmv, sideToFin_finToSide]
                    exact heq0
                | succ j' =>
                    have hjw : j' < wk.length := by omega
                    obtain ⟨hltj, hmj⟩ := hf_slot j' hjw
                    have hidx1 : ml[t0 + (j' + 1)]'(by omega) = ml[t0 + 1 + j']'hltj := by
                      congr 1; omega
                    rw [hidx1, hmj, List.getElem_cons_succ]
            have hdrop_split : ml.drop t0 =
                (ml.drop t0).take (1 + wk.length) ++ (ml.drop t0).drop (1 + wk.length) :=
              (List.take_append_drop _ _).symm
            have hchain : chainBlocks A (k :: rs') =
                (SideSlot.v ⟨A.edges[k.val].v, hwf.2⟩ :: wireSlots A k) ++ chainBlocks A rs' := by
              simp [chainBlocks, List.flatMap_cons, List.append_assoc]
            rw [hdrop_split, hpfx_eq, List.drop_drop,
              show t0 + (1 + wk.length) = t0 + 1 + wk.length by omega, hrs'_drop, hchain,
              List.map_append, ← hwk]
  have hV := A.hV
  have h3_ml : 3 ≤ ml.length := (mainList_props A rfl σ hpres).1
  obtain ⟨rs, hrs_p, hrs_drop⟩ := hextract (A.V - 1) (by omega) 1 (by omega) le_rfl
    (by rw [hm1 (by omega), finToSide_sideToFin])
  refine ⟨rs.reverse, hrs_p, ?_⟩
  change ml = (pathMainSlots A rs.reverse).map sideToFin
  rw [show ml = ml.drop 0 from rfl, List.drop_eq_getElem_cons (by omega : 0 < ml.length),
    hm0 (by omega), hrs_drop]
  simp [pathMainSlots, chainBlocks]

/-! ## Section 2: Crossing-Port Classification, Bijection, & `matPerm_abpToPlanarBip` -/

private def other01 (q : Fin 3) : Fin 3 :=
  if q = 0 then 1 else 0

private def visPerm (q : Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.swap (other01 q) 2

private def unvisPerm : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 1 => Equiv.swap 1 2 * Equiv.swap 0 1
  | _ => Equiv.swap 0 1

private theorem unvisPerm_spec (k : Fin 3) :
    unvisPerm k 0 ≠ 0 ∧ unvisPerm k 1 ≠ 1 ∧ unvisPerm k 2 = k := by
  fin_cases k <;> decide

private theorem fin3_ext_eq (f g : Equiv.Perm (Fin 3))
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  ext x
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · exact congrArg Fin.val h2

private theorem cyclePerm_last_eq_head {m : Nat} (l : List (Fin m)) (hnd : l.Nodup)
    (hne : l ≠ []) (hd : Fin m) (hh : l.head? = some hd) :
    cyclePerm l (l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) = hd := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
      have ha : a = hd := Option.some.inj hh
      subst ha
      exact cyclePerm_apply_last_gen a t hnd

private theorem permFin3_unvis_eq (f : Equiv.Perm (Fin 3))
    (h0 : f 0 ≠ 0) (h1 : f 1 ≠ 1) :
    f = unvisPerm (f 2) := by
  have h2_cases : f 2 = 0 ∨ f 2 = 1 ∨ f 2 = 2 := by omega
  have h0_cases : f 0 = 0 ∨ f 0 = 1 ∨ f 0 = 2 := by omega
  have h1_cases : f 1 = 0 ∨ f 1 = 1 ∨ f 1 = 2 := by omega
  rcases h2_cases with h2 | h2 | h2 <;>
  rcases h0_cases with h0' | h0' | h0' <;>
  rcases h1_cases with h1' | h1' | h1' <;>
  (try exact absurd h0' h0) <;>
  (try exact absurd h1' h1) <;>
  (try exact absurd (f.injective (h0'.trans h2.symm)) (by decide)) <;>
  (try exact absurd (f.injective (h1'.trans h2.symm)) (by decide)) <;>
  (try exact absurd (f.injective (h0'.trans h1'.symm)) (by decide))
  · refine fin3_ext_eq f (unvisPerm (f 2)) ?_ ?_ ?_
    · rw [h0', h2]; decide
    · rw [h1', h2]; decide
    · rw [h2]; decide
  · refine fin3_ext_eq f (unvisPerm (f 2)) ?_ ?_ ?_
    · rw [h0', h2]; decide
    · rw [h1', h2]; decide
    · rw [h2]; decide
  · refine fin3_ext_eq f (unvisPerm (f 2)) ?_ ?_ ?_
    · rw [h0', h2]; decide
    · rw [h1', h2]; decide
    · rw [h2]; decide

private theorem visPerm_eq_of_fix {q : Fin 3} (hq2 : q.val < 2) (f : Equiv.Perm (Fin 3))
    (hfq : f q = q) (hf_other : f (other01 q) ≠ other01 q) :
    f = visPerm q := by
  have hq01 : q = 0 ∨ q = 1 := by omega
  rcases hq01 with rfl | rfl
  · have h1_cases : f 1 = 0 ∨ f 1 = 1 ∨ f 1 = 2 := by omega
    rcases h1_cases with h | h | h
    · exact absurd (f.injective (h.trans hfq.symm)) (by decide)
    · exact absurd h hf_other
    · have h2 : f 2 = 1 := by
        have h2c : f 2 = 0 ∨ f 2 = 1 ∨ f 2 = 2 := by omega
        rcases h2c with h' | h' | h'
        · exact absurd (f.injective (h'.trans hfq.symm)) (by decide)
        · exact h'
        · exact absurd (f.injective (h'.trans h.symm)) (by decide)
      refine fin3_ext_eq f (visPerm 0) ?_ ?_ ?_
      · rw [hfq]; decide
      · rw [h]; decide
      · rw [h2]; decide
  · have h0_cases : f 0 = 0 ∨ f 0 = 1 ∨ f 0 = 2 := by omega
    rcases h0_cases with h | h | h
    · exact absurd h hf_other
    · exact absurd (f.injective (h.trans hfq.symm)) (by decide)
    · have h2 : f 2 = 0 := by
        have h2c : f 2 = 0 ∨ f 2 = 1 ∨ f 2 = 2 := by omega
        rcases h2c with h' | h' | h'
        · exact h'
        · exact absurd (f.injective (h'.trans hfq.symm)) (by decide)
        · exact absurd (f.injective (h'.trans h.symm)) (by decide)
      refine fin3_ext_eq f (visPerm 1) ?_ ?_ ?_
      · rw [h]; decide
      · rw [hfq]; decide
      · rw [h2]; decide

private def pathHexPort? {F : Type} {n : Nat} (A : NormABP F n)
    (p : List (Fin A.edges.length)) (c : Fin (normCrossings A).length) : Option (Fin 3) :=
  if SideSlot.hex c 0 ∈ pathMainSlots A p then some 0
  else if SideSlot.hex c 1 ∈ pathMainSlots A p then some 1
  else none

private theorem pathHexPort_spec {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    {p : List (Fin A.edges.length)} (hp : p ∈ abpPathsTo A (A.V - 1))
    (c : Fin (normCrossings A).length) :
    (∀ q : Fin 3, pathHexPort? A p c = some q →
      q.val < 2 ∧ SideSlot.hex c q ∈ pathMainSlots A p ∧
      ∀ q', SideSlot.hex c q' ∈ pathMainSlots A p → q' = q) ∧
    (pathHexPort? A p c = none → ∀ q : Fin 3, SideSlot.hex c q ∉ pathMainSlots A p) ∧
    (∀ q : Fin 3, SideSlot.hex c q ∈ pathMainSlots A p → pathHexPort? A p c = some q) := by
  have hmp := (pathMainSlots_props A (RingHom.id F) (fun _ => 0) hp).2.2.2.2.2.1 c
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    dsimp only [pathHexPort?] at hq
    split_ifs at hq with h0 h1
    · obtain rfl := Option.some.inj hq
      exact ⟨by decide, h0, fun q' hq' => (hmp q' 0 hq' h0).1⟩
    · obtain rfl := Option.some.inj hq
      exact ⟨by decide, h1, fun q' hq' => (hmp q' 1 hq' h1).1⟩
  · intro hnone q hmem
    have hq2 := (hmp q q hmem hmem).2
    dsimp only [pathHexPort?] at hnone
    split_ifs at hnone with h0 h1
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · exact h0 hmem
    · exact h1 hmem
  · intro q hmem
    have hq2 := (hmp q q hmem hmem).2
    dsimp only [pathHexPort?]
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · simp [hmem]
    · have h0 : SideSlot.hex c 0 ∉ pathMainSlots A p := fun h => by
        have := (hmp 0 1 h hmem).1; cases this
      simp [h0, hmem]

private def localHexChoice {F : Type} {n : Nat} (A : NormABP F n)
    (p : List (Fin A.edges.length)) (ch : Fin (normCrossings A).length → Fin 3)
    (c : Fin (normCrossings A).length) : Equiv.Perm (Fin 3) :=
  match pathHexPort? A p c with
  | some q => visPerm q
  | none => unvisPerm (ch c)

private def permOfPathChoice {F : Type} {n : Nat} (A : NormABP F n)
    (p : List (Fin A.edges.length)) (ch : Fin (normCrossings A).length → Fin 3) :
    Equiv.Perm (Fin (sideCard A.V A.edges.length (normCrossings A).length)) :=
  ((List.finRange (normCrossings A).length).foldr
    (fun c acc => liftHex c (localHexChoice A p ch c) * acc) 1) *
    cyclePerm ((pathMainSlots A p).map sideToFin)

private theorem foldr_liftHex_apply_local {V E C : Nat} (f : Fin C → Equiv.Perm (Fin 3)) :
    ∀ (l : List (Fin C)), l.Nodup → ∀ (x : Fin (sideCard V E C)),
      (l.foldr (fun c acc => liftHex c (f c) * acc) 1) x =
        match finToSide x with
        | .hex c p => if c ∈ l then sideToFin (.hex c (f c p)) else x
        | _ => x
  | [], _, x => by cases h : finToSide x <;> simp
  | c₀ :: cs', hnd, x => by
      obtain ⟨hc0, hcs'⟩ := List.nodup_cons.mp hnd
      dsimp only [List.foldr_cons]
      rw [Equiv.Perm.mul_apply, foldr_liftHex_apply_local f cs' hcs' x]
      cases hx : finToSide x with
      | v _ | back | seg _ _ =>
          refine liftHex_apply_of_ne c₀ (f c₀) fun p heq => ?_
          have hfx := congrArg finToSide heq
          rw [hx, finToSide_sideToFin] at hfx; cases hfx
      | hex c p =>
          dsimp only
          by_cases hc : c = c₀
          · subst hc
            rw [ite_eq_right hc0, ite_eq_left List.mem_cons_self]
            have hx' : x = sideToFin (.hex c p) := by rw [← hx, sideToFin_finToSide]
            rw [hx', liftHex_apply_hex]
          · by_cases hcs_mem : c ∈ cs'
            · rw [ite_eq_left hcs_mem, ite_eq_left (List.mem_cons_of_mem c₀ hcs_mem)]
              exact liftHex_apply_of_ne c₀ (f c₀) fun p' heq =>
                hc (SideSlot.hex.inj (sideToFin_inj heq)).1
            · have hnot_cons : c ∉ c₀ :: cs' := fun h => by
                rcases List.mem_cons.mp h with rfl | hm <;> [exact hc rfl; exact hcs_mem hm]
              rw [ite_eq_right hcs_mem, ite_eq_right hnot_cons]
              exact liftHex_apply_of_ne c₀ (f c₀) fun p' heq => by
                have hfx := congrArg finToSide heq
                rw [hx, finToSide_sideToFin] at hfx
                exact hc (SideSlot.hex.inj hfx).1

private theorem permOfPathChoice_apply {F : Type} [CommRing F] {n : Nat} (A : NormABP F n)
    {p : List (Fin A.edges.length)} (hp : p ∈ abpPathsTo A (A.V - 1))
    (ch : Fin (normCrossings A).length → Fin 3) :
    let σ := permOfPathChoice A p ch
    let ml := (pathMainSlots A p).map sideToFin
    (∀ x ∈ ml, σ x = cyclePerm ml x) ∧
    (∀ c p', sideToFin (.hex c p') ∉ ml →
      σ (sideToFin (.hex c p')) = sideToFin (.hex c (localHexChoice A p ch c p'))) ∧
    (∀ x, x ∉ ml → (∀ c p', x ≠ sideToFin (.hex c p')) → σ x = x) ∧
    orbitList σ (sideToFin .back) = ml := by
  intro σ ml
  have hcyc_mem : ∀ {m : Nat} {x : Fin m} {l : List (Fin m)},
      l.Nodup → x ∈ l → cyclePerm l x ∈ l := by
    intro m x l hnd hx
    induction l with
    | nil => cases hx
    | cons a ls ih =>
        cases ls with
        | nil => simpa [cyclePerm] using hx
        | cons b bs =>
            dsimp only [cyclePerm]
            rw [Equiv.Perm.mul_apply]
            have hcons := List.nodup_cons.mp hnd
            by_cases hxr : x ∈ b :: bs
            · have hm := ih hcons.2 hxr
              by_cases h1 : cyclePerm (b :: bs) x = a
              · rw [h1, Equiv.swap_apply_left]; exact List.mem_cons_of_mem _ List.mem_cons_self
              · by_cases h2 : cyclePerm (b :: bs) x = b
                · rw [h2, Equiv.swap_apply_right]; exact List.mem_cons_self
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact List.mem_cons_of_mem _ hm
            · have hxa : x = a := (List.mem_cons.mp hx).resolve_right hxr
              subst hxa; rw [cyclePerm_apply_of_notMem hxr, Equiv.swap_apply_left]
              exact List.mem_cons_of_mem _ List.mem_cons_self
  have hmp := pathMainSlots_props A (RingHom.id F) (fun _ => 0) hp
  have hnd_ml : ml.Nodup := hmp.1.map fun _ _ h => sideToFin_inj h
  have hon : ∀ x ∈ ml, σ x = cyclePerm ml x := by
    intro x hx
    dsimp only [σ, permOfPathChoice, Equiv.Perm.mul_apply]
    rw [foldr_liftHex_apply_local _ _ (List.nodup_finRange _)]
    have hy_mem : cyclePerm ml x ∈ ml := hcyc_mem hnd_ml hx
    cases hfy : finToSide (cyclePerm ml x) with
    | v _ | back | seg _ _ => rfl
    | hex c q =>
        dsimp only
        rw [ite_eq_left (List.mem_finRange c)]
        have hq_mem : SideSlot.hex c q ∈ pathMainSlots A p := by
          obtain ⟨s, hs, hsq⟩ := List.mem_map.mp hy_mem
          have hs_eq : s = .hex c q := by
            have := congrArg finToSide hsq
            rwa [finToSide_sideToFin, hfy] at this
          rwa [← hs_eq]
        have hport := (pathHexPort_spec A hp c).2.2 q hq_mem
        have hq2 := ((pathHexPort_spec A hp c).1 q hport).1
        have hloc : localHexChoice A p ch c = visPerm q := by
          dsimp only [localHexChoice]; rw [hport]
        have hvis : visPerm q q = q := by
          dsimp only [visPerm, other01]
          rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> decide
        rw [hloc, hvis, ← hfy, sideToFin_finToSide]
  have hhex : ∀ c p', sideToFin (.hex c p') ∉ ml →
      σ (sideToFin (.hex c p')) = sideToFin (.hex c (localHexChoice A p ch c p')) := by
    intro c p' hnot
    dsimp only [σ, permOfPathChoice, Equiv.Perm.mul_apply]
    rw [cyclePerm_apply_of_notMem hnot, foldr_liftHex_apply_local _ _ (List.nodup_finRange _),
      finToSide_sideToFin]
    simp [List.mem_finRange]
  have hoth : ∀ x, x ∉ ml → (∀ c p', x ≠ sideToFin (.hex c p')) → σ x = x := by
    intro x hnot hnh
    dsimp only [σ, permOfPathChoice, Equiv.Perm.mul_apply]
    rw [cyclePerm_apply_of_notMem hnot, foldr_liftHex_apply_local _ _ (List.nodup_finRange _)]
    cases hx : finToSide x with
    | v _ | back | seg _ _ => rfl
    | hex c p' =>
        exfalso; apply hnh c p'
        have := congrArg sideToFin hx
        rwa [sideToFin_finToSide] at this
  have horb : orbitList σ (sideToFin .back) = ml := by
    have hlen_pos : 0 < ml.length := by
      have : 3 ≤ ml.length := by rw [List.length_map]; exact hmp.2.1
      omega
    refine orbitList_eq_of_cycle σ (sideToFin .back) ml hnd_ml hlen_pos ?_ ?_ ?_
    · have hh := hmp.2.2.1
      cases hms : pathMainSlots A p with
      | nil => rw [hms] at hh; cases hh
      | cons a as =>
          rw [hms] at hh; obtain rfl := Option.some.inj hh
          simp [ml, hms]
    · intro t ht
      rw [hon _ (List.getElem_mem _), cyclePerm_apply_next ml hnd_ml t ht]
    · rw [hon _ (List.getElem_mem _)]
      have hne_ml : ml ≠ [] := List.ne_nil_of_length_pos hlen_pos
      have hml_hh : ml.head? = some (sideToFin .back) := by
        change ((pathMainSlots A p).map sideToFin).head? = some (sideToFin .back)
        rw [List.head?_map, hmp.2.2.1]; rfl
      exact cyclePerm_last_eq_head ml hnd_ml hne_ml (sideToFin .back) hml_hh
  exact ⟨hon, hhex, hoth, horb⟩

private theorem permOfPathChoice_valid_and_nonLeaky {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {p : List (Fin A.edges.length)} (hp : p ∈ abpPathsTo A (A.V - 1))
    (ch : Fin (normCrossings A).length → Fin 3) :
    ValidPerm A (permOfPathChoice A p ch) ∧ ¬ IsLeaky A (permOfPathChoice A p ch) := by
  let σ := permOfPathChoice A p ch
  let ml := (pathMainSlots A p).map sideToFin
  obtain ⟨hon, hhex, hoth, horb⟩ := permOfPathChoice_apply A hp ch
  have hmp := pathMainSlots_props A (RingHom.id F) (fun _ => 0) hp
  have hnd_ml : ml.Nodup := hmp.1.map fun _ _ h => sideToFin_inj h
  have hbip_of_raw : ∀ e : RawBipEdge F n A.V A.edges.length (normCrossings A).length,
      e ∈ abpRawEdges A (normCrossings A) →
      ∃ eb ∈ abpBipEdges A (normCrossings A), eb.u = sideToFin e.u ∧ eb.v = sideToFin e.v :=
    fun e he => ⟨⟨sideToFin e.u, sideToFin e.v, e.sgn, e.hsgn, e.label⟩,
      List.mem_map.mpr ⟨e, he, rfl⟩, rfl, rfl⟩
  have hvalid : ValidPerm A σ := by
    intro i
    by_cases him : i ∈ ml
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp him
      rw [hon _ (List.getElem_mem ht)]
      by_cases ht1 : t + 1 < ml.length
      · rw [cyclePerm_apply_next ml hnd_ml t ht1]
        have ht_p : t + 1 < (pathMainSlots A p).length := by simpa [ml] using ht1
        have hp_pair := adjPairs_getElem (pathMainSlots A p) t ht_p
        obtain ⟨e, he, hu, hv, _⟩ := hmp.2.2.2.2.1 _ hp_pair
        obtain ⟨eb, heb, hbu, hbv⟩ := hbip_of_raw e he
        refine ⟨eb, heb, ?_, ?_⟩
        · simp [ml, hbu, hu]
        · simp [ml, hbv, hv]
      · have hteq : t = ml.length - 1 := by omega
        have hlen_pos : 0 < ml.length := by omega
        have hlast_eq : ml[t]'ht = sideToFin (.v ⟨0, by have := A.hV; omega⟩) := by
          let pms := pathMainSlots A p
          have hpms3 : 3 ≤ pms.length := hmp.2.1
          have htl_len : ml.length = pms.length := List.length_map _
          have hgl : pms.getLast? = some (.v ⟨0, by have := A.hV; omega⟩) := hmp.2.2.2.1
          rw [List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by omega : pms.length - 1 < pms.length)]
            at hgl
          have hp_last := Option.some.inj hgl
          have hget_m : ml[t]'ht = sideToFin (pms[pms.length - 1]'(by omega)) := by
            dsimp only [ml, pms] at hteq htl_len ⊢
            rw [List.getElem_map]
            congr 1; congr 1
            rw [hteq, htl_len]
          rw [hget_m, hp_last]
        have hwrap_back : cyclePerm ml (ml[t]'ht) = sideToFin .back := by
          have hne_ml : ml ≠ [] := List.ne_nil_of_length_pos hlen_pos
          have hml_hh : ml.head? = some (sideToFin .back) := by
            change ((pathMainSlots A p).map sideToFin).head? = some (sideToFin .back)
            rw [List.head?_map, hmp.2.2.1]; rfl
          have hres := cyclePerm_last_eq_head ml hnd_ml hne_ml (sideToFin .back) hml_hh
          rw [show ml[t]'ht = ml[ml.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) by congr 1]
          exact hres
        have hwrap' := hwrap_back
        rw [hlast_eq] at hwrap'
        rw [hlast_eq, hwrap']
        have he : (⟨.v ⟨0, by have := A.hV; omega⟩, .back, 1, Or.inl rfl, .const 1⟩ :
            RawBipEdge F n A.V A.edges.length (normCrossings A).length) ∈
            abpRawEdges A (normCrossings A) := by
          dsimp only [abpRawEdges]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        exact hbip_of_raw _ he
    · cases hfi : finToSide i with
      | hex c p' =>
          have hi_eq : i = sideToFin (.hex c p') := by rw [← hfi, sideToFin_finToSide]
          rw [hi_eq] at him ⊢
          rw [hhex c p' him]
          have hpair : p' ≠ localHexChoice A p ch c p' ∨
              (p' = 2 ∧ localHexChoice A p ch c p' = 2) := by
            dsimp only [localHexChoice]
            cases hopt : pathHexPort? A p c with
            | some q =>
                have ⟨hq2, hqm, _⟩ := (pathHexPort_spec A hp c).1 q hopt
                have hp_ne_q : p' ≠ q := by
                  intro hpq; subst hpq; exact him (List.mem_map.mpr ⟨.hex c p', hqm, rfl⟩)
                left
                dsimp only [visPerm]
                have hq01 : q = 0 ∨ q = 1 := by omega
                rcases hq01 with rfl | rfl <;> fin_cases p' <;>
                  first | exact absurd rfl hp_ne_q | decide
            | none =>
                have hs := unvisPerm_spec (ch c)
                rcases (show p' = 0 ∨ p' = 1 ∨ p' = 2 by omega) with rfl | rfl | rfl
                · left; exact hs.1.symm
                · left; exact hs.2.1.symm
                · by_cases hc2 : ch c = 2
                  · right; refine ⟨rfl, ?_⟩
                    dsimp only; rw [hc2]; decide
                  · left; dsimp only; rw [hs.2.2]; exact Ne.symm hc2
          obtain ⟨e, he, hu, hv⟩ := hexEdge_mem_abpRawEdges A (normCrossings A) c p' _ hpair
          obtain ⟨eb, heb, hbu, hbv⟩ := hbip_of_raw e he
          exact ⟨eb, heb, by rw [hbu, hu], by rw [hbv, hv]⟩
      | v v =>
          have hnh : ∀ c p', i ≠ sideToFin (.hex c p') := fun c p' h => by
            have := congrArg finToSide h; rw [hfi, finToSide_sideToFin] at this; cases this
          rw [hoth i him hnh]
          have hi_eq : i = sideToFin (.v v) := by rw [← hfi, sideToFin_finToSide]
          rw [hi_eq] at him ⊢
          have h1 : 1 ≤ v.val := by
            by_contra hv0
            have hvz : v = ⟨0, by have := A.hV; omega⟩ := Fin.ext (show v.val = 0 by omega)
            rw [hvz] at him
            have hgl := hmp.2.2.2.1
            exact him (List.mem_map.mpr ⟨.v ⟨0, by have := A.hV; omega⟩,
              List.mem_of_getLast? hgl, rfl⟩)
          have h2 : v.val ≤ A.V - 2 := by
            by_contra hge
            have hV := A.hV
            have hvl : v = ⟨A.V - 1, by omega⟩ := Fin.ext (show v.val = A.V - 1 by omega)
            rw [hvl] at him
            apply him
            obtain ⟨_, hk0, _, kl, _, hkl_eq, _, hvV⟩ := abpPathsTo_last_v A hp
            have hkl_mem : kl ∈ p.reverse :=
              List.mem_reverse.mpr (hkl_eq ▸ List.getElem_mem _)
            have hv_kl : SideSlot.v (V := A.V) (E := A.edges.length) (C := (normCrossings A).length)
                ⟨A.V - 1, by omega⟩ =
                .v ⟨A.edges[kl.val].v, (A.wf _ (List.getElem_mem kl.isLt)).2⟩ := by
              congr 1; exact Fin.ext hvV.symm
            refine List.mem_map.mpr ⟨.v ⟨A.V - 1, by omega⟩, ?_, rfl⟩
            dsimp only [pathMainSlots]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨kl, hkl_mem, by
              rw [hv_kl]; exact List.mem_cons_self⟩))
          let ev : RawBipEdge F n A.V A.edges.length (normCrossings A).length :=
            ⟨.v v, .v v, -1, Or.inr rfl, .const 1⟩
          have hev : ev ∈ abpRawEdges A (normCrossings A) := by
            dsimp only [abpRawEdges]
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_filterMap.mpr ⟨v, List.mem_finRange v, ?_⟩)))
            rw [ite_eq_left ⟨h1, h2⟩]
          exact hbip_of_raw ev hev
      | back =>
          have hi_eq : i = sideToFin .back := by rw [← hfi, sideToFin_finToSide]
          rw [hi_eq] at him
          exfalso; apply him
          exact List.mem_map.mpr ⟨.back, List.mem_of_head? hmp.2.2.1, rfl⟩
      | seg k s =>
          have hnh : ∀ c p', i ≠ sideToFin (.hex c p') := fun c p' h => by
            have := congrArg finToSide h; rw [hfi, finToSide_sideToFin] at this; cases this
          rw [hoth i him hnh]
          have hi_eq : i = sideToFin (.seg k s) := by rw [← hfi, sideToFin_finToSide]
          rw [hi_eq]
          have hself : ∃ e ∈ wireEdgesOfEdge A (normCrossings A) k,
              e.u = .seg k s ∧ e.v = .seg k s := by
            fin_cases s <;> dsimp only [wireEdgesOfEdge]
            · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))))), rfl, rfl⟩
            · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_right _
                  (List.mem_cons_of_mem _ List.mem_cons_self))))), rfl, rfl⟩
            · exact ⟨_, List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl, rfl⟩
            · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩
          obtain ⟨e, he, hu, hv⟩ := hself
          have he_raw : e ∈ abpRawEdges A (normCrossings A) := by
            dsimp only [abpRawEdges]
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, he⟩)
          obtain ⟨eb, heb, hbu, hbv⟩ := hbip_of_raw e he_raw
          exact ⟨eb, heb, by rw [hbu, hu], by rw [hbv, hv]⟩
  refine ⟨hvalid, ?_⟩
  rintro ⟨_, c, qIn, pOut, hhex_w, _, hne⟩
  rcases hhex_w with ⟨iMin, iMax, hiMin, hiMax, _, _, _, _, _, hmMin, hmMax, _, _, _⟩
  let ol := orbitList σ (sideToFin .back)
  have hm_q : SideSlot.hex c qIn ∈ pathMainSlots A p := by
    have hmem : ol[iMin]'hiMin ∈ ml := by dsimp only [ml]; rw [← horb]; exact List.getElem_mem hiMin
    obtain ⟨s, hs, hsq⟩ := List.mem_map.mp hmem
    have hs_eq : s = .hex c qIn := by
      have := congrArg finToSide hsq; simp only [finToSide_sideToFin] at this; exact this.trans hmMin
    rwa [← hs_eq]
  have hm_p : SideSlot.hex c pOut ∈ pathMainSlots A p := by
    have hmem : ol[iMax]'hiMax ∈ ml := by dsimp only [ml]; rw [← horb]; exact List.getElem_mem hiMax
    obtain ⟨s, hs, hsq⟩ := List.mem_map.mp hmem
    have hs_eq : s = .hex c pOut := by
      have := congrArg finToSide hsq; simp only [finToSide_sideToFin] at this; exact this.trans hmMax
    rwa [← hs_eq]
  exact hne (hmp.2.2.2.2.2.1 c qIn pOut hm_q hm_p).1

private def ValidChoice {F : Type} {n : Nat} (A : NormABP F n)
    (p : List (Fin A.edges.length)) (ch : Fin (normCrossings A).length → Fin 3) : Prop :=
  ∀ c : Fin (normCrossings A).length, (pathHexPort? A p c).isSome → ch c = 0

private def choiceFactor {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (A : NormABP F n) (p : List (Fin A.edges.length))
    (c : Fin (normCrossings A).length) (j : Fin 3) : S :=
  if (pathHexPort? A p c).isSome then
    if j = 0 then 1 else 0
  else
    if j = 2 then -1 else 1

private theorem sum_choiceFactor_eq_one {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (A : NormABP F n) (p : List (Fin A.edges.length)) (c : Fin (normCrossings A).length) :
    (∑ j : Fin 3, choiceFactor (S := S) A p c j) = 1 := by
  rw [Fin.sum_univ_three]
  dsimp only [choiceFactor]
  cases (pathHexPort? A p c).isSome <;> simp

private def isHexSlot {V E C : Nat} : SideSlot V E C → Bool
  | .hex _ _ => true
  | _ => false

private def hexPairDflt {V E C : Nat} (c0 : Fin C) : SideSlot V E C → Fin C × Fin 3
  | .hex c p => (c, p)
  | _ => (c0, 0)

open Classical in
private theorem permOfPathChoice_weight {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (A : NormABP F n) (ι : F →+* S) (x : Fin n → S)
    {p : List (Fin A.edges.length)} (hp : p ∈ abpPathsTo A (A.V - 1))
    (ch : Fin (normCrossings A).length → Fin 3) :
    permWeight A ι x (permOfPathChoice A p ch) =
      pathProd A ι x p *
        ∏ c : Fin (normCrossings A).length,
          (if (pathHexPort? A p c).isSome then (1 : S) else if ch c = 2 then -1 else 1) := by
  let σ := permOfPathChoice A p ch
  let ml := (pathMainSlots A p).map sideToFin
  let C := (normCrossings A).length
  let fTerm : Fin (sideCard A.V A.edges.length C) → S := fun i =>
    (bipEdgeLabel (abpBipEdges A (normCrossings A)) i (σ i)).eval ι x
  obtain ⟨hon, hhex, hoth, _⟩ := permOfPathChoice_apply A hp ch
  have hmp := pathMainSlots_props A ι x hp
  have hnd_ml : ml.Nodup := hmp.1.map fun _ _ h => sideToFin_inj h
  have hsplit : permWeight A ι x σ =
      (∏ i ∈ ml.toFinset, fTerm i) * ∏ i ∈ Finset.univ \ ml.toFinset, fTerm i := by
    dsimp only [permWeight, fTerm]
    rw [← Finset.prod_sdiff (Finset.subset_univ ml.toFinset), mul_comm]
  have hml_prod : (∏ i ∈ ml.toFinset, fTerm i) = pathProd A ι x p := by
    have hfin : (∏ i ∈ ml.toFinset, fTerm i) =
        ∏ t : Fin ml.length, fTerm (ml[t.val]'t.isLt) := by
      refine Finset.prod_bij (fun i _ =>
          have hi : i ∈ ml := List.mem_toFinset.mp ‹_›
          ⟨ml.idxOf i, List.idxOf_lt_length_of_mem hi⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ h1 i₂ h2 heq => by
          have hi1 : i₁ ∈ ml := List.mem_toFinset.mp h1
          have hi2 : i₂ ∈ ml := List.mem_toFinset.mp h2
          have hval : ml.idxOf i₁ = ml.idxOf i₂ := congrArg Fin.val heq
          have hg1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi1)
          have hg2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi2)
          rw [← hg1, ← hg2]; congr 1)
        (fun t _ => ⟨ml[t.val]'t.isLt, List.mem_toFinset.mpr (List.getElem_mem _), by
          ext; exact List.Nodup.idxOf_getElem hnd_ml t.val t.isLt⟩)
        (fun i hi => by
          congr 1; exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hi))).symm)
    rw [hfin]
    have hpos : 0 < ml.length := by
      have : 3 ≤ ml.length := by rw [List.length_map]; exact hmp.2.1
      omega
    let tLast : Fin ml.length := ⟨ml.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hsplit_last : (∏ t : Fin ml.length, fTerm (ml[t.val]'t.isLt)) =
        fTerm (ml[tLast.val]'tLast.isLt) *
          ∏ t ∈ Finset.univ.erase tLast, fTerm (ml[t.val]'t.isLt) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ tLast)).symm
    have hlast_one : fTerm (ml[tLast.val]'tLast.isLt) = 1 := by
      let pms := pathMainSlots A p
      have hlast_ms : pms.getLast? = some (.v ⟨0, by have := A.hV; omega⟩) := hmp.2.2.2.1
      have hpms3 : 3 ≤ pms.length := hmp.2.1
      have hml_len : ml.length = pms.length := List.length_map _
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : pms.length - 1 < pms.length)]
        at hlast_ms
      have hp_last := Option.some.inj hlast_ms
      have hm_last : ml[tLast.val]'tLast.isLt = sideToFin (.v ⟨0, by have := A.hV; omega⟩) := by
        have hp_eq : pms[ml.length - 1]'(by omega) = pms[pms.length - 1]'(by omega) := by
          congr 1; omega
        simp only [ml, tLast, List.getElem_map]
        change sideToFin (pms[ml.length - 1]'(by omega)) =
          sideToFin (.v ⟨0, by have := A.hV; omega⟩)
        rw [hp_eq, hp_last]
      have hwrap : σ (sideToFin (.v ⟨0, by have := A.hV; omega⟩)) = sideToFin .back := by
        rw [← hm_last, hon _ (List.getElem_mem _)]
        have hne_ml : ml ≠ [] := List.ne_nil_of_length_pos hpos
        have hml_hh : ml.head? = some (sideToFin .back) := by
          change ((pathMainSlots A p).map sideToFin).head? = some (sideToFin .back)
          rw [List.head?_map, hmp.2.2.1]; rfl
        exact cyclePerm_last_eq_head ml hnd_ml hne_ml (sideToFin .back) hml_hh
      dsimp only [fTerm]; rw [hm_last, hwrap]
      have he : (⟨.v ⟨0, by have := A.hV; omega⟩, .back, 1, Or.inl rfl, .const 1⟩ :
          RawBipEdge F n A.V A.edges.length C) ∈ abpRawEdges A (normCrossings A) := by
        dsimp only [abpRawEdges]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      rw [bipEdgeLabel_eq_of_mem A _ _ he]; simp [ABPLabel.eval]
    have hrest_eq : (∏ t ∈ Finset.univ.erase tLast, fTerm (ml[t.val]'t.isLt)) = pathProd A ι x p := by
      let pList := pathMainSlots A p
      have hbij : (∏ t ∈ Finset.univ.erase tLast, fTerm (ml[t.val]'t.isLt)) =
          ((adjPairs pList).map fun pr =>
            (bipEdgeLabel (abpBipEdges A (normCrossings A)) (sideToFin pr.1) (sideToFin pr.2)).eval ι x).prod := by
        have hlen_p : ml.length = pList.length := List.length_map _
        have hadj_len : (adjPairs pList).length = pList.length - 1 := by
          suffices hsuff : ∀ l : List (SideSlot A.V A.edges.length C),
              (adjPairs l).length = l.length - 1 from hsuff pList
          intro l
          induction l with
          | nil => rfl
          | cons a as iha => cases as with | nil => rfl | cons b bs => simp [adjPairs, iha]
        have heq_f : (∏ t ∈ Finset.univ.erase tLast, fTerm (ml[t.val]'t.isLt)) =
            ∏ t : Fin (adjPairs pList).length,
              let ap := adjPairs pList
              let pr := ap[t.val]'t.isLt
              (bipEdgeLabel (abpBipEdges A (normCrossings A)) (sideToFin pr.1) (sideToFin pr.2)).eval ι x := by
          refine Finset.prod_bij (fun t ht =>
              ⟨t.val, by
                have hne_val : t.val ≠ tLast.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase ht)
                have htl : tLast.val = ml.length - 1 := rfl
                omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (congrArg (@Fin.val (adjPairs pList).length) h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
              ⟨fun h => by
                have hve : j.val = tLast.val := congrArg Fin.val h
                have htl : tLast.val = ml.length - 1 := rfl
                omega,
               Finset.mem_univ _⟩, rfl⟩)
            (fun t ht => ?_)
          have hne : t.val < ml.length - 1 := by
            have hne_val : t.val ≠ tLast.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase ht)
            have htl : tLast.val = ml.length - 1 := rfl
            omega
          have hlt1 : t.val + 1 < ml.length := by omega
          have hstep_ml : σ (ml[t.val]'t.isLt) = ml[t.val + 1]'hlt1 := by
            rw [hon _ (List.getElem_mem _), cyclePerm_apply_next ml hnd_ml t.val hlt1]
          have hget_adj : ∀ (l : List (SideSlot A.V A.edges.length C)) (i : Nat)
              (hi : i < (adjPairs l).length) (h1 : i + 1 < l.length),
              let apl := adjPairs l
              apl[i]'hi = (l[i]'(Nat.lt_of_succ_lt h1), l[i + 1]'h1) := by
            intro l i hi h1
            induction l generalizing i with
            | nil => cases h1
            | cons a as iha =>
                cases as with
                | nil => simp at h1
                | cons b bs =>
                    cases i with
                    | zero => rfl
                    | succ i' => exact iha i' (by dsimp [adjPairs] at hi; omega) (by rw [List.length_cons] at h1; omega)
          dsimp only [fTerm]
          rw [hstep_ml, hget_adj pList t.val _ (by omega)]
          simp only [ml, pList, List.getElem_map]
        let g : SideSlot A.V A.edges.length C × SideSlot A.V A.edges.length C → S := fun pr =>
          (bipEdgeLabel (abpBipEdges A (normCrossings A)) (sideToFin pr.1) (sideToFin pr.2)).eval ι x
        have hmap_len : ((adjPairs pList).map g).length = (adjPairs pList).length := List.length_map _
        have hprod_map : (∏ t : Fin (adjPairs pList).length,
            let ap := adjPairs pList
            g (ap[t.val]'t.isLt)) = ((adjPairs pList).map g).prod := by
          rw [← Fin.prod_univ_getElem ((adjPairs pList).map g)]
          refine Fintype.prod_equiv (finCongr hmap_len.symm) _ _ fun j => ?_
          symm
          exact List.getElem_map _
        exact heq_f.trans hprod_map
      rw [hbij, hmp.2.2.2.2.2.2]
    rw [hsplit_last, hlast_one, one_mul, hrest_eq]
  have hout_prod : (∏ i ∈ Finset.univ \ ml.toFinset, fTerm i) =
      ∏ c : Fin C, (if (pathHexPort? A p c).isSome then (1 : S) else if ch c = 2 then -1 else 1) := by
    let S_hex : Finset (Fin (sideCard A.V A.edges.length C)) :=
      (Finset.univ \ ml.toFinset).filter fun i => isHexSlot (finToSide i) = true
    have hnon_hex_one : ∀ i ∈ (Finset.univ \ ml.toFinset) \ S_hex, fTerm i = 1 := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and, S_hex] at hi
      have hnot_ml := hi.1
      have hnshex := hi.2
      rw [Finset.mem_filter] at hnshex
      have hi_nonhex : ∀ c p', finToSide i ≠ .hex c p' := fun c p' h => by
        apply hnshex
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hnot_ml⟩, ?_⟩
        rw [h]; rfl
      have hnh : ∀ c p', i ≠ sideToFin (.hex c p') := fun c p' h =>
        hi_nonhex c p' (by rw [h, finToSide_sideToFin])
      have hfix : σ i = i := hoth i hnot_ml hnh
      dsimp only [fTerm]; rw [hfix]
      have hv : ValidPerm A σ := (permOfPathChoice_valid_and_nonLeaky A hp ch).1
      obtain ⟨eb, heb, hbu, hbv⟩ := hv i
      rcases List.mem_map.mp heb with ⟨er, her, rfl⟩
      dsimp only at hbu hbv
      have heuv : er.u = er.v := sideToFin_inj (hbu.trans (hbv.trans hfix).symm)
      have hlsp := rawEdge_label_spec A (normCrossings A) her
      have hl1 : er.label = .const 1 := hlsp.2.2
        (fun c ⟨hu, _⟩ => hi_nonhex c 2 (by rw [← hbu, finToSide_sideToFin, hu]))
        (fun k ⟨hu', hne⟩ => hne (heuv.symm.trans hu'))
      have hlbl : bipEdgeLabel (abpBipEdges A (normCrossings A)) i i = .const 1 := by
        have hbl := bipEdgeLabel_eq_of_mem A _ er her
        rw [hbu, hbv, hfix] at hbl; exact hbl.trans hl1
      rw [hlbl]; simp [ABPLabel.eval]
    have hsplit_out : (∏ i ∈ Finset.univ \ ml.toFinset, fTerm i) = ∏ i ∈ S_hex, fTerm i := by
      have hsub_s : S_hex ⊆ Finset.univ \ ml.toFinset := Finset.filter_subset _ _
      rw [← Finset.prod_sdiff hsub_s, Finset.prod_eq_one hnon_hex_one, one_mul]
    let pairFn : Fin C × Fin 3 → S := fun cp =>
      if sideToFin (.hex cp.1 cp.2) ∈ ml then 1 else fTerm (sideToFin (.hex cp.1 cp.2))
    have hbij_hex : (∏ i ∈ S_hex, fTerm i) = ∏ cp : Fin C × Fin 3, pairFn cp := by
      have hsplit_pair : (∏ cp : Fin C × Fin 3, pairFn cp) =
          (∏ cp ∈ Finset.univ.filter (fun cp : Fin C × Fin 3 => sideToFin (.hex cp.1 cp.2) ∈ ml),
            pairFn cp) *
          ∏ cp ∈ Finset.univ.filter (fun cp : Fin C × Fin 3 => sideToFin (.hex cp.1 cp.2) ∉ ml),
            pairFn cp :=
        (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
      have hfirst_one : (∏ cp ∈ Finset.univ.filter
          (fun cp : Fin C × Fin 3 => sideToFin (.hex cp.1 cp.2) ∈ ml), pairFn cp) = 1 :=
        Finset.prod_eq_one fun cp hcp => by
          dsimp only [pairFn]
          rw [ite_eq_left (Finset.mem_filter.mp hcp).2]
      rw [hsplit_pair, hfirst_one, one_mul]
      by_cases hC0 : C = 0
      · have hS0 : S_hex = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
          dsimp only [S_hex] at hi
          rw [Finset.mem_filter] at hi
          cases h : finToSide i with
          | v _ | back | seg _ _ =>
              have hm := hi.2; rw [h] at hm; simp [isHexSlot] at hm
          | hex c _ => exact absurd c.isLt (by omega)
        rw [hS0, Finset.prod_empty, Finset.prod_eq_one]
        intro cp _; exact absurd cp.1.isLt (by omega)
      · have hC : 0 < C := Nat.pos_of_ne_zero hC0
        let c0 : Fin C := ⟨0, hC⟩
        exact Finset.prod_bij (fun i _ => hexPairDflt c0 (finToSide i))
          (fun i hi => by
            dsimp only [S_hex] at hi
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
              List.mem_toFinset, true_and] at hi ⊢
            cases h : finToSide i with
            | v _ | back | seg _ _ =>
                exfalso; have hm := hi.2; rw [h] at hm; simp [isHexSlot] at hm
            | hex c p' =>
                have hi_eq : sideToFin (.hex c p') = i := by rw [← h, sideToFin_finToSide]
                dsimp only [hexPairDflt]
                simpa [hi_eq] using hi.1)
          (fun i₁ hi₁ i₂ hi₂ heq => by
            dsimp only [S_hex] at hi₁ hi₂
            rw [Finset.mem_filter] at hi₁ hi₂
            cases h1 : finToSide i₁ with
            | v _ | back | seg _ _ =>
                exfalso; have hm := hi₁.2; rw [h1] at hm; simp [isHexSlot] at hm
            | hex c₁ p₁ =>
                cases h2 : finToSide i₂ with
                | v _ | back | seg _ _ =>
                    exfalso; have hm := hi₂.2; rw [h2] at hm; simp [isHexSlot] at hm
                | hex c₂ p₂ =>
                    dsimp only [hexPairDflt] at heq
                    rw [h1, h2] at heq
                    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    have hs := congrArg sideToFin (h1.trans h2.symm)
                    simp only [sideToFin_finToSide] at hs
                    exact hs)
          (fun cp hcp' => by
            have hnm := (Finset.mem_filter.mp hcp').2
            refine ⟨sideToFin (.hex cp.1 cp.2), ?_, ?_⟩
            · dsimp only [S_hex]
              rw [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset]
              exact ⟨⟨Finset.mem_univ _, hnm⟩, by rw [finToSide_sideToFin]; rfl⟩
            · dsimp only [hexPairDflt]; rw [finToSide_sideToFin])
          (fun i hi => by
            dsimp only [S_hex] at hi
            rw [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset] at hi
            cases h : finToSide i with
            | v _ | back | seg _ _ =>
                exfalso; have hm := hi.2; rw [h] at hm; simp [isHexSlot] at hm
            | hex c p' =>
                have hi_eq : sideToFin (.hex c p') = i := by rw [← h, sideToFin_finToSide]
                dsimp only [pairFn, hexPairDflt]
                rw [hi_eq, ite_eq_right hi.1.2])
    rw [hsplit_out, hbij_hex, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Fin.prod_univ_three]
    have hhex_lbl : ∀ (a b : Fin 3) (hab : a ≠ b ∨ (a = 2 ∧ b = 2)),
        (bipEdgeLabel (abpBipEdges A (normCrossings A))
          (sideToFin (.hex c a)) (sideToFin (.hex c b))).eval ι x =
        if a = 2 ∧ b = 2 then (-1 : S) else 1 := fun a b hab => by
      obtain ⟨e, he, hu, hv⟩ := hexEdge_mem_abpRawEdges A (normCrossings A) c a b hab
      have hbl := bipEdgeLabel_eq_of_mem A _ e he
      rw [hu, hv] at hbl; rw [hbl]
      have hlsp := rawEdge_label_spec A (normCrossings A) he
      split_ifs with ha2
      · rw [hlsp.1 ⟨c, hu.trans (by rw [ha2.1]), hv.trans (by rw [ha2.2])⟩]
        simp [ABPLabel.eval]
      · rw [hlsp.2.2 (fun c' ⟨h1, h2⟩ => by
            rw [hu] at h1; rw [hv] at h2
            exact ha2 ⟨(SideSlot.hex.inj h1).2, (SideSlot.hex.inj h2).2⟩)
          (fun k ⟨h1, _⟩ => by rw [hu] at h1; cases h1)]
        simp [ABPLabel.eval]
    cases hopt : pathHexPort? A p c with
    | some q =>
        obtain ⟨hq2, hqm, hunq⟩ := (pathHexPort_spec A hp c).1 q hopt
        have hloc : localHexChoice A p ch c = visPerm q := by
          dsimp only [localHexChoice]; rw [hopt]
        have hin : ∀ p' : Fin 3, (sideToFin (.hex c p') ∈ ml) ↔ p' = q := fun p' => by
          constructor
          · intro hm
            obtain ⟨s, hs, hsq⟩ := List.mem_map.mp hm
            have hsq' : s = .hex c p' := by
              have := congrArg finToSide hsq; simp only [finToSide_sideToFin] at this; exact this
            exact hunq p' (hsq' ▸ hs)
          · intro hpq; rcases hpq with rfl; exact List.mem_map.mpr ⟨.hex c p', hqm, rfl⟩
        dsimp only [pairFn, fTerm]
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl
        · have hm0 : sideToFin (V := A.V) (E := A.edges.length) (C := C) (.hex c 0) ∈ ml :=
            (hin 0).mpr rfl
          have hm1 : sideToFin (V := A.V) (E := A.edges.length) (C := C) (.hex c 1) ∉ ml := by
            intro h; cases (hin 1).mp h
          have hm2 : sideToFin (V := A.V) (E := A.edges.length) (C := C) (.hex c 2) ∉ ml := by
            intro h; cases (hin 2).mp h
          rw [ite_eq_left hm0, ite_eq_right hm1, ite_eq_right hm2, hhex c 1 hm1, hhex c 2 hm2, hloc]
          have hv1 : visPerm 0 1 = 2 := by decide
          have hv2 : visPerm 0 2 = 1 := by decide
          rw [hv1, hv2, hhex_lbl 1 2 (Or.inl (by decide)), hhex_lbl 2 1 (Or.inl (by decide))]
          simp
        · have hm0 : sideToFin (V := A.V) (E := A.edges.length) (C := C) (.hex c 0) ∉ ml := by
            intro h; cases (hin 0).mp h
          have hm1 : sideToFin (V := A.V) (E := A.edges.length) (C := C) (.hex c 1) ∈ ml :=
            (hin 1).mpr rfl
          have hm2 : sideToFin (V := A.V) (E := A.edges.length) (C := C) (.hex c 2) ∉ ml := by
            intro h; cases (hin 2).mp h
          rw [ite_eq_right hm0, ite_eq_left hm1, ite_eq_right hm2, hhex c 0 hm0, hhex c 2 hm2, hloc]
          have hv0 : visPerm 1 0 = 2 := by decide
          have hv2 : visPerm 1 2 = 0 := by decide
          rw [hv0, hv2, hhex_lbl 0 2 (Or.inl (by decide)), hhex_lbl 2 0 (Or.inl (by decide))]
          simp
    | none =>
        have hno := (pathHexPort_spec A hp c).2.1 hopt
        have hm_nin : ∀ p' : Fin 3,
            sideToFin (V := A.V) (E := A.edges.length) (C := C) (.hex c p') ∉ ml := by
          intro p' hm
          obtain ⟨s, hs, hsq⟩ := List.mem_map.mp hm
          have hs_eq : s = .hex c p' := by
            have := congrArg finToSide hsq; simp only [finToSide_sideToFin] at this; exact this
          exact hno p' (hs_eq ▸ hs)
        have hloc : localHexChoice A p ch c = unvisPerm (ch c) := by
          dsimp only [localHexChoice]; rw [hopt]
        dsimp only [pairFn, fTerm]
        rw [ite_eq_right (hm_nin 0), ite_eq_right (hm_nin 1), ite_eq_right (hm_nin 2),
          hhex c 0 (hm_nin 0), hhex c 1 (hm_nin 1), hhex c 2 (hm_nin 2), hloc]
        have hc_cases : ch c = 0 ∨ ch c = 1 ∨ ch c = 2 := by omega
        rcases hc_cases with hc | hc | hc <;> rw [hc]
        · have u0 : unvisPerm 0 0 = 1 := by decide
          have u1 : unvisPerm 0 1 = 2 := by decide
          have u2 : unvisPerm 0 2 = 0 := by decide
          rw [u0, u1, u2, hhex_lbl 0 1 (Or.inl (by decide)),
            hhex_lbl 1 2 (Or.inl (by decide)), hhex_lbl 2 0 (Or.inl (by decide))]
          simp
        · have u0 : unvisPerm 1 0 = 2 := by decide
          have u1 : unvisPerm 1 1 = 0 := by decide
          have u2 : unvisPerm 1 2 = 1 := by decide
          rw [u0, u1, u2, hhex_lbl 0 2 (Or.inl (by decide)),
            hhex_lbl 1 0 (Or.inl (by decide)), hhex_lbl 2 1 (Or.inl (by decide))]
          simp
        · have u0 : unvisPerm 2 0 = 1 := by decide
          have u1 : unvisPerm 2 1 = 0 := by decide
          have u2 : unvisPerm 2 2 = 2 := by decide
          rw [u0, u1, u2, hhex_lbl 0 1 (Or.inl (by decide)),
            hhex_lbl 1 0 (Or.inl (by decide)), hhex_lbl 2 2 (Or.inr ⟨rfl, rfl⟩)]
          simp
  rw [hsplit, hml_prod, hout_prod]

private theorem permOfPathChoice_inj {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {p₁ p₂ : List (Fin A.edges.length)}
    (hp1 : p₁ ∈ abpPathsTo A (A.V - 1)) (hp2 : p₂ ∈ abpPathsTo A (A.V - 1))
    {ch₁ ch₂ : Fin (normCrossings A).length → Fin 3}
    (hc1 : ValidChoice A p₁ ch₁) (hc2 : ValidChoice A p₂ ch₂)
    (heq : permOfPathChoice A p₁ ch₁ = permOfPathChoice A p₂ ch₂) :
    p₁ = p₂ ∧ ch₁ = ch₂ := by
  have horb1 := (permOfPathChoice_apply A hp1 ch₁).2.2.2
  have horb2 := (permOfPathChoice_apply A hp2 ch₂).2.2.2
  have hml_eq : (pathMainSlots A p₁).map sideToFin = (pathMainSlots A p₂).map sideToFin := by
    rw [← horb1, ← horb2, heq]
  have hp_eq : p₁ = p₂ := pathMainSlots_inj A hml_eq
  subst hp_eq
  refine ⟨rfl, funext fun c => ?_⟩
  cases hopt : pathHexPort? A p₁ c with
  | some q =>
      rw [hc1 c (by rw [hopt]; rfl), hc2 c (by rw [hopt]; rfl)]
  | none =>
      have hno := (pathHexPort_spec A hp1 c).2.1 hopt 2
      have hnin : sideToFin (.hex c (2 : Fin 3)) ∉ (pathMainSlots A p₁).map sideToFin := by
        intro hm
        obtain ⟨s, hs, hsq⟩ := List.mem_map.mp hm
        have hs_eq : s = .hex c 2 := by
          have := congrArg finToSide hsq; simp only [finToSide_sideToFin] at this; exact this
        exact hno (hs_eq ▸ hs)
      have ha1 := (permOfPathChoice_apply A hp1 ch₁).2.1 c 2 hnin
      have ha2 := (permOfPathChoice_apply A hp1 ch₂).2.1 c 2 hnin
      rw [heq, ha2] at ha1
      have hloc1 : localHexChoice A p₁ ch₁ c = unvisPerm (ch₁ c) := by
        dsimp only [localHexChoice]; rw [hopt]
      have hloc2 : localHexChoice A p₁ ch₂ c = unvisPerm (ch₂ c) := by
        dsimp only [localHexChoice]; rw [hopt]
      rw [hloc1, hloc2] at ha1
      have h2 := (SideSlot.hex.inj (sideToFin_inj ha1)).2
      rw [(unvisPerm_spec (ch₁ c)).2.2, (unvisPerm_spec (ch₂ c)).2.2] at h2
      exact h2.symm

private theorem chainCrossings_hex_ne_self {F : Type} [CommRing F] {n V E C : Nat}
    (pPort : Fin 3) :
    ∀ (ls : List (Fin C)) (w0 : SideSlot V E C), ls.Nodup →
      (∀ c ∈ ls, w0 ≠ .hex c pPort) →
      ∀ {e : RawBipEdge F n V E C}, e ∈ (chainCrossings pPort w0 ls).1 → e.u ≠ e.v
  | [], _, _, _, _, h => by simp [chainCrossings] at h
  | c :: cs, w0, hnd, hw, e, he => by
      obtain ⟨hc_nin, hcs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [chainCrossings] at he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact fun heq => hw c List.mem_cons_self heq.symm
      · exact chainCrossings_hex_ne_self pPort cs (.hex c pPort) hcs_nd
          (fun c' hc' h => hc_nin ((SideSlot.hex.inj h).1 ▸ hc')) hrest

private theorem rawEdge_hex_ne_self_01_local {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length} (he : e ∈ abpRawEdges A cs)
    (c : Fin cs.length) (p : Fin 3) (hp2 : p ≠ 2) :
    ¬ (e.u = .hex c p ∧ e.v = .hex c p) := by
  rintro ⟨hu, hv⟩
  have hne : e.u ≠ e.v → False := fun h => h (hu.trans hv.symm)
  dsimp only [abpRawEdges] at he
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at he
  rcases he with (((⟨v, hv'⟩ | (rfl | rfl | rfl)) | ⟨c', hc'⟩) | ⟨k, hk⟩)
  · split_ifs at hv'; cases Option.some.inj hv'; cases hu
  · cases hu
  · cases hu
  · cases hu
  · rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · rw [← hu] at hv; cases hv
    · exact hp2 (SideSlot.hex.inj hu).2.symm
  · have hr_nd : (riserCrossIdxs A cs k).Nodup := (List.nodup_finRange _).filter _
    have ht_nd : (trackCrossIdxs A cs k).Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
    have hd_nd : (dropCrossIdxs A cs k).Nodup :=
      List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
    dsimp only [wireEdgesOfEdge] at hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with ((((((rfl | rfl) | h_r) | (rfl | rfl)) | h_t) | (rfl | rfl)) | h_d) |
        (rfl | rfl | rfl)
    · cases hu
    · cases hu
    · exact hne (chainCrossings_hex_ne_self 1 _ (.seg k 0) hr_nd (fun _ _ h => by cases h) h_r)
    · cases hu
    · cases hu
    · exact hne (chainCrossings_hex_ne_self 0 _ (.seg k 1) ht_nd (fun _ _ h => by cases h) h_t)
    · cases hu
    · cases hu
    · exact hne (chainCrossings_hex_ne_self 1 _ (.seg k 2) hd_nd (fun _ _ h => by cases h) h_d)
    · cases hu
    · cases hu
    · cases hu

private theorem nonLeaky_eq_permOfPathChoice {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n)
    (σ : Equiv.Perm (Fin (sideCard A.V A.edges.length (normCrossings A).length)))
    (hpres : ValidPerm A σ) (hnl : ¬ IsLeaky A σ) :
    ∃ (p : List (Fin A.edges.length)) (_hp : p ∈ abpPathsTo A (A.V - 1))
      (ch : Fin (normCrossings A).length → Fin 3),
      ValidChoice A p ch ∧ σ = permOfPathChoice A p ch := by
  obtain ⟨p, hp, horb⟩ := nonLeaky_orbitList_eq_pathMainSlots A σ hpres hnl
  let ml := (pathMainSlots A p).map sideToFin
  let portOf : SideSlot A.V A.edges.length (normCrossings A).length → Fin 3
    | .hex _ k => k
    | _ => 0
  let ch : Fin (normCrossings A).length → Fin 3 := fun c =>
    match pathHexPort? A p c with
    | some _ => 0
    | none => portOf (finToSide (σ (sideToFin (.hex c 2))))
  have hvc : ValidChoice A p ch := fun c hc => by
    dsimp only [ch]; rw [Option.isSome_iff_exists] at hc
    rcases hc with ⟨q, hq⟩; rw [hq]
  refine ⟨p, hp, ch, hvc, Equiv.Perm.ext fun x => ?_⟩
  obtain ⟨hon, hhex, hoth, _⟩ := permOfPathChoice_apply A hp ch
  by_cases him : x ∈ ml
  · rw [hon x him]
    exact ((orbitList_props σ (sideToFin .back)).2.2.2.2.2.1 x (horb ▸ him)).symm.trans
      (by rw [horb])
  · cases hfx : finToSide x with
    | v _ | back | seg _ _ =>
        have hnh : ∀ c p', x ≠ sideToFin (.hex c p') := fun c p' h => by
          have := congrArg finToSide h; rw [hfx, finToSide_sideToFin] at this; cases this
        rw [hoth x him hnh]
        rcases non_main_stays_same_or_hex A rfl σ hpres x (horb ▸ him) with heq | hsh
        · have h1 := congrArg sideToFin heq
          simp only [sideToFin_finToSide] at h1; exact h1
        · exfalso
          rcases (sameHex_iff _ _).mp hsh with ⟨c, a, _, h1, _⟩
          rw [hfx] at h1; cases h1
    | hex c p' =>
        have hx_eq : x = sideToFin (.hex c p') := by rw [← hfx, sideToFin_finToSide]
        rw [hx_eq] at him ⊢
        rw [hhex c p' him]
        let f := hexLocalPerm A rfl σ hpres c
        have hspec := hexLocalPerm_spec A rfl σ hpres c
        have hstay : finToSide (σ (sideToFin (.hex c p'))) = .hex c (f p') :=
          hspec.1 p' (Or.inl (horb ▸ him))
        have hσ_eq : σ (sideToFin (.hex c p')) = sideToFin (.hex c (f p')) := by
          have := congrArg sideToFin hstay; simp only [sideToFin_finToSide] at this; exact this
        rw [hσ_eq]; congr 2
        cases hopt : pathHexPort? A p c with
        | some q =>
            obtain ⟨hq2, hqm, hunq⟩ := (pathHexPort_spec A hp c).1 q hopt
            have hloc : localHexChoice A p ch c = visPerm q := by
              dsimp only [localHexChoice]; rw [hopt]
            rw [hloc]
            cases hgv : (getHexVisit A rfl σ hpres c).1 with
            | none =>
                exfalso
                exact (getHexVisit A rfl σ hpres c).2 hgv q (horb ▸ List.mem_map.mpr ⟨.hex c q, hqm, rfl⟩)
            | some s =>
                rcases s with ⟨⟨qIn, pOut⟩, hhex_w⟩
                have hqp : qIn = pOut := by
                  by_contra hne
                  exact hnl ⟨hpres, c, qIn, pOut, hhex_w, hgv, hne⟩
                subst hqp
                rcases hhex_w with ⟨iMin, iMax, hiMin, hiMax, _, _, _, _, _, hmMin, _, _, _, _⟩
                have hm_qIn : SideSlot.hex c qIn ∈ pathMainSlots A p := by
                  let ol := orbitList σ (sideToFin .back)
                  have hmem : ol[iMin]'hiMin ∈ ml := by dsimp only [ml]; rw [← horb]; exact List.getElem_mem hiMin
                  obtain ⟨s0, hs0, hsq0⟩ := List.mem_map.mp hmem
                  have hs_eq : s0 = .hex c qIn := by
                    have := congrArg finToSide hsq0
                    simp only [finToSide_sideToFin] at this
                    exact this.trans hmMin
                  rwa [← hs_eq]
                have hqq : qIn = q := hunq qIn hm_qIn
                subst hqq
                have hfq := (hspec.2.2 qIn qIn _ hgv).2.2.1
                have hoth_nin : sideToFin (.hex c (other01 qIn)) ∉ orbitList σ (sideToFin .back) := by
                  rw [horb]
                  intro hm
                  obtain ⟨s0, hs0, hsq0⟩ := List.mem_map.mp hm
                  have hs_eq : s0 = .hex c (other01 qIn) := by
                    have := congrArg finToSide hsq0
                    simp only [finToSide_sideToFin] at this
                    exact this
                  have hbad := hunq (other01 qIn) (hs_eq ▸ hs0)
                  rcases (show qIn = 0 ∨ qIn = 1 by omega) with rfl | rfl <;>
                    exact absurd hbad (by decide)
                have hne_oth : f (other01 qIn) ≠ other01 qIn := fun heqf => by
                  have hst' := hspec.1 (other01 qIn) (Or.inl hoth_nin)
                  rw [heqf] at hst'
                  have ho2 : other01 qIn ≠ 2 := by
                    dsimp only [other01]; split_ifs <;> decide
                  obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A (normCrossings A) σ hpres
                    (.hex c (other01 qIn))
                  exact rawEdge_hex_ne_self_01_local A (normCrossings A) he c (other01 qIn) ho2
                    ⟨hu, by rw [hv, hst']⟩
                rw [visPerm_eq_of_fix hq2 f hfq hne_oth]
        | none =>
            have hno := (pathHexPort_spec A hp c).2.1 hopt
            have hnin_ml : ∀ p₀ : Fin 3,
                sideToFin (.hex c p₀) ∉ orbitList σ (sideToFin .back) := fun p₀ hm => by
              rw [horb] at hm
              obtain ⟨s0, hs0, hsq0⟩ := List.mem_map.mp hm
              have hs_eq : s0 = .hex c p₀ := by
                have := congrArg finToSide hsq0
                simp only [finToSide_sideToFin] at this
                exact this
              exact hno p₀ (hs_eq ▸ hs0)
            have hf0 : f 0 ≠ 0 := fun h0 => by
              have hst := hspec.1 0 (Or.inl (hnin_ml 0))
              rw [h0] at hst
              obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A (normCrossings A) σ hpres (.hex c 0)
              exact rawEdge_hex_ne_self_01_local A (normCrossings A) he c 0 (by decide)
                ⟨hu, by rw [hv, hst]⟩
            have hf1 : f 1 ≠ 1 := fun h1 => by
              have hst := hspec.1 1 (Or.inl (hnin_ml 1))
              rw [h1] at hst
              obtain ⟨e, he, hu, hv⟩ := rawEdgeOfPerm A (normCrossings A) σ hpres (.hex c 1)
              exact rawEdge_hex_ne_self_01_local A (normCrossings A) he c 1 (by decide)
                ⟨hu, by rw [hv, hst]⟩
            have hfeq := permFin3_unvis_eq f hf0 hf1
            have hch_eq : ch c = f 2 := by
              dsimp only [ch]; rw [hopt]
              have hst2 := hspec.1 2 (Or.inl (hnin_ml 2))
              rw [hst2]
            have hloc : localHexChoice A p ch c = unvisPerm (ch c) := by
              dsimp only [localHexChoice]; rw [hopt]
            rw [hloc, hch_eq, ← hfeq]

open Classical in
/-- **Exact Planar Matching Permanent Theorem (`matPerm_abpToPlanarBip`):**
For every commutative ring homomorphism `ι : F →+* S`, normalized algebraic branching program
`A : NormABP F n`, and input vector `x : Fin n → S`, the permanent of the bipartite biadjacency
matrix of `abpToPlanarBip A` equals `A.eval ι x` identically. -/
theorem matPerm_abpToPlanarBip {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (A : NormABP F n) (ι : F →+* S) (x : Fin n → S) :
    matPerm ((abpToPlanarBip A).weightMat ι x) = A.eval ι x := by
  rw [sum_nonLeakyPerms_eq]
  let S_p : Finset (List (Fin A.edges.length)) := (abpPathsTo A (A.V - 1)).toFinset
  let PSub := ↥S_p
  let C := (normCrossings A).length
  let Ch := Fin C → Fin 3
  let dom : Finset (Σ _ : PSub, Ch) :=
    Finset.univ.filter fun pc => ValidChoice A pc.1.1 pc.2
  have hbij : (∑ σ ∈ Finset.univ.filter (fun σ => ValidPerm A σ ∧ ¬ IsLeaky A σ), permWeight A ι x σ) =
      ∑ pc ∈ dom, permWeight A ι x (permOfPathChoice A pc.1.1 pc.2) := by
    refine (Finset.sum_bij (fun pc hpc => permOfPathChoice A pc.1.1 pc.2)
      (fun pc _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, permOfPathChoice_valid_and_nonLeaky A (List.mem_toFinset.mp pc.1.2) pc.2⟩)
      (fun pc1 h1 pc2 h2 heq => by
        have hv1 := (Finset.mem_filter.mp h1).2
        have hv2 := (Finset.mem_filter.mp h2).2
        obtain ⟨hp_eq, hc_eq⟩ := permOfPathChoice_inj A
          (List.mem_toFinset.mp pc1.1.2) (List.mem_toFinset.mp pc2.1.2) hv1 hv2 heq
        cases pc1 with | mk p1 c1 =>
        cases pc2 with | mk p2 c2 =>
        dsimp only at hp_eq hc_eq
        have hp_sub : p1 = p2 := Subtype.ext hp_eq
        subst hp_sub; subst hc_eq; rfl)
      (fun σ hσ => by
        have hm := (Finset.mem_filter.mp hσ).2
        obtain ⟨p, hp, ch, hvc, rfl⟩ := nonLeaky_eq_permOfPathChoice A σ hm.1 hm.2
        exact ⟨⟨⟨p, List.mem_toFinset.mpr hp⟩, ch⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  rw [hbij]
  have hfilt : (∑ pc ∈ dom, permWeight A ι x (permOfPathChoice A pc.1.1 pc.2)) =
      ∑ pc : (Σ p : PSub, Ch),
        pathProd A ι x pc.1.1 * ∏ c : Fin C, choiceFactor (S := S) A pc.1.1 c (pc.2 c) := by
    dsimp only [dom]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun pc _ => ?_
    by_cases hvc : ValidChoice A pc.1.1 pc.2
    · rw [ite_eq_left hvc, permOfPathChoice_weight A ι x (List.mem_toFinset.mp pc.1.2) pc.2]
      congr 1
      refine Finset.prod_congr rfl fun c _ => ?_
      dsimp only [choiceFactor]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hvc c h1) h2
      · rfl
      · rfl
    · rw [ite_eq_right hvc]
      have hbad : ∃ c : Fin C, (pathHexPort? A pc.1.1 c).isSome ∧ pc.2 c ≠ 0 := by
        by_contra hall
        apply hvc
        intro c hc
        by_contra hnz
        exact hall ⟨c, hc, hnz⟩
      rcases hbad with ⟨c₀, hso, hnz⟩
      have hzero : (∏ c : Fin C, choiceFactor (S := S) A pc.1.1 c (pc.2 c)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
        dsimp only [choiceFactor]
        rw [ite_eq_left hso, ite_eq_right hnz]
      rw [hzero, mul_zero]
  rw [hfilt, Fintype.sum_sigma]
  have hinner : ∀ p : PSub,
      (∑ ch : Ch, pathProd A ι x p.1 * ∏ c : Fin C, choiceFactor (S := S) A p.1 c (ch c)) =
      pathProd A ι x p.1 := fun p => by
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun c j => choiceFactor (S := S) A p.1 c j)]
    simp only [sum_choiceFactor_eq_one, Finset.prod_const_one, mul_one]
  rw [Finset.sum_congr rfl fun p _ => hinner p]
  have hsum_paths : (∑ p : PSub, pathProd A ι x p.1) =
      ((abpPathsTo A (A.V - 1)).map (pathProd A ι x)).sum := by
    have hnd := (abpPathsTo_props A (A.V - 1)).1
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_bij (fun p _ => p.1) (fun p _ => p.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_paths, ← evalVert_eq_sum_abpPathsTo A ι x (A.V - 1)]
  rfl

/-! ## Section 3: Global Complexity Equivalence `SPM(planar) = VBP` & `decide` Witness -/

/-- **`VBP ⊆ SPM(planar)` (`inVBP_subset_inSPMPlanar`):**
Every polynomial family computed by polynomial-size `ABP`s over `[CommRing F]` admits a
polynomial-size signed planar bipartite matching family computing the exact same formal
polynomial over every `F`-algebra `[CommRing S]`. -/
theorem inVBP_subset_inSPMPlanar {F : Type} [CommRing F] {P : PolyFamily F}
    (h : InVBP F P) : InSPMPlanar F P := by
  obtain ⟨hbnd, A, cs, ks, hWF, hsz, hev⟩ := h
  refine ⟨hbnd, fun n => abpToPlanarBip (normABP (A n) (hWF n)),
    16 * (cs + 4) ^ 4, 4 * ks, fun n => ?_, fun {S} _ ι n x => ?_⟩
  · have hG := abpToPlanarBip_size_le (normABP (A n) (hWF n))
    have hV := normABP_V_le (A n) (hWF n)
    have hE := normABP_edges_length_le (A n) (hWF n)
    have hA := hsz n
    dsimp only [ABP.size] at hA
    have hp : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow ks (n + 2) (by omega)
    have hsum : (normABP (A n) (hWF n)).V + (normABP (A n) (hWF n)).edges.length + 2 ≤
        (cs + 4) * (n + 2) ^ ks := by
      calc (normABP (A n) (hWF n)).V + (normABP (A n) (hWF n)).edges.length + 2
          ≤ ((A n).numVerts + 2) + ((A n).edges.length + 1) + 2 := by omega
        _ ≤ cs * (n + 2) ^ ks + 4 := by omega
        _ ≤ cs * (n + 2) ^ ks + 4 * (n + 2) ^ ks := by omega
        _ = (cs + 4) * (n + 2) ^ ks := by ring
    calc (abpToPlanarBip (normABP (A n) (hWF n))).size
        ≤ 16 * ((normABP (A n) (hWF n)).V + (normABP (A n) (hWF n)).edges.length + 2) ^ 4 := hG
      _ ≤ 16 * ((cs + 4) * (n + 2) ^ ks) ^ 4 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hsum 4)
      _ = 16 * (cs + 4) ^ 4 * (n + 2) ^ (4 * ks) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc, mul_comm ks 4]
  · rw [matPerm_abpToPlanarBip, normABP_eval_eq, hev]

/-- **Planar Bipartite Matching = Algebraic Branching Programs (`inVBP_iff_inSPMPlanar`):**
Over every commutative ring `[CommRing F]`, `SPM(planar)` equals `VBP` unconditionally (`FKL '07/'10`,
*WG '07* / *TCS '10* via `abpToPlanarBip` and Mahajan–Vinay determinant `mvDetABP`). -/
theorem inVBP_iff_inSPMPlanar {F : Type} [CommRing F] (P : PolyFamily F) :
    InSPMPlanar F P ↔ InVBP F P :=
  ⟨inSPMPlanar_subset_inVBP, inVBP_subset_inSPMPlanar⟩

private def oneEdgeWitnessNormABP : NormABP Int 1 where
  V := 2
  hV := le_rfl
  edges := [{ u := 0, v := 1, label := .var 0 }]
  wf := fun e he => by rw [List.mem_singleton.mp he]; exact ⟨Nat.zero_lt_one, Nat.one_lt_two⟩

/-- Choice-free `decide` witness verifying the `1`-edge planar compiler instance sizes
(`m = 7`, zero crossings), and local `M_hex` port weights summing `1 + 1 + (-1) = 1`. -/
theorem planar_abp_decide_witness :
    (abpToPlanarBip oneEdgeWitnessNormABP).m = 7 ∧
    (normCrossings oneEdgeWitnessNormABP).length = 0 ∧
    ((unvisPerm 0 2 = 0 ∧ unvisPerm 1 2 = 1 ∧ unvisPerm 2 2 = 2) ∧
      ((1 : Int) + 1 + (-1) = 1)) := by
  decide

/-- Choice-free witness certifying that the `1`-edge planar compiler emits `12` bipartite edges,
unique source-to-sink path `[[⟨0, Nat.zero_lt_one⟩]]`, and evaluates variable `x₀ = 7` to `7`. -/
theorem planar_abp_edges_length_witness :
    (abpToPlanarBip oneEdgeWitnessNormABP).edges.length = 12 ∧
    abpPathsTo oneEdgeWitnessNormABP 1 = [[⟨0, Nat.zero_lt_one⟩]] ∧
    oneEdgeWitnessNormABP.eval (RingHom.id Int) (fun _ => 7) = 7 := by
  have hcs : normCrossings oneEdgeWitnessNormABP = [] := by decide
  refine ⟨?_, ?_, ?_⟩
  · have hr : riserCrossIdxs oneEdgeWitnessNormABP [] ⟨0, Nat.zero_lt_one⟩ = [] := rfl
    have ht : trackCrossIdxs oneEdgeWitnessNormABP [] ⟨0, Nat.zero_lt_one⟩ = [] := by
      simp [trackCrossIdxs]
    have hd : dropCrossIdxs oneEdgeWitnessNormABP [] ⟨0, Nat.zero_lt_one⟩ = [] := rfl
    have hw0 : (wireEdgesOfEdge oneEdgeWitnessNormABP [] ⟨0, Nat.zero_lt_one⟩).length = 9 := by
      rw [wireEdgesOfEdge, hr, ht, hd]
      decide
    have hfr : List.finRange oneEdgeWitnessNormABP.edges.length = [⟨0, Nat.zero_lt_one⟩] := by
      decide
    change (abpBipEdges oneEdgeWitnessNormABP (normCrossings oneEdgeWitnessNormABP)).length = 12
    rw [hcs]
    dsimp only [abpBipEdges, abpRawEdges]
    rw [List.length_map, List.length_append, List.length_append, List.length_append,
      hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil, hw0]
    decide
  · have hflt : ((List.finRange oneEdgeWitnessNormABP.edges.length).filter
        fun k => decide (oneEdgeWitnessNormABP.edges[k.val].v = 1)) = [⟨0, Nat.zero_lt_one⟩] := by
      decide
    have hp0 : abpPathsTo oneEdgeWitnessNormABP 0 = [[]] := by
      rw [abpPathsTo]; decide
    rw [abpPathsTo, hflt, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change [] ++ (if _ : (0 : Nat) < 1 then
        (abpPathsTo oneEdgeWitnessNormABP 0).map (fun p => p ++ [⟨0, Nat.zero_lt_one⟩]) else []) =
      [[⟨0, Nat.zero_lt_one⟩]]
    rw [dite_eq_left Nat.zero_lt_one, hp0]
    decide
  · have he0 : NormABP.evalVert oneEdgeWitnessNormABP.edges (RingHom.id Int) (fun _ => 7) 0 = 1 := by
      rw [NormABP.evalVert]; decide
    have hflt : (oneEdgeWitnessNormABP.edges.filter fun e => decide (e.v = 1)) =
        [{ u := 0, v := 1, label := ABPLabel.var 0 }] := by decide
    rw [NormABP.eval, show oneEdgeWitnessNormABP.V - 1 = 1 from rfl, NormABP.evalVert, hflt]
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      dite_eq_left Nat.zero_lt_one, he0]
    decide

end PNP.HexPlanarABPPathsTheoremCore