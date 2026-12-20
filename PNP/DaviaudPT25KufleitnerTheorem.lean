/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25KufleitnerForest

/-!
# Constructive Kufleitner (2008) Factorization Forest Theorem (`H <= 3|S| - 1`)

This module proves Manfred Kufleitner's sharp `H <= 3|S| - 1` factorization forest theorem over
any finite semigroup `FinSemigroup S` by `J`-class splitting recursion (`buildJ`), right-to-left
minimal-suffix peeling (`peelRTL`), and upper-ideal fuel recursion (`buildU`):
- Manfred Kufleitner, *"The Height of Factorization Forests"*, *MFCS 2008*, LNCS Vol. 5162,
  pp. 443-454 (`doi:10.1007/978-3-540-85238-4_36`).

## Main Theorems

- `buildJ_spec`: sharp height bound `hBound h0 eMax c` within a `J`-class.
- `kuf08_factorization_forest`: every nonempty list `a :: as` admits a valid factorization forest
  `kuf08_factorization_tree F a as` of height `<= 3 * F.elems.length - 1`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem ite_of_pos {A : Type} (c : Prop) [inst : Decidable c] (a b : A) (h : c) :
    (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hc => exact False.elim (hc h)

private theorem ite_of_neg {A : Type} (c : Prop) [inst : Decidable c] (a b : A) (h : Not c) :
    (if c then a else b) = b := by
  cases inst with
  | isTrue hc => exact False.elim (h hc)
  | isFalse _ => rfl

/-! ## Section 4: `J`-Class Recursion, Right-to-Left Peeling, and Main Bound -/

/-- `tagPref` splits cleanly over list append. -/
theorem tagPref_append {S : Type} (F : FinSemigroup S) (seed : S)
    (xs ys : List (Prod (FactTree S) S)) :
    tagPref F seed (xs ++ ys) = tagPref F seed xs ++ tagPref F (itemsProd F xs seed) ys := by
  induction xs generalizing seed with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.cons_append, tagPref]
    exact congrArg (List.cons (q, F.mul seed q.2)) (ih (F.mul seed q.2))

/-- `lastWithHead` on an appended singleton returns that trailing element. -/
theorem lastWithHead_append_singleton {A : Type} (a b : A) (xs : List A) :
    lastWithHead a (xs ++ [b]) = b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

/-- If `tagPref F seed items = pre ++ post`, both parts are `tagPref` with matched seed. -/
theorem tagPref_split_eq {S : Type} (F : FinSemigroup S) (seed : S)
    (items : List (Prod (FactTree S) S))
    (pre post : List (Prod (Prod (FactTree S) S) S))
    (heq : tagPref F seed items = pre ++ post) :
    items = pre.map Prod.fst ++ post.map Prod.fst /\
    pre = tagPref F seed (pre.map Prod.fst) /\
    post = tagPref F (itemsProd F (pre.map Prod.fst) seed) (post.map Prod.fst) := by
  have hitems : items = pre.map Prod.fst ++ post.map Prod.fst := by
    have h1 := tagPref_map_fst F seed items
    rw [heq, List.map_append] at h1
    exact h1.symm
  have happ : pre ++ post = tagPref F seed (pre.map Prod.fst) ++
      tagPref F (itemsProd F (pre.map Prod.fst) seed) (post.map Prod.fst) := by
    rw [<- heq, hitems, tagPref_append]
  have hlen : pre.length = (tagPref F seed (pre.map Prod.fst)).length := by
    rw [tagPref_length, List.length_map]
  have hinj := List.append_inj happ hlen
  exact And.intro hitems hinj

/-- When `tagPref F seed items = hd :: tl`, `(lastWithHead hd tl).2 = itemsProd F items seed`. -/
theorem tagPref_eq_last_snd {S : Type} (F : FinSemigroup S) (seed : S)
    (items : List (Prod (FactTree S) S))
    (hd : Prod (Prod (FactTree S) S) S) (tl : List (Prod (Prod (FactTree S) S) S))
    (hxs : tagPref F seed items = hd :: tl) :
    (lastWithHead hd tl).2 = itemsProd F items seed := by
  cases items with
  | nil => simp only [tagPref] at hxs; cases hxs
  | cons q qs =>
    have hlast := tagPref_last_snd F seed q (q :: qs)
    change (lastWithHead (q, seed) (tagPref F seed (q :: qs))).2 = itemsProd F (q :: qs) seed at hlast
    rw [hxs] at hlast
    exact hlast

/-- Product of chunk items ending in `b` matches `b.2` when tagged from `seed`. -/
theorem tagPref_chunk_last_snd {S : Type} (F : FinSemigroup S) (seed : S)
    (xs : List (Prod (Prod (FactTree S) S) S)) (b : Prod (Prod (FactTree S) S) S)
    (hxs : xs ++ [b] = tagPref F seed (xs.map Prod.fst ++ [b.1])) :
    itemsProd F (xs.map Prod.fst ++ [b.1]) seed = b.2 := by
  cases xs with
  | nil =>
    simp only [List.nil_append, List.map_nil, tagPref, List.cons.injEq] at hxs
    rw [hxs.1]; rfl
  | cons a as =>
    have h1 := tagPref_eq_last_snd F seed ((a :: as).map Prod.fst ++ [b.1]) a (as ++ [b]) hxs.symm
    rw [lastWithHead_append_singleton] at h1
    exact h1.symm

/-- Every cumulative prefix in `yEff :: (tagPref F yEff ps).map Prod.snd` stays in `R(yEff)` and `J(x)`. -/
theorem tagPref_mem_requiv {S : Type} (F : FinSemigroup S) (x yEff : S)
    (ps : List (Prod (FactTree S) S))
    (hy : Jequiv F yEff x) (hprod : Jequiv F (itemsProd F ps yEff) x) :
    forall v, MemL v (yEff :: (tagPref F yEff ps).map Prod.snd) ->
      Requiv F v yEff /\ Jequiv F v x := by
  have hbounds : forall (y : S) (qs : List (Prod (FactTree S) S)) (v : S),
      MemL v (y :: (tagPref F y qs).map Prod.snd) ->
      Rle F v y /\ Rle F (itemsProd F qs y) v := by
    intro y qs
    induction qs generalizing y with
    | nil =>
      intro v hv
      simp only [tagPref, List.map_nil, List.mem_singleton] at hv
      rw [hv]; exact And.intro (rle_refl F y) (rle_refl F y)
    | cons q qs ih =>
      intro v hv
      simp only [tagPref, List.map_cons] at hv
      cases List.mem_cons.mp hv with
      | inl heq =>
        rw [heq]
        refine And.intro (rle_refl F y) ?_
        change Rle F (itemsProd F qs (F.mul y q.2)) y
        rw [itemsProd_cons_fold]
        exact Exists.intro (some (itemsProd F qs q.2)) rfl
      | inr htail =>
        have hsub := ih (F.mul y q.2) v htail
        refine And.intro (rle_trans F hsub.1 (Exists.intro (some q.2) rfl)) hsub.2
  intro v hv
  have hb := hbounds yEff ps v hv
  have hjvx : Jequiv F v x :=
    And.intro (jle_trans F (rle_imp_jle F hb.1) hy.1) (jle_trans F hprod.2 (rle_imp_jle F hb.2))
  have hjvy : Jequiv F v yEff := jequiv_trans F hjvx (jequiv_symm F hy)
  exact And.intro (And.intro hb.1 (stability_R F hb.1 hjvy.2)) hjvx

/-- `lastWithHead` belongs to the nonempty list `hd :: tl`. -/
theorem lastWithHead_mem {A : Type} (hd : A) (tl : List A) :
    MemL (lastWithHead hd tl) (hd :: tl) := by
  induction tl generalizing hd with
  | nil => exact List.mem_cons_self
  | cons x xs ih => exact List.mem_cons_of_mem hd (ih x)

/-- Concatenation distributes across `itemsProd`. -/
theorem itemsProd_append_list {S : Type} (F : FinSemigroup S)
    (xs ys : List (Prod (FactTree S) S)) (acc : S) :
    itemsProd F (xs ++ ys) acc = itemsProd F ys (itemsProd F xs acc) := by
  simp only [itemsProd, prodNE, List.map_append, List.foldl_append]

/-- Helper combining chunked `collectHits` segments using a bounded recursive interior builder. -/
private def buildJRunChunks {S : Type} (F : FinSemigroup S) (vLast : S)
    (recInt : Prod (FactTree S) S -> List (Prod (FactTree S) S) -> FactTree S)
    (tFirst : FactTree S) (rest : List (Prod (Prod (FactTree S) S) S)) : FactTree S :=
  let chunks := collectHits F.decEq vLast [] rest
  let pairs : List (Prod (FactTree S) S) := chunks.map fun c =>
    match c.1 with
    | [] => c.2.1
    | r0 :: rs =>
      let rItems := rs.map Prod.fst
      (.bin (recInt r0.1 rItems) c.2.1.1, F.mul (itemsProd F rItems r0.1.2) c.2.1.2)
  match pairs with
  | [] => tFirst
  | c0 :: cs => .bin tFirst (combineLZAux F c0 cs)

/-- Constructive `J`-class builder over prefix-tracked items with optional `headU`. -/
def buildJ {S : Type} (F : FinSemigroup S)
    (headU : Option (Prod (FactTree S) S)) (y : S) (p0 : Prod (FactTree S) S)
    (ps : List (Prod (FactTree S) S)) : FactTree S :=
  letI := F.decEq
  let yEff := headU.elim y (fun hu => F.mul hu.2 y)
  let t0 := headU.elim p0.1 (fun hu => .bin hu.1 p0.1)
  match ps with
  | [] => t0
  | p1 :: ps' =>
    let tList := tagPref F yEff (p1 :: ps')
    if activeCount F (yEff :: tList.map Prod.snd) <= 1 then
      .bin t0 (combineLZAux F p1 ps')
    else
      let vLast := (lastWithHead (p0, yEff) tList).2
      let recInt (r0 : Prod (FactTree S) S) (rItems : List (Prod (FactTree S) S)) : FactTree S :=
        if _h : rItems.length < ps'.length + 1 then
          buildJ F none (F.mul vLast r0.2) r0 rItems
        else r0.1
      if yEff = vLast then
        buildJRunChunks F vLast recInt t0 tList
      else
        match splitFirstHit F.decEq vLast tList with
        | some (pre, (hit, r_hd :: r_tl)) =>
          let tPre := if _h : (pre.map Prod.fst).length < ps'.length + 1 then
            buildJ F headU y p0 (pre.map Prod.fst)
            else t0
          buildJRunChunks F vLast recInt (.bin tPre hit.1.1) (r_hd :: r_tl)
        | _ =>
          let sp := splitLastNE p1 ps'
          let tPref := if _h : sp.1.length < ps'.length + 1 then
            buildJ F headU y p0 sp.1
            else t0
          .bin tPref sp.2.1
termination_by ps.length
decreasing_by
  all_goals (simp_wf; first | assumption | (simp only [List.length_map] at *; assumption))

private theorem tagPref_chunks_invariant {S : Type} (F : FinSemigroup S) (vLast : S) :
    forall chunks : List (Prod (List (Prod (Prod (FactTree S) S) S)) (Prod (Prod (FactTree S) S) S)),
      chunks.flatMap (fun c => c.1 ++ [c.2]) =
        tagPref F vLast ((chunks.flatMap (fun c => c.1 ++ [c.2])).map Prod.fst) ->
      (forall c, MemL c chunks -> c.2.2 = vLast) ->
      forall c, MemL c chunks ->
        c.1 ++ [c.2] = tagPref F vLast ((c.1.map Prod.fst) ++ [c.2.1]) := by
  intro chunks hflat hhit c hc
  induction chunks with
  | nil => cases hc
  | cons ch chs ih =>
    simp only [List.flatMap_cons] at hflat
    have hflat' : (ch.1 ++ [ch.2]) ++ chs.flatMap (fun c => c.1 ++ [c.2]) =
        tagPref F vLast ((ch.1 ++ [ch.2] ++ chs.flatMap (fun c => c.1 ++ [c.2])).map Prod.fst) :=
      hflat
    rw [List.map_append, tagPref_append] at hflat'
    have hlen1 : (ch.1 ++ [ch.2]).length =
        (tagPref F vLast ((ch.1 ++ [ch.2]).map Prod.fst)).length := by
      rw [tagPref_length, List.length_map]
    have hinj := List.append_inj hflat' hlen1
    have hch1 : ch.1 ++ [ch.2] = tagPref F vLast (ch.1.map Prod.fst ++ [ch.2.1]) := by
      simpa [List.map_append] using hinj.1
    cases List.mem_cons.mp hc with
    | inl heq => rw [heq]; exact hch1
    | inr hm =>
      have hlast : itemsProd F ((ch.1 ++ [ch.2]).map Prod.fst) vLast = vLast := by
        have hch1' : ch.1 ++ [ch.2] = tagPref F vLast (ch.1.map Prod.fst ++ [ch.2.1]) := hch1
        have hl := tagPref_chunk_last_snd F vLast ch.1 ch.2 hch1'
        rw [List.map_append]
        exact hl.trans (hhit ch List.mem_cons_self)
      rw [hlast] at hinj
      have hrest_eq : chs.flatMap (fun c => c.1 ++ [c.2]) =
          tagPref F vLast ((chs.flatMap (fun c => c.1 ++ [c.2])).map Prod.fst) := by
        simpa [List.map_flatMap] using hinj.2
      exact ih hrest_eq (fun c' hm' => hhit c' (List.mem_cons_of_mem ch hm')) hm

private theorem buildJRunChunks_spec {S : Type} (F : FinSemigroup S) (x : S) (h0 eMax c : Nat)
    (yEff vLast : S) (tFirst : FactTree S) (tFirstVal : S) (tFirstItems : List (Prod (FactTree S) S))
    (rest : List (Prod (Prod (FactTree S) S) S))
    (r_hd : Prod (Prod (FactTree S) S) S) (r_tl : List (Prod (Prod (FactTree S) S) S))
    (hrest_ne : rest = r_hd :: r_tl)
    (recInt : Prod (FactTree S) S -> List (Prod (FactTree S) S) -> FactTree S)
    (hrec : forall r0 : Prod (Prod (FactTree S) S) S, forall rs : List (Prod (Prod (FactTree S) S) S),
      (r0 :: rs).length <= rest.length ->
      (forall q, MemL q (r0.1 :: rs.map Prod.fst) ->
        ValidTree F q.1 q.2 /\ treeHeight q.1 <= h0 /\ Jequiv F q.2 x) ->
      Jequiv F (F.mul vLast r0.1.2) x ->
      Jequiv F (itemsProd F (rs.map Prod.fst) (F.mul vLast r0.1.2)) x ->
      eMax = maxEInR F (F.mul vLast r0.1.2) ->
      activeCount F ((F.mul vLast r0.1.2) ::
        (tagPref F (F.mul vLast r0.1.2) (rs.map Prod.fst)).map Prod.snd) <= c - 1 ->
      let t := recInt r0.1 (rs.map Prod.fst)
      ValidTree F t (itemsProd F (rs.map Prod.fst) r0.1.2) /\
      treeHeight t <= hBound h0 eMax (c - 1) /\
      treeYield t = itemsYield (r0.1 :: rs.map Prod.fst))
    (htFirst : ValidTree F tFirst tFirstVal /\ treeHeight tFirst <= hBound h0 eMax (c - 1) + 1 /\
      treeYield tFirst = itemsYield tFirstItems)
    (hrest_tag : rest = tagPref F vLast (rest.map Prod.fst))
    (hrest_last : (lastWithHead r_hd r_tl).2 = vLast)
    (hrest_items : forall q, MemL q (rest.map Prod.fst) ->
      ValidTree F q.1 q.2 /\ treeHeight q.1 <= h0 /\ Jequiv F q.2 x)
    (hrest_vals : forall v, MemL v (rest.map Prod.snd) -> Requiv F v yEff /\ Jequiv F v x)
    (heMax : eMax = maxEInR F yEff)
    (hvLast_req : Requiv F vLast yEff) (hvLast_j : Jequiv F vLast x)
    (hc_ge2 : 2 <= c)
    (hcnt_sub : forall m_vals : List S,
      (forall v, MemL v m_vals -> MemL v (rest.map Prod.snd) /\ Not (v = vLast)) ->
      activeCount F m_vals <= c - 1) :
    let t := buildJRunChunks F vLast recInt tFirst rest
    ValidTree F t (F.mul tFirstVal (itemsProd F (r_tl.map Prod.fst) r_hd.1.2)) /\
    treeHeight t <= hBound h0 eMax c /\
    treeYield t = itemsYield tFirstItems ++ itemsYield (rest.map Prod.fst) := by
  let chunks := collectHits F.decEq vLast [] rest
  have hch_sp := collectHits_spec F.decEq vLast [] rest (fun _ hm => by cases hm)
    (fun _ => rfl)
    (fun a rs hrs => by rw [hrest_ne] at hrs; cases hrs; exact hrest_last)
  have hch_len := collectHits_length_le F.decEq vLast [] rest
  have htag_eq : chunks.flatMap (fun ch => ch.1 ++ [ch.2]) =
      tagPref F vLast ((chunks.flatMap (fun ch => ch.1 ++ [ch.2])).map Prod.fst) := by
    rw [hch_sp.1, List.nil_append]; exact hrest_tag
  have hch_inv := tagPref_chunks_invariant F vLast chunks htag_eq (fun ch hch => (hch_sp.2.2 ch hch).1)
  let mkPair : Prod (List (Prod (Prod (FactTree S) S) S)) (Prod (Prod (FactTree S) S) S) ->
      Prod (FactTree S) S := fun ch =>
    match ch.1 with
    | [] => ch.2.1
    | r0 :: rs =>
      let rItems := rs.map Prod.fst
      (.bin (recInt r0.1 rItems) ch.2.1.1, F.mul (itemsProd F rItems r0.1.2) ch.2.1.2)
  have hpair_spec : forall ch, MemL ch chunks ->
      let pr := mkPair ch
      let chItems := ch.1.map Prod.fst ++ [ch.2.1]
      ValidTree F pr.1 pr.2 /\
      treeHeight pr.1 <= hBound h0 eMax (c - 1) + 1 /\
      treeYield pr.1 = itemsYield chItems /\
      InE F vLast pr.2 /\
      F.mul vLast pr.2 = vLast /\
      (forall acc, itemsProd F chItems acc = F.mul acc pr.2) := by
    intro ch hch
    have hcm := hch_sp.2.2 ch hch
    have htag_ch := hch_inv ch hch
    have hmem_ch_in_rest : forall e, MemL e (ch.1 ++ [ch.2]) -> MemL e rest := by
      intro e he
      have h1 : MemL e (chunks.flatMap (fun c => c.1 ++ [c.2])) :=
        List.mem_flatMap.mpr (Exists.intro ch (And.intro hch he))
      rw [hch_sp.1, List.nil_append] at h1
      exact h1
    have hhit_item : ValidTree F ch.2.1.1 ch.2.1.2 /\ treeHeight ch.2.1.1 <= h0 /\ Jequiv F ch.2.1.2 x :=
      hrest_items ch.2.1 (List.mem_map.mpr (Exists.intro ch.2 (And.intro
        (hmem_ch_in_rest ch.2 (by simp)) rfl)))
    have hprod_chunk_eq : itemsProd F (ch.1.map Prod.fst ++ [ch.2.1]) vLast = vLast := by
      exact (tagPref_chunk_last_snd F vLast ch.1 ch.2 htag_ch).trans hcm.1
    have h1_le_hBound : h0 <= hBound h0 eMax (c - 1) := by
      have h1 := h0_add_one_le_hBound h0 eMax (c - 1) (by omega)
      omega
    cases hch1 : ch.1 with
    | nil =>
      dsimp only [mkPair]
      rw [hch1]
      have hmul_eq : F.mul vLast ch.2.1.2 = vLast := by
        simpa [hch1, itemsProd, prodNE] using hprod_chunk_eq
      have hinE : InE F vLast ch.2.1.2 :=
        And.intro (jequiv_trans F hhit_item.2.2 (jequiv_symm F hvLast_j)) hmul_eq
      refine And.intro hhit_item.1
        (And.intro ?_ (And.intro (by simp [itemsYield]) (And.intro hinE (And.intro hmul_eq ?_))))
      . exact Nat.le_trans hhit_item.2.1 (Nat.le_trans h1_le_hBound (Nat.le_succ _))
      . intro acc; rfl
    | cons r0 rs =>
      dsimp only [mkPair]
      rw [hch1]
      have hr_len : (r0 :: rs).length <= rest.length := by
        have hl := hch_len ch hch
        rw [hch1] at hl; simp at hl; exact hl
      have hr_items : forall q, MemL q (r0.1 :: rs.map Prod.fst) ->
          ValidTree F q.1 q.2 /\ treeHeight q.1 <= h0 /\ Jequiv F q.2 x := by
        intro q hq
        apply hrest_items
        apply List.mem_map.mpr
        cases List.mem_cons.mp hq with
        | inl heq =>
          rw [heq]
          exact Exists.intro r0 (And.intro (hmem_ch_in_rest r0 (by rw [hch1]; simp)) rfl)
        | inr hm =>
          cases List.mem_map.mp hm with | intro e he =>
          refine Exists.intro e (And.intro (hmem_ch_in_rest e ?_) he.2)
          rw [hch1]; exact List.mem_cons_of_mem r0 (List.mem_append.mpr (Or.inl he.1))
      have htag_split : r0 :: rs = tagPref F vLast (r0.1 :: rs.map Prod.fst) := by
        rw [hch1] at htag_ch
        have hsp_ch := tagPref_split_eq F vLast (r0.1 :: rs.map Prod.fst ++ [ch.2.1])
          (r0 :: rs) [ch.2] htag_ch.symm
        exact hsp_ch.2.1
      have hr0_snd : r0.2 = F.mul vLast r0.1.2 := by
        simp only [tagPref] at htag_split
        exact (Prod.mk.inj (List.cons.inj htag_split).1).2
      have hrs_tag : rs = tagPref F (F.mul vLast r0.1.2) (rs.map Prod.fst) := by
        simp only [tagPref] at htag_split
        exact (List.cons.inj htag_split).2
      have hvals_r : forall v, MemL v (r0.2 :: rs.map Prod.snd) ->
          Requiv F v yEff /\ Jequiv F v x /\ Not (v = vLast) := by
        intro v hv
        have hmem_e : exists e, MemL e (r0 :: rs) /\ e.2 = v := by
          cases List.mem_cons.mp hv with
          | inl heq => exact Exists.intro r0 (And.intro List.mem_cons_self heq.symm)
          | inr hm =>
            cases List.mem_map.mp hm with | intro e he =>
            exact Exists.intro e (And.intro (List.mem_cons_of_mem r0 he.1) he.2)
        cases hmem_e with | intro e he =>
        have herest : MemL e rest := hmem_ch_in_rest e (by rw [hch1]; exact List.mem_append.mpr (Or.inl he.1))
        have hvr := hrest_vals v (List.mem_map.mpr (Exists.intro e (And.intro herest he.2)))
        have hne := (hcm.2 e (by rw [hch1]; exact he.1)).1
        rw [he.2] at hne
        exact And.intro hvr.1 (And.intro hvr.2 hne)
      have hy_r := hvals_r r0.2 List.mem_cons_self
      rw [hr0_snd] at hy_r
      have hemax_r : eMax = maxEInR F (F.mul vLast r0.1.2) := by
        rw [heMax]; exact (maxEInR_congr F hy_r.1).symm
      have hlast_r : itemsProd F (rs.map Prod.fst) (F.mul vLast r0.1.2) = (lastWithHead r0 rs).2 := by
        have hl := tagPref_last_snd F (F.mul vLast r0.1.2) r0.1 (rs.map Prod.fst)
        have hl' : (lastWithHead (r0.1, F.mul vLast r0.1.2)
            (tagPref F (F.mul vLast r0.1.2) (rs.map Prod.fst))).2 = _ := hl
        rw [<- hrs_tag] at hl'
        have hlast_in : MemL (lastWithHead r0 rs) (r0 :: rs) := lastWithHead_mem r0 rs
        rw [<- hl']
        cases rs with
        | nil => simp [lastWithHead, hr0_snd]
        | cons a as =>
          have hstep : forall (h1 h2 : Prod (Prod (FactTree S) S) S) (tl : List (Prod (Prod (FactTree S) S) S)),
              h1.2 = h2.2 -> (lastWithHead h1 tl).2 = (lastWithHead h2 tl).2 := by
            intro h1 h2 tl heq
            cases tl with | nil => exact heq | cons _ _ => rfl
          exact (hstep (r0.1, F.mul vLast r0.1.2) r0 (a :: as) hr0_snd.symm)
      have hlast_j : Jequiv F (itemsProd F (rs.map Prod.fst) (F.mul vLast r0.1.2)) x := by
        rw [hlast_r]
        have hlast_in : MemL (lastWithHead r0 rs) (r0 :: rs) := lastWithHead_mem r0 rs
        cases List.mem_cons.mp hlast_in with
        | inl heq => rw [heq]; exact (hvals_r r0.2 List.mem_cons_self).2.1
        | inr hm => exact (hvals_r _
            (List.mem_cons_of_mem r0.2 (List.mem_map.mpr (Exists.intro _ (And.intro hm rfl))))).2.1
      have hcnt_r : activeCount F ((F.mul vLast r0.1.2) ::
          (tagPref F (F.mul vLast r0.1.2) (rs.map Prod.fst)).map Prod.snd) <= c - 1 := by
        apply hcnt_sub
        intro v hv
        rw [<- hrs_tag, <- hr0_snd] at hv
        have hv' := hvals_r v hv
        have hmem_e : exists e, MemL e (r0 :: rs) /\ e.2 = v := by
          cases List.mem_cons.mp hv with
          | inl heq => exact Exists.intro r0 (And.intro List.mem_cons_self heq.symm)
          | inr hm =>
            cases List.mem_map.mp hm with | intro e he =>
            exact Exists.intro e (And.intro (List.mem_cons_of_mem r0 he.1) he.2)
        cases hmem_e with | intro e he =>
        have herest := hmem_ch_in_rest e (by rw [hch1]; exact List.mem_append.mpr (Or.inl he.1))
        exact And.intro (List.mem_map.mpr (Exists.intro e (And.intro herest he.2))) hv'.2.2
      have hri := hrec r0 rs hr_len hr_items hy_r.2.1 hlast_j hemax_r hcnt_r
      have hval_chunk : F.mul vLast (F.mul (itemsProd F (rs.map Prod.fst) r0.1.2) ch.2.1.2) = vLast := by
        have hstep1 : F.mul vLast (F.mul (itemsProd F (rs.map Prod.fst) r0.1.2) ch.2.1.2) =
            itemsProd F ((r0.1 :: rs.map Prod.fst) ++ [ch.2.1]) vLast := by
          rw [itemsProd_append_list]
          change F.mul vLast (F.mul (itemsProd F (rs.map Prod.fst) r0.1.2) ch.2.1.2) =
            F.mul (itemsProd F (rs.map Prod.fst) (F.mul vLast r0.1.2)) ch.2.1.2
          rw [<- F.mul_assoc, <- itemsProd_cons_fold]
        rw [hstep1]
        have hc_eq : (r0.1 :: rs.map Prod.fst) ++ [ch.2.1] = ch.1.map Prod.fst ++ [ch.2.1] := by
          rw [hch1]; rfl
        rw [hc_eq]
        exact hprod_chunk_eq
      have hj_chunk : Jequiv F (F.mul (itemsProd F (rs.map Prod.fst) r0.1.2) ch.2.1.2) vLast := by
        refine And.intro ?_ (Exists.intro (some vLast) (Exists.intro none hval_chunk))
        have hr0_j := (hr_items r0.1 List.mem_cons_self).2.2
        have hprod_j := jle_prodNE_mem F r0.1.2 ((rs.map Prod.fst ++ [ch.2.1]).map Prod.snd) r0.1.2 (Or.inl rfl)
        have heq_p : F.mul (itemsProd F (rs.map Prod.fst) r0.1.2) ch.2.1.2 =
            prodNE F r0.1.2 ((rs.map Prod.fst ++ [ch.2.1]).map Prod.snd) := by
          simp only [itemsProd, List.map_append, List.map_cons, List.map_nil]
          exact (prodNE_append F r0.1.2 ((rs.map Prod.fst).map Prod.snd) ch.2.1.2 []).symm
        rw [heq_p]
        exact jle_trans F (jle_trans F hprod_j hr0_j.1) hvLast_j.2
      refine And.intro (ValidTree.bin hri.1 hhit_item.1)
        (And.intro ?_ (And.intro ?_ (And.intro (And.intro hj_chunk hval_chunk) (And.intro hval_chunk ?_))))
      . simp only [treeHeight]
        have hm1 : treeHeight (recInt r0.1 (rs.map Prod.fst)) <= hBound h0 eMax (c - 1) := hri.2.1
        have hm2 : treeHeight ch.2.1.1 <= hBound h0 eMax (c - 1) := Nat.le_trans hhit_item.2.1 h1_le_hBound
        exact Nat.succ_le_succ (Nat.max_le.mpr (And.intro hm1 hm2))
      . simp only [treeYield, hri.2.2, List.map_cons, itemsYield_append, itemsYield, List.append_nil]
      . intro acc
        change itemsProd F ((r0.1 :: rs.map Prod.fst) ++ [ch.2.1]) acc =
          F.mul acc (F.mul (itemsProd F (rs.map Prod.fst) r0.1.2) ch.2.1.2)
        rw [itemsProd_append_list]
        change F.mul (itemsProd F (rs.map Prod.fst) (F.mul acc r0.1.2)) ch.2.1.2 = _
        rw [itemsProd_cons_fold, F.mul_assoc]
  dsimp only [buildJRunChunks]
  cases hch_list : chunks with
  | nil =>
    have hl := hch_sp.2.1 (by rw [hrest_ne]; intro hc; cases hc)
    change 1 <= chunks.length at hl
    rw [hch_list] at hl; simp at hl
  | cons ch0 chs =>
    have hc0_mem : MemL ch0 chunks := by rw [hch_list]; exact List.mem_cons_self
    have hc0_sp := hpair_spec ch0 hc0_mem
    have hemax_ge1 : 1 <= eMax := by
      have h1 := eList_pos_of_mem F hc0_sp.2.2.2.1
      have h2 : (eList F vLast).length <= maxEInR F yEff := eList_length_le_maxEInR F hvLast_req
      omega
    have hlz := combineLZAux_spec F vLast (hBound h0 eMax (c - 1) + 1) (mkPair ch0) (chs.map mkPair)
      (fun pr hpr => by
        cases List.mem_cons.mp hpr with
        | inl heq => rw [heq]; exact And.intro hc0_sp.1 (And.intro hc0_sp.2.1 hc0_sp.2.2.2.1)
        | inr hm =>
          cases List.mem_map.mp hm with | intro ch hch =>
          have hsp := hpair_spec ch (by rw [hch_list]; exact List.mem_cons_of_mem ch0 hch.1)
          rw [<- hch.2]
          exact And.intro hsp.1 (And.intro hsp.2.1 hsp.2.2.2.1))
    have hflat_raw : rest = (ch0 :: chs).flatMap (fun ch => ch.1 ++ [ch.2]) := by
      have h1 := hch_sp.1
      change chunks.flatMap (fun c => c.1 ++ [c.2]) = [] ++ rest at h1
      rw [hch_list, List.nil_append] at h1
      exact h1.symm
    have hflat_items : rest.map Prod.fst =
        (ch0 :: chs).flatMap (fun ch => ch.1.map Prod.fst ++ [ch.2.1]) := by
      rw [hflat_raw, List.map_flatMap]
      simp [List.map_append]
    have hprod_rest_eq : itemsProd F (chs.map mkPair) (mkPair ch0).2 =
        itemsProd F (r_tl.map Prod.fst) r_hd.1.2 := by
      have hleft_val : forall (ds : List (Prod (List (Prod (Prod (FactTree S) S) S))
          (Prod (Prod (FactTree S) S) S))) (acc : S),
          (forall d, MemL d ds -> MemL d chunks) ->
          itemsProd F (ds.map mkPair) acc =
            itemsProd F (ds.flatMap (fun u => u.1.map Prod.fst ++ [u.2.1])) acc := by
        intro ds
        induction ds with
        | nil => intro acc _; rfl
        | cons d ds ih =>
          intro acc hds
          have hd_sp := hpair_spec d (hds d List.mem_cons_self)
          simp only [List.map_cons, List.flatMap_cons]
          change itemsProd F (ds.map mkPair) (F.mul acc (mkPair d).2) =
            itemsProd F ((d.1.map Prod.fst ++ [d.2.1]) ++
              ds.flatMap (fun u => u.1.map Prod.fst ++ [u.2.1])) acc
          rw [itemsProd_append_list, hd_sp.2.2.2.2.2 acc]
          exact ih (F.mul acc (mkPair d).2) (fun u hu => hds u (List.mem_cons_of_mem d hu))
      have hch0_items_ne : exists a0 as0, (ch0.1.map Prod.fst ++ [ch0.2.1]) = a0 :: as0 /\
          itemsProd F as0 a0.2 = (mkPair ch0).2 := by
        cases hc01 : ch0.1 with
        | nil =>
          refine Exists.intro ch0.2.1 (Exists.intro [] (And.intro (by simp) ?_))
          simp [mkPair, hc01, itemsProd, prodNE]
        | cons q0 qs0 =>
          refine Exists.intro q0.1 (Exists.intro (qs0.map Prod.fst ++ [ch0.2.1])
            (And.intro (by simp) ?_))
          rw [itemsProd_append_list]
          simp [mkPair, hc01, itemsProd, prodNE]
      cases hch0_items_ne with | intro a0 ha0 => cases ha0 with | intro as0 has0 =>
      have hcons_eq : a0 :: (as0 ++ chs.flatMap (fun u => u.1.map Prod.fst ++ [u.2.1])) =
          r_hd.1 :: r_tl.map Prod.fst := by
        have h1 : (ch0 :: chs).flatMap (fun u => u.1.map Prod.fst ++ [u.2.1]) =
            a0 :: (as0 ++ chs.flatMap (fun u => u.1.map Prod.fst ++ [u.2.1])) := by
          simp only [List.flatMap_cons, has0.1, List.cons_append]
        rw [<- h1, <- hflat_items, hrest_ne]; rfl
      have ha0_eq : a0 = r_hd.1 := (List.cons.inj hcons_eq).1
      have htl_eq : as0 ++ chs.flatMap (fun u => u.1.map Prod.fst ++ [u.2.1]) = r_tl.map Prod.fst :=
        (List.cons.inj hcons_eq).2
      rw [hleft_val chs (mkPair ch0).2
        (fun d hd => by rw [hch_list]; exact List.mem_cons_of_mem ch0 hd)]
      rw [<- has0.2, <- itemsProd_append_list, htl_eq, ha0_eq]
    have hyield_rest_eq : itemsYield ((ch0 :: chs).map mkPair) = itemsYield (rest.map Prod.fst) := by
      have hy_go : forall ds : List (Prod (List (Prod (Prod (FactTree S) S) S))
          (Prod (Prod (FactTree S) S) S)),
          (forall d, MemL d ds -> MemL d chunks) ->
          itemsYield (ds.map mkPair) =
            itemsYield (ds.flatMap (fun u => u.1.map Prod.fst ++ [u.2.1])) := by
        intro ds
        induction ds with
        | nil => intro _; rfl
        | cons d ds ih =>
          intro hds
          have hd_sp := hpair_spec d (hds d List.mem_cons_self)
          change treeYield (mkPair d).1 ++ itemsYield (ds.map mkPair) =
            itemsYield ((d.1.map Prod.fst ++ [d.2.1]) ++
              ds.flatMap (fun u => u.1.map Prod.fst ++ [u.2.1]))
          rw [itemsYield_append, hd_sp.2.2.1, ih (fun u hu => hds u (List.mem_cons_of_mem d hu))]
      rw [hy_go (ch0 :: chs) (fun d hd => by rw [hch_list] at *; exact hd)]
      exact congrArg itemsYield hflat_items.symm
    have hres_valid : ValidTree F (buildJRunChunks F vLast recInt tFirst rest)
        (F.mul tFirstVal (itemsProd F (r_tl.map Prod.fst) r_hd.1.2)) := by
      dsimp only [buildJRunChunks]
      change ValidTree F (match (chunks.map mkPair) with
        | [] => tFirst
        | c0 :: cs => .bin tFirst (combineLZAux F c0 cs)) _
      rw [hch_list]
      simp only [List.map_cons]
      rw [<- hprod_rest_eq]
      exact ValidTree.bin htFirst.1 hlz.1
    have hres_height : treeHeight (buildJRunChunks F vLast recInt tFirst rest) <= hBound h0 eMax c := by
      dsimp only [buildJRunChunks]
      change treeHeight (match (chunks.map mkPair) with
        | [] => tFirst
        | c0 :: cs => .bin tFirst (combineLZAux F c0 cs)) <= _
      rw [hch_list]
      simp only [List.map_cons, treeHeight]
      have hcomb_h : treeHeight (combineLZAux F (mkPair ch0) (chs.map mkPair)) <=
          hBound h0 eMax (c - 1) + 2 * eMax := by
        have hlz_h := hlz.2.1
        have he_le : (eList F vLast).length <= eMax := by
          rw [heMax]; exact eList_length_le_maxEInR F hvLast_req
        omega
      have hfirst_h : treeHeight tFirst <= hBound h0 eMax (c - 1) + 2 * eMax := by
        have htf := htFirst.2.1; omega
      have hmax_le := Nat.max_le.mpr (And.intro hfirst_h hcomb_h)
      have hstep_b := hBound_step h0 eMax c hc_ge2
      have hnot0 : Not (eMax = 0) := Nat.ne_of_gt hemax_ge1
      simp only [hnot0, ite_false] at hstep_b
      exact Nat.le_trans (Nat.succ_le_succ hmax_le) (Nat.le_of_eq hstep_b)
    have hres_yield : treeYield (buildJRunChunks F vLast recInt tFirst rest) =
        itemsYield tFirstItems ++ itemsYield (rest.map Prod.fst) := by
      dsimp only [buildJRunChunks]
      change treeYield (match (chunks.map mkPair) with
        | [] => tFirst
        | c0 :: cs => .bin tFirst (combineLZAux F c0 cs)) = _
      rw [hch_list]
      simp only [List.map_cons, treeYield]
      rw [htFirst.2.2, hlz.2.2, <- List.map_cons, hyield_rest_eq]
    exact And.intro hres_valid (And.intro hres_height hres_yield)

private theorem val_split_headU {S : Type} (F : FinSemigroup S)
    (headU : Option (Prod (FactTree S) S)) (p0 p1 : Prod (FactTree S) S)
    (ps' : List (Prod (FactTree S) S)) :
    headU.elim (itemsProd F (p1 :: ps') p0.2) (fun hu => F.mul hu.2 (itemsProd F (p1 :: ps') p0.2)) =
    F.mul (headU.elim p0.2 (fun hu => F.mul hu.2 p0.2))
      (itemsProd F ps' p1.2) := by
  cases headU with
  | none =>
    change itemsProd F ps' (F.mul p0.2 p1.2) = _
    exact itemsProd_cons_fold F p0.2 p1.2 ps'
  | some hu =>
    change F.mul hu.2 (itemsProd F ps' (F.mul p0.2 p1.2)) = _
    dsimp only [Option.elim]
    rw [itemsProd_cons_fold, F.mul_assoc]

private theorem val_split_headU_two {S : Type} (F : FinSemigroup S)
    (headU : Option (Prod (FactTree S) S)) (p0 : Prod (FactTree S) S)
    (xs : List (Prod (FactTree S) S)) (last : Prod (FactTree S) S) :
    headU.elim (itemsProd F (xs ++ [last]) p0.2)
      (fun hu => F.mul hu.2 (itemsProd F (xs ++ [last]) p0.2)) =
    F.mul (headU.elim (itemsProd F xs p0.2)
      (fun hu => F.mul hu.2 (itemsProd F xs p0.2))) last.2 := by
  have ha := itemsProd_append F xs p0.2 last []
  change itemsProd F (xs ++ [last]) p0.2 = F.mul (itemsProd F xs p0.2) last.2 at ha
  cases headU with
  | none => exact ha
  | some hu => dsimp only [Option.elim]; rw [ha, F.mul_assoc]

private theorem mk_t0_spec {S : Type} (F : FinSemigroup S) (h0 : Nat) (y : S)
    (headU : Option (Prod (FactTree S) S)) (p0 : Prod (FactTree S) S)
    (hp0 : ValidTree F p0.1 p0.2 /\ treeHeight p0.1 <= h0) :
    headU.elim True (fun hu => ValidTree F hu.1 hu.2 /\ treeHeight hu.1 <= h0 - 1 /\ 3 <= h0 /\ y = p0.2) ->
    let t0 := headU.elim p0.1 (fun hu => .bin hu.1 p0.1)
    ValidTree F t0 (headU.elim p0.2 (fun hu => F.mul hu.2 p0.2)) /\
    treeHeight t0 <= h0 + 1 /\
    treeYield t0 = headU.elim [] (fun hu => treeYield hu.1) ++ treeYield p0.1 := by
  intro hHead
  cases headU with
  | none => exact And.intro hp0.1 (And.intro (Nat.le_trans hp0.2 (Nat.le_succ h0)) rfl)
  | some hu =>
    refine And.intro (ValidTree.bin hHead.1 hp0.1) (And.intro ?_ rfl)
    simp only [Option.elim, treeHeight]
    have h1 : treeHeight hu.1 <= h0 := Nat.le_trans hHead.2.1 (Nat.sub_le h0 1)
    exact Nat.succ_le_succ (Nat.max_le.mpr (And.intro h1 hp0.2))

private theorem t0_items_yield {S : Type} (headU : Option (Prod (FactTree S) S))
    (p0 : Prod (FactTree S) S) :
    (headU.elim [] (fun hu => treeYield hu.1) ++ treeYield p0.1) =
    itemsYield (headU.elim [p0] (fun hu => [hu, p0])) := by
  cases headU <;> simp [itemsYield]

private theorem yield_split_headU {S : Type} (headU : Option (Prod (FactTree S) S))
    (p0 : Prod (FactTree S) S) (ps : List (Prod (FactTree S) S)) :
    (headU.elim [] (fun hu => treeYield hu.1) ++ treeYield p0.1) ++
      itemsYield ps =
    headU.elim [] (fun hu => treeYield hu.1) ++ itemsYield (p0 :: ps) := by
  simp only [itemsYield, List.append_assoc]

/-- Specification of `buildJ`: valid tree, sharp height `hBound h0 eMax c`, exact yield. -/
theorem buildJ_spec {S : Type} (F : FinSemigroup S) (x : S) (h0 eMax : Nat) :
    forall (n : Nat) (headU : Option (Prod (FactTree S) S)) (y : S) (p0 : Prod (FactTree S) S)
      (ps : List (Prod (FactTree S) S)),
      ps.length <= n ->
      (forall q, MemL q (p0 :: ps) -> ValidTree F q.1 q.2 /\ treeHeight q.1 <= h0 /\ Jequiv F q.2 x) ->
      headU.elim True (fun hu => ValidTree F hu.1 hu.2 /\ treeHeight hu.1 <= h0 - 1 /\ 3 <= h0 /\ y = p0.2) ->
      (let yEff := headU.elim y (fun hu => F.mul hu.2 y)
       Jequiv F yEff x /\ Jequiv F (itemsProd F ps yEff) x /\ eMax = maxEInR F yEff) ->
      let yEff := headU.elim y (fun hu => F.mul hu.2 y)
      let t := buildJ F headU y p0 ps
      let val := headU.elim (itemsProd F ps p0.2) (fun hu => F.mul hu.2 (itemsProd F ps p0.2))
      let c := activeCount F (yEff :: (tagPref F yEff ps).map Prod.snd)
      ValidTree F t val /\
      treeHeight t <= hBound h0 eMax c /\
      treeYield t = headU.elim [] (fun hu => treeYield hu.1) ++ itemsYield (p0 :: ps) := by
  intro n
  induction n with
  | zero =>
    intro headU y p0 ps hlen hItems hHead hRel
    cases ps with
    | cons _ _ => simp at hlen
    | nil =>
      dsimp only
      let yEff := headU.elim y (fun hu => F.mul hu.2 y)
      have hp0 := hItems p0 List.mem_cons_self
      have hc1 : 1 <= activeCount F (yEff :: (tagPref F yEff []).map Prod.snd) := activeCount_pos F yEff _
      have hb1 := h0_add_one_le_hBound h0 eMax (activeCount F (yEff :: (tagPref F yEff []).map Prod.snd)) hc1
      cases headU with
      | none =>
        change ValidTree F (buildJ F none y p0 []) p0.2 /\ _
        rw [buildJ.eq_def]
        refine And.intro hp0.1 (And.intro (Nat.le_trans hp0.2.1 (Nat.le_trans (Nat.le_succ h0) hb1)) ?_)
        simp [itemsYield]
      | some hu =>
        change ValidTree F (buildJ F (some hu) y p0 []) (F.mul hu.2 p0.2) /\ _
        rw [buildJ.eq_def]
        refine And.intro (ValidTree.bin hHead.1 hp0.1) (And.intro ?_ ?_)
        . simp only [Option.elim, treeHeight]
          have h1 : treeHeight hu.1 <= h0 := Nat.le_trans hHead.2.1 (Nat.sub_le h0 1)
          have hmax : Nat.max (treeHeight hu.1) (treeHeight p0.1) + 1 <= h0 + 1 :=
            Nat.succ_le_succ (Nat.max_le.mpr (And.intro h1 hp0.2.1))
          exact Nat.le_trans hmax (h0_add_one_le_hBound h0 eMax _ (activeCount_pos F _ _))
        . simp [treeYield, itemsYield]
  | succ n ih =>
    intro headU y p0 ps hlen hItems hHead hRel
    let yEff := headU.elim y (fun hu => F.mul hu.2 y)
    let t0 := headU.elim p0.1 (fun hu => .bin hu.1 p0.1)
    have hp0 := hItems p0 List.mem_cons_self
    have hc1 : 1 <= activeCount F (yEff :: (tagPref F yEff ps).map Prod.snd) := activeCount_pos F yEff _
    have hb1 := h0_add_one_le_hBound h0 eMax (activeCount F (yEff :: (tagPref F yEff ps).map Prod.snd)) hc1
    have ht0_spec := mk_t0_spec F h0 y headU p0 (And.intro hp0.1 hp0.2.1) hHead
    cases ps with
    | nil =>
      dsimp only
      cases headU with
      | none =>
        change ValidTree F (buildJ F none y p0 []) p0.2 /\ _
        rw [buildJ.eq_def]
        refine And.intro ht0_spec.1 (And.intro (Nat.le_trans ht0_spec.2.1 hb1) ?_)
        rw [ht0_spec.2.2]; simp [itemsYield]
      | some hu =>
        change ValidTree F (buildJ F (some hu) y p0 []) (F.mul hu.2 p0.2) /\ _
        rw [buildJ.eq_def]
        refine And.intro ht0_spec.1 (And.intro (Nat.le_trans ht0_spec.2.1
          (h0_add_one_le_hBound h0 eMax _ (activeCount_pos F _ _))) ?_)
        rw [ht0_spec.2.2]; simp [itemsYield]
    | cons p1 ps' =>
      dsimp only
      let tList := tagPref F yEff (p1 :: ps')
      let c := activeCount F (yEff :: tList.map Prod.snd)
      have hvals_req : forall v, MemL v (yEff :: tList.map Prod.snd) -> Requiv F v yEff /\ Jequiv F v x :=
        tagPref_mem_requiv F x yEff (p1 :: ps') hRel.1 hRel.2.1
      rw [buildJ.eq_def]
      dsimp only
      by_cases hc_le1 : c <= 1
      . rw [ite_of_pos (activeCount F (yEff :: (tagPref F yEff (p1 :: ps')).map Prod.snd) <= 1) _ _ hc_le1]
        have hall_eq := activeCount_eq_one_all_eq F yEff (tList.map Prod.snd) hc_le1
        have hinE_ps : forall q, MemL q (p1 :: ps') -> InE F yEff q.2 := by
          have goE : forall sd (qs : List (Prod (FactTree S) S)),
              (forall v, MemL v ((tagPref F sd qs).map Prod.snd) -> v = yEff) ->
              (forall q, MemL q qs -> Jequiv F q.2 x) ->
              sd = yEff ->
              forall q, MemL q qs -> InE F yEff q.2 := by
            intro sd qs hvs hqsJ hsd q hq
            induction qs generalizing sd with
            | nil => cases hq
            | cons r rs ihr =>
              simp only [tagPref, List.map_cons] at hvs
              have hr_eq : F.mul sd r.2 = yEff := hvs _ List.mem_cons_self
              rw [hsd] at hr_eq
              cases List.mem_cons.mp hq with
              | inl heq =>
                rw [heq]
                have hrj := hqsJ r List.mem_cons_self
                exact And.intro (jequiv_trans F hrj (jequiv_symm F hRel.1)) hr_eq
              | inr hrs =>
                exact ihr (F.mul sd r.2) (fun v hv => hvs v (List.mem_cons_of_mem _ hv))
                  (fun q' hm => hqsJ q' (List.mem_cons_of_mem r hm))
                  (by rw [hsd]; exact hr_eq) hrs
          exact goE yEff (p1 :: ps') hall_eq (fun q hq => (hItems q (List.mem_cons_of_mem p0 hq)).2.2) rfl
        have hp1_inE : InE F yEff p1.2 := hinE_ps p1 List.mem_cons_self
        have he_ge1 : 1 <= eMax := by
          rw [hRel.2.2]
          have h1 := eList_pos_of_mem F hp1_inE
          exact Nat.le_trans h1 (eList_length_le_maxEInR F (And.intro (rle_refl F yEff) (rle_refl F yEff)))
        have hlz := combineLZAux_spec F yEff h0 p1 ps' (fun q hq =>
          have hqi := hItems q (List.mem_cons_of_mem p0 hq)
          And.intro hqi.1 (And.intro hqi.2.1 (hinE_ps q hq)))
        have hc_eq1 : c = 1 := Nat.le_antisymm hc_le1 hc1
        have h_bnd : hBound h0 eMax c = h0 + 2 * eMax := by rw [hc_eq1]; exact hBound_one_of_pos h0 eMax he_ge1
        have hval_eq := val_split_headU F headU p0 p1 ps'
        refine And.intro ?_ (And.intro ?_ ?_)
        . change ValidTree F (.bin t0 (combineLZAux F p1 ps')) _
          rw [hval_eq]
          exact ValidTree.bin ht0_spec.1 hlz.1
        . dsimp only [c] at h_bnd
          rw [h_bnd]
          simp only [treeHeight]
          have he_le : (eList F yEff).length <= eMax := by
            rw [hRel.2.2]; exact eList_length_le_maxEInR F (And.intro (rle_refl F yEff) (rle_refl F yEff))
          have h1 : treeHeight t0 <= h0 + 2 * eMax - 1 :=
            Nat.le_trans ht0_spec.2.1 (by have hge := he_ge1; omega)
          have h2 : treeHeight (combineLZAux F p1 ps') <= h0 + 2 * eMax - 1 := by
            have hh := hlz.2.1; omega
          have hm := Nat.max_le.mpr (And.intro h1 h2)
          have hst : (h0 + 2 * eMax - 1) + 1 = h0 + 2 * eMax := by
            clear h1 h2 hm; have hge := he_ge1; omega
          exact Nat.le_trans (Nat.succ_le_succ hm) (Nat.le_of_eq hst)
        . simp only [treeYield, ht0_spec.2.2, hlz.2.2]
          exact yield_split_headU headU p0 (p1 :: ps')
      . rw [ite_of_neg (activeCount F (yEff :: (tagPref F yEff (p1 :: ps')).map Prod.snd) <= 1) _ _ hc_le1]
        have hc_ge2 : 2 <= c := by omega
        let vLast := (lastWithHead (p0, yEff) tList).2
        have hvLast_eq : vLast = itemsProd F (p1 :: ps') yEff := tagPref_last_snd F yEff p0 (p1 :: ps')
        have hvLast_mem : MemL vLast (yEff :: tList.map Prod.snd) := by
          refine List.mem_cons_of_mem yEff ?_
          have hlt_ne : exists a as, tList = a :: as := by
            cases ht : tList with
            | nil => simp [tList, tagPref] at ht
            | cons a as => exact Exists.intro a (Exists.intro as rfl)
          cases hlt_ne with | intro a ha => cases ha with | intro as has =>
          have hlin : MemL (lastWithHead a as) (a :: as) := by
            clear hvLast_eq has
            induction as generalizing a with
            | nil => exact List.mem_cons_self
            | cons b bs ihb => exact List.mem_cons_of_mem a (ihb b)
          have hlast_eq : lastWithHead (p0, yEff) tList = lastWithHead a as := by
            rw [has]; rfl
          apply List.mem_map.mpr
          exact Exists.intro (lastWithHead a as) (And.intro (by rw [has]; exact hlin) (by rw [<- hlast_eq]))
        have hvLast_sp := hvals_req vLast hvLast_mem
        let recInt (r0 : Prod (FactTree S) S) (rItems : List (Prod (FactTree S) S)) : FactTree S :=
          if _h : rItems.length < ps'.length + 1 then
            buildJ F none (F.mul vLast r0.2) r0 rItems
          else r0.1
        have hrec_int : forall (rest_bound : List (Prod (Prod (FactTree S) S) S)),
            rest_bound.length <= (p1 :: ps').length ->
            forall r0 : Prod (Prod (FactTree S) S) S, forall rs : List (Prod (Prod (FactTree S) S) S),
            (r0 :: rs).length <= rest_bound.length ->
            (forall q, MemL q (r0.1 :: rs.map Prod.fst) ->
              ValidTree F q.1 q.2 /\ treeHeight q.1 <= h0 /\ Jequiv F q.2 x) ->
            Jequiv F (F.mul vLast r0.1.2) x ->
            Jequiv F (itemsProd F (rs.map Prod.fst) (F.mul vLast r0.1.2)) x ->
            eMax = maxEInR F (F.mul vLast r0.1.2) ->
            activeCount F ((F.mul vLast r0.1.2) ::
              (tagPref F (F.mul vLast r0.1.2) (rs.map Prod.fst)).map Prod.snd) <= c - 1 ->
            let t := recInt r0.1 (rs.map Prod.fst)
            ValidTree F t (itemsProd F (rs.map Prod.fst) r0.1.2) /\
            treeHeight t <= hBound h0 eMax (c - 1) /\
            treeYield t = itemsYield (r0.1 :: rs.map Prod.fst) := by
          intro rest_bound hrb r0 rs hr0len hqr hyr hprodr hemaxr hcntr
          have hlt_r : (rs.map Prod.fst).length < ps'.length + 1 := by
            rw [List.length_map]; simp only [List.length_cons] at hrb hr0len; omega
          have hle_n : (rs.map Prod.fst).length <= n := by
            have hrb' := hrb
            have hr0' := hr0len
            simp only [List.length_cons] at hlen hrb' hr0'
            rw [List.length_map]
            omega
          dsimp only [recInt]
          simp only [hlt_r, dite_true]
          have hsub := ih none (F.mul vLast r0.1.2) r0.1 (rs.map Prod.fst) hle_n hqr trivial
            (And.intro hyr (And.intro hprodr hemaxr))
          refine And.intro hsub.1 (And.intro ?_ hsub.2.2)
          exact Nat.le_trans hsub.2.1 (hBound_mono h0 eMax _ (c - 1) hcntr)
        have hcnt_sub_tlist : forall m_vals : List S,
            (forall v, MemL v m_vals -> MemL v (tList.map Prod.snd) /\ Not (v = vLast)) ->
            activeCount F m_vals <= c - 1 := by
          intro m_vals hm
          have hlt := activeCount_lt_of_missing F m_vals (yEff :: tList.map Prod.snd) vLast
            (fun v hv => List.mem_cons_of_mem yEff (hm v hv).1) hvLast_mem
            (fun hmv => (hm vLast hmv).2 rfl)
          change activeCount F m_vals + 1 <= c at hlt
          omega
        letI := F.decEq
        by_cases hy_eq : yEff = vLast
        . rw [ite_of_pos (yEff = vLast) _ _ hy_eq]
          have hrc := buildJRunChunks_spec F x h0 eMax c yEff vLast t0
            (headU.elim p0.2 (fun hu => F.mul hu.2 p0.2))
            (headU.elim [p0] (fun hu => [hu, p0])) tList
            (p1, F.mul yEff p1.2) (tagPref F (F.mul yEff p1.2) ps') rfl
            recInt (hrec_int tList (by rw [tagPref_length]; exact Nat.le_refl _))
            (And.intro ht0_spec.1 (And.intro
              (Nat.le_trans ht0_spec.2.1
                (Nat.le_trans (h0_add_one_le_hBound h0 eMax (c - 1) (by omega)) (Nat.le_succ _)))
              (ht0_spec.2.2.trans (t0_items_yield headU p0))))
            (by rw [<- hy_eq, tagPref_map_fst])
            (by rfl)
            (by
              rw [tagPref_map_fst]
              intro q hq; exact hItems q (List.mem_cons_of_mem p0 hq))
            (fun v hv => hvals_req v (List.mem_cons_of_mem yEff hv))
            hRel.2.2 hvLast_sp.1 hvLast_sp.2 hc_ge2 hcnt_sub_tlist
          refine And.intro ?_ (And.intro hrc.2.1 ?_)
          . have hval_eq := val_split_headU F headU p0 p1 ps'
            have h1' := hrc.1
            rw [tagPref_map_fst] at h1'
            dsimp only [vLast, recInt, t0, tList, yEff] at h1'
            rw [hval_eq]; exact h1'
          . have h2' := hrc.2.2
            rw [tagPref_map_fst, <- t0_items_yield] at h2'
            dsimp only [vLast, recInt, t0, tList, yEff] at h2'
            rw [h2']
            exact yield_split_headU headU p0 (p1 :: ps')
        . rw [ite_of_neg (yEff = vLast) _ _ hy_eq]
          have hsf := splitFirstHit_spec F.decEq vLast tList
          have htList_last_mem : MemL (lastWithHead (p1, F.mul yEff p1.2) (tagPref F (F.mul yEff p1.2) ps')) tList :=
            lastWithHead_mem _ _
          have htList_last_snd : (lastWithHead (p1, F.mul yEff p1.2) (tagPref F (F.mul yEff p1.2) ps')).2 = vLast := by
            rfl
          cases hsfc : splitFirstHit F.decEq vLast tList with
          | none =>
            rw [hsfc] at hsf
            exact False.elim (hsf _ htList_last_mem htList_last_snd)
          | some res =>
            cases res with | mk pre hp => cases hp with | mk hit post =>
            rw [hsfc] at hsf
            have htSplit := tagPref_split_eq F yEff (p1 :: ps') pre (hit :: post) hsf.1
            cases post with
            | nil =>
              dsimp only
              let sp := splitLastNE p1 ps'
              have hsp := splitLastNE_spec p1 ps'
              have hlen_pre_sp : (pre.map Prod.fst).length = sp.1.length := by
                have hl1 : (p1 :: ps').length = (pre.map Prod.fst).length + 1 := by
                  rw [htSplit.1, List.length_append, List.map_cons, List.length_cons, List.map_nil, List.length_nil]
                have hl2 : (p1 :: ps').length = sp.1.length + 1 := by
                  rw [hsp.1, List.length_append, List.length_singleton]
                omega
              have hsp_eq := List.append_inj (htSplit.1.symm.trans hsp.1) hlen_pre_sp
              have hpre_fst : sp.1 = pre.map Prod.fst := hsp_eq.1.symm
              have hlast_fst : sp.2 = hit.1 := (List.cons.inj hsp_eq.2).1.symm
              have hlen_sp : sp.1.length < ps'.length + 1 := by rw [hsp.2]; exact Nat.lt_succ_self _
              have hle_sp : sp.1.length <= n := by simp only [List.length_cons] at hlen; omega
              have hpre_tag : tagPref F yEff sp.1 = pre := by rw [hpre_fst]; exact htSplit.2.1.symm
              have hcnt_sp : activeCount F (yEff :: (tagPref F yEff sp.1).map Prod.snd) <= c - 1 := by
                have hlt := activeCount_lt_of_missing F (yEff :: (tagPref F yEff sp.1).map Prod.snd)
                  (yEff :: tList.map Prod.snd) vLast
                  (fun v hv => by
                    cases List.mem_cons.mp hv with
                    | inl heq => rw [heq]; exact List.mem_cons_self
                    | inr hm =>
                      rw [hpre_tag] at hm
                      cases List.mem_map.mp hm with | intro e he =>
                      refine List.mem_cons_of_mem yEff (List.mem_map.mpr (Exists.intro e (And.intro ?_ he.2)))
                      rw [hsf.1]; exact List.mem_append.mpr (Or.inl he.1))
                  hvLast_mem
                  (fun hmv => by
                    cases List.mem_cons.mp hmv with
                    | inl heq => exact hy_eq heq.symm
                    | inr hm =>
                      rw [hpre_tag] at hm
                      cases List.mem_map.mp hm with | intro e he =>
                      exact hsf.2.2 e he.1 he.2)
                change activeCount F _ + 1 <= c at hlt
                omega
              have hprod_sp_j : Jequiv F (itemsProd F sp.1 yEff) x := by
                cases hsp1 : sp.1 with
                | nil => simpa [itemsProd, prodNE] using hRel.1
                | cons s0 ss =>
                  cases hpr : pre with
                  | nil =>
                    have hl := congrArg List.length hpre_tag
                    rw [hsp1, tagPref_length, List.length_cons, hpr, List.length_nil] at hl
                    cases hl
                  | cons a as =>
                    have hlin : MemL (lastWithHead a as) (a :: as) := lastWithHead_mem a as
                    have hlt_m : MemL (lastWithHead a as).2 (tList.map Prod.snd) := by
                      refine List.mem_map.mpr (Exists.intro (lastWithHead a as) (And.intro ?_ rfl))
                      rw [hsf.1]; apply List.mem_append.mpr; apply Or.inl; rw [hpr]; exact hlin
                    have hl := tagPref_eq_last_snd F yEff sp.1 a as (by rw [hpre_tag, hpr])
                    rw [hsp1] at hl; rw [<- hl]
                    exact (hvals_req _ (List.mem_cons_of_mem yEff hlt_m)).2
              have hitems_sp : forall q, MemL q (p0 :: sp.1) ->
                  ValidTree F q.1 q.2 /\ treeHeight q.1 <= h0 /\ Jequiv F q.2 x := by
                intro q hq
                cases List.mem_cons.mp hq with
                | inl heq => rw [heq]; exact hp0
                | inr hm =>
                  apply hItems q (List.mem_cons_of_mem p0 ?_)
                  rw [hsp.1]; exact List.mem_append.mpr (Or.inl hm)
              have hih_sp := ih headU y p0 sp.1 hle_sp hitems_sp hHead
                (And.intro hRel.1 (And.intro hprod_sp_j hRel.2.2))
              have hlast_item : ValidTree F sp.2.1 sp.2.2 /\ treeHeight sp.2.1 <= h0 /\ Jequiv F sp.2.2 x :=
                hItems sp.2 (List.mem_cons_of_mem p0
                  (by rw [hsp.1]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)))
              dsimp only [sp] at hlen_sp
              simp only [hlen_sp, dite_true]
              refine And.intro ?_ (And.intro ?_ ?_)
              . have hval_eq := val_split_headU_two F headU p0 sp.1 sp.2
                rw [<- hsp.1] at hval_eq
                rw [hval_eq]
                exact ValidTree.bin hih_sp.1 hlast_item.1
              . simp only [treeHeight]
                have h1 : treeHeight (buildJ F headU y p0 (splitLastNE p1 ps').1) <= hBound h0 eMax (c - 1) :=
                  Nat.le_trans hih_sp.2.1 (hBound_mono h0 eMax _ (c - 1) hcnt_sp)
                have h2 : treeHeight (splitLastNE p1 ps').2.1 <= hBound h0 eMax (c - 1) := by
                  have hh := h0_add_one_le_hBound h0 eMax (c - 1) (by omega)
                  have hlt : treeHeight (splitLastNE p1 ps').2.1 <= h0 := hlast_item.2.1
                  omega
                have hm := Nat.max_le.mpr (And.intro h1 h2)
                have hstep : hBound h0 eMax (c - 1) + 1 <= hBound h0 eMax c := by
                  have hst := hBound_step h0 eMax c hc_ge2
                  by_cases he0 : eMax = 0
                  . simp only [he0, ite_true] at hst; rw [he0]; omega
                  . simp only [he0, ite_false] at hst; omega
                exact Nat.le_trans (Nat.succ_le_succ hm) hstep
              . have hy_ih := hih_sp.2.2
                dsimp only [sp] at hy_ih
                simp only [treeYield, hy_ih, List.append_assoc]
                have hsp1' : p1 :: ps' = (splitLastNE p1 ps').1 ++ [(splitLastNE p1 ps').2] := hsp.1
                have hy_sp : itemsYield (p0 :: (p1 :: ps')) =
                    itemsYield (p0 :: (splitLastNE p1 ps').1) ++ treeYield (splitLastNE p1 ps').2.1 := by
                  change treeYield p0.1 ++ itemsYield (p1 :: ps') = _
                  rw [hsp1', itemsYield_append]
                  simp only [itemsYield, List.append_nil, List.append_assoc]
                rw [hy_sp]
            | cons r_hd r_tl =>
              dsimp only
              let preItems := pre.map Prod.fst
              have hlen_pre : (pre.map Prod.fst).length < ps'.length + 1 := by
                have hl := congrArg List.length htSplit.1
                simp only [List.map_cons, List.length_cons, List.length_append, List.length_map] at hl
                rw [List.length_map]; omega
              have hle_pre : preItems.length <= n := by
                dsimp only [preItems]; rw [List.length_map]
                have hl := congrArg List.length htSplit.1
                simp only [List.map_cons, List.length_cons, List.length_append, List.length_map] at hl hlen
                omega
              have hpre_tag : tagPref F yEff preItems = pre := htSplit.2.1.symm
              have hcnt_pre : activeCount F (yEff :: (tagPref F yEff preItems).map Prod.snd) <= c - 1 := by
                have hlt := activeCount_lt_of_missing F (yEff :: (tagPref F yEff preItems).map Prod.snd)
                  (yEff :: tList.map Prod.snd) vLast
                  (fun v hv => by
                    cases List.mem_cons.mp hv with
                    | inl heq => rw [heq]; exact List.mem_cons_self
                    | inr hm =>
                      rw [hpre_tag] at hm
                      cases List.mem_map.mp hm with | intro e he =>
                      refine List.mem_cons_of_mem yEff (List.mem_map.mpr (Exists.intro e (And.intro ?_ he.2)))
                      rw [hsf.1]; exact List.mem_append.mpr (Or.inl he.1))
                  hvLast_mem
                  (fun hmv => by
                    cases List.mem_cons.mp hmv with
                    | inl heq => exact hy_eq heq.symm
                    | inr hm =>
                      rw [hpre_tag] at hm
                      cases List.mem_map.mp hm with | intro e he =>
                      exact hsf.2.2 e he.1 he.2)
                change activeCount F _ + 1 <= c at hlt; omega
              have hprod_pre_j : Jequiv F (itemsProd F preItems yEff) x := by
                cases hpr : pre with
                | nil => simpa [preItems, hpr, itemsProd, prodNE] using hRel.1
                | cons a as =>
                  have hlin : MemL (lastWithHead a as) (a :: as) := lastWithHead_mem a as
                  have hlt_m : MemL (lastWithHead a as).2 (tList.map Prod.snd) := by
                    refine List.mem_map.mpr (Exists.intro (lastWithHead a as) (And.intro ?_ rfl))
                    rw [hsf.1]; apply List.mem_append.mpr; apply Or.inl; rw [hpr]; exact hlin
                  have hl := tagPref_eq_last_snd F yEff preItems a as (by rw [hpre_tag, hpr])
                  rw [<- hl]
                  exact (hvals_req _ (List.mem_cons_of_mem yEff hlt_m)).2
              have hitems_pre : forall q, MemL q (p0 :: preItems) ->
                  ValidTree F q.1 q.2 /\ treeHeight q.1 <= h0 /\ Jequiv F q.2 x := by
                intro q hq
                cases List.mem_cons.mp hq with
                | inl heq => rw [heq]; exact hp0
                | inr hm =>
                  apply hItems q (List.mem_cons_of_mem p0 ?_)
                  rw [htSplit.1]; exact List.mem_append.mpr (Or.inl hm)
              have hih_pre := ih headU y p0 preItems hle_pre hitems_pre hHead
                (And.intro hRel.1 (And.intro hprod_pre_j hRel.2.2))
              have hhit_item : ValidTree F hit.1.1 hit.1.2 /\ treeHeight hit.1.1 <= h0 /\ Jequiv F hit.1.2 x := by
                apply hItems hit.1 (List.mem_cons_of_mem p0 ?_)
                rw [htSplit.1]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
              have htFirst_h : treeHeight (.bin (if _h : (pre.map Prod.fst).length < ps'.length + 1 then
                  buildJ F headU y p0 (pre.map Prod.fst) else t0) hit.1.1) <=
                  hBound h0 eMax (c - 1) + 1 := by
                simp only [hlen_pre, dite_true, treeHeight]
                have h1 : treeHeight (buildJ F headU y p0 preItems) <= hBound h0 eMax (c - 1) :=
                  Nat.le_trans hih_pre.2.1 (hBound_mono h0 eMax _ (c - 1) hcnt_pre)
                dsimp only [preItems] at h1
                have h2 : treeHeight hit.1.1 <= hBound h0 eMax (c - 1) := by
                  have hh := h0_add_one_le_hBound h0 eMax (c - 1) (by omega)
                  have hlt := hhit_item.2.1; omega
                exact Nat.succ_le_succ (Nat.max_le.mpr (And.intro h1 h2))
              have htFirst_val : ValidTree F (.bin (if _h : (pre.map Prod.fst).length < ps'.length + 1 then
                  buildJ F headU y p0 (pre.map Prod.fst) else t0) hit.1.1)
                  (F.mul (headU.elim (itemsProd F preItems p0.2)
                    (fun hu => F.mul hu.2 (itemsProd F preItems p0.2))) hit.1.2) := by
                simp only [hlen_pre, dite_true]
                exact ValidTree.bin hih_pre.1 hhit_item.1
              have htFirst_yield : treeYield (.bin (if _h : (pre.map Prod.fst).length < ps'.length + 1 then
                  buildJ F headU y p0 (pre.map Prod.fst) else t0) hit.1.1) =
                  itemsYield (headU.elim [] (fun hu => [hu]) ++ p0 :: preItems ++ [hit.1]) := by
                simp only [hlen_pre, dite_true, treeYield]
                rw [hih_pre.2.2]
                cases headU <;> simp [Option.elim, itemsYield, itemsYield_append, List.append_assoc]
              have hrest_tag_eq : r_hd :: r_tl = tagPref F vLast ((r_hd :: r_tl).map Prod.fst) := by
                have ht2 := htSplit.2.2
                simp only [List.map_cons, tagPref] at ht2
                have hhit_eq := (Prod.mk.inj (List.cons.inj ht2).1).2
                have hpost_eq := (List.cons.inj ht2).2
                have hhit_v : F.mul (itemsProd F preItems yEff) hit.1.2 = vLast := by
                  rw [<- hhit_eq]; exact hsf.2.1
                rw [hhit_v] at hpost_eq
                exact hpost_eq
              have hrest_last_eq : (lastWithHead r_hd r_tl).2 = vLast := by
                have hl := tagPref_last_snd F yEff p0 (p1 :: ps')
                rw [<- hvLast_eq] at hl
                have h1 : tagPref F yEff (p1 :: ps') = (pre ++ [hit]) ++ r_hd :: r_tl := by
                  change tList = _; rw [hsf.1, List.append_assoc]; rfl
                rw [h1] at hl
                have goL : forall (sd : Prod (Prod (FactTree S) S) S) (l : List (Prod (Prod (FactTree S) S) S)),
                    lastWithHead sd (l ++ r_hd :: r_tl) = lastWithHead r_hd r_tl := by
                  intro sd l; induction l generalizing sd with
                  | nil => rfl
                  | cons x xs ihl => exact ihl x
                rw [goL (p0, yEff) (pre ++ [hit])] at hl; exact hl
              have hrest_len_le : (r_hd :: r_tl).length <= (p1 :: ps').length := by
                have hl := congrArg List.length htSplit.1
                simp only [List.map_cons, List.length_map, List.length_append, List.length_cons] at hl
                simp only [List.length_cons]
                omega
              have hrc := buildJRunChunks_spec F x h0 eMax c yEff vLast
                (.bin (if _h : (pre.map Prod.fst).length < ps'.length + 1 then
                  buildJ F headU y p0 (pre.map Prod.fst) else t0) hit.1.1)
                (F.mul (headU.elim (itemsProd F preItems p0.2)
                  (fun hu => F.mul hu.2 (itemsProd F preItems p0.2))) hit.1.2)
                (headU.elim [] (fun hu => [hu]) ++ p0 :: preItems ++ [hit.1])
                (r_hd :: r_tl) r_hd r_tl rfl recInt (hrec_int (r_hd :: r_tl) hrest_len_le)
                (And.intro htFirst_val (And.intro htFirst_h htFirst_yield))
                hrest_tag_eq hrest_last_eq
                (fun q hq => hItems q (List.mem_cons_of_mem p0 (by
                  rw [htSplit.1]
                  exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem hit.1 hq)))))
                (fun v hv => hvals_req v (List.mem_cons_of_mem yEff (by
                  cases List.mem_map.mp hv with | intro e he =>
                  refine List.mem_map.mpr (Exists.intro e (And.intro ?_ he.2))
                  rw [hsf.1]; exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem hit he.1)))))
                hRel.2.2 hvLast_sp.1 hvLast_sp.2 hc_ge2
                (fun m_vals hm => hcnt_sub_tlist m_vals (fun v hv =>
                  have hm' := hm v hv
                  And.intro (by
                    cases List.mem_map.mp hm'.1 with | intro e he =>
                    refine List.mem_map.mpr (Exists.intro e (And.intro ?_ he.2))
                    rw [hsf.1]; exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem hit he.1))) hm'.2))
              refine And.intro ?_ (And.intro hrc.2.1 ?_)
              . have hval_eq : headU.elim (itemsProd F (p1 :: ps') p0.2)
                      (fun hu => F.mul hu.2 (itemsProd F (p1 :: ps') p0.2)) =
                    F.mul (F.mul (headU.elim (itemsProd F preItems p0.2)
                      (fun hu => F.mul hu.2 (itemsProd F preItems p0.2))) hit.1.2)
                      (itemsProd F (r_tl.map Prod.fst) r_hd.1.2) := by
                  have hps_s : p1 :: ps' = preItems ++ hit.1 :: r_hd.1 :: r_tl.map Prod.fst := by
                    simpa [preItems] using htSplit.1
                  have h1 : itemsProd F (p1 :: ps') p0.2 =
                      F.mul (F.mul (itemsProd F preItems p0.2) hit.1.2)
                        (itemsProd F (r_tl.map Prod.fst) r_hd.1.2) := by
                    have ha1 := prodNE_append F p0.2 (preItems.map Prod.snd) hit.1.2
                      ((r_hd.1 :: r_tl.map Prod.fst).map Prod.snd)
                    have ha2 : prodNE F hit.1.2 ((r_hd.1 :: r_tl.map Prod.fst).map Prod.snd) =
                        F.mul hit.1.2 (itemsProd F (r_tl.map Prod.fst) r_hd.1.2) := by
                      change prodNE F (F.mul hit.1.2 r_hd.1.2) ((r_tl.map Prod.fst).map Prod.snd) = _
                      exact prodNE_cons_fold F hit.1.2 r_hd.1.2 _
                    simp only [List.map_cons] at ha1 ha2
                    change prodNE F p0.2 ((p1 :: ps').map Prod.snd) = _
                    rw [hps_s]; simp only [List.map_append, List.map_cons]
                    rw [ha1, ha2, F.mul_assoc]; rfl
                  cases headU with
                  | none => exact h1
                  | some hu => dsimp only [Option.elim]; rw [h1]; simp only [F.mul_assoc]
                have h1' := hrc.1
                dsimp only [vLast, recInt, t0, tList, yEff] at h1'
                rw [hval_eq]; exact h1'
              . have h2' := hrc.2.2
                dsimp only [vLast, recInt, t0, tList, yEff] at h2'
                rw [h2']
                have hps_s : p1 :: ps' = preItems ++ hit.1 :: (r_hd :: r_tl).map Prod.fst := by
                  simpa [preItems] using htSplit.1
                rw [hps_s]
                cases headU <;> simp [Option.elim, itemsYield, itemsYield_append, List.append_assoc]

/-- Split nonempty `a :: as` at the shortest nonempty suffix whose `prodNE` is `J`-below `x`. -/
def splitMinSuffixJ {S : Type} (F : FinSemigroup S) (x a : S) :
    List S -> Option (Prod (List S) (Prod S (List S)))
  | [] =>
    letI := instDecidableJle F a x
    if Jle F a x then some ([], (a, [])) else none
  | b :: bs =>
    match splitMinSuffixJ F x b bs with
    | some (pref, suff) => some (a :: pref, suff)
    | none =>
      letI := instDecidableJle F (prodNE F a (b :: bs)) x
      if Jle F (prodNE F a (b :: bs)) x then some ([], (a, b :: bs)) else none

/-- Specification of `splitMinSuffixJ` (`none` iff strictly `J`-above `x`, `some` gives minimal suffix). -/
theorem splitMinSuffixJ_spec {S : Type} (F : FinSemigroup S) (x a : S) (as : List S) :
    match splitMinSuffixJ F x a as with
    | none => Not (Jle F (prodNE F a as) x)
    | some (pref, (b, bsu)) =>
      a :: as = pref ++ (b :: bsu) /\ Jle F (prodNE F b bsu) x /\
      match bsu with | [] => True | b1 :: bs1 => Not (Jle F (prodNE F b1 bs1) x) := by
  induction as generalizing a with
  | nil =>
    letI := instDecidableJle F a x
    simp only [splitMinSuffixJ]
    by_cases h : Jle F a x
    . rw [ite_of_pos (Jle F a x) _ _ h]
      exact And.intro rfl (And.intro h trivial)
    . rw [ite_of_neg (Jle F a x) _ _ h]
      exact h
  | cons b bs ih =>
    simp only [splitMinSuffixJ]
    have ihb := ih b
    cases hs : splitMinSuffixJ F x b bs with
    | some res =>
      cases res with | mk pref suff => cases suff with | mk hd tl =>
      rw [hs] at ihb
      refine And.intro (congrArg (List.cons a) ihb.1) ihb.2
    | none =>
      rw [hs] at ihb
      letI := instDecidableJle F (prodNE F a (b :: bs)) x
      by_cases h : Jle F (prodNE F a (b :: bs)) x
      . rw [ite_of_pos (Jle F (prodNE F a (b :: bs)) x) _ _ h]
        exact And.intro rfl (And.intro h ihb)
      . rw [ite_of_neg (Jle F (prodNE F a (b :: bs)) x) _ _ h]
        exact h

private def peelLastTree {S : Type} (recU : S -> List S -> FactTree S) (b : S) :
    List S -> FactTree S
  | [] => .leaf b
  | b1 :: bs1 => .bin (.leaf b) (recU b1 bs1)

/-- Right-to-left peeling into optional strict-upper head and `J(x)`-equivalent segments. -/
def peelRTL {S : Type} (F : FinSemigroup S) (x : S)
    (recU : S -> List S -> FactTree S) (a : S) (as : List S) :
    Prod (Option (Prod (FactTree S) S)) (List (Prod (FactTree S) S)) :=
  match splitMinSuffixJ F x a as with
  | none => (none, [(.leaf a, a)])
  | some (pref, (b, bsu)) =>
    let tLast := peelLastTree recU b bsu
    let itemLast := (tLast, prodNE F b bsu)
    match pref with
    | [] => (none, [itemLast])
    | phd :: ptl =>
      letI := instDecidableJle F (prodNE F phd ptl) x
      if Jle F (prodNE F phd ptl) x then
        if _h : ptl.length < as.length then
          let sub := peelRTL F x recU phd ptl
          (sub.1, sub.2 ++ [itemLast])
        else (none, [itemLast])
      else
        (some (recU phd ptl, prodNE F phd ptl), [itemLast])
termination_by as.length
decreasing_by
  simp_wf; assumption

private theorem peelRTL_spec {S : Type} (F : FinSemigroup S) (x : S)
    (recU : S -> List S -> FactTree S)
    (hrec : forall hd tl, Jle F x (prodNE F hd tl) -> Not (Jle F (prodNE F hd tl) x) ->
      ValidTree F (recU hd tl) (prodNE F hd tl) /\
      treeHeight (recU hd tl) <= 3 * (uStrictList F x).length - 1 /\
      treeYield (recU hd tl) = hd :: tl) :
    forall (n : Nat) (a : S) (as : List S),
      as.length <= n -> Jequiv F (prodNE F a as) x ->
      let res := peelRTL F x recU a as
      exists p0 : Prod (FactTree S) S, exists ps : List (Prod (FactTree S) S),
        res.2 = p0 :: ps /\
        (forall q, MemL q (p0 :: ps) ->
          ValidTree F q.1 q.2 /\ treeHeight q.1 <= 3 * (uStrictList F x).length /\ Jequiv F q.2 x) /\
        (res.1.elim (itemsProd F ps p0.2 = prodNE F a as)
          (fun hu => ValidTree F hu.1 hu.2 /\ treeHeight hu.1 <= 3 * (uStrictList F x).length - 1 /\
              3 <= 3 * (uStrictList F x).length /\ F.mul hu.2 (itemsProd F ps p0.2) = prodNE F a as)) /\
        res.1.elim [] (fun hu => treeYield hu.1) ++ itemsYield (p0 :: ps) = a :: as := by
  intro n
  induction n with
  | zero =>
    intro a as hlen hj
    cases as with
    | cons _ _ => simp at hlen
    | nil =>
      rw [peelRTL.eq_def]
      have hsf := splitMinSuffixJ_spec F x a []
      cases hs : splitMinSuffixJ F x a [] with
      | none => rw [hs] at hsf; exact False.elim (hsf hj.1)
      | some rs =>
        cases rs with | mk pref suff => cases suff with | mk b bsu =>
        rw [hs] at hsf
        cases pref with
        | cons _ _ =>
          have hl := congrArg List.length hsf.1
          simp only [List.length_append, List.length_cons] at hl
          omega
        | nil =>
          cases bsu with
          | cons _ _ =>
            have hl := congrArg List.length hsf.1
            simp only [List.nil_append, List.length_cons] at hl
            omega
          | nil =>
            have hab : a = b := (List.cons.inj hsf.1).1
            subst hab
            refine Exists.intro (.leaf a, a) (Exists.intro [] (And.intro rfl (And.intro ?_ (And.intro rfl ?_))))
            . intro q hq; simp only [List.mem_singleton] at hq; rw [hq]
              exact And.intro (ValidTree.leaf a) (And.intro (Nat.zero_le _) hj)
            . simp [itemsYield, treeYield]
  | succ n ih =>
    intro a as hlen hj
    rw [peelRTL.eq_def]
    have hsf := splitMinSuffixJ_spec F x a as
    cases hs : splitMinSuffixJ F x a as with
    | none => rw [hs] at hsf; exact False.elim (hsf hj.1)
    | some rs =>
      cases rs with | mk pref suff => cases suff with | mk b bsu =>
      rw [hs] at hsf
      have hlast_prop : (let tLast := peelLastTree recU b bsu;
          ValidTree F tLast (prodNE F b bsu) /\
          treeHeight tLast <= 3 * (uStrictList F x).length /\
          Jequiv F (prodNE F b bsu) x /\
          treeYield tLast = b :: bsu) := by
        cases bsu with
        | nil =>
          have hjx : Jle F x b := by
            cases pref with
            | nil =>
              have heq := List.cons.inj hsf.1
              have hj' := hj.2
              rw [heq.1, heq.2] at hj'
              exact hj'
            | cons phd ptl =>
              have ha' : a :: as = (phd :: ptl) ++ [b] := hsf.1
              have hq1 : a = phd := (List.cons.inj ha').1
              have hq2 : as = ptl ++ [b] := (List.cons.inj ha').2
              have hja : prodNE F a as = F.mul (prodNE F phd ptl) b := by
                rw [hq1, hq2]; exact prodNE_append F phd ptl b []
              exact jle_trans F hj.2 (by rw [hja]; exact lle_imp_jle F (Exists.intro (some _) rfl))
          refine And.intro (ValidTree.leaf b) (And.intro (Nat.zero_le _)
            (And.intro (And.intro hsf.2.1 ?_) rfl))
          exact hjx
        | cons b1 bs1 =>
          have hj_bsu : Jle F x (prodNE F b1 bs1) := by
            have h1 : Jle F (prodNE F b (b1 :: bs1)) (prodNE F b1 bs1) := by
              change Jle F (prodNE F (F.mul b b1) bs1) (prodNE F b1 bs1)
              rw [prodNE_cons_fold]
              exact lle_imp_jle F (Exists.intro (some b) rfl)
            have hxb : Jle F x (prodNE F b (b1 :: bs1)) := by
              cases pref with
              | nil =>
                have heq : a = b /\ as = b1 :: bs1 := List.cons.inj hsf.1
                rw [<- heq.1, <- heq.2]; exact hj.2
              | cons phd ptl =>
                have ha' : a :: as = (phd :: ptl) ++ b :: b1 :: bs1 := hsf.1
                have hq1 : a = phd := (List.cons.inj ha').1
                have hq2 : as = ptl ++ b :: b1 :: bs1 := (List.cons.inj ha').2
                have hja : prodNE F a as = F.mul (prodNE F phd ptl) (prodNE F b (b1 :: bs1)) := by
                  rw [hq1, hq2]; exact prodNE_append F phd ptl b (b1 :: bs1)
                exact jle_trans F hj.2 (by rw [hja]; exact lle_imp_jle F (Exists.intro (some _) rfl))
            exact jle_trans F hxb h1
          have hpos_us : 1 <= (uStrictList F x).length := by
            have hm : MemL (prodNE F b1 bs1) (uStrictList F x) :=
              (mem_uStrictList_iff F x _).mpr (And.intro hj_bsu hsf.2.2)
            cases hus : uStrictList F x with | nil => rw [hus] at hm; cases hm | cons _ _ => simp
          have hru := hrec b1 bs1 hj_bsu hsf.2.2
          have hxb : Jle F x (prodNE F b (b1 :: bs1)) := by
            cases pref with
            | nil => have heq := List.cons.inj hsf.1; rw [<- heq.1, <- heq.2]; exact hj.2
            | cons phd ptl =>
              have ha' : a :: as = (phd :: ptl) ++ b :: b1 :: bs1 := hsf.1
              have hq1 : a = phd := (List.cons.inj ha').1
              have hq2 : as = ptl ++ b :: b1 :: bs1 := (List.cons.inj ha').2
              have hja : prodNE F a as = F.mul (prodNE F phd ptl) (prodNE F b (b1 :: bs1)) := by
                rw [hq1, hq2]; exact prodNE_append F phd ptl b (b1 :: bs1)
              exact jle_trans F hj.2 (by rw [hja]; exact lle_imp_jle F (Exists.intro (some _) rfl))
          refine And.intro ?_ (And.intro ?_ (And.intro (And.intro hsf.2.1 hxb) ?_))
          . change ValidTree F (.bin (.leaf b) (recU b1 bs1)) (prodNE F (F.mul b b1) bs1)
            rw [prodNE_cons_fold]
            exact ValidTree.bin (ValidTree.leaf b) hru.1
          . simp only [peelLastTree, treeHeight, Nat.zero_max]; have h1 := hru.2.1; omega
          . simp only [peelLastTree, treeYield, hru.2.2]; rfl
      cases pref with
      | nil =>
        dsimp only
        have heq := List.cons.inj hsf.1
        have hpa : prodNE F b bsu = prodNE F a as := by rw [heq.1, heq.2]
        refine Exists.intro _ (Exists.intro [] (And.intro rfl (And.intro ?_ (And.intro ?_ ?_))))
        . intro q hq; simp only [List.mem_singleton] at hq; rw [hq]
          exact And.intro hlast_prop.1 (And.intro hlast_prop.2.1 hlast_prop.2.2.1)
        . dsimp only [itemsProd]; exact hpa
        . simp only [itemsYield, Option.elim, List.nil_append, List.append_nil, hlast_prop.2.2.2]; exact hsf.1.symm
      | cons phd ptl =>
        dsimp only
        have ha' : a :: as = (phd :: ptl) ++ b :: bsu := hsf.1
        have hq1 : a = phd := (List.cons.inj ha').1
        have hq2 : as = ptl ++ b :: bsu := (List.cons.inj ha').2
        have hja : prodNE F a as = F.mul (prodNE F phd ptl) (prodNE F b bsu) := by
          rw [hq1, hq2]; exact prodNE_append F phd ptl b bsu
        have hxp : Jle F x (prodNE F phd ptl) :=
          jle_trans F hj.2 (by rw [hja]; exact rle_imp_jle F (Exists.intro (some _) rfl))
        letI := instDecidableJle F (prodNE F phd ptl) x
        by_cases hpj : Jle F (prodNE F phd ptl) x
        . rw [ite_of_pos (Jle F (prodNE F phd ptl) x) _ _ hpj]
          have hlt : ptl.length < as.length := by
            have hl := congrArg List.length hq2
            simp only [List.length_append, List.length_cons] at hl
            omega
          have hle_n : ptl.length <= n := by omega
          simp only [hlt, dite_true]
          have hsub := ih phd ptl hle_n (And.intro hpj hxp)
          cases hsub with | intro sp0 hsp0 => cases hsp0 with | intro sps hsps =>
          refine Exists.intro sp0 (Exists.intro (sps ++ [(peelLastTree recU b bsu, prodNE F b bsu)])
            (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
          . rw [hsps.1]; rfl
          . intro q hq
            cases List.mem_cons.mp hq with
            | inl heq => rw [heq]; exact hsps.2.1 sp0 List.mem_cons_self
            | inr hm =>
              cases List.mem_append.mp hm with
              | inl hm1 => exact hsps.2.1 q (List.mem_cons_of_mem sp0 hm1)
              | inr hm2 =>
                simp only [List.mem_singleton] at hm2; rw [hm2]
                exact And.intro hlast_prop.1 (And.intro hlast_prop.2.1 hlast_prop.2.2.1)
          . cases hpr1 : (peelRTL F x recU phd ptl).1 with
            | none =>
              have hsp3 := hsps.2.2.1
              rw [hpr1] at hsp3
              dsimp only [Option.elim] at hsp3 |-
              have hi := itemsProd_append F sps sp0.2 (peelLastTree recU b bsu, prodNE F b bsu) []
              change itemsProd F (sps ++ [_]) sp0.2 = F.mul (itemsProd F sps sp0.2) (prodNE F b bsu) at hi
              rw [hi, hsp3, <- hja]
            | some hu =>
              have hsp3 := hsps.2.2.1
              rw [hpr1] at hsp3
              dsimp only [Option.elim] at hsp3 |-
              refine And.intro hsp3.1 (And.intro hsp3.2.1 (And.intro hsp3.2.2.1 ?_))
              have hi := itemsProd_append F sps sp0.2 (peelLastTree recU b bsu, prodNE F b bsu) []
              change itemsProd F (sps ++ [_]) sp0.2 = F.mul (itemsProd F sps sp0.2) (prodNE F b bsu) at hi
              rw [hi, <- F.mul_assoc, hsp3.2.2.2, <- hja]
          . rw [itemsYield, itemsYield_append]
            have hsy := hsps.2.2.2
            cases hpr1 : (peelRTL F x recU phd ptl).1 with
            | none =>
              rw [hpr1] at hsy
              simp only [Option.elim, itemsYield, List.nil_append, List.append_nil] at hsy |-
              rw [hlast_prop.2.2.2, <- List.append_assoc, hsy, <- ha']
            | some hu =>
              rw [hpr1] at hsy
              simp only [Option.elim, itemsYield, List.append_nil] at hsy |-
              rw [hlast_prop.2.2.2,
                <- List.append_assoc (treeYield sp0.fst) (itemsYield sps) (b :: bsu),
                <- List.append_assoc (treeYield hu.fst) (treeYield sp0.fst ++ itemsYield sps) (b :: bsu),
                hsy, <- ha']
        . rw [ite_of_neg (Jle F (prodNE F phd ptl) x) _ _ hpj]
          have hpos_us : 1 <= (uStrictList F x).length := by
            have hm : MemL (prodNE F phd ptl) (uStrictList F x) :=
              (mem_uStrictList_iff F x _).mpr (And.intro hxp hpj)
            cases hus : uStrictList F x with | nil => rw [hus] at hm; cases hm | cons _ _ => simp
          have hru := hrec phd ptl hxp hpj
          refine Exists.intro _ (Exists.intro [] (And.intro rfl (And.intro ?_ (And.intro ?_ ?_))))
          . intro q hq; simp only [List.mem_singleton] at hq; rw [hq]
            exact And.intro hlast_prop.1 (And.intro hlast_prop.2.1 hlast_prop.2.2.1)
          . exact And.intro hru.1 (And.intro hru.2.1 (And.intro (by omega)
              (by dsimp only [itemsProd]; exact hja.symm)))
          . simp only [Option.elim, itemsYield, hru.2.2, hlast_prop.2.2.2, List.append_nil]; exact ha'.symm

/-- Recursive builder parameterized by fuel `n` bounding `|U(x)|`. -/
def buildU {S : Type} (F : FinSemigroup S) : Nat -> S -> S -> List S -> FactTree S
  | 0, _, a, _ => .leaf a
  | n + 1, x, a, as =>
    letI := instDecidableJle F (prodNE F a as) x
    if Jle F (prodNE F a as) x then
      let pr := peelRTL F x (fun hd tl => buildU F n (prodNE F hd tl) hd tl) a as
      match pr.2 with
      | [] => .leaf a
      | p0 :: ps => buildJ F pr.1 p0.2 p0 ps
    else
      buildU F n (prodNE F a as) a as

/-- Constructive `[Kuf08]` factorization forest for any nonempty word `a :: as`. -/
def kuf08_factorization_tree {S : Type} (F : FinSemigroup S) (a : S) (as : List S) : FactTree S :=
  buildU F F.elems.length (prodNE F a as) a as

private theorem buildU_spec {S : Type} (F : FinSemigroup S) :
    forall (n : Nat) (x a : S) (as : List S),
      (uList F x).length <= n -> Jle F x (prodNE F a as) ->
      let t := buildU F n x a as
      ValidTree F t (prodNE F a as) /\
      treeHeight t <= 3 * (uList F x).length - 1 /\
      treeYield t = a :: as := by
  intro n
  induction n with
  | zero =>
    intro x a as hlen hj
    have hmem : MemL (prodNE F a as) (uList F x) := (mem_uList_iff F x _).mpr hj
    cases hu : uList F x with | nil => rw [hu] at hmem; cases hmem | cons _ _ => simp [hu] at hlen
  | succ n ih =>
    intro x a as hlen hj
    simp only [buildU]
    letI := instDecidableJle F (prodNE F a as) x
    by_cases hj_le : Jle F (prodNE F a as) x
    . rw [ite_of_pos (Jle F (prodNE F a as) x) _ _ hj_le]
      have hrecU : forall hd tl, Jle F x (prodNE F hd tl) -> Not (Jle F (prodNE F hd tl) x) ->
          ValidTree F (buildU F n (prodNE F hd tl) hd tl) (prodNE F hd tl) /\
          treeHeight (buildU F n (prodNE F hd tl) hd tl) <= 3 * (uStrictList F x).length - 1 /\
          treeYield (buildU F n (prodNE F hd tl) hd tl) = hd :: tl := by
        intro hd tl h1 h2
        have hu_strict := uList_length_le_uStrict_of_strict F h1 h2
        have hj_pos : 1 <= (jList F x).length := by
          have hm : MemL x (jList F x) := (mem_jList_iff F x x).mpr (And.intro (jle_refl F x) (jle_refl F x))
          cases hjx : jList F x with | nil => rw [hjx] at hm; cases hm | cons _ _ => simp
        have hsum := uStrictList_add_jList_eq_uList F x
        have hle_n : (uList F (prodNE F hd tl)).length <= n := by omega
        have hsub := ih (prodNE F hd tl) hd tl hle_n (jle_refl F _)
        exact And.intro hsub.1 (And.intro (by have := hsub.2.1; omega) hsub.2.2)
      have hpeel := peelRTL_spec F x (fun hd tl => buildU F n (prodNE F hd tl) hd tl)
        hrecU as.length a as (Nat.le_refl _) (And.intro hj_le hj)
      cases hpeel with | intro p0 hp0 => cases hp0 with | intro ps hps =>
      rw [hps.1]
      dsimp only
      let pr := peelRTL F x (fun hd tl => buildU F n (prodNE F hd tl) hd tl) a as
      let yEff := pr.1.elim p0.2 (fun hu => F.mul hu.2 p0.2)
      have hp0_j : Jequiv F p0.2 x := (hps.2.1 p0 List.mem_cons_self).2.2
      have hyEff_j : Jequiv F yEff x := by
        cases hpr1 : pr.1 with
        | none =>
          dsimp only [yEff]
          rw [hpr1]; dsimp only [Option.elim]; exact hp0_j
        | some hu =>
          have hp_eq := hps.2.2.1
          rw [hpr1] at hp_eq
          dsimp only [Option.elim] at hp_eq
          dsimp only [yEff]; rw [hpr1]; dsimp only [Option.elim]
          have hj_left : Jle F (F.mul hu.2 p0.2) p0.2 := lle_imp_jle F (Exists.intro (some hu.2) rfl)
          have hprod_eq : F.mul hu.2 (itemsProd F ps p0.2) = prodNE F a as := hp_eq.2.2.2
          have hj_right : Jle F (prodNE F a as) (F.mul hu.2 p0.2) := by
            rw [<- hprod_eq, <- itemsProd_cons_fold]
            cases ps with
            | nil => exact jle_refl F _
            | cons p1 ps' => exact rle_imp_jle F (rle_prodNE_head F (F.mul hu.2 p0.2) (p1.2 :: ps'.map Prod.snd))
          exact And.intro (jle_trans F hj_left hp0_j.1) (jle_trans F hj hj_right)
      have hprod_j : Jequiv F (itemsProd F ps yEff) x := by
        have heq : itemsProd F ps yEff = prodNE F a as := by
          cases hpr1 : pr.1 with
          | none =>
            have hp_eq := hps.2.2.1
            rw [hpr1] at hp_eq
            dsimp only [Option.elim] at hp_eq
            dsimp only [yEff]; rw [hpr1]; dsimp only [Option.elim]; exact hp_eq
          | some hu =>
            have hp_eq := hps.2.2.1
            rw [hpr1] at hp_eq
            dsimp only [Option.elim] at hp_eq
            dsimp only [yEff]; rw [hpr1]; dsimp only [Option.elim]
            rw [itemsProd_cons_fold]; exact hp_eq.2.2.2
        rw [heq]; exact And.intro hj_le hj
      have hbj := buildJ_spec F x (3 * (uStrictList F x).length) (maxEInR F yEff) ps.length
        pr.1 p0.2 p0 ps (Nat.le_refl _) hps.2.1
        (by
          cases hpr1 : pr.1 with
          | none => trivial
          | some hu =>
            have hp_eq := hps.2.2.1; rw [hpr1] at hp_eq
            dsimp only [Option.elim] at hp_eq |-
            exact And.intro hp_eq.1 (And.intro hp_eq.2.1 (And.intro hp_eq.2.2.1 rfl)))
        (And.intro hyEff_j (And.intro hprod_j rfl))
      have hval : pr.1.elim (itemsProd F ps p0.2) (fun hu => F.mul hu.2 (itemsProd F ps p0.2)) =
          prodNE F a as := by
        cases hpr1 : pr.1 with
        | none => have hp := hps.2.2.1; rw [hpr1] at hp; exact hp
        | some hu => have hp := hps.2.2.1; rw [hpr1] at hp; exact hp.2.2.2
      refine And.intro (by rw [<- hval]; exact hbj.1) (And.intro ?_ (by rw [hbj.2.2]; exact hps.2.2.2))
      have hvals_req : forall v, MemL v (yEff :: (tagPref F yEff ps).map Prod.snd) -> Requiv F v yEff /\ Jequiv F v x :=
        tagPref_mem_requiv F x yEff ps hyEff_j hprod_j
      have hc_le_r : activeCount F (yEff :: (tagPref F yEff ps).map Prod.snd) <= (rList F yEff).length :=
        activeCount_le_rList F yEff _ (fun v hv => (hvals_req v hv).1)
      have h_er := maxEInR_mul_R_le_J F yEff
      have h_j_eq : (jList F yEff).length = (jList F x).length := jList_length_congr F hyEff_j
      have h_r_pos : 1 <= (rList F yEff).length := rList_pos F yEff
      have h_r_le_j : (rList F yEff).length <= (jList F x).length := by
        rw [<- h_j_eq]
        letI := F.decEq
        exact noDup_length_le (rList F yEff) (jList F yEff) (noDup_rList F yEff)
          (fun r hr => (mem_jList_iff F yEff r).mpr
            (And.intro (rle_imp_jle F ((mem_rList_iff F yEff r).mp hr).1)
              (rle_imp_jle F ((mem_rList_iff F yEff r).mp hr).2)))
      have h_bnd_le : hBound (3 * (uStrictList F x).length) (maxEInR F yEff)
          (activeCount F (yEff :: (tagPref F yEff ps).map Prod.snd)) <= 3 * (uList F x).length - 1 := by
        have h1 := hBound_mono (3 * (uStrictList F x).length) (maxEInR F yEff) _ (rList F yEff).length hc_le_r
        have hsum := uStrictList_add_jList_eq_uList F x
        by_cases he0 : maxEInR F yEff = 0
        . simp only [hBound, he0, ite_true] at h1 |-
          omega
        . simp only [hBound, he0, ite_false] at h1 |-
          have hmul : (2 * maxEInR F yEff + 1) * (rList F yEff).length =
              2 * (maxEInR F yEff * (rList F yEff).length) + (rList F yEff).length := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          rw [hmul] at h1
          rw [h_j_eq] at h_er
          omega
      exact Nat.le_trans hbj.2.1 h_bnd_le
    . rw [ite_of_neg (Jle F (prodNE F a as) x) _ _ hj_le]
      have hu_lt : (uList F (prodNE F a as)).length < (uList F x).length := by
        letI := F.decEq
        have hm : MemL x (uList F x) := (mem_uList_iff F x x).mpr (jle_refl F x)
        have hnot : Not (MemL x (uList F (prodNE F a as))) := fun h => hj_le ((mem_uList_iff F _ x).mp h)
        have hle := noDup_length_le (x :: uList F (prodNE F a as)) (uList F x)
          (NoDup.cons hnot (noDup_uList F _))
          (fun z hz => by
            cases List.mem_cons.mp hz with
            | inl heq => rw [heq]; exact hm
            | inr hz' => exact (mem_uList_iff F x z).mpr (jle_trans F hj ((mem_uList_iff F _ z).mp hz')))
        simp only [List.length_cons] at hle; exact hle
      have hsub := ih (prodNE F a as) a as (by omega) (jle_refl F _)
      exact And.intro hsub.1 (And.intro (by have := hsub.2.1; omega) hsub.2.2)

/-- Constructive Kufleitner (2008) factorization forest theorem: height `<= 3|S| - 1`. -/
theorem kuf08_factorization_forest {S : Type} (F : FinSemigroup S) (a : S) (as : List S) :
    let t := kuf08_factorization_tree F a as
    ValidTree F t (prodNE F a as) /\
    treeHeight t <= 3 * F.elems.length - 1 /\
    treeYield t = a :: as := by
  have hsub := buildU_spec F F.elems.length (prodNE F a as) a as (uList_length_le_elems F _) (jle_refl F _)
  have hle := uList_length_le_elems F (prodNE F a as)
  exact And.intro hsub.1 (And.intro (Nat.le_trans hsub.2.1 (by omega)) hsub.2.2)

/-- Existential wrapper for Kufleitner's factorization forest theorem (`H <= 3|S| - 1`). -/
theorem kuf08_factorization_forest_exists {S : Type} (F : FinSemigroup S) (a : S) (as : List S) :
    exists t : FactTree S, ValidTree F t (prodNE F a as) /\
      treeHeight t <= 3 * F.elems.length - 1 /\ treeYield t = a :: as :=
  Exists.intro (kuf08_factorization_tree F a as) (kuf08_factorization_forest F a as)

end PNP.DaviaudPT25
