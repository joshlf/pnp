/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25KufleitnerCore

/-!
# Constructive Kufleitner (2008) Factorization Forest Basics and Combiner

This module defines idempotent factorization forests (`FactTree`), validity (`ValidTree`),
the left-zero combiner (`combineLZAux`, `h + 2|E(v)| - 1`), Kufleitner's sharp `J`-class height
bound (`hBound`), prefix tagging (`tagPref`), and hit/block partitioning helpers (`splitLastNE`,
`splitFirstHit`, `collectHits`) for:
- Manfred Kufleitner, *"The Height of Factorization Forests"*, *MFCS 2008*, LNCS Vol. 5162,
  pp. 443-454 (`doi:10.1007/978-3-540-85238-4_36`).
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 3: Constructive Factorization Forest Builder (`H <= 3|S| - 1`) -/

/-- Binary and idempotent (`arity >= 3`) factorization forest over `S`. -/
inductive FactTree (S : Type) where
  | leaf (a : S)
  | bin (l r : FactTree S)
  | idem (cs : List (FactTree S))

mutual
  /-- Height of a factorization forest (`leaf` has height `0`). -/
  def treeHeight {S : Type} : FactTree S -> Nat
    | .leaf _ => 0
    | .bin l r => Nat.max (treeHeight l) (treeHeight r) + 1
    | .idem cs => treeListMaxHeight cs + 1

  /-- Maximum height over a list of child subtrees. -/
  def treeListMaxHeight {S : Type} : List (FactTree S) -> Nat
    | [] => 0
    | c :: cs => Nat.max (treeHeight c) (treeListMaxHeight cs)
end

mutual
  /-- Leaf yield of a factorization forest. -/
  def treeYield {S : Type} : FactTree S -> List S
    | .leaf a => [a]
    | .bin l r => treeYield l ++ treeYield r
    | .idem cs => treeListYield cs

  /-- Concatenated yields of a list of child subtrees. -/
  def treeListYield {S : Type} : List (FactTree S) -> List S
    | [] => []
    | c :: cs => treeYield c ++ treeListYield cs
end

/-- Semantic validity of `t` evaluating to `v` with idempotent arity `>= 3`. -/
inductive ValidTree {S : Type} (F : FinSemigroup S) : FactTree S -> S -> Prop
  | leaf (a : S) : ValidTree F (.leaf a) a
  | bin {l r : FactTree S} {vl vr : S} :
      ValidTree F l vl -> ValidTree F r vr -> ValidTree F (.bin l r) (F.mul vl vr)
  | idem {cs : List (FactTree S)} {e : S} :
      3 <= cs.length -> F.mul e e = e ->
      (forall c, MemL c cs -> ValidTree F c e) ->
      ValidTree F (.idem cs) e

private theorem treeListMaxHeight_le {S : Type} (cs : List (FactTree S)) (h : Nat)
    (hc : forall c, MemL c cs -> treeHeight c <= h) : treeListMaxHeight cs <= h := by
  induction cs with
  | nil => exact Nat.zero_le h
  | cons c cs ih =>
    simp only [treeListMaxHeight]
    exact Nat.max_le.mpr (And.intro (hc c List.mem_cons_self)
      (ih (fun c' hm => hc c' (List.mem_cons_of_mem c hm))))

/-- Any valid factorization forest has a nonempty leaf yield evaluating to `v`. -/
theorem validTree_yield_prod {S : Type} (F : FinSemigroup S) :
    forall (t : FactTree S) (v : S), ValidTree F t v ->
      exists hd : S, exists tl : List S, treeYield t = hd :: tl /\ prodNE F hd tl = v
  | .leaf a, v, h => by
    cases h
    exact Exists.intro a (Exists.intro [] (And.intro rfl rfl))
  | .bin l r, v, h => by
    cases h with | bin hl hr =>
    cases validTree_yield_prod F l _ hl with | intro h1 h1' => cases h1' with | intro t1 ht1 =>
    cases validTree_yield_prod F r _ hr with | intro h2 h2' => cases h2' with | intro t2 ht2 =>
    refine Exists.intro h1 (Exists.intro (t1 ++ h2 :: t2) (And.intro ?_ ?_))
    . simp only [treeYield, ht1.1, ht2.1, List.cons_append]
    . rw [prodNE_append, ht1.2, ht2.2]
  | .idem cs, v, h => by
    cases h with | idem hlen hidem hcs =>
    have go : forall (ds : List (FactTree S)), 1 <= ds.length ->
        (forall c, MemL c ds -> exists hd : S, exists tl : List S,
          treeYield c = hd :: tl /\ prodNE F hd tl = v) ->
        exists hd : S, exists tl : List S,
          treeListYield ds = hd :: tl /\ prodNE F hd tl = v := by
      intro ds hds hall
      induction ds with
      | nil => simp at hds
      | cons c ds ih =>
        cases hall c List.mem_cons_self with | intro h1 h1' => cases h1' with | intro t1 ht1 =>
        cases ds with
        | nil =>
          refine Exists.intro h1 (Exists.intro t1 (And.intro ?_ ht1.2))
          simp only [treeListYield, ht1.1, List.append_nil]
        | cons d ds =>
          have ihres := ih (by simp) (fun c' hm => hall c' (List.mem_cons_of_mem c hm))
          cases ihres with | intro h2 h2' => cases h2' with | intro t2 ht2 =>
          refine Exists.intro h1 (Exists.intro (t1 ++ h2 :: t2) (And.intro ?_ ?_))
          . change treeYield c ++ treeListYield (d :: ds) = h1 :: (t1 ++ h2 :: t2)
            rw [ht1.1, ht2.1]; rfl
          . rw [prodNE_append, ht1.2, ht2.2]; exact hidem
    have hrec : forall c, MemL c cs ->
        exists hd : S, exists tl : List S, treeYield c = hd :: tl /\ prodNE F hd tl = v :=
      fun c hm => validTree_yield_prod F c v (hcs c hm)
    have hres := go cs (Nat.le_trans (by decide : 1 <= 3) hlen) hrec
    exact hres
termination_by t _ _ => sizeOf t
decreasing_by
  all_goals simp_wf
  . omega
  . omega
  . exact Nat.lt_trans (List.sizeOf_lt_of_mem hm) (by omega)

/-- Yield of a list of `Prod (FactTree S) S` items. -/
def itemsYield {S : Type} (xs : List (Prod (FactTree S) S)) : List S :=
  match xs with
  | [] => []
  | p :: ps => treeYield p.1 ++ itemsYield ps

/-- Yield distributes over list concatenation of items. -/
theorem itemsYield_append {S : Type} (xs ys : List (Prod (FactTree S) S)) :
    itemsYield (xs ++ ys) = itemsYield xs ++ itemsYield ys := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, itemsYield, ih, List.append_assoc]

/-- Product of `(p0 :: ps)` items starting from accumulator `a`. -/
def itemsProd {S : Type} (F : FinSemigroup S) (ps : List (Prod (FactTree S) S)) (a : S) : S :=
  prodNE F a (ps.map Prod.snd)

/-- Splitting `itemsProd` across list concatenation. -/
theorem itemsProd_append {S : Type} (F : FinSemigroup S) (xs : List (Prod (FactTree S) S))
    (a : S) (b : Prod (FactTree S) S) (ys : List (Prod (FactTree S) S)) :
    itemsProd F (xs ++ b :: ys) a = F.mul (itemsProd F xs a) (itemsProd F ys b.2) := by
  simp only [itemsProd, List.map_append, List.map_cons]
  exact prodNE_append F a (xs.map Prod.snd) b.2 (ys.map Prod.snd)

/-- Fold shift property for `itemsProd`. -/
theorem itemsProd_cons_fold {S : Type} (F : FinSemigroup S) (a b : S)
    (xs : List (Prod (FactTree S) S)) :
    itemsProd F xs (F.mul a b) = F.mul a (itemsProd F xs b) := by
  exact prodNE_cons_fold F a b (xs.map Prod.snd)

/-- Combine `>= 1` subtrees evaluating to idempotent `e` using arity-`1`, `2`, or `>= 3` `.idem`. -/
def idemNode {S : Type} (c0 : FactTree S) : List (FactTree S) -> FactTree S
  | [] => c0
  | [c1] => .bin c0 c1
  | c1 :: c2 :: cs => .idem (c0 :: c1 :: c2 :: cs)

/-- Yield of `idemNode c0 cs` equals the concatenated yields of `c0 :: cs`. -/
theorem idemNode_yield {S : Type} (c0 : FactTree S) (cs : List (FactTree S)) :
    treeYield (idemNode c0 cs) = treeYield c0 ++ treeListYield cs := by
  cases cs with
  | nil => simp only [idemNode, treeListYield, List.append_nil]
  | cons c1 cs =>
    cases cs with
    | nil => simp only [idemNode, treeYield, treeListYield, List.append_nil]
    | cons c2 cs => rfl

/-- `idemNode c0 cs` preserves `ValidTree _ e` when `e` is idempotent. -/
theorem idemNode_valid {S : Type} (F : FinSemigroup S) {e : S} (hidem : F.mul e e = e)
    (c0 : FactTree S) (cs : List (FactTree S))
    (h0 : ValidTree F c0 e) (hcs : forall c, MemL c cs -> ValidTree F c e) :
    ValidTree F (idemNode c0 cs) e := by
  cases cs with
  | nil => exact h0
  | cons c1 cs =>
    cases cs with
    | nil =>
      rw [<- hidem]
      exact ValidTree.bin h0 (hcs c1 List.mem_cons_self)
    | cons c2 cs =>
      refine ValidTree.idem (by simp) hidem ?_
      intro c hc
      cases List.mem_cons.mp hc with
      | inl heq => rw [heq]; exact h0
      | inr hm => exact hcs c hm

/-- `idemNode` increases maximum subtree height by at most `1`. -/
theorem idemNode_height {S : Type} (c0 : FactTree S) (cs : List (FactTree S)) (h : Nat)
    (h0 : treeHeight c0 <= h) (hcs : forall c, MemL c cs -> treeHeight c <= h) :
    treeHeight (idemNode c0 cs) <= h + 1 := by
  cases cs with
  | nil => exact Nat.le_trans h0 (Nat.le_succ h)
  | cons c1 cs =>
    cases cs with
    | nil =>
      simp only [idemNode, treeHeight]
      exact Nat.succ_le_succ (Nat.max_le.mpr (And.intro h0 (hcs c1 List.mem_cons_self)))
    | cons c2 cs =>
      simp only [idemNode, treeHeight]
      apply Nat.succ_le_succ
      apply treeListMaxHeight_le
      intro c hc
      cases List.mem_cons.mp hc with
      | inl heq => rw [heq]; exact h0
      | inr hm => exact hcs c hm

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

/-- Split a list of items into blocks anchored at elements matching `a`. -/
private def splitLZBlocks {S : Type} (decEq : DecidableEq S) (a : S)
    (curH : Prod (FactTree S) S) (curMid : List (Prod (FactTree S) S)) :
    List (Prod (FactTree S) S) -> List (Prod (Prod (FactTree S) S) (List (Prod (FactTree S) S)))
  | [] => [(curH, curMid)]
  | q :: qs =>
    letI := decEq
    if q.2 = a then
      (curH, curMid) :: splitLZBlocks decEq a q [] qs
    else
      splitLZBlocks decEq a curH (curMid ++ [q]) qs

private theorem splitLZBlocks_spec {S : Type} (decEq : DecidableEq S) (a : S)
    (curH : Prod (FactTree S) S) (curMid rest : List (Prod (FactTree S) S))
    (ha : curH.2 = a) (hmid : forall m, MemL m curMid -> Not (m.2 = a)) :
    let blocks := splitLZBlocks decEq a curH curMid rest
    1 <= blocks.length /\
    (blocks.flatMap (fun b => b.1 :: b.2)) = curH :: curMid ++ rest /\
    (forall b, MemL b blocks -> b.1.2 = a /\
      (forall m, MemL m b.2 -> Not (m.2 = a) /\ (MemL m rest \/ MemL m curMid)) /\
      MemL b.1 (curH :: rest)) := by
  letI := decEq
  induction rest generalizing curH curMid with
  | nil =>
    refine And.intro (by simp [splitLZBlocks]) (And.intro (by simp [splitLZBlocks]) ?_)
    intro b hb
    simp only [splitLZBlocks, List.mem_singleton] at hb
    rw [hb]
    exact And.intro ha (And.intro (fun m hm => And.intro (hmid m hm) (Or.inr hm))
      List.mem_cons_self)
  | cons q qs ih =>
    simp only [splitLZBlocks]
    by_cases hqa : q.2 = a
    . simp only [hqa, ite_true]
      have hsub := ih q [] hqa (fun _ hm => by cases hm)
      refine And.intro (by simp) (And.intro ?_ ?_)
      . simp only [List.flatMap_cons]
        rw [hsub.2.1]
        simp only [List.nil_append, List.cons_append]
      . intro b hb
        cases List.mem_cons.mp hb with
        | inl heq =>
          rw [heq]
          refine And.intro ha (And.intro (fun m hm => And.intro (hmid m hm) (Or.inr hm))
            List.mem_cons_self)
        | inr hm =>
          have hbm := hsub.2.2 b hm
          refine And.intro hbm.1 (And.intro ?_ ?_)
          . intro m hmb
            have hm2 := hbm.2.1 m hmb
            cases hm2.2 with
            | inl hmqs => exact And.intro hm2.1 (Or.inl (List.mem_cons_of_mem q hmqs))
            | inr hm0 => cases hm0
          . cases List.mem_cons.mp hbm.2.2 with
            | inl hbq => rw [hbq]; exact List.mem_cons_of_mem curH List.mem_cons_self
            | inr hbq => exact List.mem_cons_of_mem curH (List.mem_cons_of_mem q hbq)
    . simp only [hqa, ite_false]
      have hmid' : forall m, MemL m (curMid ++ [q]) -> Not (m.2 = a) := by
        intro m hm
        cases List.mem_append.mp hm with
        | inl hm1 => exact hmid m hm1
        | inr hm2 =>
          simp only [List.mem_singleton] at hm2
          rw [hm2]; exact hqa
      have hsub := ih curH (curMid ++ [q]) ha hmid'
      refine And.intro hsub.1 (And.intro ?_ ?_)
      . rw [hsub.2.1]
        simp only [List.cons_append, List.append_assoc, List.nil_append]
      . intro b hb
        have hbm := hsub.2.2 b hb
        refine And.intro hbm.1 (And.intro ?_ ?_)
        . intro m hmb
          have hm2 := hbm.2.1 m hmb
          refine And.intro hm2.1 ?_
          cases hm2.2 with
          | inl hmqs => exact Or.inl (List.mem_cons_of_mem q hmqs)
          | inr hmapp =>
            cases List.mem_append.mp hmapp with
            | inl hmc => exact Or.inr hmc
            | inr hmq =>
              simp only [List.mem_singleton] at hmq
              rw [hmq]; exact Or.inl List.mem_cons_self
        . cases List.mem_cons.mp hbm.2.2 with
          | inl hbc => rw [hbc]; exact List.mem_cons_self
          | inr hqs => exact List.mem_cons_of_mem curH (List.mem_cons_of_mem q hqs)

private theorem splitLZBlocks_length_lt {S : Type} (decEq : DecidableEq S) (a : S)
    (curH : Prod (FactTree S) S) (curMid rest : List (Prod (FactTree S) S)) :
    forall b, MemL b (splitLZBlocks decEq a curH curMid rest) ->
      b.2.length <= curMid.length + rest.length := by
  letI := decEq
  induction rest generalizing curH curMid with
  | nil =>
    intro b hb
    simp only [splitLZBlocks, List.mem_singleton] at hb
    rw [hb]; simp
  | cons q qs ih =>
    intro b hb
    simp only [splitLZBlocks] at hb
    by_cases hqa : q.2 = a
    . simp only [hqa, ite_true] at hb
      cases List.mem_cons.mp hb with
      | inl heq => rw [heq]; simp
      | inr hm =>
        have hle := ih q [] b hm
        simp only [List.length_nil, Nat.zero_add] at hle
        simp only [List.length_cons]
        omega
    . simp only [hqa, ite_false] at hb
      have hle := ih curH (curMid ++ [q]) b hb
      simp only [List.length_append, List.length_singleton] at hle
      simp only [List.length_cons]
      omega

/-- Count of distinct elements of `F` appearing in `vals`. -/
def activeCount {S : Type} (F : FinSemigroup S) (vals : List S) : Nat :=
  letI := F.decEq
  (F.elems.filter (fun s => vals.any (fun v => decide (v = s)))).length

/-- Nonempty list has at least one distinct element. -/
theorem activeCount_pos {S : Type} (F : FinSemigroup S) (v : S) (vs : List S) :
    1 <= activeCount F (v :: vs) := by
  letI := F.decEq
  have hmem : MemL v (F.elems.filter (fun s => (v :: vs).any (fun w => decide (w = s)))) := by
    refine List.mem_filter.mpr (And.intro (F.complete v) ?_)
    exact List.any_eq_true.mpr (Exists.intro v (And.intro List.mem_cons_self (decide_eq_true rfl)))
  cases hf : F.elems.filter (fun s => (v :: vs).any (fun w => decide (w = s))) with
  | nil => simp only [hf] at hmem; cases hmem
  | cons _ _ => simp only [activeCount, hf, List.length_cons]; omega

/-- Subset inclusion preserves `activeCount` inequalities. -/
theorem activeCount_le_subset {S : Type} (F : FinSemigroup S) (xs ys : List S)
    (hsub : forall z, MemL z xs -> MemL z ys) :
    activeCount F xs <= activeCount F ys := by
  letI := F.decEq
  apply noDup_length_le _ _ (noDup_filter _ F.elems F.noDup)
  intro s hs
  have hs' := List.mem_filter.mp hs
  refine List.mem_filter.mpr (And.intro hs'.1 ?_)
  cases List.any_eq_true.mp hs'.2 with | intro v hv =>
  exact List.any_eq_true.mpr (Exists.intro v (And.intro (hsub v hv.1) hv.2))

/-- Omitting an element of `ys` strictly reduces `activeCount`. -/
theorem activeCount_lt_of_missing {S : Type} (F : FinSemigroup S) (xs ys : List S) (miss : S)
    (hsub : forall z, MemL z xs -> MemL z ys)
    (hin : MemL miss ys) (hmiss : Not (MemL miss xs)) :
    activeCount F xs + 1 <= activeCount F ys := by
  letI := F.decEq
  let fx := F.elems.filter (fun s => xs.any (fun v => decide (v = s)))
  let fy := F.elems.filter (fun s => ys.any (fun v => decide (v = s)))
  have hmem_miss : MemL miss fy := by
    refine List.mem_filter.mpr (And.intro (F.complete miss) ?_)
    exact List.any_eq_true.mpr (Exists.intro miss (And.intro hin (decide_eq_true rfl)))
  have hnot_miss : Not (MemL miss fx) := by
    intro hm
    have hm' := (List.mem_filter.mp hm).2
    cases List.any_eq_true.mp hm' with | intro v hv =>
    have hveq : v = miss := of_decide_eq_true hv.2
    rw [hveq] at hv; exact hmiss hv.1
  have hsubf : forall z, MemL z (miss :: fx) -> MemL z fy := by
    intro z hz
    cases List.mem_cons.mp hz with
    | inl heq => rw [heq]; exact hmem_miss
    | inr hfx =>
      have hs' := List.mem_filter.mp hfx
      refine List.mem_filter.mpr (And.intro hs'.1 ?_)
      cases List.any_eq_true.mp hs'.2 with | intro v hv =>
      exact List.any_eq_true.mpr (Exists.intro v (And.intro (hsub v hv.1) hv.2))
  have hnd : NoDup (miss :: fx) := NoDup.cons hnot_miss (noDup_filter _ F.elems F.noDup)
  have hle := noDup_length_le (miss :: fx) fy hnd hsubf
  simpa [activeCount, fx, fy] using hle

/-- Distinct element count inside `E(v)` is bounded by `|E(v)|`. -/
theorem activeCount_le_eList {S : Type} (F : FinSemigroup S) (v : S) (vs : List S)
    (hE : forall z, MemL z vs -> InE F v z) :
    activeCount F vs <= (eList F v).length := by
  letI := F.decEq
  apply noDup_length_le _ _ (noDup_filter _ F.elems F.noDup)
  intro s hs
  have hs' := List.mem_filter.mp hs
  cases List.any_eq_true.mp hs'.2 with | intro z hz =>
  have hzs : z = s := of_decide_eq_true hz.2
  rw [hzs] at hz
  exact (mem_eList_iff F v s).mpr (hE s hz.1)

/-- Distinct element count inside `R(v)` is bounded by `|R(v)|`. -/
theorem activeCount_le_rList {S : Type} (F : FinSemigroup S) (v : S) (vs : List S)
    (hR : forall z, MemL z vs -> Requiv F z v) :
    activeCount F vs <= (rList F v).length := by
  letI := F.decEq
  apply noDup_length_le _ _ (noDup_filter _ F.elems F.noDup)
  intro s hs
  have hs' := List.mem_filter.mp hs
  cases List.any_eq_true.mp hs'.2 with | intro z hz =>
  have hzs : z = s := of_decide_eq_true hz.2
  rw [hzs] at hz
  exact (mem_rList_iff F v s).mpr (hR s hz.1)

/-- When `activeCount <= 1`, all list elements equal the head `v0`. -/
theorem activeCount_eq_one_all_eq {S : Type} (F : FinSemigroup S) (v0 : S) (vs : List S)
    (hle : activeCount F (v0 :: vs) <= 1) :
    forall z, MemL z vs -> z = v0 := by
  letI := F.decEq
  intro z hz
  exact Classical.byContradiction fun hne => by
    have hlt := activeCount_lt_of_missing F [v0] (v0 :: vs) z
      (fun u hu => by simp only [List.mem_singleton] at hu; rw [hu]; exact List.mem_cons_self)
      (List.mem_cons_of_mem v0 hz)
      (fun hm => by simp only [List.mem_singleton] at hm; exact hne hm)
    have hpos := activeCount_pos F v0 []
    omega

/-- Constructive left-zero tree combiner achieving height `<= h + 2 * activeCount - 1`. -/
def combineLZAux {S : Type} (F : FinSemigroup S) (p0 : Prod (FactTree S) S)
    (ps : List (Prod (FactTree S) S)) : FactTree S :=
  let blocks := splitLZBlocks F.decEq p0.2 p0 [] ps
  let trees := blocks.map fun b =>
    match b.2 with
    | [] => b.1.1
    | m0 :: ms =>
      if _h : ms.length < ps.length then
        .bin b.1.1 (combineLZAux F m0 ms)
      else b.1.1
  match trees with
  | [] => p0.1
  | t0 :: ts => idemNode t0 ts
termination_by ps.length
decreasing_by
  simp_wf
  assumption

private theorem combineLZAux_spec_aux {S : Type} (F : FinSemigroup S) (v : S) (h : Nat) :
    forall (d n : Nat) (p0 : Prod (FactTree S) S) (ps : List (Prod (FactTree S) S)),
      ps.length <= n ->
      activeCount F ((p0 :: ps).map Prod.snd) <= d ->
      (forall q, MemL q (p0 :: ps) -> ValidTree F q.1 q.2 /\ treeHeight q.1 <= h /\ InE F v q.2) ->
      let t := combineLZAux F p0 ps
      ValidTree F t (itemsProd F ps p0.2) /\
      treeHeight t <= h + 2 * d - 1 /\
      treeYield t = itemsYield (p0 :: ps) := by
  intro d
  induction d with
  | zero =>
    intro n p0 ps _ hc _
    have hpos := activeCount_pos F p0.2 (ps.map Prod.snd)
    simp only [List.map_cons] at hc
    omega
  | succ d ihd =>
    intro n p0 ps _ hc hitems
    let blocks := splitLZBlocks F.decEq p0.2 p0 [] ps
    have hsp := splitLZBlocks_spec F.decEq p0.2 p0 [] ps rfl (fun _ hm => by cases hm)
    have hlen_b := splitLZBlocks_length_lt F.decEq p0.2 p0 [] ps
    have hpa : InE F v p0.2 := (hitems p0 List.mem_cons_self).2.2
    have hidem_a : F.mul p0.2 p0.2 = p0.2 := left_zero_E F hpa hpa
    have hprod_a : itemsProd F ps p0.2 = p0.2 := by
      have go : forall (acc : S) (qs : List (Prod (FactTree S) S)),
          InE F v acc -> (forall q, MemL q qs -> InE F v q.2) ->
          itemsProd F qs acc = acc := by
        intro acc qs hacc hqs
        induction qs generalizing acc with
        | nil => rfl
        | cons q qs ihq =>
          have hq := hqs q List.mem_cons_self
          have heq := left_zero_E F hacc hq
          change itemsProd F qs (F.mul acc q.2) = acc
          rw [heq]
          exact ihq acc hacc (fun q' hm => hqs q' (List.mem_cons_of_mem q hm))
      exact go p0.2 ps hpa (fun q hq => (hitems q (List.mem_cons_of_mem p0 hq)).2.2)
    have hblock_spec : forall b, MemL b blocks ->
        let bt := match b.2 with
          | [] => b.1.1
          | m0 :: ms =>
            if hlen : ms.length < ps.length then
              .bin b.1.1 (combineLZAux F m0 ms)
            else b.1.1
        ValidTree F bt p0.2 /\
        treeHeight bt <= h + 2 * d /\
        treeYield bt = itemsYield (b.1 :: b.2) := by
      intro b hb
      have hbm := hsp.2.2 b hb
      have hble := hlen_b b hb
      simp only [List.length_nil, Nat.zero_add] at hble
      have hb1_item : ValidTree F b.1.1 b.1.2 /\ treeHeight b.1.1 <= h /\ InE F v b.1.2 :=
        hitems b.1 (by cases List.mem_cons.mp hbm.2.2 with
          | inl heq => rw [heq]; exact List.mem_cons_self
          | inr hm => exact List.mem_cons_of_mem p0 hm)
      cases hbm2 : b.2 with
      | nil =>
        dsimp only
        refine And.intro ?_ (And.intro ?_ ?_)
        . have hbe : b.1.2 = p0.2 := hbm.1
          rw [<- hbe]; exact hb1_item.1
        . exact Nat.le_trans hb1_item.2.1 (by omega)
        . simp only [itemsYield, List.append_nil]
      | cons m0 ms =>
        have hlt : ms.length < ps.length := by
          have hb_len := hble
          rw [hbm2] at hb_len
          simp only [List.length_cons] at hb_len
          omega
        dsimp only
        simp only [hlt, dite_true]
        have hmems : forall q, MemL q (m0 :: ms) ->
            ValidTree F q.1 q.2 /\ treeHeight q.1 <= h /\ InE F v q.2 := by
          intro q hq
          have hq' := (hbm.2.1 q (by rw [hbm2]; exact hq)).2
          cases hq' with
          | inl hqr => exact hitems q (List.mem_cons_of_mem p0 hqr)
          | inr hqm => cases hqm
        have hnot_a : Not (MemL p0.2 ((m0 :: ms).map Prod.snd)) := by
          intro hm
          cases List.mem_map.mp hm with | intro q hq =>
          have hne := (hbm.2.1 q (by rw [hbm2]; exact hq.1)).1
          exact hne hq.2
        have hsub_ms : forall z, MemL z ((m0 :: ms).map Prod.snd) ->
            MemL z ((p0 :: ps).map Prod.snd) := by
          intro z hz
          cases List.mem_map.mp hz with | intro q hq =>
          cases (hbm.2.1 q (by rw [hbm2]; exact hq.1)).2 with
          | inl hqr => exact List.mem_map.mpr (Exists.intro q (And.intro (List.mem_cons_of_mem p0 hqr) hq.2))
          | inr hqm => cases hqm
        have hcnt_lt := activeCount_lt_of_missing F ((m0 :: ms).map Prod.snd)
          ((p0 :: ps).map Prod.snd) p0.2 hsub_ms
          (List.mem_map.mpr (Exists.intro p0 (And.intro List.mem_cons_self rfl)))
          hnot_a
        have hd_pos : 1 <= d := by
          have hpos := activeCount_pos F m0.2 (ms.map Prod.snd)
          change 1 <= activeCount F ((m0 :: ms).map Prod.snd) at hpos
          omega
        have hih := ihd ms.length m0 ms (Nat.le_refl _) (by omega) hmems
        have hprod_inE : InE F v (itemsProd F ms m0.2) := by
          have goE : forall acc qs, InE F v acc -> (forall q, MemL q qs -> InE F v q.2) ->
              InE F v (itemsProd F qs acc) := by
            intro acc qs hacc hqs
            induction qs generalizing acc with
            | nil => exact hacc
            | cons q qs ihq =>
              exact ihq (F.mul acc q.2) (inE_mul F hacc (hqs q List.mem_cons_self))
                (fun q' hm => hqs q' (List.mem_cons_of_mem q hm))
          exact goE m0.2 ms (hmems m0 List.mem_cons_self).2.2
            (fun q hq => (hmems q (List.mem_cons_of_mem m0 hq)).2.2)
        refine And.intro ?_ (And.intro ?_ ?_)
        . have hmul : F.mul b.1.2 (itemsProd F ms m0.2) = p0.2 := by
            rw [hbm.1]
            exact left_zero_E F hpa hprod_inE
          rw [<- hmul]
          exact ValidTree.bin hb1_item.1 hih.1
        . simp only [treeHeight]
          have h1 : treeHeight b.1.1 <= h + 2 * d - 1 :=
            Nat.le_trans hb1_item.2.1 (by have := hd_pos; omega)
          have h2 : treeHeight (combineLZAux F m0 ms) <= h + 2 * d - 1 := hih.2.1
          have hmax : Nat.max (treeHeight b.1.1) (treeHeight (combineLZAux F m0 ms)) <= h + 2 * d - 1 :=
            Nat.max_le.mpr (And.intro h1 h2)
          have hstep : (h + 2 * d - 1) + 1 = h + 2 * d := by have := hd_pos; omega
          exact Nat.le_trans (Nat.succ_le_succ hmax) (Nat.le_of_eq hstep)
        . simp only [treeYield, hih.2.2, itemsYield]
    let stepFn : Prod (Prod (FactTree S) S) (List (Prod (FactTree S) S)) -> FactTree S := fun b =>
      match b.2 with
      | [] => b.1.1
      | m0 :: ms =>
        if _ : ms.length < ps.length then .bin b.1.1 (combineLZAux F m0 ms)
        else b.1.1
    have hcomb_eq : combineLZAux F p0 ps =
        match blocks.map stepFn with
        | [] => p0.1
        | t0 :: ts => idemNode t0 ts := by
      conv => lhs; rw [combineLZAux]
    cases hmap : blocks.map stepFn with
    | nil =>
      have h1 : 1 <= (blocks.map stepFn).length := by simp only [List.length_map]; exact hsp.1
      rw [hmap] at h1; simp at h1
    | cons t0 ts =>
      have hcomb_idem : combineLZAux F p0 ps = idemNode t0 ts := by
        rw [hcomb_eq, hmap]
      have hmem_t : forall t, MemL t (t0 :: ts) ->
          ValidTree F t p0.2 /\ treeHeight t <= h + 2 * d := by
        intro t ht
        rw [<- hmap] at ht
        cases List.mem_map.mp ht with | intro b hb =>
        have hbs := hblock_spec b hb.1
        rw [<- hb.2]
        exact And.intro hbs.1 hbs.2.1
      have hyield_map : treeYield t0 ++ treeListYield ts = itemsYield (p0 :: ps) := by
        have goY : forall bs : List (Prod (Prod (FactTree S) S) (List (Prod (FactTree S) S))),
            (forall b, MemL b bs -> treeYield (stepFn b) = itemsYield (b.1 :: b.2)) ->
            match bs.map stepFn with
            | [] => ([] : List S) = itemsYield (bs.flatMap (fun b => b.1 :: b.2))
            | u0 :: us => treeYield u0 ++ treeListYield us = itemsYield (bs.flatMap (fun b => b.1 :: b.2)) := by
          intro bs hys
          induction bs with
          | nil => rfl
          | cons b bs ihbs =>
            simp only [List.map_cons, List.flatMap_cons, itemsYield_append]
            have hb1 := hys b List.mem_cons_self
            cases hmap' : bs.map stepFn with
            | nil =>
              have hnil : bs = [] := List.map_eq_nil_iff.mp hmap'
              subst hnil
              simp only [treeListYield, List.append_nil, List.flatMap_nil, itemsYield]
              exact hb1
            | cons u0 us =>
              have ihv := ihbs (fun b' hm => hys b' (List.mem_cons_of_mem b hm))
              rw [hmap'] at ihv
              change treeYield (stepFn b) ++ (treeYield u0 ++ treeListYield us) = _
              rw [hb1, ihv]
        have hgo := goY blocks (fun b hb => (hblock_spec b hb).2.2)
        rw [hmap] at hgo
        rw [hgo, hsp.2.1]
        rfl
      refine And.intro ?_ (And.intro ?_ ?_)
      . rw [hcomb_idem, hprod_a]
        exact idemNode_valid F hidem_a t0 ts (hmem_t t0 List.mem_cons_self).1
          (fun c hc => (hmem_t c (List.mem_cons_of_mem t0 hc)).1)
      . rw [hcomb_idem]
        have hhi := idemNode_height t0 ts (h + 2 * d) (hmem_t t0 List.mem_cons_self).2
          (fun c hc => (hmem_t c (List.mem_cons_of_mem t0 hc)).2)
        change treeHeight (idemNode t0 ts) <= h + 2 * (d + 1) - 1
        omega
      . rw [hcomb_idem, idemNode_yield]; exact hyield_map

/-- Left-zero tree combiner height bounded by `h + 2 * |E(v)| - 1`. -/
theorem combineLZAux_spec {S : Type} (F : FinSemigroup S) (v : S) (h : Nat)
    (p0 : Prod (FactTree S) S) (ps : List (Prod (FactTree S) S))
    (hitems : forall q, MemL q (p0 :: ps) -> ValidTree F q.1 q.2 /\ treeHeight q.1 <= h /\ InE F v q.2) :
    let t := combineLZAux F p0 ps
    ValidTree F t (itemsProd F ps p0.2) /\
    treeHeight t <= h + 2 * (eList F v).length - 1 /\
    treeYield t = itemsYield (p0 :: ps) := by
  have hcnt := activeCount_le_eList F v ((p0 :: ps).map Prod.snd) (fun z hz => by
    cases List.mem_map.mp hz with | intro q hq =>
    rw [<- hq.2]; exact (hitems q hq.1).2.2)
  exact combineLZAux_spec_aux F v h (eList F v).length ps.length p0 ps (Nat.le_refl _) hcnt hitems

/-- Sharp height recurrence bound for `buildJ`. -/
def hBound (h0 e c : Nat) : Nat :=
  if e = 0 then h0 + c else h0 + (2 * e + 1) * c - 1

/-- Base uniform slack `h0 + 1 <= hBound h0 e c` for `1 <= c`. -/
theorem h0_add_one_le_hBound (h0 e c : Nat) (hc : 1 <= c) : h0 + 1 <= hBound h0 e c := by
  simp only [hBound]
  by_cases he : e = 0
  . simp only [he, ite_true]; omega
  . simp only [he, ite_false]
    have h3 : 3 <= 2 * e + 1 := by omega
    have hmul : 3 <= (2 * e + 1) * c := Nat.le_trans h3 (Nat.le_mul_of_pos_right _ hc)
    omega

/-- Evaluation at `c = 1` when `1 <= e`. -/
theorem hBound_one_of_pos (h0 e : Nat) (he : 1 <= e) : hBound h0 e 1 = h0 + 2 * e := by
  simp only [hBound]
  have hne : Not (e = 0) := Nat.ne_of_gt he
  simp only [hne, ite_false, Nat.mul_one]
  omega

/-- Inductive height step for `hBound` across `2 <= c`. -/
theorem hBound_step (h0 e c : Nat) (hc : 2 <= c) :
    (if e = 0 then hBound h0 e (c - 1) + 1 else hBound h0 e (c - 1) + 2 * e + 1) = hBound h0 e c := by
  by_cases he : e = 0
  . subst he; simp only [hBound, ite_true]; omega
  . simp only [hBound, he, ite_false]
    have h1 : 3 <= 2 * e + 1 := by omega
    have h2 : 1 <= c - 1 := by omega
    let p := (2 * e + 1) * (c - 1)
    have h3 : 3 <= p := Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h2)
    have hmul : (2 * e + 1) * c = p + (2 * e + 1) := by
      have hc' : c = (c - 1) + 1 := by omega
      rw [hc', Nat.mul_succ]
    rw [hmul]
    change h0 + p - 1 + 2 * e + 1 = h0 + (p + (2 * e + 1)) - 1
    omega

/-- Monotonicity of `hBound` in `c`. -/
theorem hBound_mono (h0 e c1 c2 : Nat) (h12 : c1 <= c2) : hBound h0 e c1 <= hBound h0 e c2 := by
  by_cases he : e = 0
  . subst he; simp only [hBound, ite_true]; omega
  . simp only [hBound, he, ite_false]
    have hmul := Nat.mul_le_mul_left (2 * e + 1) h12
    omega

/-- Prefix-tagged list pairing each item with its cumulative product starting from `y`. -/
def tagPref {S : Type} (F : FinSemigroup S) (y : S) :
    List (Prod (FactTree S) S) -> List (Prod (Prod (FactTree S) S) S)
  | [] => []
  | q :: qs => (q, F.mul y q.2) :: tagPref F (F.mul y q.2) qs

/-- Projection of `tagPref` back to the underlying items. -/
theorem tagPref_map_fst {S : Type} (F : FinSemigroup S) (y : S) (ps : List (Prod (FactTree S) S)) :
    (tagPref F y ps).map Prod.fst = ps := by
  induction ps generalizing y with
  | nil => rfl
  | cons q qs ih => simp only [tagPref, List.map_cons, ih]

/-- `tagPref` preserves list length. -/
theorem tagPref_length {S : Type} (F : FinSemigroup S) (y : S) (ps : List (Prod (FactTree S) S)) :
    (tagPref F y ps).length = ps.length := by
  induction ps generalizing y with
  | nil => rfl
  | cons q qs ih => simp only [tagPref, List.length_cons, ih]

/-- Last element of a nonempty list parameterized by head `a` and tail `xs`. -/
def lastWithHead {A : Type} (a : A) : List A -> A
  | [] => a
  | x :: xs => lastWithHead x xs

/-- The last tagged entry carries the full prefix product. -/
theorem tagPref_last_snd {S : Type} (F : FinSemigroup S) (y : S) (p0 : Prod (FactTree S) S)
    (ps : List (Prod (FactTree S) S)) :
    (lastWithHead (p0, y) (tagPref F y ps)).2 = itemsProd F ps y := by
  induction ps generalizing y p0 with
  | nil => rfl
  | cons q qs ih => exact ih (F.mul y q.2) q

/-- Split `p0 :: x1 :: xs` into `(mid, last)` where `x1 :: xs = mid ++ [last]`. -/
def splitLastNE {A : Type} (x1 : A) : List A -> Prod (List A) A
  | [] => ([], x1)
  | x2 :: xs =>
    let r := splitLastNE x2 xs
    (x1 :: r.1, r.2)

/-- Specification of `splitLastNE`. -/
theorem splitLastNE_spec {A : Type} (x1 : A) (xs : List A) :
    let r := splitLastNE x1 xs
    x1 :: xs = r.1 ++ [r.2] /\ r.1.length = xs.length := by
  induction xs generalizing x1 with
  | nil => exact And.intro rfl rfl
  | cons x2 xs ih =>
    have h := ih x2
    simp only [splitLastNE]
    exact And.intro (congrArg (List.cons x1) h.1) (congrArg Nat.succ h.2)

/-- Split at first tagged entry whose `.2` equals `target`. -/
def splitFirstHit {S : Type} (decEq : DecidableEq S) (target : S) :
    List (Prod (Prod (FactTree S) S) S) ->
      Option (Prod (List (Prod (Prod (FactTree S) S) S))
        (Prod (Prod (Prod (FactTree S) S) S) (List (Prod (Prod (FactTree S) S) S))))
  | [] => none
  | (q, v) :: rest =>
    letI := decEq
    if v = target then some ([], ((q, v), rest))
    else match splitFirstHit decEq target rest with
      | none => none
      | some (pre, (hit, post)) => some ((q, v) :: pre, (hit, post))

/-- Specification of `splitFirstHit`. -/
theorem splitFirstHit_spec {S : Type} (decEq : DecidableEq S) (target : S)
    (xs : List (Prod (Prod (FactTree S) S) S)) :
    match splitFirstHit decEq target xs with
    | none => forall e, MemL e xs -> Not (e.2 = target)
    | some (pre, (hit, post)) =>
      xs = pre ++ hit :: post /\ hit.2 = target /\ (forall e, MemL e pre -> Not (e.2 = target)) := by
  letI := decEq
  induction xs with
  | nil => intro e hm; cases hm
  | cons e0 xs ih =>
    cases e0 with | mk q v =>
    simp only [splitFirstHit]
    by_cases hvt : v = target
    . rw [ite_of_pos (v = target) _ _ hvt]
      exact And.intro rfl (And.intro hvt (fun _ hm => by cases hm))
    . rw [ite_of_neg (v = target) _ _ hvt]
      cases hsf : splitFirstHit decEq target xs with
      | none =>
        rw [hsf] at ih
        intro e hm
        cases List.mem_cons.mp hm with
        | inl heq => rw [heq]; exact hvt
        | inr hxs => exact ih e hxs
      | some res =>
        cases res with | mk pre hp => cases hp with | mk hit post =>
        rw [hsf] at ih
        refine And.intro (congrArg (List.cons (q, v)) ih.1) (And.intro ih.2.1 ?_)
        intro e hm
        cases List.mem_cons.mp hm with
        | inl heq => rw [heq]; exact hvt
        | inr hpre => exact ih.2.2 e hpre

/-- Partition tagged list at every entry matching `target` into `(interior, hit)` segments. -/
def collectHits {S : Type} (decEq : DecidableEq S) (target : S)
    (curInt : List (Prod (Prod (FactTree S) S) S)) :
    List (Prod (Prod (FactTree S) S) S) ->
      List (Prod (List (Prod (Prod (FactTree S) S) S)) (Prod (Prod (FactTree S) S) S))
  | [] => []
  | (q, v) :: rest =>
    letI := decEq
    if v = target then
      (curInt, (q, v)) :: collectHits decEq target [] rest
    else
      collectHits decEq target (curInt ++ [(q, v)]) rest

/-- Interior length of each hit-delimited chunk is bounded by total input length. -/
theorem collectHits_length_le {S : Type} (decEq : DecidableEq S) (target : S)
    (curInt xs : List (Prod (Prod (FactTree S) S) S)) :
    forall c, MemL c (collectHits decEq target curInt xs) ->
      c.1.length <= curInt.length + xs.length := by
  letI := decEq
  induction xs generalizing curInt with
  | nil => intro c hc; cases hc
  | cons e0 rest ih =>
    cases e0 with | mk q v =>
    intro c hc
    simp only [collectHits] at hc
    by_cases hvt : v = target
    . rw [ite_of_pos (v = target) _ _ hvt] at hc
      cases List.mem_cons.mp hc with
      | inl heq => rw [heq]; simp
      | inr hrest =>
        have hle := ih [] c hrest
        simp only [List.length_nil, Nat.zero_add] at hle
        simp only [List.length_cons]
        omega
    . rw [ite_of_neg (v = target) _ _ hvt] at hc
      have hle := ih (curInt ++ [(q, v)]) c hc
      simp only [List.length_append, List.length_singleton] at hle
      simp only [List.length_cons]
      omega

/-- Specification of `collectHits` partitioning tagged segments ending at `target`. -/
theorem collectHits_spec {S : Type} (decEq : DecidableEq S) (target : S)
    (curInt xs : List (Prod (Prod (FactTree S) S) S))
    (hcur : forall e, MemL e curInt -> Not (e.2 = target))
    (hne : xs = [] -> curInt = [])
    (hend : forall a rest, xs = a :: rest -> (lastWithHead a rest).2 = target) :
    let chunks := collectHits decEq target curInt xs
    (chunks.flatMap (fun c => c.1 ++ [c.2])) = curInt ++ xs /\
    (Not (xs = []) -> 1 <= chunks.length) /\
    (forall c, MemL c chunks -> c.2.2 = target /\
      (forall e, MemL e c.1 -> Not (e.2 = target) /\ (MemL e xs \/ MemL e curInt))) := by
  letI := decEq
  induction xs generalizing curInt with
  | nil =>
    have hc : curInt = [] := hne rfl
    subst hc
    exact And.intro rfl (And.intro (fun h => False.elim (h rfl)) (fun _ hm => by cases hm))
  | cons e0 rest ih =>
    cases e0 with | mk q v =>
    simp only [collectHits]
    by_cases hvt : v = target
    . rw [ite_of_pos (v = target) _ _ hvt]
      have hsub := ih [] (fun _ hm => by cases hm) (fun _ => rfl)
        (fun a rs hrs => by subst hrs; exact hend (q, v) (a :: rs) rfl)
      refine And.intro ?_ (And.intro (fun _ => by simp) ?_)
      . simp only [List.flatMap_cons]
        rw [hsub.1]
        simp only [List.nil_append, List.append_assoc, List.singleton_append]
      . intro c hc
        cases List.mem_cons.mp hc with
        | inl heq =>
          rw [heq]
          exact And.intro hvt (fun e hm => And.intro (hcur e hm) (Or.inr hm))
        | inr hrest =>
          have hc' := hsub.2.2 c hrest
          refine And.intro hc'.1 ?_
          intro e hm
          have he := hc'.2 e hm
          refine And.intro he.1 ?_
          cases he.2 with
          | inl hmr => exact Or.inl (List.mem_cons_of_mem (q, v) hmr)
          | inr hm0 => cases hm0
    . rw [ite_of_neg (v = target) _ _ hvt]
      have hrest_ne : rest = [] -> False := by
        intro hrnil
        have hl := hend (q, v) rest rfl
        rw [hrnil] at hl
        exact hvt hl
      have hcur' : forall e, MemL e (curInt ++ [(q, v)]) -> Not (e.2 = target) := by
        intro e hm
        cases List.mem_append.mp hm with
        | inl hmc => exact hcur e hmc
        | inr hmq =>
          simp only [List.mem_singleton] at hmq
          rw [hmq]; exact hvt
      have hsub := ih (curInt ++ [(q, v)]) hcur' (fun hrnil => False.elim (hrest_ne hrnil))
        (fun a rs hrs => by subst hrs; exact hend (q, v) (a :: rs) rfl)
      refine And.intro ?_ (And.intro ?_ ?_)
      . rw [hsub.1]; simp only [List.append_assoc, List.singleton_append]
      . intro _; exact hsub.2.1 hrest_ne
      . intro c hc
        have hc' := hsub.2.2 c hc
        refine And.intro hc'.1 ?_
        intro e hm
        have he := hc'.2 e hm
        refine And.intro he.1 ?_
        cases he.2 with
        | inl hmr => exact Or.inl (List.mem_cons_of_mem (q, v) hmr)
        | inr hmapp =>
          cases List.mem_append.mp hmapp with
          | inl hmc => exact Or.inr hmc
          | inr hmq =>
            simp only [List.mem_singleton] at hmq
            rw [hmq]; exact Or.inl List.mem_cons_self

end PNP.DaviaudPT25
