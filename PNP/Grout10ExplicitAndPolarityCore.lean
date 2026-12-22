/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DingK06FiniteFieldRankCore
import PNP.Grout10CongruenceAndReducedCore

/-!
# Reduced Blowup Graphs and Symmetric Congruence Classification (Grout 2010)

Pure Core Lean 4 formalization of Sections 1-3.3 of Jason Grout, *"The minimum rank problem over
finite fields"* (*Electronic Journal of Linear Algebra*, Vol. 20, pp. 691-716, Nov 2010,
`doi:10.13001/1081-3810.1402`), anchored on `PNP.DingK06FiniteFieldRankCore` and
`PNP.Grout10CongruenceAndReducedCore`.

## Main Components

1. **Looped Graphs, Blowups, and Canonical Projective Representatives (`Section 1`):**
   - `LoopedGraph`, `LoopedGraph.simple`, `LoopedGraph.compl`, `LoopedGraph.union`,
     `LoopedGraph.join`, `LoopedGraph.k1`, `LoopedGraphIso`, `CorrespondsLooped`,
     `matToLoopedGraph`, `IsBlowup`, and `isBlowup_iff_partition` (Definitions 1.1-1.4).
   - `allVecs`, `ProjEquiv`, canonical projective representatives `projReps` of `PG(k - 1, q)`,
     `IsProjRepMat`, `canonicalProjMat`, and `reducedGraph` (Definitions 2.7 and 2.10).
   - `lemma2_6_allVecs_iso`, `lemma2_8_proj_bijection`, `lemma2_9_projRepMat_congr_iso`,
     `reducedGraph_projCongr_iso`, and `theorem2_11_minRankLe_iff` (valid for all `k >= 0`).
2. **Symmetric Congruence and Projective Congruence Classification (`Section 2`):**
   - `lemma3_1_block_schur`, `blockH`, `blockHMat`, `symBlockDiag`, and `lemma3_2_sym_block_diag`.
   - Even characteristic (`IsCharTwo`): `lemma3_3_char2_finField_square` (finite fields),
     `corollary3_4_char2_inv_sym` (invertible symmetric matrices), `char2_diag1H_congr_id3`,
     `lemma3_5_char2_zeroDiag_invariant`, counterexample `lemma3_5_fails_gf3`, and
     `lemma3_6_char2_classification`.
   - Odd characteristic (`IsCharOdd`): exact square-counting `nzSquares_length_double`,
     `finField_odd_exists_nonsquare`, `lemma3_7_odd_sum_two_squares`, `odd_aH_congr_diag`,
     `diagLast`, `lemma3_8_odd_inv_sym_congr`, `lemma3_9_det_square_invariant`,
     `lemma3_11_odd_order_projCongr_id`, `lemma3_12_odd_classification`, and
     `theorem3_13_summary`.
-/

set_option autoImplicit false

namespace PNP.Grout10

open PNP.DingK06
open PNP.Hughes06

/-! ## Section 1: Looped Graphs, Blowups, Projective Representatives, and Theorem 2.11 -/

/-- Constant-fiber counting helper on duplicate-free lists: if every element of `xs` maps into
`ys` under `f` and every fiber in `xs` over `y` in `ys` has length `d`, then
`xs.length = d * ys.length`. -/
theorem list_length_eq_mul_of_const_fiber {alpha_T beta_T : Type}
    [DecidableEq alpha_T] [DecidableEq beta_T] (d : Nat) (f : alpha_T -> beta_T) :
    forall (ys : List beta_T) (xs : List alpha_T),
      ys.Nodup ->
      (forall x, Membership.mem xs x -> Membership.mem ys (f x)) ->
      (forall y, Membership.mem ys y ->
        (xs.filter (fun x => decide (f x = y))).length = d) ->
      xs.length = d * ys.length
  | [], xs, _, hmap, _ => by
      cases xs with
      | nil => simp
      | cons x _ => exact False.elim (List.not_mem_nil (hmap x List.mem_cons_self))
  | y :: ys, xs, hnd, hmap, hfib => by
      rw [List.nodup_cons] at hnd
      let xs_y := xs.filter (fun x => decide (f x = y))
      let xs_rest := xs.filter (fun x => decide (Ne (f x) y))
      have hsplit : xs.length = xs_y.length + xs_rest.length := by
        clear hmap hfib hnd
        induction xs with
        | nil => rfl
        | cons x tx ih =>
            dsimp only [xs_y, xs_rest, List.filter]
            by_cases hfx : f x = y
            . have hne : Not (Ne (f x) y) := fun h => h hfx
              rw [decide_eq_true hfx, decide_eq_false hne]
              simp only [List.length_cons]; omega
            . rw [decide_eq_false hfx, decide_eq_true hfx]
              simp only [List.length_cons]; omega
      have hlen_y : xs_y.length = d := hfib y List.mem_cons_self
      have hmap_rest : forall x, Membership.mem xs_rest x -> Membership.mem ys (f x) := by
        intro x hx
        have h1 := List.mem_filter.mp hx
        have hne : Ne (f x) y := of_decide_eq_true h1.2
        rcases List.mem_cons.mp (hmap x h1.1) with heq | hmem
        . exact False.elim (hne heq)
        . exact hmem
      have hfib_rest : forall y', Membership.mem ys y' ->
          (xs_rest.filter (fun x => decide (f x = y'))).length = d := by
        intro y' hy'
        have hne_yy' : Ne y' y := fun h => hnd.1 (by rw [<- h]; exact hy')
        have heq_filt : xs_rest.filter (fun x => decide (f x = y')) =
            xs.filter (fun x => decide (f x = y')) := by
          dsimp only [xs_rest]
          rw [List.filter_filter]
          apply List.filter_congr
          intro x _
          by_cases hfx : f x = y'
          . have hne_xy : Ne (f x) y := fun h => hne_yy' (hfx.symm.trans h)
            rw [decide_eq_true hfx, decide_eq_true hne_xy]; rfl
          . rw [decide_eq_false hfx]; rfl
        rw [heq_filt]
        exact hfib y' (List.mem_cons_of_mem _ hy')
      have ih := list_length_eq_mul_of_const_fiber d f ys xs_rest hnd.2 hmap_rest hfib_rest
      rw [hsplit, hlen_y, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- A finite undirected graph on `Fin n` that may have loops (`adj v v = true`). -/
structure LoopedGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : forall u v, adj u v = adj v u

namespace LoopedGraph

/-- Predicate indicating whether vertex `v` carries a loop in `G`. -/
def hasLoop {n : Nat} (G : LoopedGraph n) (v : Fin n) : Bool :=
  G.adj v v

/-- Simple version `G^` obtained by removing all loops from `G`. -/
def simple {n : Nat} (G : LoopedGraph n) : FinGraph n where
  adj u v := if u = v then false else G.adj u v
  symm u v := by
    by_cases h : u = v
    . subst h; simp only [ite_true]
    . have h' : Ne v u := Ne.symm h
      simp only [h, h', ite_false, G.symm u v]
  loopless u := by simp only [ite_true]

/-- Definition 1.1: Complement `G^c` of a looped graph (reverses edges and loops). -/
def compl {n : Nat} (G : LoopedGraph n) : LoopedGraph n where
  adj u v := !(G.adj u v)
  symm u v := by rw [G.symm u v]

/-- Double complement of a looped graph is the original graph. -/
theorem compl_compl {n : Nat} (G : LoopedGraph n) : G.compl.compl = G := by
  cases G with
  | mk adj symm =>
      dsimp only [compl]; congr; funext u v; exact Bool.not_not (adj u v)

/-- Definition 1.1: Disjoint union `G union H` of two looped graphs. -/
def union {m n : Nat} (G : LoopedGraph m) (H : LoopedGraph n) : LoopedGraph (m + n) where
  adj i j :=
    if hi : i.val < m then
      if hj : j.val < m then G.adj (Fin.mk i.val hi) (Fin.mk j.val hj) else false
    else
      if hj : j.val < m then false
      else H.adj (Fin.mk (i.val - m) (by omega)) (Fin.mk (j.val - m) (by omega))
  symm i j := by
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp only [hi, hj, dite_true, dite_false]
    . exact G.symm _ _
    . exact H.symm _ _

/-- Definition 1.1: Join `G vee H` of two looped graphs. -/
def join {m n : Nat} (G : LoopedGraph m) (H : LoopedGraph n) : LoopedGraph (m + n) where
  adj i j :=
    if hi : i.val < m then
      if hj : j.val < m then G.adj (Fin.mk i.val hi) (Fin.mk j.val hj) else true
    else
      if hj : j.val < m then true
      else H.adj (Fin.mk (i.val - m) (by omega)) (Fin.mk (j.val - m) (by omega))
  symm i j := by
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp only [hi, hj, dite_true, dite_false]
    . exact G.symm _ _
    . exact H.symm _ _

/-- Isolated nonlooped vertex `K_1`. -/
def k1 : LoopedGraph 1 where
  adj _ _ := false
  symm _ _ := rfl

/-- Definition 1.2: Simple complete graph `K_n` (all vertices nonlooped). -/
def completeSimple (n : Nat) : LoopedGraph n where
  adj u v := decide (Ne u v)
  symm u v := by
    by_cases h : u = v
    . subst h
      have hn : Not (Ne u u) := fun hc => hc rfl
      rw [decide_eq_false hn]
    . have h' : Ne v u := Ne.symm h
      rw [decide_eq_true h, decide_eq_true h']

/-- Count of looped vertices in `G`. -/
def loopedCount {n : Nat} (G : LoopedGraph n) : Nat :=
  ((List.finRange n).filter (fun v => G.hasLoop v)).length

/-- Count of nonlooped vertices in `G`. -/
def nonloopedCount {n : Nat} (G : LoopedGraph n) : Nat :=
  ((List.finRange n).filter (fun v => !(G.hasLoop v))).length

/-- Looped and nonlooped vertex counts partition all `n` vertices. -/
theorem loopedCount_add_nonloopedCount {n : Nat} (G : LoopedGraph n) :
    G.loopedCount + G.nonloopedCount = n := by
  have haux : forall L : List (Fin n),
      (L.filter (fun v => G.hasLoop v)).length + (L.filter (fun v => !(G.hasLoop v))).length =
        L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
        dsimp only [List.filter]
        cases G.hasLoop x <;> simp only [Bool.not_false, Bool.not_true, List.length_cons] <;> omega
  have h := haux (List.finRange n)
  rw [List.length_finRange] at h
  exact h

/-- Looped degree of vertex `v` in `G` (counting a loop at `v` as `+1`, per Corollary 4.9). -/
def deg {n : Nat} (G : LoopedGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Degrees in `G` and `G.compl` sum to the number of vertices `n`. -/
theorem deg_add_compl_deg {n : Nat} (G : LoopedGraph n) (v : Fin n) :
    G.deg v + G.compl.deg v = n := by
  have haux : forall L : List (Fin n),
      (L.filter (fun u => G.adj v u)).length + (L.filter (fun u => !(G.adj v u))).length =
        L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
        dsimp only [List.filter]
        cases G.adj v x <;> simp only [Bool.not_false, Bool.not_true, List.length_cons] <;> omega
  have h := haux (List.finRange n)
  rw [List.length_finRange] at h
  exact h

end LoopedGraph

/-- Isomorphism between looped graphs preserving both edges and loops. -/
structure LoopedGraphIso {m n : Nat} (G : LoopedGraph m) (H : LoopedGraph n) where
  toFun : Fin m -> Fin n
  invFun : Fin n -> Fin m
  left_inv : forall u, invFun (toFun u) = u
  right_inv : forall v, toFun (invFun v) = v
  map_adj : forall u v, H.adj (toFun u) (toFun v) = G.adj u v

/-- Reflexivity of `LoopedGraphIso`. -/
def loopedGraphIsoRefl {n : Nat} (G : LoopedGraph n) : LoopedGraphIso G G where
  toFun u := u
  invFun u := u
  left_inv _ := rfl
  right_inv _ := rfl
  map_adj _ _ := rfl

/-- Symmetry of `LoopedGraphIso`. -/
def loopedGraphIsoSymm {m n : Nat} {G : LoopedGraph m} {H : LoopedGraph n}
    (e : LoopedGraphIso G H) : LoopedGraphIso H G where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_adj u v := by
    have h := e.map_adj (e.invFun u) (e.invFun v)
    rw [e.right_inv, e.right_inv] at h
    exact h.symm

/-- Transitivity of `LoopedGraphIso`. -/
def loopedGraphIsoTrans {m n p : Nat} {G : LoopedGraph m} {H : LoopedGraph n} {J : LoopedGraph p}
    (e1 : LoopedGraphIso G H) (e2 : LoopedGraphIso H J) : LoopedGraphIso G J where
  toFun u := e2.toFun (e1.toFun u)
  invFun w := e1.invFun (e2.invFun w)
  left_inv u := by rw [e2.left_inv, e1.left_inv]
  right_inv w := by rw [e1.right_inv, e2.right_inv]
  map_adj u v := by rw [e2.map_adj, e1.map_adj]

/-- Isomorphic looped graphs have equal looped-vertex counts. -/
theorem loopedGraphIso_loopedCount {m n : Nat} {G : LoopedGraph m} {H : LoopedGraph n}
    (e : LoopedGraphIso G H) : G.loopedCount = H.loopedCount := by
  let LG := (List.finRange m).filter (fun v => G.hasLoop v)
  let LH := (List.finRange n).filter (fun v => H.hasLoop v)
  have h1 : LG.length <= LH.length := by
    have hnd : (LG.map e.toFun).Nodup :=
      nodup_map_of_inj (fun a b h => by rw [<- e.left_inv a, <- e.left_inv b, h])
        (nodup_filter _ (List.nodup_finRange m))
    have hsub : forall y, Membership.mem (LG.map e.toFun) y -> Membership.mem LH y := by
      intro y hy
      let (Exists.intro x (And.intro hx hxy)) := List.mem_map.mp hy
      subst hxy
      have hxf := (List.mem_filter.mp hx).2
      apply List.mem_filter.mpr
      refine And.intro (List.mem_finRange _) ?_
      dsimp only [LoopedGraph.hasLoop] at hxf |-
      rw [e.map_adj, hxf]
    have hle := length_le_of_nodup_subset hnd hsub
    rw [List.length_map] at hle
    exact hle
  have h2 : LH.length <= LG.length := by
    have e' := loopedGraphIsoSymm e
    have hnd : (LH.map e'.toFun).Nodup :=
      nodup_map_of_inj (fun a b h => by rw [<- e'.left_inv a, <- e'.left_inv b, h])
        (nodup_filter _ (List.nodup_finRange n))
    have hsub : forall y, Membership.mem (LH.map e'.toFun) y -> Membership.mem LG y := by
      intro y hy
      let (Exists.intro x (And.intro hx hxy)) := List.mem_map.mp hy
      subst hxy
      have hxf := (List.mem_filter.mp hx).2
      apply List.mem_filter.mpr
      refine And.intro (List.mem_finRange _) ?_
      dsimp only [LoopedGraph.hasLoop] at hxf |-
      rw [e'.map_adj, hxf]
    have hle := length_le_of_nodup_subset hnd hsub
    rw [List.length_map] at hle
    exact hle
  exact Nat.le_antisymm h1 h2

/-- Isomorphic looped graphs have equal nonlooped-vertex counts. -/
theorem loopedGraphIso_nonloopedCount {m n : Nat} {G : LoopedGraph m} {H : LoopedGraph n}
    (e : LoopedGraphIso G H) : G.nonloopedCount = H.nonloopedCount := by
  have heq_mn : m = n := by
    have h1 : m <= n := by
      have hnd := nodup_map_of_inj (f := e.toFun)
        (fun a b h => by rw [<- e.left_inv a, <- e.left_inv b, h]) (List.nodup_finRange m)
      have hle := length_le_of_nodup_subset hnd (fun _ _ => List.mem_finRange _)
      rw [List.length_map, List.length_finRange, List.length_finRange] at hle; exact hle
    have h2 : n <= m := by
      have hnd := nodup_map_of_inj (f := e.invFun)
        (fun a b h => by rw [<- e.right_inv a, <- e.right_inv b, h]) (List.nodup_finRange n)
      have hle := length_le_of_nodup_subset hnd (fun _ _ => List.mem_finRange _)
      rw [List.length_map, List.length_finRange, List.length_finRange] at hle; exact hle
    omega
  have hl := loopedGraphIso_loopedCount e
  have hG := G.loopedCount_add_nonloopedCount
  have hH := H.loopedCount_add_nonloopedCount
  omega

/-- A symmetric matrix `M` corresponds to a looped graph `G` iff `M i j = 0 <-> G.adj i j = false`
for all `i, j` (including diagonal loops). -/
def CorrespondsLooped {F : Type} (K : FieldOps F) {n : Nat} (M : Mat F n n)
    (G : LoopedGraph n) : Prop :=
  IsSymmetric M /\ forall i j : Fin n, M i j = K.zero <-> G.adj i j = false

/-- Computable looped graph corresponding to a symmetric matrix `M`. -/
def matToLoopedGraph {F : Type} (K : FieldOps F) {n : Nat} (M : Mat F n n)
    (hsym : IsSymmetric M) : LoopedGraph n where
  adj i j := letI := K.decEq; decide (Ne (M i j) K.zero)
  symm i j := by letI := K.decEq; simp only [hsym i j]

/-- `matToLoopedGraph K M hsym` satisfies `CorrespondsLooped K M`. -/
theorem correspondsLooped_matToLoopedGraph {F : Type} (K : FieldOps F) {n : Nat}
    (M : Mat F n n) (hsym : IsSymmetric M) :
    CorrespondsLooped K M (matToLoopedGraph K M hsym) := by
  refine And.intro hsym (fun i j => ?_)
  dsimp only [matToLoopedGraph]
  letI := K.decEq
  by_cases h : M i j = K.zero
  . have hn : Not (Ne (M i j) K.zero) := fun hc => hc h
    rw [decide_eq_false hn]; exact Iff.intro (fun _ => rfl) (fun _ => h)
  . rw [decide_eq_true h]
    exact Iff.intro (fun hz => False.elim (h hz)) (fun hf => by cases hf)

/-- Nonzero entry iff adjacency in `matToLoopedGraph`. -/
theorem matToLoopedGraph_adj_true_iff {F : Type} (K : FieldOps F) {n : Nat}
    (M : Mat F n n) (hsym : IsSymmetric M) (i j : Fin n) :
    (matToLoopedGraph K M hsym).adj i j = true <-> Ne (M i j) K.zero := by
  dsimp only [matToLoopedGraph]
  letI := K.decEq
  exact decide_eq_true_iff

/-- Any matrix corresponding to a looped graph `G` represents its simple version `G.simple`. -/
theorem represents_simple_of_correspondsLooped {F : Type} (K : FieldOps F) {n : Nat}
    {M : Mat F n n} {G : LoopedGraph n} (h : CorrespondsLooped K M G) :
    Represents K M G.simple := by
  refine And.intro h.1 (fun i j hne => ?_)
  dsimp only [LoopedGraph.simple]
  simp only [hne, ite_false]
  exact h.2 i j

/-- Definition 1.4: Simple graph `H` is a blowup of looped graph `G` iff there is a vertex map
`f : Fin m -> Fin n` such that distinct vertices `u, v` are adjacent in `H` iff `G.adj (f u) (f v)`. -/
def IsBlowup {m n : Nat} (H : FinGraph m) (G : LoopedGraph n) : Prop :=
  exists f : Fin m -> Fin n, forall u v : Fin m, Ne u v -> H.adj u v = G.adj (f u) (f v)

/-- Explicit partition characterization matching Definition 1.4: nonlooped fibers are independent,
looped fibers are cliques, and distinct fibers inherit adjacency from `G`. -/
theorem isBlowup_iff_partition {m n : Nat} (H : FinGraph m) (G : LoopedGraph n) :
    IsBlowup H G <->
      exists f : Fin m -> Fin n,
        (forall i : Fin n, G.hasLoop i = false ->
          forall u v : Fin m, f u = i -> f v = i -> H.adj u v = false) /\
        (forall i : Fin n, G.hasLoop i = true ->
          forall u v : Fin m, Ne u v -> f u = i -> f v = i -> H.adj u v = true) /\
        (forall u v : Fin m, Ne (f u) (f v) -> H.adj u v = G.adj (f u) (f v)) := by
  constructor
  . intro (Exists.intro f hf)
    refine Exists.intro f (And.intro ?_ (And.intro ?_ ?_))
    . intro i hnl u v hu hv
      by_cases huv : u = v
      . subst huv; exact H.loopless u
      . rw [hf u v huv, hu, hv]; exact hnl
    . intro i hl u v huv hu hv
      rw [hf u v huv, hu, hv]; exact hl
    . intro u v hne
      exact hf u v (fun h => hne (congrArg f h))
  . intro (Exists.intro f (And.intro hind (And.intro hclq hcross)))
    refine Exists.intro f (fun u v huv => ?_)
    by_cases hfeq : f u = f v
    . cases hl : G.hasLoop (f u) with
      | false =>
          rw [hind (f u) hl u v rfl hfeq.symm]
          rw [<- hfeq]; exact hl.symm
      | true =>
          rw [hclq (f u) hl u v huv rfl hfeq.symm]
          rw [<- hfeq]; exact hl.symm
    . exact hcross u v hfeq

/-- `IsBlowup` is invariant under simple-graph isomorphism on the left. -/
theorem isBlowup_iso_left {m1 m2 n : Nat} {H1 : FinGraph m1} {H2 : FinGraph m2}
    {G : LoopedGraph n} (e : FinGraphIso H1 H2) (hb : IsBlowup H1 G) : IsBlowup H2 G := by
  let (Exists.intro f hf) := hb
  refine Exists.intro (fun x => f (e.invFun x)) (fun u v huv => ?_)
  have hne : Ne (e.invFun u) (e.invFun v) := fun h =>
    huv (by rw [<- e.right_inv u, <- e.right_inv v, h])
  have hadj := e.map_adj (e.invFun u) (e.invFun v)
  rw [e.right_inv, e.right_inv] at hadj
  rw [hadj, hf _ _ hne]

/-- `IsBlowup` is invariant under looped-graph isomorphism on the right. -/
theorem isBlowup_iso_right {m n1 n2 : Nat} {H : FinGraph m} {G1 : LoopedGraph n1}
    {G2 : LoopedGraph n2} (e : LoopedGraphIso G1 G2) (hb : IsBlowup H G1) : IsBlowup H G2 := by
  let (Exists.intro f hf) := hb
  refine Exists.intro (fun x => e.toFun (f x)) (fun u v huv => ?_)
  rw [e.map_adj, hf u v huv]

/-- Adding `K_1` on the right preserves looped-graph isomorphism. -/
def loopedGraphIsoUnionK1 {n1 n2 : Nat} {G1 : LoopedGraph n1} {G2 : LoopedGraph n2}
    (e : LoopedGraphIso G1 G2) :
    LoopedGraphIso (LoopedGraph.union G1 LoopedGraph.k1) (LoopedGraph.union G2 LoopedGraph.k1) where
  toFun i :=
    if hi : i.val < n1 then Fin.mk (e.toFun (Fin.mk i.val hi)).val (Nat.lt_succ_of_lt (e.toFun _).isLt)
    else Fin.mk n2 (Nat.lt_succ_self n2)
  invFun j :=
    if hj : j.val < n2 then Fin.mk (e.invFun (Fin.mk j.val hj)).val (Nat.lt_succ_of_lt (e.invFun _).isLt)
    else Fin.mk n1 (Nat.lt_succ_self n1)
  left_inv i := by
    by_cases hi : i.val < n1
    . simp only [hi, dite_true, (e.toFun (Fin.mk i.val hi)).isLt, Fin.eta, e.left_inv]
    . have hnot : Not (n2 < n2) := Nat.lt_irrefl n2
      simp only [hi, hnot, dite_false]
      apply Fin.ext; dsimp only; omega
  right_inv j := by
    by_cases hj : j.val < n2
    . simp only [hj, dite_true, (e.invFun (Fin.mk j.val hj)).isLt, Fin.eta, e.right_inv]
    . have hnot : Not (n1 < n1) := Nat.lt_irrefl n1
      simp only [hj, hnot, dite_false]
      apply Fin.ext; dsimp only; omega
  map_adj u v := by
    dsimp only [LoopedGraph.union, LoopedGraph.k1]
    by_cases hu : u.val < n1 <;> by_cases hv : v.val < n1
    . simp only [hu, hv, dite_true, (e.toFun _).isLt, Fin.eta, e.map_adj]
    . have hnot : Not (n2 < n2) := Nat.lt_irrefl n2
      simp only [hu, hv, hnot, dite_true, dite_false, (e.toFun _).isLt]
    . have hnot : Not (n2 < n2) := Nat.lt_irrefl n2
      simp only [hu, hv, hnot, dite_true, dite_false, (e.toFun _).isLt]
    . have hnot : Not (n2 < n2) := Nat.lt_irrefl n2
      simp only [hu, hv, hnot, dite_false]

/-- Bilinear form left-scaling linearity. -/
theorem quadForm_scale_left {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (c : F) (u v : Fin k -> F) :
    quadForm K B (vecScale K c u) v = K.mul c (quadForm K B u v) := by
  dsimp only [quadForm, vecScale]
  rw [sumFin_mul_left]
  apply sumFin_congr K; intro i
  rw [sumFin_mul_left]
  exact sumFin_congr K (fun j => K.mul_assoc c (u i) (K.mul (B i j) (v j)))

/-- Bilinear form right-scaling linearity. -/
theorem quadForm_scale_right {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (c : F) (u v : Fin k -> F) :
    quadForm K B u (vecScale K c v) = K.mul c (quadForm K B u v) := by
  dsimp only [quadForm, vecScale]
  rw [sumFin_mul_left]
  apply sumFin_congr K; intro i
  rw [sumFin_mul_left]
  apply sumFin_congr K; intro j
  rw [<- K.mul_assoc (B i j) c (v j), K.mul_comm (B i j) c, K.mul_assoc c (B i j) (v j),
    <- K.mul_assoc (u i) c, K.mul_comm (u i) c, K.mul_assoc c (u i)]

/-- Symmetry of `quadForm K B` when `B` is symmetric. -/
theorem quadForm_symm {F : Type} (K : FieldOps F) {k : Nat} {B : Mat F k k}
    (hsym : IsSymmetric B) (u v : Fin k -> F) :
    quadForm K B u v = quadForm K B v u := by
  dsimp only [quadForm]
  rw [sumFin_swap]
  apply sumFin_congr K; intro j
  apply sumFin_congr K; intro i
  rw [hsym i j, <- K.mul_assoc (u i), K.mul_comm (u i) (B j i), K.mul_assoc,
    K.mul_comm (u i) (v j), <- K.mul_assoc, K.mul_comm (B j i) (v j), K.mul_assoc]

/-- Left zero vector evaluates to zero in `quadForm`. -/
theorem quadForm_zero_left {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k) (v : Fin k -> F) :
    quadForm K B (vecZero K k) v = K.zero := by
  dsimp only [quadForm, vecZero]
  exact sumFin_eq_zero K k _ (fun _ => sumFin_eq_zero K k _ (fun _ => K.zero_mul _))

/-- Right zero vector evaluates to zero in `quadForm`. -/
theorem quadForm_zero_right {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k) (u : Fin k -> F) :
    quadForm K B u (vecZero K k) = K.zero := by
  dsimp only [quadForm, vecZero]
  exact sumFin_eq_zero K k _ (fun _ => sumFin_eq_zero K k _ (fun _ => by
    rw [K.mul_zero, K.mul_zero]))

/-- Congruence identity for `quadForm`: `u^t (C^t B C) v = (C u)^t B (C v)`. -/
theorem quadForm_congr {F : Type} (K : FieldOps F) {k m : Nat} (B : Mat F m m)
    (C : Mat F m k) (u v : Fin k -> F) :
    quadForm K (matMul K (matTranspose C) (matMul K B C)) u v =
      quadForm K B (matVecMul K C u) (matVecMul K C v) := by
  dsimp only [quadForm, matMul, matTranspose, matVecMul]
  have hL : sumFin K k (fun i => sumFin K k (fun j =>
      K.mul (u i) (K.mul (sumFin K m (fun r => K.mul (C r i)
        (sumFin K m (fun s => K.mul (B r s) (C s j))))) (v j)))) =
      sumFin K m (fun r => sumFin K m (fun s =>
        K.mul (sumFin K k (fun i => K.mul (C r i) (u i)))
          (K.mul (B r s) (sumFin K k (fun j => K.mul (C s j) (v j)))))) := by
    have h1 : forall i j : Fin k,
        K.mul (u i) (K.mul (sumFin K m (fun r => K.mul (C r i)
          (sumFin K m (fun s => K.mul (B r s) (C s j))))) (v j)) =
        sumFin K m (fun r => sumFin K m (fun s =>
          K.mul (K.mul (C r i) (u i)) (K.mul (B r s) (K.mul (C s j) (v j))))) := by
      intro i j
      rw [sumFin_mul_right, sumFin_mul_left]
      apply sumFin_congr K; intro r
      rw [K.mul_assoc (C r i), sumFin_mul_right, sumFin_mul_left, sumFin_mul_left]
      apply sumFin_congr K; intro s
      rw [K.mul_assoc (B r s) (C s j) (v j), <- K.mul_assoc (u i) (C r i),
        K.mul_comm (u i) (C r i)]
    have h2 : sumFin K k (fun i => sumFin K k (fun j =>
        K.mul (u i) (K.mul (sumFin K m (fun r => K.mul (C r i)
          (sumFin K m (fun s => K.mul (B r s) (C s j))))) (v j)))) =
        sumFin K k (fun i => sumFin K k (fun j =>
          sumFin K m (fun r => sumFin K m (fun s =>
            K.mul (K.mul (C r i) (u i)) (K.mul (B r s) (K.mul (C s j) (v j))))))) :=
      sumFin_congr K (fun i => sumFin_congr K (fun j => h1 i j))
    rw [h2]
    have h3 : sumFin K k (fun i => sumFin K k (fun j =>
        sumFin K m (fun r => sumFin K m (fun s =>
          K.mul (K.mul (C r i) (u i)) (K.mul (B r s) (K.mul (C s j) (v j))))))) =
        sumFin K m (fun r => sumFin K k (fun i => sumFin K m (fun s => sumFin K k (fun j =>
          K.mul (K.mul (C r i) (u i)) (K.mul (B r s) (K.mul (C s j) (v j))))))) := by
      have ha : forall i : Fin k,
          sumFin K k (fun j => sumFin K m (fun r => sumFin K m (fun s =>
            K.mul (K.mul (C r i) (u i)) (K.mul (B r s) (K.mul (C s j) (v j)))))) =
          sumFin K m (fun r => sumFin K m (fun s => sumFin K k (fun j =>
            K.mul (K.mul (C r i) (u i)) (K.mul (B r s) (K.mul (C s j) (v j)))))) := by
        intro i; rw [sumFin_swap]; apply sumFin_congr K; intro r; rw [sumFin_swap]
      rw [sumFin_congr K ha, sumFin_swap]
    rw [h3]
    apply sumFin_congr K; intro r
    rw [sumFin_swap]
    apply sumFin_congr K; intro s
    have hb : forall i : Fin k,
        sumFin K k (fun j => K.mul (K.mul (C r i) (u i)) (K.mul (B r s) (K.mul (C s j) (v j)))) =
        K.mul (K.mul (C r i) (u i)) (K.mul (B r s) (sumFin K k (fun j => K.mul (C s j) (v j)))) := by
      intro i; rw [<- sumFin_mul_left, <- sumFin_mul_left]
    rw [sumFin_congr K hb, <- sumFin_mul_right]
  exact hL

/-- Prepend a scalar `a` to a length-`k` vector. -/
def vecCons {F : Type} {k : Nat} (a : F) (v : Fin k -> F) : Fin (k + 1) -> F :=
  fun i => if h : i.val = 0 then a else v (Fin.mk (i.val - 1) (by omega))

/-- Head coordinate of a nonempty vector. -/
def vecHead {F : Type} {k : Nat} (v : Fin (k + 1) -> F) : F :=
  v (Fin.mk 0 (Nat.succ_pos k))

/-- Tail coordinates of a nonempty vector. -/
def vecTail {F : Type} {k : Nat} (v : Fin (k + 1) -> F) : Fin k -> F :=
  fun i => v i.succ

/-- `vecHead (vecCons a v) = a`. -/
theorem vecHead_vecCons {F : Type} {k : Nat} (a : F) (v : Fin k -> F) :
    vecHead (vecCons a v) = a := rfl

/-- `vecTail (vecCons a v) = v`. -/
theorem vecTail_vecCons {F : Type} {k : Nat} (a : F) (v : Fin k -> F) :
    vecTail (vecCons a v) = v := by
  funext i; dsimp only [vecTail, vecCons, Fin.succ]
  have h : Ne (i.val + 1) 0 := by omega
  simp only [h, dite_false]
  exact congrArg v (Fin.ext (by dsimp only; omega))

/-- `vecCons (vecHead v) (vecTail v) = v`. -/
theorem vecCons_head_tail {F : Type} {k : Nat} (v : Fin (k + 1) -> F) :
    vecCons (vecHead v) (vecTail v) = v := by
  funext i; dsimp only [vecCons, vecHead, vecTail]
  by_cases h : i.val = 0
  . simp only [h, dite_true]; exact congrArg v (Fin.ext h.symm)
  . simp only [h, dite_false]
    exact congrArg v (Fin.ext (by dsimp only [Fin.succ]; omega))

/-- `vecCons` is injective in both arguments. -/
theorem vecCons_inj {F : Type} {k : Nat} {a b : F} {u v : Fin k -> F}
    (h : vecCons a u = vecCons b v) : a = b /\ u = v := by
  have h1 := congrArg vecHead h
  have h2 := congrArg vecTail h
  rw [vecHead_vecCons, vecHead_vecCons] at h1
  rw [vecTail_vecCons, vecTail_vecCons] at h2
  exact And.intro h1 h2

/-- Scalar multiplication distributes over `vecCons`. -/
theorem vecScale_vecCons {F : Type} (K : FieldOps F) {k : Nat} (c a : F) (v : Fin k -> F) :
    vecScale K c (vecCons a v) = vecCons (K.mul c a) (vecScale K c v) := by
  funext i; dsimp only [vecScale, vecCons]
  by_cases h : i.val = 0 <;> simp only [h, dite_true, dite_false]

/-- Every finite field has at least `2` elements (`0` and `1`). -/
theorem finField_card_ge_two {F : Type} (K : FinField F) : 2 <= K.elems.length := by
  letI := K.decEq
  have hnd : ([K.zero, K.one] : List F).Nodup :=
    List.nodup_cons.mpr (And.intro (fun hm => K.zero_ne_one (List.mem_singleton.mp hm))
      (nodup_singleton K.one))
  have hle := length_le_of_nodup_subset hnd (fun x _ => K.mem_elems x)
  exact hle

/-- Canonical duplicate-free list of all `q^k` vectors in `F_q^k`. -/
def allVecs {F : Type} (K : FinField F) : (k : Nat) -> List (Fin k -> F)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 => K.elems.flatMap (fun a => (allVecs K k).map (vecCons a))

/-- `allVecs K k` has length `q^k`. -/
theorem allVecs_length {F : Type} (K : FinField F) :
    forall k : Nat, (allVecs K k).length = K.elems.length ^ k
  | 0 => rfl
  | k + 1 => by
      dsimp only [allVecs]
      have hfm : forall (L : List F),
          (L.flatMap (fun a => (allVecs K k).map (vecCons a))).length =
            L.length * (allVecs K k).length := by
        intro L
        induction L with
        | nil => simp
        | cons a as ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, ih,
              List.length_cons, Nat.succ_mul, Nat.add_comm]
      rw [hfm, allVecs_length K k, Nat.pow_succ, Nat.mul_comm]

/-- Every vector in `Fin k -> F` appears in `allVecs K k`. -/
theorem mem_allVecs {F : Type} (K : FinField F) :
    forall (k : Nat) (v : Fin k -> F), Membership.mem (allVecs K k) v
  | 0, v => by
      dsimp only [allVecs]
      have hv : v = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
      rw [hv]; exact List.mem_cons_self
  | k + 1, v => by
      dsimp only [allVecs]
      rw [List.mem_flatMap]
      refine Exists.intro (vecHead v) (And.intro (K.mem_elems _) ?_)
      rw [List.mem_map]
      exact Exists.intro (vecTail v) (And.intro (mem_allVecs K k _) (vecCons_head_tail v))

/-- `allVecs K k` is duplicate-free. -/
theorem nodup_allVecs {F : Type} (K : FinField F) :
    forall k : Nat, (allVecs K k).Nodup
  | 0 => nodup_singleton _
  | k + 1 => by
      dsimp only [allVecs]
      have ih := nodup_allVecs K k
      have haux : forall (L : List F), L.Nodup ->
          (L.flatMap (fun a => (allVecs K k).map (vecCons a))).Nodup := by
        intro L
        induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a as ihl =>
            intro hnd
            rw [List.nodup_cons] at hnd
            rw [List.flatMap_cons]
            refine List.nodup_append.mpr (And.intro
              (nodup_map_of_inj (fun _ _ h => (vecCons_inj h).2) ih)
              (And.intro (ihl hnd.2) (fun u hu v hv heq => ?_)))
            subst heq
            let (Exists.intro u' (And.intro _ hu')) := List.mem_map.mp hu
            let (Exists.intro b (And.intro hb hv')) := List.mem_flatMap.mp hv
            let (Exists.intro v' (And.intro _ hv'')) := List.mem_map.mp hv'
            have hab := (vecCons_inj (hu'.trans hv''.symm)).1
            exact hnd.1 (by rw [hab]; exact hb)
      exact haux K.elems K.elems_nodup

/-- Definition 2.7: Projective equivalence of nonzero vectors `u = c * v` (`c /= 0`). -/
def ProjEquiv {F : Type} (K : FieldOps F) {k : Nat} (u v : Fin k -> F) : Prop :=
  Ne u (vecZero K k) /\ Ne v (vecZero K k) /\ exists c : F, Ne c K.zero /\ u = vecScale K c v

/-- Projective equivalence is reflexive on nonzero vectors. -/
theorem projEquiv_refl {F : Type} (K : FieldOps F) {k : Nat} {v : Fin k -> F}
    (hv : Ne v (vecZero K k)) : ProjEquiv K v v :=
  And.intro hv (And.intro hv (Exists.intro K.one (And.intro (Ne.symm K.zero_ne_one)
    (funext (fun i => (K.one_mul (v i)).symm)))))

/-- Projective equivalence is symmetric. -/
theorem projEquiv_symm {F : Type} (K : FieldOps F) {k : Nat} {u v : Fin k -> F}
    (h : ProjEquiv K u v) : ProjEquiv K v u := by
  let (And.intro hu (And.intro hv (Exists.intro c (And.intro hc heq)))) := h
  refine And.intro hv (And.intro hu (Exists.intro (K.inv c) (And.intro (field_inv_ne_zero K hc) ?_)))
  funext i; rw [heq]; dsimp only [vecScale]; rw [<- K.mul_assoc, K.inv_mul hc, K.one_mul]

/-- Projective equivalence is transitive. -/
theorem projEquiv_trans {F : Type} (K : FieldOps F) {k : Nat} {u v w : Fin k -> F}
    (h1 : ProjEquiv K u v) (h2 : ProjEquiv K v w) : ProjEquiv K u w := by
  let (And.intro hu (And.intro _ (Exists.intro c1 (And.intro hc1 heq1)))) := h1
  let (And.intro _ (And.intro hw (Exists.intro c2 (And.intro hc2 heq2)))) := h2
  refine And.intro hu (And.intro hw (Exists.intro (K.mul c1 c2) (And.intro (K.mul_ne_zero hc1 hc2) ?_)))
  funext i; rw [heq1, heq2]; dsimp only [vecScale]; rw [K.mul_assoc]

/-- Lemma 2.8 (Grout 2010): Over any field `K`, an invertible `k x k` matrix `C` induces a
well-defined bijection on projective equivalence classes of `F^k \ {0}`. -/
theorem lemma2_8_proj_bijection {F : Type} (K : FieldOps F) {k : Nat}
    {C : Mat F k k} (hC : IsInvertible K C) :
    (forall u v, ProjEquiv K u v -> ProjEquiv K (matVecMul K C u) (matVecMul K C v)) /\
    (forall u v, Ne u (vecZero K k) -> Ne v (vecZero K k) ->
      ProjEquiv K (matVecMul K C u) (matVecMul K C v) -> ProjEquiv K u v) /\
    (forall w, Ne w (vecZero K k) ->
      exists u, Ne u (vecZero K k) /\ ProjEquiv K (matVecMul K C u) w) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro u v (And.intro hu (And.intro hv (Exists.intro c (And.intro hc heq))))
    refine And.intro (matVecMul_ne_zero_of_isInvertible K hC hu)
      (And.intro (matVecMul_ne_zero_of_isInvertible K hC hv)
        (Exists.intro c (And.intro hc ?_)))
    rw [heq, matVecMul_scale]
  . intro u v hu hv (And.intro _ (And.intro _ (Exists.intro c (And.intro hc heq))))
    refine And.intro hu (And.intro hv (Exists.intro c (And.intro hc ?_)))
    rw [<- matVecMul_scale] at heq
    exact matVecMul_inj_of_isInvertible K hC heq
  . intro w hw
    let (Exists.intro Cinv (And.intro hCCinv hCinvC)) := hC
    have hCinv : IsInvertible K Cinv := Exists.intro C (And.intro hCinvC hCCinv)
    refine Exists.intro (matVecMul K Cinv w)
      (And.intro (matVecMul_ne_zero_of_isInvertible K hCinv hw) ?_)
    rw [<- matVecMul_mul, hCCinv, matVecMul_id]
    exact projEquiv_refl K hw

/-- Canonical list of projective representatives in `PG(k - 1, q)` (each having leading nonzero
coordinate equal to `1`). -/
def projReps {F : Type} (K : FinField F) : (k : Nat) -> List (Fin k -> F)
  | 0 => []
  | k + 1 => (allVecs K k).map (vecCons K.one) ++ (projReps K k).map (vecCons K.zero)

/-- Recursive length formula for `projReps`: `|PG(k, q)| = q^k + |PG(k - 1, q)|`. -/
theorem projReps_length_succ {F : Type} (K : FinField F) (k : Nat) :
    (projReps K (k + 1)).length = K.elems.length ^ k + (projReps K k).length := by
  dsimp only [projReps]
  rw [List.length_append, List.length_map, List.length_map, allVecs_length]

/-- Exact projective count identity: `(q - 1) * |PG(k - 1, q)| = q^k - 1` for all `k >= 0`. -/
theorem projReps_length_mul {F : Type} (K : FinField F) :
    forall k : Nat, (K.elems.length - 1) * (projReps K k).length = K.elems.length ^ k - 1
  | 0 => by simp [projReps]
  | k + 1 => by
      have hq2 : 2 <= K.elems.length := finField_card_ge_two K
      have hpow : 1 <= K.elems.length ^ k := Nat.one_le_pow k _ (by omega)
      rw [projReps_length_succ, Nat.mul_add, projReps_length_mul K k]
      have hmul : (K.elems.length - 1) * K.elems.length ^ k =
          K.elems.length ^ (k + 1) - K.elems.length ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (K.elems.length ^ k) K.elems.length]
        have hsub : (K.elems.length - 1) * K.elems.length ^ k + K.elems.length ^ k =
            K.elems.length * K.elems.length ^ k := by
          have h1 := Nat.add_mul (K.elems.length - 1) 1 (K.elems.length ^ k)
          rw [Nat.one_mul, show K.elems.length - 1 + 1 = K.elems.length by omega] at h1
          exact h1.symm
        omega
      have hle : K.elems.length ^ k <= K.elems.length ^ (k + 1) := by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega

/-- Every canonical projective representative is nonzero. -/
theorem projReps_ne_zero {F : Type} (K : FinField F) :
    forall {k : Nat} {v : Fin k -> F}, Membership.mem (projReps K k) v ->
      Ne v (vecZero K.toFieldOps k)
  | 0, _, h => False.elim (List.not_mem_nil h)
  | k + 1, v, h => by
      dsimp only [projReps] at h
      rcases List.mem_append.mp h with h1 | h2
      . let (Exists.intro u (And.intro _ hu)) := List.mem_map.mp h1
        intro hz
        have hhd := congrArg vecHead (hu.trans hz)
        rw [vecHead_vecCons] at hhd
        exact K.zero_ne_one hhd.symm
      . let (Exists.intro u (And.intro hu_mem hu)) := List.mem_map.mp h2
        intro hz
        have htl := congrArg vecTail (hu.trans hz)
        rw [vecTail_vecCons] at htl
        exact projReps_ne_zero K hu_mem htl

/-- `projReps K k` is duplicate-free. -/
theorem projReps_nodup {F : Type} (K : FinField F) :
    forall k : Nat, (projReps K k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      dsimp only [projReps]
      refine List.nodup_append.mpr (And.intro
        (nodup_map_of_inj (fun _ _ h => (vecCons_inj h).2) (nodup_allVecs K k))
        (And.intro
          (nodup_map_of_inj (fun _ _ h => (vecCons_inj h).2) (projReps_nodup K k))
          (fun u hu v hv heq => ?_)))
      subst heq
      let (Exists.intro _ (And.intro _ hu')) := List.mem_map.mp hu
      let (Exists.intro _ (And.intro _ hv')) := List.mem_map.mp hv
      exact K.zero_ne_one (vecCons_inj (hu'.trans hv'.symm)).1.symm

/-- Distinct members of `projReps K k` are never projectively equivalent. -/
theorem projReps_projEquiv_eq {F : Type} (K : FinField F) :
    forall {k : Nat} {u v : Fin k -> F},
      Membership.mem (projReps K k) u -> Membership.mem (projReps K k) v ->
      ProjEquiv K.toFieldOps u v -> u = v
  | 0, _, _, hu, _, _ => False.elim (List.not_mem_nil hu)
  | k + 1, u, v, hu, hv, (And.intro _ (And.intro _ (Exists.intro c (And.intro hc heq)))) => by
      dsimp only [projReps] at hu hv
      rcases List.mem_append.mp hu with hu1 | hu2 <;>
        rcases List.mem_append.mp hv with hv1 | hv2
      . let (Exists.intro u' (And.intro _ hu')) := List.mem_map.mp hu1
        let (Exists.intro v' (And.intro _ hv')) := List.mem_map.mp hv1
        rw [<- hu', <- hv', vecScale_vecCons] at heq
        have hc1 : K.one = K.mul c K.one := (vecCons_inj heq).1
        rw [K.mul_one] at hc1
        rw [<- hu', <- hv', heq, <- hc1, K.mul_one]
        congr 1; funext i; dsimp only [vecScale]; rw [K.one_mul]
      . let (Exists.intro u' (And.intro _ hu')) := List.mem_map.mp hu1
        let (Exists.intro v' (And.intro _ hv')) := List.mem_map.mp hv2
        rw [<- hu', <- hv', vecScale_vecCons] at heq
        have h10 : K.one = K.mul c K.zero := (vecCons_inj heq).1
        rw [K.mul_zero] at h10
        exact False.elim (K.zero_ne_one h10.symm)
      . let (Exists.intro u' (And.intro _ hu')) := List.mem_map.mp hu2
        let (Exists.intro v' (And.intro _ hv')) := List.mem_map.mp hv1
        rw [<- hu', <- hv', vecScale_vecCons] at heq
        have h0c : K.zero = K.mul c K.one := (vecCons_inj heq).1
        rw [K.mul_one] at h0c
        exact False.elim (hc h0c.symm)
      . let (Exists.intro u' (And.intro hu'_mem hu')) := List.mem_map.mp hu2
        let (Exists.intro v' (And.intro hv'_mem hv')) := List.mem_map.mp hv2
        rw [<- hu', <- hv', vecScale_vecCons] at heq
        have htl := (vecCons_inj heq).2
        have hp : ProjEquiv K.toFieldOps u' v' :=
          And.intro (projReps_ne_zero K hu'_mem)
            (And.intro (projReps_ne_zero K hv'_mem) (Exists.intro c (And.intro hc htl)))
        have heq' := projReps_projEquiv_eq K hu'_mem hv'_mem hp
        rw [<- hu', <- hv', heq']

/-- Every nonzero vector in `F_q^k` is projectively equivalent to some member of `projReps K k`. -/
theorem projReps_exists_rep {F : Type} (K : FinField F) :
    forall {k : Nat} (v : Fin k -> F), Ne v (vecZero K.toFieldOps k) ->
      exists r, Membership.mem (projReps K k) r /\ ProjEquiv K.toFieldOps v r
  | 0, v, hv =>
      False.elim (hv (funext (fun i => Fin.elim0 i)))
  | k + 1, v, hv => by
      letI := K.decEq
      by_cases ha : vecHead v = K.zero
      . have htl_nz : Ne (vecTail v) (vecZero K.toFieldOps k) := by
          intro htz
          apply hv
          rw [<- vecCons_head_tail v, ha, htz]
          funext i; dsimp only [vecCons, vecZero]
          by_cases h0 : i.val = 0 <;> simp only [h0, dite_true, dite_false]
        let (Exists.intro r' (And.intro hr'_mem (And.intro _ (And.intro _ (Exists.intro c (And.intro hc hce)))))) :=
          projReps_exists_rep K (vecTail v) htl_nz
        refine Exists.intro (vecCons K.zero r') (And.intro ?_ ?_)
        . dsimp only [projReps]
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr (Exists.intro r' (And.intro hr'_mem rfl))))
        . refine And.intro hv (And.intro ?_ (Exists.intro c (And.intro hc ?_)))
          . exact projReps_ne_zero K (List.mem_append.mpr
              (Or.inr (List.mem_map.mpr (Exists.intro r' (And.intro hr'_mem rfl)))))
          . rw [vecScale_vecCons, K.mul_zero, <- hce, <- ha, vecCons_head_tail]
      . let a := vecHead v
        let r' := vecScale K.toFieldOps (K.inv a) (vecTail v)
        refine Exists.intro (vecCons K.one r') (And.intro ?_ ?_)
        . dsimp only [projReps]
          exact List.mem_append.mpr
            (Or.inl (List.mem_map.mpr (Exists.intro r' (And.intro (mem_allVecs K k r') rfl))))
        . refine And.intro hv (And.intro ?_ (Exists.intro a (And.intro ha ?_)))
          . exact projReps_ne_zero K (List.mem_append.mpr
              (Or.inl (List.mem_map.mpr (Exists.intro r' (And.intro (mem_allVecs K k r') rfl)))))
          . rw [vecScale_vecCons, K.mul_one]
            have hsc : vecScale K.toFieldOps a r' = vecTail v := by
              funext i; dsimp only [r', vecScale]
              rw [<- K.mul_assoc, K.mul_inv a ha, K.one_mul]
            rw [hsc]; exact (vecCons_head_tail v).symm

/-- Predicate characterizing a `k x m` matrix whose columns form one representative from each
projective equivalence class of `F_q^k \ {0}`. -/
def IsProjRepMat {F : Type} (K : FinField F) {k m : Nat} (U : Mat F k m) : Prop :=
  (forall j : Fin m, Ne (colVec U j) (vecZero K.toFieldOps k)) /\
  (forall i j : Fin m, ProjEquiv K.toFieldOps (colVec U i) (colVec U j) -> i = j) /\
  (forall v : Fin k -> F, Ne v (vecZero K.toFieldOps k) ->
    exists j : Fin m, ProjEquiv K.toFieldOps v (colVec U j))

/-- Canonical matrix `U` whose columns are `projReps K k`. -/
def canonicalProjMat {F : Type} (K : FinField F) (k : Nat) : Mat F k (projReps K k).length :=
  fun i j => (projReps K k).get j i

/-- `canonicalProjMat K k` satisfies `IsProjRepMat K`. -/
theorem canonicalProjMat_isProjRepMat {F : Type} (K : FinField F) (k : Nat) :
    IsProjRepMat K (canonicalProjMat K k) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro j; exact projReps_ne_zero K (List.get_mem (projReps K k) j)
  . intro i j hp
    have heq := projReps_projEquiv_eq K (List.get_mem _ i) (List.get_mem _ j) hp
    exact nodup_get_inj (projReps_nodup K k) heq
  . intro v hv
    let (Exists.intro r (And.intro hrmem hrp)) := projReps_exists_rep K v hv
    let (Exists.intro j hj) := List.mem_iff_get.mp hrmem
    exact Exists.intro j (by rw [<- hj] at hrp; exact hrp)

/-- Definition 2.10: The canonical reduced looped graph corresponding to `U^t B U` for an invertible
symmetric matrix `B`. -/
def reducedGraph {F : Type} (K : FinField F) {k : Nat} (B : Mat F k k)
    (hsym : IsSymmetric B) : LoopedGraph (projReps K k).length :=
  matToLoopedGraph K.toFieldOps
    (matMul K.toFieldOps (matTranspose (canonicalProjMat K k))
      (matMul K.toFieldOps B (canonicalProjMat K k)))
    (isSymmetric_congr K.toFieldOps hsym (canonicalProjMat K k))

/-- Lemma 2.6 (Grout 2010): Using the matrix `U` of all vectors in `F_q^k`, `U^t B U` and
`U^t (C^t B C) U` correspond to isomorphic looped graphs for invertible `C`. -/
theorem lemma2_6_allVecs_iso {F : Type} (K : FinField F) {k : Nat}
    (B C : Mat F k k) (hsym : IsSymmetric B) (hC : IsInvertible K.toFieldOps C) :
    let U : Mat F k (allVecs K k).length := fun i j => (allVecs K k).get j i
    Nonempty (LoopedGraphIso
      (matToLoopedGraph K.toFieldOps
        (matMul K.toFieldOps (matTranspose U) (matMul K.toFieldOps B U))
        (isSymmetric_congr K.toFieldOps hsym U))
      (matToLoopedGraph K.toFieldOps
        (matMul K.toFieldOps (matTranspose U)
          (matMul K.toFieldOps (matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B C)) U))
        (isSymmetric_congr K.toFieldOps (isSymmetric_congr K.toFieldOps hsym C) U))) := by
  intro U
  let (Exists.intro Cinv (And.intro hCCinv hCinvC)) := hC
  have hex_to : forall j : Fin (allVecs K k).length,
      exists i : Fin (allVecs K k).length,
        (allVecs K k).get i = matVecMul K.toFieldOps Cinv ((allVecs K k).get j) := by
    intro j
    exact List.mem_iff_get.mp (mem_allVecs K k _)
  have hex_inv : forall i : Fin (allVecs K k).length,
      exists j : Fin (allVecs K k).length,
        (allVecs K k).get j = matVecMul K.toFieldOps C ((allVecs K k).get i) := by
    intro i
    exact List.mem_iff_get.mp (mem_allVecs K k _)
  let f : Fin (allVecs K k).length -> Fin (allVecs K k).length :=
    fun j => Classical.choose (hex_to j)
  let g : Fin (allVecs K k).length -> Fin (allVecs K k).length :=
    fun i => Classical.choose (hex_inv i)
  have hf : forall j, (allVecs K k).get (f j) = matVecMul K.toFieldOps Cinv ((allVecs K k).get j) :=
    fun j => Classical.choose_spec (hex_to j)
  have hg : forall i, (allVecs K k).get (g i) = matVecMul K.toFieldOps C ((allVecs K k).get i) :=
    fun i => Classical.choose_spec (hex_inv i)
  refine Nonempty.intro {
    toFun := f
    invFun := g
    left_inv := fun j => by
      apply nodup_get_inj (nodup_allVecs K k)
      rw [hg, hf, <- matVecMul_mul, hCCinv, matVecMul_id]
    right_inv := fun i => by
      apply nodup_get_inj (nodup_allVecs K k)
      rw [hf, hg, <- matVecMul_mul, hCinvC, matVecMul_id]
    map_adj := fun u v => by
      dsimp only [matToLoopedGraph]
      letI := K.decEq
      rw [congr_entry_eq_quadForm, congr_entry_eq_quadForm, quadForm_congr]
      have hcu : matVecMul K.toFieldOps C (colVec U (f u)) = colVec U u := by
        have h1 : colVec U (f u) = matVecMul K.toFieldOps Cinv (colVec U u) := hf u
        rw [h1, <- matVecMul_mul, hCCinv, matVecMul_id]
      have hcv : matVecMul K.toFieldOps C (colVec U (f v)) = colVec U v := by
        have h1 : colVec U (f v) = matVecMul K.toFieldOps Cinv (colVec U v) := hf v
        rw [h1, <- matVecMul_mul, hCCinv, matVecMul_id]
      rw [hcu, hcv]
  }

/-- Master isomorphism lemma for projective representative matrices: for any two `IsProjRepMat`
matrices `U1, U2`, symmetric `B`, nonzero scalar `d`, and invertible `C`, the looped graphs of
`U1^t B U1` and `U2^t (d * C^t B C) U2` are isomorphic. -/
theorem projRepMat_projCongr_iso {F : Type} (K : FinField F) {k m1 m2 : Nat}
    {U1 : Mat F k m1} {U2 : Mat F k m2}
    (hU1 : IsProjRepMat K U1) (hU2 : IsProjRepMat K U2)
    {B : Mat F k k} (hsym : IsSymmetric B) {d : F} (hd : Ne d K.zero)
    {C : Mat F k k} (hC : IsInvertible K.toFieldOps C) :
    Nonempty (LoopedGraphIso
      (matToLoopedGraph K.toFieldOps
        (matMul K.toFieldOps (matTranspose U1) (matMul K.toFieldOps B U1))
        (isSymmetric_congr K.toFieldOps hsym U1))
      (matToLoopedGraph K.toFieldOps
        (matMul K.toFieldOps (matTranspose U2)
          (matMul K.toFieldOps
            (matScale K.toFieldOps d (matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B C)))
            U2))
        (isSymmetric_congr K.toFieldOps
          (isSymmetric_scale K.toFieldOps d (isSymmetric_congr K.toFieldOps hsym C)) U2))) := by
  let (Exists.intro Cinv (And.intro hCCinv hCinvC)) := hC
  have hCinv : IsInvertible K.toFieldOps Cinv := Exists.intro C (And.intro hCinvC hCCinv)
  have hex_to : forall i : Fin m1,
      exists j : Fin m2, ProjEquiv K.toFieldOps (matVecMul K.toFieldOps Cinv (colVec U1 i)) (colVec U2 j) :=
    fun i => hU2.2.2 _ (matVecMul_ne_zero_of_isInvertible K.toFieldOps hCinv (hU1.1 i))
  have hex_inv : forall j : Fin m2,
      exists i : Fin m1, ProjEquiv K.toFieldOps (matVecMul K.toFieldOps C (colVec U2 j)) (colVec U1 i) :=
    fun j => hU1.2.2 _ (matVecMul_ne_zero_of_isInvertible K.toFieldOps hC (hU2.1 j))
  let f : Fin m1 -> Fin m2 := fun i => Classical.choose (hex_to i)
  let g : Fin m2 -> Fin m1 := fun j => Classical.choose (hex_inv j)
  have hf : forall i, ProjEquiv K.toFieldOps (matVecMul K.toFieldOps Cinv (colVec U1 i)) (colVec U2 (f i)) :=
    fun i => Classical.choose_spec (hex_to i)
  have hg : forall j, ProjEquiv K.toFieldOps (matVecMul K.toFieldOps C (colVec U2 j)) (colVec U1 (g j)) :=
    fun j => Classical.choose_spec (hex_inv j)
  have hbijC := (lemma2_8_proj_bijection K.toFieldOps hC).1
  have hbijCinv := (lemma2_8_proj_bijection K.toFieldOps hCinv).1
  refine Nonempty.intro {
    toFun := f
    invFun := g
    left_inv := fun i => by
      have h1 := hbijC _ _ (hf i)
      rw [<- matVecMul_mul, hCCinv, matVecMul_id] at h1
      exact (hU1.2.1 i (g (f i)) (projEquiv_trans K.toFieldOps h1 (hg (f i)))).symm
    right_inv := fun j => by
      have h1 := hbijCinv _ _ (hg j)
      rw [<- matVecMul_mul, hCinvC, matVecMul_id] at h1
      exact (hU2.2.1 j (f (g j)) (projEquiv_trans K.toFieldOps h1 (hf (g j)))).symm
    map_adj := fun u v => by
      dsimp only [matToLoopedGraph]
      letI := K.decEq
      have hu := hbijC _ _ (hf u)
      have hv := hbijC _ _ (hf v)
      rw [<- matVecMul_mul, hCCinv, matVecMul_id] at hu hv
      let (And.intro _ (And.intro _ (Exists.intro cu (And.intro hcu hequ)))) := hu
      let (And.intro _ (And.intro _ (Exists.intro cv (And.intro hcv heqv)))) := hv
      rw [congr_entry_eq_quadForm, congr_entry_eq_quadForm]
      have hsc : quadForm K.toFieldOps
          (matScale K.toFieldOps d (matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B C)))
          (colVec U2 (f u)) (colVec U2 (f v)) =
          K.mul d (quadForm K.toFieldOps B
            (matVecMul K.toFieldOps C (colVec U2 (f u)))
            (matVecMul K.toFieldOps C (colVec U2 (f v)))) := by
        rw [<- quadForm_congr]
        dsimp only [quadForm, matScale]
        rw [sumFin_mul_left]
        apply sumFin_congr K.toFieldOps; intro a
        rw [sumFin_mul_left]
        apply sumFin_congr K.toFieldOps; intro b
        rw [K.mul_assoc d, <- K.mul_assoc (colVec U2 (f u) a) d, K.mul_comm (colVec U2 (f u) a) d,
          K.mul_assoc d]
      rw [hsc, hequ, heqv, quadForm_scale_left, quadForm_scale_right]
      let q := quadForm K.toFieldOps B
        (matVecMul K.toFieldOps C (colVec U2 (f u)))
        (matVecMul K.toFieldOps C (colVec U2 (f v)))
      by_cases hq : q = K.zero
      . have h1 : Not (Ne (K.mul d q) K.zero) := fun hc => hc (by rw [hq, K.mul_zero])
        have h2 : Not (Ne (K.mul cu (K.mul cv q)) K.zero) :=
          fun hc => hc (by rw [hq, K.mul_zero, K.mul_zero])
        rw [decide_eq_false h1, decide_eq_false h2]
      . have h1 : Ne (K.mul d q) K.zero := K.mul_ne_zero hd hq
        have h2 : Ne (K.mul cu (K.mul cv q)) K.zero := K.mul_ne_zero hcu (K.mul_ne_zero hcv hq)
        rw [decide_eq_true h1, decide_eq_true h2]
  }

/-- Lemma 2.9 (Grout 2010): For any projective representative matrix `U`, symmetric `B`, and
invertible `C`, `U^t B U` and `U^t (C^t B C) U` correspond to isomorphic looped graphs. -/
theorem lemma2_9_projRepMat_congr_iso {F : Type} (K : FinField F) {k m : Nat}
    {U : Mat F k m} (hU : IsProjRepMat K U)
    {B C : Mat F k k} (hsym : IsSymmetric B) (hC : IsInvertible K.toFieldOps C) :
    Nonempty (LoopedGraphIso
      (matToLoopedGraph K.toFieldOps
        (matMul K.toFieldOps (matTranspose U) (matMul K.toFieldOps B U))
        (isSymmetric_congr K.toFieldOps hsym U))
      (matToLoopedGraph K.toFieldOps
        (matMul K.toFieldOps (matTranspose U)
          (matMul K.toFieldOps (matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B C)) U))
        (isSymmetric_congr K.toFieldOps (isSymmetric_congr K.toFieldOps hsym C) U))) := by
  have h := projRepMat_projCongr_iso K hU hU hsym (Ne.symm K.zero_ne_one) hC
  have hsc : matScale K.toFieldOps K.one
      (matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B C)) =
      matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B C) := by
    funext i j; dsimp only [matScale]; exact K.one_mul _
  simpa only [hsc] using h

/-- Changing projective representatives preserves the looped graph up to isomorphism. -/
theorem projRepMat_change_iso {F : Type} (K : FinField F) {k m1 m2 : Nat}
    {U1 : Mat F k m1} {U2 : Mat F k m2}
    (hU1 : IsProjRepMat K U1) (hU2 : IsProjRepMat K U2)
    {B : Mat F k k} (hsym : IsSymmetric B) :
    Nonempty (LoopedGraphIso
      (matToLoopedGraph K.toFieldOps
        (matMul K.toFieldOps (matTranspose U1) (matMul K.toFieldOps B U1))
        (isSymmetric_congr K.toFieldOps hsym U1))
      (matToLoopedGraph K.toFieldOps
        (matMul K.toFieldOps (matTranspose U2) (matMul K.toFieldOps B U2))
        (isSymmetric_congr K.toFieldOps hsym U2))) := by
  have h := projRepMat_projCongr_iso K hU1 hU2 hsym (Ne.symm K.zero_ne_one)
    (isInvertible_id K.toFieldOps k)
  have hsc : matScale K.toFieldOps K.one
      (matMul K.toFieldOps (matTranspose (matId K.toFieldOps k))
        (matMul K.toFieldOps B (matId K.toFieldOps k))) = B := by
    rw [matTranspose_id, matId_mul, matMul_id]
    funext i j; dsimp only [matScale]; exact K.one_mul _
  simpa only [hsc] using h

/-- Projectively congruent symmetric matrices produce isomorphic `reducedGraph`s. -/
theorem reducedGraph_projCongr_iso {F : Type} (K : FinField F) {k : Nat}
    {B1 B2 : Mat F k k} (h1 : IsSymmetric B1) (h2 : IsSymmetric B2)
    (hproj : IsProjCongruent K.toFieldOps B1 B2) :
    Nonempty (LoopedGraphIso (reducedGraph K B1 h1) (reducedGraph K B2 h2)) := by
  let (Exists.intro d (Exists.intro C (And.intro hd (And.intro hC hEq)))) := hproj
  have h := projRepMat_projCongr_iso K (canonicalProjMat_isProjRepMat K k)
    (canonicalProjMat_isProjRepMat K k) h1 hd hC
  dsimp only [reducedGraph]
  simpa only [<- hEq] using h

/-- Theorem 2.11 (Grout 2010, valid for all `k >= 0` including `k = 0`): a simple graph `G` has
`mr(F_q, G) <= k` iff `G` is a blowup of `reducedGraph K B union K_1` for some invertible
symmetric `k x k` matrix `B`. -/
theorem theorem2_11_minRankLe_iff {F : Type} (K : FinField F) {n : Nat}
    (G : FinGraph n) (k : Nat) :
    MinRankLe K.toFieldOps G k <->
      exists (B : Mat F k k) (hsym : IsSymmetric B),
        IsInvertible K.toFieldOps B /\
        IsBlowup G (LoopedGraph.union (reducedGraph K B hsym) LoopedGraph.k1) := by
  constructor
  . intro (Exists.intro M (And.intro hrk hrep))
    let (Exists.intro B (Exists.intro U (And.intro hBsym (And.intro hBinv hM)))) :=
      (corollary2_4_rank_le_iff K.toFieldOps M hrep.1 k).mp hrk
    refine Exists.intro B (Exists.intro hBsym (And.intro hBinv ?_))
    letI := decEqVec K.toFieldOps (m := k)
    let m := (projReps K k).length
    have hrep_map : forall v : Fin n,
        Ne (colVec U v) (vecZero K.toFieldOps k) ->
        exists j : Fin m, ProjEquiv K.toFieldOps (colVec U v) (colVec (canonicalProjMat K k) j) :=
      fun v hv => (canonicalProjMat_isProjRepMat K k).2.2 (colVec U v) hv
    let f : Fin n -> Fin (m + 1) := fun v =>
      if hv : colVec U v = vecZero K.toFieldOps k then
        Fin.mk m (Nat.lt_succ_self m)
      else
        Fin.mk (Classical.choose (hrep_map v hv)).val
          (Nat.lt_succ_of_lt (Classical.choose (hrep_map v hv)).isLt)
    refine Exists.intro f (fun u v huv => ?_)
    have hMuv : M u v = quadForm K.toFieldOps B (colVec U u) (colVec U v) := by
      rw [hM, congr_entry_eq_quadForm]
    by_cases hu : colVec U u = vecZero K.toFieldOps k
    . have hz : M u v = K.zero := by rw [hMuv, hu, quadForm_zero_left]
      have hG : G.adj u v = false := (hrep.2 u v huv).mp hz
      have hfu : f u = Fin.mk m (Nat.lt_succ_self m) := by dsimp only [f]; simp only [hu, dite_true]
      rw [hG, hfu]
      dsimp only [LoopedGraph.union, LoopedGraph.k1, m]
      have hnot : Not ((projReps K k).length < (projReps K k).length) := Nat.lt_irrefl _
      by_cases hfv : (f v).val < (projReps K k).length
      . simp only [hnot, hfv, dite_true, dite_false]
      . simp only [hnot, hfv, dite_false]
    . by_cases hv : colVec U v = vecZero K.toFieldOps k
      . have hz : M u v = K.zero := by rw [hMuv, hv, quadForm_zero_right]
        have hG : G.adj u v = false := (hrep.2 u v huv).mp hz
        have hfv : f v = Fin.mk m (Nat.lt_succ_self m) := by dsimp only [f]; simp only [hv, dite_true]
        rw [hG, hfv]
        dsimp only [LoopedGraph.union, LoopedGraph.k1, m]
        have hnot : Not ((projReps K k).length < (projReps K k).length) := Nat.lt_irrefl _
        by_cases hfu : (f u).val < (projReps K k).length
        . simp only [hnot, hfu, dite_true, dite_false]
        . simp only [hnot, hfu, dite_false]
      . let ju := Classical.choose (hrep_map u hu)
        let jv := Classical.choose (hrep_map v hv)
        have hju : ProjEquiv K.toFieldOps (colVec U u) (colVec (canonicalProjMat K k) ju) :=
          Classical.choose_spec (hrep_map u hu)
        have hjv : ProjEquiv K.toFieldOps (colVec U v) (colVec (canonicalProjMat K k) jv) :=
          Classical.choose_spec (hrep_map v hv)
        let (And.intro _ (And.intro _ (Exists.intro cu (And.intro hcu hequ)))) := hju
        let (And.intro _ (And.intro _ (Exists.intro cv (And.intro hcv heqv)))) := hjv
        have hfu_eq : f u = Fin.mk ju.val (Nat.lt_succ_of_lt ju.isLt) := by
          dsimp only [f]; simp only [hu, dite_false]; rfl
        have hfv_eq : f v = Fin.mk jv.val (Nat.lt_succ_of_lt jv.isLt) := by
          dsimp only [f]; simp only [hv, dite_false]; rfl
        rw [hfu_eq, hfv_eq]
        dsimp only [LoopedGraph.union]
        have hju_lt : ju.val < (projReps K k).length := ju.isLt
        have hjv_lt : jv.val < (projReps K k).length := jv.isLt
        simp only [hju_lt, hjv_lt, dite_true, Fin.eta]
        dsimp only [reducedGraph, matToLoopedGraph]
        letI := K.decEq
        rw [congr_entry_eq_quadForm]
        have hmul_eq : M u v = K.mul cu (K.mul cv
            (quadForm K.toFieldOps B
              (colVec (canonicalProjMat K k) ju)
              (colVec (canonicalProjMat K k) jv))) := by
          rw [hMuv, hequ, heqv, quadForm_scale_left, quadForm_scale_right]
        by_cases hq : quadForm K.toFieldOps B
            (colVec (canonicalProjMat K k) ju) (colVec (canonicalProjMat K k) jv) = K.zero
        . have hMz : M u v = K.zero := by rw [hmul_eq, hq, K.mul_zero, K.mul_zero]
          have hnq : Not (Ne (quadForm K.toFieldOps B
              (colVec (canonicalProjMat K k) ju) (colVec (canonicalProjMat K k) jv)) K.zero) :=
            fun hc => hc hq
          rw [(hrep.2 u v huv).mp hMz]
          exact (decide_eq_false hnq).symm
        . have hMnz : Ne (M u v) K.zero := by
            rw [hmul_eq]; exact K.mul_ne_zero hcu (K.mul_ne_zero hcv hq)
          rw [(represents_adj_true_iff hrep huv).mp hMnz]
          exact (decide_eq_true hq).symm
  . intro (Exists.intro B (Exists.intro hBsym (And.intro hBinv (Exists.intro f hf))))
    let m := (projReps K k).length
    let U : Mat F k n := fun i v =>
      if hv : (f v).val < m then canonicalProjMat K k i (Fin.mk (f v).val hv) else K.zero
    let M : Mat F n n := matMul K.toFieldOps (matTranspose U) (matMul K.toFieldOps B U)
    refine Exists.intro M (And.intro ?_ (And.intro (isSymmetric_congr K.toFieldOps hBsym U) ?_))
    . exact Nat.le_trans (matRank_congr_le K.toFieldOps B U) (matRank_le_cols K.toFieldOps B)
    . intro u v huv
      rw [hf u v huv]
      dsimp only [M]
      rw [congr_entry_eq_quadForm]
      dsimp only [LoopedGraph.union, LoopedGraph.k1]
      by_cases hu : (f u).val < (projReps K k).length
      . by_cases hv : (f v).val < (projReps K k).length
        . simp only [hu, hv, dite_true]
          have hcu : colVec U u = colVec (canonicalProjMat K k) (Fin.mk (f u).val hu) := by
            funext i; dsimp only [colVec, U, m]; simp only [hu, dite_true]
          have hcv : colVec U v = colVec (canonicalProjMat K k) (Fin.mk (f v).val hv) := by
            funext i; dsimp only [colVec, U, m]; simp only [hv, dite_true]
          rw [hcu, hcv]
          have hcl := (correspondsLooped_matToLoopedGraph K.toFieldOps _
            (isSymmetric_congr K.toFieldOps hBsym (canonicalProjMat K k))).2
            (Fin.mk (f u).val hu) (Fin.mk (f v).val hv)
          rw [congr_entry_eq_quadForm] at hcl
          exact hcl
        . simp only [hu, hv, dite_true, dite_false]
          have hcv : colVec U v = vecZero K.toFieldOps k := by
            funext i; dsimp only [colVec, U, vecZero, m]; simp only [hv, dite_false]
          rw [hcv, quadForm_zero_right]
          exact Iff.intro (fun _ => trivial) (fun _ => rfl)
      . have hcu : colVec U u = vecZero K.toFieldOps k := by
          funext i; dsimp only [colVec, U, vecZero, m]; simp only [hu, dite_false]
        rw [hcu, quadForm_zero_left]
        by_cases hv : (f v).val < (projReps K k).length
        . simp only [hu, hv, dite_true, dite_false]
        . simp only [hu, hv, dite_false]

/-! ## Section 2: Congruence Classification of Symmetric Matrices Over Finite Fields (Section 3) -/

/-- Reindex a square matrix across an equality of dimensions `h : m = n`. -/
def matCast {F : Type} {m n : Nat} (h : m = n) (A : Mat F m m) : Mat F n n :=
  fun i j => A (Fin.mk i.val (by omega)) (Fin.mk j.val (by omega))

/-- `matCast` preserves symmetry. -/
theorem isSymmetric_matCast {F : Type} {m n : Nat} (h : m = n) {A : Mat F m m}
    (hsym : IsSymmetric A) : IsSymmetric (matCast h A) := by
  subst h; exact hsym

/-- `matCast` preserves invertibility. -/
theorem isInvertible_matCast {F : Type} (K : FieldOps F) {m n : Nat} (h : m = n)
    {A : Mat F m m} (hinv : IsInvertible K A) : IsInvertible K (matCast h A) := by
  subst h; exact hinv

/-- `matCast` preserves congruence. -/
theorem isCongruent_matCast {F : Type} (K : FieldOps F) {m n : Nat} (h : m = n)
    {A B : Mat F m m} (hc : IsCongruent K A B) : IsCongruent K (matCast h A) (matCast h B) := by
  subst h; exact hc

/-- `matCast` preserves determinant. -/
theorem matDet_matCast {F : Type} (K : FieldOps F) {m n : Nat} (h : m = n) (A : Mat F m m) :
    matDet K (matCast h A) = matDet K A := by
  subst h; rfl

/-- Congruence respects `matBlockDiag` on both blocks. -/
theorem isCongruent_blockDiag {F : Type} (K : FieldOps F) {m n : Nat}
    {A1 A2 : Mat F m m} {B1 B2 : Mat F n n}
    (hA : IsCongruent K A1 A2) (hB : IsCongruent K B1 B2) :
    IsCongruent K (matBlockDiag K A1 B1) (matBlockDiag K A2 B2) := by
  let (Exists.intro C1 (And.intro hC1 hEq1)) := hA
  let (Exists.intro C2 (And.intro hC2 hEq2)) := hB
  refine Exists.intro (matBlockDiag K C1 C2) (And.intro (isInvertible_blockDiag K hC1 hC2) ?_)
  have htr : matTranspose (matBlockDiag K C1 C2) =
      matBlockDiag K (matTranspose C1) (matTranspose C2) := by
    funext i j; dsimp only [matTranspose, matBlockDiag]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp only [hi, hj, dite_true, dite_false]
  rw [htr, matMul_blockDiag, matMul_blockDiag, <- hEq1, <- hEq2]

/-- Permutation matrix associated with a function `e : Fin n -> Fin n`. -/
def permMat {F : Type} (K : FieldOps F) {n : Nat} (e : Fin n -> Fin n) : Mat F n n :=
  fun i j => if i = e j then K.one else K.zero

/-- Any bijection on `Fin n` induces a congruence `A ~ (fun i j => A (e i) (e j))`. -/
theorem isCongruent_perm {F : Type} (K : FieldOps F) {n : Nat} (A : Mat F n n)
    (e eInv : Fin n -> Fin n) (hl : forall i, eInv (e i) = i) (hr : forall j, e (eInv j) = j) :
    IsCongruent K A (fun i j => A (e i) (e j)) := by
  refine Exists.intro (permMat K e) (And.intro ?_ ?_)
  . refine Exists.intro (permMat K eInv) (And.intro ?_ ?_)
    . funext i j; dsimp only [matMul, permMat, matId]
      rw [sumFin_single K (eInv i)]
      . simp only [hr i, ite_true, K.one_mul]
        by_cases hij : i = j
        . subst hij; simp only [ite_true]
        . have hne : Ne (eInv i) (eInv j) := fun h =>
            hij (by rw [<- hr i, <- hr j, h])
          simp only [hij, hne, ite_false]
      . intro r hrne
        have hne : Ne i (e r) := fun h => hrne (by rw [h, hl])
        simp only [hne, ite_false, K.zero_mul]
    . funext i j; dsimp only [matMul, permMat, matId]
      rw [sumFin_single K (e i)]
      . simp only [hl i, ite_true, K.one_mul]
        by_cases hij : i = j
        . subst hij; simp only [ite_true]
        . have hne : Ne (e i) (e j) := fun h =>
            hij (by rw [<- hl i, <- hl j, h])
          simp only [hij, hne, ite_false]
      . intro r hrne
        have hne : Ne i (eInv r) := fun h => hrne (by rw [h, hr])
        simp only [hne, ite_false, K.zero_mul]
  . funext i j; dsimp only [matMul, matTranspose, permMat]
    rw [sumFin_single K (e i)]
    . simp only [ite_true, K.one_mul]
      rw [sumFin_single K (e j)]
      . simp only [ite_true, K.mul_one]
      . intro r hrne; have hne : Ne r (e j) := hrne; simp only [hne, ite_false, K.mul_zero]
    . intro r hrne; have hne : Ne r (e i) := hrne; simp only [hne, ite_false, K.zero_mul]

/-- Transposition swapping indices `a` and `b` in `Fin n`. -/
def finSwap {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

/-- `finSwap a b` is an involution. -/
theorem finSwap_invol {n : Nat} (a b i : Fin n) : finSwap a b (finSwap a b i) = i := by
  dsimp only [finSwap]
  by_cases ha : i = a
  . subst ha
    by_cases hab : b = i
    . subst hab; simp only [ite_true]
    . simp only [hab, ite_true, ite_false]
  . by_cases hb : i = b
    . subst hb; simp only [ha, ite_true, ite_false]
    . simp only [ha, hb, ite_false]

/-- Lemma 3.1 (Grout 2010): Symmetric block Schur elimination. If `B` is symmetric of size
`(m + n) x (m + n)` and its top-left `m x m` block `C` is invertible, then `B` is congruent
to `matBlockDiag K C E'` for some symmetric `n x n` matrix `E'`. -/
theorem lemma3_1_block_schur {F : Type} (K : FieldOps F) {m n : Nat}
    (B : Mat F (m + n) (m + n)) (hsym : IsSymmetric B)
    (hC : IsInvertible K (fun i j : Fin m =>
      B (Fin.mk i.val (by omega)) (Fin.mk j.val (by omega)))) :
    exists E' : Mat F n n, IsSymmetric E' /\
      IsCongruent K B (matBlockDiag K
        (fun i j : Fin m => B (Fin.mk i.val (by omega)) (Fin.mk j.val (by omega))) E') := by
  let C : Mat F m m := fun i j => B (Fin.mk i.val (by omega)) (Fin.mk j.val (by omega))
  let D : Mat F m n := fun i j => B (Fin.mk i.val (by omega)) (Fin.mk (m + j.val) (by omega))
  let (Exists.intro Cinv (And.intro hCCinv hCinvC)) := hC
  let R : Mat F m n := matMul K Cinv D
  have hCR : matMul K C R = D := by rw [<- matMul_assoc, hCCinv, matId_mul]
  let tri : F -> Mat F (m + n) (m + n) := fun s i j =>
    if hi : i.val < m then
      if hj : j.val < m then matId K m (Fin.mk i.val hi) (Fin.mk j.val hj)
      else K.mul s (R (Fin.mk i.val hi) (Fin.mk (j.val - m) (by omega)))
    else
      if hj : j.val < m then K.zero
      else matId K n (Fin.mk (i.val - m) (by omega)) (Fin.mk (j.val - m) (by omega))
  let P : Mat F (m + n) (m + n) := tri (K.neg K.one)
  let Pinv : Mat F (m + n) (m + n) := tri K.one
  have hPinv : IsInvertible K P := by
    have hmul_tri : forall (s1 s2 : F), K.add s1 s2 = K.zero ->
        matMul K (tri s1) (tri s2) = matId K (m + n) := by
      intro s1 s2 hsum
      funext i j; dsimp only [matMul, matId]
      rw [sumFin_add_split]
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      . have hz : sumFin K n (fun r => K.mul (tri s1 i (Fin.mk (m + r.val) (by omega)))
            (tri s2 (Fin.mk (m + r.val) (by omega)) j)) = K.zero :=
          sumFin_eq_zero K n _ (fun r => by
            dsimp only [tri]; have hn : Not (m + r.val < m) := by omega
            simp only [hn, hj, dite_true, dite_false, K.mul_zero])
        rw [hz, K.add_zero, sumFin_single K (Fin.mk i.val hi)]
        . dsimp only [tri]; simp only [hi, hj, dite_true, matId, ite_true, K.one_mul]
          by_cases hij : i = j
          . subst hij; simp only [ite_true]
          . have hne : Ne (Fin.mk i.val hi : Fin m) (Fin.mk j.val hj) :=
              fun h => hij (Fin.ext (congrArg (fun x : Fin m => x.val) h))
            simp only [hij, hne, ite_false]
        . intro r hr; dsimp only [tri]; simp only [hi, r.isLt, dite_true, matId]
          have hne : Ne (Fin.mk i.val hi : Fin m) r := Ne.symm hr
          simp only [hne, ite_false, K.zero_mul]
      . have hne_ij : Ne i j := fun h => hj (by rw [<- h]; exact hi)
        simp only [hne_ij, ite_false]
        have hs1 : sumFin K m (fun r => K.mul (tri s1 i (Fin.mk r.val (by omega)))
            (tri s2 (Fin.mk r.val (by omega)) j)) =
            K.mul s2 (R (Fin.mk i.val hi) (Fin.mk (j.val - m) (by omega))) := by
          rw [sumFin_single K (Fin.mk i.val hi)]
          . dsimp only [tri]; simp only [hi, hj, dite_true, dite_false, matId, ite_true, K.one_mul]
          . intro r hr; dsimp only [tri]; simp only [hi, r.isLt, dite_true, matId]
            have hne : Ne (Fin.mk i.val hi : Fin m) r := Ne.symm hr
            simp only [hne, ite_false, K.zero_mul]
        have hs2 : sumFin K n (fun r => K.mul (tri s1 i (Fin.mk (m + r.val) (by omega)))
            (tri s2 (Fin.mk (m + r.val) (by omega)) j)) =
            K.mul s1 (R (Fin.mk i.val hi) (Fin.mk (j.val - m) (by omega))) := by
          rw [sumFin_single K (Fin.mk (j.val - m) (by omega))]
          . dsimp only [tri]; have hn : Not (m + (j.val - m) < m) := by omega
            simp only [hi, hj, hn, dite_true, dite_false, matId]
            have hidx : (Fin.mk (m + (j.val - m) - m) (by omega) : Fin n) = Fin.mk (j.val - m) (by omega) :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]; simp only [ite_true, K.mul_one]
          . intro r hr; dsimp only [tri]; have hn : Not (m + r.val < m) := by omega
            simp only [hj, hn, dite_false, matId]
            have hidx : (Fin.mk (m + r.val - m) (by omega) : Fin n) = r := Fin.ext (by dsimp only; omega)
            rw [hidx]; simp only [hr, ite_false, K.mul_zero]
        rw [hs1, hs2, <- K.right_distrib, K.add_comm, hsum, K.zero_mul]
      . have hne_ij : Ne i j := fun h => hi (by rw [h]; exact hj)
        simp only [hne_ij, ite_false]
        have hz1 : sumFin K m (fun r => K.mul (tri s1 i (Fin.mk r.val (by omega)))
            (tri s2 (Fin.mk r.val (by omega)) j)) = K.zero :=
          sumFin_eq_zero K m _ (fun r => by
            dsimp only [tri]; simp only [hi, r.isLt, dite_true, dite_false, K.zero_mul])
        have hz2 : sumFin K n (fun r => K.mul (tri s1 i (Fin.mk (m + r.val) (by omega)))
            (tri s2 (Fin.mk (m + r.val) (by omega)) j)) = K.zero :=
          sumFin_eq_zero K n _ (fun r => by
            dsimp only [tri]; have hn : Not (m + r.val < m) := by omega
            simp only [hn, hj, dite_true, dite_false, K.mul_zero])
        rw [hz1, hz2, K.zero_add]
      . have hz : sumFin K m (fun r => K.mul (tri s1 i (Fin.mk r.val (by omega)))
            (tri s2 (Fin.mk r.val (by omega)) j)) = K.zero :=
          sumFin_eq_zero K m _ (fun r => by
            dsimp only [tri]; simp only [hi, r.isLt, dite_true, dite_false, K.zero_mul])
        rw [hz, K.zero_add, sumFin_single K (Fin.mk (i.val - m) (by omega))]
        . dsimp only [tri]; have hn : Not (m + (i.val - m) < m) := by omega
          simp only [hi, hj, hn, dite_false, matId]
          have hidx : (Fin.mk (m + (i.val - m) - m) (by omega) : Fin n) = Fin.mk (i.val - m) (by omega) :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]; simp only [ite_true, K.one_mul]
          by_cases hij : i = j
          . subst hij; simp only [ite_true]
          . have hne : Ne (Fin.mk (i.val - m) (by omega) : Fin n) (Fin.mk (j.val - m) (by omega)) :=
              fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
            simp only [hij, hne, ite_false]
        . intro r hr; dsimp only [tri]; have hn : Not (m + r.val < m) := by omega
          simp only [hi, hn, dite_false, matId]
          have hidx : (Fin.mk (m + r.val - m) (by omega) : Fin n) = r := Fin.ext (by dsimp only; omega)
          rw [hidx]; have hne : Ne (Fin.mk (i.val - m) (by omega) : Fin n) r := Ne.symm hr
          simp only [hne, ite_false, K.zero_mul]
    exact Exists.intro Pinv (And.intro (hmul_tri (K.neg K.one) K.one (K.neg_add K.one))
      (hmul_tri K.one (K.neg K.one) (K.add_neg K.one)))
  let M : Mat F (m + n) (m + n) := matMul K (matTranspose P) (matMul K B P)
  have hMsym : IsSymmetric M := isSymmetric_congr K hsym P
  let E' : Mat F n n := fun i j => M (Fin.mk (m + i.val) (by omega)) (Fin.mk (m + j.val) (by omega))
  have hE'sym : IsSymmetric E' := fun i j => hMsym _ _
  have hBP : forall i : Fin (m + n), forall j : Fin m,
      matMul K B P i (Fin.mk j.val (by omega)) = B i (Fin.mk j.val (by omega)) := by
    intro i j; dsimp only [matMul]
    rw [sumFin_add_split]
    have hz : sumFin K n (fun r => K.mul (B i (Fin.mk (m + r.val) (by omega)))
        (P (Fin.mk (m + r.val) (by omega)) (Fin.mk j.val (by omega)))) = K.zero :=
      sumFin_eq_zero K n _ (fun r => by
        dsimp only [P, tri]; have hn : Not (m + r.val < m) := by omega
        simp only [hn, j.isLt, dite_true, dite_false, K.mul_zero])
    rw [hz, K.add_zero, sumFin_single K j]
    . dsimp only [P, tri]; simp only [j.isLt, dite_true, matId, ite_true, K.mul_one]
    . intro r hr; dsimp only [P, tri]; simp only [r.isLt, j.isLt, dite_true, matId, hr, ite_false, K.mul_zero]
  have hBP_top_right : forall (i : Fin m) (j : Fin n),
      matMul K B P (Fin.mk i.val (by omega)) (Fin.mk (m + j.val) (by omega)) = K.zero := by
    intro i j; dsimp only [matMul]
    rw [sumFin_add_split]
    have h1 : sumFin K m (fun r => K.mul (B (Fin.mk i.val (by omega)) (Fin.mk r.val (by omega)))
        (P (Fin.mk r.val (by omega)) (Fin.mk (m + j.val) (by omega)))) = K.neg (D i j) := by
      have hn : Not (m + j.val < m) := by omega
      have hidx : (Fin.mk (m + j.val - m) (by omega) : Fin n) = j := Fin.ext (by dsimp only; omega)
      have hconv := congrFun (congrFun hCR i) j
      dsimp only [matMul, C] at hconv
      rw [<- hconv, sumFin_neg_eq]
      apply sumFin_congr K; intro r
      dsimp only [P, tri]; simp only [r.isLt, hn, dite_true, dite_false, hidx]
      rw [K.neg_mul, K.one_mul, K.mul_neg]
    have h2 : sumFin K n (fun r => K.mul (B (Fin.mk i.val (by omega)) (Fin.mk (m + r.val) (by omega)))
        (P (Fin.mk (m + r.val) (by omega)) (Fin.mk (m + j.val) (by omega)))) = D i j := by
      have hn2 : Not (m + j.val < m) := by omega
      have hidxj : (Fin.mk (m + j.val - m) (by omega) : Fin n) = j := Fin.ext (by dsimp only; omega)
      rw [sumFin_single K j]
      . dsimp only [P, tri]; simp only [hn2, dite_false, hidxj, matId, ite_true, K.mul_one]; rfl
      . intro r hr
        have hn : Not (m + r.val < m) := by omega
        have hidxr : (Fin.mk (m + r.val - m) (by omega) : Fin n) = r := Fin.ext (by dsimp only; omega)
        dsimp only [P, tri]; simp only [hn, hn2, dite_false, hidxr, hidxj, matId, hr, ite_false, K.mul_zero]
    rw [h1, h2, K.neg_add]
  have hM_top : forall (i : Fin (m + n)) (hi : i.val < m) (j : Fin (m + n)),
      M i j = matMul K B P (Fin.mk i.val (by omega)) j := by
    intro i hi j
    change sumFin K (m + n) (fun r => K.mul (P r i) (matMul K B P r j)) = _
    rw [sumFin_add_split]
    have hz : sumFin K n (fun r => K.mul (P (Fin.mk (m + r.val) (by omega)) i)
        (matMul K B P (Fin.mk (m + r.val) (by omega)) j)) = K.zero :=
      sumFin_eq_zero K n _ (fun r => by
        dsimp only [P, tri]; have hn : Not (m + r.val < m) := by omega
        simp only [hn, hi, dite_true, dite_false, K.zero_mul])
    rw [hz, K.add_zero, sumFin_single K (Fin.mk i.val hi)]
    . have hPi : P (Fin.mk i.val (by omega)) i = K.one := by
        dsimp only [P, tri]; simp only [hi, dite_true, matId, ite_true]
      rw [hPi, K.one_mul]
    . intro r hr
      have hPr : P (Fin.mk r.val (by omega)) i = K.zero := by
        dsimp only [P, tri]; simp only [r.isLt, hi, dite_true, matId, hr, ite_false]
      rw [hPr, K.zero_mul]
  have hM_eq : M = matBlockDiag K C E' := by
    funext i j
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    . dsimp only [matBlockDiag]; simp only [hi, hj, dite_true]
      rw [hM_top i hi j]
      exact hBP (Fin.mk i.val (by omega)) (Fin.mk j.val hj)
    . dsimp only [matBlockDiag]; simp only [hi, hj, dite_true, dite_false]
      rw [hM_top i hi j]
      have hj_eq : j = Fin.mk (m + (j.val - m)) (by omega) := Fin.ext (by dsimp only; omega)
      rw [hj_eq]; exact hBP_top_right (Fin.mk i.val hi) (Fin.mk (j.val - m) (by omega))
    . dsimp only [matBlockDiag]; simp only [hi, hj, dite_true, dite_false]
      rw [hMsym i j, hM_top j hj i]
      have hi_eq : i = Fin.mk (m + (i.val - m)) (by omega) := Fin.ext (by dsimp only; omega)
      rw [hi_eq]; exact hBP_top_right (Fin.mk j.val hj) (Fin.mk (i.val - m) (by omega))
    . dsimp only [matBlockDiag, E']; simp only [hi, hj, dite_false]
      congr 1 <;> (apply Fin.ext; dsimp only; omega)
  exact Exists.intro E' (And.intro hE'sym (Exists.intro P (And.intro hPinv hM_eq.symm)))
where
  sumFin_neg_eq {p : Nat} (f : Fin p -> F) :
      K.neg (sumFin K p f) = sumFin K p (fun r => K.neg (f r)) :=
    sumList_neg K (List.finRange p) f

/-- Hyperbolic `2 x 2` block `H = [[0, 1], [1, 0]]`. -/
def blockH {F : Type} (K : FieldOps F) : Mat F 2 2 :=
  fun i j => if i = j then K.zero else K.one

/-- `blockH K` is symmetric. -/
theorem isSymmetric_blockH {F : Type} (K : FieldOps F) : IsSymmetric (blockH K) := by
  intro i j; dsimp only [blockH]
  by_cases h : i = j
  . subst h; simp only [ite_true]
  . have h' : Ne j i := Ne.symm h; simp only [h, h', ite_false]

/-- Helper: `sumFin` over `Fin 0` is `K.zero`. -/
private theorem sumFin_zero_eq {F : Type} (K : FieldOps F) (f : Fin 0 -> F) :
    sumFin K 0 f = K.zero := rfl

/-- `blockH K` is its own inverse, hence invertible. -/
theorem isInvertible_blockH {F : Type} (K : FieldOps F) : IsInvertible K (blockH K) := by
  have hsq : matMul K (blockH K) (blockH K) = matId K 2 := by
    funext i j; dsimp only [matMul, blockH, matId]
    rw [sumFin_succ, sumFin_succ, sumFin_zero_eq, K.add_zero]
    cases i with | mk iv hiv =>
    cases j with | mk jv hjv =>
    cases iv with
    | zero =>
        cases jv with
        | zero => simp [K.zero_mul, K.one_mul, K.zero_add]
        | succ jv' =>
            cases jv' with
            | zero => simp [K.zero_mul, K.mul_zero, K.zero_add]
            | succ _ => omega
    | succ iv' =>
        cases iv' with
        | zero =>
            cases jv with
            | zero => simp [K.zero_mul, K.mul_zero, K.add_zero]
            | succ jv' =>
                cases jv' with
                | zero => simp [K.zero_mul, K.one_mul, K.add_zero]
                | succ _ => omega
        | succ _ => omega
  exact Exists.intro (blockH K) (And.intro hsq hsq)

/-- Determinant of `blockH K` is `-1`. -/
theorem matDet_blockH {F : Type} (K : FieldOps F) : matDet K (blockH K) = K.neg K.one := by
  change sumFin K 2 (fun i =>
    K.mul (signPow K i.val)
      (K.mul (blockH K i (Fin.mk 0 (by omega)))
        (matDet K (matMinor (blockH K) i (Fin.mk 0 (by omega)))))) = K.neg K.one
  have hne10 : Ne (Fin.mk 1 (by omega) : Fin 2) (Fin.mk 0 (by omega)) :=
    fun h => by have hv := congrArg (fun x : Fin 2 => x.val) h; dsimp only at hv; omega
  have hne01 : Ne (Fin.mk 0 (by omega) : Fin 2) (Fin.mk 1 (by omega)) := Ne.symm hne10
  have h00 : blockH K (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)) = K.zero := by
    dsimp only [blockH]; simp only [ite_true]
  have h10 : blockH K (Fin.mk 0 (by omega)).succ (Fin.mk 0 (by omega)) = K.one := by
    dsimp only [blockH, Fin.succ]; simp only [hne10, ite_false]
  have hm1 : matDet K (matMinor (blockH K) (Fin.mk 0 (by omega)).succ (Fin.mk 0 (by omega))) = K.one := by
    dsimp only [matDet, matMinor, submatrix, finSuccAbove, Fin.succ]
    rw [sumFin_succ K 0, sumFin_zero_eq, K.add_zero]
    have hlt0 : (0 : Nat) < 1 := by omega
    have hge0 : Not ((0 : Nat) < 0) := Nat.lt_irrefl 0
    simp only [hlt0, hge0, dite_true, dite_false]
    have h01 : blockH K (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) = K.one := by
      dsimp only [blockH]; simp only [hne01, ite_false]
    change K.mul (signPow K 0) (K.mul (blockH K (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))) K.one) = K.one
    rw [h01, K.mul_one]; exact K.mul_one K.one
  rw [sumFin_succ K 1, h00, K.zero_mul, K.mul_zero, K.zero_add,
    sumFin_succ K 0, sumFin_zero_eq, K.add_zero, h10, hm1, K.mul_one, K.mul_one]
  rfl

/-- Block diagonal of `t` copies of `H = [[0, 1], [1, 0]]` of order `2 * t`. -/
def blockHMat {F : Type} (K : FieldOps F) (t : Nat) : Mat F (2 * t) (2 * t) :=
  fun i j => if i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2) then K.one else K.zero

/-- `blockHMat K t` is symmetric. -/
theorem isSymmetric_blockHMat {F : Type} (K : FieldOps F) (t : Nat) :
    IsSymmetric (blockHMat K t) := by
  intro i j; dsimp only [blockHMat]
  by_cases h : i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2)
  . have h' : j.val / 2 = i.val / 2 /\ Ne (j.val % 2) (i.val % 2) :=
      And.intro h.1.symm (Ne.symm h.2)
    have hL : (if i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2) then K.one else K.zero) = K.one :=
      by split; rfl; contradiction
    have hR : (if j.val / 2 = i.val / 2 /\ Ne (j.val % 2) (i.val % 2) then K.one else K.zero) = K.one :=
      by split; rfl; contradiction
    rw [hL, hR]
  . have h' : Not (j.val / 2 = i.val / 2 /\ Ne (j.val % 2) (i.val % 2)) :=
      fun hc => h (And.intro hc.1.symm (Ne.symm hc.2))
    have hL : (if i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2) then K.one else K.zero) = K.zero :=
      by split; contradiction; rfl
    have hR : (if j.val / 2 = i.val / 2 /\ Ne (j.val % 2) (i.val % 2) then K.one else K.zero) = K.zero :=
      by split; contradiction; rfl
    rw [hL, hR]

/-- `blockHMat K t` has zero diagonal. -/
theorem blockHMat_diag_zero {F : Type} (K : FieldOps F) (t : Nat) (i : Fin (2 * t)) :
    blockHMat K t i i = K.zero := by
  dsimp only [blockHMat]
  split
  . rename_i h; exact False.elim (h.2 rfl)
  . rfl

/-- `blockHMat K (t + 1) = matBlockDiag K (blockHMat K t) (blockH K)`. -/
theorem blockHMat_succ {F : Type} (K : FieldOps F) (t : Nat) :
    blockHMat K (t + 1) = matBlockDiag K (blockHMat K t) (blockH K) := by
  funext i j; dsimp only [blockHMat, matBlockDiag, blockH]
  by_cases hi : i.val < 2 * t <;> by_cases hj : j.val < 2 * t <;>
    simp only [hi, hj, dite_true, dite_false]
  . split
    . rename_i h; omega
    . rfl
  . split
    . rename_i h; omega
    . rfl
  . by_cases heq : (Fin.mk (i.val - 2 * t) (by omega) : Fin 2) = Fin.mk (j.val - 2 * t) (by omega)
    . have hv := congrArg Fin.val heq; dsimp only at hv
      rw [show (if (Fin.mk (i.val - 2 * t) (by omega) : Fin 2) = Fin.mk (j.val - 2 * t) (by omega)
          then K.zero else K.one) = K.zero by split; rfl; contradiction]
      split
      . rename_i h; omega
      . rfl
    . have hnv : Ne (i.val - 2 * t) (j.val - 2 * t) := fun h => heq (Fin.ext h)
      rw [show (if (Fin.mk (i.val - 2 * t) (by omega) : Fin 2) = Fin.mk (j.val - 2 * t) (by omega)
          then K.zero else K.one) = K.one by split; contradiction; rfl]
      split
      . rfl
      . rename_i h; exfalso; apply h; omega

/-- `blockHMat K t` is invertible for every `t`. -/
theorem isInvertible_blockHMat {F : Type} (K : FieldOps F) :
    forall t : Nat, IsInvertible K (blockHMat K t)
  | 0 => Exists.intro (matId K 0) (And.intro (funext (fun i => Fin.elim0 i))
      (funext (fun i => Fin.elim0 i)))
  | t + 1 => by
      rw [blockHMat_succ]
      exact isInvertible_blockDiag K (isInvertible_blockHMat K t) (isInvertible_blockH K)

/-- Scaled `2t x 2t` block-diagonal matrix `diag(b_1 H, ..., b_t H)`. -/
def scaledBlockHMat {F : Type} (K : FieldOps F) {t : Nat} (b : Fin t -> F) :
    Mat F (2 * t) (2 * t) :=
  fun i j =>
    if h : i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2) then
      b (Fin.mk (i.val / 2) (by omega))
    else K.zero

/-- `diag(a_1, ..., a_s, b_1 H, ..., b_t H)` of order `s + 2 * t`. -/
def symBlockDiag {F : Type} (K : FieldOps F) (s t : Nat) (a : Fin s -> F) (b : Fin t -> F) :
    Mat F (s + 2 * t) (s + 2 * t) :=
  matBlockDiag K (matDiag K a) (scaledBlockHMat K b)

/-- If `symBlockDiag K s t a b` is invertible, every scalar `a i` and `b j` is nonzero. -/
theorem symBlockDiag_inv_entries {F : Type} (K : FieldOps F) {s t : Nat}
    {a : Fin s -> F} {b : Fin t -> F} (hinv : IsInvertible K (symBlockDiag K s t a b)) :
    (forall i : Fin s, Ne (a i) K.zero) /\ (forall j : Fin t, Ne (b j) K.zero) := by
  let (Exists.intro M (And.intro hmul _)) := hinv
  refine And.intro ?_ ?_
  . intro i hai
    have h1 := congrFun (congrFun hmul (Fin.mk i.val (by omega))) (Fin.mk i.val (by omega))
    dsimp only [matMul, matId] at h1; simp only [ite_true] at h1
    have hz : sumFin K (s + 2 * t) (fun r => K.mul (symBlockDiag K s t a b (Fin.mk i.val (by omega)) r)
        (M r (Fin.mk i.val (by omega)))) = K.zero := by
      apply sumFin_eq_zero K; intro r
      dsimp only [symBlockDiag, matBlockDiag, matDiag]
      by_cases hr : r.val < s
      . simp only [i.isLt, hr, dite_true]
        by_cases hir : i = Fin.mk r.val hr
        . rw [<- hir]; simp only [ite_true, hai, K.zero_mul]
        . simp only [hir, ite_false, K.zero_mul]
      . simp only [i.isLt, hr, dite_true, dite_false, K.zero_mul]
    rw [hz] at h1; exact K.zero_ne_one h1
  . intro j hbj
    let row : Fin (s + 2 * t) := Fin.mk (s + 2 * j.val) (by omega)
    have h1 := congrFun (congrFun hmul row) row
    dsimp only [matMul, matId] at h1; simp only [ite_true] at h1
    have hz : sumFin K (s + 2 * t) (fun r => K.mul (symBlockDiag K s t a b row r) (M r row)) = K.zero := by
      apply sumFin_eq_zero K; intro r
      dsimp only [symBlockDiag, matBlockDiag, scaledBlockHMat, row]
      have hns : Not (s + 2 * j.val < s) := by omega
      by_cases hr : r.val < s
      . simp only [hns, hr, dite_true, dite_false, K.zero_mul]
      . simp only [hns, hr, dite_false]
        split
        . have hj_eq : (Fin.mk ((s + 2 * j.val - s) / 2) (by omega) : Fin t) = j :=
            Fin.ext (by dsimp only; omega)
          rw [hj_eq, hbj, K.zero_mul]
        . exact K.zero_mul _
    rw [hz] at h1; exact K.zero_ne_one h1

/-- Lemma 3.2 (Grout 2010): Every symmetric matrix over any field `K` is congruent to
`diag(a_1, ..., a_s, b_1 H, ..., b_t H)`. -/
theorem lemma3_2_sym_block_diag {F : Type} (K : FieldOps F) :
    forall (k : Nat) (B : Mat F k k), IsSymmetric B ->
      exists (s t : Nat) (h : s + 2 * t = k) (a : Fin s -> F) (b : Fin t -> F),
        IsCongruent K B (matCast h (symBlockDiag K s t a b)) := by
  intro k
  refine Nat.strongRecOn k (fun k ih => by
      intro B hsym
      letI := K.decEq
      by_cases hdiag : exists i : Fin k, Ne (B i i) K.zero
      . let (Exists.intro i0 hi0) := hdiag
        have hkpos : 0 < k := Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 i0)
        let k' := k - 1
        have hkeq : 1 + k' = k := by omega
        let z0 : Fin k := Fin.mk 0 hkpos
        let B1 : Mat F k k := fun u v => B (finSwap z0 i0 u) (finSwap z0 i0 v)
        have hB1c : IsCongruent K B B1 :=
          isCongruent_perm K B (finSwap z0 i0) (finSwap z0 i0) (finSwap_invol z0 i0) (finSwap_invol z0 i0)
        have hB1sym : IsSymmetric B1 := isCongruent_isSymmetric K hB1c hsym
        let B2 : Mat F (1 + k') (1 + k') := matCast hkeq.symm B1
        have hB2sym : IsSymmetric B2 := isSymmetric_matCast hkeq.symm hB1sym
        have hB200 : Ne (B2 (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))) K.zero := by
          dsimp only [B2, matCast, B1, finSwap, z0]; simp only [ite_true]; exact hi0
        have hCinv : IsInvertible K (fun u v : Fin 1 =>
            B2 (Fin.mk u.val (by omega)) (Fin.mk v.val (by omega))) := by
          have h11 : (fun u v : Fin 1 => B2 (Fin.mk u.val (by omega)) (Fin.mk v.val (by omega))) =
              matDiag K (fun _ => B2 (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))) := by
            funext u v
            have hu : u = Fin.mk 0 (by omega) := Fin.ext (by omega)
            have hv : v = Fin.mk 0 (by omega) := Fin.ext (by omega)
            subst hu; subst hv; dsimp only [matDiag]; simp only [ite_true]
          rw [h11]; exact isInvertible_diag K (fun _ => hB200)
        let (Exists.intro E' (And.intro hE'sym hschur)) := lemma3_1_block_schur K B2 hB2sym hCinv
        let (Exists.intro s' (Exists.intro t' (Exists.intro hst' (Exists.intro a' (Exists.intro b' hE'c))))) :=
          ih k' (by omega) E' hE'sym
        let a0 : F := B2 (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))
        have hstep1 : IsCongruent K B2
            (matBlockDiag K (matDiag K (fun _ : Fin 1 => a0))
              (matCast hst' (symBlockDiag K s' t' a' b'))) := by
          have htop : (fun u v : Fin 1 => B2 (Fin.mk u.val (by omega)) (Fin.mk v.val (by omega))) =
              matDiag K (fun _ : Fin 1 => a0) := by
            funext u v
            have hu : u = Fin.mk 0 (by omega) := Fin.ext (by omega)
            have hv : v = Fin.mk 0 (by omega) := Fin.ext (by omega)
            subst hu; subst hv; dsimp only [matDiag, a0]; simp only [ite_true]
          rw [htop] at hschur
          exact isCongruent_trans K hschur
            (isCongruent_blockDiag K (isCongruent_refl K _) hE'c)
        let a_new : Fin (s' + 1) -> F := fun i =>
          if h : i.val = 0 then a0 else a' (Fin.mk (i.val - 1) (by omega))
        have hst_new : (s' + 1) + 2 * t' = k := by omega
        have heq_mat : matCast hkeq
            (matBlockDiag K (matDiag K (fun _ : Fin 1 => a0))
              (matCast hst' (symBlockDiag K s' t' a' b'))) =
            matCast hst_new (symBlockDiag K (s' + 1) t' a_new b') := by
          funext i j
          dsimp only [matCast, symBlockDiag, matBlockDiag, matDiag, scaledBlockHMat, a_new]
          by_cases hi0' : i.val < 1 <;> by_cases hj0' : j.val < 1
          . have hi_s : i.val < s' + 1 := by omega
            have hj_s : j.val < s' + 1 := by omega
            have h1 : (Fin.mk i.val hi0' : Fin 1) = Fin.mk j.val hj0' := Fin.ext (by omega)
            have h2 : (Fin.mk i.val hi_s : Fin (s' + 1)) = Fin.mk j.val hj_s := Fin.ext (by omega)
            simp only [hi0', hj0', hi_s, hj_s, dite_true, h1, ite_true]
            split
            . split
              . rfl
              . omega
            . contradiction
          . have hi_s : i.val < s' + 1 := by omega
            simp only [hi0', hj0', hi_s, dite_true, dite_false]
            by_cases hj_s : j.val < s' + 1
            . simp only [hj_s, dite_true]
              have hne : Ne (Fin.mk i.val hi_s : Fin (s' + 1)) (Fin.mk j.val hj_s) :=
                fun h => by have hv := congrArg (fun x : Fin (s' + 1) => x.val) h; dsimp only at hv; omega
              simp only [hne, ite_false]
            . simp only [hj_s, dite_false]
          . have hj_s : j.val < s' + 1 := by omega
            simp only [hi0', hj0', hj_s, dite_true, dite_false]
            by_cases hi_s : i.val < s' + 1
            . simp only [hi_s, dite_true]
              have hne : Ne (Fin.mk i.val hi_s : Fin (s' + 1)) (Fin.mk j.val hj_s) :=
                fun h => by have hv := congrArg (fun x : Fin (s' + 1) => x.val) h; dsimp only at hv; omega
              simp only [hne, ite_false]
            . simp only [hi_s, dite_false]
          . simp only [hi0', hj0', dite_false]
            by_cases hi_s : i.val < s' + 1 <;> by_cases hj_s : j.val < s' + 1
            . have hi' : i.val - 1 < s' := by omega
              have hj' : j.val - 1 < s' := by omega
              have hinz : Ne i.val 0 := by omega
              simp only [hi_s, hj_s, hi', hj', hinz, dite_true, dite_false]
              by_cases hij : i.val = j.val
              . have h1 : (Fin.mk (i.val - 1) hi' : Fin s') = Fin.mk (j.val - 1) hj' :=
                  Fin.ext (by dsimp only; omega)
                have h2 : (Fin.mk i.val hi_s : Fin (s' + 1)) = Fin.mk j.val hj_s :=
                  Fin.ext hij
                simp only [h1, h2, ite_true]
              . have h1 : Ne (Fin.mk (i.val - 1) hi' : Fin s') (Fin.mk (j.val - 1) hj') :=
                  fun h => hij (by have hv := congrArg (fun x : Fin s' => x.val) h; dsimp only at hv; omega)
                have h2 : Ne (Fin.mk i.val hi_s : Fin (s' + 1)) (Fin.mk j.val hj_s) :=
                  fun h => hij (congrArg (fun x : Fin (s' + 1) => x.val) h)
                simp only [h1, h2, ite_false]
            . have hi' : i.val - 1 < s' := by omega
              have hj' : Not (j.val - 1 < s') := by omega
              simp only [hi_s, hj_s, hi', hj', dite_true, dite_false]
            . have hi' : Not (i.val - 1 < s') := by omega
              have hj' : j.val - 1 < s' := by omega
              simp only [hi_s, hj_s, hi', hj', dite_true, dite_false]
            . have hi' : Not (i.val - 1 < s') := by omega
              have hj' : Not (j.val - 1 < s') := by omega
              simp only [hi_s, hj_s, hi', hj', dite_false]
              have hsub1 : i.val - 1 - s' = i.val - (s' + 1) := by omega
              have hsub2 : j.val - 1 - s' = j.val - (s' + 1) := by omega
              simp only [hsub1, hsub2]
        have hB1_eq : matCast hkeq B2 = B1 := by funext u v; rfl
        have hfin : IsCongruent K B (matCast hst_new (symBlockDiag K (s' + 1) t' a_new b')) := by
          rw [<- heq_mat]
          have hc2 := isCongruent_matCast K hkeq hstep1
          rw [hB1_eq] at hc2
          exact isCongruent_trans K hB1c hc2
        exact Exists.intro (s' + 1) (Exists.intro t' (Exists.intro hst_new
          (Exists.intro a_new (Exists.intro b' hfin))))
      . by_cases hoff : exists (i j : Fin k), Ne i j /\ Ne (B i j) K.zero
        . let (Exists.intro i0 (Exists.intro j0 (And.intro hij0 hBij0))) := hoff
          have hk2 : 2 <= k := by
            have hnv : Ne i0.val j0.val := fun h => hij0 (Fin.ext h)
            have hi := i0.isLt; have hj := j0.isLt; omega
          let k' := k - 2
          have hkeq : 2 + k' = k := by omega
          let z0 : Fin k := Fin.mk 0 (by omega)
          let z1 : Fin k := Fin.mk 1 (by omega)
          let B1 : Mat F k k := fun u v => B (finSwap z0 i0 u) (finSwap z0 i0 v)
          have hB1c : IsCongruent K B B1 :=
            isCongruent_perm K B (finSwap z0 i0) (finSwap z0 i0) (finSwap_invol z0 i0) (finSwap_invol z0 i0)
          let j1 : Fin k := finSwap z0 i0 j0
          have hj1_ne_z0 : Ne j1 z0 := by
            intro h
            have h2 := congrArg (finSwap z0 i0) h
            rw [finSwap_invol] at h2
            dsimp only [finSwap] at h2; simp only [ite_true] at h2
            exact hij0 h2.symm
          let B2 : Mat F k k := fun u v => B1 (finSwap z1 j1 u) (finSwap z1 j1 v)
          have hB2c : IsCongruent K B1 B2 :=
            isCongruent_perm K B1 (finSwap z1 j1) (finSwap z1 j1) (finSwap_invol z1 j1) (finSwap_invol z1 j1)
          have hB2sym : IsSymmetric B2 := isCongruent_isSymmetric K (isCongruent_trans K hB1c hB2c) hsym
          have hdiag0 : forall u : Fin k, B u u = K.zero := by
            intro u; by_cases h : B u u = K.zero
            . exact h
            . exact False.elim (hdiag (Exists.intro u h))
          have hB2_00 : B2 z0 z0 = K.zero := hdiag0 _
          have hB2_11 : B2 z1 z1 = K.zero := hdiag0 _
          have hB2_01 : B2 z0 z1 = B i0 j0 := by
            dsimp only [B2, B1]
            have hz01 : Ne z0 z1 := fun h => by
              have hv := congrArg Fin.val h; dsimp only [z0, z1] at hv; omega
            have hsw0 : finSwap z1 j1 z0 = z0 := by
              dsimp only [finSwap]; simp only [hz01, Ne.symm hj1_ne_z0, ite_false]
            have hsw1 : finSwap z1 j1 z1 = j1 := by dsimp only [finSwap]; simp only [ite_true]
            rw [hsw0, hsw1]
            have hsw0' : finSwap z0 i0 z0 = i0 := by dsimp only [finSwap]; simp only [ite_true]
            have hsw1' : finSwap z0 i0 j1 = j0 := finSwap_invol z0 i0 j0
            rw [hsw0', hsw1']
          let B3 : Mat F (2 + k') (2 + k') := matCast hkeq.symm B2
          have hB3sym : IsSymmetric B3 := isSymmetric_matCast hkeq.symm hB2sym
          let c0 : F := B i0 j0
          have hc0_nz : Ne c0 K.zero := hBij0
          have htop : (fun u v : Fin 2 => B3 (Fin.mk u.val (by omega)) (Fin.mk v.val (by omega))) =
              matScale K c0 (blockH K) := by
            funext u v; dsimp only [B3, matCast, matScale, blockH]
            cases u with | mk uv huv =>
            cases v with | mk vv hvv =>
            cases uv with
            | zero =>
                cases vv with
                | zero => simp only [ite_true, K.mul_zero]; exact hB2_00
                | succ vv' =>
                    cases vv' with
                    | zero =>
                        have hne : Ne (Fin.mk 0 huv : Fin 2) (Fin.mk 1 hvv) :=
                          fun h => by have hv := congrArg (fun x : Fin 2 => x.val) h; dsimp only at hv; omega
                        simp only [hne, ite_false, K.mul_one]; exact hB2_01
                    | succ _ => omega
            | succ uv' =>
                cases uv' with
                | zero =>
                    cases vv with
                    | zero =>
                        have hne : Ne (Fin.mk 1 huv : Fin 2) (Fin.mk 0 hvv) :=
                          fun h => by have hv := congrArg (fun x : Fin 2 => x.val) h; dsimp only at hv; omega
                        simp only [hne, ite_false, K.mul_one]
                        exact (hB2sym z1 z0).trans hB2_01
                    | succ vv' =>
                        cases vv' with
                        | zero => simp only [ite_true, K.mul_zero]; exact hB2_11
                        | succ _ => omega
                | succ _ => omega
          have hCinv : IsInvertible K (fun u v : Fin 2 =>
              B3 (Fin.mk u.val (by omega)) (Fin.mk v.val (by omega))) := by
            rw [htop]
            let (Exists.intro Hinv (And.intro hH1 hH2)) := isInvertible_blockH K
            refine Exists.intro (matScale K (K.inv c0) Hinv) (And.intro ?_ ?_)
            . rw [matMul_scale_left, matMul_scale_right, hH1]
              funext u v; dsimp only [matScale, matId]
              by_cases h : u = v
              . subst h; simp only [ite_true, K.mul_one, K.mul_inv c0 hc0_nz]
              . simp only [h, ite_false, K.mul_zero]
            . rw [matMul_scale_left, matMul_scale_right, hH2]
              funext u v; dsimp only [matScale, matId]
              by_cases h : u = v
              . subst h; simp only [ite_true, K.mul_one, K.inv_mul hc0_nz]
              . simp only [h, ite_false, K.mul_zero]
          let (Exists.intro E' (And.intro hE'sym hschur)) := lemma3_1_block_schur K B3 hB3sym hCinv
          rw [htop] at hschur
          let (Exists.intro s' (Exists.intro t' (Exists.intro hst' (Exists.intro a' (Exists.intro b' hE'c))))) :=
            ih k' (by omega) E' hE'sym
          have hstep1 : IsCongruent K B3
              (matBlockDiag K (matScale K c0 (blockH K))
                (matCast hst' (symBlockDiag K s' t' a' b'))) :=
            isCongruent_trans K hschur (isCongruent_blockDiag K (isCongruent_refl K _) hE'c)
          let b_new : Fin (t' + 1) -> F := fun j =>
            if hj : j.val < t' then b' (Fin.mk j.val hj) else c0
          have hst_new : s' + 2 * (t' + 1) = k := by omega
          -- Cyclic shift placing the leading `2 x 2` block at the end (indices `k - 2, k - 1`).
          let shift : Fin k -> Fin k := fun i =>
            if hi : i.val < k' then Fin.mk (i.val + 2) (by omega)
            else Fin.mk (i.val - k') (by omega)
          let shiftInv : Fin k -> Fin k := fun i =>
            if hi : i.val < 2 then Fin.mk (i.val + k') (by omega)
            else Fin.mk (i.val - 2) (by omega)
          have hsh_l : forall i, shiftInv (shift i) = i := by
            intro i; dsimp only [shift, shiftInv]
            by_cases hi : i.val < k'
            . have h2 : Not (i.val + 2 < 2) := by omega
              simp only [hi, h2, dite_true, dite_false]; exact Fin.ext (by dsimp only; omega)
            . have h2 : i.val - k' < 2 := by omega
              simp only [hi, h2, dite_true, dite_false]; exact Fin.ext (by dsimp only; omega)
          have hsh_r : forall i, shift (shiftInv i) = i := by
            intro i; dsimp only [shift, shiftInv]
            by_cases hi : i.val < 2
            . have h2 : Not (i.val + k' < k') := by omega
              simp only [hi, h2, dite_true, dite_false]; exact Fin.ext (by dsimp only; omega)
            . have h2 : i.val - 2 < k' := by omega
              simp only [hi, h2, dite_true, dite_false]; exact Fin.ext (by dsimp only; omega)
          let Mmid := matCast hkeq
            (matBlockDiag K (matScale K c0 (blockH K)) (matCast hst' (symBlockDiag K s' t' a' b')))
          have hperm := isCongruent_perm K Mmid shift shiftInv hsh_l hsh_r
          have hperm_eq : (fun i j => Mmid (shift i) (shift j)) =
              matCast hst_new (symBlockDiag K s' (t' + 1) a' b_new) := by
            funext i j
            dsimp only [Mmid, shift, matCast, symBlockDiag, matBlockDiag, matScale, blockH,
              matDiag, scaledBlockHMat, b_new]
            by_cases hi : i.val < k' <;> by_cases hj : j.val < k'
            . have hi2 : Not (i.val + 2 < 2) := by omega
              have hj2 : Not (j.val + 2 < 2) := by omega
              simp only [hi, hj, hi2, hj2, dite_true, dite_false]
              have hsubi : i.val + 2 - 2 = i.val := by omega
              have hsubj : j.val + 2 - 2 = j.val := by omega
              by_cases his : i.val < s' <;> by_cases hjs : j.val < s'
              . simp only [hsubi, hsubj, his, hjs, dite_true]
              . simp only [hsubi, hsubj, his, hjs, dite_true, dite_false]
              . simp only [hsubi, hsubj, his, hjs, dite_true, dite_false]
              . simp only [hsubi, hsubj, his, hjs, dite_false]
                split
                . have hlt : (i.val - s') / 2 < t' := by omega
                  simp only [hlt, dite_true]
                . rfl
            . have hi2 : Not (i.val + 2 < 2) := by omega
              have hj2 : j.val - k' < 2 := by omega
              have hjs : Not (j.val < s') := by omega
              simp only [hi, hj, hi2, hj2, hjs, dite_true, dite_false]
              by_cases his : i.val < s'
              . simp only [his, dite_true]
              . simp only [his, dite_false]
                have hnot : Not ((i.val - s') / 2 = (j.val - s') / 2 /\
                    Ne ((i.val - s') % 2) ((j.val - s') % 2)) := by omega
                simp only [hnot, dite_false]
            . have hi2 : i.val - k' < 2 := by omega
              have hj2 : Not (j.val + 2 < 2) := by omega
              have his : Not (i.val < s') := by omega
              simp only [hi, hj, hi2, hj2, his, dite_true, dite_false]
              by_cases hjs : j.val < s'
              . simp only [hjs, dite_true]
              . simp only [hjs, dite_false]
                have hnot : Not ((i.val - s') / 2 = (j.val - s') / 2 /\
                    Ne ((i.val - s') % 2) ((j.val - s') % 2)) := by omega
                simp only [hnot, dite_false]
            . have hi2 : i.val - k' < 2 := by omega
              have hj2 : j.val - k' < 2 := by omega
              have his : Not (i.val < s') := by omega
              have hjs : Not (j.val < s') := by omega
              simp only [hi, hj, hi2, hj2, his, hjs, dite_true, dite_false]
              by_cases hij : i.val = j.val
              . have h1 : (Fin.mk (i.val - k') hi2 : Fin 2) = Fin.mk (j.val - k') hj2 :=
                  Fin.ext (by dsimp only; omega)
                have h2 : Not ((i.val - s') / 2 = (j.val - s') / 2 /\
                    Ne ((i.val - s') % 2) ((j.val - s') % 2)) := by omega
                simp only [h1, h2, ite_true, dite_false, K.mul_zero]
              . have h1 : Ne (Fin.mk (i.val - k') hi2 : Fin 2) (Fin.mk (j.val - k') hj2) :=
                  fun h => hij (by have hv := congrArg (fun x : Fin 2 => x.val) h; dsimp only at hv; omega)
                simp only [h1, ite_false, K.mul_one]
                split
                . have hnt : Not ((i.val - s') / 2 < t') := by omega
                  simp only [hnt, dite_false]
                . rename_i h; exfalso; apply h; omega
          rw [hperm_eq] at hperm
          have hB2_eq : matCast hkeq B3 = B2 := by funext u v; rfl
          have hc3 := isCongruent_matCast K hkeq hstep1
          rw [hB2_eq] at hc3
          have htot := isCongruent_trans K (isCongruent_trans K hB1c hB2c) (isCongruent_trans K hc3 hperm)
          exact Exists.intro s' (Exists.intro (t' + 1) (Exists.intro hst_new
            (Exists.intro a' (Exists.intro b_new htot))))
        . -- Zero matrix: `s = k, t = 0, a = 0`.
          have hBzero : B = matCast (Nat.add_zero k) (symBlockDiag K k 0 (fun _ => K.zero) Fin.elim0) := by
            funext i j
            dsimp only [matCast, symBlockDiag, matBlockDiag, matDiag]
            simp only [i.isLt, j.isLt, dite_true]
            by_cases hij : i = j
            . subst hij; simp only [ite_true]
              by_cases hz : B i i = K.zero
              . exact hz
              . exact False.elim (hdiag (Exists.intro i hz))
            . have hne : Ne (Fin.mk i.val i.isLt : Fin k) (Fin.mk j.val j.isLt) :=
                fun h => hij (Fin.ext (congrArg Fin.val h))
              simp only [hne, ite_false]
              by_cases hz : B i j = K.zero
              . exact hz
              . exact False.elim (hoff (Exists.intro i (Exists.intro j (And.intro hij hz))))
          exact Exists.intro k (Exists.intro 0 (Exists.intro (Nat.add_zero k)
            (Exists.intro (fun _ => K.zero) (Exists.intro Fin.elim0 (by
              rw [hBzero]; exact isCongruent_refl K _))))))

/-- Characteristic-2 predicate: `1 + 1 = 0`. -/
def IsCharTwo {F : Type} (K : FieldOps F) : Prop :=
  K.add K.one K.one = K.zero

/-- Odd-characteristic predicate: `1 + 1 /= 0`. -/
def IsCharOdd {F : Type} (K : FieldOps F) : Prop :=
  Ne (K.add K.one K.one) K.zero

/-- Squareness predicate in a field `K`. -/
def IsSquare {F : Type} (K : FieldOps F) (a : F) : Prop :=
  exists x : F, K.mul x x = a

/-- In characteristic 2, `x + x = 0`. -/
theorem charTwo_add_self {F : Type} (K : FieldOps F) (h2 : IsCharTwo K) (x : F) :
    K.add x x = K.zero := by
  have h : K.add x x = K.mul (K.add K.one K.one) x := by
    rw [K.right_distrib, K.one_mul]
  rw [h, h2, K.zero_mul]

/-- In characteristic 2, `-x = x`. -/
theorem charTwo_neg {F : Type} (K : FieldOps F) (h2 : IsCharTwo K) (x : F) :
    K.neg x = x := by
  have h : K.add x (K.neg x) = K.add x x := by rw [K.add_neg, charTwo_add_self K h2 x]
  exact K.add_left_cancel h

/-- Lemma 3.3 (Grout 2010, finite-field hypothesis explicit): every element of a finite field
of characteristic 2 is a square. -/
theorem lemma3_3_char2_finField_square {F : Type} (K : FinField F)
    (h2 : IsCharTwo K.toFieldOps) (a : F) : IsSquare K.toFieldOps a := by
  letI := K.decEq
  have hinj : forall x y : F, K.mul x x = K.mul y y -> x = y := by
    intro x y hsq
    have hprod : K.mul (K.add x y) (K.add x y) = K.zero := by
      rw [K.left_distrib, K.right_distrib, K.right_distrib, K.mul_comm y x]
      rw [K.add_assoc, <- K.add_assoc (K.mul x y) (K.mul x y), charTwo_add_self K.toFieldOps h2,
        K.zero_add, hsq, charTwo_add_self K.toFieldOps h2]
    rcases (K.mul_eq_zero_iff (K.add x y) (K.add x y)).mp hprod with hz | hz
    . have h' : K.add x y = K.add x x := by rw [hz, charTwo_add_self K.toFieldOps h2]
      exact (K.add_left_cancel h').symm
    . have h' : K.add x y = K.add x x := by rw [hz, charTwo_add_self K.toFieldOps h2]
      exact (K.add_left_cancel h').symm
  let sqs := K.elems.map (fun x => K.mul x x)
  have hnd : sqs.Nodup := nodup_map_of_inj hinj K.elems_nodup
  have hmem : Membership.mem sqs a := by
    by_cases hm : Membership.mem sqs a
    . exact hm
    . exfalso
      have hnd' : (a :: sqs).Nodup := List.nodup_cons.mpr (And.intro hm hnd)
      have hle := length_le_of_nodup_subset hnd' (fun z _ => K.mem_elems z)
      simp only [sqs, List.length_cons, List.length_map] at hle
      omega
  let (Exists.intro x (And.intro _ hx)) := List.mem_map.mp hmem
  exact Exists.intro x hx

/-- Corollary 3.4 (Grout 2010, invertibility hypothesis explicit): every invertible symmetric matrix
over a finite field of characteristic 2 is congruent to `diag(I_s, H_1, ..., H_t)`. -/
theorem corollary3_4_char2_inv_sym {F : Type} (K : FinField F) (h2 : IsCharTwo K.toFieldOps)
    {k : Nat} (B : Mat F k k) (hsym : IsSymmetric B) (hinv : IsInvertible K.toFieldOps B) :
    exists (s t : Nat) (h : s + 2 * t = k),
      IsCongruent K.toFieldOps B (matCast h (matBlockDiag K.toFieldOps (matId K.toFieldOps s)
        (blockHMat K.toFieldOps t))) := by
  let (Exists.intro s (Exists.intro t (Exists.intro hst (Exists.intro a (Exists.intro b hBc))))) :=
    lemma3_2_sym_block_diag K.toFieldOps k B hsym
  have hinv_sb : IsInvertible K.toFieldOps (symBlockDiag K.toFieldOps s t a b) := by
    have h1 := isCongruent_isInvertible K.toFieldOps hBc hinv
    have h2 := isInvertible_matCast K.toFieldOps hst.symm h1
    have heq : matCast hst.symm (matCast hst (symBlockDiag K.toFieldOps s t a b)) =
        symBlockDiag K.toFieldOps s t a b := by subst hst; rfl
    rw [heq] at h2; exact h2
  let (And.intro ha_nz hb_nz) := symBlockDiag_inv_entries K.toFieldOps hinv_sb
  let ra : Fin s -> F := fun i => Classical.choose (lemma3_3_char2_finField_square K h2 (a i))
  let rb : Fin t -> F := fun j => Classical.choose (lemma3_3_char2_finField_square K h2 (b j))
  have hra : forall i, K.mul (ra i) (ra i) = a i :=
    fun i => Classical.choose_spec (lemma3_3_char2_finField_square K h2 (a i))
  have hrb : forall j, K.mul (rb j) (rb j) = b j :=
    fun j => Classical.choose_spec (lemma3_3_char2_finField_square K h2 (b j))
  have hra_nz : forall i, Ne (ra i) K.zero := fun i hz =>
    ha_nz i (by rw [<- hra i, hz, K.zero_mul])
  have hrb_nz : forall j, Ne (rb j) K.zero := fun j hz =>
    hb_nz j (by rw [<- hrb j, hz, K.zero_mul])
  let D : Fin (s + 2 * t) -> F := fun idx =>
    if hi : idx.val < s then K.inv (ra (Fin.mk idx.val hi))
    else K.inv (rb (Fin.mk ((idx.val - s) / 2) (by omega)))
  have hD_nz : forall idx, Ne (D idx) K.zero := by
    intro idx; dsimp only [D]
    by_cases hi : idx.val < s
    . simp only [hi, dite_true]; exact field_inv_ne_zero K.toFieldOps (hra_nz _)
    . simp only [hi, dite_false]; exact field_inv_ne_zero K.toFieldOps (hrb_nz _)
  have hcongr_sb : IsCongruent K.toFieldOps (symBlockDiag K.toFieldOps s t a b)
      (matBlockDiag K.toFieldOps (matId K.toFieldOps s) (blockHMat K.toFieldOps t)) := by
    refine Exists.intro (matDiag K.toFieldOps D) (And.intro (isInvertible_diag K.toFieldOps hD_nz) ?_)
    funext i j
    have htr : matTranspose (matDiag K.toFieldOps D) = matDiag K.toFieldOps D := by
      funext u v; exact isSymmetric_diag K.toFieldOps D v u
    rw [htr]
    have hmul : matMul K.toFieldOps (matDiag K.toFieldOps D)
        (matMul K.toFieldOps (symBlockDiag K.toFieldOps s t a b) (matDiag K.toFieldOps D)) i j =
        K.mul (D i) (K.mul (symBlockDiag K.toFieldOps s t a b i j) (D j)) := by
      dsimp only [matMul, matDiag]
      rw [sumFin_single K.toFieldOps i]
      . simp only [ite_true]
        rw [sumFin_single K.toFieldOps j]
        . simp only [ite_true]
        . intro r hr; simp only [hr, ite_false, K.mul_zero]
      . intro r hr; have hne : Ne i r := Ne.symm hr; simp only [hne, ite_false, K.zero_mul]
    rw [hmul]
    dsimp only [symBlockDiag, matBlockDiag, matDiag, matId, scaledBlockHMat, blockHMat, D]
    by_cases hi : i.val < s <;> by_cases hj : j.val < s <;> simp only [hi, hj, dite_true, dite_false]
    . by_cases hij : (Fin.mk i.val hi : Fin s) = Fin.mk j.val hj
      . rw [hij]; simp only [ite_true]
        rw [<- hra (Fin.mk j.val hj), <- K.mul_assoc (K.inv _), <- K.mul_assoc (K.inv _),
          K.inv_mul (hra_nz _), K.one_mul, K.mul_inv _ (hra_nz _)]
      . simp only [hij, ite_false, K.zero_mul, K.mul_zero]
    . rw [K.zero_mul, K.mul_zero]
    . rw [K.zero_mul, K.mul_zero]
    . by_cases hc : (i.val - s) / 2 = (j.val - s) / 2 /\ Ne ((i.val - s) % 2) ((j.val - s) % 2)
      . have hL : (if (i.val - s) / 2 = (j.val - s) / 2 /\ Ne ((i.val - s) % 2) ((j.val - s) % 2)
            then K.one else K.zero) = K.one := by split; rfl; contradiction
        have hR : (if h : (i.val - s) / 2 = (j.val - s) / 2 /\ Ne ((i.val - s) % 2) ((j.val - s) % 2)
            then b (Fin.mk ((i.val - s) / 2) (by omega)) else K.zero) =
            b (Fin.mk ((i.val - s) / 2) (by omega)) := by split; rfl; contradiction
        rw [hL, hR]
        have hidx : (Fin.mk ((j.val - s) / 2) (by omega) : Fin t) = Fin.mk ((i.val - s) / 2) (by omega) :=
          Fin.ext hc.1.symm
        rw [hidx, <- hrb (Fin.mk ((i.val - s) / 2) (by omega)), <- K.mul_assoc (K.inv _),
          <- K.mul_assoc (K.inv _), K.inv_mul (hrb_nz _), K.one_mul, K.mul_inv _ (hrb_nz _)]
      . have hL : (if (i.val - s) / 2 = (j.val - s) / 2 /\ Ne ((i.val - s) % 2) ((j.val - s) % 2)
            then K.one else K.zero) = K.zero := by split; contradiction; rfl
        have hR : (if h : (i.val - s) / 2 = (j.val - s) / 2 /\ Ne ((i.val - s) % 2) ((j.val - s) % 2)
            then b (Fin.mk ((i.val - s) / 2) (by omega)) else K.zero) = K.zero := by
          split; contradiction; rfl
        rw [hL, hR, K.zero_mul, K.mul_zero]
  exact Exists.intro s (Exists.intro t (Exists.intro hst
    (isCongruent_trans K.toFieldOps hBc (isCongruent_matCast K.toFieldOps hst hcongr_sb))))

/-- Explicit `3 x 3` congruence over any field of characteristic 2: `diag(1, H) ~ I_3` via
`C = [[1, 1, 1], [1, 0, 1], [0, 1, 1]]` (`C^-1 = [[1, 0, 1], [1, 1, 0], [1, 1, 1]]`). -/
theorem char2_diag1H_congr_id3 {F : Type} (K : FieldOps F) (h2 : IsCharTwo K) :
    IsCongruent K (matBlockDiag K (matId K 1) (blockH K)) (matId K 3) := by
  let emb : Bool -> F := fun b => if b then K.one else K.zero
  have hemb_add : forall a b : Bool, K.add (emb a) (emb b) = emb (xor a b) := by
    intro a b; cases a <;> cases b <;> dsimp only [emb, xor]
    . exact K.zero_add K.zero
    . exact K.zero_add K.one
    . exact K.add_zero K.one
    . exact h2
  have hemb_mul : forall a b : Bool, K.mul (emb a) (emb b) = emb (a && b) := by
    intro a b; cases a <;> cases b <;> dsimp only [emb]
    . exact K.zero_mul K.zero
    . exact K.zero_mul K.one
    . exact K.mul_zero K.one
    . exact K.one_mul K.one
  have hsum3 : forall f : Fin 3 -> Bool,
      sumFin K 3 (fun r => emb (f r)) =
        emb (xor (f (Fin.mk 0 (by omega))) (xor (f (Fin.mk 1 (by omega))) (f (Fin.mk 2 (by omega))))) := by
    intro f
    rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero_eq, K.add_zero, hemb_add, hemb_add]
    rfl
  let Cb : Fin 3 -> Fin 3 -> Bool := fun i j =>
    match i.val, j.val with
    | 1, 1 => false
    | 2, 0 => false
    | _, _ => true
  let Cinvb : Fin 3 -> Fin 3 -> Bool := fun i j =>
    match i.val, j.val with
    | 0, 1 => false
    | 1, 2 => false
    | _, _ => true
  let Ab : Fin 3 -> Fin 3 -> Bool := fun i j =>
    match i.val, j.val with
    | 0, 0 => true
    | 1, 2 => true
    | 2, 1 => true
    | _, _ => false
  let bmul : (Fin 3 -> Fin 3 -> Bool) -> (Fin 3 -> Fin 3 -> Bool) -> Fin 3 -> Fin 3 -> Bool :=
    fun X Y i j =>
      xor (X i (Fin.mk 0 (by omega)) && Y (Fin.mk 0 (by omega)) j)
        (xor (X i (Fin.mk 1 (by omega)) && Y (Fin.mk 1 (by omega)) j)
          (X i (Fin.mk 2 (by omega)) && Y (Fin.mk 2 (by omega)) j))
  have hlift_mul : forall (X Y : Fin 3 -> Fin 3 -> Bool) (i j : Fin 3),
      matMul K (fun u v => emb (X u v)) (fun u v => emb (Y u v)) i j = emb (bmul X Y i j) := by
    intro X Y i j; dsimp only [matMul, bmul]
    rw [sumFin_congr K (fun r => hemb_mul (X i r) (Y r j)), hsum3]
  have hA_eq : matBlockDiag K (matId K 1) (blockH K) = fun i j => emb (Ab i j) := by
    funext i j; dsimp only [matBlockDiag, matId, blockH, Ab, emb]
    cases i with | mk iv hiv =>
    cases j with | mk jv hjv =>
    cases iv with
    | zero =>
        cases jv with
        | zero => rfl
        | succ jv => cases jv with
          | zero => rfl
          | succ jv => cases jv with | zero => rfl | succ _ => omega
    | succ iv => cases iv with
      | zero =>
          cases jv with
          | zero => rfl
          | succ jv => cases jv with
            | zero => rfl
            | succ jv => cases jv with | zero => rfl | succ _ => omega
      | succ iv => cases iv with
        | zero =>
            cases jv with
            | zero => rfl
            | succ jv => cases jv with
              | zero => rfl
              | succ jv => cases jv with | zero => rfl | succ _ => omega
        | succ _ => omega
  have hId_eq : matId K 3 = fun i j => emb (decide (i = j)) := by
    funext i j; dsimp only [matId, emb]
    by_cases h : i = j
    . rw [decide_eq_true h]; simp only [h, ite_true]
    . rw [decide_eq_false h]; simp only [h, ite_false]; rfl
  let C : Mat F 3 3 := fun i j => emb (Cb i j)
  let Cinv : Mat F 3 3 := fun i j => emb (Cinvb i j)
  have hinv : IsInvertible K C := by
    refine Exists.intro Cinv (And.intro ?_ ?_)
    . funext i j; rw [hlift_mul, hId_eq]; apply congrArg emb; revert i j; decide
    . funext i j; rw [hlift_mul, hId_eq]; apply congrArg emb; revert i j; decide
  refine Exists.intro C (And.intro hinv ?_)
  funext i j
  rw [hA_eq, hId_eq]
  have h1 : matMul K (fun u v => emb (Ab u v)) C = fun u v => emb (bmul Ab Cb u v) := by
    funext u v; exact hlift_mul Ab Cb u v
  rw [h1]
  have h2' : matTranspose C = fun u v => emb (Cb v u) := rfl
  rw [h2', hlift_mul (fun u v => Cb v u) (bmul Ab Cb)]
  apply congrArg emb; revert i j; decide

/-- Associativity of `matBlockDiag` up to `matCast`. -/
theorem matBlockDiag_assoc {F : Type} (K : FieldOps F) {a b c : Nat}
    (A : Mat F a a) (B : Mat F b b) (C : Mat F c c) :
    matBlockDiag K A (matBlockDiag K B C) =
      matCast (Nat.add_assoc a b c) (matBlockDiag K (matBlockDiag K A B) C) := by
  funext i j; dsimp only [matCast, matBlockDiag]
  by_cases hi1 : i.val < a <;> by_cases hj1 : j.val < a
  . have hi2 : i.val < a + b := by omega
    have hj2 : j.val < a + b := by omega
    simp only [hi1, hj1, hi2, hj2, dite_true]
  . have hi2 : i.val < a + b := by omega
    by_cases hj2 : j.val < a + b <;> simp only [hi1, hj1, hi2, hj2, dite_true, dite_false]
  . have hj2 : j.val < a + b := by omega
    by_cases hi2 : i.val < a + b <;> simp only [hi1, hj1, hi2, hj2, dite_true, dite_false]
  . by_cases hi2 : i.val < a + b <;> by_cases hj2 : j.val < a + b
    . have hi' : i.val - a < b := by omega
      have hj' : j.val - a < b := by omega
      simp only [hi1, hj1, hi2, hj2, hi', hj', dite_true, dite_false]
    . have hi' : i.val - a < b := by omega
      have hj' : Not (j.val - a < b) := by omega
      simp only [hi1, hj1, hi2, hj2, hi', hj', dite_true, dite_false]
    . have hi' : Not (i.val - a < b) := by omega
      have hj' : j.val - a < b := by omega
      simp only [hi1, hj1, hi2, hj2, hi', hj', dite_true, dite_false]
    . have hi' : Not (i.val - a < b) := by omega
      have hj' : Not (j.val - a < b) := by omega
      simp only [hi1, hj1, hi2, hj2, hi', hj', dite_false]
      congr 1 <;> (apply Fin.ext; dsimp only; omega)

/-- Helper: in characteristic 2, `diag(I_{s'+1}, H_1, ..., H_t)` is congruent to `I_{s'+1+2t}`. -/
private theorem char2_id_succ_blockH_congr_id {F : Type} (K : FieldOps F) (h2 : IsCharTwo K) :
    forall (t s' : Nat),
      IsCongruent K (matBlockDiag K (matId K (s' + 1)) (blockHMat K t)) (matId K ((s' + 1) + 2 * t))
  | 0, s' => by
      have heq : matBlockDiag K (matId K (s' + 1)) (blockHMat K 0) = matId K ((s' + 1) + 2 * 0) := by
        funext i j; dsimp only [matBlockDiag, matId]
        have hi : i.val < s' + 1 := i.isLt
        have hj : j.val < s' + 1 := j.isLt
        simp only [hi, hj, dite_true]
      rw [heq]; exact isCongruent_refl K _
  | t + 1, s' => by
      rw [blockHMat_succ, matBlockDiag_assoc]
      have h1 : IsCongruent K
          (matBlockDiag K (matBlockDiag K (matId K (s' + 1)) (blockHMat K t)) (blockH K))
          (matBlockDiag K (matId K ((s' + 1) + 2 * t)) (blockH K)) :=
        isCongruent_blockDiag K (char2_id_succ_blockH_congr_id K h2 t s') (isCongruent_refl K _)
      let m := s' + 2 * t
      have hm1 : m + 1 = (s' + 1) + 2 * t := by omega
      have h2_eq : matBlockDiag K (matId K ((s' + 1) + 2 * t)) (blockH K) =
          matCast (by omega : m + (1 + 2) = ((s' + 1) + 2 * t) + 2)
            (matBlockDiag K (matId K m) (matBlockDiag K (matId K 1) (blockH K))) := by
        rw [matBlockDiag_assoc, matBlockDiag_id]
        funext i j; dsimp only [matCast, matBlockDiag, matId]
        by_cases hi : i.val < (s' + 1) + 2 * t <;> by_cases hj : j.val < (s' + 1) + 2 * t
        . have hi' : i.val < m + 1 := by omega
          have hj' : j.val < m + 1 := by omega
          simp only [hi, hj, hi', hj', dite_true]
          by_cases hij : i.val = j.val
          . have h1' : (Fin.mk i.val hi : Fin ((s' + 1) + 2 * t)) = Fin.mk j.val hj := Fin.ext hij
            have h2' : (Fin.mk i.val hi' : Fin (m + 1)) = Fin.mk j.val hj' := Fin.ext hij
            simp only [h1', h2', ite_true]
          . have h1' : Ne (Fin.mk i.val hi : Fin ((s' + 1) + 2 * t)) (Fin.mk j.val hj) :=
              fun hc => hij (congrArg (fun x : Fin ((s' + 1) + 2 * t) => x.val) hc)
            have h2' : Ne (Fin.mk i.val hi' : Fin (m + 1)) (Fin.mk j.val hj') :=
              fun hc => hij (congrArg (fun x : Fin (m + 1) => x.val) hc)
            simp only [h1', h2', ite_false]
        . have hi' : i.val < m + 1 := by omega
          have hj' : Not (j.val < m + 1) := by omega
          simp only [hi, hj, hi', hj', dite_true, dite_false]
        . have hi' : Not (i.val < m + 1) := by omega
          have hj' : j.val < m + 1 := by omega
          simp only [hi, hj, hi', hj', dite_true, dite_false]
        . have hi' : Not (i.val < m + 1) := by omega
          have hj' : Not (j.val < m + 1) := by omega
          simp only [hi, hj, hi', hj', dite_false]
          congr 1 <;> (apply Fin.ext; dsimp only; omega)
      have h3 : IsCongruent K
          (matBlockDiag K (matId K m) (matBlockDiag K (matId K 1) (blockH K)))
          (matId K (m + 3)) := by
        rw [<- matBlockDiag_id K m 3]
        exact isCongruent_blockDiag K (isCongruent_refl K _) (char2_diag1H_congr_id3 K h2)
      have h4 := isCongruent_matCast K (by omega : m + (1 + 2) = ((s' + 1) + 2 * t) + 2) h3
      rw [<- h2_eq] at h4
      have h5 := isCongruent_matCast K (Nat.add_assoc (s' + 1) (2 * t) 2) (isCongruent_trans K h1 h4)
      have h6 : matCast (Nat.add_assoc (s' + 1) (2 * t) 2)
          (matCast (by omega : m + (1 + 2) = ((s' + 1) + 2 * t) + 2) (matId K (m + 3))) =
          matId K ((s' + 1) + 2 * (t + 1)) := by
        funext i j; dsimp only [matCast, matId]
        by_cases hij : i = j
        . subst hij; simp only [ite_true]
        . have hne : Ne (Fin.mk i.val (by omega) : Fin (m + 3)) (Fin.mk j.val (by omega)) :=
            fun hc => hij (Fin.ext (congrArg (fun x : Fin (m + 3) => x.val) hc))
          simp only [hij, hne, ite_false]
      rw [h6] at h5
      exact h5

/-- Lemma 3.5 (Grout 2010, characteristic-2 hypothesis explicit): over a field of characteristic 2,
if a symmetric matrix `B` has zero diagonal, then `v^t B v = 0` for all `v`, and every matrix
congruent to `B` also has zero diagonal. -/
theorem lemma3_5_char2_zeroDiag_invariant {F : Type} (K : FieldOps F) (h2 : IsCharTwo K)
    {k : Nat} {B : Mat F k k} (hsym : IsSymmetric B) (hdiag : forall i, B i i = K.zero) :
    (forall v : Fin k -> F, quadForm K B v v = K.zero) /\
    (forall B' : Mat F k k, IsCongruent K B B' -> forall i, B' i i = K.zero) := by
  have hq : forall v : Fin k -> F, quadForm K B v v = K.zero := by
    intro v
    dsimp only [quadForm]
    apply sumFin_skew_eq_zero K k
    . intro i; rw [hdiag i, K.zero_mul, K.mul_zero]
    . intro i j
      rw [charTwo_neg K h2, hsym i j, <- K.mul_assoc (v i), K.mul_comm (v i) (B j i),
        K.mul_assoc, K.mul_comm (v i) (v j), <- K.mul_assoc, K.mul_comm (B j i) (v j), K.mul_assoc]
  refine And.intro hq (fun B' (Exists.intro C (And.intro _ hEq)) i => ?_)
  rw [hEq, congr_entry_eq_quadForm]
  exact hq (colVec C i)

/-- Counterexample witnessing why characteristic 2 is essential in Lemma 3.5: over `GF(3)`,
the zero-diagonal symmetric matrix `H = [[0, 1], [1, 0]]` is congruent to `diag(2, 1)`. -/
theorem lemma3_5_fails_gf3 :
    let B : Mat (Fin 3) 2 2 := blockH gf3.toFieldOps
    let D : Mat (Fin 3) 2 2 := matDiag gf3.toFieldOps (fun i => if i.val = 0 then (2 : Fin 3) else 1)
    IsSymmetric B /\ (forall i, B i i = gf3.zero) /\ IsCongruent gf3.toFieldOps B D /\
      Ne (D (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))) gf3.zero := by
  let P : Mat (Fin 3) 2 2 := fun i j =>
    match i.val, j.val with
    | 0, 1 => (2 : Fin 3)
    | _, _ => (1 : Fin 3)
  let Pinv : Mat (Fin 3) 2 2 := fun i j =>
    match i.val, j.val with
    | 1, 0 => (1 : Fin 3)
    | _, _ => (2 : Fin 3)
  refine And.intro (isSymmetric_blockH gf3.toFieldOps)
    (And.intro (fun i => by dsimp only [blockH]; simp only [ite_true])
      (And.intro (Exists.intro P (And.intro (Exists.intro Pinv (And.intro ?_ ?_)) ?_)) ?_))
  . funext i j; revert i j; decide
  . funext i j; revert i j; decide
  . funext i j; revert i j; decide
  . decide

/-- Lemma 3.6 (Grout 2010): Classification of invertible symmetric `k x k` matrices over a finite
field of characteristic 2. For odd `k`, every such matrix is congruent to `I_k`; for even
`k = 2 * m`, every such matrix is congruent to either `I_{2m}` or `blockHMat K m`, and the two
classes are not even projectively congruent when `m >= 1`. -/
theorem lemma3_6_char2_classification {F : Type} (K : FinField F) (h2 : IsCharTwo K.toFieldOps) :
    (forall (k : Nat), k % 2 = 1 -> forall (B : Mat F k k),
      IsSymmetric B -> IsInvertible K.toFieldOps B ->
      IsCongruent K.toFieldOps B (matId K.toFieldOps k)) /\
    (forall (m : Nat) (B : Mat F (2 * m) (2 * m)),
      IsSymmetric B -> IsInvertible K.toFieldOps B ->
      IsCongruent K.toFieldOps B (matId K.toFieldOps (2 * m)) \/
        IsCongruent K.toFieldOps B (blockHMat K.toFieldOps m)) /\
    (forall (m : Nat), 1 <= m ->
      Not (IsProjCongruent K.toFieldOps (blockHMat K.toFieldOps m) (matId K.toFieldOps (2 * m)))) := by
  have hcast_id : forall {a b : Nat} (h : a = b),
      matCast h (matId K.toFieldOps a) = matId K.toFieldOps b := by
    intro a b h; subst h; rfl
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro k hkodd B hsym hinv
    let (Exists.intro s (Exists.intro t (Exists.intro hst hBc))) :=
      corollary3_4_char2_inv_sym K h2 B hsym hinv
    cases s with
    | zero => omega
    | succ s' =>
        have hstep := isCongruent_matCast K.toFieldOps hst (char2_id_succ_blockH_congr_id K.toFieldOps h2 t s')
        rw [hcast_id hst] at hstep
        exact isCongruent_trans K.toFieldOps hBc hstep
  . intro m B hsym hinv
    let (Exists.intro s (Exists.intro t (Exists.intro hst hBc))) :=
      corollary3_4_char2_inv_sym K h2 B hsym hinv
    cases s with
    | zero =>
        have htm : t = m := by omega
        subst htm
        have h0eq : matCast hst (matBlockDiag K.toFieldOps (matId K.toFieldOps 0)
            (blockHMat K.toFieldOps t)) = blockHMat K.toFieldOps t := by
          funext i j; dsimp only [matCast, matBlockDiag]
          have h0i : Not (i.val < 0) := Nat.not_lt_zero _
          have h0j : Not (j.val < 0) := Nat.not_lt_zero _
          simp only [h0i, h0j, dite_false]
          rfl
        rw [h0eq] at hBc
        exact Or.inr hBc
    | succ s' =>
        have hstep := isCongruent_matCast K.toFieldOps hst (char2_id_succ_blockH_congr_id K.toFieldOps h2 t s')
        rw [hcast_id hst] at hstep
        exact Or.inl (isCongruent_trans K.toFieldOps hBc hstep)
  . intro m hm (Exists.intro d (Exists.intro C (And.intro _ (And.intro hC hEq))))
    have hdiag0 : forall i, (matMul K.toFieldOps (matTranspose C)
        (matMul K.toFieldOps (blockHMat K.toFieldOps m) C)) i i = K.zero :=
      (lemma3_5_char2_zeroDiag_invariant K.toFieldOps h2 (isSymmetric_blockHMat K.toFieldOps m)
        (blockHMat_diag_zero K.toFieldOps m)).2 _ (Exists.intro C (And.intro hC rfl))
    have h00 := congrFun (congrFun hEq (Fin.mk 0 (by omega))) (Fin.mk 0 (by omega))
    dsimp only [matId, matScale] at h00
    simp only [ite_true] at h00
    rw [hdiag0, K.mul_zero] at h00
    exact K.zero_ne_one h00.symm

/-- In odd characteristic, `-x /= x` for every nonzero `x`. -/
theorem charOdd_neg_ne_self {F : Type} (K : FieldOps F) (hodd : IsCharOdd K) {x : F}
    (hx : Ne x K.zero) : Ne (K.neg x) x := by
  intro heq
  have h0 : K.mul (K.add K.one K.one) x = K.zero := by
    rw [K.right_distrib, K.one_mul]
    have h1 := congrArg (fun z => K.add z x) heq
    rw [K.neg_add] at h1
    exact h1.symm
  exact K.mul_ne_zero hodd hx h0

/-- List of all nonzero elements of a finite field `K`. -/
def nzElems {F : Type} (K : FinField F) : List F :=
  letI := K.decEq
  K.elems.filter (fun x => decide (Ne x K.zero))

/-- Membership in `nzElems K` characterizes nonzero elements. -/
theorem mem_nzElems_iff {F : Type} (K : FinField F) (x : F) :
    Membership.mem (nzElems K) x <-> Ne x K.zero := by
  dsimp only [nzElems]
  letI := K.decEq
  rw [List.mem_filter]
  exact Iff.intro (fun h => of_decide_eq_true h.2)
    (fun hx => And.intro (K.mem_elems x) (decide_eq_true hx))

/-- `nzElems K` is duplicate-free. -/
theorem nodup_nzElems {F : Type} (K : FinField F) : (nzElems K).Nodup := by
  dsimp only [nzElems]; exact nodup_filter _ K.elems_nodup

/-- `|F_q^*| + 1 = q`. -/
theorem nzElems_length {F : Type} (K : FinField F) :
    (nzElems K).length + 1 = K.elems.length := by
  letI := K.decEq
  have h0not : Not (Membership.mem (nzElems K) K.zero) :=
    fun hm => ((mem_nzElems_iff K K.zero).mp hm) rfl
  have hnd : (K.zero :: nzElems K).Nodup := List.nodup_cons.mpr (And.intro h0not (nodup_nzElems K))
  have h1 := length_le_of_nodup_subset hnd (fun x _ => K.mem_elems x)
  have h2 : K.elems.length <= (K.zero :: nzElems K).length :=
    length_le_of_nodup_subset K.elems_nodup (fun x _ => by
      by_cases hx : x = K.zero
      . subst hx; exact List.mem_cons_self
      . exact List.mem_cons_of_mem _ ((mem_nzElems_iff K x).mpr hx))
  rw [List.length_cons] at h1 h2
  omega

/-- Duplicate-free list of all nonzero squares in `K`. -/
def nzSquares {F : Type} (K : FinField F) : List F :=
  letI := K.decEq
  dedupList ((nzElems K).map (fun x => K.mul x x))

/-- Membership in `nzSquares K` characterizes nonzero squares. -/
theorem mem_nzSquares_iff {F : Type} (K : FinField F) (s : F) :
    Membership.mem (nzSquares K) s <-> Ne s K.zero /\ IsSquare K.toFieldOps s := by
  dsimp only [nzSquares]
  letI := K.decEq
  rw [mem_dedupList, List.mem_map]
  constructor
  . intro (Exists.intro x (And.intro hx heq))
    have hxn := (mem_nzElems_iff K x).mp hx
    exact And.intro (by rw [<- heq]; exact K.mul_ne_zero hxn hxn) (Exists.intro x heq)
  . intro (And.intro hsn (Exists.intro x heq))
    have hxn : Ne x K.zero := fun hz => hsn (by rw [<- heq, hz, K.zero_mul])
    exact Exists.intro x (And.intro ((mem_nzElems_iff K x).mpr hxn) heq)

/-- `nzSquares K` is duplicate-free. -/
theorem nodup_nzSquares {F : Type} (K : FinField F) : (nzSquares K).Nodup := by
  dsimp only [nzSquares]; letI := K.decEq; exact nodup_dedupList _

/-- In odd characteristic, `x |-> x^2` is exactly 2-to-1 on `F_q^*`, so `2 * |nzSquares| = q - 1`. -/
theorem nzSquares_length_double {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps) :
    2 * (nzSquares K).length = (nzElems K).length := by
  letI := K.decEq
  symm
  refine list_length_eq_mul_of_const_fiber 2 (fun x => K.mul x x) (nzSquares K) (nzElems K)
    (nodup_nzSquares K) ?_ ?_
  . intro x hx
    have hxn := (mem_nzElems_iff K x).mp hx
    exact (mem_nzSquares_iff K (K.mul x x)).mpr
      (And.intro (K.mul_ne_zero hxn hxn) (Exists.intro x rfl))
  . intro y hy
    let (And.intro hyn (Exists.intro a ha)) := (mem_nzSquares_iff K y).mp hy
    have han : Ne a K.zero := fun hz => hyn (by rw [<- ha, hz, K.zero_mul])
    have hna_n : Ne (K.neg a) K.zero := fun hz => han (by rw [<- K.neg_neg a, hz, K.neg_zero])
    have hne_pair : Ne a (K.neg a) := Ne.symm (charOdd_neg_ne_self K.toFieldOps hodd han)
    let fib := (nzElems K).filter (fun x => decide (K.mul x x = y))
    have hfib_nd : fib.Nodup := nodup_filter _ (nodup_nzElems K)
    have hpair_nd : ([a, K.neg a] : List F).Nodup :=
      List.nodup_cons.mpr (And.intro (fun hm => hne_pair (List.mem_singleton.mp hm))
        (nodup_singleton (K.neg a)))
    have h1 : fib.length <= ([a, K.neg a] : List F).length := by
      apply length_le_of_nodup_subset hfib_nd
      intro x hx
      have hxf := List.mem_filter.mp hx
      have hsq : K.mul x x = K.mul a a := (of_decide_eq_true hxf.2).trans ha.symm
      have hdiff : K.mul (K.sub x a) (K.add x a) = K.zero := by
        rw [K.sub_mul, K.left_distrib, K.left_distrib, K.mul_comm a x]
        have h1' : K.sub (K.add (K.mul x x) (K.mul x a)) (K.add (K.mul x a) (K.mul a a)) = K.zero := by
          rw [hsq, K.add_comm (K.mul a a) (K.mul x a), K.sub_self]
        exact h1'
      rcases (K.mul_eq_zero_iff _ _).mp hdiff with hxa | hxa
      . have heq := (K.sub_eq_zero_iff x a).mp hxa
        rw [heq]; exact List.mem_cons_self
      . have heq : x = K.neg a := by
          have h' : K.add x a = K.add (K.neg a) a := by rw [hxa, K.neg_add]
          exact field_add_right_cancel K.toFieldOps h'
        rw [heq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have h2 : ([a, K.neg a] : List F).length <= fib.length := by
      apply length_le_of_nodup_subset hpair_nd
      intro x hx
      rcases List.mem_cons.mp hx with heq | hx2
      . rw [heq]
        exact List.mem_filter.mpr (And.intro ((mem_nzElems_iff K a).mpr han) (decide_eq_true ha))
      . have heq := List.mem_singleton.mp hx2
        rw [heq]
        refine List.mem_filter.mpr (And.intro ((mem_nzElems_iff K (K.neg a)).mpr hna_n) ?_)
        exact decide_eq_true (by rw [field_neg_mul_neg, ha])
    have hlen : ([a, K.neg a] : List F).length = 2 := rfl
    rw [hlen] at h1 h2
    exact Nat.le_antisymm h1 h2

/-- Every finite field of odd characteristic has at least `3` elements (`0, 1, -1`). -/
theorem finField_odd_card_ge_three {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps) :
    3 <= K.elems.length := by
  letI := K.decEq
  have h1n : Ne K.one K.zero := Ne.symm K.zero_ne_one
  have hm1n : Ne (K.neg K.one) K.zero := fun hz =>
    h1n (by rw [<- K.neg_neg K.one, hz, K.neg_zero])
  have h1m1 : Ne K.one (K.neg K.one) := Ne.symm (charOdd_neg_ne_self K.toFieldOps hodd h1n)
  have hnd : ([K.zero, K.one, K.neg K.one] : List F).Nodup := by
    refine List.nodup_cons.mpr (And.intro ?_ (List.nodup_cons.mpr (And.intro ?_ (nodup_singleton _))))
    . intro hm; rcases List.mem_cons.mp hm with h | h
      . exact K.zero_ne_one h
      . exact hm1n (List.mem_singleton.mp h).symm
    . intro hm; exact h1m1 (List.mem_singleton.mp hm)
  exact length_le_of_nodup_subset hnd (fun x _ => K.mem_elems x)

/-- Every finite field of odd characteristic contains a nonsquare element `nu /= 0`. -/
theorem finField_odd_exists_nonsquare {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps) :
    exists nu : F, Ne nu K.zero /\ Not (IsSquare K.toFieldOps nu) := by
  letI := K.decEq
  have h3 := finField_odd_card_ge_three K hodd
  have hnz := nzElems_length K
  have hsq := nzSquares_length_double K hodd
  by_cases hall : forall x : F, Membership.mem (nzElems K) x -> Membership.mem (nzSquares K) x
  . exfalso
    have hle := length_le_of_nodup_subset (nodup_nzElems K) hall
    omega
  . have hex : exists x : F, Membership.mem (nzElems K) x /\ Not (Membership.mem (nzSquares K) x) := by
      have haux : forall L : List F, (Not (forall x, Membership.mem L x -> Membership.mem (nzSquares K) x)) ->
          exists x, Membership.mem L x /\ Not (Membership.mem (nzSquares K) x) := by
        intro L
        induction L with
        | nil => intro h; exfalso; exact h (fun _ hx => False.elim (List.not_mem_nil hx))
        | cons a as ih =>
            intro h
            by_cases ha : Membership.mem (nzSquares K) a
            . have hrest : Not (forall x, Membership.mem as x -> Membership.mem (nzSquares K) x) :=
                fun hr => h (fun x hx => (List.mem_cons.mp hx).elim (fun r => by rw [r]; exact ha) (hr x))
              let (Exists.intro x (And.intro hxm hxns)) := ih hrest
              exact Exists.intro x (And.intro (List.mem_cons_of_mem _ hxm) hxns)
            . exact Exists.intro a (And.intro List.mem_cons_self ha)
      exact haux (nzElems K) hall
    let (Exists.intro nu (And.intro hnum hnun)) := hex
    have hnz_nu := (mem_nzElems_iff K nu).mp hnum
    exact Exists.intro nu (And.intro hnz_nu (fun hsq_nu =>
      hnun ((mem_nzSquares_iff K nu).mpr (And.intro hnz_nu hsq_nu))))

/-- Multiplying a nonsquare by a nonzero square yields a nonsquare. -/
theorem odd_nonsquare_mul_square_not_square {F : Type} (K : FieldOps F) {nu b : F}
    (hnu : Not (IsSquare K nu)) (hb : Ne b K.zero) :
    Not (IsSquare K (K.mul nu (K.mul b b))) := by
  intro (Exists.intro c hc)
  apply hnu
  refine Exists.intro (K.mul c (K.inv b)) ?_
  have h1 : K.mul (K.mul c (K.inv b)) (K.mul c (K.inv b)) =
      K.mul (K.mul c c) (K.mul (K.inv b) (K.inv b)) := by
    rw [K.mul_assoc c (K.inv b), <- K.mul_assoc (K.inv b) c (K.inv b),
      K.mul_comm (K.inv b) c, K.mul_assoc c (K.inv b) (K.inv b), <- K.mul_assoc]
  rw [h1, hc, K.mul_assoc nu, K.mul_assoc b b, <- K.mul_assoc b (K.inv b) (K.inv b),
    K.mul_inv b hb, K.one_mul, K.mul_inv b hb, K.mul_one]

/-- In a finite field of odd characteristic, every nonsquare equals `nu * b^2` for any fixed
nonsquare `nu`. -/
theorem odd_nonsquare_repr {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps)
    {nu x : F} (hnu : Not (IsSquare K.toFieldOps nu)) (hx : Not (IsSquare K.toFieldOps x)) :
    exists b : F, Ne b K.zero /\ x = K.mul nu (K.mul b b) := by
  letI := K.decEq
  have hnu_nz : Ne nu K.zero := fun hz => hnu (Exists.intro K.zero (by rw [hz, K.zero_mul]))
  have hx_nz : Ne x K.zero := fun hz => hx (Exists.intro K.zero (by rw [hz, K.zero_mul]))
  let coset := (nzSquares K).map (K.mul nu)
  have hcoset_nd : coset.Nodup :=
    nodup_map_of_inj (fun _ _ h => field_mul_left_cancel K.toFieldOps hnu_nz h) (nodup_nzSquares K)
  let comb := nzSquares K ++ coset
  have hcomb_nd : comb.Nodup := by
    refine List.nodup_append.mpr (And.intro (nodup_nzSquares K) (And.intro hcoset_nd ?_))
    intro a ha b hb heq
    subst heq
    let (Exists.intro s (And.intro hs heqs)) := List.mem_map.mp hb
    let (And.intro hsn (Exists.intro r hr)) := (mem_nzSquares_iff K s).mp hs
    have hrn : Ne r K.zero := fun hz => hsn (by rw [<- hr, hz, K.zero_mul])
    have hasq := ((mem_nzSquares_iff K _).mp ha).2
    rw [<- heqs, <- hr] at hasq
    exact odd_nonsquare_mul_square_not_square K.toFieldOps hnu hrn hasq
  have hcomb_sub : forall z, Membership.mem comb z -> Membership.mem (nzElems K) z := by
    intro z hz
    rcases List.mem_append.mp hz with h1 | h2
    . exact (mem_nzElems_iff K z).mpr ((mem_nzSquares_iff K z).mp h1).1
    . let (Exists.intro s (And.intro hs heqs)) := List.mem_map.mp h2
      rw [<- heqs]
      exact (mem_nzElems_iff K _).mpr (K.mul_ne_zero hnu_nz ((mem_nzSquares_iff K s).mp hs).1)
  have hmem_comb : Membership.mem comb x := by
    by_cases hm : Membership.mem comb x
    . exact hm
    . exfalso
      have hnd' : (x :: comb).Nodup := List.nodup_cons.mpr (And.intro hm hcomb_nd)
      have hle := length_le_of_nodup_subset hnd' (fun z hz =>
        (List.mem_cons.mp hz).elim (fun r => by rw [r]; exact (mem_nzElems_iff K x).mpr hx_nz)
          (hcomb_sub z))
      have hlen : comb.length = (nzElems K).length := by
        dsimp only [comb, coset]
        rw [List.length_append, List.length_map, <- Nat.two_mul, nzSquares_length_double K hodd]
      rw [List.length_cons, hlen] at hle
      omega
  rcases List.mem_append.mp hmem_comb with h1 | h2
  . exact False.elim (hx ((mem_nzSquares_iff K x).mp h1).2)
  . let (Exists.intro s (And.intro hs heqs)) := List.mem_map.mp h2
    let (And.intro hsn (Exists.intro b hb)) := (mem_nzSquares_iff K s).mp hs
    have hbn : Ne b K.zero := fun hz => hsn (by rw [<- hb, hz, K.zero_mul])
    exact Exists.intro b (And.intro hbn (by rw [<- heqs, <- hb]))

/-- Product of two nonsquares in an odd-characteristic finite field is a square. -/
theorem odd_nonsquare_mul_nonsquare_isSquare {F : Type} (K : FinField F)
    (hodd : IsCharOdd K.toFieldOps) {a b : F}
    (ha : Not (IsSquare K.toFieldOps a)) (hb : Not (IsSquare K.toFieldOps b)) :
    IsSquare K.toFieldOps (K.mul a b) := by
  let (Exists.intro c (And.intro _ hbc)) := odd_nonsquare_repr K hodd ha hb
  refine Exists.intro (K.mul a c) ?_
  rw [hbc, K.mul_assoc a c, <- K.mul_assoc c a c, K.mul_comm c a, K.mul_assoc a c c,
    <- K.mul_assoc a a (K.mul c c)]

/-- Lemma 3.7 (Grout 2010): Every element of a finite field of odd characteristic is a sum of
two squares: `c^2 + d^2 = nu`. -/
theorem lemma3_7_odd_sum_two_squares {F : Type} (K : FinField F)
    (hodd : IsCharOdd K.toFieldOps) (nu : F) :
    exists c d : F, K.add (K.mul c c) (K.mul d d) = nu := by
  letI := K.decEq
  let allSq : List F := K.zero :: nzSquares K
  have h0not : Not (Membership.mem (nzSquares K) K.zero) :=
    fun hm => ((mem_nzSquares_iff K K.zero).mp hm).1 rfl
  have hallSq_nd : allSq.Nodup := List.nodup_cons.mpr (And.intro h0not (nodup_nzSquares K))
  have hallSq_mem : forall s, Membership.mem allSq s -> IsSquare K.toFieldOps s := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    . exact Exists.intro K.zero (K.zero_mul K.zero)
    . exact ((mem_nzSquares_iff K s).mp hs').2
  let shifted : List F := allSq.map (fun s => K.sub nu s)
  have hsh_nd : shifted.Nodup := nodup_map_of_inj (fun a b h => by
    dsimp only [FieldOps.sub] at h
    have h1 := K.add_left_cancel h
    rw [<- K.neg_neg a, <- K.neg_neg b, h1]) hallSq_nd
  have hlen : (allSq ++ shifted).length = K.elems.length + 1 := by
    dsimp only [allSq, shifted]
    rw [List.length_append, List.length_map, List.length_cons]
    have h1 := nzSquares_length_double K hodd
    have h2 := nzElems_length K
    omega
  have hnot_disj : Not (forall a, Membership.mem allSq a -> Not (Membership.mem shifted a)) := by
    intro hdisj
    have hnd : (allSq ++ shifted).Nodup :=
      List.nodup_append.mpr (And.intro hallSq_nd (And.intro hsh_nd (fun a ha b hb heq =>
        hdisj a ha (by rw [heq]; exact hb))))
    have hle := length_le_of_nodup_subset hnd (fun z _ => K.mem_elems z)
    omega
  have hex : exists a, Membership.mem allSq a /\ Membership.mem shifted a := by
    have haux : forall L : List F, (Not (forall a, Membership.mem L a -> Not (Membership.mem shifted a))) ->
        exists a, Membership.mem L a /\ Membership.mem shifted a := by
      intro L
      induction L with
      | nil => intro h; exfalso; exact h (fun _ hm => False.elim (List.not_mem_nil hm))
      | cons a as ih =>
          intro h
          by_cases ha : Membership.mem shifted a
          . exact Exists.intro a (And.intro List.mem_cons_self ha)
          . have hrest : Not (forall x, Membership.mem as x -> Not (Membership.mem shifted x)) :=
              fun hr => h (fun x hx => (List.mem_cons.mp hx).elim (fun r => by rw [r]; exact ha) (hr x))
            let (Exists.intro x (And.intro hxm hxsh)) := ih hrest
            exact Exists.intro x (And.intro (List.mem_cons_of_mem _ hxm) hxsh)
    exact haux allSq hnot_disj
  let (Exists.intro s1 (And.intro hs1 hs1_sh)) := hex
  let (Exists.intro s2 (And.intro hs2 heq)) := List.mem_map.mp hs1_sh
  let (Exists.intro c hc) := hallSq_mem s1 hs1
  let (Exists.intro d hd) := hallSq_mem s2 hs2
  refine Exists.intro c (Exists.intro d ?_)
  rw [hc, hd, <- heq, K.sub_add_cancel]

/-- Helper: `prodFin` over `Fin 0` is `K.one`. -/
private theorem prodFin_zero_eq {F : Type} (K : FieldOps F) (f : Fin 0 -> F) :
    prodFin K 0 f = K.one := rfl

/-- Helper: `matBlockDiag` of two diagonal matrices is diagonal. -/
private theorem matBlockDiag_matDiag {F : Type} (K : FieldOps F) {m n : Nat}
    (d1 : Fin m -> F) (d2 : Fin n -> F) :
    matBlockDiag K (matDiag K d1) (matDiag K d2) =
      matDiag K (fun i : Fin (m + n) =>
        if hi : i.val < m then d1 (Fin.mk i.val hi) else d2 (Fin.mk (i.val - m) (by omega))) := by
  funext i j; dsimp only [matBlockDiag, matDiag]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp only [hi, hj, dite_true, dite_false]
  . by_cases hij : i = j
    . subst hij; simp only [ite_true]
    . have hne : Ne (Fin.mk i.val hi : Fin m) (Fin.mk j.val hj) :=
        fun hc => hij (Fin.ext (congrArg (fun x : Fin m => x.val) hc))
      simp only [hij, hne, ite_false]
  . have hne : Ne i j := fun hc => hj (by rw [<- hc]; exact hi)
    simp only [hne, ite_false]
  . have hne : Ne i j := fun hc => hi (by rw [hc]; exact hj)
    simp only [hne, ite_false]
  . by_cases hij : i = j
    . subst hij; simp only [ite_true]
    . have hne : Ne (Fin.mk (i.val - m) (by omega) : Fin n) (Fin.mk (j.val - m) (by omega)) :=
        fun hc => hij (Fin.ext (by
          have hv := congrArg (fun x : Fin n => x.val) hc; dsimp only at hv; omega))
      simp only [hij, hne, ite_false]

/-- Helper: prove equality of two `2 x 2` matrices by checking the `4` corner entries. -/
private theorem mat2_ext {F : Type} {A B : Mat F 2 2}
    (h00 : A (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)) = B (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)))
    (h01 : A (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) = B (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)))
    (h10 : A (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)) = B (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)))
    (h11 : A (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) = B (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega))) :
    A = B := by
  funext i j; cases i with | mk iv hiv => cases j with | mk jv hjv =>
  cases iv with
  | zero => cases jv with | zero => exact h00 | succ jv => cases jv with | zero => exact h01 | succ _ => omega
  | succ iv => cases iv with
    | zero => cases jv with | zero => exact h10 | succ jv => cases jv with | zero => exact h11 | succ _ => omega
    | succ _ => omega

/-- Helper: `2 x 2` matrix product entry formula. -/
private theorem mat2Mul_entry {F : Type} (K : FieldOps F) (A B : Mat F 2 2) (i j : Fin 2) :
    matMul K A B i j =
      K.add (K.mul (A i (Fin.mk 0 (by omega))) (B (Fin.mk 0 (by omega)) j))
        (K.mul (A i (Fin.mk 1 (by omega))) (B (Fin.mk 1 (by omega)) j)) := by
  dsimp only [matMul]
  rw [sumFin_succ K 1, sumFin_succ K 0, sumFin_zero_eq, K.add_zero]
  rfl

/-- In odd characteristic, `a * H` is congruent to `diag(2a, -2a)` via `P = [[1, -1], [1, 1]]`. -/
theorem odd_aH_congr_diag {F : Type} (K : FieldOps F) (hodd : IsCharOdd K) (a : F) :
    IsCongruent K (matScale K a (blockH K))
      (matDiag K (fun i : Fin 2 => if i.val = 0 then K.add a a else K.neg (K.add a a))) := by
  let two := K.add K.one K.one
  let inv2 := K.inv two
  let P : Mat F 2 2 := fun i j => if i.val = 0 /\ j.val = 1 then K.neg K.one else K.one
  let Pinv : Mat F 2 2 := fun i j => K.mul inv2 (if i.val = 1 /\ j.val = 0 then K.neg K.one else K.one)
  have hinv2_add : K.add inv2 inv2 = K.one := by
    have h1 : K.add inv2 inv2 = K.mul two inv2 := by dsimp only [two]; rw [K.right_distrib, K.one_mul]
    rw [h1]; exact K.mul_inv two hodd
  have hPinv : IsInvertible K P := by
    refine Exists.intro Pinv (And.intro (mat2_ext ?_ ?_ ?_ ?_) (mat2_ext ?_ ?_ ?_ ?_))
    . rw [mat2Mul_entry]
      change K.add (K.mul K.one (K.mul inv2 K.one)) (K.mul (K.neg K.one) (K.mul inv2 (K.neg K.one))) = K.one
      rw [K.one_mul, K.mul_one, K.mul_neg, K.mul_one, field_neg_mul_neg, K.one_mul, hinv2_add]
    . rw [mat2Mul_entry]
      change K.add (K.mul K.one (K.mul inv2 K.one)) (K.mul (K.neg K.one) (K.mul inv2 K.one)) = K.zero
      rw [<- K.right_distrib, K.add_neg, K.zero_mul]
    . rw [mat2Mul_entry]
      change K.add (K.mul K.one (K.mul inv2 K.one)) (K.mul K.one (K.mul inv2 (K.neg K.one))) = K.zero
      rw [K.one_mul, K.one_mul, K.mul_one, K.mul_neg, K.mul_one, K.add_neg]
    . rw [mat2Mul_entry]
      change K.add (K.mul K.one (K.mul inv2 K.one)) (K.mul K.one (K.mul inv2 K.one)) = K.one
      rw [K.one_mul, K.mul_one, hinv2_add]
    . rw [mat2Mul_entry]
      change K.add (K.mul (K.mul inv2 K.one) K.one) (K.mul (K.mul inv2 K.one) K.one) = K.one
      rw [K.mul_one, K.mul_one, hinv2_add]
    . rw [mat2Mul_entry]
      change K.add (K.mul (K.mul inv2 K.one) (K.neg K.one)) (K.mul (K.mul inv2 K.one) K.one) = K.zero
      rw [K.mul_one, K.mul_one, K.mul_neg, K.mul_one, K.neg_add]
    . rw [mat2Mul_entry]
      change K.add (K.mul (K.mul inv2 (K.neg K.one)) K.one) (K.mul (K.mul inv2 K.one) K.one) = K.zero
      rw [K.mul_one, K.mul_one, K.mul_neg, K.mul_one, K.neg_add]
    . rw [mat2Mul_entry]
      change K.add (K.mul (K.mul inv2 (K.neg K.one)) (K.neg K.one))
        (K.mul (K.mul inv2 K.one) K.one) = K.one
      rw [K.mul_neg, K.mul_neg, K.mul_one, K.neg_neg, K.mul_one, K.mul_one, hinv2_add]
  refine Exists.intro P (And.intro hPinv ?_)
  have hne01 : Ne (Fin.mk 0 (by omega) : Fin 2) (Fin.mk 1 (by omega)) := by decide
  have hne10 : Ne (Fin.mk 1 (by omega) : Fin 2) (Fin.mk 0 (by omega)) := by decide
  have h00 : matScale K a (blockH K) (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)) = K.zero := by
    dsimp only [matScale, blockH]; simp only [ite_true, K.mul_zero]
  have h11 : matScale K a (blockH K) (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) = K.zero := by
    dsimp only [matScale, blockH]; simp only [ite_true, K.mul_zero]
  have h01 : matScale K a (blockH K) (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) = a := by
    dsimp only [matScale, blockH]; simp only [hne01, ite_false, K.mul_one]
  have h10 : matScale K a (blockH K) (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)) = a := by
    dsimp only [matScale, blockH]; simp only [hne10, ite_false, K.mul_one]
  have hQ : matMul K (matScale K a (blockH K)) P =
      fun i j => if i.val = 1 /\ j.val = 1 then K.neg a else a := by
    refine mat2_ext ?_ ?_ ?_ ?_
    . rw [mat2Mul_entry, h00, h01]
      change K.add (K.mul K.zero K.one) (K.mul a K.one) = a
      rw [K.zero_mul, K.zero_add, K.mul_one]
    . rw [mat2Mul_entry, h00, h01]
      change K.add (K.mul K.zero (K.neg K.one)) (K.mul a K.one) = a
      rw [K.zero_mul, K.zero_add, K.mul_one]
    . rw [mat2Mul_entry, h10, h11]
      change K.add (K.mul a K.one) (K.mul K.zero K.one) = a
      rw [K.zero_mul, K.add_zero, K.mul_one]
    . rw [mat2Mul_entry, h10, h11]
      change K.add (K.mul a (K.neg K.one)) (K.mul K.zero K.one) = K.neg a
      rw [K.zero_mul, K.add_zero, K.mul_neg, K.mul_one]
  rw [hQ]
  refine mat2_ext ?_ ?_ ?_ ?_
  . rw [mat2Mul_entry]; change K.add a a = K.add (K.mul K.one a) (K.mul K.one a); rw [K.one_mul]
  . rw [mat2Mul_entry]; change K.zero = K.add (K.mul K.one a) (K.mul K.one (K.neg a))
    rw [K.one_mul, K.one_mul, K.add_neg]
  . rw [mat2Mul_entry]; change K.zero = K.add (K.mul (K.neg K.one) a) (K.mul K.one a)
    rw [K.neg_mul, K.one_mul, K.neg_add]
  . rw [mat2Mul_entry]; change K.neg (K.add a a) = K.add (K.mul (K.neg K.one) a) (K.mul K.one (K.neg a))
    rw [K.neg_mul, K.one_mul, K.one_mul, K.neg_add_eq]

/-- Every symmetric matrix over an odd-characteristic field is congruent to a diagonal matrix. -/
theorem odd_sym_congr_diag {F : Type} (K : FieldOps F) (hodd : IsCharOdd K)
    {k : Nat} (B : Mat F k k) (hsym : IsSymmetric B) :
    exists d : Fin k -> F, IsCongruent K B (matDiag K d) := by
  let (Exists.intro s (Exists.intro t (Exists.intro hst (Exists.intro a (Exists.intro b hBc))))) :=
    lemma3_2_sym_block_diag K k B hsym
  have hscaled : forall (t : Nat) (b : Fin t -> F),
      exists db : Fin (2 * t) -> F, IsCongruent K (scaledBlockHMat K b) (matDiag K db) := by
    intro t; induction t with
    | zero =>
        intro b; refine Exists.intro Fin.elim0 ?_
        have heq : scaledBlockHMat K b = matDiag K Fin.elim0 := funext (fun i => Fin.elim0 i)
        rw [heq]; exact isCongruent_refl K _
    | succ t ih =>
        intro b
        let bInit : Fin t -> F := fun j => b (Fin.mk j.val (by omega))
        let bLast : F := b (Fin.mk t (by omega))
        have hsplit : scaledBlockHMat K b =
            matBlockDiag K (scaledBlockHMat K bInit) (matScale K bLast (blockH K)) := by
          funext i j; dsimp only [scaledBlockHMat, matBlockDiag, matScale, blockH, bInit, bLast]
          by_cases hi : i.val < 2 * t <;> by_cases hj : j.val < 2 * t <;>
            simp only [hi, hj, dite_true, dite_false]
          . split
            . rename_i h; omega
            . rfl
          . split
            . rename_i h; omega
            . rfl
          . by_cases heq : (Fin.mk (i.val - 2 * t) (by omega) : Fin 2) = Fin.mk (j.val - 2 * t) (by omega)
            . have hv := congrArg (fun x : Fin 2 => x.val) heq; dsimp only at hv
              simp only [heq, ite_true, K.mul_zero]
              split
              . rename_i h; omega
              . rfl
            . have hnv : Ne (i.val - 2 * t) (j.val - 2 * t) := fun hc => heq (Fin.ext hc)
              simp only [heq, ite_false, K.mul_one]
              split
              . congr 1; apply Fin.ext; dsimp only; omega
              . rename_i h; exfalso; apply h; omega
        let (Exists.intro d1 hd1) := ih bInit
        let d2 : Fin 2 -> F := fun i => if i.val = 0 then K.add bLast bLast else K.neg (K.add bLast bLast)
        refine Exists.intro (fun i : Fin (2 * (t + 1)) =>
          if hi : i.val < 2 * t then d1 (Fin.mk i.val hi)
          else d2 (Fin.mk (i.val - 2 * t) (by omega))) ?_
        have hbd : matBlockDiag K (matDiag K d1) (matDiag K d2) =
            matDiag K (fun i : Fin (2 * (t + 1)) =>
              if hi : i.val < 2 * t then d1 (Fin.mk i.val hi)
              else d2 (Fin.mk (i.val - 2 * t) (by omega))) :=
          matBlockDiag_matDiag K d1 d2
        rw [hsplit, <- hbd]
        exact isCongruent_blockDiag K hd1 (odd_aH_congr_diag K hodd bLast)
  let (Exists.intro db hdb) := hscaled t b
  have h1 : IsCongruent K (symBlockDiag K s t a b)
      (matDiag K (fun i : Fin (s + 2 * t) =>
        if hi : i.val < s then a (Fin.mk i.val hi) else db (Fin.mk (i.val - s) (by omega)))) := by
    rw [<- matBlockDiag_matDiag K a db]
    exact isCongruent_blockDiag K (isCongruent_refl K _) hdb
  have h2 := isCongruent_matCast K hst h1
  let dFinal : Fin k -> F := fun i =>
    if hi : i.val < s then a (Fin.mk i.val hi) else db (Fin.mk (i.val - s) (by omega))
  have h3 : matCast hst (matDiag K (fun i : Fin (s + 2 * t) =>
      if hi : i.val < s then a (Fin.mk i.val hi) else db (Fin.mk (i.val - s) (by omega)))) =
      matDiag K dFinal := by subst hst; rfl
  rw [h3] at h2
  exact Exists.intro dFinal (isCongruent_trans K hBc h2)

/-- Diagonal matrix `diag(1, ..., 1, nu)` of order `k` (`diag(I_{k-1}, nu)`). -/
def diagLast {F : Type} (K : FieldOps F) (k : Nat) (nu : F) : Mat F k k :=
  matDiag K (fun i : Fin k => if i.val + 1 = k then nu else K.one)

/-- `diagLast K k nu` is symmetric. -/
theorem isSymmetric_diagLast {F : Type} (K : FieldOps F) (k : Nat) (nu : F) :
    IsSymmetric (diagLast K k nu) :=
  isSymmetric_diag K _

/-- `diagLast K k nu` is invertible whenever `nu /= 0`. -/
theorem isInvertible_diagLast {F : Type} (K : FieldOps F) (k : Nat) {nu : F} (hnu : Ne nu K.zero) :
    IsInvertible K (diagLast K k nu) :=
  isInvertible_diag K (fun i => by
    by_cases h : i.val + 1 = k
    . simp only [h, ite_true]; exact hnu
    . simp only [h, ite_false]; exact Ne.symm K.zero_ne_one)

/-- Determinant of `diagLast K k nu` equals `nu` for all `k >= 1`. -/
theorem matDet_diagLast {F : Type} (K : FieldOps F) :
    forall (k : Nat) (nu : F), 1 <= k -> matDet K (diagLast K k nu) = nu
  | 0, _, h => by omega
  | 1, nu, _ => by
      dsimp only [diagLast]; rw [matDet_diag, prodFin_succ, prodFin_zero_eq, K.mul_one]; rfl
  | k + 2, nu, _ => by
      dsimp only [diagLast]; rw [matDet_diag, prodFin_succ]
      have h0 : Ne (0 + 1) (k + 2) := by omega
      simp only [h0, ite_false]; rw [K.one_mul]
      have htail : (fun i : Fin (k + 1) => if i.succ.val + 1 = k + 2 then nu else K.one) =
          (fun i : Fin (k + 1) => if i.val + 1 = k + 1 then nu else K.one) := by
        funext i; dsimp only [Fin.succ]
        by_cases h : i.val + 1 = k + 1
        . simp only [h, ite_true]
        . have h' : Ne (i.val + 1 + 1) (k + 2) := by omega
          simp only [h, h', ite_false]
      rw [htail, <- matDet_diag]
      exact matDet_diagLast K (k + 1) nu (by omega)

/-- Helper: in an odd-characteristic finite field, `nu * I_2` is congruent to `I_2` via
`R = nu^-1 [[c, d], [-d, c]]` where `c^2 + d^2 = nu`. -/
private theorem odd_nuI2_congr_I2 {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps)
    {nu : F} (hnu : Ne nu K.zero) :
    IsCongruent K.toFieldOps (matDiag K.toFieldOps (fun _ : Fin 2 => nu)) (matId K.toFieldOps 2) := by
  let (Exists.intro c (Exists.intro d hcd)) := lemma3_7_odd_sum_two_squares K hodd nu
  let invn := K.inv nu
  let R : Mat F 2 2 := fun i j =>
    K.mul invn (match i.val, j.val with | 0, 0 => c | 0, 1 => d | 1, 0 => K.neg d | _, _ => c)
  let Rinv : Mat F 2 2 := fun i j =>
    match i.val, j.val with | 0, 0 => c | 0, 1 => K.neg d | 1, 0 => d | _, _ => c
  have hinv_nu : K.mul invn nu = K.one := K.inv_mul hnu
  have hRRinv : matMul K.toFieldOps R Rinv = matId K.toFieldOps 2 := by
    refine mat2_ext ?_ ?_ ?_ ?_
    . rw [mat2Mul_entry]; change K.add (K.mul (K.mul invn c) c) (K.mul (K.mul invn d) d) = K.one
      rw [K.mul_assoc, K.mul_assoc, <- K.left_distrib, hcd, hinv_nu]
    . rw [mat2Mul_entry]; change K.add (K.mul (K.mul invn c) (K.neg d)) (K.mul (K.mul invn d) c) = K.zero
      rw [K.mul_assoc, K.mul_assoc, K.mul_neg, <- K.left_distrib, K.mul_comm d c, K.neg_add, K.mul_zero]
    . rw [mat2Mul_entry]; change K.add (K.mul (K.mul invn (K.neg d)) c) (K.mul (K.mul invn c) d) = K.zero
      rw [K.mul_assoc, K.mul_assoc, K.neg_mul, <- K.left_distrib, K.mul_comm d c, K.neg_add, K.mul_zero]
    . rw [mat2Mul_entry]; change K.add (K.mul (K.mul invn (K.neg d)) (K.neg d)) (K.mul (K.mul invn c) c) = K.one
      rw [K.mul_assoc, K.mul_assoc, field_neg_mul_neg, <- K.left_distrib,
        K.add_comm (K.mul d d), hcd, hinv_nu]
  have hRinvR : matMul K.toFieldOps Rinv R = matId K.toFieldOps 2 := by
    refine mat2_ext ?_ ?_ ?_ ?_
    . rw [mat2Mul_entry]; change K.add (K.mul c (K.mul invn c)) (K.mul (K.neg d) (K.mul invn (K.neg d))) = K.one
      rw [<- K.mul_assoc c invn, K.mul_comm c invn, K.mul_assoc invn c,
        <- K.mul_assoc (K.neg d) invn, K.mul_comm (K.neg d) invn, K.mul_assoc invn,
        field_neg_mul_neg, <- K.left_distrib, hcd, hinv_nu]
    . rw [mat2Mul_entry]; change K.add (K.mul c (K.mul invn d)) (K.mul (K.neg d) (K.mul invn c)) = K.zero
      rw [<- K.mul_assoc c invn, K.mul_comm c invn, K.mul_assoc invn,
        <- K.mul_assoc (K.neg d) invn, K.mul_comm (K.neg d) invn, K.mul_assoc invn,
        K.neg_mul, K.mul_comm d c, <- K.left_distrib, K.add_neg, K.mul_zero]
    . rw [mat2Mul_entry]; change K.add (K.mul d (K.mul invn c)) (K.mul c (K.mul invn (K.neg d))) = K.zero
      rw [<- K.mul_assoc d invn, K.mul_comm d invn, K.mul_assoc invn,
        <- K.mul_assoc c invn, K.mul_comm c invn, K.mul_assoc invn,
        K.mul_neg, K.mul_comm d c, <- K.left_distrib, K.add_neg, K.mul_zero]
    . rw [mat2Mul_entry]; change K.add (K.mul d (K.mul invn d)) (K.mul c (K.mul invn c)) = K.one
      rw [<- K.mul_assoc d invn, K.mul_comm d invn, K.mul_assoc invn,
        <- K.mul_assoc c invn, K.mul_comm c invn, K.mul_assoc invn,
        <- K.left_distrib, K.add_comm (K.mul d d), hcd, hinv_nu]
  refine Exists.intro R (And.intro (Exists.intro Rinv (And.intro hRRinv hRinvR)) ?_)
  have hDR : matMul K.toFieldOps (matDiag K.toFieldOps (fun _ : Fin 2 => nu)) R = matTranspose Rinv := by
    refine mat2_ext ?_ ?_ ?_ ?_
    . rw [mat2Mul_entry]; change K.add (K.mul nu (K.mul invn c)) (K.mul K.zero (K.mul invn (K.neg d))) = c
      rw [K.zero_mul, K.add_zero, <- K.mul_assoc, K.mul_inv nu hnu, K.one_mul]
    . rw [mat2Mul_entry]; change K.add (K.mul nu (K.mul invn d)) (K.mul K.zero (K.mul invn c)) = d
      rw [K.zero_mul, K.add_zero, <- K.mul_assoc, K.mul_inv nu hnu, K.one_mul]
    . rw [mat2Mul_entry]; change K.add (K.mul K.zero (K.mul invn c)) (K.mul nu (K.mul invn (K.neg d))) = K.neg d
      rw [K.zero_mul, K.zero_add, <- K.mul_assoc, K.mul_inv nu hnu, K.one_mul]
    . rw [mat2Mul_entry]; change K.add (K.mul K.zero (K.mul invn d)) (K.mul nu (K.mul invn c)) = c
      rw [K.zero_mul, K.zero_add, <- K.mul_assoc, K.mul_inv nu hnu, K.one_mul]
  rw [hDR, <- matTranspose_mul, hRinvR, matTranspose_id]

/-- Lemma 3.8 (Grout 2010): Every invertible symmetric `k x k` matrix over a finite field of odd
characteristic is congruent to either `I_k` or `diag(I_{k-1}, nu)` for any fixed nonsquare `nu`. -/
theorem lemma3_8_odd_inv_sym_congr {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps)
    {nu : F} (hnu : Not (IsSquare K.toFieldOps nu)) :
    forall {k : Nat} (B : Mat F k k), IsSymmetric B -> IsInvertible K.toFieldOps B ->
      IsCongruent K.toFieldOps B (matId K.toFieldOps k) \/
        IsCongruent K.toFieldOps B (diagLast K.toFieldOps k nu) := by
  have hnu_nz : Ne nu K.zero := fun hz => hnu (Exists.intro K.zero (by rw [hz, K.zero_mul]))
  have hdiag_aux : forall (k : Nat) (d : Fin k -> F), (forall i, Ne (d i) K.zero) ->
      IsCongruent K.toFieldOps (matDiag K.toFieldOps d) (matId K.toFieldOps k) \/
        IsCongruent K.toFieldOps (matDiag K.toFieldOps d) (diagLast K.toFieldOps k nu) := by
    intro k; induction k with
    | zero =>
        intro d _
        have h : matDiag K.toFieldOps d = matId K.toFieldOps 0 := funext (fun i => Fin.elim0 i)
        rw [h]; exact Or.inl (isCongruent_refl K.toFieldOps _)
    | succ k ih =>
        intro d hd
        have h1x1 : forall (x : F), Ne x K.zero ->
            IsCongruent K.toFieldOps (matDiag K.toFieldOps (fun _ : Fin 1 => x)) (matId K.toFieldOps 1) \/
            IsCongruent K.toFieldOps (matDiag K.toFieldOps (fun _ : Fin 1 => x)) (diagLast K.toFieldOps 1 nu) := by
          intro x hx
          by_cases hxsq : IsSquare K.toFieldOps x
          . let (Exists.intro b hb) := hxsq
            have hbn : Ne b K.zero := fun hz => hx (by rw [<- hb, hz, K.zero_mul])
            refine Or.inl (Exists.intro (matDiag K.toFieldOps (fun _ : Fin 1 => K.inv b))
              (And.intro (isInvertible_diag K.toFieldOps (fun _ => field_inv_ne_zero K.toFieldOps hbn)) ?_))
            funext i j
            have hi : i = Fin.mk 0 (by omega) := Fin.ext (by omega)
            have hj : j = Fin.mk 0 (by omega) := Fin.ext (by omega)
            rw [hi, hj]; dsimp only [matMul, matTranspose, matDiag, matId]
            rw [sumFin_succ, sumFin_zero_eq, K.add_zero, sumFin_succ, sumFin_zero_eq, K.add_zero]
            simp only [ite_true]
            rw [<- hb, <- K.mul_assoc (K.inv b), <- K.mul_assoc (K.inv b), K.inv_mul hbn,
              K.one_mul, K.mul_inv b hbn]
          . let (Exists.intro b (And.intro hbn hxb)) := odd_nonsquare_repr K hodd hnu hxsq
            refine Or.inr (Exists.intro (matDiag K.toFieldOps (fun _ : Fin 1 => K.inv b))
              (And.intro (isInvertible_diag K.toFieldOps (fun _ => field_inv_ne_zero K.toFieldOps hbn)) ?_))
            funext i j
            have hi : i = Fin.mk 0 (by omega) := Fin.ext (by omega)
            have hj : j = Fin.mk 0 (by omega) := Fin.ext (by omega)
            rw [hi, hj]; dsimp only [matMul, matTranspose, matDiag, diagLast]
            rw [sumFin_succ, sumFin_zero_eq, K.add_zero, sumFin_succ, sumFin_zero_eq, K.add_zero]
            simp only [ite_true]
            rw [hxb, K.mul_assoc nu, K.mul_assoc b b, K.mul_inv b hbn, K.mul_one,
              <- K.mul_assoc, K.mul_comm (K.inv b) nu, K.mul_assoc, K.inv_mul hbn, K.mul_one]
        cases k with
        | zero =>
            have hd0 : matDiag K.toFieldOps d = matDiag K.toFieldOps (fun _ : Fin 1 => d (Fin.mk 0 (by omega))) := by
              funext i j; dsimp only [matDiag]
              have hi : i = Fin.mk 0 (by omega) := Fin.ext (by omega)
              rw [hi]
            rw [hd0]; exact h1x1 _ (hd _)
        | succ k' =>
            let dInit : Fin (k' + 1) -> F := fun i => d (Fin.mk i.val (by omega))
            let dLast : Fin 1 -> F := fun _ => d (Fin.mk (k' + 1) (by omega))
            have hsplit : matDiag K.toFieldOps d =
                matBlockDiag K.toFieldOps (matDiag K.toFieldOps dInit) (matDiag K.toFieldOps dLast) := by
              rw [matBlockDiag_matDiag]
              congr 1; funext i; dsimp only [dInit, dLast]
              by_cases hi : i.val < k' + 1
              . simp only [hi, dite_true]
              . simp only [hi, dite_false]
                have hi_lt := i.isLt
                congr 1; apply Fin.ext; dsimp only; omega
            rw [hsplit]
            rcases ih dInit (fun i => hd _) with hI | hN <;>
              rcases h1x1 (d (Fin.mk (k' + 1) (by omega))) (hd _) with h1I | h1N
            . refine Or.inl ?_
              rw [<- matBlockDiag_id K.toFieldOps (k' + 1) 1]
              exact isCongruent_blockDiag K.toFieldOps hI h1I
            . refine Or.inr ?_
              have hbd : matBlockDiag K.toFieldOps (matId K.toFieldOps (k' + 1))
                  (diagLast K.toFieldOps 1 nu) = diagLast K.toFieldOps (k' + 2) nu := by
                have hid : matId K.toFieldOps (k' + 1) = matDiag K.toFieldOps (fun _ => K.one) := rfl
                rw [hid]; dsimp only [diagLast]; rw [matBlockDiag_matDiag]
                congr 1; funext i
                have hi_lt := i.isLt
                by_cases hi : i.val < k' + 1
                . have hne : Ne (i.val + 1) (k' + 2) := by omega
                  simp only [hi, dite_true, hne, ite_false]
                . have heq : i.val + 1 = k' + 2 := by omega
                  have heq1 : i.val - (k' + 1) + 1 = 1 := by omega
                  simp only [hi, dite_false, heq, heq1, ite_true]
              rw [<- hbd]
              exact isCongruent_blockDiag K.toFieldOps hI h1N
            . refine Or.inr ?_
              have hstep := isCongruent_blockDiag K.toFieldOps hN h1I
              let a : Fin (k' + 2) := Fin.mk k' (by omega)
              let b : Fin (k' + 2) := Fin.mk (k' + 1) (by omega)
              have hsw := isCongruent_perm K.toFieldOps
                (matBlockDiag K.toFieldOps (diagLast K.toFieldOps (k' + 1) nu) (matId K.toFieldOps 1))
                (finSwap a b) (finSwap a b) (finSwap_invol a b) (finSwap_invol a b)
              have hbd0 : matBlockDiag K.toFieldOps (diagLast K.toFieldOps (k' + 1) nu)
                  (matId K.toFieldOps 1) =
                  matDiag K.toFieldOps (fun i : Fin (k' + 2) => if i = a then nu else K.one) := by
                have hid : matId K.toFieldOps 1 = matDiag K.toFieldOps (fun _ => K.one) := rfl
                rw [hid]; dsimp only [diagLast]; rw [matBlockDiag_matDiag]
                congr 1; funext i
                have hi_lt := i.isLt
                by_cases hi : i.val < k' + 1
                . simp only [hi, dite_true]
                  by_cases hia : i = a
                  . subst hia; dsimp only [a]; simp only [ite_true]
                  . have hne : Ne (i.val + 1) (k' + 1) := fun hc => hia (Fin.ext (by dsimp only [a]; omega))
                    simp only [hia, hne, ite_false]
                . have hne : Ne i a := fun hc => hi (by rw [hc]; dsimp only [a]; omega)
                  simp only [hi, dite_false, hne, ite_false]
              rw [hbd0] at hsw
              have hsw_eq : (fun i j => matDiag K.toFieldOps
                  (fun t : Fin (k' + 2) => if t = a then nu else K.one) (finSwap a b i) (finSwap a b j)) =
                  diagLast K.toFieldOps (k' + 2) nu := by
                funext i j; dsimp only [matDiag, diagLast]
                by_cases hij : i = j
                . subst hij; simp only [ite_true]
                  have hi_lt := i.isLt
                  by_cases hib : i = b
                  . subst hib
                    have hswb : finSwap a b b = a := by
                      dsimp only [finSwap]
                      have hba : Ne b a := fun hc => by
                        have hv := congrArg (fun x : Fin (k' + 2) => x.val) hc
                        dsimp only [a, b] at hv; omega
                      simp only [hba, ite_false, ite_true]
                    rw [hswb]; dsimp only [b]; simp only [ite_true]
                  . have hsw_ne : Ne (finSwap a b i) a := by
                      intro hc
                      have h2 := congrArg (finSwap a b) hc
                      rw [finSwap_invol] at h2
                      have hswa : finSwap a b a = b := by dsimp only [finSwap]; simp only [ite_true]
                      rw [hswa] at h2; exact hib h2
                    have hne : Ne (i.val + 1) (k' + 2) := fun hc =>
                      hib (Fin.ext (by dsimp only [b]; omega))
                    simp only [hsw_ne, hne, ite_false]
                . have hne_sw : Ne (finSwap a b i) (finSwap a b j) := by
                    intro hc
                    have hinv := congrArg (finSwap a b) hc
                    rw [finSwap_invol, finSwap_invol] at hinv
                    exact hij hinv
                  simp only [hij, hne_sw, ite_false]
              rw [hsw_eq] at hsw
              rw [hbd0] at hstep
              exact isCongruent_trans K.toFieldOps hstep hsw
            . refine Or.inl ?_
              have hstep := isCongruent_blockDiag K.toFieldOps hN h1N
              have hre : matBlockDiag K.toFieldOps (diagLast K.toFieldOps (k' + 1) nu)
                  (diagLast K.toFieldOps 1 nu) =
                  matBlockDiag K.toFieldOps (matId K.toFieldOps k')
                    (matDiag K.toFieldOps (fun _ : Fin 2 => nu)) := by
                have hid : matId K.toFieldOps k' = matDiag K.toFieldOps (fun _ => K.one) := rfl
                rw [hid]; dsimp only [diagLast]; rw [matBlockDiag_matDiag, matBlockDiag_matDiag]
                congr 1; funext i
                have hi_lt := i.isLt
                by_cases hi1 : i.val < k' + 1 <;> by_cases hi0 : i.val < k'
                . have hne : Ne (i.val + 1) (k' + 1) := by omega
                  simp only [hi1, hi0, dite_true, hne, ite_false]
                . have heq : i.val + 1 = k' + 1 := by omega
                  simp only [hi1, hi0, dite_true, dite_false, heq, ite_true]
                . omega
                . have heq : i.val - (k' + 1) + 1 = 1 := by omega
                  simp only [hi1, hi0, dite_false, heq, ite_true]
              rw [hre] at hstep
              have hred : IsCongruent K.toFieldOps
                  (matBlockDiag K.toFieldOps (matId K.toFieldOps k')
                    (matDiag K.toFieldOps (fun _ : Fin 2 => nu)))
                  (matId K.toFieldOps (k' + 2)) := by
                rw [<- matBlockDiag_id K.toFieldOps k' 2]
                exact isCongruent_blockDiag K.toFieldOps (isCongruent_refl K.toFieldOps _)
                  (odd_nuI2_congr_I2 K hodd hnu_nz)
              exact isCongruent_trans K.toFieldOps hstep hred
  intro k B hsym hinv
  let (Exists.intro d hBd) := odd_sym_congr_diag K.toFieldOps hodd B hsym
  have hd_inv := isCongruent_isInvertible K.toFieldOps hBd hinv
  have hd_nz : forall i : Fin k, Ne (d i) K.zero := by
    intro i hdi
    let (Exists.intro M (And.intro hmul _)) := hd_inv
    have h1 := congrFun (congrFun hmul i) i
    dsimp only [matMul, matId] at h1; simp only [ite_true] at h1
    have hz : sumFin K.toFieldOps k (fun r => K.mul (matDiag K.toFieldOps d i r) (M r i)) = K.zero := by
      apply sumFin_eq_zero K.toFieldOps; intro r; dsimp only [matDiag]
      by_cases hir : i = r
      . subst hir; simp only [ite_true, hdi, K.zero_mul]
      . simp only [hir, ite_false, K.zero_mul]
    rw [hz] at h1; exact K.zero_ne_one h1
  rcases hdiag_aux k d hd_nz with h1 | h2
  . exact Or.inl (isCongruent_trans K.toFieldOps hBd h1)
  . exact Or.inr (isCongruent_trans K.toFieldOps hBd h2)

/-- Lemma 3.9 (Grout 2010): Congruence preserves determinant squareness for invertible matrices. -/
theorem lemma3_9_det_square_invariant {F : Type} (K : FieldOps F) {k : Nat}
    {B1 B2 : Mat F k k} (hc : IsCongruent K B1 B2) :
    IsSquare K (matDet K B1) <-> IsSquare K (matDet K B2) := by
  have hf : forall {A D : Mat F k k}, IsCongruent K A D ->
      IsSquare K (matDet K A) -> IsSquare K (matDet K D) := by
    intro A D (Exists.intro C (And.intro _ hEq)) (Exists.intro x hx)
    rw [hEq, matDet_congruent, <- hx]
    refine Exists.intro (K.mul (matDet K C) x) ?_
    rw [K.mul_assoc (matDet K C) x, <- K.mul_assoc x (matDet K C) x,
      K.mul_comm x (matDet K C), K.mul_assoc (matDet K C) x x, <- K.mul_assoc]
  exact Iff.intro (hf hc) (hf (isCongruent_symm K hc))

/-- Over any field, `I_k` and `diag(I_{k-1}, nu)` (`k >= 1`, `nu` nonsquare) are not congruent. -/
theorem odd_id_not_congr_diagLast {F : Type} (K : FieldOps F) {k : Nat} (hk : 1 <= k)
    {nu : F} (hnu : Not (IsSquare K nu)) :
    Not (IsCongruent K (matId K k) (diagLast K k nu)) := by
  intro hc
  have hsq : IsSquare K (matDet K (diagLast K k nu)) :=
    (lemma3_9_det_square_invariant K hc).mp (Exists.intro K.one (by rw [K.one_mul, matDet_id]))
  rw [matDet_diagLast K k nu hk] at hsq
  exact hnu hsq

/-- For even order `2 * m` (`m >= 1`) and nonsquare `nu`, `I_{2m}` and `diag(I_{2m-1}, nu)`
are not even projectively congruent. -/
theorem odd_even_id_not_projCongr_diagLast {F : Type} (K : FieldOps F) {m : Nat} (hm : 1 <= m)
    {nu : F} (hnu : Not (IsSquare K nu)) :
    Not (IsProjCongruent K (matId K (2 * m)) (diagLast K (2 * m) nu)) := by
  intro (Exists.intro d (Exists.intro C (And.intro _ (And.intro _ hEq))))
  have hdet := congrArg (matDet K) hEq
  rw [matDet_diagLast K (2 * m) nu (by omega), matDet_scale, matDet_congruent, matDet_id, K.mul_one] at hdet
  have hpow : fieldPow K d (2 * m) = K.mul (fieldPow K d m) (fieldPow K d m) := by
    have h2m : 2 * m = m + m := by omega
    rw [h2m, fieldPow_add]
  rw [hpow] at hdet
  apply hnu
  refine Exists.intro (K.mul (fieldPow K d m) (matDet K C)) ?_
  rw [hdet, K.mul_assoc (fieldPow K d m) (matDet K C),
    <- K.mul_assoc (matDet K C) (fieldPow K d m) (matDet K C),
    K.mul_comm (matDet K C) (fieldPow K d m),
    K.mul_assoc (fieldPow K d m) (matDet K C) (matDet K C), <- K.mul_assoc]

/-- Lemma 3.11 (Grout 2010): Over an odd-characteristic finite field, every invertible symmetric
matrix of odd order `k` is projectively congruent to `I_k`. -/
theorem lemma3_11_odd_order_projCongr_id {F : Type} (K : FinField F)
    (hodd : IsCharOdd K.toFieldOps) {k : Nat} (hkodd : k % 2 = 1)
    (B : Mat F k k) (hsym : IsSymmetric B) (hinv : IsInvertible K.toFieldOps B) :
    IsProjCongruent K.toFieldOps B (matId K.toFieldOps k) := by
  let (Exists.intro nu (And.intro hnu_nz hnu)) := finField_odd_exists_nonsquare K hodd
  rcases lemma3_8_odd_inv_sym_congr K hodd hnu B hsym hinv with hI | hN
  . exact isProjCongruent_of_congruent K.toFieldOps hI
  . let M := matScale K.toFieldOps nu (diagLast K.toFieldOps k nu)
    have hMsym : IsSymmetric M := isSymmetric_scale K.toFieldOps nu (isSymmetric_diagLast K.toFieldOps k nu)
    have hMinv : IsInvertible K.toFieldOps M := by
      rw [isInvertible_iff_matDet_ne_zero]
      dsimp only [M]; rw [matDet_scale, matDet_diagLast K.toFieldOps k nu (by omega)]
      have hp : forall n, Ne (fieldPow K.toFieldOps nu n) K.zero := by
        intro n; induction n with
        | zero => exact Ne.symm K.zero_ne_one
        | succ n ih => exact K.mul_ne_zero hnu_nz ih
      exact K.mul_ne_zero (hp k) hnu_nz
    have hMdet_sq : IsSquare K.toFieldOps (matDet K.toFieldOps M) := by
      dsimp only [M]; rw [matDet_scale, matDet_diagLast K.toFieldOps k nu (by omega)]
      have hpow : K.mul (fieldPow K.toFieldOps nu k) nu =
          K.mul (fieldPow K.toFieldOps nu ((k + 1) / 2)) (fieldPow K.toFieldOps nu ((k + 1) / 2)) := by
        rw [<- fieldPow_add]
        have heq : (k + 1) / 2 + (k + 1) / 2 = k + 1 := by omega
        rw [heq, fieldPow, K.mul_comm]
      exact Exists.intro (fieldPow K.toFieldOps nu ((k + 1) / 2)) hpow.symm
    have hMcongr : IsCongruent K.toFieldOps M (matId K.toFieldOps k) := by
      rcases lemma3_8_odd_inv_sym_congr K hodd hnu M hMsym hMinv with hMI | hMN
      . exact hMI
      . exfalso
        have hsq := (lemma3_9_det_square_invariant K.toFieldOps hMN).mp hMdet_sq
        rw [matDet_diagLast K.toFieldOps k nu (by omega)] at hsq
        exact hnu hsq
    have hD_proj_M : IsProjCongruent K.toFieldOps (diagLast K.toFieldOps k nu) M :=
      Exists.intro nu (Exists.intro (matId K.toFieldOps k)
        (And.intro hnu_nz (And.intro (isInvertible_id K.toFieldOps k) (by
          rw [matTranspose_id, matId_mul, matMul_id]))))
    exact isProjCongruent_trans K.toFieldOps (isProjCongruent_of_congruent K.toFieldOps hN)
      (isProjCongruent_trans K.toFieldOps hD_proj_M (isProjCongruent_of_congruent K.toFieldOps hMcongr))

/-- Lemma 3.12 (Grout 2010): Complete projective-congruence classification over odd-characteristic
finite fields (`{I_k}` for odd `k`; `{I_{2m}, diag(I_{2m-1}, nu)}` for even `k = 2m`). -/
theorem lemma3_12_odd_classification {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps)
    {nu : F} (hnu : Not (IsSquare K.toFieldOps nu)) :
    (forall (k : Nat), k % 2 = 1 -> forall (B : Mat F k k),
      IsSymmetric B -> IsInvertible K.toFieldOps B ->
      IsProjCongruent K.toFieldOps B (matId K.toFieldOps k)) /\
    (forall (m : Nat) (B : Mat F (2 * m) (2 * m)),
      IsSymmetric B -> IsInvertible K.toFieldOps B ->
      IsProjCongruent K.toFieldOps B (matId K.toFieldOps (2 * m)) \/
        IsProjCongruent K.toFieldOps B (diagLast K.toFieldOps (2 * m) nu)) /\
    (forall (m : Nat), 1 <= m ->
      Not (IsProjCongruent K.toFieldOps (matId K.toFieldOps (2 * m))
        (diagLast K.toFieldOps (2 * m) nu))) :=
  And.intro (fun _ hk B hsym hinv => lemma3_11_odd_order_projCongr_id K hodd hk B hsym hinv)
    (And.intro (fun _ B hsym hinv =>
        (lemma3_8_odd_inv_sym_congr K hodd hnu B hsym hinv).elim
          (fun h => Or.inl (isProjCongruent_of_congruent K.toFieldOps h))
          (fun h => Or.inr (isProjCongruent_of_congruent K.toFieldOps h)))
      (fun _ hm => odd_even_id_not_projCongr_diagLast K.toFieldOps hm hnu))

/-- Theorem 3.13 (Grout 2010): Complete blowup characterization of `G_k(F_q)` for all `k >= 0`
and every finite field `F_q` (combining Theorem 2.11, Lemma 3.6, and Lemma 3.12). -/
theorem theorem3_13_summary {F : Type} (K : FinField F) {n : Nat} (G : FinGraph n) :
    (MinRankLe K.toFieldOps G 0 <->
      IsBlowup G (LoopedGraph.union (reducedGraph K (matId K.toFieldOps 0) (isSymmetric_id K.toFieldOps 0))
        LoopedGraph.k1)) /\
    (forall (k : Nat), k % 2 = 1 ->
      (MinRankLe K.toFieldOps G k <->
        IsBlowup G (LoopedGraph.union (reducedGraph K (matId K.toFieldOps k) (isSymmetric_id K.toFieldOps k))
          LoopedGraph.k1))) /\
    (IsCharTwo K.toFieldOps -> forall (m : Nat),
      (MinRankLe K.toFieldOps G (2 * m) <->
        IsBlowup G (LoopedGraph.union (reducedGraph K (matId K.toFieldOps (2 * m))
          (isSymmetric_id K.toFieldOps (2 * m))) LoopedGraph.k1) \/
        IsBlowup G (LoopedGraph.union (reducedGraph K (blockHMat K.toFieldOps m)
          (isSymmetric_blockHMat K.toFieldOps m)) LoopedGraph.k1))) /\
    (IsCharOdd K.toFieldOps -> forall (nu : F), Not (IsSquare K.toFieldOps nu) -> forall (m : Nat),
      (MinRankLe K.toFieldOps G (2 * m) <->
        IsBlowup G (LoopedGraph.union (reducedGraph K (matId K.toFieldOps (2 * m))
          (isSymmetric_id K.toFieldOps (2 * m))) LoopedGraph.k1) \/
        IsBlowup G (LoopedGraph.union (reducedGraph K (diagLast K.toFieldOps (2 * m) nu)
          (isSymmetric_diagLast K.toFieldOps (2 * m) nu)) LoopedGraph.k1))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [theorem2_11_minRankLe_iff K G 0]
    constructor
    . intro (Exists.intro B (Exists.intro hsym (And.intro _ hb)))
      have hBeq : B = matId K.toFieldOps 0 := funext (fun i => Fin.elim0 i)
      subst hBeq; exact hb
    . intro hb
      exact Exists.intro (matId K.toFieldOps 0) (Exists.intro (isSymmetric_id K.toFieldOps 0)
        (And.intro (isInvertible_id K.toFieldOps 0) hb))
  . intro k hkodd
    rw [theorem2_11_minRankLe_iff K G k]
    constructor
    . intro (Exists.intro B (Exists.intro hsym (And.intro hinv hb)))
      letI := K.decEq
      have hproj : IsProjCongruent K.toFieldOps B (matId K.toFieldOps k) := by
        by_cases h2 : K.add K.one K.one = K.zero
        . exact isProjCongruent_of_congruent K.toFieldOps
            ((lemma3_6_char2_classification K h2).1 k hkodd B hsym hinv)
        . exact lemma3_11_odd_order_projCongr_id K h2 hkodd B hsym hinv
      let (Nonempty.intro e) := reducedGraph_projCongr_iso K hsym (isSymmetric_id K.toFieldOps k) hproj
      exact isBlowup_iso_right (loopedGraphIsoUnionK1 e) hb
    . intro hb
      exact Exists.intro (matId K.toFieldOps k) (Exists.intro (isSymmetric_id K.toFieldOps k)
        (And.intro (isInvertible_id K.toFieldOps k) hb))
  . intro h2 m
    rw [theorem2_11_minRankLe_iff K G (2 * m)]
    constructor
    . intro (Exists.intro B (Exists.intro hsym (And.intro hinv hb)))
      rcases (lemma3_6_char2_classification K h2).2.1 m B hsym hinv with hc1 | hc2
      . let (Nonempty.intro e) := reducedGraph_projCongr_iso K hsym (isSymmetric_id K.toFieldOps (2 * m))
          (isProjCongruent_of_congruent K.toFieldOps hc1)
        exact Or.inl (isBlowup_iso_right (loopedGraphIsoUnionK1 e) hb)
      . let (Nonempty.intro e) := reducedGraph_projCongr_iso K hsym (isSymmetric_blockHMat K.toFieldOps m)
          (isProjCongruent_of_congruent K.toFieldOps hc2)
        exact Or.inr (isBlowup_iso_right (loopedGraphIsoUnionK1 e) hb)
    . intro hor
      rcases hor with hb1 | hb2
      . exact Exists.intro (matId K.toFieldOps (2 * m)) (Exists.intro (isSymmetric_id K.toFieldOps (2 * m))
          (And.intro (isInvertible_id K.toFieldOps (2 * m)) hb1))
      . exact Exists.intro (blockHMat K.toFieldOps m) (Exists.intro (isSymmetric_blockHMat K.toFieldOps m)
          (And.intro (isInvertible_blockHMat K.toFieldOps m) hb2))
  . intro hodd nu hnu m
    have hnu_nz : Ne nu K.zero := fun hz => hnu (Exists.intro K.zero (by rw [hz, K.zero_mul]))
    rw [theorem2_11_minRankLe_iff K G (2 * m)]
    constructor
    . intro (Exists.intro B (Exists.intro hsym (And.intro hinv hb)))
      rcases (lemma3_12_odd_classification K hodd hnu).2.1 m B hsym hinv with hp1 | hp2
      . let (Nonempty.intro e) := reducedGraph_projCongr_iso K hsym (isSymmetric_id K.toFieldOps (2 * m)) hp1
        exact Or.inl (isBlowup_iso_right (loopedGraphIsoUnionK1 e) hb)
      . let (Nonempty.intro e) := reducedGraph_projCongr_iso K hsym
          (isSymmetric_diagLast K.toFieldOps (2 * m) nu) hp2
        exact Or.inr (isBlowup_iso_right (loopedGraphIsoUnionK1 e) hb)
    . intro hor
      rcases hor with hb1 | hb2
      . exact Exists.intro (matId K.toFieldOps (2 * m)) (Exists.intro (isSymmetric_id K.toFieldOps (2 * m))
          (And.intro (isInvertible_id K.toFieldOps (2 * m)) hb1))
      . exact Exists.intro (diagLast K.toFieldOps (2 * m) nu)
          (Exists.intro (isSymmetric_diagLast K.toFieldOps (2 * m) nu)
            (And.intro (isInvertible_diagLast K.toFieldOps (2 * m) hnu_nz) hb2))

end PNP.Grout10
