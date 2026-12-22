/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AguileraKT17SetCoverPolyhedronCore

/-!
# Joint Saturation Graphs, Partite-Connected Sufficiency, and Circular-Arc Lemmas

This module formalizes Sections 3, 4, and the first half of Section 5 (Remarks 3.2-3.3,
Lemmas 4.1-4.2, Theorem 4.3, Remark 5.4, and Lemmas 5.5-5.9) of Nestor E. Aguilera,
Ricardo D. Katz, and Paola B. Tolomei, *"Vertex adjacencies in the Set-Covering polyhedron"*
(*Discrete Applied Mathematics* 218:40-56, 2017; `doi:10.1016/j.dam.2016.10.024`,
`arXiv:1406.6015v3`), anchored strictly on `PNP.AguileraKT17SetCoverPolyhedronCore`.

## Main Results

1. **Joint Saturation Graph and Contraction Minors (`Section 1`):**
   - Defines `symmDiffFin`, the bipartite joint saturation graph `JointSatAdj`, explicit walks
     `JointSatWalk`, reachability `JointSatReach`, `IsIsolatedNode`, `IsConnectedG`,
     `IsPartiteConnected`, `IsAlmostConnected`, and proves Remark 3.3 (`symmDiffFin`
     cardinality bounds and the two-node connectivity criterion).
   - Constructs the canonical contraction minor `contractMinor A U` removing dominated
     projected rows, proves `HasNoDomRows (contractMinor A U)`, and establishes transversal
     and minimal-transversal invariance under contraction.
2. **Partite-Connected Sufficiency and Contraction Invariance (`Section 2`):**
   - Proves Lemma 4.1 (support containment and edge balance under strict convex combinations),
     Lemma 4.2, Theorem 4.3 (`IsPartiteConnected A T T' -> IsAdjacent (QStarPoly A) ...`),
     and Remark 3.2 (invariance of minimal transversals, joint saturation adjacency, and
     `Q*(A)` vertex adjacency under contraction of coordinates outside `T union T'`).
3. **Circular Arcs and Row-Circular Foundation Lemmas (`Section 3`):**
   - Defines cyclic distance `cycDist`, directed circular arcs `inArc` / `circArc`,
     `IsCircularVec`, `IsRowCircular`, and cyclic successor `IsNextIn`.
   - Proves Remark 5.4 (every joint saturation edge links cyclic neighbors in `T union T'`),
     Lemma 5.5, Lemma 5.6, Lemma 5.7(a)-(e) (handling size-two supports directly), monotone
     forward-chain coverage, and Lemma 5.9 (`lemma59_same_component_no_common_neighbor`).
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.AguileraKT17JointSatSufficiencyCore

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.AguileraKT17SetCoverPolyhedronCore

private theorem ite_eq_left {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_right {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : Not P) :
    (if P then a else b) = b := by simp [h]

/-- The characteristic vector of any transversal lies in `Q*(A)`. -/
theorem charVec_mem_QStarPoly_of_isTransversal {m n : Nat} {A : BinMat m n}
    {X : Finset (Fin n)} (hX : IsTransversal A X) :
    Membership.mem (QStarPoly A) (charVec X) := by
  rw [QStarPoly_eq_conv_nonnegInt]
  exact subset_convexHull Rat _ (And.intro (isNonnegInt_of_isBinary (isBinary_charVec X))
    ((charVec_mem_QPoly_iff A X).mpr hX))

private theorem isMinimalTransversal_eq_of_subset {m n : Nat} {A : BinMat m n}
    {T U : Finset (Fin n)} (hT : IsMinimalTransversal A T) (hU : IsTransversal A U)
    (hsub : LE.le U T) : U = T :=
  hT.2 U hsub hU

private theorem finset_card_ge_two_of_ne {alpha : Type*} [DecidableEq alpha]
    {S : Finset alpha} {a b : alpha} (ha : Membership.mem S a) (hb : Membership.mem S b)
    (hne : Ne a b) : 2 <= S.card := by
  have hsub : LE.le ({a, b} : Finset alpha) S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    . exact ha
    . exact hb
  have hpair : ({a, b} : Finset alpha).card = 2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  omega

private theorem finset_card_ge_three_of_ne {alpha : Type*} [DecidableEq alpha]
    {S : Finset alpha} {a b c : alpha} (ha : Membership.mem S a) (hb : Membership.mem S b)
    (hc : Membership.mem S c) (hab : Ne a b) (hac : Ne a c) (hbc : Ne b c) : 3 <= S.card := by
  have hsub : LE.le ({a, b, c} : Finset alpha) S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    . exact ha
    . exact hb
    . exact hc
  have hnot1 : Not (Membership.mem ({b, c} : Finset alpha) a) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact And.intro hab hac
  have hcard : ({a, b, c} : Finset alpha).card = 3 := by
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hbc]
  have hle := Finset.card_le_card hsub
  omega

/-! ## Section 1: Joint Saturation Graph and Contraction Minors -/

section JointSaturationGraph

/-- Symmetric difference `(T \ T') union (T' \ T)` forming the node collection of `G_A(T, T')`. -/
def symmDiffFin {n : Nat} (T T' : Finset (Fin n)) : Finset (Fin n) :=
  Union.union (T \ T') (T' \ T)

/-- Membership characterization for `symmDiffFin`. -/
theorem mem_symmDiffFin_iff {n : Nat} {T T' : Finset (Fin n)} {x : Fin n} :
    Membership.mem (symmDiffFin T T') x <->
      (Membership.mem T x /\ Not (Membership.mem T' x)) \/
      (Membership.mem T' x /\ Not (Membership.mem T x)) := by
  simp only [symmDiffFin, Finset.mem_union, Finset.mem_sdiff]

/-- Symmetry of `symmDiffFin`. -/
theorem symmDiffFin_comm {n : Nat} (T T' : Finset (Fin n)) :
    symmDiffFin T T' = symmDiffFin T' T := by
  ext x; simp only [mem_symmDiffFin_iff]; tauto

/-- Oriented joint saturation edge from `p in T \ T'` to `q in T' \ T` (Definition 3.1, Eq. 3.1). -/
def JointSatDir {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n)) (p q : Fin n) : Prop :=
  Membership.mem (T \ T') p /\ Membership.mem (T' \ T) q /\
    exists t : Fin m,
      Inter.inter (rowSupp A t) T = {p} /\ Inter.inter (rowSupp A t) T' = {q}

/-- Undirected joint saturation adjacency `p <-> q` in `G_A(T, T')` (Definition 3.1). -/
def JointSatAdj {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n)) (p q : Fin n) : Prop :=
  JointSatDir A T T' p q \/ JointSatDir A T T' q p

/-- Decidability of `JointSatDir` for concrete matrices and supports. -/
instance instDecidableJointSatDir {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n))
    (p q : Fin n) : Decidable (JointSatDir A T T' p q) := by
  unfold JointSatDir
  infer_instance

/-- Decidability of `JointSatAdj` for concrete matrices and supports. -/
instance instDecidableJointSatAdj {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n))
    (p q : Fin n) : Decidable (JointSatAdj A T T' p q) := by
  unfold JointSatAdj
  infer_instance

/-- Equivalence between Eq. (3.1) and intersection with `T union T'` equal to `{p, q}`. -/
theorem jointSatDir_iff_inter_union {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {p q : Fin n} :
    JointSatDir A T T' p q <->
      Membership.mem (T \ T') p /\ Membership.mem (T' \ T) q /\
      exists t : Fin m, Inter.inter (rowSupp A t) (Union.union T T') = {p, q} := by
  constructor
  . intro h
    cases h with | intro hp h1 => cases h1 with | intro hq h2 => cases h2 with | intro t ht =>
    refine And.intro hp (And.intro hq (Exists.intro t ?_))
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    . intro hx
      rcases hx.2 with hxT | hxT'
      . have hmem : Membership.mem (Inter.inter (rowSupp A t) T) x :=
          Finset.mem_inter.mpr (And.intro hx.1 hxT)
        rw [ht.1, Finset.mem_singleton] at hmem
        exact Or.inl hmem
      . have hmem : Membership.mem (Inter.inter (rowSupp A t) T') x :=
          Finset.mem_inter.mpr (And.intro hx.1 hxT')
        rw [ht.2, Finset.mem_singleton] at hmem
        exact Or.inr hmem
    . intro hx
      rcases hx with hxp | hxq
      . subst hxp
        have hmem : Membership.mem (Inter.inter (rowSupp A t) T) x := by rw [ht.1]; simp
        exact And.intro (Finset.mem_inter.mp hmem).1 (Or.inl (Finset.mem_inter.mp hmem).2)
      . subst hxq
        have hmem : Membership.mem (Inter.inter (rowSupp A t) T') x := by rw [ht.2]; simp
        exact And.intro (Finset.mem_inter.mp hmem).1 (Or.inr (Finset.mem_inter.mp hmem).2)
  . intro h
    cases h with | intro hp h1 => cases h1 with | intro hq h2 => cases h2 with | intro t ht =>
    have hpT : Membership.mem T p := (Finset.mem_sdiff.mp hp).1
    have hpNotT' : Not (Membership.mem T' p) := (Finset.mem_sdiff.mp hp).2
    have hqT' : Membership.mem T' q := (Finset.mem_sdiff.mp hq).1
    have hqNotT : Not (Membership.mem T q) := (Finset.mem_sdiff.mp hq).2
    refine And.intro hp (And.intro hq (Exists.intro t (And.intro ?_ ?_)))
    . ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      . intro hx
        have hmem : Membership.mem (Inter.inter (rowSupp A t) (Union.union T T')) x :=
          Finset.mem_inter.mpr (And.intro hx.1 (Finset.mem_union_left T' hx.2))
        rw [ht, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        . rfl
        . exact absurd hx.2 hqNotT
      . intro hx
        subst hx
        have hmem : Membership.mem (Inter.inter (rowSupp A t) (Union.union T T')) x := by
          rw [ht]; simp
        exact And.intro (Finset.mem_inter.mp hmem).1 hpT
    . ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      . intro hx
        have hmem : Membership.mem (Inter.inter (rowSupp A t) (Union.union T T')) x :=
          Finset.mem_inter.mpr (And.intro hx.1 (Finset.mem_union_right T hx.2))
        rw [ht, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        . exact absurd hx.2 hpNotT'
        . rfl
      . intro hx
        subst hx
        have hmem : Membership.mem (Inter.inter (rowSupp A t) (Union.union T T')) x := by
          rw [ht]; simp
        exact And.intro (Finset.mem_inter.mp hmem).1 hqT'

/-- Symmetry of `JointSatAdj` in its endpoints. -/
theorem jointSatAdj_symm {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {p q : Fin n}
    (h : JointSatAdj A T T' p q) : JointSatAdj A T T' q p :=
  h.symm

/-- Symmetry of `JointSatAdj` under swapping `T` and `T'`. -/
theorem jointSatAdj_swap {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {p q : Fin n}
    (h : JointSatAdj A T T' p q) : JointSatAdj A T' T p q := by
  rcases h with h1 | h2
  . refine Or.inr (And.intro h1.2.1 (And.intro h1.1 ?_))
    cases h1.2.2 with | intro t ht => exact Exists.intro t (And.intro ht.2 ht.1)
  . refine Or.inl (And.intro h2.2.1 (And.intro h2.1 ?_))
    cases h2.2.2 with | intro t ht => exact Exists.intro t (And.intro ht.2 ht.1)

/-- Irreflexivity of `JointSatAdj`. -/
theorem jointSatAdj_ne {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {p q : Fin n}
    (h : JointSatAdj A T T' p q) : Ne p q := by
  intro heq
  subst heq
  rcases h with h1 | h2
  . exact (Finset.mem_sdiff.mp h1.1).2 (Finset.mem_sdiff.mp h1.2.1).1
  . exact (Finset.mem_sdiff.mp h2.1).2 (Finset.mem_sdiff.mp h2.2.1).1

/-- Left endpoint of a joint saturation edge belongs to `symmDiffFin T T'`. -/
theorem jointSatAdj_mem_left {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {p q : Fin n}
    (h : JointSatAdj A T T' p q) : Membership.mem (symmDiffFin T T') p := by
  rcases h with h1 | h2
  . exact Finset.mem_union_left _ h1.1
  . exact Finset.mem_union_right _ h2.2.1

/-- Right endpoint of a joint saturation edge belongs to `symmDiffFin T T'`. -/
theorem jointSatAdj_mem_right {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {p q : Fin n}
    (h : JointSatAdj A T T' p q) : Membership.mem (symmDiffFin T T') q :=
  jointSatAdj_mem_left (jointSatAdj_symm h)

/-- Explicit walk predicate on `symmDiffFin T T'` in the joint saturation graph `G_A(T, T')`. -/
inductive JointSatWalk {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n)) :
    Fin n -> Fin n -> List (Fin n) -> Prop where
  | single {u : Fin n} (hu : Membership.mem (symmDiffFin T T') u) :
      JointSatWalk A T T' u u [u]
  | step {u v w : Fin n} {L : List (Fin n)} (huv : JointSatAdj A T T' u v)
      (hrest : JointSatWalk A T T' v w L) :
      JointSatWalk A T T' u w (u :: L)

/-- Every node listed in a `JointSatWalk` belongs to `symmDiffFin T T'`. -/
theorem jointSatWalk_mem_symmDiff {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk A T T' u v L) :
    forall x, Membership.mem L x -> Membership.mem (symmDiffFin T T') x := by
  induction hW with
  | single hu =>
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hu
  | step huv _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    . exact jointSatAdj_mem_left huv
    . exact ih x hx

/-- Start and end nodes of a `JointSatWalk` appear in the walk list. -/
theorem jointSatWalk_endpoints_mem {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk A T T' u v L) :
    Membership.mem L u /\ Membership.mem L v := by
  induction hW with
  | single _ => exact And.intro (by simp) (by simp)
  | step _ _ ih => exact And.intro (by simp) (List.mem_cons_of_mem _ ih.2)

/-- Concatenation of two walks sharing an endpoint. -/
theorem jointSatWalk_append {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {u v w : Fin n} {L1 L2 : List (Fin n)}
    (h1 : JointSatWalk A T T' u v L1) (h2 : JointSatWalk A T T' v w L2) :
    exists L3 : List (Fin n), JointSatWalk A T T' u w L3 /\
      (forall x, Membership.mem L3 x -> Membership.mem L1 x \/ Membership.mem L2 x) := by
  induction h1 with
  | single _ =>
    exact Exists.intro L2 (And.intro h2 fun _ hx => Or.inr hx)
  | step huv _ ih =>
    cases ih h2 with | intro L3 h3 =>
    refine Exists.intro (_ :: L3) (And.intro (JointSatWalk.step huv h3.1) fun x hx => ?_)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    . exact Or.inl (by simp)
    . rcases h3.2 x hx with hL1 | hL2
      . exact Or.inl (List.mem_cons_of_mem _ hL1)
      . exact Or.inr hL2

/-- Reversal of a walk in the undirected joint saturation graph. -/
theorem jointSatWalk_reverse {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk A T T' u v L) :
    exists L' : List (Fin n), JointSatWalk A T T' v u L' /\
      (forall x, Membership.mem L' x -> Membership.mem L x) := by
  induction hW with
  | single hu => exact Exists.intro _ (And.intro (JointSatWalk.single hu) fun _ hx => hx)
  | step huv hrest ih =>
    rename_i a b c rest
    cases ih with | intro L' hL' =>
    have hstep : JointSatWalk A T T' b a [b, a] :=
      JointSatWalk.step (jointSatAdj_symm huv) (JointSatWalk.single (jointSatAdj_mem_left huv))
    cases jointSatWalk_append hL'.1 hstep with | intro L3 h3 =>
    refine Exists.intro L3 (And.intro h3.1 fun x hx => ?_)
    rcases h3.2 x hx with h1 | h2
    . exact List.mem_cons_of_mem _ (hL'.2 x h1)
    . simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      . exact List.mem_cons_of_mem _ (jointSatWalk_endpoints_mem hrest).1
      . exact List.mem_cons_self

/-- Swapping `T` and `T'` preserves walks. -/
theorem jointSatWalk_swap {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk A T T' u v L) :
    JointSatWalk A T' T u v L := by
  induction hW with
  | single hu => exact JointSatWalk.single (by rwa [symmDiffFin_comm])
  | step huv _ ih => exact JointSatWalk.step (jointSatAdj_swap huv) ih

/-- Suffix extraction from a simple (`Nodup`) walk starting at any node in the walk. -/
theorem jointSatWalk_drop_nodup {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk A T T' u v L) (hnd : L.Nodup)
    {x : Fin n} (hx : Membership.mem L x) :
    exists L' : List (Fin n), JointSatWalk A T T' x v L' /\ L'.Nodup /\
      (forall y, Membership.mem L' y -> Membership.mem L y) := by
  induction hW with
  | single hu =>
    simp only [List.mem_singleton] at hx
    subst hx
    exact Exists.intro [_] (And.intro (JointSatWalk.single hu) (And.intro hnd fun _ hy => hy))
  | step huv hrest ih =>
    rename_i a b c rest
    simp only [List.mem_cons] at hx
    rcases hx with hxa | hx
    . subst hxa
      exact Exists.intro (x :: rest) (And.intro (JointSatWalk.step huv hrest) (And.intro hnd fun _ hy => hy))
    . cases ih (List.nodup_cons.mp hnd).2 hx with | intro L' hL' =>
      exact Exists.intro L' (And.intro hL'.1 (And.intro hL'.2.1 fun y hy =>
        List.mem_cons_of_mem _ (hL'.2.2 y hy)))

/-- Every walk between `u` and `v` can be shortcut to a simple (`Nodup`) path whose nodes are a
subset of the original walk. -/
theorem jointSatWalk_to_simple {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk A T T' u v L) :
    exists L' : List (Fin n), JointSatWalk A T T' u v L' /\ L'.Nodup /\
      (forall y, Membership.mem L' y -> Membership.mem L y) := by
  induction hW with
  | single hu =>
    exact Exists.intro [_] (And.intro (JointSatWalk.single hu)
      (And.intro (List.nodup_singleton _) fun _ hy => hy))
  | step huv hrest ih =>
    rename_i a b c rest
    cases ih with | intro Lsub hsub =>
    by_cases hmem : Membership.mem Lsub a
    . cases jointSatWalk_drop_nodup hsub.1 hsub.2.1 hmem with | intro L' hL' =>
      exact Exists.intro L' (And.intro hL'.1 (And.intro hL'.2.1 fun y hy =>
        List.mem_cons_of_mem _ (hsub.2.2 y (hL'.2.2 y hy))))
    . refine Exists.intro (a :: Lsub) (And.intro (JointSatWalk.step huv hsub.1)
        (And.intro (List.nodup_cons.mpr (And.intro hmem hsub.2.1)) fun y hy => ?_))
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      . exact List.mem_cons_self
      . exact List.mem_cons_of_mem _ (hsub.2.2 y hy)

/-- Reachability between two nodes of `G_A(T, T')`. -/
def JointSatReach {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n)) (u v : Fin n) : Prop :=
  exists L : List (Fin n), JointSatWalk A T T' u v L

/-- Reflexivity of `JointSatReach` on `symmDiffFin T T'`. -/
theorem jointSatReach_refl {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {u : Fin n}
    (hu : Membership.mem (symmDiffFin T T') u) : JointSatReach A T T' u u :=
  Exists.intro [u] (JointSatWalk.single hu)

/-- Single-edge reachability in `G_A(T, T')`. -/
theorem jointSatReach_of_adj {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {u v : Fin n}
    (h : JointSatAdj A T T' u v) : JointSatReach A T T' u v :=
  Exists.intro [u, v] (JointSatWalk.step h (JointSatWalk.single (jointSatAdj_mem_right h)))

/-- Symmetry of `JointSatReach`. -/
theorem jointSatReach_symm {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {u v : Fin n}
    (h : JointSatReach A T T' u v) : JointSatReach A T T' v u := by
  cases h with | intro L hL =>
  cases jointSatWalk_reverse hL with | intro L' hL' => exact Exists.intro L' hL'.1

/-- Transitivity of `JointSatReach`. -/
theorem jointSatReach_trans {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {u v w : Fin n}
    (h1 : JointSatReach A T T' u v) (h2 : JointSatReach A T T' v w) :
    JointSatReach A T T' u w := by
  cases h1 with | intro L1 hL1 => cases h2 with | intro L2 hL2 =>
  cases jointSatWalk_append hL1 hL2 with | intro L3 hL3 => exact Exists.intro L3 hL3.1

/-- Swapping `T` and `T'` preserves `JointSatReach`. -/
theorem jointSatReach_swap {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)} {u v : Fin n}
    (h : JointSatReach A T T' u v) : JointSatReach A T' T u v := by
  cases h with | intro L hL => exact Exists.intro L (jointSatWalk_swap hL)

/-- Every pair of reachable nodes admits a simple (`Nodup`) path in `G_A(T, T')`. -/
theorem exists_simple_jointSatWalk {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {u v : Fin n} (h : JointSatReach A T T' u v) :
    exists L : List (Fin n), JointSatWalk A T T' u v L /\ L.Nodup := by
  cases h with | intro L hL =>
  cases jointSatWalk_to_simple hL with | intro L' hL' =>
  exact Exists.intro L' (And.intro hL'.1 hL'.2.1)

/-- An isolated node of `G_A(T, T')` belongs to `symmDiffFin T T'` and has no neighbors. -/
def IsIsolatedNode {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n)) (u : Fin n) : Prop :=
  Membership.mem (symmDiffFin T T') u /\ forall v : Fin n, Not (JointSatAdj A T T' u v)

/-- `G_A(T, T')` is connected when `symmDiffFin T T'` is nonempty and pairwise reachable. -/
def IsConnectedG {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n)) : Prop :=
  (symmDiffFin T T').Nonempty /\
    forall u v : Fin n, Membership.mem (symmDiffFin T T') u ->
      Membership.mem (symmDiffFin T T') v -> JointSatReach A T T' u v

/-- `G_A(T, T')` is partite-connected when at least one partite subset (`T \ T'` or `T' \ T`)
lies inside a single connected component (Definition 3.4). -/
def IsPartiteConnected {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n)) : Prop :=
  (forall u v : Fin n, Membership.mem (T \ T') u -> Membership.mem (T \ T') v ->
    JointSatReach A T T' u v) \/
  (forall u v : Fin n, Membership.mem (T' \ T) u -> Membership.mem (T' \ T) v ->
    JointSatReach A T T' u v)

/-- `G_A(T, T')` is almost-connected when it has exactly two components, one of which is a single
isolated node (Definition 3.4). -/
def IsAlmostConnected {m n : Nat} (A : BinMat m n) (T T' : Finset (Fin n)) : Prop :=
  exists z : Fin n, IsIsolatedNode A T T' z /\
    ((symmDiffFin T T').erase z).Nonempty /\
    forall u v : Fin n, Membership.mem ((symmDiffFin T T').erase z) u ->
      Membership.mem ((symmDiffFin T T').erase z) v -> JointSatReach A T T' u v

/-- Connectedness implies partite-connectedness (Definition 3.4). -/
theorem isConnectedG_implies_isPartiteConnected {m n : Nat} {A : BinMat m n}
    {T T' : Finset (Fin n)} (h : IsConnectedG A T T') : IsPartiteConnected A T T' :=
  Or.inl fun u v hu hv => h.2 u v (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hv)

/-- Almost-connectedness implies partite-connectedness (Definition 3.4). -/
theorem isAlmostConnected_implies_isPartiteConnected {m n : Nat} {A : BinMat m n}
    {T T' : Finset (Fin n)} (h : IsAlmostConnected A T T') : IsPartiteConnected A T T' := by
  cases h with | intro z hz =>
  have hzmem := hz.1.1
  rcases Finset.mem_union.mp hzmem with hzL | hzR
  . refine Or.inr fun u v hu hv => hz.2.2 u v ?_ ?_
    . refine Finset.mem_erase.mpr (And.intro ?_ (Finset.mem_union_right _ hu))
      intro heq; subst heq; exact (Finset.mem_sdiff.mp hzL).2 (Finset.mem_sdiff.mp hu).1
    . refine Finset.mem_erase.mpr (And.intro ?_ (Finset.mem_union_right _ hv))
      intro heq; subst heq; exact (Finset.mem_sdiff.mp hzL).2 (Finset.mem_sdiff.mp hv).1
  . refine Or.inl fun u v hu hv => hz.2.2 u v ?_ ?_
    . refine Finset.mem_erase.mpr (And.intro ?_ (Finset.mem_union_left _ hu))
      intro heq; subst heq; exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_sdiff.mp hu).1
    . refine Finset.mem_erase.mpr (And.intro ?_ (Finset.mem_union_left _ hv))
      intro heq; subst heq; exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_sdiff.mp hv).1

/-- An almost-connected graph is never connected (Definition 3.4). -/
theorem isAlmostConnected_not_isConnectedG {m n : Nat} {A : BinMat m n}
    {T T' : Finset (Fin n)} (h : IsAlmostConnected A T T') : Not (IsConnectedG A T T') := by
  intro hc
  cases h with | intro z hz =>
  cases hz.2.1 with | intro u hu =>
  have huz : Ne u z := (Finset.mem_erase.mp hu).1
  have huS : Membership.mem (symmDiffFin T T') u := (Finset.mem_erase.mp hu).2
  cases hc.2 z u hz.1.1 huS with | intro L hL =>
  cases hL with
  | single _ => exact huz rfl
  | step hzv _ => exact hz.1.2 _ hzv

/-- Symmetry of `IsConnectedG` under swapping `T` and `T'`. -/
theorem isConnectedG_swap {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    (h : IsConnectedG A T T') : IsConnectedG A T' T := by
  refine And.intro (by rw [symmDiffFin_comm]; exact h.1) fun u v hu hv => ?_
  rw [symmDiffFin_comm] at hu hv
  exact jointSatReach_swap (h.2 u v hu hv)

/-- Symmetry of `IsAlmostConnected` under swapping `T` and `T'`. -/
theorem isAlmostConnected_swap {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    (h : IsAlmostConnected A T T') : IsAlmostConnected A T' T := by
  cases h with | intro z hz =>
  refine Exists.intro z (And.intro (And.intro (by rw [symmDiffFin_comm]; exact hz.1.1)
    fun v hadj => hz.1.2 v (jointSatAdj_swap hadj))
    (And.intro (by rw [symmDiffFin_comm]; exact hz.2.1) fun u v hu hv => ?_))
  rw [symmDiffFin_comm] at hu hv
  exact jointSatReach_swap (hz.2.2 u v hu hv)

/-- Remark 3.3: for distinct minimal transversals `T` and `T'`, both partite subsets `T \ T'` and
`T' \ T` are nonempty, `G_A(T, T')` has at least two nodes, and if it has exactly two nodes then
it is connected. -/
theorem remark33_symmDiff_card_ge_two {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T') :
    (T \ T').Nonempty /\ (T' \ T).Nonempty /\ 2 <= (symmDiffFin T T').card /\
    ((symmDiffFin T T').card = 2 -> IsConnectedG A T T') := by
  have hL : (T \ T').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (isMinimalTransversal_eq_of_subset hT' hT.1 hemp)
  have hR : (T' \ T).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (isMinimalTransversal_eq_of_subset hT hT'.1 hemp).symm
  cases hL with | intro p hp => cases hR with | intro q hq =>
  have hpq : Ne p q := by
    intro heq; subst heq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  have hge2 : 2 <= (symmDiffFin T T').card :=
    finset_card_ge_two_of_ne (Finset.mem_union_left _ hp) (Finset.mem_union_right _ hq) hpq
  refine And.intro (Exists.intro p hp) (And.intro (Exists.intro q hq) (And.intro hge2 ?_))
  intro hcard2
  have hpair_sub : LE.le ({p, q} : Finset (Fin n)) (symmDiffFin T T') := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    . exact Finset.mem_union_left _ hp
    . exact Finset.mem_union_right _ hq
  have hsymm_eq : symmDiffFin T T' = {p, q} :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hpq, hcard2])).symm
  have hpT : Membership.mem T p := (Finset.mem_sdiff.mp hp).1
  cases minimalTransversal_unique_hit hT hpT with | intro t ht =>
  have htT' : Inter.inter (rowSupp A t) T' = {q} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    . intro hx
      by_cases hxT : Membership.mem T x
      . have hmem : Membership.mem (Inter.inter (rowSupp A t) T) x :=
          Finset.mem_inter.mpr (And.intro hx.1 hxT)
        rw [ht, Finset.mem_singleton] at hmem
        subst hmem
        exact absurd hx.2 (Finset.mem_sdiff.mp hp).2
      . have hmem : Membership.mem (symmDiffFin T T') x :=
          Finset.mem_union_right _ (Finset.mem_sdiff.mpr (And.intro hx.2 hxT))
        rw [hsymm_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        . exact absurd hpT hxT
        . rfl
    . intro hx
      subst hx
      cases hT'.1 t with | intro y hy =>
      have hyT' : Membership.mem T' y := (Finset.mem_inter.mp hy).2
      have hyC : Membership.mem (rowSupp A t) y := (Finset.mem_inter.mp hy).1
      by_cases hyT : Membership.mem T y
      . have hmem : Membership.mem (Inter.inter (rowSupp A t) T) y :=
          Finset.mem_inter.mpr (And.intro hyC hyT)
        rw [ht, Finset.mem_singleton] at hmem
        subst hmem
        exact absurd hyT' (Finset.mem_sdiff.mp hp).2
      . have hmem : Membership.mem (symmDiffFin T T') y :=
          Finset.mem_union_right _ (Finset.mem_sdiff.mpr (And.intro hyT' hyT))
        rw [hsymm_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        . exact absurd hpT hyT
        . exact And.intro hyC hyT'
  have hadj : JointSatAdj A T T' p q :=
    Or.inl (And.intro hp (And.intro hq (Exists.intro t (And.intro ht htT'))))
  refine And.intro (Exists.intro p (Finset.mem_union_left _ hp)) fun u v hu hv => ?_
  rw [hsymm_eq, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  . exact jointSatReach_refl (Finset.mem_union_left _ hp)
  . exact jointSatReach_of_adj hadj
  . exact jointSatReach_of_adj (jointSatAdj_symm hadj)
  . exact jointSatReach_refl (Finset.mem_union_right _ hq)

/-- Predicate stating that row `t`'s projection `rowSupp A t cap U` is inclusion-minimal among
all projected rows of `A` onto `U`. -/
def IsMinProjRow {m n : Nat} (A : BinMat m n) (U : Finset (Fin n)) (t : Fin m) : Prop :=
  forall s : Fin m,
    LE.le (Inter.inter (rowSupp A s) U) (Inter.inter (rowSupp A t) U) ->
    Inter.inter (rowSupp A s) U = Inter.inter (rowSupp A t) U

/-- Canonical minimal projected row predicate: minimal projected support and smallest row index
realizing that support (eliminates duplicate rows in `contractMinor`). -/
def isCanonMinProjRow {m n : Nat} (A : BinMat m n) (U : Finset (Fin n)) (t : Fin m) : Prop :=
  IsMinProjRow A U t /\
    forall s : Fin m, Inter.inter (rowSupp A s) U = Inter.inter (rowSupp A t) U -> t <= s

/-- Decidability of `IsMinProjRow`. -/
instance instDecidableIsMinProjRow {m n : Nat} (A : BinMat m n) (U : Finset (Fin n)) (t : Fin m) :
    Decidable (IsMinProjRow A U t) := by
  unfold IsMinProjRow
  infer_instance

/-- Decidability of `isCanonMinProjRow`. -/
instance instDecidableIsCanonMinProjRow {m n : Nat} (A : BinMat m n) (U : Finset (Fin n))
    (t : Fin m) : Decidable (isCanonMinProjRow A U t) := by
  unfold isCanonMinProjRow
  infer_instance

/-- Every row `s` dominates some minimal projected row `t` on `U`. -/
theorem exists_minProjRow_subset {m n : Nat} (A : BinMat m n) (U : Finset (Fin n)) (s : Fin m) :
    exists t : Fin m,
      LE.le (Inter.inter (rowSupp A t) U) (Inter.inter (rowSupp A s) U) /\ IsMinProjRow A U t := by
  let S : Finset (Fin m) :=
    Finset.univ.filter fun r => LE.le (Inter.inter (rowSupp A r) U) (Inter.inter (rowSupp A s) U)
  have hSne : S.Nonempty := Exists.intro s (Finset.mem_filter.mpr (And.intro (Finset.mem_univ s) (le_refl _)))
  cases Finset.exists_min_image S (fun r => (Inter.inter (rowSupp A r) U).card) hSne with
  | intro t ht =>
  have htS : LE.le (Inter.inter (rowSupp A t) U) (Inter.inter (rowSupp A s) U) :=
    (Finset.mem_filter.mp ht.1).2
  refine Exists.intro t (And.intro htS fun r hr => ?_)
  have hrS : Membership.mem S r :=
    Finset.mem_filter.mpr (And.intro (Finset.mem_univ r) (le_trans hr htS))
  exact Finset.eq_of_subset_of_card_le hr (ht.2 r hrS)

/-- Every row `s` dominates a canonical minimal projected row `t` on `U`. -/
theorem exists_canonMinProjRow_subset {m n : Nat} (A : BinMat m n) (U : Finset (Fin n))
    (s : Fin m) :
    exists t : Fin m,
      LE.le (Inter.inter (rowSupp A t) U) (Inter.inter (rowSupp A s) U) /\
      isCanonMinProjRow A U t := by
  cases exists_minProjRow_subset A U s with | intro t0 ht0 =>
  let E : Finset (Fin m) :=
    Finset.univ.filter fun r => Inter.inter (rowSupp A r) U = Inter.inter (rowSupp A t0) U
  have hEne : E.Nonempty := Exists.intro t0 (Finset.mem_filter.mpr (And.intro (Finset.mem_univ t0) rfl))
  let t : Fin m := E.min' hEne
  have htE : Inter.inter (rowSupp A t) U = Inter.inter (rowSupp A t0) U :=
    (Finset.mem_filter.mp (Finset.min'_mem E hEne)).2
  refine Exists.intro t (And.intro (by rw [htE]; exact ht0.1) (And.intro ?_ ?_))
  . intro r hr; rw [htE] at hr; rw [htE]; exact ht0.2 r hr
  . intro r hr
    have hrE : Membership.mem E r := Finset.mem_filter.mpr (And.intro (Finset.mem_univ r) (hr.trans htE))
    exact Finset.min'_le E r hrE

/-- Finset of canonical minimal projected row indices of `A` on `U`. -/
def contractRowIdx {m n : Nat} (A : BinMat m n) (U : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun t => isCanonMinProjRow A U t

/-- Contraction minor `A / ([n] \ U)` restricting columns to `U` (in order) and keeping only
canonical inclusion-minimal projected rows (Remark 3.2). -/
def contractMinor {m n : Nat} (A : BinMat m n) (U : Finset (Fin n)) :
    BinMat (contractRowIdx A U).card U.card :=
  fun i j =>
    A ((contractRowIdx A U).orderEmbOfFin rfl i) (U.orderEmbOfFin rfl j)

/-- Image of a subset `S <= U` under the inverse of the order-preserving embedding `Fin U.card -> U`. -/
def projSubset {n : Nat} (U S : Finset (Fin n)) : Finset (Fin U.card) :=
  Finset.univ.filter fun j => Membership.mem S (U.orderEmbOfFin rfl j)

/-- Membership equivalence for `projSubset`. -/
theorem mem_projSubset_iff {n : Nat} {U S : Finset (Fin n)} {j : Fin U.card} :
    Membership.mem (projSubset U S) j <-> Membership.mem S (U.orderEmbOfFin rfl j) := by
  simp only [projSubset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Lift of a subset of `Fin U.card` back into `U : Finset (Fin n)`. -/
def liftSubset {n : Nat} (U : Finset (Fin n)) (K : Finset (Fin U.card)) : Finset (Fin n) :=
  K.image (U.orderEmbOfFin rfl)

/-- Every element of `liftSubset U K` belongs to `U`. -/
theorem liftSubset_subset {n : Nat} (U : Finset (Fin n)) (K : Finset (Fin U.card)) :
    LE.le (liftSubset U K) U := by
  intro x hx
  cases Finset.mem_image.mp hx with | intro j hj =>
  rw [<- hj.2]
  exact Finset.orderEmbOfFin_mem U rfl j

/-- `projSubset` and `liftSubset` are inverse bijections on subsets of `U`. -/
theorem liftSubset_projSubset {n : Nat} {U S : Finset (Fin n)} (hSU : LE.le S U) :
    liftSubset U (projSubset U S) = S := by
  ext x
  simp only [liftSubset, Finset.mem_image, mem_projSubset_iff]
  constructor
  . intro h; cases h with | intro j hj => rw [<- hj.2]; exact hj.1
  . intro hx
    have hxU : Membership.mem U x := hSU hx
    have hmem_range : Membership.mem (Set.range (U.orderEmbOfFin rfl)) x := by
      rw [Finset.range_orderEmbOfFin]; exact hxU
    cases hmem_range with | intro j hj =>
    exact Exists.intro j (And.intro (by rw [hj]; exact hx) hj)

/-- `projSubset` is left-inverse to `liftSubset`. -/
theorem projSubset_liftSubset {n : Nat} (U : Finset (Fin n)) (K : Finset (Fin U.card)) :
    projSubset U (liftSubset U K) = K := by
  ext j
  simp only [mem_projSubset_iff, liftSubset, Finset.mem_image]
  constructor
  . intro h; cases h with | intro j' hj' =>
    have heq : j' = j := (U.orderEmbOfFin rfl).injective hj'.2
    rw [<- heq]; exact hj'.1
  . intro hj; exact Exists.intro j (And.intro hj rfl)

/-- Row support of `contractMinor A U` at index `i` equals the projected row of `A`. -/
theorem rowSupp_contractMinor {m n : Nat} (A : BinMat m n) (U : Finset (Fin n))
    (i : Fin (contractRowIdx A U).card) :
    rowSupp (contractMinor A U) i =
      projSubset U (Inter.inter (rowSupp A ((contractRowIdx A U).orderEmbOfFin rfl i)) U) := by
  ext j
  simp only [mem_rowSupp_iff, contractMinor, mem_projSubset_iff, Finset.mem_inter]
  exact (and_iff_left (Finset.orderEmbOfFin_mem U rfl j)).symm

/-- The canonical contraction minor `contractMinor A U` never has dominating rows. -/
theorem contractMinor_hasNoDomRows {m n : Nat} (A : BinMat m n) (U : Finset (Fin n)) :
    HasNoDomRows (contractMinor A U) := by
  intro i1 i2 hsub
  let t1 := (contractRowIdx A U).orderEmbOfFin rfl i1
  let t2 := (contractRowIdx A U).orderEmbOfFin rfl i2
  have ht1 : isCanonMinProjRow A U t1 :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (contractRowIdx A U) rfl i1)).2
  have ht2 : isCanonMinProjRow A U t2 :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (contractRowIdx A U) rfl i2)).2
  have hsubU : LE.le (Inter.inter (rowSupp A t1) U) (Inter.inter (rowSupp A t2) U) := by
    intro x hx
    have hxU : Membership.mem U x := (Finset.mem_inter.mp hx).2
    have hmem_range : Membership.mem (Set.range (U.orderEmbOfFin rfl)) x := by
      rw [Finset.range_orderEmbOfFin]; exact hxU
    cases hmem_range with | intro j hj =>
    have hj1 : Membership.mem (rowSupp (contractMinor A U) i1) j := by
      rw [rowSupp_contractMinor, mem_projSubset_iff, hj]; exact hx
    have hj2 := hsub hj1
    rw [rowSupp_contractMinor, mem_projSubset_iff, hj] at hj2
    exact hj2
  have heqU : Inter.inter (rowSupp A t1) U = Inter.inter (rowSupp A t2) U := ht2.1 t1 hsubU
  have hle1 : t1 <= t2 := ht1.2 t2 heqU.symm
  have hle2 : t2 <= t1 := ht2.2 t1 heqU
  exact (contractRowIdx A U).orderEmbOfFin rfl |>.injective (le_antisymm hle1 hle2)

/-- Transversal equivalence between `contractMinor A U` and subsets of `U` in `A`. -/
theorem isTransversal_contractMinor_iff {m n : Nat} (A : BinMat m n) (U : Finset (Fin n))
    (K : Finset (Fin U.card)) :
    IsTransversal (contractMinor A U) K <-> IsTransversal A (liftSubset U K) := by
  constructor
  . intro hK s
    cases exists_canonMinProjRow_subset A U s with | intro t ht =>
    have htmem : Membership.mem (contractRowIdx A U) t :=
      Finset.mem_filter.mpr (And.intro (Finset.mem_univ t) ht.2)
    have hrange : Membership.mem (Set.range ((contractRowIdx A U).orderEmbOfFin rfl)) t := by
      rw [Finset.range_orderEmbOfFin]; exact htmem
    cases hrange with | intro i hi =>
    cases hK i with | intro j hj =>
    have hjC : Membership.mem (Inter.inter (rowSupp A t) U) (U.orderEmbOfFin rfl j) := by
      have h1 := (Finset.mem_inter.mp hj).1
      rw [rowSupp_contractMinor, mem_projSubset_iff, hi] at h1
      exact h1
    have hjS : Membership.mem (rowSupp A s) (U.orderEmbOfFin rfl j) :=
      (Finset.mem_inter.mp (ht.1 hjC)).1
    exact Exists.intro (U.orderEmbOfFin rfl j) (Finset.mem_inter.mpr
      (And.intro hjS (Finset.mem_image.mpr (Exists.intro j (And.intro (Finset.mem_inter.mp hj).2 rfl)))))
  . intro hL i
    let t := (contractRowIdx A U).orderEmbOfFin rfl i
    cases hL t with | intro x hx =>
    have hxC : Membership.mem (rowSupp A t) x := (Finset.mem_inter.mp hx).1
    cases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with | intro j hj =>
    refine Exists.intro j (Finset.mem_inter.mpr (And.intro ?_ hj.1))
    rw [rowSupp_contractMinor, mem_projSubset_iff, hj.2]
    exact Finset.mem_inter.mpr (And.intro hxC (by rw [<- hj.2]; exact Finset.orderEmbOfFin_mem U rfl j))

/-- Minimal transversal equivalence between `contractMinor A U` and subsets of `U` in `A`. -/
theorem isMinimalTransversal_contractMinor_iff {m n : Nat} (A : BinMat m n) (U : Finset (Fin n))
    (K : Finset (Fin U.card)) :
    IsMinimalTransversal (contractMinor A U) K <-> IsMinimalTransversal A (liftSubset U K) := by
  constructor
  . intro hK
    refine And.intro ((isTransversal_contractMinor_iff A U K).mp hK.1) fun S hsub hS => ?_
    have hSU : LE.le S U := le_trans hsub (liftSubset_subset U K)
    have hKsub : LE.le (projSubset U S) K := by
      intro j hj
      have hxS : Membership.mem S (U.orderEmbOfFin rfl j) := mem_projSubset_iff.mp hj
      have hxL := hsub hxS
      cases Finset.mem_image.mp hxL with | intro j' hj' =>
      have heq : j' = j := (U.orderEmbOfFin rfl).injective hj'.2
      rw [<- heq]; exact hj'.1
    have hprojT : IsTransversal (contractMinor A U) (projSubset U S) := by
      rw [isTransversal_contractMinor_iff, liftSubset_projSubset hSU]; exact hS
    have heqK := hK.2 (projSubset U S) hKsub hprojT
    rw [<- liftSubset_projSubset hSU, heqK]
  . intro hL
    refine And.intro ((isTransversal_contractMinor_iff A U K).mpr hL.1) fun K' hsub hK' => ?_
    have hLsub : LE.le (liftSubset U K') (liftSubset U K) := Finset.image_subset_image hsub
    have hLeq := hL.2 (liftSubset U K') hLsub ((isTransversal_contractMinor_iff A U K').mp hK')
    rw [<- projSubset_liftSubset U K', <- projSubset_liftSubset U K, hLeq]

end JointSaturationGraph

/-! ## Section 2: Partite-Connected Sufficient Condition (Lemmas 4.1-4.2 and Theorem 4.3) -/

section SufficiencySection

/-- Lemma 4.1: if a strict convex combination `sum_k lam_k charVec (U k)` of vertices of `Q*(A)`
satisfies `<= (1/2) * (charVec T + charVec T')`, then every `U k` is contained in `T union T'`
and hits every edge `(p, q)` of `G_A(T, T')` in exactly one endpoint. -/
theorem lemma41_strict_combo {m n l : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {lam : Fin l -> Rat} {U : Fin l -> Finset (Fin n)}
    (hlam_pos : forall k : Fin l, 0 < lam k) (hlam_sum : Finset.sum Finset.univ lam = 1)
    (hU : forall k : Fin l, IsMinimalTransversal A (U k))
    (hle : forall j : Fin n,
      (Finset.sum Finset.univ fun k => HSMul.hSMul (lam k) (charVec (U k))) j <=
        (1 / 2 : Rat) * (charVec T j + charVec T' j)) :
    (forall k : Fin l, LE.le (U k) (Union.union T T')) /\
    (forall k : Fin l, forall p q : Fin n, JointSatAdj A T T' p q ->
      (Membership.mem (U k) p /\ Not (Membership.mem (U k) q)) \/
      (Not (Membership.mem (U k) p) /\ Membership.mem (U k) q)) := by
  have hsub : forall k : Fin l, LE.le (U k) (Union.union T T') := by
    intro k j hj
    by_contra hnot
    have hnotT : Not (Membership.mem T j) := fun h => hnot (Finset.mem_union_left T' h)
    have hnotT' : Not (Membership.mem T' j) := fun h => hnot (Finset.mem_union_right T h)
    have hrhs : (1 / 2 : Rat) * (charVec T j + charVec T' j) = 0 := by
      rw [charVec_of_notMem hnotT, charVec_of_notMem hnotT']; ring
    have hle_j := hle j
    rw [hrhs, Finset.sum_apply] at hle_j
    have hterm : lam k * charVec (U k) j <=
        Finset.sum Finset.univ fun h => (HSMul.hSMul (lam h) (charVec (U h))) j := by
      have hsingle : (HSMul.hSMul (lam k) (charVec (U k))) j <=
          Finset.sum Finset.univ fun h => (HSMul.hSMul (lam h) (charVec (U h))) j :=
        Finset.single_le_sum (f := fun h => (HSMul.hSMul (lam h) (charVec (U h))) j)
          (fun h _ => mul_nonneg (le_of_lt (hlam_pos h)) (charVec_nonneg (U h) j))
          (Finset.mem_univ k)
      exact hsingle
    rw [charVec_of_mem hj, mul_one] at hterm
    linarith [hlam_pos k]
  refine And.intro hsub fun k p q hadj => ?_
  have hrow : exists t : Fin m, Inter.inter (rowSupp A t) (Union.union T T') = {p, q} /\
      (Inter.inter (rowSupp A t) T).card = 1 /\ (Inter.inter (rowSupp A t) T').card = 1 := by
    rcases hadj with hdir | hdir
    . cases hdir.2.2 with | intro t ht =>
      have hUeq : Inter.inter (rowSupp A t) (Union.union T T') = {p, q} := by
        rw [Finset.inter_union_distrib_left, ht.1, ht.2]; ext x; simp
      exact Exists.intro t (And.intro hUeq (And.intro (by rw [ht.1]; simp) (by rw [ht.2]; simp)))
    . cases hdir.2.2 with | intro t ht =>
      have hUeq : Inter.inter (rowSupp A t) (Union.union T T') = {p, q} := by
        rw [Finset.inter_union_distrib_left, ht.1, ht.2]; ext x; simp [or_comm]
      exact Exists.intro t (And.intro hUeq (And.intro (by rw [ht.1]; simp) (by rw [ht.2]; simp)))
  cases hrow with | intro t ht_all =>
  have ht := ht_all.1
  have hpq : Ne p q := jointSatAdj_ne hadj
  have hsum_le :
      Finset.sum Finset.univ (fun h : Fin l => lam h * ((Inter.inter (rowSupp A t) (U h)).card : Rat)) <= 1 := by
    have hdot_le : Finset.sum (rowSupp A t)
        (fun j => (Finset.sum Finset.univ fun h => HSMul.hSMul (lam h) (charVec (U h))) j) <=
        Finset.sum (rowSupp A t) (fun j => (1 / 2 : Rat) * (charVec T j + charVec T' j)) :=
      Finset.sum_le_sum fun j _ => hle j
    have hlhs : Finset.sum (rowSupp A t)
        (fun j => (Finset.sum Finset.univ fun h => HSMul.hSMul (lam h) (charVec (U h))) j) =
        Finset.sum Finset.univ (fun h : Fin l => lam h * ((Inter.inter (rowSupp A t) (U h)).card : Rat)) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [<- Finset.mul_sum, <- dotProduct_charVec_left, dotProduct_charVec_charVec]
    have hrhs : Finset.sum (rowSupp A t) (fun j => (1 / 2 : Rat) * (charVec T j + charVec T' j)) = 1 := by
      rw [<- Finset.mul_sum, Finset.sum_add_distrib, <- dotProduct_charVec_left, <- dotProduct_charVec_left,
        dotProduct_charVec_charVec, dotProduct_charVec_charVec, ht_all.2.1, ht_all.2.2]
      norm_num
    linarith
  have hge1 : forall h : Fin l, (1 : Rat) <= ((Inter.inter (rowSupp A t) (U h)).card : Rat) := by
    intro h
    have hpos : 1 <= (Inter.inter (rowSupp A t) (U h)).card := Finset.Nonempty.card_pos ((hU h).1 t)
    exact_mod_cast hpos
  have hcard_k : (Inter.inter (rowSupp A t) (U k)).card = 1 := by
    have hdiff_nn : forall h : Fin l, 0 <= lam h * (((Inter.inter (rowSupp A t) (U h)).card : Rat) - 1) :=
      fun h => mul_nonneg (le_of_lt (hlam_pos h)) (by linarith [hge1 h])
    have hsum_diff : Finset.sum Finset.univ
        (fun h : Fin l => lam h * (((Inter.inter (rowSupp A t) (U h)).card : Rat) - 1)) <= 0 := by
      have hexp : Finset.sum Finset.univ
          (fun h : Fin l => lam h * (((Inter.inter (rowSupp A t) (U h)).card : Rat) - 1)) =
          Finset.sum Finset.univ (fun h : Fin l => lam h * ((Inter.inter (rowSupp A t) (U h)).card : Rat)) -
          Finset.sum Finset.univ lam := by
        rw [<- Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun h _ => by ring
      linarith
    have hk_le : lam k * (((Inter.inter (rowSupp A t) (U k)).card : Rat) - 1) <= 0 :=
      le_trans (Finset.single_le_sum (fun h _ => hdiff_nn h) (Finset.mem_univ k)) hsum_diff
    have hk_eq : ((Inter.inter (rowSupp A t) (U k)).card : Rat) = 1 := by
      nlinarith [hlam_pos k, hge1 k]
    exact_mod_cast hk_eq
  have hsub_pair : LE.le (Inter.inter (rowSupp A t) (U k)) {p, q} := by
    rw [<- ht]
    exact Finset.inter_subset_inter_left (hsub k)
  have hpC : Membership.mem (rowSupp A t) p :=
    (Finset.mem_inter.mp (by rw [ht]; exact Finset.mem_insert_self p {q})).1
  have hqC : Membership.mem (rowSupp A t) q :=
    (Finset.mem_inter.mp (by rw [ht]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
  cases Finset.card_eq_one.mp hcard_k with | intro x hx =>
  have hx_mem : Membership.mem ({p, q} : Finset (Fin n)) x :=
    hsub_pair (by rw [hx]; exact Finset.mem_singleton_self x)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with hxp | hxq
  . subst hxp
    refine Or.inl (And.intro ?_ ?_)
    . exact (Finset.mem_inter.mp (by rw [hx]; exact Finset.mem_singleton_self x)).2
    . intro hqUk
      have hmem : Membership.mem (Inter.inter (rowSupp A t) (U k)) q := Finset.mem_inter.mpr (And.intro hqC hqUk)
      rw [hx, Finset.mem_singleton] at hmem
      exact hpq hmem.symm
  . subst hxq
    refine Or.inr (And.intro ?_ ?_)
    . intro hpUk
      have hmem : Membership.mem (Inter.inter (rowSupp A t) (U k)) p := Finset.mem_inter.mpr (And.intro hpC hpUk)
      rw [hx, Finset.mem_singleton] at hmem
      exact hpq hmem
    . exact (Finset.mem_inter.mp (by rw [hx]; exact Finset.mem_singleton_self x)).2

/-- Lemma 4.2: if `G_A(T, T')` is partite-connected and a strict convex combination of vertices
of `Q*(A)` is dominated by `(1/2) * (charVec T + charVec T')`, then every summand equals `T` or `T'`. -/
theorem lemma42_partite_connected {m n l : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {lam : Fin l -> Rat} {U : Fin l -> Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    (hpart : IsPartiteConnected A T T')
    (hlam_pos : forall k : Fin l, 0 < lam k) (hlam_sum : Finset.sum Finset.univ lam = 1)
    (hU : forall k : Fin l, IsMinimalTransversal A (U k))
    (hle : forall j : Fin n,
      (Finset.sum Finset.univ fun k => HSMul.hSMul (lam k) (charVec (U k))) j <=
        (1 / 2 : Rat) * (charVec T j + charVec T' j)) :
    forall k : Fin l, U k = T \/ U k = T' := by
  have hcore : forall (A1 A2 : Finset (Fin n)),
      IsMinimalTransversal A A1 -> IsMinimalTransversal A A2 -> Ne A1 A2 ->
      (forall u v : Fin n, Membership.mem (A1 \ A2) u -> Membership.mem (A1 \ A2) v ->
        JointSatReach A A1 A2 u v) ->
      (forall j : Fin n,
        (Finset.sum Finset.univ fun k => HSMul.hSMul (lam k) (charVec (U k))) j <=
          (1 / 2 : Rat) * (charVec A1 j + charVec A2 j)) ->
      forall k : Fin l, U k = A1 \/ U k = A2 := by
    intro A1 A2 hA1 hA2 hne12 hcomp hle12
    have h41 := lemma41_strict_combo hlam_pos hlam_sum hU hle12
    let I : Finset (Fin l) := Finset.univ.filter fun k => Inter.inter (U k) (A1 \ A2) = EmptyCollection.emptyCollection
    let J : Finset (Fin l) :=
      Finset.univ.filter fun k => Ne (Inter.inter (U k) (A1 \ A2)) EmptyCollection.emptyCollection
    have hI_eq : forall k : Fin l, Membership.mem I k -> U k = A2 := by
      intro k hk
      have hemp : Inter.inter (U k) (A1 \ A2) = EmptyCollection.emptyCollection := (Finset.mem_filter.mp hk).2
      have hsubA2 : LE.le (U k) A2 := by
        intro x hx
        rcases Finset.mem_union.mp (h41.1 k hx) with hx1 | hx2
        . by_contra hx2
          have hmem : Membership.mem (Inter.inter (U k) (A1 \ A2)) x :=
            Finset.mem_inter.mpr (And.intro hx (Finset.mem_sdiff.mpr (And.intro hx1 hx2)))
          rw [hemp] at hmem
          exact Finset.notMem_empty x hmem
        . exact hx2
      exact isMinimalTransversal_eq_of_subset hA2 (hU k).1 hsubA2
    have hwalk_prop : forall (k : Fin l) (u v : Fin n) (L : List (Fin n)),
        JointSatWalk A A1 A2 u v L ->
        (Membership.mem (A1 \ A2) u -> Membership.mem (U k) u) /\
        (Membership.mem (A2 \ A1) u -> Not (Membership.mem (U k) u)) ->
        (Membership.mem (A1 \ A2) v -> Membership.mem (U k) v) /\
        (Membership.mem (A2 \ A1) v -> Not (Membership.mem (U k) v)) := by
      intro k u v L hW
      induction hW with
      | single _ => intro h; exact h
      | @step a b c rest huv _ ih =>
        intro ha
        apply ih
        have hedge := h41.2 k a b huv
        rcases huv with hdir | hdir
        . have haMem : Membership.mem (U k) a := ha.1 hdir.1
          have hbNot : Not (Membership.mem (U k) b) := by
            rcases hedge with h1 | h2
            . exact h1.2
            . exact absurd haMem h2.1
          exact And.intro
            (fun hb1 => absurd (Finset.mem_sdiff.mp hb1).1 (Finset.mem_sdiff.mp hdir.2.1).2)
            (fun _ => hbNot)
        . have haNot : Not (Membership.mem (U k) a) := ha.2 hdir.2.1
          have hbMem : Membership.mem (U k) b := by
            rcases hedge with h1 | h2
            . exact absurd h1.1 haNot
            . exact h2.2
          exact And.intro (fun _ => hbMem)
            (fun hb2 => absurd (Finset.mem_sdiff.mp hb2).1 (Finset.mem_sdiff.mp hdir.1).2)
    have hJ_sub : forall k : Fin l, Membership.mem J k -> LE.le (A1 \ A2) (U k) := by
      intro k hk
      have hneInt : (Inter.inter (U k) (A1 \ A2)).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hk).2
      cases hneInt with | intro p hp =>
      have hpU : Membership.mem (U k) p := (Finset.mem_inter.mp hp).1
      have hp12 : Membership.mem (A1 \ A2) p := (Finset.mem_inter.mp hp).2
      intro q hq
      cases hcomp p q hp12 hq with | intro L hL =>
      have hstart : (Membership.mem (A1 \ A2) p -> Membership.mem (U k) p) /\
          (Membership.mem (A2 \ A1) p -> Not (Membership.mem (U k) p)) :=
        And.intro (fun _ => hpU)
          (fun hp21 => absurd (Finset.mem_sdiff.mp hp12).1 (Finset.mem_sdiff.mp hp21).2)
      exact (hwalk_prop k p q L hL hstart).1 hq
    have hIJ_disj : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro k hkI hkJ
      exact (Finset.mem_filter.mp hkJ).2 (Finset.mem_filter.mp hkI).2
    have hIJ_union : Union.union I J = Finset.univ := by
      ext k
      simp only [I, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    have hsum_split : Finset.sum I lam + Finset.sum J lam = 1 := by
      rw [<- Finset.sum_union hIJ_disj, hIJ_union, hlam_sum]
    cases (remark33_symmDiff_card_ge_two hA1 hA2 hne12).1 with | intro q hq =>
    have hq1 : Membership.mem A1 q := (Finset.mem_sdiff.mp hq).1
    have hq2 : Not (Membership.mem A2 q) := (Finset.mem_sdiff.mp hq).2
    have hJ_le_half : Finset.sum J lam <= (1 / 2 : Rat) := by
      have hle_q := hle12 q
      rw [charVec_of_mem hq1, charVec_of_notMem hq2, Finset.sum_apply] at hle_q
      have hsplit_q : Finset.sum Finset.univ (fun k : Fin l => (HSMul.hSMul (lam k) (charVec (U k))) q) =
          Finset.sum I (fun k => lam k * charVec (U k) q) +
          Finset.sum J (fun k => lam k * charVec (U k) q) := by
        rw [<- hIJ_union, Finset.sum_union hIJ_disj]
        rfl
      have hI0 : Finset.sum I (fun k => lam k * charVec (U k) q) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hI_eq k hk, charVec_of_notMem hq2, mul_zero]
      have hJ1 : Finset.sum J (fun k => lam k * charVec (U k) q) = Finset.sum J lam := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [charVec_of_mem (hJ_sub k hk hq), mul_one]
      rw [hsplit_q, hI0, hJ1, zero_add] at hle_q
      linarith
    have hI_ge_half : (1 / 2 : Rat) <= Finset.sum I lam := by linarith
    have hJ_eq : forall k : Fin l, Membership.mem J k -> U k = A1 := by
      intro k hk
      have hsubA1 : LE.le (U k) A1 := by
        intro j hj
        by_contra hjNotA1
        have hle_j := hle12 j
        rw [charVec_of_notMem hjNotA1, zero_add, Finset.sum_apply] at hle_j
        have hsplit_j : Finset.sum Finset.univ (fun h : Fin l => (HSMul.hSMul (lam h) (charVec (U h))) j) =
            Finset.sum I (fun h => lam h * charVec A2 j) +
            Finset.sum J (fun h => lam h * charVec (U h) j) := by
          rw [<- hIJ_union, Finset.sum_union hIJ_disj]
          congr 1
          exact Finset.sum_congr rfl fun h hh => by rw [hI_eq h hh]; rfl
        rw [hsplit_j, <- Finset.sum_mul] at hle_j
        have hI_bound : (1 / 2 : Rat) * charVec A2 j <= Finset.sum I lam * charVec A2 j :=
          mul_le_mul_of_nonneg_right hI_ge_half (charVec_nonneg A2 j)
        have hJ_single : lam k * charVec (U k) j <= Finset.sum J (fun h => lam h * charVec (U h) j) :=
          Finset.single_le_sum (fun h _ => mul_nonneg (le_of_lt (hlam_pos h)) (charVec_nonneg (U h) j)) hk
        rw [charVec_of_mem hj, mul_one] at hJ_single
        linarith [hlam_pos k]
      exact isMinimalTransversal_eq_of_subset hA1 (hU k).1 hsubA1
    intro k
    by_cases hkI : Membership.mem I k
    . exact Or.inr (hI_eq k hkI)
    . have hkJ : Membership.mem J k := by
        have hmem : Membership.mem (Union.union I J) k := by rw [hIJ_union]; exact Finset.mem_univ k
        rcases Finset.mem_union.mp hmem with h1 | h2
        . exact absurd h1 hkI
        . exact h2
      exact Or.inl (hJ_eq k hkJ)
  rcases hpart with hL | hR
  . exact hcore T T' hT hT' hne hL hle
  . intro k
    have hle' : forall j : Fin n,
        (Finset.sum Finset.univ fun h => HSMul.hSMul (lam h) (charVec (U h))) j <=
          (1 / 2 : Rat) * (charVec T' j + charVec T j) := fun j => by
      have := hle j; linarith
    have hR' : forall u v : Fin n, Membership.mem (T' \ T) u -> Membership.mem (T' \ T) v ->
        JointSatReach A T' T u v := fun u v hu hv => jointSatReach_swap (hR u v hu hv)
    exact (hcore T' T hT' hT hne.symm hR' hle' k).symm

/-- Theorem 4.3: if the joint saturation graph `G_A(T, T')` of two distinct vertices of `Q*(A)`
is partite-connected, then `charVec T` and `charVec T'` are adjacent in `Q*(A)`. -/
theorem thm43_sufficient {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    (hpart : IsPartiteConnected A T T') :
    IsAdjacent (QStarPoly A) (charVec T) (charVec T') := by
  have hvT : IsVertex (QStarPoly A) (charVec T) :=
    (isVertex_QStarPoly_iff A (charVec T)).mpr (Exists.intro T (And.intro hT rfl))
  have hvT' : IsVertex (QStarPoly A) (charVec T') :=
    (isVertex_QStarPoly_iff A (charVec T')).mpr (Exists.intro T' (And.intro hT' rfl))
  have hne_vec : Ne (charVec T) (charVec T') := fun heq => hne (charVec_injective heq)
  rw [prop25_QStarPoly A hne_vec hvT hvT']
  intro l lam us hlam_pos hlam_sum hus hle
  have hU_exists : forall k : Fin l, exists S : Finset (Fin n), IsMinimalTransversal A S /\ us k = charVec S :=
    fun k => (isVertex_QStarPoly_iff A (us k)).mp (hus k)
  choose U hU_min hU_eq using hU_exists
  have hle' : forall j : Fin n,
      (Finset.sum Finset.univ fun k => HSMul.hSMul (lam k) (charVec (U k))) j <=
        (1 / 2 : Rat) * (charVec T j + charVec T' j) := by
    intro j
    have hfun : (fun k : Fin l => HSMul.hSMul (lam k) (charVec (U k))) =
        (fun k : Fin l => HSMul.hSMul (lam k) (us k)) := by
      funext k; rw [hU_eq k]
    rw [hfun]; exact hle j
  intro k
  rcases lemma42_partite_connected hT hT' hne hpart hlam_pos hlam_sum hU_min hle' k with h1 | h2
  . exact Or.inl (by rw [hU_eq k, h1])
  . exact Or.inr (by rw [hU_eq k, h2])

/-- Remark 3.2: contracting coordinates outside `U = T union T'` preserves minimal transversality,
the joint saturation graph (via the order-preserving embedding `Fin U.card -> U`), and vertex
adjacency in `Q*(A)`. -/
theorem remark32_contraction_preserves_adjacency_and_graph {m n : Nat} {A : BinMat m n}
    {T T' : Finset (Fin n)} (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T')
    (hne : Ne T T') :
    let U := Union.union T T'
    let A' := contractMinor A U
    let TK := projSubset U T
    let T'K := projSubset U T'
    IsMinimalTransversal A' TK /\ IsMinimalTransversal A' T'K /\
    (forall i j : Fin U.card,
      JointSatAdj A' TK T'K i j <->
        JointSatAdj A T T' (U.orderEmbOfFin rfl i) (U.orderEmbOfFin rfl j)) /\
    (IsAdjacent (QStarPoly A') (charVec TK) (charVec T'K) <->
      IsAdjacent (QStarPoly A) (charVec T) (charVec T')) := by
  intro U A' TK T'K
  have hTU : LE.le T U := Finset.subset_union_left
  have hT'U : LE.le T' U := Finset.subset_union_right
  have hliftT : liftSubset U TK = T := liftSubset_projSubset hTU
  have hliftT' : liftSubset U T'K = T' := liftSubset_projSubset hT'U
  have hTK_min : IsMinimalTransversal A' TK :=
    (isMinimalTransversal_contractMinor_iff A U TK).mpr (by rw [hliftT]; exact hT)
  have hT'K_min : IsMinimalTransversal A' T'K :=
    (isMinimalTransversal_contractMinor_iff A U T'K).mpr (by rw [hliftT']; exact hT')
  have hneK : Ne TK T'K := by
    intro heq
    have : liftSubset U TK = liftSubset U T'K := by rw [heq]
    rw [hliftT, hliftT'] at this
    exact hne this
  have hdir_iff : forall i j : Fin U.card,
      JointSatDir A' TK T'K i j <->
        JointSatDir A T T' (U.orderEmbOfFin rfl i) (U.orderEmbOfFin rfl j) := by
    intro i j
    rw [jointSatDir_iff_inter_union, jointSatDir_iff_inter_union]
    have hmem_sdiff1 : Membership.mem (TK \ T'K) i <->
        Membership.mem (T \ T') (U.orderEmbOfFin rfl i) := by
      simp only [Finset.mem_sdiff, TK, T'K, mem_projSubset_iff]
    have hmem_sdiff2 : Membership.mem (T'K \ TK) j <->
        Membership.mem (T' \ T) (U.orderEmbOfFin rfl j) := by
      simp only [Finset.mem_sdiff, TK, T'K, mem_projSubset_iff]
    have hUnionK : Union.union TK T'K = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, TK, T'K, mem_projSubset_iff]
      exact Finset.mem_union.mp (Finset.orderEmbOfFin_mem U rfl k)
    constructor
    . intro h
      cases h with | intro hi h1 => cases h1 with | intro hj h2 => cases h2 with | intro r hr =>
      refine And.intro (hmem_sdiff1.mp hi) (And.intro (hmem_sdiff2.mp hj)
        (Exists.intro ((contractRowIdx A U).orderEmbOfFin rfl r) ?_))
      rw [hUnionK, Finset.inter_univ, rowSupp_contractMinor] at hr
      have hlift_row := congrArg (liftSubset U) hr
      rw [liftSubset_projSubset Finset.inter_subset_right] at hlift_row
      rw [hlift_row]
      ext x
      simp only [liftSubset, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      . intro hx; cases hx with | intro k hk =>
        rcases hk.1 with rfl | rfl
        . exact Or.inl hk.2.symm
        . exact Or.inr hk.2.symm
      . intro hx
        rcases hx with rfl | rfl
        . exact Exists.intro i (And.intro (Or.inl rfl) rfl)
        . exact Exists.intro j (And.intro (Or.inr rfl) rfl)
    . intro h
      cases h with | intro hi h1 => cases h1 with | intro hj h2 => cases h2 with | intro s hs =>
      cases exists_canonMinProjRow_subset A U s with | intro t ht =>
      have ht_eq : Inter.inter (rowSupp A t) U = {U.orderEmbOfFin rfl i, U.orderEmbOfFin rfl j} := by
        have hsub : LE.le (Inter.inter (rowSupp A t) U) {U.orderEmbOfFin rfl i, U.orderEmbOfFin rfl j} := by
          rw [<- hs]; exact ht.1
        have hp_in : Membership.mem (Inter.inter (rowSupp A t) U) (U.orderEmbOfFin rfl i) := by
          cases hT.1 t with | intro x hx =>
          have hxU : Membership.mem (Inter.inter (rowSupp A t) U) x :=
            Finset.mem_inter.mpr (And.intro (Finset.mem_inter.mp hx).1 (hTU (Finset.mem_inter.mp hx).2))
          have hmem := hsub hxU
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          . exact hxU
          . exact absurd (Finset.mem_inter.mp hx).2 (Finset.mem_sdiff.mp hj).2
        have hq_in : Membership.mem (Inter.inter (rowSupp A t) U) (U.orderEmbOfFin rfl j) := by
          cases hT'.1 t with | intro x hx =>
          have hxU : Membership.mem (Inter.inter (rowSupp A t) U) x :=
            Finset.mem_inter.mpr (And.intro (Finset.mem_inter.mp hx).1 (hT'U (Finset.mem_inter.mp hx).2))
          have hmem := hsub hxU
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          . exact absurd (Finset.mem_inter.mp hx).2 (Finset.mem_sdiff.mp hi).2
          . exact hxU
        ext x
        constructor
        . intro hx; exact hsub hx
        . intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hp_in; exact hq_in
      have htmem : Membership.mem (contractRowIdx A U) t :=
        Finset.mem_filter.mpr (And.intro (Finset.mem_univ t) ht.2)
      have hrange : Membership.mem (Set.range ((contractRowIdx A U).orderEmbOfFin rfl)) t := by
        rw [Finset.range_orderEmbOfFin]; exact htmem
      cases hrange with | intro r hr =>
      refine And.intro (hmem_sdiff1.mpr hi) (And.intro (hmem_sdiff2.mpr hj) (Exists.intro r ?_))
      rw [hUnionK, Finset.inter_univ, rowSupp_contractMinor, hr, ht_eq]
      ext k
      simp only [mem_projSubset_iff, Finset.mem_insert, Finset.mem_singleton]
      exact or_congr (U.orderEmbOfFin rfl).injective.eq_iff (U.orderEmbOfFin rfl).injective.eq_iff
  have hadj_graph : forall i j : Fin U.card,
      JointSatAdj A' TK T'K i j <->
        JointSatAdj A T T' (U.orderEmbOfFin rfl i) (U.orderEmbOfFin rfl j) :=
    fun i j => or_congr (hdir_iff i j) (hdir_iff j i)
  refine And.intro hTK_min (And.intro hT'K_min (And.intro hadj_graph ?_))
  have hvT : IsVertex (QStarPoly A) (charVec T) :=
    (isVertex_QStarPoly_iff A _).mpr (Exists.intro T (And.intro hT rfl))
  have hvT' : IsVertex (QStarPoly A) (charVec T') :=
    (isVertex_QStarPoly_iff A _).mpr (Exists.intro T' (And.intro hT' rfl))
  have hvTK : IsVertex (QStarPoly A') (charVec TK) :=
    (isVertex_QStarPoly_iff A' _).mpr (Exists.intro TK (And.intro hTK_min rfl))
  have hvT'K : IsVertex (QStarPoly A') (charVec T'K) :=
    (isVertex_QStarPoly_iff A' _).mpr (Exists.intro T'K (And.intro hT'K_min rfl))
  rw [prop25_QStarPoly A' (fun h => hneK (charVec_injective h)) hvTK hvT'K,
      prop25_QStarPoly A (fun h => hne (charVec_injective h)) hvT hvT']
  constructor
  . intro hA' l lam us hlam_pos hlam_sum hus hle k
    choose S hS_min hS_eq using fun i => (isVertex_QStarPoly_iff A (us i)).mp (hus i)
    have hleS : forall j : Fin n,
        (Finset.sum Finset.univ fun i => HSMul.hSMul (lam i) (charVec (S i))) j <=
          (1 / 2 : Rat) * (charVec T j + charVec T' j) := by
      intro j
      have hfun : (fun i => HSMul.hSMul (lam i) (charVec (S i))) =
          (fun i => HSMul.hSMul (lam i) (us i)) := by funext i; rw [hS_eq i]
      rw [hfun]; exact hle j
    have hS_sub : forall i : Fin l, LE.le (S i) U :=
      (lemma41_strict_combo hlam_pos hlam_sum hS_min hleS).1
    have hSK_vert : forall i : Fin l, IsVertex (QStarPoly A') (charVec (projSubset U (S i))) := fun i =>
      (isVertex_QStarPoly_iff A' _).mpr (Exists.intro (projSubset U (S i))
        (And.intro ((isMinimalTransversal_contractMinor_iff A U _).mpr
          (by rw [liftSubset_projSubset (hS_sub i)]; exact hS_min i)) rfl))
    have hleK : forall j : Fin U.card,
        (Finset.sum Finset.univ fun i => HSMul.hSMul (lam i) (charVec (projSubset U (S i)))) j <=
          (1 / 2 : Rat) * (charVec TK j + charVec T'K j) := by
      intro j
      have hcoord : forall X : Finset (Fin n), charVec (projSubset U X) j = charVec X (U.orderEmbOfFin rfl j) := by
        intro X
        by_cases hx : Membership.mem X (U.orderEmbOfFin rfl j)
        . rw [charVec_of_mem (mem_projSubset_iff.mpr hx), charVec_of_mem hx]
        . rw [charVec_of_notMem (fun h => hx (mem_projSubset_iff.mp h)), charVec_of_notMem hx]
      have hlhs : (Finset.sum Finset.univ fun i => HSMul.hSMul (lam i) (charVec (projSubset U (S i)))) j =
          (Finset.sum Finset.univ fun i => HSMul.hSMul (lam i) (charVec (S i))) (U.orderEmbOfFin rfl j) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hcoord (S i)]
      rw [hlhs, hcoord T, hcoord T']
      exact hleS (U.orderEmbOfFin rfl j)
    rcases hA' l lam (fun i => charVec (projSubset U (S i))) hlam_pos hlam_sum hSK_vert hleK k with h1 | h2
    . have heq := congrArg (liftSubset U) (charVec_injective h1)
      rw [liftSubset_projSubset (hS_sub k), hliftT] at heq
      exact Or.inl (by rw [hS_eq k, heq])
    . have heq := congrArg (liftSubset U) (charVec_injective h2)
      rw [liftSubset_projSubset (hS_sub k), hliftT'] at heq
      exact Or.inr (by rw [hS_eq k, heq])
  . intro hA l lam us hlam_pos hlam_sum hus hle k
    choose K hK_min hK_eq using fun i => (isVertex_QStarPoly_iff A' (us i)).mp (hus i)
    have hL_vert : forall i : Fin l, IsVertex (QStarPoly A) (charVec (liftSubset U (K i))) := fun i =>
      (isVertex_QStarPoly_iff A _).mpr (Exists.intro (liftSubset U (K i))
        (And.intro ((isMinimalTransversal_contractMinor_iff A U _).mp (hK_min i)) rfl))
    have hleL : forall x : Fin n,
        (Finset.sum Finset.univ fun i => HSMul.hSMul (lam i) (charVec (liftSubset U (K i)))) x <=
          (1 / 2 : Rat) * (charVec T x + charVec T' x) := by
      intro x
      by_cases hxU : Membership.mem U x
      . have hrange : Membership.mem (Set.range (U.orderEmbOfFin rfl)) x := by
          rw [Finset.range_orderEmbOfFin]; exact hxU
        cases hrange with | intro j hj =>
        have hcoordK : forall M : Finset (Fin U.card), charVec (liftSubset U M) x = charVec M j := by
          intro M
          by_cases hM : Membership.mem M j
          . have hxImg : Membership.mem (liftSubset U M) x :=
              Finset.mem_image.mpr (Exists.intro j (And.intro hM hj))
            rw [charVec_of_mem hM, charVec_of_mem hxImg]
          . rw [charVec_of_notMem hM, charVec_of_notMem]
            intro himg
            cases Finset.mem_image.mp himg with | intro j' hj' =>
            have heq : j' = j := (U.orderEmbOfFin rfl).injective (hj'.2.trans hj.symm)
            rw [<- heq] at hM; exact hM hj'.1
        have hlhs : (Finset.sum Finset.univ fun i => HSMul.hSMul (lam i) (charVec (liftSubset U (K i)))) x =
            (Finset.sum Finset.univ fun i => HSMul.hSMul (lam i) (us i)) j := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [hcoordK (K i), <- hK_eq i]
        have hT_eq : charVec T x = charVec TK j := by
          rw [<- hliftT, hcoordK TK]
        have hT'_eq : charVec T' x = charVec T'K j := by
          rw [<- hliftT', hcoordK T'K]
        rw [hlhs, hT_eq, hT'_eq]
        exact hle j
      . have hzero : (Finset.sum Finset.univ fun i => HSMul.hSMul (lam i) (charVec (liftSubset U (K i)))) x = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot : Not (Membership.mem (liftSubset U (K i)) x) := fun h => hxU (liftSubset_subset U (K i) h)
          simp only [Pi.smul_apply, smul_eq_mul, charVec_of_notMem hnot, mul_zero]
        rw [hzero]
        exact mul_nonneg (by norm_num) (add_nonneg (charVec_nonneg T x) (charVec_nonneg T' x))
    rcases hA l lam (fun i => charVec (liftSubset U (K i))) hlam_pos hlam_sum hL_vert hleL k with h1 | h2
    . have heq := congrArg (projSubset U) (charVec_injective h1)
      rw [projSubset_liftSubset] at heq
      exact Or.inl (by rw [hK_eq k, heq])
    . have heq := congrArg (projSubset U) (charVec_injective h2)
      rw [projSubset_liftSubset] at heq
      exact Or.inr (by rw [hK_eq k, heq])

end SufficiencySection

/-! ## Section 3: Circular Arcs and Row-Circular Structural Lemmas (5.4-5.12) -/

section CircularArcsAndLemmas

/-- Directed clockwise distance from `a` to `x` modulo `n` in `{0, ..., n - 1}`. -/
def cycDist {n : Nat} (a x : Fin n) : Nat :=
  if a.val <= x.val then x.val - a.val else x.val + n - a.val

/-- Upper bound `cycDist a x < n`. -/
theorem cycDist_lt {n : Nat} (a x : Fin n) : cycDist a x < n := by
  unfold cycDist
  by_cases h : a.val <= x.val
  . rw [ite_eq_left h]; omega
  . rw [ite_eq_right h]; omega

/-- Zero cyclic distance at the basepoint. -/
theorem cycDist_self {n : Nat} (a : Fin n) : cycDist a a = 0 := by
  unfold cycDist; rw [ite_eq_left (le_refl a.val)]; omega

/-- Characterization of zero cyclic distance. -/
theorem cycDist_eq_zero_iff {n : Nat} (a x : Fin n) : cycDist a x = 0 <-> x = a := by
  unfold cycDist
  constructor
  . intro h
    by_cases hle : a.val <= x.val
    . rw [ite_eq_left hle] at h; exact Fin.ext (by omega)
    . rw [ite_eq_right hle] at h; omega
  . intro h; subst h; rw [ite_eq_left (le_refl _)]; omega

/-- Injectivity of `cycDist a` in its second argument. -/
theorem cycDist_inj {n : Nat} {a x y : Fin n} (h : cycDist a x = cycDist a y) : x = y := by
  unfold cycDist at h
  by_cases hx : a.val <= x.val <;> by_cases hy : a.val <= y.val
  . rw [ite_eq_left hx, ite_eq_left hy] at h; exact Fin.ext (by omega)
  . rw [ite_eq_left hx, ite_eq_right hy] at h; omega
  . rw [ite_eq_right hx, ite_eq_left hy] at h; omega
  . rw [ite_eq_right hx, ite_eq_right hy] at h; exact Fin.ext (by omega)

/-- Cyclic shift identity expressing `cycDist a x` via distances from any reference point `r`. -/
theorem cycDist_shift {n : Nat} (r a x : Fin n) :
    cycDist a x =
      if cycDist r a <= cycDist r x then cycDist r x - cycDist r a
      else cycDist r x + n - cycDist r a := by
  unfold cycDist
  by_cases hra : r.val <= a.val <;> by_cases hrx : r.val <= x.val <;> by_cases hax : a.val <= x.val
  . rw [ite_eq_left hra, ite_eq_left hrx, ite_eq_left hax, ite_eq_left (by omega)]; omega
  . rw [ite_eq_left hra, ite_eq_left hrx, ite_eq_right hax, ite_eq_right (by omega)]; omega
  . omega
  . rw [ite_eq_left hra, ite_eq_right hrx, ite_eq_right hax, ite_eq_left (by omega)]; omega
  . rw [ite_eq_right hra, ite_eq_left hrx, ite_eq_left hax, ite_eq_right (by omega)]; omega
  . omega
  . rw [ite_eq_right hra, ite_eq_right hrx, ite_eq_left hax, ite_eq_left (by omega)]; omega
  . rw [ite_eq_right hra, ite_eq_right hrx, ite_eq_right hax, ite_eq_right (by omega)]; omega

/-- Directed circular arc membership `x in [a, b]_n`. -/
def inArc {n : Nat} (a b x : Fin n) : Prop :=
  cycDist a x <= cycDist a b

/-- Decidability of `inArc`. -/
instance instDecidableInArc {n : Nat} (a b x : Fin n) : Decidable (inArc a b x) := by
  unfold inArc; infer_instance

/-- Explicit piecewise formula for `inArc` matching Section 5 of Aguilera-Katz-Tolomei (2017). -/
theorem inArc_iff_cases {n : Nat} (a b x : Fin n) :
    inArc a b x <->
      if a.val <= b.val then a.val <= x.val /\ x.val <= b.val
      else a.val <= x.val \/ x.val <= b.val := by
  have ha := a.isLt; have hb := b.isLt; have hx := x.isLt
  unfold inArc cycDist
  by_cases hab : a.val <= b.val <;> by_cases hax : a.val <= x.val
  . simp only [ite_eq_left hab, ite_eq_left hax]; constructor <;> intro h <;> omega
  . simp only [ite_eq_left hab, ite_eq_right hax]; constructor <;> intro h <;> omega
  . simp only [ite_eq_right hab, ite_eq_left hax]; constructor <;> intro h <;> omega
  . simp only [ite_eq_right hab, ite_eq_right hax]; constructor <;> intro h <;> omega

/-- Directed circular arc `[a, b]_n` as a `Finset (Fin n)`. -/
def circArc {n : Nat} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => inArc a b x

/-- Membership characterization for `circArc`. -/
theorem mem_circArc_iff {n : Nat} {a b x : Fin n} :
    Membership.mem (circArc a b) x <-> inArc a b x := by
  simp only [circArc, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Endpoints `a` and `b` always belong to `[a, b]_n`. -/
theorem inArc_self_left {n : Nat} (a b : Fin n) : inArc a b a := by
  unfold inArc; rw [cycDist_self]; exact Nat.zero_le _

/-- Right endpoint `b` always belongs to `[a, b]_n`. -/
theorem inArc_self_right {n : Nat} (a b : Fin n) : inArc a b b :=
  le_refl _

/-- Degenerate arc `[a, a]_n` contains only `a`. -/
theorem inArc_same_iff {n : Nat} (a x : Fin n) : inArc a a x <-> x = a := by
  unfold inArc; rw [cycDist_self, Nat.le_zero, cycDist_eq_zero_iff]

/-- Every element of `Fin n` lies in `[a, b]_n` or `[b, a]_n` whenever `a != b`. -/
theorem inArc_dichotomy {n : Nat} {a b : Fin n} (hab : Ne a b) (x : Fin n) :
    inArc a b x \/ inArc b a x := by
  unfold inArc
  have h1 := cycDist_shift a b x
  have h2 := cycDist_shift a b a
  rw [cycDist_self] at h2
  have hba_pos : 0 < cycDist a b :=
    Nat.pos_of_ne_zero fun h0 => hab ((cycDist_eq_zero_iff a b).mp h0).symm
  by_cases hle : cycDist a x <= cycDist a b
  . exact Or.inl hle
  . refine Or.inr ?_
    have hgt : cycDist a b < cycDist a x := Nat.lt_of_not_le hle
    rw [ite_eq_left (le_of_lt hgt)] at h1
    rw [ite_eq_right (by omega)] at h2
    have hlt := cycDist_lt a x
    omega

/-- Intersection of complementary arcs `[a, b]_n` and `[b, a]_n` is `{a, b}`. -/
theorem inArc_both_iff {n : Nat} (a b x : Fin n) :
    inArc a b x /\ inArc b a x <-> x = a \/ x = b := by
  constructor
  . intro h
    by_cases hxa : x = a
    . exact Or.inl hxa
    . by_cases hxb : x = b
      . exact Or.inr hxb
      . exfalso
        have h1 : cycDist a x <= cycDist a b := h.1
        have h2 : cycDist b x <= cycDist b a := h.2
        have hx_pos : 0 < cycDist a x := Nat.pos_of_ne_zero fun h0 => hxa ((cycDist_eq_zero_iff a x).mp h0)
        have hne_ab : Ne (cycDist a x) (cycDist a b) := fun heq => hxb (cycDist_inj heq)
        have hlt_ab : cycDist a x < cycDist a b := lt_of_le_of_ne h1 hne_ab
        have hs1 := cycDist_shift a b x
        have hs2 := cycDist_shift a b a
        rw [cycDist_self] at hs2
        have hba_pos : 0 < cycDist a b := by omega
        have hlt_b := cycDist_lt a b
        have hlt_x := cycDist_lt a x
        rw [ite_eq_right (by omega)] at hs1
        rw [ite_eq_right (by omega)] at hs2
        rw [hs1, hs2] at h2
        omega
  . intro h
    rcases h with rfl | rfl
    . exact And.intro (inArc_self_left _ _) (inArc_self_right _ _)
    . exact And.intro (inArc_self_right _ _) (inArc_self_left _ _)

/-- Linearization lemma: when `r` lies outside `[a, b]_n`, the map `cycDist r` converts `[a, b]_n`
into the linear `Nat` interval `[cycDist r a, cycDist r b]`. -/
theorem inArc_iff_cycDist_between {n : Nat} {a b r : Fin n} (hr : Not (inArc a b r)) :
    cycDist r a <= cycDist r b /\
    forall x : Fin n, inArc a b x <-> cycDist r a <= cycDist r x /\ cycDist r x <= cycDist r b := by
  have hra_ne : Ne r a := fun h => hr (by subst h; exact inArc_self_left _ _)
  have hra_pos : 0 < cycDist r a := Nat.pos_of_ne_zero fun h => hra_ne ((cycDist_eq_zero_iff r a).mp h).symm
  have hs_ar : cycDist a r = n - cycDist r a := by
    have hs := cycDist_shift r a r
    rw [cycDist_self, ite_eq_right (by omega)] at hs; omega
  have hab_lt : cycDist a b < n - cycDist r a := by
    unfold inArc at hr; rw [hs_ar] at hr; omega
  have hs_ab := cycDist_shift r a b
  have hle_ab : cycDist r a <= cycDist r b := by
    by_contra hgt
    rw [ite_eq_right hgt] at hs_ab
    have hlt := cycDist_lt r b
    omega
  rw [ite_eq_left hle_ab] at hs_ab
  refine And.intro hle_ab fun x => ?_
  unfold inArc
  have hs_ax := cycDist_shift r a x
  by_cases hax : cycDist r a <= cycDist r x
  . rw [hs_ax, ite_eq_left hax, hs_ab]; omega
  . rw [hs_ax, ite_eq_right hax, hs_ab]
    have hlt := cycDist_lt r b
    omega

/-- Any two points in a proper arc `[a, b]_n` ordered by `cycDist r` (`r not in [a, b]_n`) span a
subarc of `[a, b]_n`. -/
theorem circArc_subset_of_proper {n : Nat} {a b r x y : Fin n} (hr : Not (inArc a b r))
    (hx : inArc a b x) (hy : inArc a b y) (hxy : cycDist r x <= cycDist r y) :
    LE.le (circArc x y) (circArc a b) := by
  have hlin := inArc_iff_cycDist_between hr
  have hx_b := (hlin.2 x).mp hx
  have hy_b := (hlin.2 y).mp hy
  have hr_xy : Not (inArc x y r) := by
    unfold inArc
    have hx_pos : 0 < cycDist r x := by
      have hne : Ne r a := fun h => hr (by subst h; exact inArc_self_left _ _)
      have hpos : 0 < cycDist r a := Nat.pos_of_ne_zero fun h => hne ((cycDist_eq_zero_iff r a).mp h).symm
      omega
    have hs1 := cycDist_shift r x r
    have hs2 := cycDist_shift r x y
    rw [cycDist_self, ite_eq_right (by omega)] at hs1
    rw [ite_eq_left hxy] at hs2
    have hlt := cycDist_lt r y
    omega
  have hlin_xy := inArc_iff_cycDist_between hr_xy
  intro z hz
  rw [mem_circArc_iff] at hz; rw [mem_circArc_iff]
  have hz_b := (hlin_xy.2 z).mp hz
  exact (hlin.2 z).mpr (And.intro (by omega) (by omega))

/-- For any two elements of a proper arc, at least one of the two directed arcs between them lies
inside the proper arc. -/
theorem circArc_subset_or_subset {n : Nat} {a b r x y : Fin n} (hr : Not (inArc a b r))
    (hx : inArc a b x) (hy : inArc a b y) :
    LE.le (circArc x y) (circArc a b) \/ LE.le (circArc y x) (circArc a b) := by
  rcases le_total (cycDist r x) (cycDist r y) with h1 | h2
  . exact Or.inl (circArc_subset_of_proper hr hx hy h1)
  . exact Or.inr (circArc_subset_of_proper hr hy hx h2)

/-- Union of two overlapping circular arcs missing a common point `r` is a proper circular arc
missing `r`. -/
theorem circArc_union_of_inter {n : Nat} {a1 b1 a2 b2 r : Fin n}
    (hr1 : Not (inArc a1 b1 r)) (hr2 : Not (inArc a2 b2 r))
    (hinter : (Inter.inter (circArc a1 b1) (circArc a2 b2)).Nonempty) :
    exists a b : Fin n, Not (inArc a b r) /\
      Union.union (circArc a1 b1) (circArc a2 b2) = circArc a b := by
  have hl1 := inArc_iff_cycDist_between hr1
  have hl2 := inArc_iff_cycDist_between hr2
  cases hinter with | intro z hz =>
  have hz1 := (hl1.2 z).mp (mem_circArc_iff.mp (Finset.mem_inter.mp hz).1)
  have hz2 := (hl2.2 z).mp (mem_circArc_iff.mp (Finset.mem_inter.mp hz).2)
  let a : Fin n := if cycDist r a1 <= cycDist r a2 then a1 else a2
  let b : Fin n := if cycDist r b1 <= cycDist r b2 then b2 else b1
  have ha_eq : cycDist r a = min (cycDist r a1) (cycDist r a2) := by
    unfold a
    by_cases h : cycDist r a1 <= cycDist r a2
    . rw [ite_eq_left h, min_eq_left h]
    . rw [ite_eq_right h, min_eq_right (le_of_not_ge h)]
  have hb_eq : cycDist r b = max (cycDist r b1) (cycDist r b2) := by
    unfold b
    by_cases h : cycDist r b1 <= cycDist r b2
    . rw [ite_eq_left h, max_eq_right h]
    . rw [ite_eq_right h, max_eq_left (le_of_not_ge h)]
  have ha_pos : 0 < cycDist r a := by
    have h1 : 0 < cycDist r a1 := Nat.pos_of_ne_zero fun h =>
      hr1 (by have := ((cycDist_eq_zero_iff r a1).mp h).symm; subst this; exact inArc_self_left _ _)
    have h2 : 0 < cycDist r a2 := Nat.pos_of_ne_zero fun h =>
      hr2 (by have := ((cycDist_eq_zero_iff r a2).mp h).symm; subst this; exact inArc_self_left _ _)
    rw [ha_eq]; omega
  have hab_le : cycDist r a <= cycDist r b := by rw [ha_eq, hb_eq]; omega
  have hr_ab : Not (inArc a b r) := by
    unfold inArc
    have hs1 := cycDist_shift r a r
    have hs2 := cycDist_shift r a b
    rw [cycDist_self, ite_eq_right (by omega)] at hs1
    rw [ite_eq_left hab_le] at hs2
    have hlt := cycDist_lt r b
    omega
  have hl := inArc_iff_cycDist_between hr_ab
  refine Exists.intro a (Exists.intro b (And.intro hr_ab ?_))
  ext x
  simp only [Finset.mem_union, mem_circArc_iff, hl1.2, hl2.2, hl.2, ha_eq, hb_eq]
  omega

/-- A subset of `Fin n` is circular when it is empty or a directed circular arc `[a, b]_n`. -/
def IsCircularVec {n : Nat} (S : Finset (Fin n)) : Prop :=
  S = EmptyCollection.emptyCollection \/ exists a b : Fin n, S = circArc a b

/-- A binary matrix `A` is row circular when every row support is a circular arc (Section 5). -/
def IsRowCircular {m n : Nat} (A : BinMat m n) : Prop :=
  forall t : Fin m, IsCircularVec (rowSupp A t)

/-- Decidability of `IsCircularVec`. -/
instance instDecidableIsCircularVec {n : Nat} (S : Finset (Fin n)) : Decidable (IsCircularVec S) := by
  unfold IsCircularVec; infer_instance

/-- Decidability of `IsRowCircular`. -/
instance instDecidableIsRowCircular {m n : Nat} (A : BinMat m n) : Decidable (IsRowCircular A) := by
  unfold IsRowCircular; infer_instance

/-- Under Assumptions 2.3 and row circularity, every row support is a proper circular arc missing
some coordinate `r`. -/
theorem rowSupp_isProperArc {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) (t : Fin m) :
    exists a b r : Fin n, rowSupp A t = circArc a b /\ Not (inArc a b r) := by
  rcases hcirc t with hemp | harc
  . have hge2 := (hA.row_card_bounds t).1
    rw [hemp, Finset.card_empty] at hge2; omega
  . cases harc with | intro a ha => cases ha with | intro b hab =>
    have hlt : (rowSupp A t).card < n := by
      have := (hA.row_card_bounds t).2
      have := (assumptions23_three_le_n_and_two_le_m hA).1
      omega
    have hne_univ : Ne (rowSupp A t) Finset.univ := fun heq => by
      rw [heq, Finset.card_univ, Fintype.card_fin] at hlt; omega
    have hne_comp : (Finset.univ \ rowSupp A t).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hne_univ (Finset.eq_univ_iff_forall.mpr fun x => hemp (Finset.mem_univ x))
    cases hne_comp with | intro r hr =>
    have hr_not : Not (Membership.mem (rowSupp A t) r) := (Finset.mem_sdiff.mp hr).2
    rw [hab, mem_circArc_iff] at hr_not
    exact Exists.intro a (Exists.intro b (Exists.intro r (And.intro hab hr_not)))

/-- `IsNextIn S a b` expresses that `b` is the immediate clockwise successor of `a` in `S`. -/
def IsNextIn {n : Nat} (S : Finset (Fin n)) (a b : Fin n) : Prop :=
  Membership.mem S a /\ Membership.mem S b /\ Ne a b /\
    forall x : Fin n, Membership.mem S x -> inArc a b x -> x = a \/ x = b

/-- Right uniqueness of cyclic successor in `S`. -/
theorem isNextIn_unique_right {n : Nat} {S : Finset (Fin n)} {a b1 b2 : Fin n}
    (h1 : IsNextIn S a b1) (h2 : IsNextIn S a b2) : b1 = b2 := by
  rcases le_total (cycDist a b1) (cycDist a b2) with hle | hle
  . rcases h2.2.2.2 b1 h1.2.1 hle with heq | heq
    . exact absurd heq.symm h1.2.2.1
    . exact heq
  . rcases h1.2.2.2 b2 h2.2.1 hle with heq | heq
    . exact absurd heq.symm h2.2.2.1
    . exact heq.symm

/-- Left uniqueness of cyclic predecessor in `S`. -/
theorem isNextIn_unique_left {n : Nat} {S : Finset (Fin n)} {a1 a2 b : Fin n}
    (h1 : IsNextIn S a1 b) (h2 : IsNextIn S a2 b) : a1 = a2 := by
  have hp1 : 0 < cycDist b a1 := Nat.pos_of_ne_zero fun h => h1.2.2.1 ((cycDist_eq_zero_iff b a1).mp h)
  have hp2 : 0 < cycDist b a2 := Nat.pos_of_ne_zero fun h => h2.2.2.1 ((cycDist_eq_zero_iff b a2).mp h)
  have hlt1 := cycDist_lt b a1
  have hlt2 := cycDist_lt b a2
  rcases le_total (cycDist b a1) (cycDist b a2) with hle | hle
  . have hin : inArc a1 b a2 := by
      unfold inArc
      have hs1 := cycDist_shift b a1 a2
      have hs2 := cycDist_shift b a1 b
      rw [cycDist_self, ite_eq_right (by omega)] at hs2
      rw [ite_eq_left hle] at hs1
      omega
    rcases h1.2.2.2 a2 h2.1 hin with heq | heq
    . exact heq.symm
    . exact absurd heq h2.2.2.1
  . have hin : inArc a2 b a1 := by
      unfold inArc
      have hs1 := cycDist_shift b a2 a1
      have hs2 := cycDist_shift b a2 b
      rw [cycDist_self, ite_eq_right (by omega)] at hs2
      rw [ite_eq_left hle] at hs1
      omega
    rcases h2.2.2.2 a1 h1.1 hin with heq | heq
    . exact heq
    . exact absurd heq h1.2.2.1

/-- Existence of a clockwise cyclic successor in any subset of cardinality at least `2`. -/
theorem exists_isNextIn_right {n : Nat} {S : Finset (Fin n)} (hcard : 2 <= S.card) {a : Fin n}
    (ha : Membership.mem S a) : exists b : Fin n, IsNextIn S a b := by
  have hne : (S.erase a).Nonempty := by
    rw [<- Finset.card_pos, Finset.card_erase_of_mem ha]; omega
  cases Finset.exists_min_image (S.erase a) (cycDist a) hne with | intro b hb =>
  have hba : Ne b a := (Finset.mem_erase.mp hb.1).1
  have hbS : Membership.mem S b := (Finset.mem_erase.mp hb.1).2
  refine Exists.intro b (And.intro ha (And.intro hbS (And.intro hba.symm fun x hxS hxArc => ?_)))
  by_cases hxa : x = a
  . exact Or.inl hxa
  . have hle : cycDist a b <= cycDist a x := hb.2 x (Finset.mem_erase.mpr (And.intro hxa hxS))
    exact Or.inr (cycDist_inj (le_antisymm hxArc hle))

/-- Existence of a counter-clockwise cyclic predecessor in any subset of cardinality at least `2`. -/
theorem exists_isNextIn_left {n : Nat} {S : Finset (Fin n)} (hcard : 2 <= S.card) {b : Fin n}
    (hb : Membership.mem S b) : exists a : Fin n, IsNextIn S a b := by
  have hne : (S.erase b).Nonempty := by
    rw [<- Finset.card_pos, Finset.card_erase_of_mem hb]; omega
  cases Finset.exists_max_image (S.erase b) (cycDist b) hne with | intro a ha =>
  have hab : Ne a b := (Finset.mem_erase.mp ha.1).1
  have haS : Membership.mem S a := (Finset.mem_erase.mp ha.1).2
  have ha_pos : 0 < cycDist b a := Nat.pos_of_ne_zero fun h => hab ((cycDist_eq_zero_iff b a).mp h)
  refine Exists.intro a (And.intro haS (And.intro hb (And.intro hab fun x hxS hxArc => ?_)))
  by_cases hxb : x = b
  . exact Or.inr hxb
  . have hle : cycDist b x <= cycDist b a := ha.2 x (Finset.mem_erase.mpr (And.intro hxb hxS))
    have hx_pos : 0 < cycDist b x := Nat.pos_of_ne_zero fun h => hxb ((cycDist_eq_zero_iff b x).mp h)
    have hs1 := cycDist_shift b a x
    have hs2 := cycDist_shift b a b
    rw [cycDist_self, ite_eq_right (by omega)] at hs2
    unfold inArc at hxArc
    rw [hs1, hs2] at hxArc
    by_cases hax : cycDist b a <= cycDist b x
    . exact Or.inl (cycDist_inj (le_antisymm hle hax))
    . have hlt_a := cycDist_lt b a
      have hlt_x := cycDist_lt b x
      rw [ite_eq_right hax] at hxArc; omega

/-- When `S.card >= 3`, `IsNextIn S a b` and `IsNextIn S b a` are mutually exclusive. -/
theorem isNextIn_not_symm {n : Nat} {S : Finset (Fin n)} (hcard : 3 <= S.card) {a b : Fin n}
    (hab : IsNextIn S a b) : Not (IsNextIn S b a) := by
  intro hba
  have hne : ((S.erase a).erase b).Nonempty := by
    rw [<- Finset.card_pos]
    have hb_in : Membership.mem (S.erase a) b := Finset.mem_erase.mpr (And.intro hab.2.2.1.symm hab.2.1)
    rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem hab.1]; omega
  cases hne with | intro c hc =>
  have hcb : Ne c b := (Finset.mem_erase.mp hc).1
  have hca : Ne c a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcS : Membership.mem S c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  rcases inArc_dichotomy hab.2.2.1 c with h1 | h2
  . rcases hab.2.2.2 c hcS h1 with rfl | rfl; exact hca rfl; exact hcb rfl
  . rcases hba.2.2.2 c hcS h2 with rfl | rfl; exact hcb rfl; exact hca rfl

/-- If `IsNextIn S q p`, then `p` minimizes nonzero `cycDist q` on `S`. -/
theorem isNextIn_min_cycDist {n : Nat} {S : Finset (Fin n)} {q p : Fin n} (h : IsNextIn S q p)
    {x : Fin n} (hx : Membership.mem S x) (hxq : Ne x q) : cycDist q p <= cycDist q x := by
  by_contra hgt
  rcases h.2.2.2 x hx (Nat.le_of_lt (Nat.lt_of_not_le hgt)) with rfl | rfl
  . exact hxq rfl
  . omega

/-- If `IsNextIn S p q`, then `p` maximizes `cycDist q` on `S`. -/
theorem isNextIn_max_cycDist {n : Nat} {S : Finset (Fin n)} {p q : Fin n} (h : IsNextIn S p q)
    {x : Fin n} (hx : Membership.mem S x) : cycDist q x <= cycDist q p := by
  by_cases hxq : x = q
  . subst hxq; rw [cycDist_self]; exact Nat.zero_le _
  . by_contra hgt
    have hp_pos : 0 < cycDist q p := Nat.pos_of_ne_zero fun h0 => h.2.2.1 ((cycDist_eq_zero_iff q p).mp h0)
    have hlt := cycDist_lt q x
    have hin : inArc p q x := by
      unfold inArc
      have hs1 := cycDist_shift q p x
      have hs2 := cycDist_shift q p q
      rw [cycDist_self, ite_eq_right (by omega)] at hs2
      rw [ite_eq_left (by omega)] at hs1
      omega
    rcases h.2.2.2 x hx hin with rfl | rfl
    . omega
    . exact hxq rfl

/-- Consecutive arcs `[a, b]_n` and `[b, c]_n` in `S` with `a != c` intersect only at `{b}`. -/
theorem isNextIn_inter_circArc {n : Nat} {S : Finset (Fin n)} {a b c : Fin n}
    (hab : IsNextIn S a b) (hbc : IsNextIn S b c) (hac : Ne a c) :
    Inter.inter (circArc a b) (circArc b c) = {b} := by
  ext x
  simp only [Finset.mem_inter, mem_circArc_iff, Finset.mem_singleton]
  constructor
  . intro hx
    by_contra hxb
    have hc_not : Not (inArc a b c) := fun hin => by
      rcases hab.2.2.2 c hbc.2.1 hin with h1 | h2
      . exact hac h1.symm
      . exact hbc.2.2.1 h2.symm
    have hlin := inArc_iff_cycDist_between hc_not
    have ha_pos : 0 < cycDist c a := Nat.pos_of_ne_zero fun h => hac ((cycDist_eq_zero_iff c a).mp h)
    have hx_b := (hlin.2 x).mp hx.1
    have hx_lt_b : cycDist c x < cycDist c b :=
      lt_of_le_of_ne hx_b.2 fun heq => hxb (cycDist_inj heq)
    have hs1 := cycDist_shift c b x
    have hs2 := cycDist_shift c b c
    rw [cycDist_self, ite_eq_right (by omega)] at hs2
    have hxb2 : cycDist b x <= cycDist b c := hx.2
    have hlt_b := cycDist_lt c b
    have hlt_x := cycDist_lt c x
    rw [ite_eq_right (by omega)] at hs1
    rw [hs1, hs2] at hxb2
    omega
  . intro hx; subst hx; exact And.intro (inArc_self_right _ _) (inArc_self_left _ _)

/-- A proper circular arc containing `p in U` and another element `y in U` must contain either
the cyclic predecessor or cyclic successor of `p` in `U`. -/
theorem proper_arc_hits_neighbor {n : Nat} {U : Finset (Fin n)} {a b r p y pPrev pNext : Fin n}
    (hr : Not (inArc a b r)) (hp : inArc a b p) (hyU : Membership.mem U y) (hy : inArc a b y)
    (hyp : Ne y p) (hprev : IsNextIn U pPrev p) (hnext : IsNextIn U p pNext) :
    inArc a b pPrev \/ inArc a b pNext := by
  have hlin := inArc_iff_cycDist_between hr
  have hpb := (hlin.2 p).mp hp
  have hyb := (hlin.2 y).mp hy
  have hne_d : Ne (cycDist r y) (cycDist r p) := fun heq => hyp (cycDist_inj heq)
  rcases lt_or_gt_of_ne hne_d with hlt | hgt
  . refine Or.inl ?_
    have hpos_y : 0 < cycDist r y := Nat.pos_of_ne_zero fun h0 => by
      have hyr : y = r := (cycDist_eq_zero_iff r y).mp h0
      subst hyr; exact hr hy
    have hP_le : cycDist p y <= cycDist p pPrev := isNextIn_max_cycDist hprev hyU
    have hs_py := cycDist_shift r p y
    have hs_pP := cycDist_shift r p pPrev
    have hlt_p := cycDist_lt r p
    have hlt_P := cycDist_lt r pPrev
    rw [ite_eq_right (by omega)] at hs_py
    have hP_lt_p : cycDist r pPrev < cycDist r p := by
      by_contra hge
      rw [ite_eq_left (Nat.le_of_not_lt hge)] at hs_pP; omega
    rw [ite_eq_right (by omega)] at hs_pP
    have hP_ge_y : cycDist r y <= cycDist r pPrev := by omega
    exact (hlin.2 pPrev).mpr (And.intro (by omega) (by omega))
  . refine Or.inr ?_
    have hsub := circArc_subset_of_proper hr hp hy (le_of_lt hgt)
    have hsub_in : inArc p y pNext := by
      unfold inArc
      exact isNextIn_min_cycDist hnext hyU hyp
    exact mem_circArc_iff.mp (hsub (mem_circArc_iff.mpr hsub_in))

/-- Remark 5.4: in a row-circular matrix satisfying Assumptions 2.3, every joint saturation edge
connects cyclic neighbors in `U = T union T'`, in a unique direction. -/
theorem remark54_edge_isNextIn_union {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    {p q : Fin n} (hadj : JointSatAdj A T T' p q) :
    let U := Union.union T T'
    (IsNextIn U p q /\ Not (IsNextIn U q p)) \/ (IsNextIn U q p /\ Not (IsNextIn U p q)) := by
  intro U
  have hT_ge2 : 2 <= T.card := (remark24_transversal_bounds hA).1 T hT |>.1
  cases (remark33_symmDiff_card_ge_two hT hT' hne).2.1 with | intro w hw =>
  have hU_ge3 : 3 <= U.card := by
    have hsub : LE.le (insert w T) U := by
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      . exact Finset.mem_union_right T (Finset.mem_sdiff.mp hw).1
      . exact Finset.mem_union_left T' hx
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw).2] at hle
    omega
  have hrow : exists t : Fin m, Inter.inter (rowSupp A t) U = {p, q} := by
    rcases hadj with hdir | hdir
    . exact (jointSatDir_iff_inter_union.mp hdir).2.2
    . cases (jointSatDir_iff_inter_union.mp hdir).2.2 with | intro t ht =>
      exact Exists.intro t (by rw [ht]; exact Finset.pair_comm q p)
  cases hrow with | intro t ht =>
  cases rowSupp_isProperArc hA hcirc t with | intro a ha =>
  cases ha with | intro b hb => cases hb with | intro r hr =>
  have hpC : inArc a b p := by
    rw [<- mem_circArc_iff, <- hr.1]
    exact (Finset.mem_inter.mp (by rw [ht]; exact Finset.mem_insert_self p {q})).1
  have hqC : inArc a b q := by
    rw [<- mem_circArc_iff, <- hr.1]
    exact (Finset.mem_inter.mp (by rw [ht]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
  have hpU : Membership.mem U p :=
    (Finset.mem_inter.mp (by rw [ht]; exact Finset.mem_insert_self p {q})).2
  have hqU : Membership.mem U q :=
    (Finset.mem_inter.mp (by rw [ht]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
  have hpq : Ne p q := jointSatAdj_ne hadj
  rcases circArc_subset_or_subset hr.2 hpC hqC with h1 | h2
  . have hnext : IsNextIn U p q := by
      refine And.intro hpU (And.intro hqU (And.intro hpq fun x hxU hxArc => ?_))
      have hxC : Membership.mem (rowSupp A t) x := by rw [hr.1]; exact h1 (mem_circArc_iff.mpr hxArc)
      have hmem : Membership.mem (Inter.inter (rowSupp A t) U) x := Finset.mem_inter.mpr (And.intro hxC hxU)
      rw [ht, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
    exact Or.inl (And.intro hnext (isNextIn_not_symm hU_ge3 hnext))
  . have hnext : IsNextIn U q p := by
      refine And.intro hqU (And.intro hpU (And.intro hpq.symm fun x hxU hxArc => ?_))
      have hxC : Membership.mem (rowSupp A t) x := by rw [hr.1]; exact h2 (mem_circArc_iff.mpr hxArc)
      have hmem : Membership.mem (Inter.inter (rowSupp A t) U) x := Finset.mem_inter.mpr (And.intro hxC hxU)
      rw [ht, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.symm
    exact Or.inr (And.intro hnext (isNextIn_not_symm hU_ge3 hnext))

/-- Lemma 5.5: every row of a row-circular clutter meets a minimal transversal `T` in `1` or `2`
elements, and when it meets `T` in `2` elements they are cyclic neighbors `IsNextIn T a b` with
`circArc a b <= rowSupp A t`. -/
theorem lemma55_row_inter_card_le_two {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T : Finset (Fin n)} (hT : IsMinimalTransversal A T) (t : Fin m) :
    1 <= (Inter.inter (rowSupp A t) T).card /\
    (Inter.inter (rowSupp A t) T).card <= 2 /\
    ((Inter.inter (rowSupp A t) T).card = 2 ->
      exists a b : Fin n,
        Inter.inter (rowSupp A t) T = {a, b} /\ IsNextIn T a b /\ LE.le (circArc a b) (rowSupp A t)) := by
  have hge1 : 1 <= (Inter.inter (rowSupp A t) T).card := Finset.Nonempty.card_pos (hT.1 t)
  cases rowSupp_isProperArc hA hcirc t with | intro a0 ha0 =>
  cases ha0 with | intro b0 hb0 => cases hb0 with | intro r hr =>
  have hlin := inArc_iff_cycDist_between hr.2
  have hle2 : (Inter.inter (rowSupp A t) T).card <= 2 := by
    by_contra hgt
    have h3 : 3 <= (Inter.inter (rowSupp A t) T).card := by omega
    let S := Inter.inter (rowSupp A t) T
    have hS3 : 3 <= S.card := h3
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    cases Finset.exists_min_image S (cycDist r) hSne with | intro p1 hp1 =>
    cases Finset.exists_max_image S (cycDist r) hSne with | intro p3 hp3 =>
    have hne13 : Ne p1 p3 := by
      intro heq; subst heq
      have hsub1 : LE.le S {p1} := fun x hx => by
        rw [Finset.mem_singleton]
        exact cycDist_inj (le_antisymm (hp3.2 x hx) (hp1.2 x hx))
      have := Finset.card_le_card hsub1; simp at this; omega
    have hmid_ne : ((S.erase p1).erase p3).Nonempty := by
      rw [<- Finset.card_pos]
      have h3in : Membership.mem (S.erase p1) p3 := Finset.mem_erase.mpr (And.intro hne13.symm hp3.1)
      rw [Finset.card_erase_of_mem h3in, Finset.card_erase_of_mem hp1.1]; omega
    cases hmid_ne with | intro p2 hp2 =>
    have h23 : Ne p2 p3 := (Finset.mem_erase.mp hp2).1
    have h21 : Ne p2 p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp2).2).1
    have hp2S : Membership.mem S p2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp2).2).2
    have hd12 : cycDist r p1 < cycDist r p2 :=
      lt_of_le_of_ne (hp1.2 p2 hp2S) fun h => h21 (cycDist_inj h).symm
    have hd23 : cycDist r p2 < cycDist r p3 :=
      lt_of_le_of_ne (hp3.2 p2 hp2S) fun h => h23 (cycDist_inj h)
    cases minimalTransversal_unique_hit hT (Finset.mem_inter.mp hp2S).2 with | intro s hs =>
    cases rowSupp_isProperArc hA hcirc s with | intro as has =>
    cases has with | intro bs hbs => cases hbs with | intro rs hrs =>
    have hp1_not : Not (Membership.mem (rowSupp A s) p1) := fun hm => by
      have hmem : Membership.mem (Inter.inter (rowSupp A s) T) p1 :=
        Finset.mem_inter.mpr (And.intro hm (Finset.mem_inter.mp hp1.1).2)
      rw [hs, Finset.mem_singleton] at hmem; exact h21 hmem.symm
    have hp3_not : Not (Membership.mem (rowSupp A s) p3) := fun hm => by
      have hmem : Membership.mem (Inter.inter (rowSupp A s) T) p3 :=
        Finset.mem_inter.mpr (And.intro hm (Finset.mem_inter.mp hp3.1).2)
      rw [hs, Finset.mem_singleton] at hmem; exact h23 hmem.symm
    have hp2_in : Membership.mem (rowSupp A s) p2 :=
      (Finset.mem_inter.mp (by rw [hs]; exact Finset.mem_singleton_self p2)).1
    have hs_sub_t : LE.le (rowSupp A s) (rowSupp A t) := by
      have hp1_not_s : Not (inArc as bs p1) := by rwa [<- mem_circArc_iff, <- hrs.1]
      have hlin_s := inArc_iff_cycDist_between hp1_not_s
      have hp2_s := (hlin_s.2 p2).mp (mem_circArc_iff.mp (by rwa [<- hrs.1]))
      have hp3_not_s : Not (cycDist p1 as <= cycDist p1 p3 /\ cycDist p1 p3 <= cycDist p1 bs) := fun h =>
        hp3_not (by rw [hrs.1, mem_circArc_iff]; exact (hlin_s.2 p3).mpr h)
      have hdp1_2 : cycDist p1 p2 = cycDist r p2 - cycDist r p1 := by
        rw [cycDist_shift r p1 p2, ite_eq_left (le_of_lt hd12)]
      have hdp1_3 : cycDist p1 p3 = cycDist r p3 - cycDist r p1 := by
        rw [cycDist_shift r p1 p3, ite_eq_left (by omega)]
      have hbs_lt_p3 : cycDist p1 bs < cycDist p1 p3 := by omega
      intro x hx
      have hx_s := (hlin_s.2 x).mp (mem_circArc_iff.mp (by rwa [<- hrs.1]))
      have hx_pos : 0 < cycDist p1 x := by
        have has_pos : 0 < cycDist p1 as := Nat.pos_of_ne_zero fun h =>
          hp1_not_s (by have := ((cycDist_eq_zero_iff p1 as).mp h).symm; subst this; exact inArc_self_left _ _)
        omega
      have hx_lt_p3 : cycDist p1 x < cycDist p1 p3 := by omega
      have hsub13 := circArc_subset_of_proper hr.2
        (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hp1.1).1))
        (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hp3.1).1)) (by omega)
      rw [hr.1]; exact hsub13 (mem_circArc_iff.mpr (le_of_lt hx_lt_p3))
    have hst : s = t := hA.no_dom_rows s t hs_sub_t
    subst hst
    exact hp1_not (Finset.mem_inter.mp hp1.1).1
  refine And.intro hge1 (And.intro hle2 fun hcard2 => ?_)
  cases Finset.card_eq_two.mp hcard2 with | intro x hx => cases hx with | intro y hxy =>
  have hx_mem : Membership.mem (Inter.inter (rowSupp A t) T) x := by rw [hxy.2]; simp
  have hy_mem : Membership.mem (Inter.inter (rowSupp A t) T) y := by rw [hxy.2]; simp
  have hxC : inArc a0 b0 x := mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hx_mem).1)
  have hyC : inArc a0 b0 y := mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hy_mem).1)
  rcases circArc_subset_or_subset hr.2 hxC hyC with hsub | hsub
  . refine Exists.intro x (Exists.intro y (And.intro hxy.2 (And.intro ?_ (by rw [hr.1]; exact hsub))))
    refine And.intro (Finset.mem_inter.mp hx_mem).2 (And.intro (Finset.mem_inter.mp hy_mem).2 (And.intro hxy.1 ?_))
    intro z hzT hzArc
    have hzC : Membership.mem (rowSupp A t) z := by rw [hr.1]; exact hsub (mem_circArc_iff.mpr hzArc)
    have hz_in : Membership.mem (Inter.inter (rowSupp A t) T) z := Finset.mem_inter.mpr (And.intro hzC hzT)
    rw [hxy.2, Finset.mem_insert, Finset.mem_singleton] at hz_in
    exact hz_in
  . refine Exists.intro y (Exists.intro x (And.intro (by rw [hxy.2, Finset.pair_comm])
      (And.intro ?_ (by rw [hr.1]; exact hsub))))
    refine And.intro (Finset.mem_inter.mp hy_mem).2 (And.intro (Finset.mem_inter.mp hx_mem).2 (And.intro hxy.1.symm ?_))
    intro z hzT hzArc
    have hzC : Membership.mem (rowSupp A t) z := by rw [hr.1]; exact hsub (mem_circArc_iff.mpr hzArc)
    have hz_in : Membership.mem (Inter.inter (rowSupp A t) T) z := Finset.mem_inter.mpr (And.intro hzC hzT)
    rw [hxy.2, Finset.mem_insert, Finset.mem_singleton] at hz_in
    exact hz_in.symm

/-- Lemma 5.6: if `p in T \ T'` is an isolated node of `G_A(T, T')` and `rowSupp A t cap T = {p}`,
then `rowSupp A t` meets `T'` exclusively inside `T' \ T` in exactly two elements. -/
theorem lemma56_isolated_row_inter {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT' : IsMinimalTransversal A T') {p : Fin n} (hp : Membership.mem (T \ T') p)
    (hiso : IsIsolatedNode A T T' p) {t : Fin m} (ht : Inter.inter (rowSupp A t) T = {p}) :
    (Inter.inter (rowSupp A t) (T' \ T)).card = 2 /\
    Inter.inter (rowSupp A t) T' = Inter.inter (rowSupp A t) (T' \ T) := by
  have heq : Inter.inter (rowSupp A t) T' = Inter.inter (rowSupp A t) (T' \ T) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    . intro hx
      refine And.intro hx.1 (And.intro hx.2 fun hxT => ?_)
      have hmem : Membership.mem (Inter.inter (rowSupp A t) T) x := Finset.mem_inter.mpr (And.intro hx.1 hxT)
      rw [ht, Finset.mem_singleton] at hmem
      subst hmem
      exact (Finset.mem_sdiff.mp hp).2 hx.2
    . intro hx; exact And.intro hx.1 hx.2.1
  have hbounds := lemma55_row_inter_card_le_two hA hcirc hT' t
  have hne1 : Ne (Inter.inter (rowSupp A t) T').card 1 := by
    intro h1
    cases Finset.card_eq_one.mp h1 with | intro q hq =>
    have hq_mem : Membership.mem (Inter.inter (rowSupp A t) (T' \ T)) q := by
      rw [<- heq, hq]; exact Finset.mem_singleton_self q
    exact hiso.2 q (Or.inl (And.intro hp (And.intro (Finset.mem_inter.mp hq_mem).2
      (Exists.intro t (And.intro ht hq)))))
  refine And.intro ?_ heq
  rw [<- heq]; omega

/-- Lemma 5.7(a): two distinct neighbors of `q` in `G_A(T, T')` are cyclic neighbors in `T`. -/
theorem lemma57_a {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A) (hcirc : IsRowCircular A)
    {T T' : Finset (Fin n)} (hT' : IsMinimalTransversal A T') {p1 p2 q : Fin n}
    (h1 : JointSatDir A T T' p1 q) (h2 : JointSatDir A T T' p2 q) (hne : Ne p1 p2) :
    IsNextIn T p1 p2 \/ IsNextIn T p2 p1 := by
  cases h1.2.2 with | intro s hs => cases h2.2.2 with | intro r hr =>
  cases rowSupp_isProperArc hA hcirc s with | intro a1 ha1 =>
  cases ha1 with | intro b1 hb1 => cases hb1 with | intro r1 hr1 =>
  cases rowSupp_isProperArc hA hcirc r with | intro a2 ha2 =>
  cases ha2 with | intro b2 hb2 => cases hb2 with | intro r2 hr2 =>
  have hT'_ge2 : 2 <= T'.card := (remark24_transversal_bounds hA).1 T' hT' |>.1
  have hq2_ne : (T'.erase q).Nonempty := by
    rw [<- Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_sdiff.mp h1.2.1).1]; omega
  cases hq2_ne with | intro q2 hq2 =>
  have hq2_ne_q : Ne q2 q := (Finset.mem_erase.mp hq2).1
  have hq2_T' : Membership.mem T' q2 := (Finset.mem_erase.mp hq2).2
  have hnot1 : Not (inArc a1 b1 q2) := fun hm => by
    have hmem : Membership.mem (Inter.inter (rowSupp A s) T') q2 :=
      Finset.mem_inter.mpr (And.intro (by rw [hr1.1]; exact mem_circArc_iff.mpr hm) hq2_T')
    rw [hs.2, Finset.mem_singleton] at hmem; exact hq2_ne_q hmem
  have hnot2 : Not (inArc a2 b2 q2) := fun hm => by
    have hmem : Membership.mem (Inter.inter (rowSupp A r) T') q2 :=
      Finset.mem_inter.mpr (And.intro (by rw [hr2.1]; exact mem_circArc_iff.mpr hm) hq2_T')
    rw [hr.2, Finset.mem_singleton] at hmem; exact hq2_ne_q hmem
  have hq_inter : (Inter.inter (circArc a1 b1) (circArc a2 b2)).Nonempty := by
    refine Exists.intro q (Finset.mem_inter.mpr (And.intro ?_ ?_))
    . rw [<- hr1.1]; exact (Finset.mem_inter.mp (by rw [hs.2]; exact Finset.mem_singleton_self q)).1
    . rw [<- hr2.1]; exact (Finset.mem_inter.mp (by rw [hr.2]; exact Finset.mem_singleton_self q)).1
  cases circArc_union_of_inter hnot1 hnot2 hq_inter with | intro a ha =>
  cases ha with | intro b hab =>
  have hp1_in : inArc a b p1 := by
    rw [<- mem_circArc_iff, <- hab.2]
    exact Finset.mem_union_left _ (by
      rw [<- hr1.1]; exact (Finset.mem_inter.mp (by rw [hs.1]; exact Finset.mem_singleton_self p1)).1)
  have hp2_in : inArc a b p2 := by
    rw [<- mem_circArc_iff, <- hab.2]
    exact Finset.mem_union_right _ (by
      rw [<- hr2.1]; exact (Finset.mem_inter.mp (by rw [hr.1]; exact Finset.mem_singleton_self p2)).1)
  have hunion_T : forall x : Fin n, Membership.mem T x -> inArc a b x -> x = p1 \/ x = p2 := by
    intro x hxT hxArc
    have hxU : Membership.mem (Union.union (circArc a1 b1) (circArc a2 b2)) x := by
      rw [hab.2]; exact mem_circArc_iff.mpr hxArc
    rcases Finset.mem_union.mp hxU with hxs | hxr
    . rw [<- hr1.1] at hxs
      have hm : Membership.mem (Inter.inter (rowSupp A s) T) x := Finset.mem_inter.mpr (And.intro hxs hxT)
      rw [hs.1, Finset.mem_singleton] at hm; exact Or.inl hm
    . rw [<- hr2.1] at hxr
      have hm : Membership.mem (Inter.inter (rowSupp A r) T) x := Finset.mem_inter.mpr (And.intro hxr hxT)
      rw [hr.1, Finset.mem_singleton] at hm; exact Or.inr hm
  rcases circArc_subset_or_subset hab.1 hp1_in hp2_in with hsub | hsub
  . exact Or.inl (And.intro (Finset.mem_sdiff.mp h1.1).1 (And.intro (Finset.mem_sdiff.mp h2.1).1
      (And.intro hne fun x hxT hxArc => hunion_T x hxT (mem_circArc_iff.mp (hsub (mem_circArc_iff.mpr hxArc))))))
  . exact Or.inr (And.intro (Finset.mem_sdiff.mp h2.1).1 (And.intro (Finset.mem_sdiff.mp h1.1).1
      (And.intro hne.symm fun x hxT hxArc =>
        (hunion_T x hxT (mem_circArc_iff.mp (hsub (mem_circArc_iff.mpr hxArc)))).symm)))

/-- Lemma 5.7(b): when `T.card > 2` and `IsNextIn T p1 p2` share a common neighbor `q`, `q` lies
strictly inside `[p1, p2]_n`, which meets `T union T'` only in `{p1, q, p2}`. -/
theorem lemma57_b {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A) (hcirc : IsRowCircular A)
    {T T' : Finset (Fin n)} (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T')
    (hne : Ne T T') (hT3 : 2 < T.card) {p1 p2 q : Fin n}
    (h1 : JointSatDir A T T' p1 q) (h2 : JointSatDir A T T' p2 q) (hnext : IsNextIn T p1 p2) :
    inArc p1 p2 q /\
    Inter.inter (circArc p1 p2) (Union.union T T') = {p1, q, p2} /\
    IsNextIn (Union.union T T') p1 q /\ IsNextIn (Union.union T T') q p2 := by
  let U := Union.union T T'
  have hrem : ((T.erase p1).erase p2).Nonempty := by
    rw [<- Finset.card_pos]
    have hp2_in : Membership.mem (T.erase p1) p2 := Finset.mem_erase.mpr (And.intro hnext.2.2.1.symm hnext.2.1)
    rw [Finset.card_erase_of_mem hp2_in, Finset.card_erase_of_mem hnext.1]; omega
  cases hrem with | intro p3 hp3 =>
  have hp3_2 : Ne p3 p2 := (Finset.mem_erase.mp hp3).1
  have hp3_1 : Ne p3 p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3).2).1
  have hp3_T : Membership.mem T p3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3).2).2
  cases h1.2.2 with | intro s hs => cases h2.2.2 with | intro r hr =>
  cases rowSupp_isProperArc hA hcirc s with | intro a1 ha1 =>
  cases ha1 with | intro b1 hb1 => cases hb1 with | intro _ hr1 =>
  cases rowSupp_isProperArc hA hcirc r with | intro a2 ha2 =>
  cases ha2 with | intro b2 hb2 => cases hb2 with | intro _ hr2 =>
  have hnot1 : Not (inArc a1 b1 p3) := fun hm => by
    have hmem : Membership.mem (Inter.inter (rowSupp A s) T) p3 :=
      Finset.mem_inter.mpr (And.intro (by rw [hr1.1]; exact mem_circArc_iff.mpr hm) hp3_T)
    rw [hs.1, Finset.mem_singleton] at hmem; exact hp3_1 hmem
  have hnot2 : Not (inArc a2 b2 p3) := fun hm => by
    have hmem : Membership.mem (Inter.inter (rowSupp A r) T) p3 :=
      Finset.mem_inter.mpr (And.intro (by rw [hr2.1]; exact mem_circArc_iff.mpr hm) hp3_T)
    rw [hr.1, Finset.mem_singleton] at hmem; exact hp3_2 hmem
  have hq_inter : (Inter.inter (circArc a1 b1) (circArc a2 b2)).Nonempty := by
    refine Exists.intro q (Finset.mem_inter.mpr (And.intro ?_ ?_))
    . rw [<- hr1.1]; exact (Finset.mem_inter.mp (by rw [hs.2]; exact Finset.mem_singleton_self q)).1
    . rw [<- hr2.1]; exact (Finset.mem_inter.mp (by rw [hr.2]; exact Finset.mem_singleton_self q)).1
  cases circArc_union_of_inter hnot1 hnot2 hq_inter with | intro a ha =>
  cases ha with | intro b hab =>
  have hp1_in : inArc a b p1 := by
    rw [<- mem_circArc_iff, <- hab.2]
    exact Finset.mem_union_left _ (by
      rw [<- hr1.1]; exact (Finset.mem_inter.mp (by rw [hs.1]; exact Finset.mem_singleton_self p1)).1)
  have hp2_in : inArc a b p2 := by
    rw [<- mem_circArc_iff, <- hab.2]
    exact Finset.mem_union_right _ (by
      rw [<- hr2.1]; exact (Finset.mem_inter.mp (by rw [hr.1]; exact Finset.mem_singleton_self p2)).1)
  have hq_in : inArc a b q := by
    rw [<- mem_circArc_iff, <- hab.2]
    exact Finset.mem_union_left _ (by
      rw [<- hr1.1]; exact (Finset.mem_inter.mp (by rw [hs.2]; exact Finset.mem_singleton_self q)).1)
  have hp3_not_12 : Not (inArc p1 p2 p3) := fun hm => by
    rcases hnext.2.2.2 p3 hp3_T hm with h | h; exact hp3_1 h; exact hp3_2 h
  have hlin12 := inArc_iff_cycDist_between hp3_not_12
  have hsub12 : LE.le (circArc p1 p2) (circArc a b) :=
    circArc_subset_of_proper hab.1 hp1_in hp2_in hlin12.1
  have hlin_ab := inArc_iff_cycDist_between hab.1
  have h1_edge := remark54_edge_isNextIn_union hA hcirc hT hT' hne (Or.inl h1)
  have h2_edge := remark54_edge_isNextIn_union hA hcirc hT hT' hne (Or.inl h2)
  have hq_12 : inArc p1 p2 q := by
    have hq_b := (hlin_ab.2 q).mp hq_in
    have hp1_b := (hlin_ab.2 p1).mp hp1_in
    have hp2_b := (hlin_ab.2 p2).mp hp2_in
    have hqp1 : Ne q p1 := (jointSatAdj_ne (Or.inl h1)).symm
    have hqp2 : Ne q p2 := (jointSatAdj_ne (Or.inl h2)).symm
    have hd_q_ne1 : Ne (cycDist p3 q) (cycDist p3 p1) := fun h => hqp1 (cycDist_inj h)
    have hd_q_ne2 : Ne (cycDist p3 q) (cycDist p3 p2) := fun h => hqp2 (cycDist_inj h)
    have hd_q_lt : cycDist p3 p1 <= cycDist p3 q /\ cycDist p3 q <= cycDist p3 p2 := by
      constructor
      . by_contra hlt
        have h1' : cycDist p3 q < cycDist p3 p1 := Nat.lt_of_not_le hlt
        -- Then p1 is strictly between q and p2, contradicting h2_edge!
        have hp1_in_qp2 : inArc q p2 p1 := by
          have hsub := circArc_subset_of_proper hab.1 hq_in hp2_in (by omega)
          have hnot_p3 : Not (inArc q p2 p3) := fun hm => hab.1 (mem_circArc_iff.mp (hsub (mem_circArc_iff.mpr hm)))
          exact ((inArc_iff_cycDist_between hnot_p3).2 p1).mpr (And.intro (by omega) hlin12.1)
        have hp3_in_p2q : inArc p2 q p3 := by
          rcases inArc_dichotomy hqp2 p3 with h | h
          . exfalso
            exact hab.1 (mem_circArc_iff.mp
              ((circArc_subset_of_proper hab.1 hq_in hp2_in (by omega)) (mem_circArc_iff.mpr h)))
          . exact h
        rcases h2_edge with h2L | h2R
        . rcases h2L.1.2.2.2 p3 (Finset.mem_union_left T' hp3_T) hp3_in_p2q with h | h
          . exact hp3_2 h
          . exact (Finset.mem_sdiff.mp h2.2.1).2 (by rw [<- h]; exact hp3_T)
        . rcases h2R.1.2.2.2 p1 (Finset.mem_union_left T' hnext.1) hp1_in_qp2 with h | h
          . exact hqp1 h.symm
          . exact hnext.2.2.1 h
      . by_contra hgt
        have h2' : cycDist p3 p2 < cycDist p3 q := Nat.lt_of_not_le hgt
        have hp2_in_p1q : inArc p1 q p2 := by
          have hsub := circArc_subset_of_proper hab.1 hp1_in hq_in (by omega)
          have hnot_p3 : Not (inArc p1 q p3) := fun hm => hab.1 (mem_circArc_iff.mp (hsub (mem_circArc_iff.mpr hm)))
          exact ((inArc_iff_cycDist_between hnot_p3).2 p2).mpr (And.intro hlin12.1 (by omega))
        have hp3_in_qp1 : inArc q p1 p3 := by
          rcases inArc_dichotomy hqp1.symm p3 with h | h
          . exfalso
            exact hab.1 (mem_circArc_iff.mp
              ((circArc_subset_of_proper hab.1 hp1_in hq_in (by omega)) (mem_circArc_iff.mpr h)))
          . exact h
        rcases h1_edge with h1L | h1R
        . rcases h1L.1.2.2.2 p2 (Finset.mem_union_left T' hnext.2.1) hp2_in_p1q with h | h
          . exact hnext.2.2.1 h.symm
          . exact hqp2 h.symm
        . rcases h1R.1.2.2.2 p3 (Finset.mem_union_left T' hp3_T) hp3_in_qp1 with h | h
          . exact (Finset.mem_sdiff.mp h1.2.1).2 (by rw [<- h]; exact hp3_T)
          . exact hp3_1 h
    exact (hlin12.2 q).mpr hd_q_lt
  have hinter_eq : Inter.inter (circArc p1 p2) U = {p1, q, p2} := by
    ext x
    simp only [Finset.mem_inter, mem_circArc_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    . intro hx
      have hxab : Membership.mem (Union.union (circArc a1 b1) (circArc a2 b2)) x := by
        rw [hab.2]; exact hsub12 (mem_circArc_iff.mpr hx.1)
      rcases Finset.mem_union.mp hxab with hxs | hxr
      . rw [<- hr1.1] at hxs
        rcases Finset.mem_union.mp hx.2 with hxT | hxT'
        . have hm : Membership.mem (Inter.inter (rowSupp A s) T) x := Finset.mem_inter.mpr (And.intro hxs hxT)
          rw [hs.1, Finset.mem_singleton] at hm; exact Or.inl hm
        . have hm : Membership.mem (Inter.inter (rowSupp A s) T') x := Finset.mem_inter.mpr (And.intro hxs hxT')
          rw [hs.2, Finset.mem_singleton] at hm; exact Or.inr (Or.inl hm)
      . rw [<- hr2.1] at hxr
        rcases Finset.mem_union.mp hx.2 with hxT | hxT'
        . have hm : Membership.mem (Inter.inter (rowSupp A r) T) x := Finset.mem_inter.mpr (And.intro hxr hxT)
          rw [hr.1, Finset.mem_singleton] at hm; exact Or.inr (Or.inr hm)
        . have hm : Membership.mem (Inter.inter (rowSupp A r) T') x := Finset.mem_inter.mpr (And.intro hxr hxT')
          rw [hr.2, Finset.mem_singleton] at hm; exact Or.inr (Or.inl hm)
    . intro hx
      rcases hx with rfl | rfl | rfl
      . exact And.intro (inArc_self_left _ _) (Finset.mem_union_left T' hnext.1)
      . exact And.intro hq_12 (Finset.mem_union_right T (Finset.mem_sdiff.mp h1.2.1).1)
      . exact And.intro (inArc_self_right _ _) (Finset.mem_union_left T' hnext.2.1)
  have hq_b := (hlin12.2 q).mp hq_12
  have hnext1 : IsNextIn U p1 q := by
    refine And.intro (Finset.mem_union_left T' hnext.1)
      (And.intro (Finset.mem_union_right T (Finset.mem_sdiff.mp h1.2.1).1)
        (And.intro (jointSatAdj_ne (Or.inl h1)) fun x hxU hxArc => ?_))
    have hsub1 : LE.le (circArc p1 q) (circArc p1 p2) :=
      circArc_subset_of_proper hp3_not_12 (inArc_self_left _ _) hq_12 hq_b.1
    have hx_in : Membership.mem (Inter.inter (circArc p1 p2) U) x :=
      Finset.mem_inter.mpr (And.intro (hsub1 (mem_circArc_iff.mpr hxArc)) hxU)
    rw [hinter_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with rfl | rfl | hxp2
    . exact Or.inl rfl
    . exact Or.inr rfl
    . exfalso
      have hnot_p3 : Not (inArc p1 q p3) := fun hm => hp3_not_12 (mem_circArc_iff.mp (hsub1 (mem_circArc_iff.mpr hm)))
      rw [hxp2] at hxArc
      have hp2_le := ((inArc_iff_cycDist_between hnot_p3).2 p2).mp hxArc
      exact (jointSatAdj_ne (Or.inl h2)).symm (cycDist_inj (le_antisymm hq_b.2 hp2_le.2))
  have hnext2 : IsNextIn U q p2 := by
    refine And.intro (Finset.mem_union_right T (Finset.mem_sdiff.mp h1.2.1).1)
      (And.intro (Finset.mem_union_left T' hnext.2.1)
        (And.intro (jointSatAdj_ne (Or.inl h2)).symm fun x hxU hxArc => ?_))
    have hsub2 : LE.le (circArc q p2) (circArc p1 p2) :=
      circArc_subset_of_proper hp3_not_12 hq_12 (inArc_self_right _ _) hq_b.2
    have hx_in : Membership.mem (Inter.inter (circArc p1 p2) U) x :=
      Finset.mem_inter.mpr (And.intro (hsub2 (mem_circArc_iff.mpr hxArc)) hxU)
    rw [hinter_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with hxp1 | rfl | rfl
    . exfalso
      have hnot_p3 : Not (inArc q p2 p3) := fun hm => hp3_not_12 (mem_circArc_iff.mp (hsub2 (mem_circArc_iff.mpr hm)))
      rw [hxp1] at hxArc
      have hp1_ge := ((inArc_iff_cycDist_between hnot_p3).2 p1).mp hxArc
      exact (jointSatAdj_ne (Or.inl h1)) (cycDist_inj (le_antisymm hq_b.1 hp1_ge.1))
    . exact Or.inl rfl
    . exact Or.inr rfl
  exact And.intro hq_12 (And.intro hinter_eq (And.intro hnext1 hnext2))

/-- Lemma 5.7(c): every node of `G_A(T, T')` has degree at most `2` (immediate corollary of
Remark 5.4 and uniqueness of cyclic predecessor/successor in `T union T'`). -/
theorem lemma57_c_deg_le_two {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    (x : Fin n) : (Finset.univ.filter fun y => JointSatAdj A T T' x y).card <= 2 := by
  let U := Union.union T T'
  by_cases hxU : Membership.mem U x
  . have hT_ge2 : 2 <= T.card := (remark24_transversal_bounds hA).1 T hT |>.1
    have hU_ge2 : 2 <= U.card := le_trans hT_ge2 (Finset.card_le_card Finset.subset_union_left)
    cases exists_isNextIn_left hU_ge2 hxU with | intro xPrev hxPrev =>
    cases exists_isNextIn_right hU_ge2 hxU with | intro xNext hxNext =>
    have hsub : LE.le (Finset.univ.filter fun y => JointSatAdj A T T' x y) {xPrev, xNext} := by
      intro y hy
      have hadj : JointSatAdj A T T' x y := (Finset.mem_filter.mp hy).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases remark54_edge_isNextIn_union hA hcirc hT hT' hne hadj with hR | hL
      . exact Or.inr (isNextIn_unique_right hR.1 hxNext)
      . exact Or.inl (isNextIn_unique_left hL.1 hxPrev)
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  . have hemp : (Finset.univ.filter fun y => JointSatAdj A T T' x y) = EmptyCollection.emptyCollection := by
      rw [Finset.filter_eq_empty_iff]
      intro y _ hadj
      have hmem := jointSatAdj_mem_left hadj
      rcases Finset.mem_union.mp hmem with h1 | h2
      . exact hxU (Finset.mem_union_left T' (Finset.mem_sdiff.mp h1).1)
      . exact hxU (Finset.mem_union_right T (Finset.mem_sdiff.mp h2).1)
    rw [hemp, Finset.card_empty]; omega

/-- Clockwise contiguous chain predicate along `IsNextIn U`. -/
inductive IsForwardChain {n : Nat} (U : Finset (Fin n)) : Fin n -> Fin n -> List (Fin n) -> Prop where
  | single {u : Fin n} (hu : Membership.mem U u) : IsForwardChain U u u [u]
  | step {u v w : Fin n} {L : List (Fin n)} (huv : IsNextIn U u v)
      (hrest : IsForwardChain U v w L) : IsForwardChain U u w (u :: L)

/-- Every simple (`Nodup`) walk in `G_A(T, T')` moves monotonically either clockwise or
counter-clockwise along `IsNextIn (T union T')`. -/
theorem simple_walk_monotone_chain {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk A T T' u v L) (hnd : L.Nodup) :
    IsForwardChain (Union.union T T') u v L \/ IsForwardChain (Union.union T T') v u L.reverse := by
  let U := Union.union T T'
  have hsymm_sub : forall x, Membership.mem (symmDiffFin T T') x -> Membership.mem U x := fun x hx => by
    rcases Finset.mem_union.mp hx with h1 | h2
    . exact Finset.mem_union_left T' (Finset.mem_sdiff.mp h1).1
    . exact Finset.mem_union_right T (Finset.mem_sdiff.mp h2).1
  have hrev_step : forall {a b c : Fin n} {R : List (Fin n)},
      IsForwardChain U c b R -> IsNextIn U b a -> IsForwardChain U c a (R ++ [a]) := by
    intro a b c R hR hba
    induction hR with
    | single hu => exact IsForwardChain.step hba (IsForwardChain.single hba.2.1)
    | step hxy _ ih => exact IsForwardChain.step hxy (ih hba)
  induction hW with
  | single hu => exact Or.inl (IsForwardChain.single (hsymm_sub _ hu))
  | @step a b c rest huv hrest ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    cases hrest with
    | single hb =>
      rcases remark54_edge_isNextIn_union hA hcirc hT hT' hne huv with hF | hB
      . exact Or.inl (IsForwardChain.step hF.1 (IsForwardChain.single hF.1.2.1))
      . exact Or.inr (IsForwardChain.step hB.1 (IsForwardChain.single hB.1.2.1))
    | step hbd hrest' =>
      rename_i d rest'
      have hrest'_cons : exists tail : List (Fin n), rest' = d :: tail := by
        cases hrest' with
        | single _ => exact Exists.intro [] rfl
        | step _ _ => exact Exists.intro _ rfl
      cases hrest'_cons with | intro tail htail =>
      have hih := ih hnd_cons.2
      have hne_ad : Ne a d := fun heq => by
        subst heq; exact hnd_cons.1 (List.mem_cons_of_mem _ (jointSatWalk_endpoints_mem hrest').1)
      rcases remark54_edge_isNextIn_union hA hcirc hT hT' hne huv with hF | hB
      . rcases hih with hC | hCR
        . exact Or.inl (IsForwardChain.step hF.1 hC)
        . exfalso
          have hdb : IsNextIn U d b := by
            rcases remark54_edge_isNextIn_union hA hcirc hT hT' hne hbd with h1 | h2
            . exfalso
              have hrev_last : forall {x y z : Fin n} {M L0 : List (Fin n)},
                  L0 = M ++ [y, z] -> IsForwardChain U x z L0 -> IsNextIn U y z := by
                intro x y z M
                induction M generalizing x with
                | nil =>
                  intro L0 hL0 hM; subst hL0
                  cases hM with
                  | step hyz hrest0 =>
                    cases hrest0 with
                    | single _ => exact hyz
                    | step _ _ => contradiction
                | cons hd tl ihm =>
                  intro L0 hL0 hM
                  cases hM with
                  | single _ =>
                    have hlen := congrArg List.length hL0
                    simp at hlen
                  | step _ htl =>
                    simp only [List.cons_append, List.cons.injEq] at hL0
                    exact ihm hL0.2 htl
              rw [htail] at hCR
              have heq_rev : (b :: d :: tail).reverse = tail.reverse ++ [d, b] := by simp [List.append_assoc]
              exact h1.2 (hrev_last heq_rev hCR)
            . exact h2.1
          exact hne_ad (isNextIn_unique_left hF.1 hdb)
      . rcases hih with hC | hCR
        . exfalso
          rw [htail] at hC
          cases hC with
          | step hbd_next hC' =>
            cases hC' with
            | single _ => exact hne_ad (isNextIn_unique_right hB.1 hbd_next)
            | step _ _ => exact hne_ad (isNextIn_unique_right hB.1 hbd_next)
        . refine Or.inr ?_
          have heq_rev : (a :: b :: rest').reverse = (b :: rest').reverse ++ [a] := by simp
          rw [heq_rev]
          exact hrev_step hCR hB.1

/-- Endpoints of a forward chain belong to the chain list. -/
theorem forwardChain_endpoints_mem {n : Nat} {U : Finset (Fin n)} {a b : Fin n} {L : List (Fin n)}
    (hC : IsForwardChain U a b L) : Membership.mem L a /\ Membership.mem L b := by
  induction hC with
  | single _ => exact And.intro List.mem_cons_self List.mem_cons_self
  | step _ _ ih => exact And.intro List.mem_cons_self (List.mem_cons_of_mem _ ih.2)

/-- Strict cyclic-distance monotonicity along any `Nodup` forward chain avoiding `r in U`. -/
theorem forwardChain_cycDist_interval {n : Nat} {U : Finset (Fin n)} {r a b : Fin n}
    {M : List (Fin n)} (hrU : Membership.mem U r) (hM : IsForwardChain U a b M) (hMnd : M.Nodup)
    (hrNot : Not (Membership.mem M r)) :
    cycDist r a <= cycDist r b /\
    (forall z : Fin n, Membership.mem M z -> cycDist r a <= cycDist r z /\ cycDist r z <= cycDist r b) /\
    (forall x : Fin n, Membership.mem U x -> cycDist r a <= cycDist r x -> cycDist r x <= cycDist r b ->
      Membership.mem M x) := by
  induction hM with
  | single ha =>
    refine And.intro (le_refl _) (And.intro (fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact And.intro (le_refl _) (le_refl _))
      fun x _ h1 h2 => by
      have hxa : x = _ := cycDist_inj (le_antisymm h2 h1)
      rw [hxa]; exact List.mem_cons_self)
  | @step a1 a2 b0 rest h12 hrest ih =>
    have hnd_c := List.nodup_cons.mp hMnd
    have hrNot_rest : Not (Membership.mem rest r) := fun hm => hrNot (List.mem_cons_of_mem _ hm)
    have ha1_ne_r : Ne a1 r := fun heq => hrNot (by subst heq; exact List.mem_cons_self)
    have ha2_ne_r : Ne a2 r := fun heq => hrNot_rest (by subst heq; exact (forwardChain_endpoints_mem hrest).1)
    have ha1_pos : 0 < cycDist r a1 := Nat.pos_of_ne_zero fun h => ha1_ne_r ((cycDist_eq_zero_iff r a1).mp h)
    have ha2_pos : 0 < cycDist r a2 := Nat.pos_of_ne_zero fun h => ha2_ne_r ((cycDist_eq_zero_iff r a2).mp h)
    have hd12 : cycDist r a1 < cycDist r a2 := by
      by_contra hge
      have hlt : cycDist r a2 < cycDist r a1 :=
        lt_of_le_of_ne (Nat.le_of_not_lt hge) fun h => h12.2.2.1 (cycDist_inj h).symm
      have hr_in : inArc a1 a2 r := by
        unfold inArc
        have hs1 := cycDist_shift r a1 r
        have hs2 := cycDist_shift r a1 a2
        rw [cycDist_self, ite_eq_right (by omega)] at hs1
        rw [ite_eq_right (by omega)] at hs2; omega
      rcases h12.2.2.2 r hrU hr_in with h | h
      . exact ha1_ne_r h.symm
      . exact ha2_ne_r h.symm
    have hih := ih hnd_c.2 hrNot_rest
    refine And.intro (by omega) (And.intro (fun z hz => ?_) (fun x hxU hge1 hle2 => ?_))
    . simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      . exact And.intro (le_refl _) (by omega)
      . have hz_b := hih.2.1 z hz; exact And.intro (by omega) hz_b.2
    . by_cases hxa1 : x = a1
      . subst hxa1; exact List.mem_cons_self
      . by_cases hx_ge2 : cycDist r a2 <= cycDist r x
        . exact List.mem_cons_of_mem _ (hih.2.2 x hxU hx_ge2 hle2)
        . exfalso
          have hx_in : inArc a1 a2 x := by
            unfold inArc
            have hs1 := cycDist_shift r a1 x
            have hs2 := cycDist_shift r a1 a2
            rw [ite_eq_left hge1] at hs1
            rw [ite_eq_left (le_of_lt hd12)] at hs2
            omega
          rcases h12.2.2.2 x hxU hx_in with h | h
          . exact hxa1 h
          . subst h; omega

/-- Along a `Nodup` forward chain from `u` to `v` in `U`, the chain equals `circArc u v cap U`. -/
theorem forwardChain_covers_arc {n : Nat} {U : Finset (Fin n)} {u v : Fin n} {L : List (Fin n)}
    (hC : IsForwardChain U u v L) (hnd : L.Nodup) :
    (forall z : Fin n, Membership.mem L z -> inArc u v z) /\
    (forall x : Fin n, Membership.mem U x -> inArc u v x -> Membership.mem L x) := by
  cases hC with
  | single hu =>
    refine And.intro (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact inArc_self_left _ _)
      (fun x _ hxArc => by rw [inArc_same_iff] at hxArc; subst hxArc; exact List.mem_cons_self)
  | step huw hrest =>
    rename_i w rest
    have hnd_c := List.nodup_cons.mp hnd
    have hst := forwardChain_cycDist_interval huw.1 hrest hnd_c.2 hnd_c.1
    refine And.intro (fun z hz => ?_) (fun x hxU hxArc => ?_)
    . simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      . exact inArc_self_left _ _
      . exact (hst.2.1 z hz).2
    . by_cases hxu : x = u
      . subst hxu; exact List.mem_cons_self
      . exact List.mem_cons_of_mem _ (hst.2.2 x hxU (isNextIn_min_cycDist huw hxU hxu) hxArc)

/-- Lemma 5.7(e): any cycle in `G_A(T, T')` covers every element of `T union T'`, forces
`T cap T' = empty`, and implies `IsConnectedG A T T'` (handles `T.card = 2` without exception). -/
theorem lemma57_e_cycle_covers_union {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk A T T' u v L) (hnd : L.Nodup)
    (hlen : 3 <= L.length) (hclose : JointSatAdj A T T' v u) :
    (forall x : Fin n, Membership.mem (Union.union T T') x -> Membership.mem L x) /\
    Inter.inter T T' = EmptyCollection.emptyCollection /\
    IsConnectedG A T T' := by
  let U := Union.union T T'
  have hchain_cov : forall {a b : Fin n} {M : List (Fin n)},
      IsForwardChain U a b M -> M.Nodup -> 3 <= M.length -> JointSatAdj A T T' b a ->
      forall x : Fin n, Membership.mem U x -> Membership.mem M x := by
    intro a b M hM hMnd hMlen hba
    have hba_next : IsNextIn U b a := by
      rcases remark54_edge_isNextIn_union hA hcirc hT hT' hne hba with h1 | h2
      . exact h1.1
      . exfalso
        cases hM with
        | single _ => simp at hMlen
        | step haw hrest =>
          rename_i w rest
          cases hrest with
          | single _ => simp at hMlen
          | step _ hrest2 =>
            have hwb : Ne w b := fun heq => by
              subst heq
              exact (List.nodup_cons.mp (List.nodup_cons.mp hMnd).2).1 (forwardChain_endpoints_mem hrest2).2
            exact hwb (isNextIn_unique_right haw h2.1)
    intro x hxU
    rcases inArc_dichotomy hba_next.2.2.1.symm x with h1 | h2
    . exact (forwardChain_covers_arc hM hMnd).2 x hxU h1
    . rcases hba_next.2.2.2 x hxU h2 with rfl | rfl
      . exact (forwardChain_endpoints_mem hM).2
      . exact (forwardChain_endpoints_mem hM).1
  have hcov_U : forall x : Fin n, Membership.mem U x -> Membership.mem L x := by
    rcases simple_walk_monotone_chain hA hcirc hT hT' hne hW hnd with hF | hB
    . exact hchain_cov hF hnd hlen hclose
    . intro x hxU
      exact List.mem_reverse.mp (hchain_cov hB (List.nodup_reverse.mpr hnd)
        (by rw [List.length_reverse]; exact hlen) (jointSatAdj_symm hclose) x hxU)
  have hdisj : Inter.inter T T' = EmptyCollection.emptyCollection := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hxU : Membership.mem U x := Finset.mem_union_left T' (Finset.mem_inter.mp hx).1
    have hxS := jointSatWalk_mem_symmDiff hW x (hcov_U x hxU)
    rcases Finset.mem_union.mp hxS with h1 | h2
    . exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hx).2
    . exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hx).1
  refine And.intro hcov_U (And.intro hdisj
    (And.intro (Exists.intro u (jointSatWalk_mem_symmDiff hW u (jointSatWalk_endpoints_mem hW).1)) ?_))
  intro a b ha hb
  have haL := hcov_U a (by
    rcases Finset.mem_union.mp ha with h1 | h2
    . exact Finset.mem_union_left T' (Finset.mem_sdiff.mp h1).1
    . exact Finset.mem_union_right T (Finset.mem_sdiff.mp h2).1)
  have hbL := hcov_U b (by
    rcases Finset.mem_union.mp hb with h1 | h2
    . exact Finset.mem_union_left T' (Finset.mem_sdiff.mp h1).1
    . exact Finset.mem_union_right T (Finset.mem_sdiff.mp h2).1)
  cases jointSatWalk_drop_nodup hW hnd haL with | intro La hLa =>
  cases jointSatWalk_drop_nodup hW hnd hbL with | intro Lb hLb =>
  exact jointSatReach_trans (Exists.intro La hLa.1) (jointSatReach_symm (Exists.intro Lb hLb.1))

/-- Lemma 5.9: if cyclic neighbors `IsNextIn T p1 p2` lie in the same component of `G_A(T, T')`
without a common neighbor in `T' \ T`, then every element of `T` lies in that component and
`T cap T' = empty` (valid for all `T.card >= 2`). -/
theorem lemma59_same_component_no_common_neighbor {m n : Nat} {A : BinMat m n}
    (hA : Assumptions23 A) (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    {p1 p2 : Fin n} (hnext : IsNextIn T p1 p2) (hreach : JointSatReach A T T' p1 p2)
    (hno : forall q : Fin n, Not (JointSatAdj A T T' p1 q /\ JointSatAdj A T T' p2 q)) :
    (forall x : Fin n, Membership.mem T x -> JointSatReach A T T' p1 x) /\
    Inter.inter T T' = EmptyCollection.emptyCollection := by
  let U := Union.union T T'
  cases exists_simple_jointSatWalk hreach with | intro L hL =>
  have hcov_T : forall x : Fin n, Membership.mem T x -> Membership.mem L x := by
    rcases simple_walk_monotone_chain hA hcirc hT hT' hne hL.1 hL.2 with hF | hB
    . exfalso
      cases hL.1 with
      | single _ => exact hnext.2.2.1 rfl
      | step h1q hW1 =>
        rename_i q rest1
        have hq_not_T : Not (Membership.mem T q) := by
          rcases h1q with hd | hd
          . exact (Finset.mem_sdiff.mp hd.2.1).2
          . exact absurd hnext.1 (Finset.mem_sdiff.mp hd.2.1).2
        cases hW1 with
        | single _ => exact hq_not_T hnext.2.1
        | step hqw hW2 =>
          rename_i w rest2
          have hw_T : Membership.mem T w := by
            rcases hqw with hd | hd
            . exact absurd (Finset.mem_sdiff.mp hd.1).1 hq_not_T
            . exact (Finset.mem_sdiff.mp hd.1).1
          have hw_in_L : Membership.mem (p1 :: q :: rest2) w :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (jointSatWalk_endpoints_mem hW2).1)
          have hw_in_arc : inArc p1 p2 w := (forwardChain_covers_arc hF hL.2).1 w hw_in_L
          have hw_ne_p1 : Ne w p1 := fun h => by
            subst h; exact (List.nodup_cons.mp hL.2).1 (List.mem_cons_of_mem _ (jointSatWalk_endpoints_mem hW2).1)
          rcases hnext.2.2.2 w hw_T hw_in_arc with h | h
          . exact hw_ne_p1 h
          . subst h; exact hno q (And.intro h1q (jointSatAdj_symm hqw))
    . intro x hxT
      have hx_in_rev : inArc p2 p1 x := by
        rcases inArc_dichotomy hnext.2.2.1 x with h1 | h2
        . rcases hnext.2.2.2 x hxT h1 with rfl | rfl
          . exact inArc_self_right _ _
          . exact inArc_self_left _ _
        . exact h2
      exact List.mem_reverse.mp ((forwardChain_covers_arc hB (List.nodup_reverse.mpr hL.2)).2 x
        (Finset.mem_union_left T' hxT) hx_in_rev)
  refine And.intro (fun x hxT => ?_) ?_
  . cases jointSatWalk_drop_nodup hL.1 hL.2 (hcov_T x hxT) with | intro Lx hLx =>
    exact jointSatReach_trans hreach (jointSatReach_symm (Exists.intro Lx hLx.1))
  . rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hxS := jointSatWalk_mem_symmDiff hL.1 x (hcov_T x (Finset.mem_inter.mp hx).1)
    rcases Finset.mem_union.mp hxS with h1 | h2
    . exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hx).2
    . exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hx).1


end CircularArcsAndLemmas

end PNP.AguileraKT17JointSatSufficiencyCore
