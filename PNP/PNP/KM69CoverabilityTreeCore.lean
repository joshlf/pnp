/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KM69OmegaMarkingAndVASCore

/-!
# Karp–Miller Coverability Tree: Construction, Termination, and `ω`-Pump Soundness

This module constructs the concrete Karp–Miller coverability tree (`KMTree k`, `kmTree W v₀`)
from Richard M. Karp and Raymond E. Miller, *Parallel program schemata*, *Journal of Computer
and System Sciences* 3(2):147–195 (May 1969), `doi:10.1016/s0022-0000(69)80011-5`, and proves
its two core structural theorems:

1. **Unconditional Termination (`kmChild_wf`, `km69_coverability_tree_terminates`):**
   - Every branch of the Karp–Miller expansion terminates in finitely many steps: along any
     hypothetical infinite branch, the `ω`-set is monotonically nondecreasing and bounded in
     cardinality by `k`, so it stabilizes at some index `T`, after which Dickson's Lemma on
     `ℕ_ω^k` yields `T ≤ i < j` with `m_i ≤ m_j`; if `m_i ≠ m_j` then acceleration strictly
     increases the `ω`-count (contradicting stabilization), while if `m_i = m_j` then `m_j` is
     an exact duplicate ancestor and cannot expand further.
   - Well-founded recursion over `KMChild W` builds the finite complete coverability tree
     `kmTree W v₀ : KMTree k`, paired with an executable fueled builder `kmTreeFuel` that agrees
     exactly with `kmTree W v₀` whenever fuel suffices.
2. **Parametric Simulation & Soundness of `ω`-Markings (`StepSim`, `km69_omega_pump_realizability`):**
   - Formalizes `StepSim W m₁ m₂` (parametric realizability with arbitrary target thresholds on
     `ω`-coordinates and exact preservation of finite coordinates).
   - Proves `StepSim.promote_over` by lifting and iterating a canonical single-traversal loop
     `q` times via `Fires.lift_le`, composes across all ancestors in `anc` to establish
     `StepSim W m̃ (accelerate anc m̃)`, and deduces Karp–Miller Theorem 4.1's key realizability
     lemma `km69_omega_pump_realizability` for every node of `kmTree W v₀`.
3. **Completeness & Structural Tree Properties:**
   - Proves `kmTree_covers_reachable` (every reachable marking is dominated by some node of
     `kmTree W v₀`), `kmTree_omegaFree_mem_iff_reachable` (when no `ω` occurs, tree labels
     coincide exactly with `Reachable W v₀`), and `kmTree_hasDuplicate_or_omega_of_long_run`
     (foundation for deciding VAS termination).
-/

namespace PNP.KM69CoverabilityTreeCore

open PNP.KM69OmegaMarkingAndVASCore

/-! ## Section 1: Concrete Karp–Miller Tree Type and Basic Accessors -/

/-- A concrete finite rooted Karp–Miller coverability tree whose nodes carry `ω`-markings
`OmegaVec k` and whose outgoing edges are labeled by transition vectors `w : Fin k → ℤ`. -/
inductive KMTree (k : ℕ) : Type
  | node : OmegaVec k → List ((Fin k → ℤ) × KMTree k) → KMTree k

namespace KMTree

/-- The `ω`-marking at the root of a `KMTree`. -/
def rootLabel {k : ℕ} : KMTree k → OmegaVec k
  | node m _ => m

/-- The list of `(transition, child)` pairs at the root of a `KMTree`. -/
def children {k : ℕ} : KMTree k → List ((Fin k → ℤ) × KMTree k)
  | node _ cs => cs

/-- Preorder list of all `ω`-marking labels occurring in a `KMTree`. -/
def nodes {k : ℕ} : KMTree k → List (OmegaVec k)
  | node m cs => m :: nodesList cs
where
  -- Helper collecting labels across a list of `(transition, subtree)` edges.
  nodesList : List ((Fin k → ℤ) × KMTree k) → List (OmegaVec k)
    | [] => []
    | (_, t) :: rest => nodes t ++ nodesList rest

/-- Total number of nodes in a `KMTree`. -/
def size {k : ℕ} (t : KMTree k) : ℕ :=
  t.nodes.length

/-- Height (maximum root-to-leaf edge count) of a `KMTree`. -/
def height {k : ℕ} : KMTree k → ℕ
  | node _ cs => heightList cs
where
  -- Helper computing the maximum `1 + height` over a list of child edges.
  heightList : List ((Fin k → ℤ) × KMTree k) → ℕ
    | [] => 0
    | (_, t) :: rest => max (height t + 1) (heightList rest)

/-- Root label always belongs to `nodes`. -/
theorem rootLabel_mem_nodes {k : ℕ} (t : KMTree k) : t.rootLabel ∈ t.nodes := by
  cases t with
  | node m cs => simp [rootLabel, nodes]

/-- Membership in `nodesList` is equivalent to membership in some child's `nodes`. -/
theorem mem_nodesList_iff {k : ℕ} (cs : List ((Fin k → ℤ) × KMTree k)) (x : OmegaVec k) :
    x ∈ nodes.nodesList cs ↔ ∃ p ∈ cs, x ∈ p.2.nodes := by
  induction cs with
  | nil => simp [nodes.nodesList]
  | cons p rest ih =>
    rcases p with ⟨w, t⟩
    simp only [nodes.nodesList, List.mem_append, ih, List.mem_cons, exists_eq_or_imp]

/-- Membership in `(node m cs).nodes` holds iff `x = m` or `x` lies in some child subtree. -/
theorem mem_nodes_node_iff {k : ℕ} (m : OmegaVec k) (cs : List ((Fin k → ℤ) × KMTree k))
    (x : OmegaVec k) :
    x ∈ (node m cs).nodes ↔ x = m ∨ ∃ p ∈ cs, x ∈ p.2.nodes := by
  simp [nodes, mem_nodesList_iff]

/-- Every child subtree has strictly smaller height than the parent node. -/
theorem height_lt_of_mem_children {k : ℕ} {m : OmegaVec k}
    {cs : List ((Fin k → ℤ) × KMTree k)} {p : (Fin k → ℤ) × KMTree k}
    (hp : p ∈ cs) : p.2.height < (node m cs).height := by
  change p.2.height < height.heightList cs
  induction cs with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨w, t⟩
    simp only [height.heightList]
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih hrest) (Nat.le_max_right _ _)

/-- Predicate asserting that some node in `t` has `ω` in coordinate `i`. -/
def hasOmegaAt {k : ℕ} (t : KMTree k) (i : Fin k) : Bool :=
  t.nodes.any (fun m => (m i).isOmega)

/-- `hasOmegaAt t i = true` iff some node `m ∈ t.nodes` satisfies `m i = ω`. -/
theorem hasOmegaAt_eq_true_iff {k : ℕ} (t : KMTree k) (i : Fin k) :
    t.hasOmegaAt i = true ↔ ∃ m ∈ t.nodes, m i = NatOmega.omega := by
  simp [hasOmegaAt, List.any_eq_true]

/-- Predicate asserting that some node in `t` has `ω` in at least one coordinate. -/
def hasAnyOmega {k : ℕ} (t : KMTree k) : Bool :=
  t.nodes.any (fun m => (Finset.univ.filter (fun i : Fin k => m i = NatOmega.omega)).Nonempty)

/-- `hasAnyOmega t = true` iff some node `m ∈ t.nodes` and some coordinate `i` satisfy `m i = ω`. -/
theorem hasAnyOmega_eq_true_iff {k : ℕ} (t : KMTree k) :
    t.hasAnyOmega = true ↔ ∃ m ∈ t.nodes, ∃ i : Fin k, m i = NatOmega.omega := by
  simp [hasAnyOmega, List.any_eq_true, Finset.Nonempty]

/-- Predicate asserting that some node in `t` covers the finite marking `v`. -/
def coversVec {k : ℕ} (t : KMTree k) (v : Fin k → ℕ) : Bool :=
  t.nodes.any (fun m => decide (embed v ≤ m))

/-- `coversVec t v = true` iff some node `m ∈ t.nodes` satisfies `embed v ≤ m`. -/
theorem coversVec_eq_true_iff {k : ℕ} (t : KMTree k) (v : Fin k → ℕ) :
    t.coversVec v = true ↔ ∃ m ∈ t.nodes, embed v ≤ m := by
  simp [coversVec, List.any_eq_true]

/-- Boolean check for whether a `KMTree` contains a duplicate-ancestor cycle along any branch. -/
def hasCycleAux {k : ℕ} (anc : List (OmegaVec k)) : KMTree k → Bool
  | node m cs =>
    decide (m ∈ anc) || hasCycleList (m :: anc) cs
where
  -- Helper checking child subtrees for duplicate-ancestor cycles.
  hasCycleList (anc' : List (OmegaVec k)) : List ((Fin k → ℤ) × KMTree k) → Bool
    | [] => false
    | (_, t) :: rest => hasCycleAux anc' t || hasCycleList anc' rest

/-- Boolean check for whether `t` contains a duplicate-ancestor cycle starting from empty ancestors. -/
def hasCycle {k : ℕ} (t : KMTree k) : Bool :=
  hasCycleAux [] t

end KMTree

/-! ## Section 2: Unconditional Termination via Dickson's Lemma on `ℕ_ω^k` -/

/-- One-step Karp–Miller expansion relation between states `(m, anc)` and `(m', anc')`:
`m` is not a duplicate ancestor (`m ∉ anc`), `anc' = m :: anc`, and `m'` is obtained by firing
an enabled transition `w ∈ W` from `m` and accelerating against `m :: anc`. -/
def KMChild {k : ℕ} (W : List (Fin k → ℤ))
    (cur next : OmegaVec k × List (OmegaVec k)) : Prop :=
  cur.1 ∉ cur.2 ∧
  next.2 = cur.1 :: cur.2 ∧
  ∃ w ∈ W, OmegaEnabled cur.1 w ∧
    next.1 = accelerate (cur.1 :: cur.2) (omegaStep cur.1 w)

/-- Along any infinite sequence of `KMChild W` steps, every earlier marking appears in every
strictly later ancestor list. -/
private theorem mem_anc_of_lt_kmChild_seq {k : ℕ} {W : List (Fin k → ℤ)}
    (s : ℕ → OmegaVec k × List (OmegaVec k))
    (hstep : ∀ n, KMChild W (s n) (s (n + 1))) :
    ∀ {i j : ℕ}, i < j → (s i).1 ∈ (s j).2 := by
  intro i j hij
  induction hij with
  | refl =>
    have h := (hstep i).2.1
    rw [h]
    exact List.mem_cons_self
  | @step m _ ih =>
    have h := (hstep m).2.1
    rw [h]
    exact List.mem_cons_of_mem _ ih

/-- Along any infinite sequence of `KMChild W` steps, the `ω`-sets are monotonically nondecreasing. -/
private theorem omegaSet_mono_of_kmChild_seq {k : ℕ} {W : List (Fin k → ℤ)}
    (s : ℕ → OmegaVec k × List (OmegaVec k))
    (hstep : ∀ n, KMChild W (s n) (s (n + 1))) (n : ℕ) :
    omegaSet (s n).1 ⊆ omegaSet (s (n + 1)).1 := by
  rcases (hstep n).2.2 with ⟨w, _, _, hacc⟩
  rw [hacc]
  have h1 : omegaSet (s n).1 = omegaSet (omegaStep (s n).1 w) :=
    (omegaSet_omegaStep (s n).1 w).symm
  rw [h1]
  exact omegaSet_subset_accelerate _ _

/-- **No Infinite Karp–Miller Branch Theorem:**
There is no infinite sequence of `KMChild W` expansion steps. -/
theorem no_infinite_kmChild_branch {k : ℕ} (W : List (Fin k → ℤ)) :
    ¬ ∃ s : ℕ → OmegaVec k × List (OmegaVec k), ∀ n, KMChild W (s n) (s (n + 1)) := by
  rintro ⟨s, hstep⟩
  obtain ⟨T, i, j, hTi, hij, hle, hsame⟩ :=
    exists_le_same_omegaSet_of_mono_omegaSet (fun n => (s n).1)
      (omegaSet_mono_of_kmChild_seq s hstep)
  cases j with
  | zero => omega
  | succ j' =>
    have hTj' : T ≤ j' := by omega
    have hTj : T ≤ j' + 1 := by omega
    have hmem : (s i).1 ∈ (s (j' + 1)).2 := mem_anc_of_lt_kmChild_seq s hstep hij
    rcases hstep j' with ⟨_, hanc_eq, w, _, _, hm_eq⟩
    let mtilde : OmegaVec k := omegaStep (s j').1 w
    have hset_tilde : omegaSet mtilde = omegaSet (s T).1 := by
      dsimp only [mtilde]
      rw [omegaSet_omegaStep, hsame j' hTj']
    have hset_j : omegaSet (s (j' + 1)).1 = omegaSet (s T).1 := hsame (j' + 1) hTj
    have hcard_eq : omegaCount (accelerate ((s j').1 :: (s j').2) mtilde) = omegaCount mtilde := by
      unfold omegaCount
      rw [← hm_eq, hset_j, hset_tilde]
    have hacc_self : accelerate ((s j').1 :: (s j').2) mtilde = mtilde :=
      accelerate_eq_self_of_omegaCount_eq hcard_eq
    have hm_tilde : (s (j' + 1)).1 = mtilde := hm_eq.trans hacc_self
    have hle_tilde : (s i).1 ≤ mtilde := hm_tilde ▸ hle
    have hmem_anc : (s i).1 ∈ (s j').1 :: (s j').2 := hanc_eq ▸ hmem
    have hsame_it : omegaSet (s i).1 = omegaSet mtilde := by
      rw [hsame i hTi, hset_tilde]
    by_cases heq : (s i).1 = mtilde
    · have hdup : (s (j' + 1)).1 ∈ (s (j' + 1)).2 := by
        rw [hm_tilde, ← heq]
        exact hmem
      exact (hstep (j' + 1)).1 hdup
    · have hlt := omegaCount_lt_accelerate_of_strict_same_omegaSet hmem_anc hle_tilde heq hsame_it
      omega

/-- **Well-Foundedness of Karp–Miller Expansion (`kmChild_wf`):**
The inverse `KMChild W` relation is unconditionally well-founded on all `(m, anc)` states. -/
theorem kmChild_wf {k : ℕ} (W : List (Fin k → ℤ)) :
    WellFounded (fun next cur : OmegaVec k × List (OmegaVec k) => KMChild W cur next) := by
  refine WellFounded.intro fun x₀ => ?_
  by_contra hnot
  have hstep : ∀ st : {s : OmegaVec k × List (OmegaVec k) //
      ¬ Acc (fun next cur => KMChild W cur next) s},
      ∃ st' : {s : OmegaVec k × List (OmegaVec k) //
        ¬ Acc (fun next cur => KMChild W cur next) s},
        KMChild W st.1 st'.1 := by
    intro ⟨s, hs⟩
    by_contra hno
    push Not at hno
    apply hs
    refine Acc.intro s fun y hy => ?_
    by_contra hny
    exact hno ⟨y, hny⟩ hy
  choose nxt hnxt using hstep
  let seq : ℕ → {s : OmegaVec k × List (OmegaVec k) //
      ¬ Acc (fun next cur => KMChild W cur next) s} :=
    Nat.rec ⟨x₀, hnot⟩ (fun _ acc => nxt acc)
  exact no_infinite_kmChild_branch W ⟨fun n => (seq n).1, fun n => hnxt (seq n)⟩

/-! ## Section 3: Complete Coverability Tree Construction and Fueled Executable Mirror -/

/-- Helper mapping over a list of transitions with membership proof. -/
private def expandEdgesAux {k : ℕ} (W : List (Fin k → ℤ)) (m : OmegaVec k)
    (anc : List (OmegaVec k)) (hnot : m ∉ anc)
    (rec : ∀ next, KMChild W (m, anc) next → KMTree k) :
    (ws : List (Fin k → ℤ)) → (∀ w ∈ ws, w ∈ W) → List ((Fin k → ℤ) × KMTree k)
  | [], _ => []
  | w :: ws, hws =>
    let rest := expandEdgesAux W m anc hnot rec ws (fun u hu => hws u (List.mem_cons_of_mem w hu))
    if hen : OmegaEnabled m w then
      let m' := accelerate (m :: anc) (omegaStep m w)
      have hchild : KMChild W (m, anc) (m', m :: anc) :=
        ⟨hnot, rfl, w, hws w List.mem_cons_self, hen, rfl⟩
      (w, rec (m', m :: anc) hchild) :: rest
    else
      rest

/-- Internal recursive builder for the complete Karp–Miller coverability tree from state
`(m, anc)`, terminating unconditionally via `kmChild_wf W`. -/
noncomputable def kmTreeAux {k : ℕ} (W : List (Fin k → ℤ)) :
    OmegaVec k × List (OmegaVec k) → KMTree k :=
  WellFounded.fix (kmChild_wf W) fun state rec =>
    if hmem : state.1 ∈ state.2 then
      KMTree.node state.1 []
    else
      KMTree.node state.1 (expandEdgesAux W state.1 state.2 hmem rec W (fun _ hw => hw))

/-- The canonical finite Karp–Miller coverability tree of VAS `(W, v₀)`. -/
noncomputable def kmTree {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) : KMTree k :=
  kmTreeAux W (embed v₀, [])

/-- Helper lemma describing `expandEdgesAux` when `rec` does not depend on the `KMChild` proof. -/
private theorem expandEdgesAux_eq_filterMap {k : ℕ} (W : List (Fin k → ℤ)) (m : OmegaVec k)
    (anc : List (OmegaVec k)) (hnot : m ∉ anc) (f : OmegaVec k × List (OmegaVec k) → KMTree k)
    (ws : List (Fin k → ℤ)) (hws : ∀ w ∈ ws, w ∈ W) :
    expandEdgesAux W m anc hnot (fun next _ => f next) ws hws =
      ws.filterMap (fun w =>
        if OmegaEnabled m w then
          some (w, f (accelerate (m :: anc) (omegaStep m w), m :: anc))
        else none) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [expandEdgesAux, List.filterMap_cons]
    split_ifs with hen
    · simp [ih]
    · simp [ih]

/-- Exact unfolding equation for `kmTreeAux`: duplicate ancestors yield leaves, and non-duplicate
nodes expand every enabled transition `w ∈ W` via `accelerate (m :: anc) (omegaStep m w)`. -/
theorem kmTreeAux_eq {k : ℕ} (W : List (Fin k → ℤ)) (m : OmegaVec k) (anc : List (OmegaVec k)) :
    kmTreeAux W (m, anc) =
      if m ∈ anc then
        KMTree.node m []
      else
        KMTree.node m (W.filterMap (fun w =>
          if OmegaEnabled m w then
            some (w, kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc))
          else none)) := by
  conv_lhs => unfold kmTreeAux
  rw [WellFounded.fix_eq]
  split_ifs with hmem
  · rfl
  · congr 1
    exact expandEdgesAux_eq_filterMap W m anc hmem (kmTreeAux W) W (fun _ hw => hw)

/-- Root label of `kmTreeAux W (m, anc)` is always `m`. -/
@[simp] theorem kmTreeAux_rootLabel {k : ℕ} (W : List (Fin k → ℤ))
    (m : OmegaVec k) (anc : List (OmegaVec k)) :
    (kmTreeAux W (m, anc)).rootLabel = m := by
  rw [kmTreeAux_eq]
  split_ifs <;> rfl

/-- Root label of `kmTree W v₀` is `embed v₀`. -/
@[simp] theorem kmTree_rootLabel {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    (kmTree W v₀).rootLabel = embed v₀ :=
  kmTreeAux_rootLabel W (embed v₀) []

/-- `embed v₀` always belongs to `(kmTree W v₀).nodes`. -/
theorem embed_mem_kmTree_nodes {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    embed v₀ ∈ (kmTree W v₀).nodes := by
  simpa only [kmTree_rootLabel] using KMTree.rootLabel_mem_nodes (kmTree W v₀)

/-- Helper mapping `W` with fuel to build child edges computably. -/
def kmEdgesFuel {k : ℕ} (rec : OmegaVec k → List (OmegaVec k) → Option (KMTree k))
    (m : OmegaVec k) (anc : List (OmegaVec k)) :
    List (Fin k → ℤ) → Option (List ((Fin k → ℤ) × KMTree k))
  | [] => some []
  | w :: ws =>
    if OmegaEnabled m w then
      match rec (accelerate (m :: anc) (omegaStep m w)) (m :: anc),
          kmEdgesFuel rec m anc ws with
      | some t, some rest => some ((w, t) :: rest)
      | _, _ => none
    else
      kmEdgesFuel rec m anc ws

/-- Purely computable fueled Karp–Miller tree builder returning `some t` iff fuel suffices
to expand every branch to completion. -/
def kmTreeFuel {k : ℕ} :
    ℕ → List (Fin k → ℤ) → OmegaVec k → List (OmegaVec k) → Option (KMTree k)
  | 0, _, _, _ => none
  | fuel + 1, W, m, anc =>
    if m ∈ anc then
      some (KMTree.node m [])
    else
      (kmEdgesFuel (kmTreeFuel fuel W) m anc W).map (KMTree.node m)

/-- Soundness of `kmEdgesFuel`: if every recursive call matches `kmTreeAux`, then `kmEdgesFuel`
returning `some edges` matches the exact `filterMap` expansion. -/
private theorem kmEdgesFuel_eq_some {k : ℕ} (W : List (Fin k → ℤ))
    (rec : OmegaVec k → List (OmegaVec k) → Option (KMTree k))
    (hrec : ∀ m' anc' t, rec m' anc' = some t → t = kmTreeAux W (m', anc'))
    (m : OmegaVec k) (anc : List (OmegaVec k))
    (ws : List (Fin k → ℤ)) (edges : List ((Fin k → ℤ) × KMTree k))
    (h : kmEdgesFuel rec m anc ws = some edges) :
    edges = ws.filterMap (fun w =>
      if OmegaEnabled m w then
        some (w, kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc))
      else none) := by
  induction ws generalizing edges with
  | nil =>
    simp only [kmEdgesFuel, Option.some.injEq] at h
    rw [← h]; rfl
  | cons w ws ih =>
    simp only [kmEdgesFuel] at h
    split_ifs at h with hen
    · cases h1 : rec (accelerate (m :: anc) (omegaStep m w)) (m :: anc) with
      | none => simp [h1] at h
      | some t =>
        cases h2 : kmEdgesFuel rec m anc ws with
        | none => simp [h1, h2] at h
        | some rest =>
          simp only [h1, h2, Option.some.injEq] at h
          rw [← h, List.filterMap_cons, hrec _ _ _ h1, ih rest h2]
          simp only [hen, ↓reduceIte]
    · rw [List.filterMap_cons]
      simp only [hen, ↓reduceIte]
      exact ih edges h

/-- **Exact Agreement of Fueled Builder with `kmTreeAux`:**
Whenever `kmTreeFuel fuel W m anc = some t`, we have `t = kmTreeAux W (m, anc)`. -/
theorem kmTreeFuel_eq_some_imp_eq {k : ℕ} (fuel : ℕ) (W : List (Fin k → ℤ))
    (m : OmegaVec k) (anc : List (OmegaVec k)) (t : KMTree k)
    (h : kmTreeFuel fuel W m anc = some t) :
    t = kmTreeAux W (m, anc) := by
  induction fuel generalizing m anc t with
  | zero => cases h
  | succ fuel ih =>
    simp only [kmTreeFuel] at h
    rw [kmTreeAux_eq]
    split_ifs at h with hmem
    · simp only [Option.some.injEq] at h
      simp [hmem, ← h]
    · simp only [hmem, ↓reduceIte]
      cases he : kmEdgesFuel (kmTreeFuel fuel W) m anc W with
      | none => simp [he] at h
      | some edges =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        rw [← h, kmEdgesFuel_eq_some W (kmTreeFuel fuel W) (fun m' anc' t' => ih m' anc' t')
          m anc W edges he]

/-- Helper proving `kmEdgesFuel` succeeds whenever fuel strictly exceeds every child's height. -/
private theorem kmEdgesFuel_complete {k : ℕ} (W : List (Fin k → ℤ))
    (fuel : ℕ) (m : OmegaVec k) (anc : List (OmegaVec k))
    (hrec : ∀ w ∈ W, OmegaEnabled m w →
      kmTreeFuel fuel W (accelerate (m :: anc) (omegaStep m w)) (m :: anc) =
        some (kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc)))
    (ws : List (Fin k → ℤ)) (hws : ∀ w ∈ ws, w ∈ W) :
    kmEdgesFuel (kmTreeFuel fuel W) m anc ws =
      some (ws.filterMap (fun w =>
        if OmegaEnabled m w then
          some (w, kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc))
        else none)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [kmEdgesFuel, List.filterMap_cons]
    split_ifs with hen
    · rw [hrec w (hws w List.mem_cons_self) hen,
        ih (fun u hu => hws u (List.mem_cons_of_mem w hu))]
    · exact ih (fun u hu => hws u (List.mem_cons_of_mem w hu))

/-- Fuel strictly exceeding `(kmTreeAux W (m, anc)).height` always computes `kmTreeAux W (m, anc)`
exactly. -/
theorem kmTreeFuel_of_height_lt {k : ℕ} (W : List (Fin k → ℤ))
    (m : OmegaVec k) (anc : List (OmegaVec k)) :
    ∀ fuel : ℕ, (kmTreeAux W (m, anc)).height < fuel →
      kmTreeFuel fuel W m anc = some (kmTreeAux W (m, anc)) := by
  refine WellFounded.induction (kmChild_wf W) (m, anc) (C := fun st =>
    ∀ fuel : ℕ, (kmTreeAux W st).height < fuel →
      kmTreeFuel fuel W st.1 st.2 = some (kmTreeAux W st)) ?_
  rintro ⟨m, anc⟩ ih fuel hfuel
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [kmTreeFuel]
    by_cases hmem : m ∈ anc
    · simp [hmem, kmTreeAux_eq]
    · simp only [hmem, ↓reduceIte]
      have htree_eq : kmTreeAux W (m, anc) =
          KMTree.node m (W.filterMap (fun w =>
            if OmegaEnabled m w then
              some (w, kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc))
            else none)) := by
        rw [kmTreeAux_eq]
        simp [hmem]
      have hrec : ∀ w ∈ W, OmegaEnabled m w →
          kmTreeFuel fuel W (accelerate (m :: anc) (omegaStep m w)) (m :: anc) =
            some (kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc)) := by
        intro w hw hen
        have hchild : KMChild W (m, anc) (accelerate (m :: anc) (omegaStep m w), m :: anc) :=
          ⟨hmem, rfl, w, hw, hen, rfl⟩
        have hmem_edge : (w, kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc)) ∈
            W.filterMap (fun w =>
              if OmegaEnabled m w then
                some (w, kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc))
              else none) := by
          rw [List.mem_filterMap]
          exact ⟨w, hw, by simp [hen]⟩
        have hht : (kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc)).height <
            (kmTreeAux W (m, anc)).height := by
          rw [htree_eq]
          exact KMTree.height_lt_of_mem_children hmem_edge
        exact ih _ hchild fuel (by omega)
      rw [kmEdgesFuel_complete W fuel m anc hrec W (fun _ hw => hw), Option.map_some, htree_eq]

/-- **Unconditional Termination of the Karp–Miller Coverability Tree
(`km69_coverability_tree_terminates`):**
For every `k`-dimensional VAS `(W, v₀)`:
1. No infinite branch of `KMChild W` expansions exists;
2. The complete coverability tree `kmTree W v₀` is a finite tree returned verbatim by the
   computable fueled builder `kmTreeFuel` at finite fuel `(kmTree W v₀).height + 1`. -/
theorem km69_coverability_tree_terminates {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    (¬ ∃ s : ℕ → OmegaVec k × List (OmegaVec k), ∀ n, KMChild W (s n) (s (n + 1))) ∧
    ∃ fuel : ℕ, kmTreeFuel fuel W (embed v₀) [] = some (kmTree W v₀) :=
  ⟨no_infinite_kmChild_branch W,
    ⟨(kmTree W v₀).height + 1,
      kmTreeFuel_of_height_lt W (embed v₀) [] ((kmTree W v₀).height + 1) (Nat.lt_succ_self _)⟩⟩

/-! ## Section 4: Parametric Simulation and Karp–Miller Theorem 4.1 (`ω`-Pump Soundness) -/

/-- A concrete marking `v : Fin k → ℕ` realizes an extended marking `m : OmegaVec k` at
threshold `N : ℕ` iff `v` matches `m` exactly on all finite coordinates and is at least `N`
on every `ω`-coordinate. -/
def RealizesAt {k : ℕ} (m : OmegaVec k) (N : ℕ) (v : Fin k → ℕ) : Prop :=
  (∀ i a, m i = NatOmega.fin a → v i = a) ∧
  (∀ i, m i = NatOmega.omega → N ≤ v i)

/-- **Parametric Simulation (`StepSim W m₁ m₂`):**
For every target threshold `N : ℕ`, there exists an input cushion `M : ℕ` such that every
concrete marking `x` realizing `m₁` at threshold `M` can fire a valid sequence in `W` to a
concrete marking `y` realizing `m₂` at threshold `N`. -/
def StepSim {k : ℕ} (W : List (Fin k → ℤ)) (m₁ m₂ : OmegaVec k) : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, ∀ x : Fin k → ℕ, RealizesAt m₁ M x →
    ∃ seq y, Fires W x seq y ∧ RealizesAt m₂ N y

/-- Reflexivity of `StepSim`. -/
theorem StepSim.refl {k : ℕ} (W : List (Fin k → ℤ)) (m : OmegaVec k) :
    StepSim W m m := by
  intro N
  exact ⟨N, fun x hx => ⟨[], x, Fires.nil x, hx⟩⟩

/-- Transitivity of `StepSim`. -/
theorem StepSim.trans {k : ℕ} {W : List (Fin k → ℤ)} {m₁ m₂ m₃ : OmegaVec k}
    (h₁₂ : StepSim W m₁ m₂) (h₂₃ : StepSim W m₂ m₃) :
    StepSim W m₁ m₃ := by
  intro N
  obtain ⟨M₂, hM₂⟩ := h₂₃ N
  obtain ⟨M₁, hM₁⟩ := h₁₂ M₂
  refine ⟨M₁, fun x hx => ?_⟩
  obtain ⟨s₁, y, hf₁, hy⟩ := hM₁ x hx
  obtain ⟨s₂, z, hf₂, hz⟩ := hM₂ y hy
  exact ⟨s₁ ++ s₂, z, hf₁.append hf₂, hz⟩

/-- Single transition step lemma for `StepSim`: any enabled transition `w ∈ W` yields
`StepSim W m (omegaStep m w)`. -/
theorem StepSim.omegaStep {k : ℕ} {W : List (Fin k → ℤ)} {m : OmegaVec k} {w : Fin k → ℤ}
    (hw : w ∈ W) (hen : OmegaEnabled m w) :
    StepSim W m (omegaStep m w) := by
  intro N
  let drop : ℕ := Finset.univ.sup (fun i : Fin k => (-w i).toNat)
  refine ⟨N + drop, fun x hx => ?_⟩
  have hdrop : ∀ i : Fin k, (-w i).toNat ≤ drop :=
    fun i => Finset.le_sup (f := fun j : Fin k => (-w j).toNat) (Finset.mem_univ i)
  have hxen : Enabled x w := by
    intro i
    cases hmi : m i with
    | fin a =>
      have hxi : x i = a := hx.1 i a hmi
      have hmi_en := hen i
      rw [hmi] at hmi_en
      rw [hxi]
      exact hmi_en
    | omega =>
      have hxi : N + drop ≤ x i := hx.2 i hmi
      have hd := hdrop i
      omega
  refine ⟨[w], applyTrans x w, Fires.single hw hxen, ?_, ?_⟩
  · intro i b hstep
    cases hmi : m i with
    | fin a =>
      have hxi : x i = a := hx.1 i a hmi
      simp only [KM69OmegaMarkingAndVASCore.omegaStep, hmi, NatOmega.addInt,
        NatOmega.fin.injEq] at hstep
      simp only [applyTrans, hxi, hstep]
    | omega =>
      simp only [KM69OmegaMarkingAndVASCore.omegaStep, hmi, NatOmega.addInt] at hstep
      cases hstep
  · intro i hstep
    have hmi : m i = NatOmega.omega := (omegaStep_eq_omega_iff m w i).mp hstep
    have hxi : N + drop ≤ x i := hx.2 i hmi
    have hd := hdrop i
    have hcoe := applyTrans_coe hxen i
    omega

/-- Maximum finite entry of an extended marking `a : OmegaVec k`. -/
def maxFin {k : ℕ} (a : OmegaVec k) : ℕ :=
  Finset.univ.sup (fun i : Fin k => (a i).toNat)

/-- Every finite coordinate `a i = fin c` satisfies `c ≤ maxFin a`. -/
theorem le_maxFin_of_eq_fin {k : ℕ} {a : OmegaVec k} {i : Fin k} {c : ℕ}
    (h : a i = NatOmega.fin c) : c ≤ maxFin a := by
  have h1 : (a i).toNat ≤ maxFin a :=
    Finset.le_sup (f := fun j : Fin k => (a j).toNat) (Finset.mem_univ i)
  simpa only [h, NatOmega.toNat] using h1

/-- Canonical concrete marking realizing `a : OmegaVec k` at threshold `M`: sets finite
coordinates to their exact values and `ω`-coordinates to `M`. -/
def canonicalMarking {k : ℕ} (a : OmegaVec k) (M : ℕ) : Fin k → ℕ :=
  fun i =>
    match a i with
    | NatOmega.fin c => c
    | NatOmega.omega => M

/-- `canonicalMarking a M` realizes `a` at threshold `M`. -/
theorem canonicalMarking_realizesAt {k : ℕ} (a : OmegaVec k) (M : ℕ) :
    RealizesAt a M (canonicalMarking a M) := by
  constructor
  · intro i c h
    simp [canonicalMarking, h]
  · intro i h
    simp [canonicalMarking, h]

/-- Promotes coordinates of `cur` where `a i < mtilde i` to `ω`. -/
def promoteWrt {k : ℕ} (a mtilde cur : OmegaVec k) : OmegaVec k :=
  fun i => if a i < mtilde i then NatOmega.omega else cur i

/-- **Core Loop-Lifting Promotion Lemma (`StepSim.promote_over`):**
Given `a ≤ mtilde` with `StepSim W a mtilde`, and any intermediate marking `cur` that agrees
with `mtilde` on all non-`ω` coordinates of `cur` (so `mtilde ≤ cur`), promoting every
coordinate with `a i < mtilde i` to `ω` preserves `StepSim`: `StepSim W cur (promoteWrt a mtilde cur)`. -/
theorem StepSim.promote_over {k : ℕ} {W : List (Fin k → ℤ)}
    {a mtilde cur : OmegaVec k}
    (hale : a ≤ mtilde) (hsim : StepSim W a mtilde)
    (hcur_fin : ∀ i b, cur i = NatOmega.fin b → mtilde i = NatOmega.fin b) :
    StepSim W cur (promoteWrt a mtilde cur) := by
  intro N
  let Ca : ℕ := maxFin a
  obtain ⟨M₀, hM₀⟩ := hsim (Ca + 1)
  let x₀ : Fin k → ℕ := canonicalMarking a M₀
  obtain ⟨σ₀, y₀, hf₀, hy₀⟩ := hM₀ x₀ (canonicalMarking_realizesAt a M₀)
  refine ⟨(N + 1) * M₀ + N + Ca, fun z hz => ?_⟩
  have hloop : ∀ t : ℕ, t ≤ N →
      ∃ zt : Fin k → ℕ, Fires W z (repeatSeq σ₀ t) zt ∧
        (∀ i b, promoteWrt a mtilde cur i = NatOmega.fin b → zt i = b) ∧
        (∀ i, a i < mtilde i → t ≤ zt i ∧ z i ≤ zt i) ∧
        (∀ i, cur i = NatOmega.omega → a i ≠ NatOmega.omega → z i ≤ zt i) ∧
        (∀ i, a i = NatOmega.omega → z i ≤ zt i + t * M₀) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨z, Fires.nil z, ?_, ?_, ?_, ?_⟩
      · intro i b hpb
        by_cases hlt : a i < mtilde i
        · simp [promoteWrt, hlt] at hpb
        · simp only [promoteWrt, hlt, ↓reduceIte] at hpb
          exact hz.1 i b hpb
      · intro i _
        exact ⟨Nat.zero_le _, le_rfl⟩
      · intro i _ _
        exact le_rfl
      · intro i _
        simp
    | succ t ih =>
      obtain ⟨zt, hft, hfin_t, hinc_t, hfin_a_t, hom_a_t⟩ := ih (by omega)
      have hx₀_le : x₀ ≤ zt := by
        intro i
        change x₀ i ≤ zt i
        cases hai : a i with
        | fin c =>
          have hx₀i : x₀ i = c := by simp [x₀, canonicalMarking, hai]
          rw [hx₀i]
          cases hcuri : cur i with
          | fin b =>
            have hmti : mtilde i = NatOmega.fin b := hcur_fin i b hcuri
            have hcb : c ≤ b := by
              have hle_i := hale i
              rw [hai, hmti] at hle_i
              exact hle_i
            by_cases hlt : a i < mtilde i
            · have hz_eq : z i = b := hz.1 i b hcuri
              have hle_zt : z i ≤ zt i := (hinc_t i hlt).2
              omega
            · have hp : promoteWrt a mtilde cur i = NatOmega.fin b := by
                simp [promoteWrt, hlt, hcuri]
              rw [hfin_t i b hp]
              exact hcb
          | omega =>
            have hle_zt : z i ≤ zt i := hfin_a_t i hcuri (by simp [hai])
            have hzi : (N + 1) * M₀ + N + Ca ≤ z i := hz.2 i hcuri
            have hcCa : c ≤ Ca := le_maxFin_of_eq_fin hai
            omega
        | omega =>
          have hx₀i : x₀ i = M₀ := by simp [x₀, canonicalMarking, hai]
          rw [hx₀i]
          have hmti : mtilde i = NatOmega.omega :=
            NatOmega.eq_omega_of_omega_le (hai ▸ hale i)
          have hcuri : cur i = NatOmega.omega := by
            cases hc : cur i with
            | fin b =>
              have := hcur_fin i b hc
              rw [hmti] at this
              cases this
            | omega => rfl
          have hzi : (N + 1) * M₀ + N + Ca ≤ z i := hz.2 i hcuri
          have hdrop := hom_a_t i hai
          have hmul : (t + 1) * M₀ ≤ N * M₀ := Nat.mul_le_mul_right M₀ ht
          rw [Nat.succ_mul] at hmul
          rw [Nat.succ_mul] at hzi
          omega
      let znext : Fin k → ℕ := fun i => y₀ i + (zt i - x₀ i)
      have hfnext : Fires W zt σ₀ znext := hf₀.lift_le hx₀_le
      refine ⟨znext, hft.append hfnext, ?_, ?_, ?_, ?_⟩
      · intro i b hpb
        by_cases hlt : a i < mtilde i
        · simp [promoteWrt, hlt] at hpb
        · simp only [promoteWrt, hlt, ↓reduceIte] at hpb
          have hmti : mtilde i = NatOmega.fin b := hcur_fin i b hpb
          have hai : a i = NatOmega.fin b := by
            have hle_i := hale i
            rw [hmti] at hle_i
            exact le_antisymm hle_i (le_of_not_gt (by rwa [hmti] at hlt))
          have hx₀i : x₀ i = b := by simp [x₀, canonicalMarking, hai]
          have hy₀i : y₀ i = b := hy₀.1 i b hmti
          have hzti : zt i = b := hfin_t i b (by simp [promoteWrt, hlt, hpb])
          simp [znext, hx₀i, hy₀i, hzti]
      · intro i hlt
        have hstep_inc : x₀ i + 1 ≤ y₀ i := by
          cases hai : a i with
          | omega =>
            rw [hai] at hlt
            exact False.elim (not_lt_of_ge (NatOmega.le_omega _) hlt)
          | fin c =>
            have hx₀i : x₀ i = c := by simp [x₀, canonicalMarking, hai]
            rw [hx₀i]
            cases hmti : mtilde i with
            | fin b =>
              rw [hai, hmti] at hlt
              have hy₀i : y₀ i = b := hy₀.1 i b hmti
              have hcb : c < b := hlt
              omega
            | omega =>
              have hy₀i : Ca + 1 ≤ y₀ i := hy₀.2 i hmti
              have hcCa : c ≤ Ca := le_maxFin_of_eq_fin hai
              omega
        have hxle := hx₀_le i
        have hprev := hinc_t i hlt
        dsimp only [znext]
        omega
      · intro i hcuri hane
        have hstep_nondec : x₀ i ≤ y₀ i := by
          cases hai : a i with
          | omega => exact False.elim (hane hai)
          | fin c =>
            have hx₀i : x₀ i = c := by simp [x₀, canonicalMarking, hai]
            rw [hx₀i]
            cases hmti : mtilde i with
            | fin b =>
              have hle_i := hale i
              rw [hai, hmti] at hle_i
              have hy₀i : y₀ i = b := hy₀.1 i b hmti
              have hcb : c ≤ b := hle_i
              omega
            | omega =>
              have hy₀i : Ca + 1 ≤ y₀ i := hy₀.2 i hmti
              have hcCa : c ≤ Ca := le_maxFin_of_eq_fin hai
              omega
        have hxle := hx₀_le i
        have hprev := hfin_a_t i hcuri hane
        dsimp only [znext]
        omega
      · intro i hai
        have hx₀i : x₀ i = M₀ := by simp [x₀, canonicalMarking, hai]
        have hxle := hx₀_le i
        have hprev := hom_a_t i hai
        dsimp only [znext]
        rw [hx₀i, Nat.succ_mul]
        omega
  obtain ⟨zN, hfN, hfinN, hincN, hfin_aN, hom_aN⟩ := hloop N le_rfl
  refine ⟨repeatSeq σ₀ N, zN, hfN, hfinN, ?_⟩
  intro i hpom
  unfold promoteWrt at hpom
  split_ifs at hpom with hlt
  · exact (hincN i hlt).1
  · cases hai : a i with
    | omega =>
      have hzi : (N + 1) * M₀ + N + Ca ≤ z i := hz.2 i hpom
      have hdrop := hom_aN i hai
      rw [Nat.succ_mul] at hzi
      omega
    | fin c =>
      have hzi : (N + 1) * M₀ + N + Ca ≤ z i := hz.2 i hpom
      have hle := hfin_aN i hpom (by simp [hai])
      omega

/-- Multi-ancestor promotion helper over a list `L` relative to base marking `mtilde`. -/
def accelerateOver {k : ℕ} (L : List (OmegaVec k)) (mtilde cur : OmegaVec k) : OmegaVec k :=
  fun i => if ∃ a ∈ L, a ≤ mtilde ∧ a i < mtilde i then NatOmega.omega else cur i

/-- `accelerateOver anc mtilde mtilde` equals `accelerate anc mtilde`. -/
theorem accelerateOver_self {k : ℕ} (anc : List (OmegaVec k)) (mtilde : OmegaVec k) :
    accelerateOver anc mtilde mtilde = accelerate anc mtilde :=
  rfl

/-- Composing `StepSim.promote_over` across every ancestor in `L` establishes
`StepSim W cur (accelerateOver L mtilde cur)`. -/
theorem StepSim.accelerateOver {k : ℕ} {W : List (Fin k → ℤ)}
    (L : List (OmegaVec k)) (mtilde : OmegaVec k)
    (hL : ∀ a ∈ L, StepSim W a mtilde) :
    ∀ cur : OmegaVec k,
      (∀ i b, cur i = NatOmega.fin b → mtilde i = NatOmega.fin b) →
      StepSim W cur (KM69CoverabilityTreeCore.accelerateOver L mtilde cur) := by
  induction L with
  | nil =>
    intro cur _
    have hnil : KM69CoverabilityTreeCore.accelerateOver [] mtilde cur = cur := by
      funext i
      simp [KM69CoverabilityTreeCore.accelerateOver]
    rw [hnil]
    exact StepSim.refl W cur
  | cons a rest ih =>
    intro cur hcur
    have hrest : ∀ b ∈ rest, StepSim W b mtilde :=
      fun b hb => hL b (List.mem_cons_of_mem a hb)
    by_cases hale : a ≤ mtilde
    · have h1 : StepSim W cur (promoteWrt a mtilde cur) :=
        StepSim.promote_over hale (hL a List.mem_cons_self) hcur
      have hcur' : ∀ i b, promoteWrt a mtilde cur i = NatOmega.fin b →
          mtilde i = NatOmega.fin b := by
        intro i b hp
        by_cases hlt : a i < mtilde i
        · simp [promoteWrt, hlt] at hp
        · simp only [promoteWrt, hlt, ↓reduceIte] at hp
          exact hcur i b hp
      have h2 := ih hrest (promoteWrt a mtilde cur) hcur'
      have heq : KM69CoverabilityTreeCore.accelerateOver rest mtilde (promoteWrt a mtilde cur) =
          KM69CoverabilityTreeCore.accelerateOver (a :: rest) mtilde cur := by
        funext i
        unfold KM69CoverabilityTreeCore.accelerateOver promoteWrt
        by_cases h1' : ∃ b ∈ rest, b ≤ mtilde ∧ b i < mtilde i
        · have h2' : ∃ b ∈ a :: rest, b ≤ mtilde ∧ b i < mtilde i := by
            rcases h1' with ⟨b, hb, hle, hlt⟩
            exact ⟨b, List.mem_cons_of_mem a hb, hle, hlt⟩
          simp only [h1', h2', ↓reduceIte]
        · by_cases hlt : a i < mtilde i
          · have h2' : ∃ b ∈ a :: rest, b ≤ mtilde ∧ b i < mtilde i :=
              ⟨a, List.mem_cons_self, hale, hlt⟩
            simp only [h1', hlt, h2', ↓reduceIte]
          · have h2' : ¬ ∃ b ∈ a :: rest, b ≤ mtilde ∧ b i < mtilde i := by
              rintro ⟨b, hb, hle, hltb⟩
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact hlt hltb
              · exact h1' ⟨b, hb', hle, hltb⟩
            simp only [h1', hlt, h2', ↓reduceIte]
      rw [← heq]
      exact h1.trans h2
    · have heq : KM69CoverabilityTreeCore.accelerateOver (a :: rest) mtilde cur =
          KM69CoverabilityTreeCore.accelerateOver rest mtilde cur := by
        funext i
        unfold KM69CoverabilityTreeCore.accelerateOver
        have hiff : (∃ b ∈ a :: rest, b ≤ mtilde ∧ b i < mtilde i) ↔
            (∃ b ∈ rest, b ≤ mtilde ∧ b i < mtilde i) := by
          constructor
          · rintro ⟨b, hb, hle, hlt⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact False.elim (hale hle)
            · exact ⟨b, hb', hle, hlt⟩
          · rintro ⟨b, hb, hle, hlt⟩
            exact ⟨b, List.mem_cons_of_mem a hb, hle, hlt⟩
        by_cases h1' : ∃ b ∈ rest, b ≤ mtilde ∧ b i < mtilde i
        · have h2' : ∃ b ∈ a :: rest, b ≤ mtilde ∧ b i < mtilde i := hiff.mpr h1'
          simp only [h1', h2', ↓reduceIte]
        · have h2' : ¬ ∃ b ∈ a :: rest, b ≤ mtilde ∧ b i < mtilde i := fun hp => h1' (hiff.mp hp)
          simp only [h1', h2', ↓reduceIte]
      rw [heq]
      exact ih hrest cur hcur

/-- **Full Multi-Ancestor Acceleration Soundness (`StepSim.accelerate`):**
If every ancestor `a ∈ anc` satisfies `StepSim W a mtilde`, then
`StepSim W mtilde (accelerate anc mtilde)`. -/
theorem StepSim.accelerate {k : ℕ} {W : List (Fin k → ℤ)}
    (anc : List (OmegaVec k)) (mtilde : OmegaVec k)
    (hanc : ∀ a ∈ anc, StepSim W a mtilde) :
    StepSim W mtilde (KM69OmegaMarkingAndVASCore.accelerate anc mtilde) := by
  rw [← accelerateOver_self]
  exact StepSim.accelerateOver anc mtilde hanc mtilde (fun _ _ h => h)

/-- Inductive invariant on `kmTreeAux`: if every ancestor in `m :: anc` simulates `m`, then every
node `u ∈ (kmTreeAux W (m, anc)).nodes` is simulated from `m` (and from every `a ∈ anc`). -/
theorem kmTreeAux_stepSim_of_anc {k : ℕ} (W : List (Fin k → ℤ)) :
    ∀ st : OmegaVec k × List (OmegaVec k),
      (∀ a ∈ st.1 :: st.2, StepSim W a st.1) →
      ∀ u ∈ (kmTreeAux W st).nodes, ∀ a ∈ st.1 :: st.2, StepSim W a u := by
  intro st
  refine WellFounded.induction (kmChild_wf W) st (C := fun s =>
    (∀ a ∈ s.1 :: s.2, StepSim W a s.1) →
    ∀ u ∈ (kmTreeAux W s).nodes, ∀ a ∈ s.1 :: s.2, StepSim W a u) ?_
  rintro ⟨m, anc⟩ ih hinv u hu a ha
  rw [kmTreeAux_eq] at hu
  split_ifs at hu with hmem
  · rw [KMTree.mem_nodes_node_iff] at hu
    rcases hu with rfl | ⟨p, hp, _⟩
    · exact hinv a ha
    · cases hp
  · rw [KMTree.mem_nodes_node_iff] at hu
    rcases hu with rfl | ⟨⟨w, t⟩, hp, hut⟩
    · exact hinv a ha
    · rw [List.mem_filterMap] at hp
      rcases hp with ⟨w', hw', hsome⟩
      split_ifs at hsome with hen
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      let mtilde := omegaStep m w'
      let m' := accelerate (m :: anc) mtilde
      have hanc_tilde : ∀ b ∈ m :: anc, StepSim W b mtilde :=
        fun b hb => (hinv b hb).trans (StepSim.omegaStep hw' hen)
      have htilde_m' : StepSim W mtilde m' := StepSim.accelerate (m :: anc) mtilde hanc_tilde
      have hinv' : ∀ b ∈ m' :: (m :: anc), StepSim W b m' := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact StepSim.refl W m'
        · exact (hanc_tilde b hb').trans htilde_m'
      have hchild : KMChild W (m, anc) (m', m :: anc) :=
        ⟨hmem, rfl, w', hw', hen, rfl⟩
      exact ih (m', m :: anc) hchild hinv' u hut a (List.mem_cons_of_mem m' ha)

/-- Every node `m ∈ (kmTree W v₀).nodes` satisfies `StepSim W (embed v₀) m`. -/
theorem kmTree_stepSim_root {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    {m : OmegaVec k} (hm : m ∈ (kmTree W v₀).nodes) :
    StepSim W (embed v₀) m := by
  have hinv : ∀ a ∈ embed v₀ :: ([] : List (OmegaVec k)), StepSim W a (embed v₀) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hnil
    · exact StepSim.refl W (embed v₀)
    · cases hnil
  exact kmTreeAux_stepSim_of_anc W (embed v₀, []) hinv m hm (embed v₀) List.mem_cons_self

/-- **Soundness of `ω`-Markings (Karp–Miller 1969, Theorem 4.1 Key Lemma —
`km69_omega_pump_realizability`):**
For EVERY node `m ∈ (kmTree W v₀).nodes` and EVERY target threshold `N : ℕ`, there exists a
genuine finite reachable marking `v` (`Reachable W v₀ v`) such that:
- `v i = a` whenever `m i = fin a`, AND
- `N ≤ v i` whenever `m i = ω`. -/
theorem km69_omega_pump_realizability {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    {m : OmegaVec k} (hm : m ∈ (kmTree W v₀).nodes) (N : ℕ) :
    ∃ v : Fin k → ℕ, Reachable W v₀ v ∧
      (∀ i a, m i = NatOmega.fin a → v i = a) ∧
      (∀ i, m i = NatOmega.omega → N ≤ v i) := by
  obtain ⟨M, hM⟩ := kmTree_stepSim_root W v₀ hm N
  have hroot : RealizesAt (embed v₀) M v₀ := by
    constructor
    · intro i a ha
      simp only [embed, NatOmega.fin.injEq] at ha
      exact ha
    · intro i hom
      exact False.elim (embed_ne_omega v₀ i hom)
  obtain ⟨seq, v, hf, hv⟩ := hM v₀ hroot
  exact ⟨v, ⟨seq, hf⟩, hv.1, hv.2⟩

/-! ## Section 5: Completeness (Simulation of Reachable Paths) and Exact Boundedness Structure -/

/-- Inductive characterization of a tree position `(m, anc)` occurring along a valid path in
`kmTree W v₀`: either the root `(embed v₀, [])`, or a `KMChild W` successor of a tree position. -/
inductive InKMTree {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    OmegaVec k → List (OmegaVec k) → Prop
  | root : InKMTree W v₀ (embed v₀) []
  | child {m : OmegaVec k} {anc : List (OmegaVec k)} {w : Fin k → ℤ}
      (h : InKMTree W v₀ m anc) (hnot : m ∉ anc) (hw : w ∈ W) (hen : OmegaEnabled m w) :
      InKMTree W v₀ (accelerate (m :: anc) (omegaStep m w)) (m :: anc)

/-- Every position `(m, anc)` satisfying `InKMTree W v₀ m anc` embeds its entire subtree
`kmTreeAux W (m, anc)` into `(kmTree W v₀).nodes`. -/
theorem InKMTree.subtree_nodes_subset {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {m : OmegaVec k} {anc : List (OmegaVec k)} (h : InKMTree W v₀ m anc) :
    ∀ x ∈ (kmTreeAux W (m, anc)).nodes, x ∈ (kmTree W v₀).nodes := by
  induction h with
  | root => intro x hx; exact hx
  | @child m' anc' w' hprev hnot hw hen ih =>
    intro x hx
    apply ih
    rw [kmTreeAux_eq]
    simp only [hnot, ↓reduceIte, KMTree.mem_nodes_node_iff]
    right
    refine ⟨(w', kmTreeAux W (accelerate (m' :: anc') (omegaStep m' w'), m' :: anc')), ?_, hx⟩
    rw [List.mem_filterMap]
    exact ⟨w', hw, by simp [hen]⟩

/-- Every position `(m, anc)` satisfying `InKMTree W v₀ m anc` has `m ∈ (kmTree W v₀).nodes`. -/
theorem InKMTree.label_mem_nodes {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {m : OmegaVec k} {anc : List (OmegaVec k)} (h : InKMTree W v₀ m anc) :
    m ∈ (kmTree W v₀).nodes := by
  have hmem : m ∈ (kmTreeAux W (m, anc)).nodes := by
    have hroot : (kmTreeAux W (m, anc)).rootLabel = m := kmTreeAux_rootLabel W m anc
    have hrm := KMTree.rootLabel_mem_nodes (kmTreeAux W (m, anc))
    rwa [hroot] at hrm
  exact h.subtree_nodes_subset m hmem

/-- Every strict ancestor `a ∈ anc` of a tree position `(m, anc)` is itself an *expanded*
position `(a, anc_a)` in `kmTree W v₀` with `a ∉ anc_a`. -/
theorem InKMTree.exists_expanded_of_mem_anc {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {m : OmegaVec k} {anc : List (OmegaVec k)} (h : InKMTree W v₀ m anc) :
    ∀ a ∈ anc, ∃ anc_a, InKMTree W v₀ a anc_a ∧ a ∉ anc_a := by
  induction h with
  | root => intro a ha; cases ha
  | child hprev hnot _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, hprev, hnot⟩
    · exact ih a ha'

/-- Every tree position `(m, anc)` can be normalized to an *expanded* tree position `(m, anc')`
with the exact same label `m` and `m ∉ anc'`. -/
theorem InKMTree.exists_expanded {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {m : OmegaVec k} {anc : List (OmegaVec k)} (h : InKMTree W v₀ m anc) :
    ∃ anc', InKMTree W v₀ m anc' ∧ m ∉ anc' := by
  by_cases hmem : m ∈ anc
  · exact h.exists_expanded_of_mem_anc m hmem
  · exact ⟨anc, h, hmem⟩

/-- **Simulation Completeness along Firing Sequences (`kmTree_simulates_fires`):**
If `(m, anc)` is a tree position with `embed u ≤ m` and `Fires W u seq v`, then there exists
a tree position `(m', anc')` in `kmTree W v₀` with `embed v ≤ m'`. -/
theorem kmTree_simulates_fires {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {u v : Fin k → ℕ} {seq : List (Fin k → ℤ)} (hf : Fires W u seq v) :
    ∀ {m : OmegaVec k} {anc : List (OmegaVec k)},
      InKMTree W v₀ m anc → embed u ≤ m →
      ∃ m' anc', InKMTree W v₀ m' anc' ∧ embed v ≤ m' := by
  induction hf with
  | nil u =>
    intro m anc hpos hle
    exact ⟨m, anc, hpos, hle⟩
  | @cons u' v' w' ws' hw hen _ ih =>
    intro m anc hpos hle
    obtain ⟨anc', hpos', hnot'⟩ := hpos.exists_expanded
    have hmen : OmegaEnabled m w' := OmegaEnabled.mono hle ((omegaEnabled_embed_iff u' w').mpr hen)
    have hchild : InKMTree W v₀ (accelerate (m :: anc') (omegaStep m w')) (m :: anc') :=
      InKMTree.child hpos' hnot' hw hmen
    have hle' : embed (applyTrans u' w') ≤ accelerate (m :: anc') (omegaStep m w') :=
      le_trans (omegaStep_mono hle) (le_accelerate _ _)
    exact ih hchild hle'

/-- **Karp–Miller Completeness (`kmTree_covers_reachable`):**
Every reachable marking `v` of `(W, v₀)` is dominated componentwise by some node `m` in
`(kmTree W v₀).nodes` (`embed v ≤ m`). -/
theorem kmTree_covers_reachable {k : ℕ} {W : List (Fin k → ℤ)} {v₀ v : Fin k → ℕ}
    (hr : Reachable W v₀ v) :
    ∃ m ∈ (kmTree W v₀).nodes, embed v ≤ m := by
  rcases hr with ⟨seq, hseq⟩
  obtain ⟨m', anc', hpos', hle'⟩ :=
    kmTree_simulates_fires hseq (InKMTree.root (W := W) (v₀ := v₀)) le_rfl
  exact ⟨m', hpos'.label_mem_nodes, hle'⟩

/-- When `kmTree W v₀` has NO `ω` in any coordinate (`hasAnyOmega = false`), every firing
sequence from `v₀` is tracked **exactly** (equality, not just dominance) by a tree position
`embed v`. -/
theorem kmTree_omegaFree_tracks_exact {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    (hno_omega : ∀ m ∈ (kmTree W v₀).nodes, ∀ i : Fin k, m i ≠ NatOmega.omega)
    {u v : Fin k → ℕ} {seq : List (Fin k → ℤ)} (hf : Fires W u seq v) :
    ∀ {anc : List (OmegaVec k)},
      InKMTree W v₀ (embed u) anc →
      ∃ anc', InKMTree W v₀ (embed v) anc' := by
  induction hf with
  | nil u =>
    intro anc hpos
    exact ⟨anc, hpos⟩
  | @cons u' v' w' ws' hw hen _ ih =>
    intro anc hpos
    obtain ⟨anc', hpos', hnot'⟩ := hpos.exists_expanded
    have hmen : OmegaEnabled (embed u') w' := (omegaEnabled_embed_iff u' w').mpr hen
    have hchild : InKMTree W v₀
        (accelerate (embed u' :: anc') (omegaStep (embed u') w')) (embed u' :: anc') :=
      InKMTree.child hpos' hnot' hw hmen
    have hacc_mem := hchild.label_mem_nodes
    have hacc_eq : accelerate (embed u' :: anc') (omegaStep (embed u') w') =
        embed (applyTrans u' w') := by
      have hcard : omegaCount (accelerate (embed u' :: anc') (omegaStep (embed u') w')) =
          omegaCount (omegaStep (embed u') w') := by
        unfold omegaCount
        have h1 : omegaSet (accelerate (embed u' :: anc') (omegaStep (embed u') w')) = ∅ := by
          ext i
          simp only [mem_omegaSet, Finset.notMem_empty, iff_false]
          exact hno_omega _ hacc_mem i
        have h2 : omegaSet (omegaStep (embed u') w') = ∅ := by
          ext i
          simp [mem_omegaSet, omegaStep_embed]
        rw [h1, h2]
      exact (accelerate_eq_self_of_omegaCount_eq hcard).trans (omegaStep_embed u' w')
    rw [hacc_eq] at hchild
    exact ih hchild

/-- When `kmTree W v₀` is completely `ω`-free, a marking `v` is reachable iff `embed v` appears
verbatim in `(kmTree W v₀).nodes`. -/
theorem kmTree_omegaFree_mem_iff_reachable {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    (hno_omega : ∀ m ∈ (kmTree W v₀).nodes, ∀ i : Fin k, m i ≠ NatOmega.omega)
    (v : Fin k → ℕ) :
    embed v ∈ (kmTree W v₀).nodes ↔ Reachable W v₀ v := by
  constructor
  · intro hmem
    obtain ⟨v', hv', hfin, _⟩ := km69_omega_pump_realizability W v₀ hmem 0
    have heq : v' = v := by
      funext i
      exact hfin i (v i) rfl
    exact heq ▸ hv'
  · rintro ⟨seq, hseq⟩
    obtain ⟨anc', hpos'⟩ := kmTree_omegaFree_tracks_exact hno_omega hseq InKMTree.root
    exact hpos'.label_mem_nodes

/-- Characterizes `KMTree.hasCycleAux` on `kmTreeAux W (m, anc)`: it holds iff some reachable
node in the subtree is a duplicate leaf (`m' ∈ anc'`). -/
theorem kmTreeAux_hasCycleAux_iff {k : ℕ} (W : List (Fin k → ℤ)) :
    ∀ st : OmegaVec k × List (OmegaVec k),
      KMTree.hasCycleAux st.2 (kmTreeAux W st) = true ↔
        ∃ st', Relation.ReflTransGen (KMChild W) st st' ∧ st'.1 ∈ st'.2 := by
  intro st
  refine WellFounded.induction (kmChild_wf W) st (C := fun s =>
    KMTree.hasCycleAux s.2 (kmTreeAux W s) = true ↔
      ∃ s', Relation.ReflTransGen (KMChild W) s s' ∧ s'.1 ∈ s'.2) ?_
  rintro ⟨m, anc⟩ ih
  rw [kmTreeAux_eq]
  by_cases hmem : m ∈ anc
  · simp only [hmem, ↓reduceIte, KMTree.hasCycleAux, decide_true, Bool.true_or, true_iff]
    exact ⟨(m, anc), Relation.ReflTransGen.refl, hmem⟩
  · simp only [hmem, ↓reduceIte, KMTree.hasCycleAux, decide_false, Bool.false_or]
    have hlist : ∀ (ws : List (Fin k → ℤ)), (∀ w ∈ ws, w ∈ W) →
        (KMTree.hasCycleAux.hasCycleList (m :: anc)
          (ws.filterMap (fun w =>
            if OmegaEnabled m w then
              some (w, kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc))
            else none)) = true ↔
          ∃ w ∈ ws, OmegaEnabled m w ∧
            KMTree.hasCycleAux (m :: anc)
              (kmTreeAux W (accelerate (m :: anc) (omegaStep m w), m :: anc)) = true) := by
      intro ws hws
      induction ws with
      | nil => simp [KMTree.hasCycleAux.hasCycleList]
      | cons w ws ihw =>
        simp only [List.filterMap_cons]
        split_ifs with hen
        · simp only [KMTree.hasCycleAux.hasCycleList, Bool.or_eq_true,
            ihw (fun u hu => hws u (List.mem_cons_of_mem w hu)), List.mem_cons]
          constructor
          · rintro (h1 | ⟨u, hu, hu_en, hu_cyc⟩)
            · exact ⟨w, Or.inl rfl, hen, h1⟩
            · exact ⟨u, Or.inr hu, hu_en, hu_cyc⟩
          · rintro ⟨u, rfl | hu, hu_en, hu_cyc⟩
            · exact Or.inl hu_cyc
            · exact Or.inr ⟨u, hu, hu_en, hu_cyc⟩
        · simp only [ihw (fun u hu => hws u (List.mem_cons_of_mem w hu)), List.mem_cons]
          constructor
          · rintro ⟨u, hu, hu_en, hu_cyc⟩
            exact ⟨u, Or.inr hu, hu_en, hu_cyc⟩
          · rintro ⟨u, rfl | hu, hu_en, hu_cyc⟩
            · exact False.elim (hen hu_en)
            · exact ⟨u, hu, hu_en, hu_cyc⟩
    rw [hlist W (fun _ hw => hw)]
    constructor
    · rintro ⟨w, hw, hen, hcyc⟩
      have hch : KMChild W (m, anc) (accelerate (m :: anc) (omegaStep m w), m :: anc) :=
        ⟨hmem, rfl, w, hw, hen, rfl⟩
      obtain ⟨s', hreach, hs'⟩ := (ih _ hch).mp hcyc
      exact ⟨s', Relation.ReflTransGen.head hch hreach, hs'⟩
    · rintro ⟨s', hreach, hs'⟩
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨mid, hch, hrest⟩
      · exact False.elim (hmem hs')
      · rcases hch with ⟨_, hanc_eq, w, hw, hen, hm_eq⟩
        have hmid : mid = (accelerate (m :: anc) (omegaStep m w), m :: anc) :=
          Prod.ext hm_eq hanc_eq
        subst hmid
        refine ⟨w, hw, hen, (ih _ ⟨hmem, rfl, w, hw, hen, rfl⟩).mpr ⟨s', hrest, hs'⟩⟩

/-- Every state reachable by `Relation.ReflTransGen (KMChild W)` from `(embed v₀, [])` satisfies
`InKMTree W v₀`. -/
theorem inKMTree_of_reflTransGen {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {st : OmegaVec k × List (OmegaVec k)}
    (h : Relation.ReflTransGen (KMChild W) (embed v₀, []) st) :
    InKMTree W v₀ st.1 st.2 := by
  induction h with
  | refl => exact InKMTree.root
  | tail _ hstep ih =>
    rcases hstep with ⟨hnot, hanc_eq, w, hw, hen, hm_eq⟩
    rw [hm_eq, hanc_eq]
    exact InKMTree.child ih hnot hw hen

/-- Conversely, every `InKMTree W v₀ m anc` is reachable from `(embed v₀, [])` by
`Relation.ReflTransGen (KMChild W)`. -/
theorem reflTransGen_of_inKMTree {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {m : OmegaVec k} {anc : List (OmegaVec k)} (h : InKMTree W v₀ m anc) :
    Relation.ReflTransGen (KMChild W) (embed v₀, []) (m, anc) := by
  induction h with
  | root => exact Relation.ReflTransGen.refl
  | child _ hnot hw hen ih =>
    exact Relation.ReflTransGen.tail ih ⟨hnot, rfl, _, hw, hen, rfl⟩

/-- When `kmTree W v₀` has neither any `ω` nor any duplicate-ancestor cycle, every firing
sequence from `v₀` descends strictly down `kmTree W v₀`, so its length is bounded by
`(kmTree W v₀).height`. -/
theorem fires_length_le_height_of_no_omega_no_cycle {k : ℕ} {W : List (Fin k → ℤ)}
    {v₀ : Fin k → ℕ}
    (hno_omega : ∀ m ∈ (kmTree W v₀).nodes, ∀ i : Fin k, m i ≠ NatOmega.omega)
    (hno_cycle : (kmTree W v₀).hasCycle = false) :
    ∀ {u v : Fin k → ℕ} {seq : List (Fin k → ℤ)} {anc : List (OmegaVec k)},
      InKMTree W v₀ (embed u) anc → Fires W u seq v →
      seq.length ≤ (kmTreeAux W (embed u, anc)).height := by
  intro u v seq
  induction seq generalizing u with
  | nil =>
    intro anc _ _
    exact Nat.zero_le _
  | cons w ws ih =>
    intro anc hpos hf
    cases hf with
    | cons hw hen hrest =>
      have hnot : embed u ∉ anc := by
        intro hmem
        have hcyc : (kmTree W v₀).hasCycle = true := by
          unfold KMTree.hasCycle kmTree
          exact (kmTreeAux_hasCycleAux_iff W (embed v₀, [])).mpr
            ⟨(embed u, anc), reflTransGen_of_inKMTree hpos, hmem⟩
        rw [hno_cycle] at hcyc
        cases hcyc
      have hmen : OmegaEnabled (embed u) w := (omegaEnabled_embed_iff u w).mpr hen
      have hchild : InKMTree W v₀
          (accelerate (embed u :: anc) (omegaStep (embed u) w)) (embed u :: anc) :=
        InKMTree.child hpos hnot hw hmen
      have hacc_mem := hchild.label_mem_nodes
      have hacc_eq : accelerate (embed u :: anc) (omegaStep (embed u) w) =
          embed (applyTrans u w) := by
        have hcard : omegaCount (accelerate (embed u :: anc) (omegaStep (embed u) w)) =
            omegaCount (omegaStep (embed u) w) := by
          unfold omegaCount
          have h1 : omegaSet (accelerate (embed u :: anc) (omegaStep (embed u) w)) = ∅ := by
            ext i
            simp only [mem_omegaSet, Finset.notMem_empty, iff_false]
            exact hno_omega _ hacc_mem i
          have h2 : omegaSet (omegaStep (embed u) w) = ∅ := by
            ext i
            simp [mem_omegaSet, omegaStep_embed]
          rw [h1, h2]
        exact (accelerate_eq_self_of_omegaCount_eq hcard).trans (omegaStep_embed u w)
      have hchild' : InKMTree W v₀ (embed (applyTrans u w)) (embed u :: anc) :=
        hacc_eq ▸ hchild
      have hsub := ih hchild' hrest
      have hlt : (kmTreeAux W (embed (applyTrans u w), embed u :: anc)).height <
          (kmTreeAux W (embed u, anc)).height := by
        conv_rhs => rw [kmTreeAux_eq]
        simp only [hnot, ↓reduceIte]
        have hmem_edge : (w, kmTreeAux W (embed (applyTrans u w), embed u :: anc)) ∈
            W.filterMap (fun w' =>
              if OmegaEnabled (embed u) w' then
                some (w', kmTreeAux W
                  (accelerate (embed u :: anc) (omegaStep (embed u) w'), embed u :: anc))
              else none) := by
          rw [List.mem_filterMap]
          refine ⟨w, hw, ?_⟩
          simp only [hmen, ↓reduceIte]
          rw [hacc_eq]
        exact KMTree.height_lt_of_mem_children hmem_edge
      simp only [List.length_cons]
      omega

end PNP.KM69CoverabilityTreeCore
