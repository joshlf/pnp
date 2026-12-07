/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import PNP.Sipser80ConfigTreeCore

/-!
# Sipser (1980) Zero-Stack Backward Tree Traversal and Adaptive Space-Bound Search

This module mechanizes the two core algorithmic constructions of Michael Sipser, *Halting space-bounded
computations*, *Theoretical Computer Science* 10(3):335–338 (1980),
`doi:10.1016/0304-3975(80)90053-5` (preliminary version FOCS 1978, pp. 73–74,
`doi:10.1109/sfcs.1978.18`):

1. **In-Place Backward DFS State & Step (`DFSFlag`, `DFSState`, `TreeLocalOps`, `sipserStep`, `Section 1`):**
   A single configuration `cfg : C` paired with a `1`-bit direction flag (`down` or `up`) transitions
   using only the local operations `firstPred`, `nextSibling`, and `step`, with zero recursion stack,
   zero visited table, and zero step clock.
2. **Exact Euler-Tour Potential & Subtree Decomposition (`subtree`, `upPot`, `eulerPot`, `Section 2`):**
   Every finite deterministic reachability tree `ReachTree ops.step root` (`ops.step root = none`)
   admits an exact potential `eulerPot` that takes value `2 * |ReachTree| - 1` at `(root, down)`,
   value `0` at `(root, up)`, and decreases by strictly `1` on every `sipserStep`.
3. **Termination and Reachability Completeness (`sipserDFS_terminates_and_visits_exact`, `Section 3`):**
   A cardinality injection from `Fin (2 * |ReachTree|)` into `ReachTree × DFSFlag` proves both
   unconditional termination in `2 * |ReachTree|` steps (even when the simulated machine loops) and
   exact soundness and completeness: a target `c` is visited iff `c ∈ ReachTree ops.step root`.
4. **Adaptive Space-Bound Simulation Without Constructibility (`SimPhase`, `SimCfg`, `simStep`, `Section 4`):**
   Iterating space bounds `s = 0, 1, 2, …` while interleaving `sipserDFS` from `c_acc` and from
   every space-`s` boundary configuration `b` (`exceedsAt M x s b = true`) yields a halting simulator
   whose transitions are completely independent of any `S(n)` bound.
-/

set_option autoImplicit false

namespace PNP.Sipser80BackwardDFSCore

open PNP.Sipser80ConfigTreeCore

/-! ## Section 1: In-Place Backward Tree Traversal State and Single-Step Relation -/

/-- One-bit DFS direction flag distinguishing tree descent (`down`) from subtree exit (`up`). -/
inductive DFSFlag where
  -- Descending into children via `firstPred`.
  | down
  -- Exiting node `cfg` via `nextSibling` or returning to `step cfg`.
  | up
  deriving DecidableEq, Repr

/-- Bijection between `DFSFlag` and `Bool`, proving `DFSFlag` costs `1` bit. -/
def DFSFlag.toBool : DFSFlag → Bool
  | .down => false
  | .up => true

/-- Inverse of `DFSFlag.toBool`. -/
def DFSFlag.ofBool : Bool → DFSFlag
  | false => .down
  | true => .up

-- `Fintype` instance for `DFSFlag` of cardinality `2`.
instance instFintypeDFSFlag : Fintype DFSFlag :=
  Fintype.ofEquiv Bool ⟨DFSFlag.ofBool, DFSFlag.toBool,
    fun b => by cases b <;> rfl, fun f => by cases f <;> rfl⟩

/-- `Fintype.card DFSFlag = 2`. -/
@[simp] theorem card_dfsFlag : Fintype.card DFSFlag = 2 := by
  let e : DFSFlag ≃ Bool :=
    ⟨DFSFlag.toBool, DFSFlag.ofBool, fun f => by cases f <;> rfl, fun b => by cases b <;> rfl⟩
  rw [Fintype.card_congr e, Fintype.card_bool]

/-- In-place state of Sipser's backward DFS: one configuration `cfg` plus `1`-bit `flag`, with no
stack, visited table, or step clock. -/
structure DFSState (C : Type) where
  -- Currently inspected configuration.
  cfg : C
  -- Current `1`-bit DFS direction flag.
  flag : DFSFlag
  deriving DecidableEq, Repr

-- `Fintype` instance for `DFSState C`, with cardinality `2 * Fintype.card C`.
instance instFintypeDFSState (C : Type) [Fintype C] : Fintype (DFSState C) :=
  Fintype.ofEquiv (C × DFSFlag)
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.cfg, s.flag),
     fun _ => rfl, fun _ => rfl⟩

/-- Exact cardinality `Fintype.card (DFSState C) = 2 * Fintype.card C`. -/
theorem card_dfsState (C : Type) [Fintype C] :
    Fintype.card (DFSState C) = 2 * Fintype.card C := by
  let e : DFSState C ≃ C × DFSFlag :=
    ⟨fun s => (s.cfg, s.flag), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, card_dfsFlag, Nat.mul_comm]

/-- Abstract local predecessor/sibling interface over a finite linearly ordered configuration space
`C`, capturing everything Sipser's zero-stack traversal uses. -/
structure TreeLocalOps (C : Type) [Fintype C] [DecidableEq C] [LinearOrder C] where
  -- Deterministic forward step `step : C → Option C`.
  step : C → Option C
  -- Least predecessor in `<` order under `step`.
  firstPred : C → Option C
  -- Next greater sibling sharing the same `step` parent.
  nextSibling : C → Option C
  -- Exact specification of `firstPred = some p`.
  firstPred_some : ∀ c p : C, firstPred c = some p ↔ step p = some c ∧ ∀ q, step q = some c → p ≤ q
  -- Exact specification of `firstPred = none`.
  firstPred_none : ∀ c : C, firstPred c = none ↔ ∀ q, step q ≠ some c
  -- Exact specification of `nextSibling = some sib`.
  nextSibling_some : ∀ c sib : C,
    nextSibling c = some sib ↔
      ∃ par, step c = some par ∧ step sib = some par ∧ c < sib ∧
        ∀ q, step q = some par → c < q → sib ≤ q
  -- Exact specification of `nextSibling = none`.
  nextSibling_none : ∀ c : C,
    nextSibling c = none ↔ step c = none ∨ ∃ par, step c = some par ∧ ∀ q, c < q → step q ≠ some par

/-- Instantiation of `TreeLocalOps` for `Cfg Q Γ x.length s` under `stepWithin M x s`. -/
noncomputable def stepWithinLocalOps {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) :
    TreeLocalOps (Cfg Q Γ x.length s) where
  step := stepWithin M x s
  firstPred := firstPred M x s
  nextSibling := nextSibling M x s
  firstPred_some := firstPred_eq_some_iff M x s
  firstPred_none := firstPred_eq_none_iff M x s
  nextSibling_some := nextSibling_eq_some_iff M x s
  nextSibling_none := nextSibling_eq_none_iff M x s

/-- One step of Sipser's zero-stack backward DFS:
- From `(c, .down)`: descend to `firstPred c` with `.down`, or turn around to `(c, .up)`.
- From `(c, .up)`: advance to `nextSibling c` with `.down`, ascend to `(par, .up)` if
  `step c = some par`, or halt (`none`) at the root (`step c = none`). -/
def sipserStep {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    (ops : TreeLocalOps C) (st : DFSState C) : Option (DFSState C) :=
  match st.flag with
  | .down =>
      match ops.firstPred st.cfg with
      | some p => some ⟨p, .down⟩
      | none => some ⟨st.cfg, .up⟩
  | .up =>
      match ops.nextSibling st.cfg with
      | some sib => some ⟨sib, .down⟩
      | none => (ops.step st.cfg).map fun par => ⟨par, .up⟩

/-- Concrete computable version of `sipserStep` specialized to `(M, x, s)` (avoiding `LinearOrder`
witnesses at runtime while remaining definitionally identical on transitions). -/
def sipserCfgStep {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (st : DFSState (Cfg Q Γ x.length s)) : Option (DFSState (Cfg Q Γ x.length s)) :=
  match st.flag with
  | .down =>
      match firstPred M x s st.cfg with
      | some p => some ⟨p, .down⟩
      | none => some ⟨st.cfg, .up⟩
  | .up =>
      match nextSibling M x s st.cfg with
      | some sib => some ⟨sib, .down⟩
      | none => (stepWithin M x s st.cfg).map fun par => ⟨par, .up⟩

/-- `sipserCfgStep` is definitionally equal to `sipserStep (stepWithinLocalOps M x s)`. -/
theorem sipserCfgStep_eq_sipserStep {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (st : DFSState (Cfg Q Γ x.length s)) :
    sipserCfgStep M x s st = sipserStep (stepWithinLocalOps M x s) st := by
  cases hfl : st.flag with
  | down =>
      simp only [sipserCfgStep, sipserStep, stepWithinLocalOps, hfl]
      cases firstPred M x s st.cfg <;> rfl
  | up =>
      simp only [sipserCfgStep, sipserStep, stepWithinLocalOps, hfl]
      cases nextSibling M x s st.cfg <;> rfl

/-- `k`-step partial iteration of `sipserStep` starting from `st`. -/
def sipserRunFrom {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    (ops : TreeLocalOps C) (st : DFSState C) : Nat → Option (DFSState C)
  | 0 => some st
  | k + 1 => (sipserRunFrom ops st k).bind (sipserStep ops)

/-- Computable `k`-step iteration of `sipserCfgStep`. -/
def sipserCfgRunFrom {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (st : DFSState (Cfg Q Γ x.length s)) : Nat → Option (DFSState (Cfg Q Γ x.length s))
  | 0 => some st
  | k + 1 => (sipserCfgRunFrom M x s st k).bind (sipserCfgStep M x s)

/-- `sipserCfgRunFrom` matches `sipserRunFrom (stepWithinLocalOps M x s)` identically. -/
theorem sipserCfgRunFrom_eq {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (st : DFSState (Cfg Q Γ x.length s)) :
    ∀ k : Nat, sipserCfgRunFrom M x s st k = sipserRunFrom (stepWithinLocalOps M x s) st k
  | 0 => rfl
  | k + 1 => by
      simp only [sipserCfgRunFrom, sipserRunFrom, sipserCfgRunFrom_eq M x s st k]
      cases sipserRunFrom (stepWithinLocalOps M x s) st k with
      | none => rfl
      | some st' => simp [sipserCfgStep_eq_sipserStep]

private theorem sipserCfgRunFrom_none_of_step_none {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    {st : DFSState (Cfg Q Γ x.length s)} (hs : sipserCfgStep M x s st = none) :
    ∀ k : Nat, sipserCfgRunFrom M x s st (k + 1) = none
  | 0 => by simp [sipserCfgRunFrom, hs]
  | k + 1 => by rw [sipserCfgRunFrom, sipserCfgRunFrom_none_of_step_none M x s hs k, Option.bind_none]

private theorem sipserRunFrom_none_add {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    (ops : TreeLocalOps C) (st : DFSState C) {a : Nat}
    (ha : sipserRunFrom ops st a = none) :
    ∀ d : Nat, sipserRunFrom ops st (a + d) = none
  | 0 => ha
  | d + 1 => by rw [Nat.add_succ, sipserRunFrom, sipserRunFrom_none_add ops st ha d, Option.bind_none]

/-- Computable backward DFS reachability predicate from `root` to `target` using at most `fuel`
steps (`fuel = 2 * cfgCard` suffices to visit the entire reachability tree). -/
def sipserDFSLoop {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (target : Cfg Q Γ x.length s) :
    Nat → DFSState (Cfg Q Γ x.length s) → Bool
  | 0, st => st.cfg == target
  | fuel + 1, st =>
      if st.cfg == target then true
      else match sipserCfgStep M x s st with
        | none => false
        | some st' => sipserDFSLoop M x s target fuel st'

/-- Complete backward DFS detector from `root` to `target` running in `O(s)` space (using the
worst-case cardinality bound `2 * cfgCard` solely for Lean structural termination; `sipserCfgStep`
halts on `none` after `2 * |ReachTree|` steps). -/
def sipserDFS {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (root target : Cfg Q Γ x.length s) : Bool :=
  sipserDFSLoop M x s target (2 * cfgCard (Q) (Γ) x.length s) ⟨root, .down⟩

/-! ## Section 2: Subtree Decomposition and Exact Euler-Tour Potential -/

private theorem reachesIn_snoc {C : Type} {step : C → Option C} :
    ∀ {k : Nat} {u c : C},
      ReachesIn step (k + 1) u c ↔ ∃ p : C, ReachesIn step k u p ∧ step p = some c := by
  intro k u c
  constructor
  · intro h
    obtain ⟨p, h1, h2⟩ := reachesIn_split k 1 h
    cases h2 with
    | step hs hr =>
        cases hr
        exact ⟨p, h1, hs⟩
  · rintro ⟨p, h1, hs⟩
    exact reachesIn_trans h1 (.step hs (.refl c))

private theorem reaches_root_step_none_eq {C : Type} {step : C → Option C} {root c : C}
    (hr : Reaches step c root) (hc : step c = none) : c = root := by
  obtain ⟨k, hk⟩ := hr
  cases hk with
  | refl => rfl
  | step hs _ => rw [hc] at hs; cases hs

/-- Subtree of `ReachTree ops.step root` rooted at `c`. -/
def subtree {C : Type} [Fintype C] [DecidableEq C]
    (step : C → Option C) (root c : C) : Finset C :=
  (ReachTree step root).filter (fun u => reachesBool step u c)

/-- Immediate children of `c` in `ReachTree ops.step root` (nodes `p` with `step p = some c`). -/
def children {C : Type} [Fintype C] [DecidableEq C]
    (step : C → Option C) (root c : C) : Finset C :=
  (ReachTree step root).filter (fun p => step p == some c)

/-- Siblings of `c` strictly larger than `c` in `<` order that share `c`'s `step` parent. -/
def laterSibs {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (step : C → Option C) (root c : C) : Finset C :=
  match step c with
  | none => ∅
  | some par => (ReachTree step root).filter (fun q => step q == some par ∧ c < q)

private theorem mem_subtree_iff {C : Type} [Fintype C] [DecidableEq C]
    {step : C → Option C} {root c u : C} (hc : c ∈ ReachTree step root) :
    u ∈ subtree step root c ↔ Reaches step u c := by
  simp only [subtree, Finset.mem_filter, mem_reachTree_iff, reachesBool_iff]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro huc
    obtain ⟨k₁, hk₁⟩ := huc
    obtain ⟨k₂, hk₂⟩ := mem_reachTree_iff.mp hc
    exact ⟨⟨k₁ + k₂, reachesIn_trans hk₁ hk₂⟩, ⟨k₁, hk₁⟩⟩

private theorem self_mem_subtree {C : Type} [Fintype C] [DecidableEq C]
    {step : C → Option C} {root c : C} (hc : c ∈ ReachTree step root) :
    c ∈ subtree step root c :=
  (mem_subtree_iff hc).mpr ⟨0, .refl c⟩

private theorem mem_children_iff {C : Type} [Fintype C] [DecidableEq C]
    {step : C → Option C} {root c p : C} (hc : c ∈ ReachTree step root) :
    p ∈ children step root c ↔ step p = some c := by
  simp only [children, Finset.mem_filter, mem_reachTree_iff, beq_iff_eq]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro hs
    obtain ⟨k, hk⟩ := mem_reachTree_iff.mp hc
    exact ⟨⟨k + 1, .step hs hk⟩, hs⟩

private theorem subtree_children_disjoint {C : Type} [Fintype C] [DecidableEq C]
    {step : C → Option C} {root c p₁ p₂ : C} (hroot : step root = none)
    (hc : c ∈ ReachTree step root) (hp₁ : p₁ ∈ children step root c)
    (hp₂ : p₂ ∈ children step root c) (hne : p₁ ≠ p₂) :
    Disjoint (subtree step root p₁) (subtree step root p₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  have hp₁T : p₁ ∈ ReachTree step root := (Finset.mem_filter.mp hp₁).1
  have hp₂T : p₂ ∈ ReachTree step root := (Finset.mem_filter.mp hp₂).1
  have hs₁ : step p₁ = some c := (mem_children_iff hc).mp hp₁
  have hs₂ : step p₂ = some c := (mem_children_iff hc).mp hp₂
  obtain ⟨k₁, hk₁⟩ := (mem_subtree_iff hp₁T).mp hu₁
  obtain ⟨k₂, hk₂⟩ := (mem_subtree_iff hp₂T).mp hu₂
  obtain ⟨d, hd⟩ := mem_reachTree_iff.mp hc
  have hr₁ : ReachesIn step (k₁ + (d + 1)) u root :=
    reachesIn_trans hk₁ (.step hs₁ hd)
  have hr₂ : ReachesIn step (k₂ + (d + 1)) u root :=
    reachesIn_trans hk₂ (.step hs₂ hd)
  have hlen : k₁ + (d + 1) = k₂ + (d + 1) := reachesIn_unique_to_root hroot hr₁ hr₂
  have hk_eq : k₁ = k₂ := by omega
  subst hk_eq
  exact hne (reachesIn_det hk₁ hk₂)

private theorem self_not_mem_child_subtree {C : Type} [Fintype C] [DecidableEq C]
    {step : C → Option C} {root c p : C} (hroot : step root = none)
    (hc : c ∈ ReachTree step root) (hp : p ∈ children step root c) :
    c ∉ subtree step root p := by
  intro hmem
  have hpT : p ∈ ReachTree step root := (Finset.mem_filter.mp hp).1
  have hs : step p = some c := (mem_children_iff hc).mp hp
  obtain ⟨k, hk⟩ := (mem_subtree_iff hpT).mp hmem
  have hcyc : ReachesIn step (k + 1) c c := reachesIn_snoc.mpr ⟨p, hk, hs⟩
  exact reaches_acyclic hroot (mem_reachTree_iff.mp hc) ⟨k + 1, by omega, hcyc⟩

private theorem subtree_eq_insert_biUnion {C : Type} [Fintype C] [DecidableEq C]
    {step : C → Option C} {root c : C} (hc : c ∈ ReachTree step root) :
    subtree step root c =
      insert c ((children step root c).biUnion (subtree step root)) := by
  ext u
  rw [Finset.mem_insert, Finset.mem_biUnion, mem_subtree_iff hc]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => cases hk; exact Or.inl rfl
    | succ k =>
        obtain ⟨p, hp1, hs⟩ := reachesIn_snoc.mp hk
        have hpc : p ∈ children step root c := (mem_children_iff hc).mpr hs
        have hpT : p ∈ ReachTree step root := (Finset.mem_filter.mp hpc).1
        exact Or.inr ⟨p, hpc, (mem_subtree_iff hpT).mpr ⟨k, hp1⟩⟩
  · rintro (rfl | ⟨p, hpc, hu⟩)
    · exact ⟨0, .refl _⟩
    · have hpT : p ∈ ReachTree step root := (Finset.mem_filter.mp hpc).1
      have hs : step p = some c := (mem_children_iff hc).mp hpc
      obtain ⟨k, hk⟩ := (mem_subtree_iff hpT).mp hu
      exact ⟨k + 1, reachesIn_snoc.mpr ⟨p, hk, hs⟩⟩

private theorem subtree_card_eq {C : Type} [Fintype C] [DecidableEq C]
    {step : C → Option C} {root c : C} (hroot : step root = none)
    (hc : c ∈ ReachTree step root) :
    (subtree step root c).card = 1 + ∑ p ∈ children step root c, (subtree step root p).card := by
  rw [subtree_eq_insert_biUnion hc]
  have hnot : c ∉ (children step root c).biUnion (subtree step root) := by
    rw [Finset.mem_biUnion]
    rintro ⟨p, hp, hcp⟩
    exact self_not_mem_child_subtree hroot hc hp hcp
  rw [Finset.card_insert_of_notMem hnot, Nat.add_comm]
  congr 1
  exact Finset.card_biUnion fun p₁ hp₁ p₂ hp₂ hne =>
    subtree_children_disjoint hroot hc hp₁ hp₂ hne

private theorem children_eq_insert_laterSibs {C : Type} [Fintype C] [DecidableEq C]
    [LinearOrder C] [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) {root c p : C}
    (hc : c ∈ ReachTree ops.step root) (hfp : ops.firstPred c = some p) :
    p ∈ children ops.step root c ∧
      p ∉ laterSibs ops.step root p ∧
      children ops.step root c = insert p (laterSibs ops.step root p) := by
  have ⟨hs_p, hmin_p⟩ := (ops.firstPred_some c p).mp hfp
  have hp_ch : p ∈ children ops.step root c := (mem_children_iff hc).mpr hs_p
  have hlat : laterSibs ops.step root p =
      (ReachTree ops.step root).filter (fun q => ops.step q == some c ∧ p < q) := by
    simp [laterSibs, hs_p]
  have hp_not : p ∉ laterSibs ops.step root p := by
    rw [hlat, Finset.mem_filter]
    rintro ⟨_, _, hlt⟩
    exact lt_irrefl p hlt
  refine ⟨hp_ch, hp_not, ?_⟩
  ext q
  rw [Finset.mem_insert, mem_children_iff hc, hlat, Finset.mem_filter,
    mem_reachTree_iff, beq_iff_eq]
  constructor
  · intro hsq
    by_cases hqp : q = p
    · exact Or.inl hqp
    · obtain ⟨k, hk⟩ := mem_reachTree_iff.mp hc
      exact Or.inr ⟨⟨k + 1, .step hsq hk⟩, hsq, lt_of_le_of_ne (hmin_p q hsq) (Ne.symm hqp)⟩
  · rintro (rfl | ⟨_, hsq, _⟩)
    · exact hs_p
    · exact hsq

private theorem laterSibs_insert_nextSib {C : Type} [Fintype C] [DecidableEq C]
    [LinearOrder C] [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) {root : C} (hroot : ops.step root = none) {c par sib : C}
    (hc : c ∈ ReachTree ops.step root)
    (hpar : ops.step c = some par) (hns : ops.nextSibling c = some sib) :
    sib ∈ laterSibs ops.step root c ∧
      sib ∉ laterSibs ops.step root sib ∧
      laterSibs ops.step root c = insert sib (laterSibs ops.step root sib) := by
  obtain ⟨par', hcp', hsib', hcsib, hmin_sib⟩ := (ops.nextSibling_some c sib).mp hns
  rw [hpar] at hcp'; cases hcp'
  have hparT : par ∈ ReachTree ops.step root := by
    obtain ⟨k, hk⟩ := mem_reachTree_iff.mp hc
    cases hk with
    | refl => rw [hroot] at hpar; cases hpar
    | step hs hr => rw [hpar] at hs; cases hs; exact mem_reachTree_iff.mpr ⟨_, hr⟩
  have hsibT : sib ∈ ReachTree ops.step root := by
    obtain ⟨k, hk⟩ := mem_reachTree_iff.mp hparT
    exact mem_reachTree_iff.mpr ⟨k + 1, .step hsib' hk⟩
  have hlat_c : laterSibs ops.step root c =
      (ReachTree ops.step root).filter (fun q => ops.step q == some par ∧ c < q) := by
    simp [laterSibs, hpar]
  have hlat_s : laterSibs ops.step root sib =
      (ReachTree ops.step root).filter (fun q => ops.step q == some par ∧ sib < q) := by
    simp [laterSibs, hsib']
  have hsib_not : sib ∉ laterSibs ops.step root sib := by
    rw [hlat_s, Finset.mem_filter]
    rintro ⟨_, _, hlt⟩
    exact lt_irrefl sib hlt
  have heq : laterSibs ops.step root c = insert sib (laterSibs ops.step root sib) := by
    ext q
    rw [Finset.mem_insert]
    constructor
    · intro hq
      rw [hlat_c, Finset.mem_filter, beq_iff_eq] at hq
      by_cases hqs : q = sib
      · exact Or.inl hqs
      · right
        rw [hlat_s, Finset.mem_filter, beq_iff_eq]
        exact ⟨hq.1, hq.2.1, lt_of_le_of_ne (hmin_sib q hq.2.1 hq.2.2) (Ne.symm hqs)⟩
    · rintro (rfl | hq)
      · rw [hlat_c, Finset.mem_filter, beq_iff_eq]
        exact ⟨hsibT, hsib', hcsib⟩
      · rw [hlat_s, Finset.mem_filter, beq_iff_eq] at hq
        rw [hlat_c, Finset.mem_filter, beq_iff_eq]
        exact ⟨hq.1, hq.2.1, lt_trans hcsib hq.2.2⟩
  exact ⟨heq ▸ Finset.mem_insert_self _ _, hsib_not, heq⟩

private theorem firstPred_none_children_empty {C : Type} [Fintype C] [DecidableEq C]
    [LinearOrder C] [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) {root c : C}
    (hc : c ∈ ReachTree ops.step root) (hfp : ops.firstPred c = none) :
    children ops.step root c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact (ops.firstPred_none c).mp hfp p ((mem_children_iff hc).mp hp)

private theorem nextSibling_none_laterSibs_empty {C : Type} [Fintype C] [DecidableEq C]
    [LinearOrder C] [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) {root c par : C}
    (hpar : ops.step c = some par) (hns : ops.nextSibling c = none) :
    laterSibs ops.step root c = ∅ := by
  have hspec := (ops.nextSibling_none c).mp hns
  rcases hspec with h0 | ⟨par', hcp', hno⟩
  · rw [hpar] at h0; cases h0
  · rw [hpar] at hcp'; cases hcp'
    have hlat : laterSibs ops.step root c =
        (ReachTree ops.step root).filter (fun q => ops.step q == some par ∧ c < q) := by
      simp [laterSibs, hpar]
    rw [hlat, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    rw [Finset.mem_filter, beq_iff_eq] at hq
    exact hno q hq.2.2 hq.2.1

private noncomputable def upPotAux {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) : Nat → C → Nat
  | 0, _ => 0
  | d + 1, c =>
      match ops.step c with
      | none => 0
      | some par =>
          upPotAux ops root d par + 1 +
            2 * (laterSibs ops.step root c).sum (fun q => (subtree ops.step root q).card)

/-- Remaining DFS step potential upon exiting node `c` (`.up` direction): `0` at `root`, and
recursively `upPot par + 1 + 2 * ∑ q ∈ laterSibs c, |subtree q|` at `step c = some par`. -/
noncomputable def upPot {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (_hroot : ops.step root = none) (c : C) : Nat :=
  if c ∈ ReachTree ops.step root then upPotAux ops root (distToRoot ops.step root c) c else 0

/-- Remaining DFS step potential upon entering node `c` (`.down` direction). -/
noncomputable def downPot {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) (c : C) : Nat :=
  upPot ops root hroot c + (2 * (subtree ops.step root c).card - 1)

/-- Total Euler-tour step potential on `DFSState C`, decreasing by strictly `1` per `sipserStep`. -/
noncomputable def eulerPot {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) (st : DFSState C) : Nat :=
  match st.flag with
  | .down => downPot ops root hroot st.cfg
  | .up => upPot ops root hroot st.cfg

private theorem upPot_step_none {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) {c : C}
    (hc : c ∈ ReachTree ops.step root) (hpar : ops.step c = none) :
    upPot ops root hroot c = 0 := by
  have hceq := reaches_root_step_none_eq (mem_reachTree_iff.mp hc) hpar
  subst hceq
  unfold upPot
  simp only [hc, ↓reduceIte, distToRoot_root hroot, upPotAux]

private theorem upPot_step_some {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) {c par : C}
    (hc : c ∈ ReachTree ops.step root) (hpar : ops.step c = some par) :
    upPot ops root hroot c =
      upPot ops root hroot par + 1 +
        2 * (laterSibs ops.step root c).sum (fun q => (subtree ops.step root q).card) := by
  have ⟨hpar_r, hdist⟩ := distToRoot_step hroot (mem_reachTree_iff.mp hc) hpar
  have hparT : par ∈ ReachTree ops.step root := mem_reachTree_iff.mpr hpar_r
  unfold upPot
  simp only [hc, hparT, ↓reduceIte, hdist, upPotAux, hpar]

/-- At `(root, .up)`, `eulerPot = 0`. -/
theorem eulerPot_root_up {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) :
    eulerPot ops root hroot ⟨root, .up⟩ = 0 :=
  upPot_step_none ops root hroot (root_mem_reachTree ops.step root) hroot

/-- At `(root, .down)`, `eulerPot = 2 * |ReachTree| - 1`. -/
theorem eulerPot_root_down {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) :
    eulerPot ops root hroot ⟨root, .down⟩ = 2 * (ReachTree ops.step root).card - 1 := by
  have hsub : subtree ops.step root root = ReachTree ops.step root := by
    ext u
    simp [subtree, mem_reachTree_iff, reachesBool_iff]
  dsimp only [eulerPot, downPot]
  rw [upPot_step_none ops root hroot (root_mem_reachTree ops.step root) hroot, Nat.zero_add, hsub]

/-- Any state inside `ReachTree` with `eulerPot = 0` must be `⟨root, .up⟩`. -/
theorem eq_root_up_of_eulerPot_zero {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none)
    {st : DFSState C} (hc : st.cfg ∈ ReachTree ops.step root)
    (hz : eulerPot ops root hroot st = 0) :
    st = ⟨root, .up⟩ := by
  cases hf : st.flag with
  | down =>
      simp only [eulerPot, hf, downPot] at hz
      have hpos : 1 ≤ (subtree ops.step root st.cfg).card :=
        Finset.card_pos.mpr ⟨st.cfg, self_mem_subtree hc⟩
      omega
  | up =>
      simp only [eulerPot, hf] at hz
      cases hpar : ops.step st.cfg with
      | none =>
          have hreq := reaches_root_step_none_eq (mem_reachTree_iff.mp hc) hpar
          cases st; simp_all
      | some par =>
          rw [upPot_step_some ops root hroot hc hpar] at hz
          omega

/-- `sipserStep ops ⟨root, .up⟩ = none` whenever `ops.step root = none`. -/
theorem sipserStep_root_up {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    (ops : TreeLocalOps C) {root : C} (hroot : ops.step root = none) :
    sipserStep ops ⟨root, .up⟩ = none := by
  have hns : ops.nextSibling root = none := (ops.nextSibling_none root).mpr (Or.inl hroot)
  simp [sipserStep, hns, hroot]

/-- Exact Euler-tour step invariant: whenever `st.cfg ∈ ReachTree` and `st ≠ ⟨root, .up⟩`,
`sipserStep` advances cleanly within `ReachTree` and decreases `eulerPot` by strictly `1`. -/
theorem eulerPot_step {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none)
    {st : DFSState C} (hc : st.cfg ∈ ReachTree ops.step root) (hne : st ≠ ⟨root, .up⟩) :
    ∃ st' : DFSState C,
      sipserStep ops st = some st' ∧
      st'.cfg ∈ ReachTree ops.step root ∧
      eulerPot ops root hroot st = eulerPot ops root hroot st' + 1 := by
  cases hf : st.flag with
  | down =>
      cases hfp : ops.firstPred st.cfg with
      | some p =>
          have ⟨hsp, _⟩ := (ops.firstPred_some st.cfg p).mp hfp
          have hpT : p ∈ ReachTree ops.step root := by
            obtain ⟨k, hk⟩ := mem_reachTree_iff.mp hc
            exact mem_reachTree_iff.mpr ⟨k + 1, .step hsp hk⟩
          have hp_pos : 1 ≤ (subtree ops.step root p).card :=
            Finset.card_pos.mpr ⟨p, self_mem_subtree hpT⟩
          have ⟨_, hp_not, hch_eq⟩ := children_eq_insert_laterSibs ops hc hfp
          have hcard_c := subtree_card_eq hroot hc
          rw [hch_eq, Finset.sum_insert hp_not] at hcard_c
          have hup_p := upPot_step_some ops root hroot hpT hsp
          refine ⟨⟨p, .down⟩, by simp [sipserStep, hf, hfp], hpT, ?_⟩
          simp only [eulerPot, hf, downPot]
          rw [hcard_c, hup_p]
          omega
      | none =>
          have hch : children ops.step root st.cfg = ∅ :=
            firstPred_none_children_empty ops hc hfp
          have hcard_c := subtree_card_eq hroot hc
          rw [hch, Finset.sum_empty] at hcard_c
          refine ⟨⟨st.cfg, .up⟩, by simp [sipserStep, hf, hfp], hc, ?_⟩
          simp only [eulerPot, hf, downPot]
          rw [hcard_c]
          omega
  | up =>
      cases hns : ops.nextSibling st.cfg with
      | some sib =>
          obtain ⟨par, hpar, hsib, _, _⟩ := (ops.nextSibling_some st.cfg sib).mp hns
          have hparT : par ∈ ReachTree ops.step root := by
            obtain ⟨k, hk⟩ := mem_reachTree_iff.mp hc
            cases hk with
            | refl => rw [hroot] at hpar; cases hpar
            | step hs hr => rw [hpar] at hs; cases hs; exact mem_reachTree_iff.mpr ⟨_, hr⟩
          have hsibT : sib ∈ ReachTree ops.step root := by
            obtain ⟨k, hk⟩ := mem_reachTree_iff.mp hparT
            exact mem_reachTree_iff.mpr ⟨k + 1, .step hsib hk⟩
          have hsib_pos : 1 ≤ (subtree ops.step root sib).card :=
            Finset.card_pos.mpr ⟨sib, self_mem_subtree hsibT⟩
          have ⟨_, hsib_not, hlat_eq⟩ := laterSibs_insert_nextSib ops hroot hc hpar hns
          have hup_c := upPot_step_some ops root hroot hc hpar
          have hup_s := upPot_step_some ops root hroot hsibT hsib
          rw [hlat_eq, Finset.sum_insert hsib_not] at hup_c
          refine ⟨⟨sib, .down⟩, by simp [sipserStep, hf, hns], hsibT, ?_⟩
          simp only [eulerPot, hf, downPot]
          rw [hup_c, hup_s]
          omega
      | none =>
          cases hpar : ops.step st.cfg with
          | none =>
              have hreq := reaches_root_step_none_eq (mem_reachTree_iff.mp hc) hpar
              exfalso; apply hne; cases st; simp_all
          | some par =>
              have hparT : par ∈ ReachTree ops.step root := by
                obtain ⟨k, hk⟩ := mem_reachTree_iff.mp hc
                cases hk with
                | refl => rw [hroot] at hpar; cases hpar
                | step hs hr => rw [hpar] at hs; cases hs; exact mem_reachTree_iff.mpr ⟨_, hr⟩
              have hlat_empty := nextSibling_none_laterSibs_empty (root := root) ops hpar hns
              have hup_c := upPot_step_some ops root hroot hc hpar
              rw [hlat_empty, Finset.sum_empty] at hup_c
              refine ⟨⟨par, .up⟩, by simp [sipserStep, hf, hns, hpar], hparT, ?_⟩
              simp only [eulerPot, hf]
              rw [hup_c]; omega

/-! ## Section 3: Exact Termination, Cardinality Surjection, and Completeness -/

/-- For every `k < 2 * |ReachTree|`, `sipserRunFrom ops ⟨root, .down⟩ k` evaluates to a live
state inside `ReachTree` whose Euler-tour potential equals `2 * |ReachTree| - 1 - k`. -/
theorem sipserRunFrom_exact {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) :
    ∀ k : Nat, k < 2 * (ReachTree ops.step root).card →
      ∃ st : DFSState C,
        sipserRunFrom ops ⟨root, .down⟩ k = some st ∧
        st.cfg ∈ ReachTree ops.step root ∧
        eulerPot ops root hroot st = 2 * (ReachTree ops.step root).card - 1 - k := by
  intro k hk
  induction k with
  | zero =>
      refine ⟨⟨root, .down⟩, rfl, root_mem_reachTree ops.step root, ?_⟩
      simpa using eulerPot_root_down ops root hroot
  | succ k ih =>
      obtain ⟨st, hrun, hmem, hpot⟩ := ih (by omega)
      have hpos : 0 < eulerPot ops root hroot st := by omega
      have hne : st ≠ ⟨root, .up⟩ := by
        intro heq
        subst heq
        rw [eulerPot_root_up] at hpos
        omega
      obtain ⟨st', hstep, hmem', hdec⟩ := eulerPot_step ops root hroot hmem hne
      refine ⟨st', ?_, hmem', by omega⟩
      simp [sipserRunFrom, hrun, hstep]

/-- `sipserRunFrom` reaches `⟨root, .up⟩` at step `2 * |ReachTree| - 1` and terminates (`none`) at
step `2 * |ReachTree|`. -/
theorem sipserRunFrom_none_at_2card {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) :
    sipserRunFrom ops ⟨root, .down⟩ (2 * (ReachTree ops.step root).card - 1) = some ⟨root, .up⟩ ∧
    sipserRunFrom ops ⟨root, .down⟩ (2 * (ReachTree ops.step root).card) = none := by
  have hpos : 1 ≤ (ReachTree ops.step root).card :=
    Finset.card_pos.mpr ⟨root, root_mem_reachTree ops.step root⟩
  obtain ⟨st, hrun, hmem, hpot⟩ :=
    sipserRunFrom_exact ops root hroot (2 * (ReachTree ops.step root).card - 1) (by omega)
  have hz : eulerPot ops root hroot st = 0 := by omega
  have hst : st = ⟨root, .up⟩ := eq_root_up_of_eulerPot_zero ops root hroot hmem hz
  subst hst
  refine ⟨hrun, ?_⟩
  have heq : 2 * (ReachTree ops.step root).card = (2 * (ReachTree ops.step root).card - 1) + 1 := by
    omega
  rw [heq, sipserRunFrom, hrun, Option.bind_some, sipserStep_root_up ops hroot]

/-- Completeness and soundness via cardinality surjection: a configuration `target` appears during the
`2 * |ReachTree|`-step Euler tour iff `target ∈ ReachTree ops.step root`. -/
theorem sipserDFS_visits_exact {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) (target : C) :
    (∃ k < 2 * (ReachTree ops.step root).card, ∃ f : DFSFlag,
      sipserRunFrom ops ⟨root, .down⟩ k = some ⟨target, f⟩) ↔
      target ∈ ReachTree ops.step root := by
  let T := ReachTree ops.step root
  let N := 2 * T.card
  let allStates : Finset (DFSState C) :=
    (T ×ˢ (Finset.univ : Finset DFSFlag)).image fun p => ⟨p.1, p.2⟩
  have hcard_all : allStates.card = N := by
    have hinj : Function.Injective (fun p : C × DFSFlag => (⟨p.1, p.2⟩ : DFSState C)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      cases h; rfl
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
      Finset.card_univ, card_dfsFlag, Nat.mul_comm]
  constructor
  · rintro ⟨k, hk, f, hrun⟩
    obtain ⟨st, hst, hmem, _⟩ := sipserRunFrom_exact ops root hroot k hk
    rw [hst, Option.some.injEq] at hrun
    subst hrun
    exact hmem
  · intro htarget
    let visitFn : Fin N → DFSState C := fun i =>
      (sipserRunFrom ops ⟨root, .down⟩ i.val).getD ⟨root, .down⟩
    have hvisit_spec : ∀ i : Fin N,
        sipserRunFrom ops ⟨root, .down⟩ i.val = some (visitFn i) ∧
        (visitFn i).cfg ∈ T ∧
        eulerPot ops root hroot (visitFn i) = N - 1 - i.val := by
      intro i
      obtain ⟨st, hst, hmem, hpot⟩ := sipserRunFrom_exact ops root hroot i.val i.isLt
      have hv : visitFn i = st := by dsimp [visitFn]; rw [hst]; rfl
      rw [hv]
      exact ⟨hst, hmem, hpot⟩
    have hinj : Function.Injective visitFn := by
      intro i j hij
      have hi := (hvisit_spec i).2.2
      have hj := (hvisit_spec j).2.2
      rw [hij] at hi
      apply Fin.ext
      have hiLt := i.isLt
      have hjLt := j.isLt
      omega
    have himg_sub : Finset.univ.image visitFn ⊆ allStates := by
      intro st hst
      rw [Finset.mem_image] at hst
      obtain ⟨i, _, rfl⟩ := hst
      rw [Finset.mem_image]
      exact ⟨((visitFn i).cfg, (visitFn i).flag),
        Finset.mem_product.mpr ⟨(hvisit_spec i).2.1, Finset.mem_univ _⟩, by cases visitFn i; rfl⟩
    have himg_eq : Finset.univ.image visitFn = allStates := by
      apply Finset.eq_of_subset_of_card_le himg_sub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard_all]
    have ht_in : (⟨target, .down⟩ : DFSState C) ∈ allStates := by
      rw [Finset.mem_image]
      exact ⟨(target, .down), Finset.mem_product.mpr ⟨htarget, Finset.mem_univ _⟩, rfl⟩
    rw [← himg_eq, Finset.mem_image] at ht_in
    obtain ⟨i, _, hi⟩ := ht_in
    refine ⟨i.val, i.isLt, .down, ?_⟩
    have hs := (hvisit_spec i).1
    rw [hi] at hs
    exact hs

private theorem sipserDFSLoop_eq_true_iff {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) (target : Cfg Q Γ x.length s) :
    ∀ (fuel : Nat) (st : DFSState (Cfg Q Γ x.length s)),
      sipserDFSLoop M x s target fuel st = true ↔
        ∃ k ≤ fuel, ∃ st', sipserCfgRunFrom M x s st k = some st' ∧ st'.cfg = target := by
  intro fuel
  induction fuel with
  | zero =>
      intro st
      simp only [sipserDFSLoop, beq_iff_eq]
      constructor
      · intro heq; exact ⟨0, le_rfl, st, rfl, heq⟩
      · rintro ⟨k, hk, st', hrun, hcfg⟩
        have : k = 0 := by omega
        subst this
        cases hrun
        exact hcfg
  | succ fuel ih =>
      intro st
      dsimp only [sipserDFSLoop]
      by_cases ht : st.cfg == target
      · simp only [ht, ↓reduceIte, true_iff]
        exact ⟨0, Nat.zero_le _, st, rfl, beq_iff_eq.mp ht⟩
      · have hne : st.cfg ≠ target := fun h => ht (beq_iff_eq.mpr h)
        simp only [ht, Bool.false_eq_true, ↓reduceIte]
        cases hs : sipserCfgStep M x s st with
        | none =>
            simp only [Bool.false_eq_true, false_iff]
            rintro ⟨k, hk, st', hrun, hcfg⟩
            cases k with
            | zero => cases hrun; exact hne hcfg
            | succ k =>
                have : sipserCfgRunFrom M x s st (k + 1) = none :=
                  sipserCfgRunFrom_none_of_step_none M x s hs k
                rw [this] at hrun; cases hrun
        | some st1 =>
            have hshift : ∀ k, sipserCfgRunFrom M x s st (k + 1) =
                sipserCfgRunFrom M x s st1 k := by
              intro k
              induction k with
              | zero => simp [sipserCfgRunFrom, hs]
              | succ k ihk => rw [sipserCfgRunFrom, ihk]; rfl
            rw [ih st1]
            constructor
            · rintro ⟨k, hk, st', hrun, hcfg⟩
              exact ⟨k + 1, by omega, st', by rw [hshift]; exact hrun, hcfg⟩
            · rintro ⟨k, hk, st', hrun, hcfg⟩
              cases k with
              | zero => cases hrun; exact absurd hcfg hne
              | succ k =>
                  rw [hshift] at hrun
                  exact ⟨k, by omega, st', hrun, hcfg⟩

/-- Exact verification of `sipserDFS`: whenever `stepWithin M x s root = none`, `sipserDFS M x s
root target` terminates within `2 * |ReachTree|` transitions and returns `true` iff `target`
reaches `root` within space `s`. -/
theorem sipserDFS_iff_reaches {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    {root : Cfg Q Γ x.length s} (hroot : stepWithin M x s root = none)
    (target : Cfg Q Γ x.length s) :
    sipserDFS M x s root target = true ↔ Reaches (stepWithin M x s) target root := by
  let ops := stepWithinLocalOps M x s
  have hcard_le : (ReachTree ops.step root).card ≤ cfgCard Q Γ x.length s := by
    rw [← card_cfg Q Γ x.length s]
    exact Finset.card_le_univ _
  have hv := sipserDFS_visits_exact ops root hroot target
  rw [← mem_reachTree_iff]
  unfold sipserDFS
  rw [sipserDFSLoop_eq_true_iff]
  constructor
  · rintro ⟨k, _, st', hrun, rfl⟩
    rw [sipserCfgRunFrom_eq] at hrun
    by_cases hk : k < 2 * (ReachTree ops.step root).card
    · exact hv.mp ⟨k, hk, st'.flag, hrun⟩
    · have hge : 2 * (ReachTree ops.step root).card ≤ k := by omega
      have hnone := (sipserRunFrom_none_at_2card ops root hroot).2
      have hzero : sipserRunFrom ops ⟨root, .down⟩ k = none := by
        have hsum := sipserRunFrom_none_add ops ⟨root, .down⟩ hnone
          (k - 2 * (ReachTree ops.step root).card)
        rwa [Nat.add_sub_of_le hge] at hsum
      rw [hzero] at hrun
      cases hrun
  · intro ht
    obtain ⟨k, hk, f, hrun⟩ := hv.mpr ht
    rw [← sipserCfgRunFrom_eq] at hrun
    exact ⟨k, by omega, ⟨target, f⟩, hrun, rfl⟩

/-- Specialization of `sipserDFS_iff_reaches` to `c_acc` and `Cfg.init` for `normalizeSpaceTM M`. -/
theorem sipserDFS_c_acc_iff {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) :
    sipserDFS (normalizeSpaceTM M) x s (c_acc Q Γ x.length s)
        (Cfg.init (normalizeSpaceTM M) x.length s) = true ↔
      Cfg.init (normalizeSpaceTM M) x.length s ∈ AccTree M x s := by
  rw [sipserDFS_iff_reaches (normalizeSpaceTM M) x s (stepWithin_c_acc M x s)]
  exact mem_reachTree_iff.symm

/-! ## Section 4: Adaptive Iterative Space-Bound Simulation Without Constructibility -/

/-- Phase of Sipser's adaptive iterative space-bound simulator at candidate space bound `s`:
searching backwards from `c_acc`, scanning candidate boundary configurations `b` in `cfgOrder`,
or searching backwards from a fixed boundary configuration `b` (`exceedsAt M x s b = true`). -/
inductive SimPhase (Q Γ : Type) (n s : Nat) where
  -- Backward DFS from the unique normalized accepting configuration `c_acc`.
  | dfsAcc (st : DFSState (Cfg (NormQ Q) (NormΓ Γ) n s))
  -- Lexicographically scanning `Cfg` in `cfgOrder` for a boundary configuration `b`.
  | scanBoundary (b : Cfg (NormQ Q) (NormΓ Γ) n s)
  -- Backward DFS from a boundary configuration `b` seeking `Cfg.init`.
  | dfsBoundary (b : Cfg (NormQ Q) (NormΓ Γ) n s)
      (st : DFSState (Cfg (NormQ Q) (NormΓ Γ) n s))
  deriving DecidableEq

/-- Complete runtime configuration of Sipser's adaptive space-bound simulator. Neither the current
bound `s` nor any transition depends on a precomputed `S(n)` bound or step clock. -/
structure SimCfg (Q Γ : Type) (n : Nat) where
  -- Current trial work-space index `s` (`s + 1` work cells `0..s`).
  s : Nat
  -- Current phase within space bound `s`.
  phase : SimPhase Q Γ n s
  deriving DecidableEq

/-- Outcome of one deterministic transition of the adaptive simulator. -/
inductive SimStepOut (α : Type) where
  -- Continue execution at simulator configuration `sc`.
  | next (sc : α)
  -- Halt with decision `acc : Bool`.
  | halt (acc : Bool)
  deriving DecidableEq, Repr

/-- Initial configuration of the adaptive simulator (`s = 0`, descending from `c_acc`). -/
def SimCfg.init (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n : Nat) : SimCfg Q Γ n :=
  ⟨0, .dfsAcc ⟨c_acc Q Γ n 0, .down⟩⟩

/-- Single deterministic step of Sipser's adaptive simulator on `(M₀, x)`, completely independent
of any external space bound `S`. -/
def simStep {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (sc : SimCfg Q Γ x.length) :
    SimStepOut (SimCfg Q Γ x.length) :=
  let M := normalizeSpaceTM M₀
  let s := sc.s
  let cInit := Cfg.init M x.length s
  match sc.phase with
  | .dfsAcc st =>
      if st.cfg == cInit then .halt true
      else match sipserCfgStep M x s st with
        | some st' => .next ⟨s, .dfsAcc st'⟩
        | none => .next ⟨s, .scanBoundary (minCfg (NormQ Q) (NormΓ Γ) x.length s)⟩
  | .scanBoundary b =>
      if exceedsAt M x s b then .next ⟨s, .dfsBoundary b ⟨b, .down⟩⟩
      else match nextCfg b with
        | some b' => .next ⟨s, .scanBoundary b'⟩
        | none => .halt false
  | .dfsBoundary b st =>
      if st.cfg == cInit then
        .next ⟨s + 1, .dfsAcc ⟨c_acc Q Γ x.length (s + 1), .down⟩⟩
      else match sipserCfgStep M x s st with
        | some st' => .next ⟨s, .dfsBoundary b st'⟩
        | none =>
            match nextCfg b with
            | some b' => .next ⟨s, .scanBoundary b'⟩
            | none => .halt false

/-- Iterate `simStep` for `k` steps starting from an arbitrary configuration `sc`. -/
def simRunFrom {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (sc : SimCfg Q Γ x.length) :
    Nat → SimStepOut (SimCfg Q Γ x.length)
  | 0 => .next sc
  | k + 1 =>
      match simRunFrom M₀ x sc k with
      | .halt acc => .halt acc
      | .next sc' => simStep M₀ x sc'

/-- Canonical `t`-step run of Sipser's adaptive simulator on `(M₀, x)` from `SimCfg.init`. -/
def simRun {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (t : Nat) :
    SimStepOut (SimCfg Q Γ x.length) :=
  simRunFrom M₀ x (SimCfg.init Q Γ x.length) t

private theorem simRunFrom_add {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (sc : SimCfg Q Γ x.length) (a b : Nat) :
    simRunFrom M₀ x sc (a + b) =
      match simRunFrom M₀ x sc a with
      | .halt acc => .halt acc
      | .next sc' => simRunFrom M₀ x sc' b := by
  induction b with
  | zero => simp [simRunFrom]; cases simRunFrom M₀ x sc a <;> rfl
  | succ b ih =>
      rw [Nat.add_succ, simRunFrom, ih]
      cases simRunFrom M₀ x sc a with
      | halt acc => rfl
      | next sc' => simp [simRunFrom]

private theorem simRunFrom_halt_stable {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (sc : SimCfg Q Γ x.length)
    {a : Nat} {acc : Bool} (hh : simRunFrom M₀ x sc a = .halt acc) :
    ∀ k : Nat, simRunFrom M₀ x sc (a + k) = .halt acc := by
  intro k
  rw [simRunFrom_add, hh]

private theorem fullRun_prefix_matches_stepWithin {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool)
    (s : Nat) :
    ∀ t : Nat, (∀ j ≤ t, (M.fullRun x j).spaceUsed ≤ s + 1) →
      ∃ c : Cfg Q Γ x.length s,
        Reaches (stepWithin M x s) (Cfg.init M x.length s) c ∧
        CfgRel M.blank (M.fullRun x t) c := by
  intro t
  induction t with
  | zero => intro _; exact ⟨Cfg.init M x.length s, ⟨0, .refl _⟩, cfgRel_init M x.length s⟩
  | succ t ih =>
      intro hsp
      obtain ⟨c, ⟨k, hk⟩, hrel⟩ := ih fun j hj => hsp j (by omega)
      cases ho : stepOutcomeOfSym M (readInput x c.ihead) c with
      | within c' =>
          have hst := (cfgRel_step M x hrel).1 c' ho
          have hsw : stepWithin M x s c = some c' := by unfold stepWithin; rw [ho]
          exact ⟨c', ⟨k + 1, reachesIn_trans hk (.step hsw (.refl c'))⟩, hst.2⟩
      | halt b =>
          have ⟨_, hf⟩ := (cfgRel_step M x hrel).2.1 b ho
          have hpad : M.fullStepPad x (M.fullRun x t) = M.fullRun x t := by
            unfold SpaceTM.fullStepPad; rw [hf]; rfl
          refine ⟨c, ⟨k, hk⟩, ?_⟩
          rw [SpaceTM.fullRun, hpad]
          exact hrel
      | exceedSpace =>
          exfalso
          have hsp' := (cfgRel_step M x hrel).2.2 ho
          have hbd := hsp (t + 1) le_rfl
          rw [SpaceTM.fullRun] at hbd
          omega

/-- Completeness of boundary detection: if no boundary-exceeding configuration `b`
(`exceedsAt M x s b = true`) is reachable from `Cfg.init M x.length s`, then `M` never exceeds
space `s + 1` on `x` (`M.SpaceBounded s x`). -/
theorem not_reaches_exceedsAt_implies_spaceBounded {Q Γ : Type}
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (hno : ∀ b : Cfg Q Γ x.length s,
      exceedsAt M x s b = true → ¬ Reaches (stepWithin M x s) (Cfg.init M x.length s) b) :
    M.SpaceBounded s x := by
  by_contra hnsb
  classical
  have hex : ∃ t : Nat, s + 2 ≤ (M.fullRun x t).spaceUsed := by
    by_contra hall
    apply hnsb
    intro t
    have : ¬ (s + 2 ≤ (M.fullRun x t).spaceUsed) := fun ht => hall ⟨t, ht⟩
    omega
  let t₀ := Nat.find hex
  have ht₀ : s + 2 ≤ (M.fullRun x t₀).spaceUsed := Nat.find_spec hex
  cases ht0 : t₀ with
  | zero =>
      have h0 : M.fullRun x 0 = FullCfg.init M x.length := rfl
      rw [ht0, h0, FullCfg.init_spaceUsed] at ht₀
      omega
  | succ k =>
      rw [ht0] at ht₀
      have hstep1 : M.fullRun x (k + 1) = M.fullStepPad x (M.fullRun x k) := rfl
      have hprefix : ∀ j ≤ k, (M.fullRun x j).spaceUsed ≤ s + 1 := by
        intro j hj
        have hlt : ¬ (s + 2 ≤ (M.fullRun x j).spaceUsed) := Nat.find_min hex (by omega)
        omega
      obtain ⟨c, hrc, hrel⟩ := fullRun_prefix_matches_stepWithin M x s k hprefix
      cases ho : stepOutcomeOfSym M (readInput x c.ihead) c with
      | exceedSpace =>
          have hex_c : exceedsAt M x s c = true := by unfold exceedsAt; rw [ho]
          exact hno c hex_c hrc
      | halt b =>
          have ⟨_, hf⟩ := (cfgRel_step M x hrel).2.1 b ho
          have hpad : M.fullStepPad x (M.fullRun x k) = M.fullRun x k := by
            unfold SpaceTM.fullStepPad; rw [hf]; rfl
          have hle : (M.fullRun x k).spaceUsed ≤ s + 1 := hprefix k le_rfl
          rw [hstep1, hpad] at ht₀
          omega
      | within c' =>
          have ⟨_, hrel'⟩ := (cfgRel_step M x hrel).1 c' ho
          have hk_sp := hprefix k le_rfl
          have hlen_k : (M.fullRun x k).tape.length ≤ s + 1 := by
            simp only [FullCfg.spaceUsed] at hk_sp; omega
          have hw_k : (M.fullRun x k).whead ≤ s := by
            simp only [FullCfg.spaceUsed] at hk_sp; omega
          have hstep_fc := SpaceTM.fullStepPad_none M x (by
            have hh : M.halt c.state = none := by
              unfold stepOutcomeOfSym at ho
              cases hcst : M.halt c.state with
              | some _ => simp [hcst] at ho
              | none => rfl
            exact hrel.1 ▸ hh)
          have hlen' : (M.fullRun x (k + 1)).tape.length ≤ s + 1 := by
            rw [hstep1, hstep_fc, writeAt_length]; omega
          have hw' : (M.fullRun x (k + 1)).whead ≤ s := by
            rw [hstep1, hrel'.2.2.1]; exact Nat.lt_succ_iff.mp c'.whead.isLt
          have hsp' : (M.fullRun x (k + 1)).spaceUsed ≤ s + 1 := by
            simp only [FullCfg.spaceUsed]; omega
          omega

private def recMax {Q Γ : Type} (M₀ : SpaceTM Q Γ) (x : List Bool) : Nat → Nat
  | 0 => (M₀.fullRun x 0).spaceUsed
  | k + 1 => max (recMax M₀ x k) (M₀.fullRun x (k + 1)).spaceUsed

/-- If `M₀.Accepts x` and `(normalizeSpaceTM M₀).SpaceBounded s x` (at ANY space level `s`), then
`Cfg.init (normalizeSpaceTM M₀) x.length s` reaches `c_acc Q Γ x.length s`. -/
theorem accepts_and_norm_spaceBounded_implies_reaches {Q Γ : Type}
    (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (hacc : M₀.Accepts x) (hnsb : (normalizeSpaceTM M₀).SpaceBounded s x) :
    Reaches (stepWithin (normalizeSpaceTM M₀) x s)
      (Cfg.init (normalizeSpaceTM M₀) x.length s) (c_acc Q Γ x.length s) := by
  classical
  let t₀ := Nat.find hacc
  have ht₀ : M₀.halt (M₀.fullRun x t₀).state = some true := Nat.find_spec hacc
  have hnh : ∀ j < t₀, M₀.halt (M₀.fullRun x j).state = none := by
    intro j hj
    cases hm : M₀.halt (M₀.fullRun x j).state with
    | none => rfl
    | some b =>
        cases b
        · exfalso; exact M₀.accepts_not_reject x hacc ⟨j, hm⟩
        · exfalso; exact Nat.find_min hacc hj hm
  have hrec : ∀ k j : Nat, j ≤ k → (M₀.fullRun x j).spaceUsed ≤ recMax M₀ x k := by
    intro k
    induction k with
    | zero => intro j hj; have h0 : j = 0 := (by omega); subst h0; exact le_rfl
    | succ k ih =>
        intro j hj
        by_cases hjk : j ≤ k
        · exact le_trans (ih j hjk) (le_max_left _ _)
        · have h1 : j = k + 1 := (by omega); subst h1; exact le_max_right _ _
  have hsp : ∀ t : Nat, (∀ j < t, M₀.halt (M₀.fullRun x j).state = none) →
      (M₀.fullRun x t).spaceUsed ≤ recMax M₀ x t₀ + 1 := by
    intro t hj
    have htle : t ≤ t₀ := by
      by_contra hgt
      have := hj t₀ (by omega)
      rw [ht₀] at this
      cases this
    exact le_trans (hrec t₀ t htle) (Nat.le_succ _)
  obtain ⟨u, hst, hi, hw, _, ht, _⟩ :=
    normalizeSpaceTM_accepts_bounded M₀ x (recMax M₀ x t₀) hacc hsp
  obtain ⟨c, hrc, hrel⟩ := fullRun_matches_stepWithin (normalizeSpaceTM M₀) x s hnsb u
  have hc_eq : c = c_acc Q Γ x.length s := by
    have hbl : (normalizeSpaceTM M₀).blank = NormΓ.unvisited := rfl
    refine Cfg.ext ?_ (Fin.ext ?_) (Fin.ext ?_) ?_
    · rw [← hrel.1, hst]; rfl
    · show c.ihead.val = 0; rw [← hrel.2.1, hi]
    · show c.whead.val = 0; rw [← hrel.2.2.1, hw]
    · refine List.ext_getElem (by rw [c.tape_len]; exact (c_acc Q Γ x.length s).tape_len.symm)
        fun i hi1 hi2 => ?_
      have h1 : c.tape.getD i .unvisited = c.tape[i]'hi1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      have h2 : (c_acc Q Γ x.length s).tape.getD i .unvisited =
          (c_acc Q Γ x.length s).tape[i]'hi2 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
      have hrep : (c_acc Q Γ x.length s).tape.getD i .unvisited = .unvisited := by
        dsimp only [c_acc]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      have hrel_t := hrel.2.2.2 i
      rw [hbl] at hrel_t
      rw [← h1, ← hrel_t, ht i, ← hrep, h2]
  rwa [hc_eq] at hrc

-- Helper tracking a single DFS traversal cleanly inside `simRunFrom`.
private theorem simRun_dfsAcc_spec {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat) :
    let M := normalizeSpaceTM M₀
    let cInit := Cfg.init M x.length s
    (∀ (k : Nat) (st : DFSState (Cfg (NormQ Q) (NormΓ Γ) x.length s)),
      (∀ j < k, ∃ st', sipserCfgRunFrom M x s st j = some st' ∧ st'.cfg ≠ cInit) →
      sipserCfgRunFrom M x s st k = none →
      (∃ m ≤ k + 1, simRunFrom M₀ x ⟨s, .dfsAcc st⟩ m = .next ⟨s, .scanBoundary (minCfg _ _ _ _)⟩)) ∧
    (∀ (k : Nat) (st st' : DFSState (Cfg (NormQ Q) (NormΓ Γ) x.length s)),
      sipserCfgRunFrom M x s st k = some st' →
      st'.cfg = cInit →
      ∃ m ≤ k + 1, simRunFrom M₀ x ⟨s, .dfsAcc st⟩ m = .halt true) := by
  intro M cInit
  constructor
  · intro k
    induction k with
    | zero => intro _ _ hnone; cases hnone
    | succ k ih =>
        intro st hno hnone
        have h0 := hno 0 (Nat.zero_lt_succ k)
        rcases h0 with ⟨st0, hst0, hne0⟩
        cases hst0
        have hbeq : (st.cfg == cInit) = false := beq_false_of_ne hne0
        cases hstep : sipserCfgStep M x s st with
        | none =>
            refine ⟨1, by omega, ?_⟩
            dsimp only [simRunFrom, simStep]
            dsimp only [M, cInit] at hbeq hstep
            rw [hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte, hstep]
        | some st1 =>
            have hshift : ∀ j, sipserCfgRunFrom M x s st (j + 1) =
                sipserCfgRunFrom M x s st1 j := by
              intro j; induction j with
              | zero => simp [sipserCfgRunFrom, hstep]
              | succ j ihj => rw [sipserCfgRunFrom, ihj]; rfl
            rw [hshift] at hnone
            obtain ⟨m, hm, hrun⟩ := ih st1 (fun j hj => by
              have := hno (j + 1) (by omega)
              rwa [hshift] at this) hnone
            refine ⟨m + 1, by omega, ?_⟩
            rw [show m + 1 = 1 + m by omega, simRunFrom_add]
            have h1 : simRunFrom M₀ x ⟨s, .dfsAcc st⟩ 1 = .next ⟨s, .dfsAcc st1⟩ := by
              dsimp only [simRunFrom, simStep]
              dsimp only [M, cInit] at hbeq hstep
              rw [hbeq]
              simp only [Bool.false_eq_true, ↓reduceIte, hstep]
            rw [h1]
            exact hrun
  · intro k
    induction k with
    | zero =>
        intro st st' hrun hcfg
        cases hrun
        refine ⟨1, by omega, ?_⟩
        dsimp only [simRunFrom, simStep]
        have hbeq : (st.cfg == cInit) = true := beq_iff_eq.mpr hcfg
        dsimp only [M, cInit] at hbeq
        rw [hbeq]
        rfl
    | succ k ih =>
        intro st st' hrun hcfg
        by_cases heq : st.cfg = cInit
        · refine ⟨1, by omega, ?_⟩
          dsimp only [simRunFrom, simStep]
          have hbeq : (st.cfg == cInit) = true := beq_iff_eq.mpr heq
          dsimp only [M, cInit] at hbeq
          rw [hbeq]
          rfl
        · have hbeq : (st.cfg == cInit) = false := beq_false_of_ne heq
          cases hstep : sipserCfgStep M x s st with
          | none =>
              have : sipserCfgRunFrom M x s st (k + 1) = none :=
                sipserCfgRunFrom_none_of_step_none M x s hstep k
              rw [this] at hrun; cases hrun
          | some st1 =>
              have hshift : ∀ j, sipserCfgRunFrom M x s st (j + 1) =
                  sipserCfgRunFrom M x s st1 j := by
                intro j; induction j with
                | zero => simp [sipserCfgRunFrom, hstep]
                | succ j ihj => rw [sipserCfgRunFrom, ihj]; rfl
              rw [hshift] at hrun
              obtain ⟨m, hm, hres⟩ := ih st1 st' hrun hcfg
              refine ⟨m + 1, by omega, ?_⟩
              rw [show m + 1 = 1 + m by omega, simRunFrom_add]
              have h1 : simRunFrom M₀ x ⟨s, .dfsAcc st⟩ 1 = .next ⟨s, .dfsAcc st1⟩ := by
                dsimp only [simRunFrom, simStep]
                dsimp only [M, cInit] at hbeq hstep
                rw [hbeq]
                simp only [Bool.false_eq_true, ↓reduceIte, hstep]
              rw [h1]
              exact hres

private theorem simRun_dfsBoundary_spec {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat) (b : Cfg (NormQ Q) (NormΓ Γ) x.length s) :
    let M := normalizeSpaceTM M₀
    let cInit := Cfg.init M x.length s
    (∀ (k : Nat) (st : DFSState (Cfg (NormQ Q) (NormΓ Γ) x.length s)),
      (∀ j < k, ∃ st', sipserCfgRunFrom M x s st j = some st' ∧ st'.cfg ≠ cInit) →
      sipserCfgRunFrom M x s st k = none →
      ∃ m ≤ k + 1, simRunFrom M₀ x ⟨s, .dfsBoundary b st⟩ m =
        match nextCfg b with
        | some b' => .next ⟨s, .scanBoundary b'⟩
        | none => .halt false) ∧
    (∀ (k : Nat) (st st' : DFSState (Cfg (NormQ Q) (NormΓ Γ) x.length s)),
      sipserCfgRunFrom M x s st k = some st' →
      st'.cfg = cInit →
      ∃ m ≤ k + 1, simRunFrom M₀ x ⟨s, .dfsBoundary b st⟩ m =
        .next ⟨s + 1, .dfsAcc ⟨c_acc Q Γ x.length (s + 1), .down⟩⟩) := by
  intro M cInit
  constructor
  · intro k
    induction k with
    | zero => intro _ _ hnone; cases hnone
    | succ k ih =>
        intro st hno hnone
        have h0 := hno 0 (Nat.zero_lt_succ k)
        rcases h0 with ⟨st0, hst0, hne0⟩
        cases hst0
        have hbeq : (st.cfg == cInit) = false := beq_false_of_ne hne0
        cases hstep : sipserCfgStep M x s st with
        | none =>
            refine ⟨1, by omega, ?_⟩
            dsimp only [simRunFrom, simStep]
            dsimp only [M, cInit] at hbeq hstep
            rw [hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte, hstep]
            cases nextCfg b <;> rfl
        | some st1 =>
            have hshift : ∀ j, sipserCfgRunFrom M x s st (j + 1) =
                sipserCfgRunFrom M x s st1 j := by
              intro j; induction j with
              | zero => simp [sipserCfgRunFrom, hstep]
              | succ j ihj => rw [sipserCfgRunFrom, ihj]; rfl
            rw [hshift] at hnone
            obtain ⟨m, hm, hrun⟩ := ih st1 (fun j hj => by
              have := hno (j + 1) (by omega)
              rwa [hshift] at this) hnone
            refine ⟨m + 1, by omega, ?_⟩
            rw [show m + 1 = 1 + m by omega, simRunFrom_add]
            have h1 : simRunFrom M₀ x ⟨s, .dfsBoundary b st⟩ 1 = .next ⟨s, .dfsBoundary b st1⟩ := by
              dsimp only [simRunFrom, simStep]
              dsimp only [M, cInit] at hbeq hstep
              rw [hbeq]
              simp only [Bool.false_eq_true, ↓reduceIte, hstep]
            rw [h1]
            exact hrun
  · intro k
    induction k with
    | zero =>
        intro st st' hrun hcfg
        cases hrun
        refine ⟨1, by omega, ?_⟩
        dsimp only [simRunFrom, simStep]
        have hbeq : (st.cfg == cInit) = true := beq_iff_eq.mpr hcfg
        dsimp only [M, cInit] at hbeq
        rw [hbeq]
        rfl
    | succ k ih =>
        intro st st' hrun hcfg
        by_cases heq : st.cfg = cInit
        · refine ⟨1, by omega, ?_⟩
          dsimp only [simRunFrom, simStep]
          have hbeq : (st.cfg == cInit) = true := beq_iff_eq.mpr heq
          dsimp only [M, cInit] at hbeq
          rw [hbeq]
          rfl
        · have hbeq : (st.cfg == cInit) = false := beq_false_of_ne heq
          cases hstep : sipserCfgStep M x s st with
          | none =>
              have : sipserCfgRunFrom M x s st (k + 1) = none :=
                sipserCfgRunFrom_none_of_step_none M x s hstep k
              rw [this] at hrun; cases hrun
          | some st1 =>
              have hshift : ∀ j, sipserCfgRunFrom M x s st (j + 1) =
                  sipserCfgRunFrom M x s st1 j := by
                intro j; induction j with
                | zero => simp [sipserCfgRunFrom, hstep]
                | succ j ihj => rw [sipserCfgRunFrom, ihj]; rfl
              rw [hshift] at hrun
              obtain ⟨m, hm, hres⟩ := ih st1 st' hrun hcfg
              refine ⟨m + 1, by omega, ?_⟩
              rw [show m + 1 = 1 + m by omega, simRunFrom_add]
              have h1 : simRunFrom M₀ x ⟨s, .dfsBoundary b st⟩ 1 = .next ⟨s, .dfsBoundary b st1⟩ := by
                dsimp only [simRunFrom, simStep]
                dsimp only [M, cInit] at hbeq hstep
                rw [hbeq]
                simp only [Bool.false_eq_true, ↓reduceIte, hstep]
              rw [h1]
              exact hres

private theorem simRun_dfs_outcome_of_root {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    {root : Cfg (NormQ Q) (NormΓ Γ) x.length s}
    (hroot : stepWithin (normalizeSpaceTM M₀) x s root = none) :
    let M := normalizeSpaceTM M₀
    let cInit := Cfg.init M x.length s
    let ops := stepWithinLocalOps M x s
    (Reaches (stepWithin M x s) cInit root →
      ∃ k < 2 * (ReachTree ops.step root).card, ∃ st',
        sipserCfgRunFrom M x s ⟨root, .down⟩ k = some st' ∧ st'.cfg = cInit) ∧
    (¬ Reaches (stepWithin M x s) cInit root →
      (∀ j < 2 * (ReachTree ops.step root).card,
        ∃ st', sipserCfgRunFrom M x s ⟨root, .down⟩ j = some st' ∧ st'.cfg ≠ cInit) ∧
      sipserCfgRunFrom M x s ⟨root, .down⟩ (2 * (ReachTree ops.step root).card) = none) := by
  intro M cInit ops
  have hv := sipserDFS_visits_exact ops root hroot cInit
  have h2 := sipserRunFrom_none_at_2card ops root hroot
  constructor
  · intro hr
    obtain ⟨k, hk, f, hrun⟩ := hv.mpr (mem_reachTree_iff.mpr hr)
    rw [← sipserCfgRunFrom_eq] at hrun
    exact ⟨k, hk, ⟨cInit, f⟩, hrun, rfl⟩
  · intro hnr
    refine ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨st, hst, _⟩ := sipserRunFrom_exact ops root hroot j hj
      rw [← sipserCfgRunFrom_eq] at hst
      refine ⟨st, hst, fun hcfg => hnr (mem_reachTree_iff.mp (hv.mp ⟨j, hj, st.flag, ?_⟩))⟩
      rw [← sipserCfgRunFrom_eq, hst]; cases st; simp_all
    · rw [sipserCfgRunFrom_eq]; exact h2.2

private theorem simRun_scanBoundary_outcome {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat) :
    ∀ (m : Nat) (b : Cfg (NormQ Q) (NormΓ Γ) x.length s),
      cfgCard (NormQ Q) (NormΓ Γ) x.length s - cfgRank b = m →
      let M := normalizeSpaceTM M₀
      let cInit := Cfg.init M x.length s
      ((∃ b', b ≤ b' ∧ exceedsAt M x s b' = true ∧ Reaches (stepWithin M x s) cInit b') →
        ∃ t : Nat, simRunFrom M₀ x ⟨s, .scanBoundary b⟩ t =
          .next ⟨s + 1, .dfsAcc ⟨c_acc Q Γ x.length (s + 1), .down⟩⟩) ∧
      ((∀ b', b ≤ b' → exceedsAt M x s b' = true → ¬ Reaches (stepWithin M x s) cInit b') →
        ∃ t : Nat, simRunFrom M₀ x ⟨s, .scanBoundary b⟩ t = .halt false) := by
  intro m
  induction m with
  | zero =>
      intro b hm
      have := cfgRank_lt b
      omega
  | succ m ih =>
      intro b hm
      let M := normalizeSpaceTM M₀
      let cInit := Cfg.init M x.length s
      constructor
      · intro hex
        by_cases hbx : exceedsAt M x s b = true
        · have hroot : stepWithin M x s b = none := stepWithin_none_of_exceedsAt hbx
          have hout := simRun_dfs_outcome_of_root M₀ x s hroot
          by_cases hreach : Reaches (stepWithin M x s) cInit b
          · obtain ⟨k, _, st', hrun, hcfg⟩ := hout.1 hreach
            obtain ⟨d, _, hd⟩ := (simRun_dfsBoundary_spec M₀ x s b).2 k ⟨b, .down⟩ st' hrun hcfg
            refine ⟨1 + d, ?_⟩
            rw [simRunFrom_add]
            have h1 : simRunFrom M₀ x ⟨s, .scanBoundary b⟩ 1 = .next ⟨s, .dfsBoundary b ⟨b, .down⟩⟩ := by
              simp [simRunFrom, simStep, M, hbx]
            rw [h1]
            exact hd
          · obtain ⟨hno, hnone⟩ := hout.2 hreach
            obtain ⟨d, _, hd⟩ := (simRun_dfsBoundary_spec M₀ x s b).1
              (2 * (ReachTree (stepWithinLocalOps M x s).step b).card) ⟨b, .down⟩ hno hnone
            cases hn : nextCfg b with
            | none =>
                exfalso
                obtain ⟨b', hbb', hbx', hr'⟩ := hex
                have hmax := (nextCfg_none_iff b).mp hn
                have hlt := cfgRank_lt b'
                have hle : cfgRank b ≤ cfgRank b' := hbb'
                have hb_eq : b = b' := cfgRank_inj (by omega)
                subst hb_eq
                exact hreach hr'
            | some b' =>
                have hr := nextCfg_rank_some hn
                have hlt := cfgRank_lt b'
                have hm' : cfgCard (NormQ Q) (NormΓ Γ) x.length s - cfgRank b' = m := by omega
                have hex' : ∃ b'', b' ≤ b'' ∧ exceedsAt M x s b'' = true ∧
                    Reaches (stepWithin M x s) cInit b'' := by
                  obtain ⟨b'', hbb'', hbx'', hr''⟩ := hex
                  have hne : b'' ≠ b := fun h => by subst h; exact hreach hr''
                  have hle : cfgRank b ≤ cfgRank b'' := hbb''
                  have hgt : cfgRank b < cfgRank b'' :=
                    Nat.lt_of_le_of_ne hle (fun h => hne (cfgRank_inj h).symm)
                  exact ⟨b'', show cfgRank b' ≤ cfgRank b'' by omega, hbx'', hr''⟩
                obtain ⟨t', ht'⟩ := (ih b' hm').1 hex'
                refine ⟨1 + d + t', ?_⟩
                rw [simRunFrom_add, simRunFrom_add]
                have h1 : simRunFrom M₀ x ⟨s, .scanBoundary b⟩ 1 =
                    .next ⟨s, .dfsBoundary b ⟨b, .down⟩⟩ := by
                  dsimp only [simRunFrom, simStep]
                  have : exceedsAt (normalizeSpaceTM M₀) x s b = true := hbx
                  rw [this]
                  rfl
                rw [h1]
                dsimp only
                rw [hd, hn]
                exact ht'
        · have hbf : exceedsAt M x s b = false := Bool.eq_false_iff.mpr hbx
          cases hn : nextCfg b with
          | none =>
              exfalso
              obtain ⟨b', hbb', hbx', _⟩ := hex
              have hmax := (nextCfg_none_iff b).mp hn
              have hlt := cfgRank_lt b'
              have hle : cfgRank b ≤ cfgRank b' := hbb'
              have hb_eq : b = b' := cfgRank_inj (by omega)
              subst hb_eq
              dsimp only [M] at hbf
              rw [hbx'] at hbf
              cases hbf
          | some b' =>
              have hr := nextCfg_rank_some hn
              have hlt := cfgRank_lt b'
              have hm' : cfgCard (NormQ Q) (NormΓ Γ) x.length s - cfgRank b' = m := by omega
              have hex' : ∃ b'', b' ≤ b'' ∧ exceedsAt M x s b'' = true ∧
                  Reaches (stepWithin M x s) cInit b'' := by
                obtain ⟨b'', hbb'', hbx'', hr''⟩ := hex
                have hne : b'' ≠ b := fun h => by
                  subst h
                  dsimp only [M] at hbf
                  rw [hbx''] at hbf
                  cases hbf
                have hle : cfgRank b ≤ cfgRank b'' := hbb''
                have hgt : cfgRank b < cfgRank b'' :=
                  Nat.lt_of_le_of_ne hle (fun h => hne (cfgRank_inj h).symm)
                exact ⟨b'', show cfgRank b' ≤ cfgRank b'' by omega, hbx'', hr''⟩
              obtain ⟨t', ht'⟩ := (ih b' hm').1 hex'
              refine ⟨1 + t', ?_⟩
              rw [simRunFrom_add]
              have h1 : simRunFrom M₀ x ⟨s, .scanBoundary b⟩ 1 = .next ⟨s, .scanBoundary b'⟩ := by
                dsimp only [simRunFrom, simStep]
                have : exceedsAt (normalizeSpaceTM M₀) x s b = false := hbf
                rw [this]
                simp only [Bool.false_eq_true, ↓reduceIte, hn]
              rw [h1]
              exact ht'
      · intro hno_ex
        by_cases hbx : exceedsAt M x s b = true
        · have hroot : stepWithin M x s b = none := stepWithin_none_of_exceedsAt hbx
          have hout := simRun_dfs_outcome_of_root M₀ x s hroot
          have hnr : ¬ Reaches (stepWithin M x s) cInit b := hno_ex b le_rfl hbx
          obtain ⟨hno, hnone⟩ := hout.2 hnr
          obtain ⟨d, _, hd⟩ := (simRun_dfsBoundary_spec M₀ x s b).1
            (2 * (ReachTree (stepWithinLocalOps M x s).step b).card) ⟨b, .down⟩ hno hnone
          cases hn : nextCfg b with
          | none =>
              refine ⟨1 + d, ?_⟩
              rw [simRunFrom_add]
              have h1 : simRunFrom M₀ x ⟨s, .scanBoundary b⟩ 1 = .next ⟨s, .dfsBoundary b ⟨b, .down⟩⟩ := by
                dsimp only [simRunFrom, simStep]
                have : exceedsAt (normalizeSpaceTM M₀) x s b = true := hbx
                rw [this]
                rfl
              rw [h1]
              dsimp only
              rw [hd, hn]
          | some b' =>
              have hr := nextCfg_rank_some hn
              have hlt := cfgRank_lt b'
              have hm' : cfgCard (NormQ Q) (NormΓ Γ) x.length s - cfgRank b' = m := by omega
              have hno' : ∀ b'', b' ≤ b'' → exceedsAt M x s b'' = true →
                  ¬ Reaches (stepWithin M x s) cInit b'' := by
                intro b'' hb'' hbx''
                exact hno_ex b'' (le_trans (show cfgRank b ≤ cfgRank b' by omega) hb'') hbx''
              obtain ⟨t', ht'⟩ := (ih b' hm').2 hno'
              refine ⟨1 + d + t', ?_⟩
              rw [simRunFrom_add, simRunFrom_add]
              have h1 : simRunFrom M₀ x ⟨s, .scanBoundary b⟩ 1 = .next ⟨s, .dfsBoundary b ⟨b, .down⟩⟩ := by
                dsimp only [simRunFrom, simStep]
                have : exceedsAt (normalizeSpaceTM M₀) x s b = true := hbx
                rw [this]
                rfl
              rw [h1]
              dsimp only
              rw [hd, hn]
              exact ht'
        · have hbf : exceedsAt M x s b = false := Bool.eq_false_iff.mpr hbx
          cases hn : nextCfg b with
          | none =>
              refine ⟨1, ?_⟩
              dsimp only [simRunFrom, simStep]
              have : exceedsAt (normalizeSpaceTM M₀) x s b = false := hbf
              rw [this]
              simp only [Bool.false_eq_true, ↓reduceIte, hn]
          | some b' =>
              have hr := nextCfg_rank_some hn
              have hlt := cfgRank_lt b'
              have hm' : cfgCard (NormQ Q) (NormΓ Γ) x.length s - cfgRank b' = m := by omega
              have hno' : ∀ b'', b' ≤ b'' → exceedsAt M x s b'' = true →
                  ¬ Reaches (stepWithin M x s) cInit b'' := by
                intro b'' hb'' hbx''
                exact hno_ex b'' (le_trans (show cfgRank b ≤ cfgRank b' by omega) hb'') hbx''
              obtain ⟨t', ht'⟩ := (ih b' hm').2 hno'
              refine ⟨1 + t', ?_⟩
              rw [simRunFrom_add]
              have h1 : simRunFrom M₀ x ⟨s, .scanBoundary b⟩ 1 = .next ⟨s, .scanBoundary b'⟩ := by
                dsimp only [simRunFrom, simStep]
                have : exceedsAt (normalizeSpaceTM M₀) x s b = false := hbf
                rw [this]
                simp only [Bool.false_eq_true, ↓reduceIte, hn]
              rw [h1]
              exact ht'

/-- Exact level-by-level outcome of Sipser's adaptive simulator starting at level `s`:
1. If `M` accepts within `s + 1` work cells, it halts with `.halt true`.
2. Otherwise, if any boundary-exceeding configuration is reachable, it advances cleanly to `s + 1`.
3. Otherwise, `M` is space-`s` bounded and rejects `x`, and the simulator halts with `.halt false`. -/
theorem simLevel_outcome {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat) :
    let sc_s : SimCfg Q Γ x.length := ⟨s, .dfsAcc ⟨c_acc Q Γ x.length s, .down⟩⟩
    let M := normalizeSpaceTM M₀
    let cInit := Cfg.init M x.length s
    (Reaches (stepWithin M x s) cInit (c_acc Q Γ x.length s) →
      M₀.Accepts x ∧ ∃ k : Nat, simRunFrom M₀ x sc_s k = .halt true) ∧
    (¬ Reaches (stepWithin M x s) cInit (c_acc Q Γ x.length s) →
      (∃ b, exceedsAt M x s b = true ∧ Reaches (stepWithin M x s) cInit b) →
        ∃ k : Nat, simRunFrom M₀ x sc_s k =
          .next ⟨s + 1, .dfsAcc ⟨c_acc Q Γ x.length (s + 1), .down⟩⟩) ∧
    (¬ Reaches (stepWithin M x s) cInit (c_acc Q Γ x.length s) →
      (∀ b, exceedsAt M x s b = true → ¬ Reaches (stepWithin M x s) cInit b) →
        ¬ M₀.Accepts x ∧ M.SpaceBounded s x ∧
          ∃ k : Nat, simRunFrom M₀ x sc_s k = .halt false) := by
  intro sc_s M cInit
  have hout := simRun_dfs_outcome_of_root M₀ x s (stepWithin_c_acc M₀ x s)
  have hscan := simRun_scanBoundary_outcome M₀ x s
    (cfgCard (NormQ Q) (NormΓ Γ) x.length s - cfgRank (minCfg (NormQ Q) (NormΓ Γ) x.length s))
    (minCfg (NormQ Q) (NormΓ Γ) x.length s) rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    refine ⟨reaches_c_acc_implies_accepts M₀ x s hr, ?_⟩
    obtain ⟨k, _, st', hrun, hcfg⟩ := hout.1 hr
    obtain ⟨m, _, hm⟩ := (simRun_dfsAcc_spec M₀ x s).2 k ⟨c_acc Q Γ x.length s, .down⟩ st' hrun hcfg
    exact ⟨m, hm⟩
  · intro hnr ⟨b, hbx, hrb⟩
    obtain ⟨hno, hnone⟩ := hout.2 hnr
    obtain ⟨m1, _, hm1⟩ := (simRun_dfsAcc_spec M₀ x s).1
      (2 * (ReachTree (stepWithinLocalOps M x s).step (c_acc Q Γ x.length s)).card)
      ⟨c_acc Q Γ x.length s, .down⟩ hno hnone
    obtain ⟨m2, hm2⟩ := hscan.1 ⟨b, minCfg_le b, hbx, hrb⟩
    refine ⟨m1 + m2, ?_⟩
    rw [simRunFrom_add, hm1]
    exact hm2
  · intro hnr hno_ex
    have hnsb : M.SpaceBounded s x := not_reaches_exceedsAt_implies_spaceBounded M x s hno_ex
    have hna : ¬ M₀.Accepts x := fun ha =>
      hnr (accepts_and_norm_spaceBounded_implies_reaches M₀ x s ha hnsb)
    refine ⟨hna, hnsb, ?_⟩
    obtain ⟨hno, hnone⟩ := hout.2 hnr
    obtain ⟨m1, _, hm1⟩ := (simRun_dfsAcc_spec M₀ x s).1
      (2 * (ReachTree (stepWithinLocalOps M x s).step (c_acc Q Γ x.length s)).card)
      ⟨c_acc Q Γ x.length s, .down⟩ hno hnone
    obtain ⟨m2, hm2⟩ := hscan.2 fun b' _ => hno_ex b'
    refine ⟨m1 + m2, ?_⟩
    rw [simRunFrom_add, hm1]
    exact hm2

private theorem simRun_level_reach_or_halt {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) :
    ∀ s : Nat,
      (∃ t b, simRun M₀ x t = .halt b) ∨
      (∃ t, simRun M₀ x t = .next ⟨s, .dfsAcc ⟨c_acc Q Γ x.length s, .down⟩⟩) := by
  intro s
  induction s with
  | zero => exact Or.inr ⟨0, rfl⟩
  | succ s ih =>
      rcases ih with hhalt | ⟨t, ht⟩
      · exact Or.inl hhalt
      · by_cases hacc : Reaches (stepWithin (normalizeSpaceTM M₀) x s)
            (Cfg.init (normalizeSpaceTM M₀) x.length s) (c_acc Q Γ x.length s)
        · obtain ⟨_, k, hk⟩ := (simLevel_outcome M₀ x s).1 hacc
          exact Or.inl ⟨t + k, true, by rw [simRun, simRunFrom_add, ← simRun, ht]; exact hk⟩
        · by_cases hex : ∃ b, exceedsAt (normalizeSpaceTM M₀) x s b = true ∧
              Reaches (stepWithin (normalizeSpaceTM M₀) x s)
                (Cfg.init (normalizeSpaceTM M₀) x.length s) b
          · obtain ⟨k, hk⟩ := (simLevel_outcome M₀ x s).2.1 hacc hex
            exact Or.inr ⟨t + k, by rw [simRun, simRunFrom_add, ← simRun, ht]; exact hk⟩
          · have hno : ∀ b, exceedsAt (normalizeSpaceTM M₀) x s b = true →
                ¬ Reaches (stepWithin (normalizeSpaceTM M₀) x s)
                  (Cfg.init (normalizeSpaceTM M₀) x.length s) b := fun b hbx hr => hex ⟨b, hbx, hr⟩
            obtain ⟨_, _, k, hk⟩ := (simLevel_outcome M₀ x s).2.2 hacc hno
            exact Or.inl ⟨t + k, false, by rw [simRun, simRunFrom_add, ← simRun, ht]; exact hk⟩

private theorem simRun_halt_from_level_sound {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) :
    ∀ (s k : Nat) (b : Bool),
      simRunFrom M₀ x ⟨s, .dfsAcc ⟨c_acc Q Γ x.length s, .down⟩⟩ k = .halt b →
      (b = true ↔ M₀.Accepts x) := by
  intro s k
  induction k using Nat.strong_induction_on generalizing s with
  | _ k ih =>
      intro b hhalt
      by_cases hacc : Reaches (stepWithin (normalizeSpaceTM M₀) x s)
          (Cfg.init (normalizeSpaceTM M₀) x.length s) (c_acc Q Γ x.length s)
      · obtain ⟨haccM, m, hm⟩ := (simLevel_outcome M₀ x s).1 hacc
        have hcmp : b = true := by
          rcases le_or_gt k m with hle | hgt
          · have heq := simRunFrom_halt_stable M₀ x ⟨s, .dfsAcc ⟨c_acc Q Γ x.length s, .down⟩⟩
              hhalt (m - k)
            rw [Nat.add_sub_of_le hle, hm] at heq; cases heq; rfl
          · have heq := simRunFrom_halt_stable M₀ x ⟨s, .dfsAcc ⟨c_acc Q Γ x.length s, .down⟩⟩
              hm (k - m)
            rw [Nat.add_sub_of_le hgt.le, hhalt] at heq; cases heq; rfl
        exact ⟨fun _ => haccM, fun _ => hcmp⟩
      · by_cases hex : ∃ b₀, exceedsAt (normalizeSpaceTM M₀) x s b₀ = true ∧
            Reaches (stepWithin (normalizeSpaceTM M₀) x s)
              (Cfg.init (normalizeSpaceTM M₀) x.length s) b₀
        · obtain ⟨m, hm⟩ := (simLevel_outcome M₀ x s).2.1 hacc hex
          have hmpos : 1 ≤ m := by
            by_contra h0
            have : m = 0 := by omega
            subst this; cases hm
          have hgt : m ≤ k := by
            by_contra hlt
            have hle : k ≤ m := by omega
            have hstab := simRunFrom_halt_stable M₀ x ⟨s, .dfsAcc ⟨c_acc Q Γ x.length s, .down⟩⟩
              hhalt (m - k)
            rw [Nat.add_sub_of_le hle, hm] at hstab
            cases hstab
          have hsub : k = m + (k - m) := by omega
          rw [hsub, simRunFrom_add, hm] at hhalt
          exact ih (k - m) (by omega) (s + 1) b hhalt
        · have hno : ∀ b₀, exceedsAt (normalizeSpaceTM M₀) x s b₀ = true →
              ¬ Reaches (stepWithin (normalizeSpaceTM M₀) x s)
                (Cfg.init (normalizeSpaceTM M₀) x.length s) b₀ := fun b₀ hbx hr => hex ⟨b₀, hbx, hr⟩
          obtain ⟨hnaM, _, m, hm⟩ := (simLevel_outcome M₀ x s).2.2 hacc hno
          have hcmp : b = false := by
            rcases le_or_gt k m with hle | hgt
            · have heq := simRunFrom_halt_stable M₀ x ⟨s, .dfsAcc ⟨c_acc Q Γ x.length s, .down⟩⟩
                hhalt (m - k)
              rw [Nat.add_sub_of_le hle, hm] at heq; cases heq; rfl
            · have heq := simRunFrom_halt_stable M₀ x ⟨s, .dfsAcc ⟨c_acc Q Γ x.length s, .down⟩⟩
                hm (k - m)
              rw [Nat.add_sub_of_le hgt.le, hhalt] at heq; cases heq; rfl
          exact ⟨(fun hb => by subst hb; cases hcmp), fun ha => absurd ha hnaM⟩

/-- Unconditional correctness and termination of Sipser's adaptive space-bound simulator for ANY
space bound `S` (no space-constructibility assumption required): if `M₀.SpaceBounded S x`, then
`simRun M₀ x` reaches `.halt b` in finite time with `b = true ↔ M₀.Accepts x`, and never opens any
level `s > S + 2`. -/
theorem sipserAdaptiveSim_correct {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (S : Nat) (x : List Bool) (hsb : M₀.SpaceBounded S x) :
    (∃ t : Nat, ∃ b : Bool, simRun M₀ x t = .halt b ∧ (b = true ↔ M₀.Accepts x)) ∧
    (∀ (t : Nat) (b : Bool), simRun M₀ x t = .halt b → (b = true ↔ M₀.Accepts x)) := by
  have hsound : ∀ (t : Nat) (b : Bool), simRun M₀ x t = .halt b → (b = true ↔ M₀.Accepts x) :=
    fun t b ht => simRun_halt_from_level_sound M₀ x 0 t b ht
  refine ⟨?_, fun t b => hsound t b⟩
  · have hnsb : (normalizeSpaceTM M₀).SpaceBounded (S + 2) x :=
      normalizeSpaceTM_spaceBounded M₀ S x hsb
    rcases simRun_level_reach_or_halt M₀ x (S + 2) with ⟨t, b, hb⟩ | ⟨t, ht⟩
    · exact ⟨t, b, hb, hsound t b hb⟩
    · by_cases hacc : Reaches (stepWithin (normalizeSpaceTM M₀) x (S + 2))
          (Cfg.init (normalizeSpaceTM M₀) x.length (S + 2)) (c_acc Q Γ x.length (S + 2))
      · obtain ⟨_, k, hk⟩ := (simLevel_outcome M₀ x (S + 2)).1 hacc
        have hh : simRun M₀ x (t + k) = .halt true := by
          rw [simRun, simRunFrom_add, ← simRun, ht]; exact hk
        exact ⟨t + k, true, hh, hsound (t + k) true hh⟩
      · have hno : ∀ b₀, exceedsAt (normalizeSpaceTM M₀) x (S + 2) b₀ = true →
            ¬ Reaches (stepWithin (normalizeSpaceTM M₀) x (S + 2))
              (Cfg.init (normalizeSpaceTM M₀) x.length (S + 2)) b₀ := fun b₀ hbx hr =>
          reaches_exceedsAt_implies_not_spaceBounded (normalizeSpaceTM M₀) x (S + 2) hr hbx hnsb
        obtain ⟨_, _, k, hk⟩ := (simLevel_outcome M₀ x (S + 2)).2.2 hacc hno
        have hh : simRun M₀ x (t + k) = .halt false := by
          rw [simRun, simRunFrom_add, ← simRun, ht]; exact hk
        exact ⟨t + k, false, hh, hsound (t + k) false hh⟩

end PNP.Sipser80BackwardDFSCore

