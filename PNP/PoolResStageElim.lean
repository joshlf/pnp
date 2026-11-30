/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BoundedDepthFregeAndInterpolation
import PNP.BussFregePHPPolyProof
import PNP.TC0FregeParitySim
import PNP.RegularResAndROBP
import PNP.OrderingPrincipleSeparation
import PNP.RegularVsDAGResolution
import PNP.PoolResolutionCore

/-!
# Ordered Stage Elimination and Collision Detection for Pool Resolution

This module implements the ordered regular sub-derivation `P_π` (`buildPPi`) and guard-variable
collision detector (`findCollision`) for the polynomial-size `PoolResProof (ajpuGtCNF k)`
construction separating pool resolution from regular resolution (Bonet–Buss–Johannsen 2014).

* `canonTriples` and `distinctTriples`: enumerated 3-cycle and transitivity triples with explicit
  `|canonTriples k| ≤ (ajpuN k)^3 / 3` and `|distinctTriples k| ≤ (ajpuN k)^3` bounds.
* `resolveOnPivot` and `PoolState`: `PoolBuilder` resolution wrappers and pool-memoization state
  tracking cached 3-cycle and transitivity lemmas.
* `OrdPoolInv`, `findCollision`, and `buildPPi`: ordered partial-assignment state invariant,
  `(γ)`/`(β)` collision detection, and the `O(N^3)` stage-elimination derivation `buildPPi`.

All definitions and theorems are constructive up to standard Lean axioms (`0` `sorry`).
-/

namespace PNP.PoolResStageElim

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RegularResAndROBP hiding treeResSystem
open PNP.OrderingPrincipleSeparation
open PNP.RegularVsDAGResolution
open PNP.BussFregePHP (PSimulates cnfSize exp_dominates_poly)
open PNP.PoolResolution

/-! ## Section 1: Canonical Triples, Clause Subsets, and `resolveOnPivot` -/

/-- Unguarded 3-cycle clause `¬x_{a,b} ∨ ¬x_{b,c} ∨ ¬x_{c,a}` over `N^2` variables. -/
def cycClause (N : Nat) (a b c : Fin N) : Clause (N * N) :=
  [⟨gtVar N a b, false⟩, ⟨gtVar N b c, false⟩, ⟨gtVar N c a, false⟩]

/-- Canonical cyclic triple properties: minimal index ordering and literal equivalence on `cycClause`. -/
theorem canonCyclicTriple_props {n : Nat} {i j l : Fin n}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    let abc := canonCyclicTriple i j l
    abc.1.val < abc.2.1.val ∧ abc.1.val < abc.2.2.val ∧ abc.2.1 ≠ abc.2.2 ∧
    (∀ lt : Lit (n * n),
      lt ∈ cycClause n abc.1 abc.2.1 abc.2.2 ↔
      lt ∈ cycClause n i j l) := by
  have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hjlv : j.val ≠ l.val := fun h => hjl (Fin.ext h)
  have hilv : i.val ≠ l.val := fun h => hil (Fin.ext h)
  dsimp only [canonCyclicTriple, cycClause]
  split
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1, h1.2, hjl, fun _ => Iff.rfl⟩
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h1
    split
    · rename_i h2
      have hji : j.val < i.val := by
        by_cases hij_lt : i.val < j.val
        · have : ¬(i.val < l.val) := h1 hij_lt
          omega
        · omega
      refine ⟨h2, hji, hil.symm, fun lt => ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      tauto
    · rename_i h2
      have hli : l.val < i.val := by omega
      have hlj : l.val < j.val := by omega
      refine ⟨hli, hlj, hij, fun lt => ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      tauto

/-- Compute the standard or degenerate resolvent of `cL` (positive pivot) and `cR` (negative pivot) on `v`. -/
def resolveClause {n : Nat} (cL cR : Clause n) (v : Fin n) : Clause n :=
  if ⟨v, true⟩ ∈ cL then
    if ⟨v, false⟩ ∈ cR then
      cL.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
        cR.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
    else cR
  else cL

/-- Validity of `resolveClause` as a `poolStepValid` step in a clause list. -/
theorem resolveClause_valid {n : Nat} (cnf : CNF n) (clauses : List (Clause n))
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool)
    (hL : iL < clauses.length) (hR : iR < clauses.length) :
    poolStepValid cnf clauses
      (.resolve v iL iR leftFirst (resolveClause (clauses.getD iL []) (clauses.getD iR []) v)) =
      true := by
  dsimp only [resolveClause]
  split
  · rename_i hpL
    split
    · rename_i hpR
      exact poolStepValid_std_of_mem cnf clauses v iL iR leftFirst _ hL hR hpL hpR
        (fun lt hlt => by
          by_cases hltv : lt = ⟨v, true⟩
          · exact Or.inl hltv
          · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true hltv⟩)))
        (fun lt hlt => by
          by_cases hltv : lt = ⟨v, false⟩
          · exact Or.inl hltv
          · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true hltv⟩)))
    · rename_i hnpR
      exact poolStepValid_degR_of_mem cnf clauses v iL iR leftFirst _ hL hR hnpR (fun _ h => h)
  · rename_i hnpL
    exact poolStepValid_degL_of_mem cnf clauses v iL iR leftFirst _ hL hR hnpL (fun _ h => h)

/-- Append a standard or degenerate resolution node on pivot `v` to a `PoolBuilder`. -/
def resolveOnPivot {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool)
    (hL : iL < b.nodes.length) (hR : iR < b.nodes.length) : PoolBuilder cnf :=
  let c := resolveClause (b.clauses.getD iL []) (b.clauses.getD iR []) v
  b.pushResolve v iL iR leftFirst c
    (resolveClause_valid cnf b.clauses v iL iR leftFirst
      (by rw [← b.len_eq]; exact hL) (by rw [← b.len_eq]; exact hR))

/-- Extending property for `resolveOnPivot`. -/
theorem resolveOnPivot_extends {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool)
    (hL : iL < b.nodes.length) (hR : iR < b.nodes.length) :
    b.Extends (resolveOnPivot b v iL iR leftFirst hL hR) := by
  dsimp only [resolveOnPivot]
  exact b.pushResolve_extends v iL iR leftFirst _ _

/-- Node count increment for `resolveOnPivot`. -/
theorem resolveOnPivot_length {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool)
    (hL : iL < b.nodes.length) (hR : iR < b.nodes.length) :
    (resolveOnPivot b v iL iR leftFirst hL hR).nodes.length = b.nodes.length + 1 := by
  simp [resolveOnPivot, PoolBuilder.pushResolve]

/-- Node shape at the index pushed by `resolveOnPivot`. -/
theorem resolveOnPivot_node_at {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool)
    (hL : iL < b.nodes.length) (hR : iR < b.nodes.length) :
    let b' := resolveOnPivot b v iL iR leftFirst hL hR
    ∃ c, b'.nodes[b.nodes.length]? = some (.resolve v iL iR leftFirst c) :=
  ⟨_, by
    simp only [resolveOnPivot, PoolBuilder.pushResolve]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl⟩

/-- Clause literal inclusion bound for `resolveOnPivot`. -/
theorem resolveOnPivot_clause_sub {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool)
    (hL : iL < b.nodes.length) (hR : iR < b.nodes.length) :
    ∀ lt ∈ (resolveOnPivot b v iL iR leftFirst hL hR).clauses.getD b.nodes.length [],
      (lt ∈ b.clauses.getD iL [] ∧ lt ≠ ⟨v, true⟩) ∨
      (lt ∈ b.clauses.getD iR [] ∧ lt ≠ ⟨v, false⟩) := by
  intro lt hlt
  dsimp only [resolveOnPivot] at hlt
  rw [PoolBuilder.pushResolve_clause] at hlt
  dsimp only [resolveClause] at hlt
  split at hlt
  · split at hlt
    · rcases List.mem_append.mp hlt with h1 | h2
      · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
        exact Or.inl ⟨hm, of_decide_eq_true hne⟩
      · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
        exact Or.inr ⟨hm, of_decide_eq_true hne⟩
    · rename_i hnpR
      exact Or.inr ⟨hlt, fun heq => hnpR (heq ▸ hlt)⟩
  · rename_i hnpL
    exact Or.inl ⟨hlt, fun heq => hnpL (heq ▸ hlt)⟩

/-- DFS closure preservation across a single `resolveOnPivot` step. -/
theorem resolveOnPivot_dfs {n : Nat} {cnf : CNF n} (b : PoolBuilder cnf)
    (v : Fin n) (iL iR : Nat) (leftFirst : Bool)
    (hL : iL < b.nodes.length) (hR : iR < b.nodes.length)
    (bExt : PoolBuilder cnf) (hext : (resolveOnPivot b v iL iR leftFirst hL hR).Extends bExt)
    {fuel : Nat} {pathVars : List (Fin n)} {pool : List Nat}
    (hfuel : b.nodes.length + 1 ≤ fuel)
    (hnin : v ∉ pathVars)
    (hclosed : PoolClosed bExt.nodes pool)
    (hfirst : ∀ poolIn, PoolClosed bExt.nodes poolIn → pool ⊆ poolIn →
      ∃ pool1,
        poolDFSCheck bExt.nodes (fuel - 1) (v :: pathVars) poolIn
          (if leftFirst then iL else iR) = some pool1 ∧
        PoolClosed bExt.nodes pool1 ∧ poolIn ⊆ pool1)
    (hsecond : ∀ pool1, PoolClosed bExt.nodes pool1 → pool ⊆ pool1 →
      ∃ pool2,
        poolDFSCheck bExt.nodes (fuel - 1) (v :: pathVars) pool1
          (if leftFirst then iR else iL) = some pool2 ∧
        PoolClosed bExt.nodes pool2 ∧ pool1 ⊆ pool2) :
    ∃ pool',
      poolDFSCheck bExt.nodes fuel pathVars pool b.nodes.length = some pool' ∧
      PoolClosed bExt.nodes pool' ∧ pool ⊆ pool' ∧ b.nodes.length ∈ pool' := by
  cases fuel with
  | zero => omega
  | succ f =>
    by_cases hmem : b.nodes.length ∈ pool
    · refine ⟨pool, ?_, hclosed, fun _ hx => hx, hmem⟩
      simp [poolDFSCheck, hmem]
    · obtain ⟨c, hc⟩ := resolveOnPivot_node_at b v iL iR leftFirst hL hR
      have hlt : b.nodes.length < (resolveOnPivot b v iL iR leftFirst hL hR).nodes.length := by
        rw [resolveOnPivot_length]; omega
      have hget : bExt.nodes[b.nodes.length]? = some (.resolve v iL iR leftFirst c) := by
        rw [PoolBuilder.getElem?_eq_of_extends hext hlt]
        exact hc
      have hnin_b : memBool v pathVars = false := by
        cases hm : memBool v pathVars with
        | false => rfl
        | true =>
          obtain ⟨x, hx, hxeq⟩ := List.any_eq_true.mp hm
          exact False.elim (hnin ((of_decide_eq_true hxeq).symm ▸ hx))
      have hcond : (decide (iL < b.nodes.length) && decide (iR < b.nodes.length) &&
          !(memBool v pathVars)) = true := by
        simp [hL, hR, hnin_b]
      rcases hfirst pool hclosed (fun _ hx => hx) with ⟨pool1, hf, hcl1, hsub1⟩
      rcases hsecond pool1 hcl1 hsub1 with ⟨pool2, hs, hcl2, hsub2⟩
      have hf' : poolDFSCheck bExt.nodes f (v :: pathVars) pool (if leftFirst then iL else iR) =
          some pool1 := by simpa using hf
      have hs' : poolDFSCheck bExt.nodes f (v :: pathVars) pool1 (if leftFirst then iR else iL) =
          some pool2 := by simpa using hs
      have hdfs : poolDFSCheck bExt.nodes (f + 1) pathVars pool b.nodes.length =
          some (b.nodes.length :: pool2) := by
        simp only [poolDFSCheck, hmem, ite_false, hget]
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hf']
        dsimp only
        rw [hs']
      exact ⟨b.nodes.length :: pool2, hdfs, poolDFSCheck_poolClosed bExt.nodes hclosed hdfs,
        fun _ hx => List.mem_cons_of_mem _ (hsub2 (hsub1 hx)), List.mem_cons_self⟩

/-- All canonical 3-cycle index triples `(a, b, c)` (`a < b`, `a < c`, `b ≠ c`). -/
def canonTriples (k : Nat) : List (Fin (ajpuN k) × Fin (ajpuN k) × Fin (ajpuN k)) :=
  (List.finRange (ajpuN k)).flatMap fun a =>
    ((List.finRange (ajpuN k)).filter (fun b => decide (a.val < b.val))).flatMap fun b =>
      ((List.finRange (ajpuN k)).filter (fun c => decide (a.val < c.val) && decide (b ≠ c))).map
        fun c => (a, b, c)

/-- All pairwise-distinct triples `(a, b, c)` over `Fin (ajpuN k)`. -/
def distinctTriples (k : Nat) : List (Fin (ajpuN k) × Fin (ajpuN k) × Fin (ajpuN k)) :=
  (List.finRange (ajpuN k)).flatMap fun a =>
    ((List.finRange (ajpuN k)).filter (fun b => decide (a ≠ b))).flatMap fun b =>
      ((List.finRange (ajpuN k)).filter (fun c => decide (b ≠ c) && decide (a ≠ c))).map
        fun c => (a, b, c)

private theorem nodup_flatMap_pair {α β : Type} {xs : List α} {f : α → List β}
    (hx : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → ∀ y ∈ f x₁, y ∉ f x₂) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.nodup_cons] at hx
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x List.mem_cons_self, ih hx.2 (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (fun a ha b hb hne => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hne), ?_⟩
    intro y1 hy1 y2 hy2 heq
    subst heq
    rw [List.mem_flatMap] at hy2
    rcases hy2 with ⟨x', hx', hy'⟩
    have hne : x ≠ x' := fun h => hx.1 (h ▸ hx')
    exact hdisj x List.mem_cons_self x' (List.mem_cons_of_mem _ hx') hne y1 hy1 hy'

/-- `canonTriples k` has no duplicate triples. -/
theorem canonTriples_nodup (k : Nat) : (canonTriples k).Nodup := by
  unfold canonTriples
  apply nodup_flatMap_pair (List.nodup_finRange _)
  · intro a _
    apply nodup_flatMap_pair ((List.nodup_finRange _).filter _)
    · intro b _
      apply List.Nodup.map _ ((List.nodup_finRange _).filter _)
      intro c₁ c₂ h
      exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · intro b₁ _ b₂ _ hne p hp1 hp2
      obtain ⟨c₁, _, hc1⟩ := List.mem_map.mp hp1
      obtain ⟨c₂, _, hc2⟩ := List.mem_map.mp hp2
      rw [← hc1] at hc2
      exact hne (Prod.mk.inj (Prod.mk.inj hc2).2).1.symm
  · intro a₁ _ a₂ _ hne p hp1 hp2
    rw [List.mem_flatMap] at hp1 hp2
    rcases hp1 with ⟨b₁, _, hbc1⟩
    rcases hp2 with ⟨b₂, _, hbc2⟩
    obtain ⟨c₁, _, hc1⟩ := List.mem_map.mp hbc1
    obtain ⟨c₂, _, hc2⟩ := List.mem_map.mp hbc2
    rw [← hc1] at hc2
    exact hne (Prod.mk.inj hc2).1.symm

/-- Membership characterization of `canonTriples k`. -/
theorem mem_canonTriples_iff {k : Nat} {a b c : Fin (ajpuN k)} :
    (a, b, c) ∈ canonTriples k ↔ a.val < b.val ∧ a.val < c.val ∧ b ≠ c := by
  unfold canonTriples
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a', ⟨b', hab', ⟨c', ⟨hac', hbc'⟩, h⟩⟩⟩
    obtain ⟨rfl, hb⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    exact ⟨hab', hac', hbc'⟩
  · rintro ⟨hab, hac, hbc⟩
    exact ⟨a, b, hab, c, ⟨hac, hbc⟩, rfl⟩

/-- Cubic upper bound on `canonTriples k`: `3 * (canonTriples k).length ≤ ajpuN k ^ 3`. -/
theorem canonTriples_length_le_third (k : Nat) :
    3 * (canonTriples k).length ≤ ajpuN k * ajpuN k * ajpuN k := by
  set N := ajpuN k
  -- Tighter 1/3 bound using `(a, b, c) ↦ (a, b, c)`, `(b, c, a)`, `(c, a, b)` disjoint rotations!
  let f1 : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N := fun (a, b, c) => (a, b, c)
  let f2 : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N := fun (a, b, c) => (b, c, a)
  let f3 : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N := fun (a, b, c) => (c, a, b)
  let L1 := (canonTriples k).map f1
  let L2 := (canonTriples k).map f2
  let L3 := (canonTriples k).map f3
  let allT := (List.finRange N).flatMap fun a =>
    (List.finRange N).flatMap fun b => (List.finRange N).map fun c => (a, b, c)
  have hsub : L1 ++ L2 ++ L3 ⊆ allT := by
    intro p hp
    simp only [List.mem_append, L1, L2, L3, List.mem_map] at hp
    have hin : ∀ x y z : Fin N, (x, y, z) ∈ allT := fun x y z => by
      simp [allT, List.mem_flatMap, List.mem_map, List.mem_finRange]
    rcases hp with (⟨⟨a, b, c⟩, _, rfl⟩ | ⟨⟨a, b, c⟩, _, rfl⟩) | ⟨⟨a, b, c⟩, _, rfl⟩ <;>
      exact hin _ _ _
  have hnd1 : L1.Nodup := List.Nodup.map (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => h) (canonTriples_nodup k)
  have hnd2 : L2.Nodup := List.Nodup.map (fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h => by
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rfl) (canonTriples_nodup k)
  have hnd3 : L3.Nodup := List.Nodup.map (fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h => by
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rfl) (canonTriples_nodup k)
  have hdisj12 : ∀ p ∈ L1, p ∉ L2 := by
    intro p hp1 hp2
    obtain ⟨⟨a1, b1, c1⟩, hmem1, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨⟨a2, b2, c2⟩, hmem2, heq⟩ := List.mem_map.mp hp2
    obtain ⟨hab1, _, _⟩ := mem_canonTriples_iff.mp hmem1
    obtain ⟨hab2, _, _⟩ := mem_canonTriples_iff.mp hmem2
    obtain ⟨rfl, hb⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    omega
  have hdisj13 : ∀ p ∈ L1, p ∉ L3 := by
    intro p hp1 hp3
    obtain ⟨⟨a1, b1, c1⟩, hmem1, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨⟨a2, b2, c2⟩, hmem3, heq⟩ := List.mem_map.mp hp3
    obtain ⟨_, hac1, _⟩ := mem_canonTriples_iff.mp hmem1
    obtain ⟨_, hac2, _⟩ := mem_canonTriples_iff.mp hmem3
    obtain ⟨rfl, hb⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    omega
  have hdisj23 : ∀ p ∈ L2, p ∉ L3 := by
    intro p hp2 hp3
    obtain ⟨⟨a1, b1, c1⟩, hmem2, rfl⟩ := List.mem_map.mp hp2
    obtain ⟨⟨a2, b2, c2⟩, hmem3, heq⟩ := List.mem_map.mp hp3
    obtain ⟨hab1, hac1, _⟩ := mem_canonTriples_iff.mp hmem2
    obtain ⟨_, _, hbc2⟩ := mem_canonTriples_iff.mp hmem3
    obtain ⟨rfl, hb⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    omega
  have hnd12 : (L1 ++ L2).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun x hx y hy heq =>
    hdisj12 x hx (heq ▸ hy)⟩
  have hnd123 : (L1 ++ L2 ++ L3).Nodup := List.nodup_append.mpr ⟨hnd12, hnd3, fun x hx y hy heq => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hdisj13 x h1 (heq ▸ hy)
    · exact hdisj23 x h2 (heq ▸ hy)⟩
  have hle := nodup_length_le_of_subset _ _ hnd123 hsub
  have hall_len : allT.length = N * (N * N) := by
    have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (c : Nat),
        (∀ x ∈ xs, (f x).length = c) → (xs.flatMap f).length = xs.length * c := by
      intro α β xs f c hc
      induction xs with
      | nil => simp
      | cons x ts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          hc x List.mem_cons_self, ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)),
          Nat.add_mul, Nat.one_mul, Nat.add_comm]
    dsimp only [allT]
    rw [hflat _ _ (N * N) (fun _ _ => by
      rw [hflat _ _ N (fun _ _ => by simp)]
      simp)]
    simp
  simp only [List.length_append, L1, L2, L3, List.length_map, hall_len] at hle
  dsimp only [N] at hle
  rw [← Nat.mul_assoc] at hle
  omega

/-- Cubic upper bound on `distinctTriples k`. -/
theorem distinctTriples_length_le (k : Nat) :
    (distinctTriples k).length ≤ ajpuN k * ajpuN k * ajpuN k := by
  set N := ajpuN k
  have hfm : ∀ {α β : Type} (xs : List α) (f : α → List β) (c : Nat),
      (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ xs.length * c := by
    intro α β xs f c hc
    induction xs with
    | nil => simp
    | cons x ts ih =>
      have h1 := hc x List.mem_cons_self
      have h2 := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  unfold distinctTriples
  refine Nat.le_trans (hfm _ _ (N * N) (fun a _ => ?_))
    (by dsimp only [N]; simp [List.length_finRange, Nat.mul_assoc])
  refine Nat.le_trans (hfm _ _ N (fun b _ => ?_)) ?_
  · rw [List.length_map]
    have hnd := (List.nodup_finRange N).filter (fun c => decide (b ≠ c) && decide (a ≠ c))
    exact Nat.le_trans (nodup_length_le_of_subset _ _ hnd (fun c hc => (List.mem_filter.mp hc).1))
      (by simp [N])
  · apply Nat.mul_le_mul_right
    have hnd := (List.nodup_finRange N).filter (fun b => decide (a ≠ b))
    exact Nat.le_trans (nodup_length_le_of_subset _ _ hnd (fun b hb => (List.mem_filter.mp hb).1))
      (by simp [N])

/-! ## Section 2: Pool State, Ordered Stage Solver `buildPPi`, and Collision Detection -/

/-- Pool-memoization state carrying a `PoolBuilder`, DFS-closed `pool`, and cached 3-cycle/transitivity maps. -/
structure PoolState (k : Nat) where
  -- Underlying resolution proof builder over `ajpuGtCNF k`.
  builder : PoolBuilder (ajpuGtCNF k)
  -- DFS-closed set of node indices shared across branches.
  pool : List Nat
  -- Cached derivation index for canonical 3-cycle clause `cycClause (ajpuN k) a b c`.
  cycMap : Fin (ajpuN k) → Fin (ajpuN k) → Fin (ajpuN k) → Option Nat
  -- Cached derivation index for transitivity clause `gtTransClause (ajpuN k) a b c`.
  transMap : Fin (ajpuN k) → Fin (ajpuN k) → Fin (ajpuN k) → Option Nat
  -- Every cached pool node index is in bounds.
  pool_lt : ∀ u ∈ pool, u < builder.nodes.length
  -- The pool is closed under node dependencies.
  pool_closed : PoolClosed builder.nodes pool
  -- Every cached 3-cycle entry points to a valid pool node whose clause subsets `cycClause`.
  cyc_ok : ∀ a b c idx, cycMap a b c = some idx →
    idx < builder.nodes.length ∧ idx ∈ pool ∧
    (∀ lt ∈ builder.clauses.getD idx [], lt ∈ cycClause (ajpuN k) a b c)
  -- Every cached transitivity entry points to a valid pool node whose clause subsets `gtTransClause`.
  trans_ok : ∀ a b c idx, transMap a b c = some idx →
    idx < builder.nodes.length ∧ idx ∈ pool ∧
    (∀ lt ∈ builder.clauses.getD idx [], lt ∈ gtTransClause (ajpuN k) a b c)

/-- Extending the underlying `PoolBuilder` preserves all `PoolState` invariants. -/
theorem poolState_extend_builder {k : Nat} (st : PoolState k)
    (b' : PoolBuilder (ajpuGtCNF k)) (hext : st.builder.Extends b') :
    (∀ u ∈ st.pool, u < b'.nodes.length) ∧
    PoolClosed b'.nodes st.pool ∧
    (∀ a b c idx, st.cycMap a b c = some idx →
      idx < b'.nodes.length ∧ idx ∈ st.pool ∧
      (∀ lt ∈ b'.clauses.getD idx [], lt ∈ cycClause (ajpuN k) a b c)) ∧
    (∀ a b c idx, st.transMap a b c = some idx →
      idx < b'.nodes.length ∧ idx ∈ st.pool ∧
      (∀ lt ∈ b'.clauses.getD idx [], lt ∈ gtTransClause (ajpuN k) a b c)) := by
  rcases hext with ⟨tail, htail⟩
  have hlen : st.builder.nodes.length ≤ b'.nodes.length := by rw [htail, List.length_append]; omega
  refine ⟨fun u hu => Nat.lt_of_lt_of_le (st.pool_lt u hu) hlen, ?_, ?_, ?_⟩
  · intro u hu
    have hcl := st.pool_closed u hu
    have hlt : u < st.builder.nodes.length := st.pool_lt u hu
    cases hnd : st.builder.nodes[u]? with
    | none =>
      exfalso
      exact absurd ((List.getElem?_eq_none_iff.mp hnd)) (by omega)
    | some nd =>
      cases nd with
      | leaf _ =>
        rw [htail, List.getElem?_append_left hlt, hnd]
        trivial
      | resolve _ iL iR _ _ =>
        rw [htail, List.getElem?_append_left hlt, hnd]
        simpa [hnd] using hcl
  · intro a b c idx hmap
    obtain ⟨hlt, hmem, hcl⟩ := st.cyc_ok a b c idx hmap
    refine ⟨Nat.lt_of_lt_of_le hlt hlen, hmem, ?_⟩
    rw [PoolBuilder.clause_getD_eq_of_extends ⟨tail, htail⟩ hlt]
    exact hcl
  · intro a b c idx hmap
    obtain ⟨hlt, hmem, hcl⟩ := st.trans_ok a b c idx hmap
    refine ⟨Nat.lt_of_lt_of_le hlt hlen, hmem, ?_⟩
    rw [PoolBuilder.clause_getD_eq_of_extends ⟨tail, htail⟩ hlt]
    exact hcl

/-- Predicate indicating literal `lt` is already falsified by partial assignment `ρ`. -/
def litFalsified {n : Nat} (ρ : PartialAssign n) (lt : Lit n) : Prop :=
  ρ lt.var = some (!lt.sign)

/-- Allowed literals in `P_π` at stage `t` (`m ∈ M` at index `< t`): falsified by `ρ` or active stage literals. -/
def AllowedM {N : Nat} (M : List (Fin N)) (ρ : PartialAssign (N * N))
    (t : Nat) (a : Fin N) (lt : Lit (N * N)) : Prop :=
  litFalsified ρ lt ∨
  ∃ (j : Nat) (hj : j < M.length), j < t ∧ M[j] ≠ a ∧
    (lt = ⟨gtVar N a M[j], true⟩ ∨ lt = ⟨gtVar N M[j] a, false⟩)

/-- Monotonicity of `AllowedM` in the stage bound `t`. -/
theorem allowedM_mono {N : Nat} {M : List (Fin N)} {ρ : PartialAssign (N * N)}
    {t₁ t₂ : Nat} {a : Fin N} (hle : t₁ ≤ t₂) {lt : Lit (N * N)}
    (h : AllowedM M ρ t₁ a lt) : AllowedM M ρ t₂ a lt := by
  rcases h with hf | ⟨j, hj, hjt, hne, hor⟩
  · exact Or.inl hf
  · exact Or.inr ⟨j, hj, Nat.lt_of_lt_of_le hjt hle, hne, hor⟩

/-- Monotonicity of `litFalsified` under partial assignment extension. -/
theorem litFalsified_of_sub {n : Nat} {ρ₁ ρ₂ : PartialAssign n} {lt : Lit n}
    (hsub : ∀ v b, ρ₁ v = some b → ρ₂ v = some b) (hf : litFalsified ρ₁ lt) :
    litFalsified ρ₂ lt :=
  hsub lt.var (!lt.sign) hf

/-- Clean partial-order state invariant `(M, J, ρ)` driving the pool-learning solver. -/
structure OrdPoolInv (k : Nat) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) : Prop where
  -- Active minimal vertex list is nonempty and duplicate-free.
  M_ne : M ≠ []
  M_nodup : M.Nodup
  -- Every vertex outside `M` has a witness `J u ∈ M` with `x_{u, J u} = true` in `ρ`.
  J_witness : ∀ u : Fin (ajpuN k), u ∉ M → J u ∈ M ∧ ρ (gtVar (ajpuN k) u (J u)) = some true
  -- No pair of distinct vertices in `M` is constrained in `ρ`.
  M_free : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ρ (gtVar (ajpuN k) a b) = none
  -- No vertex in `M` has an outgoing true variable in `ρ`.
  M_no_true : ∀ a ∈ M, ∀ v : Fin (ajpuN k), ρ (gtVar (ajpuN k) a v) ≠ some true

private def poolVarsOfP {k : Nat} (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) : List (Fin (ajpuN k * ajpuN k)) :=
  let mPairs := M.flatMap fun a => (M.filter (fun b => decide (a ≠ b))).map fun b =>
    gtVar (ajpuN k) a b
  let outPairs := M.flatMap fun a =>
    ((List.finRange (ajpuN k)).filter (fun u =>
      decide (u ∉ M) && decide (ρ (gtVar (ajpuN k) a u) = none))).map fun u =>
      gtVar (ajpuN k) a u
  mPairs ++ outPairs

private theorem mem_poolVarsOfP_iff {k : Nat} {M : List (Fin (ajpuN k))}
    {ρ : PartialAssign (ajpuN k * ajpuN k)} {v : Fin (ajpuN k * ajpuN k)} :
    v ∈ poolVarsOfP M ρ ↔
      (∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ v = gtVar (ajpuN k) a b) ∨
      (∃ a ∈ M, ∃ u : Fin (ajpuN k), u ∉ M ∧ ρ (gtVar (ajpuN k) a u) = none ∧
        v = gtVar (ajpuN k) a u) := by
  unfold poolVarsOfP
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨a, ha, ⟨b, ⟨hb, hne⟩, rfl⟩⟩ | ⟨a, ha, ⟨u, ⟨hu, hnone⟩, rfl⟩⟩)
    · exact Or.inl ⟨a, ha, b, hb, hne, rfl⟩
    · exact Or.inr ⟨a, ha, u, hu, hnone, rfl⟩
  · rintro (⟨a, ha, b, hb, hne, rfl⟩ | ⟨a, ha, u, hu, hnone, rfl⟩)
    · exact Or.inl ⟨a, ha, b, ⟨hb, hne⟩, rfl⟩
    · exact Or.inr ⟨a, ha, u, ⟨hu, hnone⟩, rfl⟩

private def stageVars {N : Nat} (M : List (Fin N)) (t : Nat) : List (Fin (N * N)) :=
  (List.range t).flatMap fun a =>
    (List.range t).flatMap fun b =>
      if ha : a < M.length then
        if hb : b < M.length then
          if a ≠ b then [gtVar N M[a] M[b]] else []
        else []
      else []

private theorem mem_stageVars_iff {N : Nat} {M : List (Fin N)} {t : Nat} {v : Fin (N * N)} :
    v ∈ stageVars M t ↔
      ∃ (a b : Nat) (ha : a < M.length) (hb : b < M.length),
        a < t ∧ b < t ∧ a ≠ b ∧ v = gtVar N M[a] M[b] := by
  unfold stageVars
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha_t, b, hb_t, hv⟩
    split at hv <;> [rename_i ha; cases hv]
    split at hv <;> [rename_i hb; cases hv]
    split at hv <;> [rename_i hne; cases hv]
    simp only [List.mem_singleton] at hv
    exact ⟨a, b, ha, hb, ha_t, hb_t, hne, hv⟩
  · rintro ⟨a, b, ha, hb, ha_t, hb_t, hne, hv⟩
    refine ⟨a, ha_t, b, hb_t, ?_⟩
    simp [ha, hb, hne, hv]

private theorem stageVars_sub_poolVarsOfP {k : Nat} {M : List (Fin (ajpuN k))}
    {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hnodup : M.Nodup) {t : Nat} {v : Fin (ajpuN k * ajpuN k)}
    (hv : v ∈ stageVars M t) : v ∈ poolVarsOfP M ρ := by
  obtain ⟨a, b, ha, hb, _, _, hne, rfl⟩ := mem_stageVars_iff.mp hv
  apply mem_poolVarsOfP_iff.mpr
  apply Or.inl
  refine ⟨M[a], List.getElem_mem ha, M[b], List.getElem_mem hb, ?_, rfl⟩
  intro heq
  exact hne ((List.Nodup.getElem_inj_iff hnodup).mp heq)

/-- Equivalence between boolean list membership `memBool` and `List.Mem`. -/
theorem pool_memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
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

/-- Witness extraction when `List.findSome?` returns `some b`. -/
theorem findSome?_eq_some_mem {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    dsimp only [List.findSome?] at h
    cases hy : f y with
    | some b' => rw [hy] at h; cases h; exact ⟨y, List.mem_cons_self, hy⟩
    | none =>
      rw [hy] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem y hx, hfx⟩

/-- Universal characterization when `List.findSome?` returns `none`. -/
theorem findSome?_eq_none_forall {α β : Type} {f : α → Option β} {xs : List α}
    (h : xs.findSome? f = none) : ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    dsimp only [List.findSome?] at h
    cases hy : f y with
    | some _ => rw [hy] at h; cases h
    | none =>
      rw [hy] at h
      rcases List.mem_cons.mp hx with rfl | hys
      · exact hy
      · exact ih h x hys

/-- Guard-variable collision classification for `buildPPi` (`γ`: mixed `i ∈ M, u ∉ M, j = J u`; `β`: all in `M`). -/
inductive CollisionInfo (k : Nat) where
  -- Type `(γ)` collision involving `i ∈ M`, `u ∉ M`, `j = J u ∈ M`.
  | gamma (i u j : Fin (ajpuN k))
  -- Type `(β)` collision involving three distinct vertices `a, b, c ∈ M`.
  | beta (a b c : Fin (ajpuN k))

private def hasUnresolvedGuard {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (a b c : Fin (ajpuN k)) : Bool :=
  let (ca, cb, cc) := canonCyclicTriple a b c
  (st.cycMap ca cb cc).isNone && (ρ (ajpuRho k ca cb cc)).isNone &&
    memBool (ajpuRho k ca cb cc) (poolVarsOfP M ρ)

private theorem hasUnresolvedGuard_eq_true {k : Nat} {st : PoolState k}
    {M : List (Fin (ajpuN k))} {ρ : PartialAssign (ajpuN k * ajpuN k)}
    {a b c : Fin (ajpuN k)} :
    hasUnresolvedGuard st M ρ a b c = true ↔
      (let (ca, cb, cc) := canonCyclicTriple a b c
       st.cycMap ca cb cc = none ∧ ρ (ajpuRho k ca cb cc) = none ∧
       ajpuRho k ca cb cc ∈ poolVarsOfP M ρ) := by
  dsimp only [hasUnresolvedGuard]
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, pool_memBool_iff]
  tauto

private def findGammaCollision {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) : Option (CollisionInfo k) :=
  M.findSome? fun i =>
    (List.finRange (ajpuN k)).findSome? fun u =>
      let j := J u
      if decide (u ∉ M) && decide (ρ (gtVar (ajpuN k) i u) = none) && decide (j ≠ i) &&
          hasUnresolvedGuard st M ρ i u j then
        some (.gamma i u j)
      else none

private def findBetaCollision {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) : Option (CollisionInfo k) :=
  (List.range M.length).findSome? fun t =>
    (List.range t).findSome? fun m =>
      (List.range t).findSome? fun j =>
        match M[t]?, M[j]?, M[m]? with
        | some a, some b, some c =>
          if decide (j ≠ m) && hasUnresolvedGuard st M ρ a b c then some (.beta a b c) else none
        | _, _, _ => none

/-- Detect any unresolved type `(γ)` or `(β)` guard-variable collision in state `(M, J, ρ)`. -/
def findCollision {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) : Option (CollisionInfo k) :=
  match findGammaCollision st M J ρ with
  | some c => some c
  | none => findBetaCollision st M ρ

/-- Specification of `findCollision` when it returns a `(γ)` or `(β)` witness. -/
theorem findCollision_some_spec {k : Nat} {st : PoolState k}
    {M : List (Fin (ajpuN k))} {J : Fin (ajpuN k) → Fin (ajpuN k)}
    {ρ : PartialAssign (ajpuN k * ajpuN k)} (hinv : OrdPoolInv k M J ρ)
    {col : CollisionInfo k} (hfind : findCollision st M J ρ = some col) :
    match col with
    | .gamma i u j =>
        i ∈ M ∧ u ∉ M ∧ j = J u ∧ j ∈ M ∧ j ≠ i ∧ ρ (gtVar (ajpuN k) i u) = none ∧
        ρ (gtVar (ajpuN k) u j) = some true ∧
        (let (ca, cb, cc) := canonCyclicTriple i u j
         st.cycMap ca cb cc = none ∧ ρ (ajpuRho k ca cb cc) = none)
    | .beta a b c =>
        a ∈ M ∧ b ∈ M ∧ c ∈ M ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        (let (ca, cb, cc) := canonCyclicTriple a b c
         st.cycMap ca cb cc = none ∧ ρ (ajpuRho k ca cb cc) = none) := by
  dsimp only [findCollision] at hfind
  cases hg : findGammaCollision st M J ρ with
  | some c0 =>
    rw [hg] at hfind
    cases hfind
    dsimp only [findGammaCollision] at hg
    obtain ⟨i, hiM, hg1⟩ := findSome?_eq_some_mem hg
    obtain ⟨u, _, hg2⟩ := findSome?_eq_some_mem hg1
    split at hg2
    · rename_i hcond
      cases hg2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hu_nm, hnone⟩, hji⟩, hguard⟩ := hcond
      obtain ⟨hcm, hrm, _⟩ := hasUnresolvedGuard_eq_true.mp hguard
      obtain ⟨hJm, hJtrue⟩ := hinv.J_witness u hu_nm
      exact ⟨hiM, hu_nm, rfl, hJm, hji, hnone, hJtrue, hcm, hrm⟩
    · cases hg2
  | none =>
    rw [hg] at hfind
    dsimp only [findBetaCollision] at hfind
    obtain ⟨t, _, hb1⟩ := findSome?_eq_some_mem hfind
    obtain ⟨m, hm_t, hb2⟩ := findSome?_eq_some_mem hb1
    obtain ⟨j, hj_t, hb3⟩ := findSome?_eq_some_mem hb2
    cases hmt : M[t]? with
    | none => simp [hmt] at hb3
    | some a =>
      cases hmj : M[j]? with
      | none => simp [hmt, hmj] at hb3
      | some b =>
        cases hmm : M[m]? with
        | none => simp [hmt, hmj, hmm] at hb3
        | some c =>
          rw [hmt, hmj, hmm] at hb3
          dsimp only at hb3
          split at hb3 <;> [rename_i hcond; cases hb3]
          cases hb3
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hjm, hguard⟩ := hcond
          obtain ⟨hcm, hrm, _⟩ := hasUnresolvedGuard_eq_true.mp hguard
          obtain ⟨ht_M, rfl⟩ := List.getElem?_eq_some_iff.mp hmt
          obtain ⟨hj_M, rfl⟩ := List.getElem?_eq_some_iff.mp hmj
          obtain ⟨hm_M, rfl⟩ := List.getElem?_eq_some_iff.mp hmm
          have hnd := hinv.M_nodup
          have hm_t' : m < t := List.mem_range.mp hm_t
          have hj_t' : j < t := List.mem_range.mp hj_t
          refine ⟨List.getElem_mem ht_M, List.getElem_mem hj_M, List.getElem_mem hm_M, ?_, ?_, ?_, ?_, ?_⟩
          · intro h; exact (by omega : t ≠ j) ((List.Nodup.getElem_inj_iff hnd).mp h)
          · intro h; exact hjm ((List.Nodup.getElem_inj_iff hnd).mp h)
          · intro h; exact (by omega : t ≠ m) ((List.Nodup.getElem_inj_iff hnd).mp h)
          · exact hcm
          · exact hrm

private theorem findCollision_none_gamma {k : Nat} {st : PoolState k}
    {M : List (Fin (ajpuN k))} {J : Fin (ajpuN k) → Fin (ajpuN k)}
    {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hfind : findCollision st M J ρ = none)
    {i u : Fin (ajpuN k)} (hiM : i ∈ M) (hu : u ∉ M)
    (hnone : ρ (gtVar (ajpuN k) i u) = none) (hji : J u ≠ i) :
    let (ca, cb, cc) := canonCyclicTriple i u (J u)
    st.cycMap ca cb cc = none → ρ (ajpuRho k ca cb cc) = none →
    ajpuRho k ca cb cc ∉ poolVarsOfP M ρ := by
  dsimp only [findCollision] at hfind
  cases hg : findGammaCollision st M J ρ with
  | some _ => rw [hg] at hfind; cases hfind
  | none =>
    intro hcm hrm hin
    have hg1 := findSome?_eq_none_forall hg i hiM
    have hg2 := findSome?_eq_none_forall hg1 u (List.mem_finRange u)
    have hguard : hasUnresolvedGuard st M ρ i u (J u) = true :=
      hasUnresolvedGuard_eq_true.mpr ⟨hcm, hrm, hin⟩
    have hcond : (decide (u ∉ M) && decide (ρ (gtVar (ajpuN k) i u) = none) &&
        decide (J u ≠ i) && hasUnresolvedGuard st M ρ i u (J u)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hu, hnone⟩, hji⟩, hguard⟩
    dsimp only at hg2
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hg2
    cases hg2

private theorem findCollision_none_beta {k : Nat} {st : PoolState k}
    {M : List (Fin (ajpuN k))} {J : Fin (ajpuN k) → Fin (ajpuN k)}
    {ρ : PartialAssign (ajpuN k * ajpuN k)}
    (hfind : findCollision st M J ρ = none)
    {t m j : Nat} (ht : t < M.length) (hm : m < t) (hj : j < t) (hjm : j ≠ m) :
    let (ca, cb, cc) := canonCyclicTriple M[t] M[j] M[m]
    st.cycMap ca cb cc = none → ρ (ajpuRho k ca cb cc) = none →
    ajpuRho k ca cb cc ∉ poolVarsOfP M ρ := by
  dsimp only [findCollision] at hfind
  cases hg : findGammaCollision st M J ρ with
  | some _ => rw [hg] at hfind; cases hfind
  | none =>
    rw [hg] at hfind
    intro hcm hrm hin
    have hb1 := findSome?_eq_none_forall hfind t (List.mem_range.mpr ht)
    have hb2 := findSome?_eq_none_forall hb1 m (List.mem_range.mpr hm)
    have hb3 := findSome?_eq_none_forall hb2 j (List.mem_range.mpr hj)
    have hm_M : m < M.length := Nat.lt_trans hm ht
    have hj_M : j < M.length := Nat.lt_trans hj ht
    have hguard : hasUnresolvedGuard st M ρ M[t] M[j] M[m] = true :=
      hasUnresolvedGuard_eq_true.mpr ⟨hcm, hrm, hin⟩
    rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hj_M,
      List.getElem?_eq_getElem hm_M] at hb3
    dsimp only at hb3
    have hcond : (decide (j ≠ m) && hasUnresolvedGuard st M ρ M[t] M[j] M[m]) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hjm, hguard⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hb3
    cases hb3

private def useCycInP {k : Nat} (st : PoolState k) (b : PoolBuilder (ajpuGtCNF k))
    (ρ : PartialAssign (ajpuN k * ajpuN k))
    (a b0 c : Fin (ajpuN k))
    (hab : a ≠ b0) (hbc : b0 ≠ c) (hac : a ≠ c) : PoolBuilder (ajpuGtCNF k) × Nat :=
  let abc := canonCyclicTriple a b0 c
  let ca := abc.1
  let cb := abc.2.1
  let cc := abc.2.2
  match st.cycMap ca cb cc with
  | some idx => (b, idx)
  | none =>
    let props := canonCyclicTriple_props hab hbc hac
    let hab_lt : ca.val < cb.val := props.1
    let hac_lt : ca.val < cc.val := props.2.1
    let hbc_ne : cb ≠ cc := props.2.2.1
    let r := ajpuRho k ca cb cc
    match ρ r with
    | some true =>
      (b.pushLeaf (ajpuCycleNeg k ca cb cc) (ajpuCycleNeg_mem_ajpuGtCNF hab_lt hac_lt hbc_ne),
       b.nodes.length)
    | some false =>
      (b.pushLeaf (ajpuCyclePos k ca cb cc) (ajpuCyclePos_mem_ajpuGtCNF hab_lt hac_lt hbc_ne),
       b.nodes.length)
    | none =>
      let b1 := b.pushLeaf (ajpuCyclePos k ca cb cc)
        (ajpuCyclePos_mem_ajpuGtCNF hab_lt hac_lt hbc_ne)
      let b2 := b1.pushLeaf (ajpuCycleNeg k ca cb cc)
        (ajpuCycleNeg_mem_ajpuGtCNF hab_lt hac_lt hbc_ne)
      let iL := b.nodes.length
      let iR := b1.nodes.length
      have hL : iL < b2.nodes.length := by simp [iL, b1, b2, PoolBuilder.pushLeaf]
      have hR : iR < b2.nodes.length := by simp [iR, b1, b2, PoolBuilder.pushLeaf]
      (resolveOnPivot b2 r iL iR true hL hR, b2.nodes.length)

private theorem useCycInP_bounds {k : Nat} (st : PoolState k) (b : PoolBuilder (ajpuGtCNF k))
    (hext_st : st.builder.Extends b) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (a b0 c : Fin (ajpuN k))
    (hab : a ≠ b0) (hbc : b0 ≠ c) (hac : a ≠ c) :
    let res := useCycInP st b ρ a b0 c hab hbc hac
    b.Extends res.1 ∧ res.1.nodes.length ≤ b.nodes.length + 3 ∧ res.2 < res.1.nodes.length := by
  have hst_ext := poolState_extend_builder st b hext_st
  have props := canonCyclicTriple_props hab hbc hac
  cases hmap : st.cycMap (canonCyclicTriple a b0 c).1 (canonCyclicTriple a b0 c).2.1
      (canonCyclicTriple a b0 c).2.2 with
  | some idx =>
    obtain ⟨hlt, _, _⟩ := hst_ext.2.2.1 _ _ _ idx hmap
    dsimp only [useCycInP]
    simp only [hmap]
    exact ⟨b.extends_refl, by omega, hlt⟩
  | none =>
    cases hr : ρ (ajpuRho k (canonCyclicTriple a b0 c).1 (canonCyclicTriple a b0 c).2.1
        (canonCyclicTriple a b0 c).2.2) with
    | some bVal =>
      cases bVal <;>
      · dsimp only [useCycInP]
        simp only [hmap, hr]
        refine ⟨b.pushLeaf_extends _ _, by simp [PoolBuilder.pushLeaf],
          by simp [PoolBuilder.pushLeaf]⟩
    | none =>
      dsimp only [useCycInP]
      simp only [hmap, hr]
      set ca := (canonCyclicTriple a b0 c).1
      set cb := (canonCyclicTriple a b0 c).2.1
      set cc := (canonCyclicTriple a b0 c).2.2
      set b1 := b.pushLeaf (ajpuCyclePos k ca cb cc)
        (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      set b2 := b1.pushLeaf (ajpuCycleNeg k ca cb cc)
        (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      have hL : b.nodes.length < b2.nodes.length := by simp [b1, b2, PoolBuilder.pushLeaf]
      have hR : b1.nodes.length < b2.nodes.length := by simp [b1, b2, PoolBuilder.pushLeaf]
      set b3 := resolveOnPivot b2 (ajpuRho k ca cb cc) b.nodes.length b1.nodes.length true hL hR
      have hext12 : b1.Extends b2 := b1.pushLeaf_extends _ _
      have hext02 : b.Extends b2 := b.extends_trans (b.pushLeaf_extends _ _) hext12
      have hext23 : b2.Extends b3 := resolveOnPivot_extends b2 _ _ _ _ hL hR
      have hlen2 : b2.nodes.length = b.nodes.length + 2 := by simp [b1, b2, PoolBuilder.pushLeaf]
      have hlen3 : b3.nodes.length = b.nodes.length + 3 := by rw [resolveOnPivot_length, hlen2]
      exact ⟨b.extends_trans hext02 hext23, by rw [hlen3], by rw [hlen2, hlen3]; omega⟩

private theorem useCycInP_spec {k : Nat} (st : PoolState k) (b : PoolBuilder (ajpuGtCNF k))
    (hext_st : st.builder.Extends b)
    (M : List (Fin (ajpuN k))) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (a b0 c : Fin (ajpuN k))
    (hab : a ≠ b0) (hbc : b0 ≠ c) (hac : a ≠ c)
    (hninP : let abc := canonCyclicTriple a b0 c
      st.cycMap abc.1 abc.2.1 abc.2.2 = none →
      ρ (ajpuRho k abc.1 abc.2.1 abc.2.2) = none →
      ajpuRho k abc.1 abc.2.1 abc.2.2 ∉ poolVarsOfP M ρ) :
    let res := useCycInP st b ρ a b0 c hab hbc hac
    b.Extends res.1 ∧
    res.1.nodes.length ≤ b.nodes.length + 3 ∧
    res.2 < res.1.nodes.length ∧
    (∀ lt ∈ res.1.clauses.getD res.2 [], lt ∈ cycClause (ajpuN k) a b0 c ∨ litFalsified ρ lt) ∧
    (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.Extends bExt →
      ∀ {fuel : Nat} {pathVars : List (Fin (ajpuN k * ajpuN k))} {poolN : List Nat},
        (res.1.nodes.length ≤ fuel) →
        PoolClosed bExt.nodes poolN →
        st.pool ⊆ poolN →
        (∀ v ∈ pathVars, v ∈ poolVarsOfP M ρ ∨ ρ v ≠ none) →
        ∃ pool',
          poolDFSCheck bExt.nodes fuel pathVars poolN res.2 = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolN ⊆ pool') := by
  have hst_ext := poolState_extend_builder st b hext_st
  have props := canonCyclicTriple_props hab hbc hac
  cases hmap : st.cycMap (canonCyclicTriple a b0 c).1 (canonCyclicTriple a b0 c).2.1
      (canonCyclicTriple a b0 c).2.2 with
  | some idx =>
    obtain ⟨hlt, hmem, hcl⟩ := hst_ext.2.2.1 _ _ _ idx hmap
    dsimp only [useCycInP]
    simp only [hmap]
    refine ⟨b.extends_refl, by omega, hlt, ?_, ?_⟩
    · intro lt hlt'
      exact Or.inl ((props.2.2.2 lt).mp (hcl lt hlt'))
    · intro bExt _ fuel pathVars poolN hfuel hclN hsub _
      cases fuel with
      | zero => omega
      | succ f =>
        refine ⟨poolN, ?_, hclN, fun _ hx => hx⟩
        simp [poolDFSCheck, hsub hmem]
  | none =>
    cases hr : ρ (ajpuRho k (canonCyclicTriple a b0 c).1 (canonCyclicTriple a b0 c).2.1
        (canonCyclicTriple a b0 c).2.2) with
    | some bVal =>
      cases bVal with
      | true =>
        dsimp only [useCycInP]
        simp only [hmap, hr]
        set ca := (canonCyclicTriple a b0 c).1
        set cb := (canonCyclicTriple a b0 c).2.1
        set cc := (canonCyclicTriple a b0 c).2.2
        set b1 := b.pushLeaf (ajpuCycleNeg k ca cb cc)
          (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
        refine ⟨b.pushLeaf_extends _ _, by simp [b1, PoolBuilder.pushLeaf],
          by simp [b1, PoolBuilder.pushLeaf], ?_, ?_⟩
        · intro lt hlt'
          rw [PoolBuilder.pushLeaf_clause] at hlt'
          dsimp only [ajpuCycleNeg] at hlt'
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt'
          rcases hlt' with rfl | rfl | rfl | rfl
          · exact Or.inl ((props.2.2.2 _).mp List.mem_cons_self)
          · exact Or.inl ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact Or.inl ((props.2.2.2 _).mp
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact Or.inr (by simpa [litFalsified] using hr)
        · intro bExt hextExt fuel pathVars poolN hfuel hclN _ _
          have hlen1 : b1.nodes.length = b.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
          cases fuel with
          | zero => omega
          | succ f =>
            by_cases hmem : b.nodes.length ∈ poolN
            · exact ⟨poolN, by simp [poolDFSCheck, hmem], hclN, fun _ hx => hx⟩
            · have hget : bExt.nodes[b.nodes.length]? = some (.leaf (ajpuCycleNeg k ca cb cc)) := by
                rw [PoolBuilder.getElem?_eq_of_extends hextExt (by omega)]
                simp [b1, PoolBuilder.pushLeaf]
              have hdfs : poolDFSCheck bExt.nodes (f + 1) pathVars poolN b.nodes.length =
                  some (b.nodes.length :: poolN) := by
                simp [poolDFSCheck, hmem, hget]
              exact ⟨b.nodes.length :: poolN, hdfs, poolDFSCheck_poolClosed bExt.nodes hclN hdfs,
                fun _ hx => List.mem_cons_of_mem _ hx⟩
      | false =>
        dsimp only [useCycInP]
        simp only [hmap, hr]
        set ca := (canonCyclicTriple a b0 c).1
        set cb := (canonCyclicTriple a b0 c).2.1
        set cc := (canonCyclicTriple a b0 c).2.2
        set b1 := b.pushLeaf (ajpuCyclePos k ca cb cc)
          (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
        refine ⟨b.pushLeaf_extends _ _, by simp [b1, PoolBuilder.pushLeaf],
          by simp [b1, PoolBuilder.pushLeaf], ?_, ?_⟩
        · intro lt hlt'
          rw [PoolBuilder.pushLeaf_clause] at hlt'
          dsimp only [ajpuCyclePos] at hlt'
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt'
          rcases hlt' with rfl | rfl | rfl | rfl
          · exact Or.inl ((props.2.2.2 _).mp List.mem_cons_self)
          · exact Or.inl ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact Or.inl ((props.2.2.2 _).mp
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact Or.inr (by simpa [litFalsified] using hr)
        · intro bExt hextExt fuel pathVars poolN hfuel hclN _ _
          have hlen1 : b1.nodes.length = b.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
          cases fuel with
          | zero => omega
          | succ f =>
            by_cases hmem : b.nodes.length ∈ poolN
            · exact ⟨poolN, by simp [poolDFSCheck, hmem], hclN, fun _ hx => hx⟩
            · have hget : bExt.nodes[b.nodes.length]? = some (.leaf (ajpuCyclePos k ca cb cc)) := by
                rw [PoolBuilder.getElem?_eq_of_extends hextExt (by omega)]
                simp [b1, PoolBuilder.pushLeaf]
              have hdfs : poolDFSCheck bExt.nodes (f + 1) pathVars poolN b.nodes.length =
                  some (b.nodes.length :: poolN) := by
                simp [poolDFSCheck, hmem, hget]
              exact ⟨b.nodes.length :: poolN, hdfs, poolDFSCheck_poolClosed bExt.nodes hclN hdfs,
                fun _ hx => List.mem_cons_of_mem _ hx⟩
    | none =>
      dsimp only [useCycInP]
      simp only [hmap, hr]
      set ca := (canonCyclicTriple a b0 c).1
      set cb := (canonCyclicTriple a b0 c).2.1
      set cc := (canonCyclicTriple a b0 c).2.2
      set b1 := b.pushLeaf (ajpuCyclePos k ca cb cc)
        (ajpuCyclePos_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      set b2 := b1.pushLeaf (ajpuCycleNeg k ca cb cc)
        (ajpuCycleNeg_mem_ajpuGtCNF props.1 props.2.1 props.2.2.1)
      set iL := b.nodes.length
      set iR := b1.nodes.length
      have hL : iL < b2.nodes.length := by simp [iL, b1, b2, PoolBuilder.pushLeaf]
      have hR : iR < b2.nodes.length := by simp [iR, b1, b2, PoolBuilder.pushLeaf]
      set b3 := resolveOnPivot b2 (ajpuRho k ca cb cc) iL iR true hL hR
      have hext12 : b1.Extends b2 := b1.pushLeaf_extends _ _
      have hext02 : b.Extends b2 := b.extends_trans (b.pushLeaf_extends _ _) hext12
      have hext23 : b2.Extends b3 := resolveOnPivot_extends b2 _ _ _ _ hL hR
      have hlen2 : b2.nodes.length = b.nodes.length + 2 := by simp [b1, b2, PoolBuilder.pushLeaf]
      have hlen3 : b3.nodes.length = b.nodes.length + 3 := by
        rw [resolveOnPivot_length, hlen2]
      refine ⟨b.extends_trans hext02 hext23, by rw [hlen3], by rw [hlen2, hlen3]; omega, ?_, ?_⟩
      · intro lt hlt'
        have hsub := resolveOnPivot_clause_sub b2 (ajpuRho k ca cb cc) iL iR true hL hR lt hlt'
        rcases hsub with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
        · have hclL : b2.clauses.getD iL [] = ajpuCyclePos k ca cb cc := by
            rw [PoolBuilder.clause_getD_eq_of_extends hext12 (by simp [iL, b1, PoolBuilder.pushLeaf])]
            exact b.pushLeaf_clause _ _
          rw [hclL] at hlL
          dsimp only [ajpuCyclePos] at hlL
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlL
          rcases hlL with rfl | rfl | rfl | rfl
          · exact Or.inl ((props.2.2.2 _).mp List.mem_cons_self)
          · exact Or.inl ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact Or.inl ((props.2.2.2 _).mp
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact absurd rfl hneL
        · have hclR : b2.clauses.getD iR [] = ajpuCycleNeg k ca cb cc := b1.pushLeaf_clause _ _
          rw [hclR] at hlR
          dsimp only [ajpuCycleNeg] at hlR
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlR
          rcases hlR with rfl | rfl | rfl | rfl
          · exact Or.inl ((props.2.2.2 _).mp List.mem_cons_self)
          · exact Or.inl ((props.2.2.2 _).mp (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact Or.inl ((props.2.2.2 _).mp
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact absurd rfl hneR
      · intro bExt hextExt fuel pathVars poolN hfuel hclN _ hpv
        have hnin : ajpuRho k ca cb cc ∉ pathVars := fun hmem => by
          rcases hpv _ hmem with hinP | hne
          · exact hninP hmap hr hinP
          · exact hne hr
        have hfuel' : b2.nodes.length + 1 ≤ fuel := by omega
        obtain ⟨pool', hdfs, hcl', hsub', _⟩ :=
          resolveOnPivot_dfs b2 (ajpuRho k ca cb cc) iL iR true hL hR bExt hextExt hfuel' hnin hclN
            (fun poolIn hclIn _ => by
              cases hf : fuel - 1 with
              | zero => omega
              | succ f1 =>
                by_cases hmemL : iL ∈ poolIn
                · exact ⟨poolIn, by simp [poolDFSCheck, hmemL], hclIn, fun _ hx => hx⟩
                · have hgetL : bExt.nodes[iL]? = some (.leaf (ajpuCyclePos k ca cb cc)) := by
                    have hext1 : b1.Extends bExt := b1.extends_trans hext12 (b2.extends_trans hext23 hextExt)
                    rw [PoolBuilder.getElem?_eq_of_extends hext1 (by simp [iL, b1, PoolBuilder.pushLeaf])]
                    simp [iL, b1, PoolBuilder.pushLeaf]
                  have hdfsL : poolDFSCheck bExt.nodes (f1 + 1) (ajpuRho k ca cb cc :: pathVars)
                      poolIn iL = some (iL :: poolIn) := by
                    simp [poolDFSCheck, hmemL, hgetL]
                  exact ⟨iL :: poolIn, by simpa [hf] using hdfsL,
                    poolDFSCheck_poolClosed bExt.nodes hclIn (by simpa [hf] using hdfsL),
                    fun _ hx => List.mem_cons_of_mem _ hx⟩)
            (fun pool1 hcl1 _ => by
              cases hf : fuel - 1 with
              | zero => omega
              | succ f1 =>
                by_cases hmemR : iR ∈ pool1
                · exact ⟨pool1, by simp [poolDFSCheck, hmemR], hcl1, fun _ hx => hx⟩
                · have hgetR : bExt.nodes[iR]? = some (.leaf (ajpuCycleNeg k ca cb cc)) := by
                    have hext2 : b2.Extends bExt := b2.extends_trans hext23 hextExt
                    rw [PoolBuilder.getElem?_eq_of_extends hext2 (by simp [iR, b2, PoolBuilder.pushLeaf])]
                    simp [iR, b2, PoolBuilder.pushLeaf]
                  have hdfsR : poolDFSCheck bExt.nodes (f1 + 1) (ajpuRho k ca cb cc :: pathVars)
                      pool1 iR = some (iR :: pool1) := by
                    simp [poolDFSCheck, hmemR, hgetR]
                  exact ⟨iR :: pool1, by simpa [hf] using hdfsR,
                    poolDFSCheck_poolClosed bExt.nodes hcl1 (by simpa [hf] using hdfsR),
                    fun _ hx => List.mem_cons_of_mem _ hx⟩)
        exact ⟨pool', hdfs, hcl', hsub'⟩

private def buildGtBaseLoop {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (i : Fin (ajpuN k)) (hiM : i ∈ M)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) (cur : Nat)
    (us : List (Fin (ajpuN k))) (hus : ∀ u ∈ us, u ∉ M)
    (hcur : cur < b.nodes.length) : PoolBuilder (ajpuGtCNF k) × Nat :=
  match us with
  | [] => (b, cur)
  | u :: us' =>
    have hu_nm : u ∉ M := hus u List.mem_cons_self
    have hiu : i ≠ u := fun h => hu_nm (h ▸ hiM)
    have hus' : ∀ w ∈ us', w ∉ M := fun w hw => hus w (List.mem_cons_of_mem u hw)
    if hj : J u = i then
      let b1 := b.pushLeaf (gtAsymClause (ajpuN k) i u) (gtAsymClause_mem_ajpuGtCNF hiu)
      let iR := b.nodes.length
      have hcur1 : cur < b1.nodes.length := by simp [b1, PoolBuilder.pushLeaf]; omega
      have hiR1 : iR < b1.nodes.length := by simp [iR, b1, PoolBuilder.pushLeaf]
      let b2 := resolveOnPivot b1 (gtVar (ajpuN k) i u) cur iR true hcur1 hiR1
      have hext_st2 : st.builder.Extends b2 :=
        st.builder.extends_trans hext_st
          (b.extends_trans (b.pushLeaf_extends _ _) (resolveOnPivot_extends b1 _ _ _ _ hcur1 hiR1))
      have hnxt : b1.nodes.length < b2.nodes.length := by
        rw [resolveOnPivot_length]; omega
      buildGtBaseLoop st M J ρ hinv i hiM b2 hext_st2 b1.nodes.length us' hus' hnxt
    else
      have hJu_M : J u ∈ M := (hinv.J_witness u hu_nm).1
      have huJ : u ≠ J u := fun h => hu_nm (h ▸ hJu_M)
      have hiJ : i ≠ J u := fun h => hj h.symm
      let res := useCycInP st b ρ i u (J u) hiu huJ hiJ
      have hres := useCycInP_bounds st b hext_st ρ i u (J u) hiu huJ hiJ
      let b1 := res.1
      let cycIdx := res.2
      have hext01 : b.Extends b1 := hres.1
      have hlen01 : b.nodes.length ≤ b1.nodes.length := by
        rcases hext01 with ⟨tl, htl⟩; rw [htl, List.length_append]; omega
      have hcur1 : cur < b1.nodes.length := Nat.lt_of_lt_of_le hcur hlen01
      have hcyc1 : cycIdx < b1.nodes.length := hres.2.2
      let b2 := resolveOnPivot b1 (gtVar (ajpuN k) i u) cur cycIdx true hcur1 hcyc1
      have hext12 : b1.Extends b2 := resolveOnPivot_extends b1 _ _ _ _ hcur1 hcyc1
      have hext_st2 : st.builder.Extends b2 :=
        st.builder.extends_trans hext_st (b.extends_trans hext01 hext12)
      have hnxt : b1.nodes.length < b2.nodes.length := by
        rw [resolveOnPivot_length]; omega
      buildGtBaseLoop st M J ρ hinv i hiM b2 hext_st2 b1.nodes.length us' hus' hnxt

private theorem buildGtBaseLoop_spec {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (i : Fin (ajpuN k)) (hiM : i ∈ M)
    (hcoll : findCollision st M J ρ = none)
    (us : List (Fin (ajpuN k))) (hus_nd : us.Nodup)
    (hus : ∀ u ∈ us, u ∉ M ∧ ρ (gtVar (ajpuN k) i u) = none) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (cur : Nat) (hcur : cur < b.nodes.length),
      (∀ lt ∈ b.clauses.getD cur [],
        AllowedM M ρ M.length i lt ∨ ∃ u ∈ us, lt = ⟨gtVar (ajpuN k) i u, true⟩) →
      (∀ (bExt : PoolBuilder (ajpuGtCNF k)), b.Extends bExt →
        ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
          b.nodes.length ≤ fuel →
          PoolClosed bExt.nodes poolIn →
          st.pool ⊆ poolIn →
          (∀ v ∈ pv, v ∈ stageVars M M.length ∨ ρ v ≠ none ∨
            ∃ w ∈ us, v = gtVar (ajpuN k) i w) →
          ∃ pool',
            poolDFSCheck bExt.nodes fuel pv poolIn cur = some pool' ∧
            PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') →
      let res := buildGtBaseLoop st M J ρ hinv i hiM b hext_st cur us (fun u hu => (hus u hu).1) hcur
      b.Extends res.1 ∧
      res.1.nodes.length ≤ b.nodes.length + 4 * us.length ∧
      res.2 < res.1.nodes.length ∧
      (∀ lt ∈ res.1.clauses.getD res.2 [], AllowedM M ρ M.length i lt) ∧
      (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.Extends bExt →
        ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
          res.1.nodes.length ≤ fuel →
          PoolClosed bExt.nodes poolIn →
          st.pool ⊆ poolIn →
          (∀ v ∈ pv, v ∈ stageVars M M.length ∨ ρ v ≠ none) →
          ∃ pool',
            poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
            PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') := by
  induction us with
  | nil =>
    intro b hext_st cur hcur hcl hdfs
    dsimp only [buildGtBaseLoop]
    refine ⟨b.extends_refl, by simp, hcur, ?_, ?_⟩
    · intro lt hlt
      rcases hcl lt hlt with ha | ⟨w, hw, _⟩
      · exact ha
      · cases hw
    · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
      exact hdfs bExt hextExt hfuel hclN hsub (fun v hv => by
        rcases hpv v hv with hs | hne
        · exact Or.inl hs
        · exact Or.inr (Or.inl hne))
  | cons u us' ih =>
    intro b hext_st cur hcur hcl hdfs
    have hu_prop := hus u List.mem_cons_self
    have hu_nm : u ∉ M := hu_prop.1
    have hu_none : ρ (gtVar (ajpuN k) i u) = none := hu_prop.2
    have hiu : i ≠ u := fun h => hu_nm (h ▸ hiM)
    have hus'_nd : us'.Nodup := (List.nodup_cons.mp hus_nd).2
    have hu_nin_us' : u ∉ us' := (List.nodup_cons.mp hus_nd).1
    have hus' : ∀ w ∈ us', w ∉ M ∧ ρ (gtVar (ajpuN k) i w) = none :=
      fun w hw => hus w (List.mem_cons_of_mem u hw)
    have hpivot_nin : ∀ {pv : List (Fin (ajpuN k * ajpuN k))},
        (∀ v ∈ pv, v ∈ stageVars M M.length ∨ ρ v ≠ none ∨
          ∃ w ∈ us', v = gtVar (ajpuN k) i w) →
        gtVar (ajpuN k) i u ∉ pv := by
      intro pv hpv hmem
      rcases hpv _ hmem with hs | hne | ⟨w, hw, heq⟩
      · obtain ⟨_, b0, _, hb0, _, _, _, hgt⟩ := mem_stageVars_iff.mp hs
        exact hu_nm ((gtVar_injective hgt).2 ▸ List.getElem_mem hb0)
      · exact hne hu_none
      · exact hu_nin_us' ((gtVar_injective heq).2 ▸ hw)
    by_cases hj : J u = i
    · let b1 := b.pushLeaf (gtAsymClause (ajpuN k) i u) (gtAsymClause_mem_ajpuGtCNF hiu)
      let iR := b.nodes.length
      have hcur1 : cur < b1.nodes.length := by simp [b1, PoolBuilder.pushLeaf]; omega
      have hiR1 : iR < b1.nodes.length := by simp [iR, b1, PoolBuilder.pushLeaf]
      let b2 := resolveOnPivot b1 (gtVar (ajpuN k) i u) cur iR true hcur1 hiR1
      have hext01 : b.Extends b1 := b.pushLeaf_extends _ _
      have hext12 : b1.Extends b2 := resolveOnPivot_extends b1 _ _ _ _ hcur1 hiR1
      have hext02 : b.Extends b2 := b.extends_trans hext01 hext12
      have hext_st2 : st.builder.Extends b2 := st.builder.extends_trans hext_st hext02
      have hlen1 : b1.nodes.length = b.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
      have hlen2 : b2.nodes.length = b.nodes.length + 2 := by
        rw [resolveOnPivot_length, hlen1]
      have hnxt : b1.nodes.length < b2.nodes.length := by rw [resolveOnPivot_length]; omega
      have hcl2 : ∀ lt ∈ b2.clauses.getD b1.nodes.length [],
          AllowedM M ρ M.length i lt ∨ ∃ w ∈ us', lt = ⟨gtVar (ajpuN k) i w, true⟩ := by
        intro lt hlt
        rcases resolveOnPivot_clause_sub b1 (gtVar (ajpuN k) i u) cur iR true hcur1 hiR1 lt hlt with
          ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
        · rw [PoolBuilder.clause_getD_eq_of_extends hext01 hcur] at hlL
          rcases hcl lt hlL with ha | ⟨w, hw, heqw⟩
          · exact Or.inl ha
          · rcases List.mem_cons.mp hw with rfl | hws
            · exact absurd heqw hneL
            · exact Or.inr ⟨w, hws, heqw⟩
        · have hlR' : lt ∈ gtAsymClause (ajpuN k) i u := by
            rwa [b.pushLeaf_clause _ _] at hlR
          dsimp only [gtAsymClause] at hlR'
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlR'
          rcases hlR' with rfl | rfl
          · exact absurd rfl hneR
          · have hJw := (hinv.J_witness u hu_nm).2
            rw [hj] at hJw
            exact Or.inl (Or.inl (by simpa [litFalsified] using hJw))
      have hdfs2 : ∀ (bExt : PoolBuilder (ajpuGtCNF k)), b2.Extends bExt →
          ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
            b2.nodes.length ≤ fuel →
            PoolClosed bExt.nodes poolIn →
            st.pool ⊆ poolIn →
            (∀ v ∈ pv, v ∈ stageVars M M.length ∨ ρ v ≠ none ∨
              ∃ w ∈ us', v = gtVar (ajpuN k) i w) →
            ∃ pool',
              poolDFSCheck bExt.nodes fuel pv poolIn b1.nodes.length = some pool' ∧
              PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' := by
        intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
        have hnin : gtVar (ajpuN k) i u ∉ pv := hpivot_nin hpv
        have hfuel' : b1.nodes.length + 1 ≤ fuel := by omega
        obtain ⟨pool', hdfs', hcl', hsub', _⟩ :=
          resolveOnPivot_dfs b1 (gtVar (ajpuN k) i u) cur iR true hcur1 hiR1 bExt hextExt
            hfuel' hnin hclN
            (fun pool0 hcl0 hsub0 => by
              refine hdfs bExt (b.extends_trans hext02 hextExt) (by omega) hcl0
                (fun x hx => hsub0 (hsub hx)) (fun v hv => ?_)
              rcases List.mem_cons.mp hv with rfl | hv_pv
              · exact Or.inr (Or.inr ⟨u, List.mem_cons_self, rfl⟩)
              · rcases hpv v hv_pv with hs | hne | ⟨w, hw, heqw⟩
                · exact Or.inl hs
                · exact Or.inr (Or.inl hne)
                · exact Or.inr (Or.inr ⟨w, List.mem_cons_of_mem u hw, heqw⟩))
            (fun pool1 hcl1 _ => by
              cases hf : fuel - 1 with
              | zero => omega
              | succ f1 =>
                by_cases hmemR : iR ∈ pool1
                · exact ⟨pool1, by simp [poolDFSCheck, hmemR], hcl1, fun _ hx => hx⟩
                · have hgetR : bExt.nodes[iR]? = some (.leaf (gtAsymClause (ajpuN k) i u)) := by
                    rw [PoolBuilder.getElem?_eq_of_extends (b1.extends_trans hext12 hextExt) hiR1]
                    simp [iR, b1, PoolBuilder.pushLeaf]
                  have hdfsR : poolDFSCheck bExt.nodes (f1 + 1) (gtVar (ajpuN k) i u :: pv)
                      pool1 iR = some (iR :: pool1) := by
                    simp [poolDFSCheck, hmemR, hgetR]
                  exact ⟨iR :: pool1, by simpa [hf] using hdfsR,
                    poolDFSCheck_poolClosed bExt.nodes hcl1 (by simpa [hf] using hdfsR),
                    fun _ hx => List.mem_cons_of_mem _ hx⟩)
        exact ⟨pool', hdfs', hcl', hsub'⟩
      have hih := ih hus'_nd hus' b2 hext_st2 b1.nodes.length hnxt hcl2 hdfs2
      dsimp only [buildGtBaseLoop]
      simp only [hj, ↓reduceDIte]
      refine ⟨b.extends_trans hext02 hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
      exact Nat.le_trans hih.2.1 (by rw [hlen2, List.length_cons]; omega)
    · have hJu_M : J u ∈ M := (hinv.J_witness u hu_nm).1
      have huJ : u ≠ J u := fun h => hu_nm (h ▸ hJu_M)
      have hiJ : i ≠ J u := fun h => hj h.symm
      let resC := useCycInP st b ρ i u (J u) hiu huJ hiJ
      have hresC := useCycInP_spec st b hext_st M ρ i u (J u) hiu huJ hiJ
        (findCollision_none_gamma hcoll hiM hu_nm hu_none hj)
      let b1 := resC.1
      let cycIdx := resC.2
      have hext01 : b.Extends b1 := hresC.1
      have hlen01 : b.nodes.length ≤ b1.nodes.length := by
        rcases hext01 with ⟨tl, htl⟩; rw [htl, List.length_append]; omega
      have hcur1 : cur < b1.nodes.length := Nat.lt_of_lt_of_le hcur hlen01
      have hcyc1 : cycIdx < b1.nodes.length := hresC.2.2.1
      let b2 := resolveOnPivot b1 (gtVar (ajpuN k) i u) cur cycIdx true hcur1 hcyc1
      have hext12 : b1.Extends b2 := resolveOnPivot_extends b1 _ _ _ _ hcur1 hcyc1
      have hext02 : b.Extends b2 := b.extends_trans hext01 hext12
      have hext_st2 : st.builder.Extends b2 := st.builder.extends_trans hext_st hext02
      have hlen2 : b2.nodes.length = b1.nodes.length + 1 := resolveOnPivot_length b1 _ _ _ _ hcur1 hcyc1
      have hnxt : b1.nodes.length < b2.nodes.length := by rw [hlen2]; omega
      have hcl2 : ∀ lt ∈ b2.clauses.getD b1.nodes.length [],
          AllowedM M ρ M.length i lt ∨ ∃ w ∈ us', lt = ⟨gtVar (ajpuN k) i w, true⟩ := by
        intro lt hlt
        rcases resolveOnPivot_clause_sub b1 (gtVar (ajpuN k) i u) cur cycIdx true hcur1 hcyc1 lt hlt with
          ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
        · rw [PoolBuilder.clause_getD_eq_of_extends hext01 hcur] at hlL
          rcases hcl lt hlL with ha | ⟨w, hw, heqw⟩
          · exact Or.inl ha
          · rcases List.mem_cons.mp hw with rfl | hws
            · exact absurd heqw hneL
            · exact Or.inr ⟨w, hws, heqw⟩
        · rcases hresC.2.2.2.1 lt hlR with hcyc_lt | hfal_lt
          · dsimp only [cycClause] at hcyc_lt
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcyc_lt
            rcases hcyc_lt with rfl | rfl | rfl
            · exact absurd rfl hneR
            · have hJw := (hinv.J_witness u hu_nm).2
              exact Or.inl (Or.inl (by simpa [litFalsified] using hJw))
            · have hpos : ∃ (jIdx : Nat) (hjIdx : jIdx < M.length), M[jIdx] = J u :=
                List.getElem_of_mem hJu_M
              rcases hpos with ⟨jIdx, hjIdx, heqJ⟩
              refine Or.inl (Or.inr ⟨jIdx, hjIdx, hjIdx, ?_, Or.inr (by rw [heqJ])⟩)
              intro h
              exact hj (heqJ.symm.trans h)
          · exact Or.inl (Or.inl hfal_lt)
      have hdfs2 : ∀ (bExt : PoolBuilder (ajpuGtCNF k)), b2.Extends bExt →
          ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
            b2.nodes.length ≤ fuel →
            PoolClosed bExt.nodes poolIn →
            st.pool ⊆ poolIn →
            (∀ v ∈ pv, v ∈ stageVars M M.length ∨ ρ v ≠ none ∨
              ∃ w ∈ us', v = gtVar (ajpuN k) i w) →
            ∃ pool',
              poolDFSCheck bExt.nodes fuel pv poolIn b1.nodes.length = some pool' ∧
              PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' := by
        intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
        have hnin : gtVar (ajpuN k) i u ∉ pv := hpivot_nin hpv
        have hfuel' : b1.nodes.length + 1 ≤ fuel := by rw [← hlen2]; exact hfuel
        obtain ⟨pool', hdfs', hcl', hsub', _⟩ :=
          resolveOnPivot_dfs b1 (gtVar (ajpuN k) i u) cur cycIdx true hcur1 hcyc1 bExt hextExt
            hfuel' hnin hclN
            (fun pool0 hcl0 hsub0 => by
              refine hdfs bExt (b.extends_trans hext02 hextExt) (by omega) hcl0
                (fun x hx => hsub0 (hsub hx)) (fun v hv => ?_)
              rcases List.mem_cons.mp hv with rfl | hv_pv
              · exact Or.inr (Or.inr ⟨u, List.mem_cons_self, rfl⟩)
              · rcases hpv v hv_pv with hs | hne | ⟨w, hw, heqw⟩
                · exact Or.inl hs
                · exact Or.inr (Or.inl hne)
                · exact Or.inr (Or.inr ⟨w, List.mem_cons_of_mem u hw, heqw⟩))
            (fun pool1 hcl1 hsub1 => by
              have hle_b1 : b1.nodes.length ≤ fuel - 1 := by
                dsimp only [b1, b2] at hfuel hlen2 ⊢; omega
              refine hresC.2.2.2.2 bExt (b1.extends_trans hext12 hextExt) hle_b1 hcl1
                (fun x hx => hsub1 (hsub hx)) (fun v hv => ?_)
              rcases List.mem_cons.mp hv with rfl | hv_pv
              · exact Or.inl (mem_poolVarsOfP_iff.mpr (Or.inr ⟨i, hiM, u, hu_nm, hu_none, rfl⟩))
              · rcases hpv v hv_pv with hs | hne | ⟨w, hw, heqw⟩
                · exact Or.inl (stageVars_sub_poolVarsOfP hinv.M_nodup hs)
                · exact Or.inr hne
                · have hw_prop := hus' w hw
                  exact Or.inl (mem_poolVarsOfP_iff.mpr
                    (Or.inr ⟨i, hiM, w, hw_prop.1, hw_prop.2, heqw⟩)))
        exact ⟨pool', hdfs', hcl', hsub'⟩
      have hih := ih hus'_nd hus' b2 hext_st2 b1.nodes.length hnxt hcl2 hdfs2
      dsimp only [buildGtBaseLoop]
      simp only [hj, ↓reduceDIte]
      refine ⟨b.extends_trans hext02 hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
      have hlen1_le : b1.nodes.length ≤ b.nodes.length + 3 := hresC.2.1
      exact Nat.le_trans hih.2.1 (by rw [hlen2, List.length_cons]; omega)

private def buildGtBaseM {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (i : Fin (ajpuN k)) (hiM : i ∈ M)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) :
    PoolBuilder (ajpuGtCNF k) × Nat :=
  let us := (List.finRange (ajpuN k)).filter
    (fun u => decide (u ∉ M) && decide (ρ (gtVar (ajpuN k) i u) = none))
  let b1 := b.pushLeaf (gtNoMaxClause (ajpuN k) i) (gtNoMaxClause_mem_ajpuGtCNF i)
  have hext_st1 : st.builder.Extends b1 := st.builder.extends_trans hext_st (b.pushLeaf_extends _ _)
  have hus : ∀ u ∈ us, u ∉ M := fun u hu => by
    simp only [us, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu
    exact hu.2.1
  have hcur : b.nodes.length < b1.nodes.length := by simp [b1, PoolBuilder.pushLeaf]
  buildGtBaseLoop st M J ρ hinv i hiM b1 hext_st1 b.nodes.length us hus hcur

private theorem buildGtBaseM_spec {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (i : Fin (ajpuN k)) (hiM : i ∈ M)
    (hcoll : findCollision st M J ρ = none)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) :
    let res := buildGtBaseM st M J ρ hinv i hiM b hext_st
    b.Extends res.1 ∧
    res.1.nodes.length ≤ b.nodes.length + 4 * ajpuN k + 1 ∧
    res.2 < res.1.nodes.length ∧
    (∀ lt ∈ res.1.clauses.getD res.2 [], AllowedM M ρ M.length i lt) ∧
    (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        res.1.nodes.length ≤ fuel →
        PoolClosed bExt.nodes poolIn →
        st.pool ⊆ poolIn →
        (∀ v ∈ pv, v ∈ stageVars M M.length ∨ ρ v ≠ none) →
        ∃ pool',
          poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') := by
  dsimp only [buildGtBaseM]
  let us := (List.finRange (ajpuN k)).filter
    (fun u => decide (u ∉ M) && decide (ρ (gtVar (ajpuN k) i u) = none))
  let b1 := b.pushLeaf (gtNoMaxClause (ajpuN k) i) (gtNoMaxClause_mem_ajpuGtCNF i)
  have hext01 : b.Extends b1 := b.pushLeaf_extends _ _
  have hext_st1 : st.builder.Extends b1 := st.builder.extends_trans hext_st hext01
  have hus_nd : us.Nodup := (List.nodup_finRange _).filter _
  have hus_spec : ∀ u ∈ us, u ∉ M ∧ ρ (gtVar (ajpuN k) i u) = none := by
    intro u hu
    simp only [us, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu
    exact hu.2
  have hcur : b.nodes.length < b1.nodes.length := by simp [b1, PoolBuilder.pushLeaf]
  have hcl1 : ∀ lt ∈ b1.clauses.getD b.nodes.length [],
      AllowedM M ρ M.length i lt ∨ ∃ u ∈ us, lt = ⟨gtVar (ajpuN k) i u, true⟩ := by
    intro lt hlt
    rw [b.pushLeaf_clause _ _] at hlt
    dsimp only [gtNoMaxClause] at hlt
    obtain ⟨v, hv_flt, rfl⟩ := List.mem_map.mp hlt
    have hvi : v ≠ i := of_decide_eq_true (List.mem_filter.mp hv_flt).2
    by_cases hvM : v ∈ M
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvM
      exact Or.inl (Or.inr ⟨j, hj, hj, hvi, Or.inl rfl⟩)
    · cases hval : ρ (gtVar (ajpuN k) i v) with
      | some bVal =>
        cases bVal with
        | true => exact absurd hval (hinv.M_no_true i hiM v)
        | false => exact Or.inl (Or.inl (by simpa [litFalsified] using hval))
      | none =>
        refine Or.inr ⟨v, ?_, rfl⟩
        simp only [us, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hvM, hval⟩
  have hdfs1 : ∀ (bExt : PoolBuilder (ajpuGtCNF k)), b1.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        b1.nodes.length ≤ fuel →
        PoolClosed bExt.nodes poolIn →
        st.pool ⊆ poolIn →
        (∀ v ∈ pv, v ∈ stageVars M M.length ∨ ρ v ≠ none ∨
          ∃ w ∈ us, v = gtVar (ajpuN k) i w) →
        ∃ pool',
          poolDFSCheck bExt.nodes fuel pv poolIn b.nodes.length = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' := by
    intro bExt hextExt fuel pv poolIn hfuel hclN _ _
    cases fuel with
    | zero => simp [b1, PoolBuilder.pushLeaf] at hfuel
    | succ f =>
      by_cases hmem : b.nodes.length ∈ poolIn
      · exact ⟨poolIn, by simp [poolDFSCheck, hmem], hclN, fun _ hx => hx⟩
      · have hget : bExt.nodes[b.nodes.length]? = some (.leaf (gtNoMaxClause (ajpuN k) i)) := by
          rw [PoolBuilder.getElem?_eq_of_extends hextExt hcur]
          simp [b1, PoolBuilder.pushLeaf]
        have hdfs : poolDFSCheck bExt.nodes (f + 1) pv poolIn b.nodes.length =
            some (b.nodes.length :: poolIn) := by
          simp [poolDFSCheck, hmem, hget]
        exact ⟨b.nodes.length :: poolIn, hdfs, poolDFSCheck_poolClosed bExt.nodes hclN hdfs,
          fun _ hx => List.mem_cons_of_mem _ hx⟩
  have hloop := buildGtBaseLoop_spec st M J ρ hinv i hiM hcoll us hus_nd hus_spec
    b1 hext_st1 b.nodes.length hcur hcl1 hdfs1
  have hus_len : us.length ≤ ajpuN k := by
    have hnd := nodup_length_le_of_subset us (List.finRange (ajpuN k)) hus_nd
      (fun x hx => (List.mem_filter.mp hx).1)
    simpa [List.length_finRange] using hnd
  have hlen1 : b1.nodes.length = b.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
  refine ⟨b.extends_trans hext01 hloop.1, ?_, hloop.2.2.1, hloop.2.2.2.1, hloop.2.2.2.2⟩
  exact Nat.le_trans hloop.2.1 (by dsimp only [us, b1] at *; rw [hlen1]; omega)

private theorem buildGtBaseLoop_extends {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (i : Fin (ajpuN k)) (hiM : i ∈ M)
    (us : List (Fin (ajpuN k))) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (cur : Nat) (hus : ∀ u ∈ us, u ∉ M) (hcur : cur < b.nodes.length),
      b.Extends (buildGtBaseLoop st M J ρ hinv i hiM b hext_st cur us hus hcur).1 := by
  induction us with
  | nil =>
    intro b _ cur _ _; exact b.extends_refl
  | cons u us' ih =>
    intro b hext_st cur hus hcur
    dsimp only [buildGtBaseLoop]
    split
    · exact b.extends_trans (b.extends_trans (b.pushLeaf_extends _ _)
        (resolveOnPivot_extends _ _ _ _ _ _ _)) (ih _ _ _ _ _)
    · have hu_nm : u ∉ M := hus u List.mem_cons_self
      have hiu : i ≠ u := fun h => hu_nm (h ▸ hiM)
      have hJu_M : J u ∈ M := (hinv.J_witness u hu_nm).1
      have huJ : u ≠ J u := fun h => hu_nm (h ▸ hJu_M)
      rename_i hj
      have hiJ : i ≠ J u := fun h => hj h.symm
      have hres := useCycInP_bounds st b hext_st ρ i u (J u) hiu huJ hiJ
      exact b.extends_trans (b.extends_trans hres.1 (resolveOnPivot_extends _ _ _ _ _ _ _))
        (ih _ _ _ _ _)

private theorem buildGtBaseM_extends {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (i : Fin (ajpuN k)) (hiM : i ∈ M)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) :
    b.Extends (buildGtBaseM st M J ρ hinv i hiM b hext_st).1 :=
  b.extends_trans (b.pushLeaf_extends _ _) (buildGtBaseLoop_extends st M J ρ hinv i hiM _ _ _ _ _ _)

private def buildBaseList {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (b : PoolBuilder (ajpuGtCNF k))
    (hext_st : st.builder.Extends b)
    (ms : List (Fin (ajpuN k))) (hms : ∀ m ∈ ms, m ∈ M) :
    PoolBuilder (ajpuGtCNF k) × List Nat :=
  match ms with
  | [] => (b, [])
  | m :: ms' =>
    have hmM : m ∈ M := hms m List.mem_cons_self
    have hms' : ∀ x ∈ ms', x ∈ M := fun x hx => hms x (List.mem_cons_of_mem m hx)
    let r1 := buildGtBaseM st M J ρ hinv m hmM b hext_st
    have hext_st1 : st.builder.Extends r1.1 :=
      st.builder.extends_trans hext_st (buildGtBaseM_extends st M J ρ hinv m hmM b hext_st)
    let r2 := buildBaseList st M J ρ hinv r1.1 hext_st1 ms' hms'
    (r2.1, r1.2 :: r2.2)

private theorem buildBaseList_extends {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (ms : List (Fin (ajpuN k))) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (hms : ∀ m ∈ ms, m ∈ M),
      b.Extends (buildBaseList st M J ρ hinv b hext_st ms hms).1 := by
  induction ms with
  | nil => intro b _ _; exact b.extends_refl
  | cons m ms' ih =>
    intro b hext_st hms
    dsimp only [buildBaseList]
    exact b.extends_trans (buildGtBaseM_extends st M J ρ hinv m _ b hext_st)
      (ih _ _ _)

private theorem buildBaseList_spec {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (hcoll : findCollision st M J ρ = none)
    (ms : List (Fin (ajpuN k))) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (hms : ∀ m ∈ ms, m ∈ M),
      let res := buildBaseList st M J ρ hinv b hext_st ms hms
      b.Extends res.1 ∧
      res.1.nodes.length ≤ b.nodes.length + ms.length * (4 * ajpuN k + 1) ∧
      res.2.length = ms.length ∧
      (∀ (idx : Nat) (hidx : idx < ms.length),
        ∃ nodeIdx, res.2[idx]? = some nodeIdx ∧
        nodeIdx < res.1.nodes.length ∧
        (∀ lt ∈ res.1.clauses.getD nodeIdx [], AllowedM M ρ M.length ms[idx] lt) ∧
        (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.Extends bExt →
          ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
            res.1.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
            (∀ v ∈ pv, v ∈ stageVars M M.length ∨ ρ v ≠ none) →
            ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn nodeIdx = some pool' ∧
              PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool')) := by
  induction ms with
  | nil =>
    intro b _ _
    dsimp only [buildBaseList]
    refine ⟨b.extends_refl, by simp, rfl, fun idx hidx => by simp at hidx⟩
  | cons m ms' ih =>
    intro b hext_st hms
    have hmM : m ∈ M := hms m List.mem_cons_self
    have hms' : ∀ x ∈ ms', x ∈ M := fun x hx => hms x (List.mem_cons_of_mem m hx)
    let r1 := buildGtBaseM st M J ρ hinv m hmM b hext_st
    have hr1 := buildGtBaseM_spec st M J ρ hinv m hmM hcoll b hext_st
    have hext_st1 : st.builder.Extends r1.1 := st.builder.extends_trans hext_st hr1.1
    have hr2 := ih r1.1 hext_st1 hms'
    let r2 := buildBaseList st M J ρ hinv r1.1 hext_st1 ms' hms'
    have hlen1 : r1.1.nodes.length ≤ b.nodes.length + 4 * ajpuN k + 1 := hr1.2.1
    have hlen2 : r2.1.nodes.length ≤ r1.1.nodes.length + ms'.length * (4 * ajpuN k + 1) :=
      hr2.2.1
    have hlen_ext2 : r1.1.nodes.length ≤ r2.1.nodes.length := by
      rcases hr2.1 with ⟨tl, htl⟩; rw [htl, List.length_append]; omega
    have hr2_len : r2.2.length = ms'.length := hr2.2.2.1
    dsimp only [buildBaseList]
    refine ⟨b.extends_trans hr1.1 hr2.1, ?_, ?_, ?_⟩
    · calc (buildBaseList st M J ρ hinv r1.1 _ ms' hms').1.nodes.length
          ≤ r1.1.nodes.length + ms'.length * (4 * ajpuN k + 1) := hlen2
        _ ≤ b.nodes.length + 4 * ajpuN k + 1 + ms'.length * (4 * ajpuN k + 1) := by omega
        _ = b.nodes.length + (ms'.length + 1) * (4 * ajpuN k + 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [List.length_cons]
      exact congrArg (· + 1) hr2_len
    · intro idx hidx
      cases idx with
      | zero =>
        refine ⟨r1.2, rfl, Nat.lt_of_lt_of_le hr1.2.2.1 hlen_ext2, ?_, ?_⟩
        · intro lt hlt
          rw [PoolBuilder.clause_getD_eq_of_extends hr2.1 hr1.2.2.1] at hlt
          exact hr1.2.2.2.1 lt hlt
        · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
          have hfuel1 : r1.1.nodes.length ≤ fuel := Nat.le_trans hlen_ext2 hfuel
          exact hr1.2.2.2.2 bExt (r1.1.extends_trans hr2.1 hextExt) hfuel1 hclN hsub hpv
      | succ j =>
        exact hr2.2.2.2 j (by simp at hidx; exact hidx)

private def elimJLoop {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hnodup : M.Nodup)
    (t : Nat) (ht_M : t < M.length) (m : Nat) (hm_t : m < t)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) (cur : Nat)
    (js : List Nat) (hjs : ∀ j ∈ js, j < t ∧ j ≠ m)
    (hcur : cur < b.nodes.length) : PoolBuilder (ajpuGtCNF k) × Nat :=
  match js with
  | [] => (b, cur)
  | j :: js' =>
    have hj_prop := hjs j List.mem_cons_self
    have hj_t : j < t := hj_prop.1
    have hjm : j ≠ m := hj_prop.2
    have hj_M : j < M.length := Nat.lt_trans hj_t ht_M
    have hm_M : m < M.length := Nat.lt_trans hm_t ht_M
    have hjt_ne : M[j] ≠ M[t] := fun h => (by omega : j ≠ t) ((List.Nodup.getElem_inj_iff hnodup).mp h)
    have htj_ne : M[t] ≠ M[j] := hjt_ne.symm
    have hjm_ne : M[j] ≠ M[m] := fun h => hjm ((List.Nodup.getElem_inj_iff hnodup).mp h)
    have htm_ne : M[t] ≠ M[m] := fun h => (by omega : t ≠ m) ((List.Nodup.getElem_inj_iff hnodup).mp h)
    let b1 := b.pushLeaf (gtTotClause (ajpuN k) M[j] M[t]) (gtTotClause_mem_ajpuGtCNF hjt_ne)
    let iTot := b.nodes.length
    have hcur1 : cur < b1.nodes.length := by simp [b1, PoolBuilder.pushLeaf]; omega
    have hiTot1 : iTot < b1.nodes.length := by simp [iTot, b1, PoolBuilder.pushLeaf]
    let b2 := resolveOnPivot b1 (gtVar (ajpuN k) M[j] M[t]) iTot cur false hiTot1 hcur1
    let cur1 := b1.nodes.length
    have hext02 : b.Extends b2 :=
      b.extends_trans (b.pushLeaf_extends _ _) (resolveOnPivot_extends b1 _ _ _ _ hiTot1 hcur1)
    have hext_st2 : st.builder.Extends b2 := st.builder.extends_trans hext_st hext02
    have hcur1_lt : cur1 < b2.nodes.length := by simp [cur1, b2, resolveOnPivot_length]
    let resC := useCycInP st b2 ρ M[t] M[j] M[m] htj_ne hjm_ne htm_ne
    have hresC := useCycInP_bounds st b2 hext_st2 ρ M[t] M[j] M[m] htj_ne hjm_ne htm_ne
    let b3 := resC.1
    let cycIdx := resC.2
    have hlen23 : b2.nodes.length ≤ b3.nodes.length := by
      rcases hresC.1 with ⟨tl, htl⟩; rw [htl, List.length_append]; omega
    have hcur1_3 : cur1 < b3.nodes.length := Nat.lt_of_lt_of_le hcur1_lt hlen23
    have hcyc_3 : cycIdx < b3.nodes.length := hresC.2.2
    let b4 := resolveOnPivot b3 (gtVar (ajpuN k) M[t] M[j]) cur1 cycIdx true hcur1_3 hcyc_3
    have hext24 : b2.Extends b4 :=
      b2.extends_trans hresC.1 (resolveOnPivot_extends b3 _ _ _ _ hcur1_3 hcyc_3)
    have hext_st4 : st.builder.Extends b4 := st.builder.extends_trans hext_st2 hext24
    have hnxt : b3.nodes.length < b4.nodes.length := by rw [resolveOnPivot_length]; omega
    have hjs' : ∀ w ∈ js', w < t ∧ w ≠ m := fun w hw => hjs w (List.mem_cons_of_mem j hw)
    elimJLoop st M ρ hnodup t ht_M m hm_t b4 hext_st4 b3.nodes.length js' hjs' hnxt

private theorem elimJLoop_extends {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hnodup : M.Nodup)
    (t : Nat) (ht_M : t < M.length) (m : Nat) (hm_t : m < t) (js : List Nat) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) (cur : Nat)
      (hjs : ∀ j ∈ js, j < t ∧ j ≠ m) (hcur : cur < b.nodes.length),
      b.Extends (elimJLoop st M ρ hnodup t ht_M m hm_t b hext_st cur js hjs hcur).1 := by
  induction js with
  | nil => intro b _ cur _ _; exact b.extends_refl
  | cons j js' ih =>
    intro b hext_st cur hjs hcur
    dsimp only [elimJLoop]
    have hj_prop := hjs j List.mem_cons_self
    have hj_t : j < t := hj_prop.1
    have hjm : j ≠ m := hj_prop.2
    have hj_M : j < M.length := Nat.lt_trans hj_t ht_M
    have hm_M : m < M.length := Nat.lt_trans hm_t ht_M
    have hjt_ne : M[j] ≠ M[t] := fun h => (by omega : j ≠ t) ((List.Nodup.getElem_inj_iff hnodup).mp h)
    have htj_ne : M[t] ≠ M[j] := hjt_ne.symm
    have hjm_ne : M[j] ≠ M[m] := fun h => hjm ((List.Nodup.getElem_inj_iff hnodup).mp h)
    have htm_ne : M[t] ≠ M[m] := fun h => (by omega : t ≠ m) ((List.Nodup.getElem_inj_iff hnodup).mp h)
    let b1 := b.pushLeaf (gtTotClause (ajpuN k) M[j] M[t]) (gtTotClause_mem_ajpuGtCNF hjt_ne)
    let iTot := b.nodes.length
    have hcur1 : cur < b1.nodes.length := by simp [b1, PoolBuilder.pushLeaf]; omega
    have hiTot1 : iTot < b1.nodes.length := by simp [iTot, b1, PoolBuilder.pushLeaf]
    let b2 := resolveOnPivot b1 (gtVar (ajpuN k) M[j] M[t]) iTot cur false hiTot1 hcur1
    let cur1 := b1.nodes.length
    have hext02 : b.Extends b2 :=
      b.extends_trans (b.pushLeaf_extends _ _) (resolveOnPivot_extends b1 _ _ _ _ hiTot1 hcur1)
    have hext_st2 : st.builder.Extends b2 := st.builder.extends_trans hext_st hext02
    have hcur1_lt : cur1 < b2.nodes.length := by simp [cur1, b2, resolveOnPivot_length]
    let resC := useCycInP st b2 ρ M[t] M[j] M[m] htj_ne hjm_ne htm_ne
    have hresC := useCycInP_bounds st b2 hext_st2 ρ M[t] M[j] M[m] htj_ne hjm_ne htm_ne
    let b3 := resC.1
    let cycIdx := resC.2
    have hlen23 : b2.nodes.length ≤ b3.nodes.length := by
      rcases hresC.1 with ⟨tl, htl⟩; rw [htl, List.length_append]; omega
    have hcur1_3 : cur1 < b3.nodes.length := Nat.lt_of_lt_of_le hcur1_lt hlen23
    have hcyc_3 : cycIdx < b3.nodes.length := hresC.2.2
    let b4 := resolveOnPivot b3 (gtVar (ajpuN k) M[t] M[j]) cur1 cycIdx true hcur1_3 hcyc_3
    have hext24 : b2.Extends b4 :=
      b2.extends_trans hresC.1 (resolveOnPivot_extends b3 _ _ _ _ hcur1_3 hcyc_3)
    exact b.extends_trans (b.extends_trans hext02 hext24) (ih _ _ _ _ _)

private theorem elimJLoop_spec {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (hcoll : findCollision st M J ρ = none)
    (t : Nat) (ht_M : t < M.length) (m : Nat) (hm_t : m < t)
    (js : List Nat) (hjs_nd : js.Nodup) (hjs : ∀ j ∈ js, j < t ∧ j ≠ m) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (cur : Nat) (hcur : cur < b.nodes.length),
      (∀ lt ∈ b.clauses.getD cur [],
        AllowedM M ρ t M[m] lt ∨
        lt = ⟨gtVar (ajpuN k) M[t] M[m], true⟩ ∨
        lt = ⟨gtVar (ajpuN k) M[m] M[t], false⟩ ∨
        ∃ j ∈ js, ∃ hj : j < M.length,
          lt = ⟨gtVar (ajpuN k) M[t] M[j], true⟩ ∨ lt = ⟨gtVar (ajpuN k) M[j] M[t], false⟩) →
      (∀ (bExt : PoolBuilder (ajpuGtCNF k)), b.Extends bExt →
        ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
          b.nodes.length ≤ fuel →
          PoolClosed bExt.nodes poolIn →
          st.pool ⊆ poolIn →
          (∀ v ∈ pv, v ∈ stageVars M t ∨
            v = gtVar (ajpuN k) M[t] M[m] ∨
            v = gtVar (ajpuN k) M[m] M[t] ∨
            (∃ w ∈ js, ∃ hw : w < M.length,
              v = gtVar (ajpuN k) M[t] M[w] ∨ v = gtVar (ajpuN k) M[w] M[t]) ∨
            ρ v ≠ none) →
          ∃ pool',
            poolDFSCheck bExt.nodes fuel pv poolIn cur = some pool' ∧
            PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') →
      let res := elimJLoop st M ρ hinv.M_nodup t ht_M m hm_t b hext_st cur js hjs hcur
      b.Extends res.1 ∧
      res.1.nodes.length ≤ b.nodes.length + 6 * js.length ∧
      res.2 < res.1.nodes.length ∧
      (∀ lt ∈ res.1.clauses.getD res.2 [],
        AllowedM M ρ t M[m] lt ∨
        lt = ⟨gtVar (ajpuN k) M[t] M[m], true⟩ ∨
        lt = ⟨gtVar (ajpuN k) M[m] M[t], false⟩) ∧
      (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.Extends bExt →
        ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
          res.1.nodes.length ≤ fuel →
          PoolClosed bExt.nodes poolIn →
          st.pool ⊆ poolIn →
          (∀ v ∈ pv, v ∈ stageVars M t ∨
            v = gtVar (ajpuN k) M[t] M[m] ∨
            v = gtVar (ajpuN k) M[m] M[t] ∨
            ρ v ≠ none) →
          ∃ pool',
            poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
            PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') := by
  induction js with
  | nil =>
    intro b hext_st cur hcur hcl hdfs
    dsimp only [elimJLoop]
    refine ⟨b.extends_refl, by simp, hcur, ?_, ?_⟩
    · intro lt hlt
      rcases hcl lt hlt with ha | h1 | h2 | ⟨j, hj, _⟩
      · exact Or.inl ha
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · cases hj
    · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
      exact hdfs bExt hextExt hfuel hclN hsub (fun v hv => by
        rcases hpv v hv with hs | h1 | h2 | hne
        · exact Or.inl hs
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hne))))
  | cons j js' ih =>
    intro b hext_st cur hcur hcl hdfs
    have hj_prop := hjs j List.mem_cons_self
    have hj_t : j < t := hj_prop.1
    have hjm : j ≠ m := hj_prop.2
    have hj_M : j < M.length := Nat.lt_trans hj_t ht_M
    have hm_M : m < M.length := Nat.lt_trans hm_t ht_M
    have hnd := hinv.M_nodup
    have hjt_ne : M[j] ≠ M[t] := fun h => (by omega : j ≠ t) ((List.Nodup.getElem_inj_iff hnd).mp h)
    have htj_ne : M[t] ≠ M[j] := hjt_ne.symm
    have hjm_ne : M[j] ≠ M[m] := fun h => hjm ((List.Nodup.getElem_inj_iff hnd).mp h)
    have htm_ne : M[t] ≠ M[m] := fun h => (by omega : t ≠ m) ((List.Nodup.getElem_inj_iff hnd).mp h)
    have hjs'_nd : js'.Nodup := (List.nodup_cons.mp hjs_nd).2
    have hj_nin : j ∉ js' := (List.nodup_cons.mp hjs_nd).1
    have hjs' : ∀ w ∈ js', w < t ∧ w ≠ m := fun w hw => hjs w (List.mem_cons_of_mem j hw)
    let b1 := b.pushLeaf (gtTotClause (ajpuN k) M[j] M[t]) (gtTotClause_mem_ajpuGtCNF hjt_ne)
    let iTot := b.nodes.length
    have hcur1 : cur < b1.nodes.length := by simp [b1, PoolBuilder.pushLeaf]; omega
    have hiTot1 : iTot < b1.nodes.length := by simp [iTot, b1, PoolBuilder.pushLeaf]
    let b2 := resolveOnPivot b1 (gtVar (ajpuN k) M[j] M[t]) iTot cur false hiTot1 hcur1
    let cur1 := b1.nodes.length
    have hext01 : b.Extends b1 := b.pushLeaf_extends _ _
    have hext12 : b1.Extends b2 := resolveOnPivot_extends b1 _ _ _ _ hiTot1 hcur1
    have hext02 : b.Extends b2 := b.extends_trans hext01 hext12
    have hext_st2 : st.builder.Extends b2 := st.builder.extends_trans hext_st hext02
    have hlen1 : b1.nodes.length = b.nodes.length + 1 := by simp [b1, PoolBuilder.pushLeaf]
    have hlen2 : b2.nodes.length = b.nodes.length + 2 := by rw [resolveOnPivot_length, hlen1]
    have hcur1_lt : cur1 < b2.nodes.length := by dsimp only [cur1]; rw [hlen2, hlen1]; omega
    let resC := useCycInP st b2 ρ M[t] M[j] M[m] htj_ne hjm_ne htm_ne
    have hresC := useCycInP_spec st b2 hext_st2 M ρ M[t] M[j] M[m] htj_ne hjm_ne htm_ne
      (findCollision_none_beta hcoll ht_M hm_t hj_t hjm)
    let b3 := resC.1
    let cycIdx := resC.2
    have hext23 : b2.Extends b3 := hresC.1
    have hlen23 : b2.nodes.length ≤ b3.nodes.length := by
      rcases hext23 with ⟨tl, htl⟩; rw [htl, List.length_append]; omega
    have hcur1_3 : cur1 < b3.nodes.length := Nat.lt_of_lt_of_le hcur1_lt hlen23
    have hcyc_3 : cycIdx < b3.nodes.length := hresC.2.2.1
    let b4 := resolveOnPivot b3 (gtVar (ajpuN k) M[t] M[j]) cur1 cycIdx true hcur1_3 hcyc_3
    have hext34 : b3.Extends b4 := resolveOnPivot_extends b3 _ _ _ _ hcur1_3 hcyc_3
    have hext24 : b2.Extends b4 := b2.extends_trans hext23 hext34
    have hext04 : b.Extends b4 := b.extends_trans hext02 hext24
    have hext_st4 : st.builder.Extends b4 := st.builder.extends_trans hext_st hext04
    have hlen4 : b4.nodes.length = b3.nodes.length + 1 :=
      resolveOnPivot_length b3 _ _ _ _ hcur1_3 hcyc_3
    have hnxt : b3.nodes.length < b4.nodes.length := by rw [hlen4]; omega
    have hcl4 : ∀ lt ∈ b4.clauses.getD b3.nodes.length [],
        AllowedM M ρ t M[m] lt ∨
        lt = ⟨gtVar (ajpuN k) M[t] M[m], true⟩ ∨
        lt = ⟨gtVar (ajpuN k) M[m] M[t], false⟩ ∨
        ∃ w ∈ js', ∃ hw : w < M.length,
          lt = ⟨gtVar (ajpuN k) M[t] M[w], true⟩ ∨ lt = ⟨gtVar (ajpuN k) M[w] M[t], false⟩ := by
      intro lt hlt
      rcases resolveOnPivot_clause_sub b3 (gtVar (ajpuN k) M[t] M[j]) cur1 cycIdx true
          hcur1_3 hcyc_3 lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
      · rw [PoolBuilder.clause_getD_eq_of_extends hext23 hcur1_lt] at hlL
        rcases resolveOnPivot_clause_sub b1 (gtVar (ajpuN k) M[j] M[t]) iTot cur false
            hiTot1 hcur1 lt hlL with ⟨hlTot, hneTot⟩ | ⟨hlCur, hneCur⟩
        · have hlTot' : lt ∈ gtTotClause (ajpuN k) M[j] M[t] := by
            rwa [b.pushLeaf_clause _ _] at hlTot
          dsimp only [gtTotClause] at hlTot'
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlTot'
          rcases hlTot' with rfl | rfl
          · exact absurd rfl hneTot
          · exact absurd rfl hneL
        · rw [PoolBuilder.clause_getD_eq_of_extends hext01 hcur] at hlCur
          rcases hcl lt hlCur with ha | h1 | h2 | ⟨w, hw, hwM, hlt_w⟩
          · exact Or.inl ha
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · rcases List.mem_cons.mp hw with rfl | hws
            · rcases hlt_w with rfl | rfl
              · exact absurd rfl hneL
              · exact absurd rfl hneCur
            · exact Or.inr (Or.inr (Or.inr ⟨w, hws, hwM, hlt_w⟩))
      · rcases hresC.2.2.2.1 lt hlR with hcyc_lt | hfal_lt
        · dsimp only [cycClause] at hcyc_lt
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcyc_lt
          rcases hcyc_lt with rfl | rfl | rfl
          · exact absurd rfl hneR
          · exact Or.inl (Or.inr ⟨j, hj_M, hj_t, hjm_ne, Or.inr rfl⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl hfal_lt)
    have hnone_tj : ρ (gtVar (ajpuN k) M[t] M[j]) = none :=
      hinv.M_free _ (List.getElem_mem ht_M) _ (List.getElem_mem hj_M) htj_ne
    have hnone_jt : ρ (gtVar (ajpuN k) M[j] M[t]) = none :=
      hinv.M_free _ (List.getElem_mem hj_M) _ (List.getElem_mem ht_M) hjt_ne
    have hvar_not_pv : ∀ {pv : List (Fin (ajpuN k * ajpuN k))} {u : Fin (ajpuN k * ajpuN k)},
        (u = gtVar (ajpuN k) M[t] M[j] ∨ u = gtVar (ajpuN k) M[j] M[t]) →
        ρ u = none →
        (∀ v ∈ pv, v ∈ stageVars M t ∨ v = gtVar (ajpuN k) M[t] M[m] ∨
          v = gtVar (ajpuN k) M[m] M[t] ∨
          (∃ w ∈ js', ∃ hw : w < M.length,
            v = gtVar (ajpuN k) M[t] M[w] ∨ v = gtVar (ajpuN k) M[w] M[t]) ∨
          ρ v ≠ none) →
        u ∉ pv := by
      intro pv u hu_eq hu_none hpv hmem
      rcases hpv u hmem with hs | h1 | h2 | ⟨w, hw, hwM, hwt⟩ | hne
      · obtain ⟨a, b0, ha, hb0, ha_t, hb0_t, _, hgt⟩ := mem_stageVars_iff.mp hs
        rcases hu_eq with heq | heq
        · have h1 := (gtVar_injective (heq.symm.trans hgt)).1
          have : t = a := (List.Nodup.getElem_inj_iff hnd).mp h1
          omega
        · have h2 := (gtVar_injective (heq.symm.trans hgt)).2
          have : t = b0 := (List.Nodup.getElem_inj_iff hnd).mp h2
          omega
      · rcases hu_eq with heq | heq
        · exact hjm_ne ((gtVar_injective (heq.symm.trans h1)).2)
        · exact hjt_ne ((gtVar_injective (heq.symm.trans h1)).1)
      · rcases hu_eq with heq | heq
        · exact htm_ne ((gtVar_injective (heq.symm.trans h2)).1)
        · exact hjm_ne ((gtVar_injective (heq.symm.trans h2)).1)
      · rcases hu_eq with heq | heq
        · rcases hwt with hwt1 | hwt2
          · have h2 := (gtVar_injective (heq.symm.trans hwt1)).2
            exact hj_nin (((List.Nodup.getElem_inj_iff hnd).mp h2) ▸ hw)
          · have h1 := (gtVar_injective (heq.symm.trans hwt2)).1
            have : t = w := (List.Nodup.getElem_inj_iff hnd).mp h1
            have := (hjs' w hw).1
            omega
        · rcases hwt with hwt1 | hwt2
          · have h2 := (gtVar_injective (heq.symm.trans hwt1)).2
            have : t = w := (List.Nodup.getElem_inj_iff hnd).mp h2
            have := (hjs' w hw).1
            omega
          · have h1 := (gtVar_injective (heq.symm.trans hwt2)).1
            exact hj_nin (((List.Nodup.getElem_inj_iff hnd).mp h1) ▸ hw)
      · exact hne hu_none
    have hdfs4 : ∀ (bExt : PoolBuilder (ajpuGtCNF k)), b4.Extends bExt →
        ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
          b4.nodes.length ≤ fuel →
          PoolClosed bExt.nodes poolIn →
          st.pool ⊆ poolIn →
          (∀ v ∈ pv, v ∈ stageVars M t ∨
            v = gtVar (ajpuN k) M[t] M[m] ∨
            v = gtVar (ajpuN k) M[m] M[t] ∨
            (∃ w ∈ js', ∃ hw : w < M.length,
              v = gtVar (ajpuN k) M[t] M[w] ∨ v = gtVar (ajpuN k) M[w] M[t]) ∨
            ρ v ≠ none) →
          ∃ pool',
            poolDFSCheck bExt.nodes fuel pv poolIn b3.nodes.length = some pool' ∧
            PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' := by
      intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
      have hnin_tj : gtVar (ajpuN k) M[t] M[j] ∉ pv :=
        hvar_not_pv (Or.inl rfl) hnone_tj hpv
      have hfuel3 : b3.nodes.length + 1 ≤ fuel := by rw [← hlen4]; exact hfuel
      obtain ⟨pool', hdfs', hcl', hsub', _⟩ :=
        resolveOnPivot_dfs b3 (gtVar (ajpuN k) M[t] M[j]) cur1 cycIdx true hcur1_3 hcyc_3
          bExt hextExt hfuel3 hnin_tj hclN
          (fun pool0 hcl0 hsub0 => by
            have hnin_jt : gtVar (ajpuN k) M[j] M[t] ∉
                gtVar (ajpuN k) M[t] M[j] :: pv := by
              intro hm0
              rcases List.mem_cons.mp hm0 with heq | hm_pv
              · exact hjt_ne (gtVar_injective heq).1
              · exact hvar_not_pv (Or.inr rfl) hnone_jt hpv hm_pv
            have hfuel1 : b1.nodes.length + 1 ≤ fuel - 1 := by
              have hle23 : b2.nodes.length ≤ b3.nodes.length := hlen23
              dsimp only [b1, b2] at hlen2 hlen1 hle23 hfuel3 ⊢
              omega
            obtain ⟨pool1, hdfs1, hcl1, hsub1, _⟩ :=
              resolveOnPivot_dfs b1 (gtVar (ajpuN k) M[j] M[t]) iTot cur false hiTot1 hcur1
                bExt (PoolBuilder.extends_trans hext24 hextExt)
                hfuel1 hnin_jt hcl0
                (fun poolC hclC hsubC => by
                  refine hdfs bExt (b.extends_trans hext04 hextExt) (by omega) hclC
                    (fun x hx => hsubC (hsub0 (hsub hx))) (fun v hv => ?_)
                  rcases List.mem_cons.mp hv with rfl | hv2
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, List.mem_cons_self, hj_M, Or.inr rfl⟩)))
                  · rcases List.mem_cons.mp hv2 with rfl | hvpv
                    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, List.mem_cons_self, hj_M, Or.inl rfl⟩)))
                    · rcases hpv v hvpv with hs | h1 | h2 | ⟨w, hw, hwM, hwt⟩ | hne
                      · exact Or.inl hs
                      · exact Or.inr (Or.inl h1)
                      · exact Or.inr (Or.inr (Or.inl h2))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl
                          ⟨w, List.mem_cons_of_mem j hw, hwM, hwt⟩)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr hne))))
                (fun poolT hclT _ => by
                  cases hf : fuel - 1 - 1 with
                  | zero => omega
                  | succ f2 =>
                    by_cases hmemT : iTot ∈ poolT
                    · exact ⟨poolT, by simp [poolDFSCheck, hmemT], hclT, fun _ hx => hx⟩
                    · have hgetT : bExt.nodes[iTot]? =
                          some (.leaf (gtTotClause (ajpuN k) M[j] M[t])) := by
                        rw [PoolBuilder.getElem?_eq_of_extends
                          (b1.extends_trans hext12 (b2.extends_trans hext24 hextExt)) hiTot1]
                        simp [iTot, b1, PoolBuilder.pushLeaf]
                      have hdfsT : poolDFSCheck bExt.nodes (f2 + 1)
                          (gtVar (ajpuN k) M[j] M[t] :: gtVar (ajpuN k) M[t] M[j] :: pv)
                          poolT iTot = some (iTot :: poolT) := by
                        simp [poolDFSCheck, hmemT, hgetT]
                      exact ⟨iTot :: poolT, by simpa [hf] using hdfsT,
                        poolDFSCheck_poolClosed bExt.nodes hclT (by simpa [hf] using hdfsT),
                        fun _ hx => List.mem_cons_of_mem _ hx⟩)
            exact ⟨pool1, hdfs1, hcl1, hsub1⟩)
          (fun pool2 hcl2 hsub2 => by
            have hle_b3 : b3.nodes.length ≤ fuel - 1 := by
              dsimp only [b3] at hfuel3 ⊢; omega
            refine hresC.2.2.2.2 bExt (b3.extends_trans hext34 hextExt) hle_b3 hcl2
              (fun x hx => hsub2 (hsub hx)) (fun v hv => ?_)
            rcases List.mem_cons.mp hv with rfl | hvpv
            · exact Or.inl (mem_poolVarsOfP_iff.mpr
                (Or.inl ⟨M[t], List.getElem_mem ht_M, M[j], List.getElem_mem hj_M, htj_ne, rfl⟩))
            · rcases hpv v hvpv with hs | rfl | rfl | ⟨w, hw, hwM, hwt⟩ | hne
              · exact Or.inl (stageVars_sub_poolVarsOfP hnd hs)
              · exact Or.inl (mem_poolVarsOfP_iff.mpr
                  (Or.inl ⟨M[t], List.getElem_mem ht_M, M[m], List.getElem_mem hm_M, htm_ne, rfl⟩))
              · exact Or.inl (mem_poolVarsOfP_iff.mpr
                  (Or.inl ⟨M[m], List.getElem_mem hm_M, M[t], List.getElem_mem ht_M, htm_ne.symm, rfl⟩))
              · have hwt_lt : w < t := (hjs' w hw).1
                rcases hwt with rfl | rfl
                · exact Or.inl (mem_poolVarsOfP_iff.mpr
                    (Or.inl ⟨M[t], List.getElem_mem ht_M, M[w], List.getElem_mem hwM,
                      fun h => (by omega : t ≠ w) ((List.Nodup.getElem_inj_iff hnd).mp h), rfl⟩))
                · exact Or.inl (mem_poolVarsOfP_iff.mpr
                    (Or.inl ⟨M[w], List.getElem_mem hwM, M[t], List.getElem_mem ht_M,
                      fun h => (by omega : w ≠ t) ((List.Nodup.getElem_inj_iff hnd).mp h), rfl⟩))
              · exact Or.inr hne)
      exact ⟨pool', hdfs', hcl', hsub'⟩
    have hih := ih hjs'_nd hjs' b4 hext_st4 b3.nodes.length hnxt hcl4 hdfs4
    dsimp only [elimJLoop]
    refine ⟨b.extends_trans hext04 hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
    have hle_b3 : b3.nodes.length ≤ b2.nodes.length + 3 := hresC.2.1
    exact Nat.le_trans hih.2.1 (by rw [hlen4, List.length_cons]; omega)

/-- Builder extension preserves monotonicity of the node array length. -/
theorem extends_len_le {n : Nat} {cnf : CNF n} {b₁ b₂ : PoolBuilder cnf}
    (h : b₁.Extends b₂) : b₁.nodes.length ≤ b₂.nodes.length := by
  rcases h with ⟨tl, htl⟩
  rw [htl, List.length_append]
  omega

private theorem elimJLoop_node_lt {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hnodup : M.Nodup)
    (t : Nat) (ht_M : t < M.length) (m : Nat) (hm_t : m < t) (js : List Nat) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) (cur : Nat)
      (hjs : ∀ j ∈ js, j < t ∧ j ≠ m) (hcur : cur < b.nodes.length),
      (elimJLoop st M ρ hnodup t ht_M m hm_t b hext_st cur js hjs hcur).2 <
        (elimJLoop st M ρ hnodup t ht_M m hm_t b hext_st cur js hjs hcur).1.nodes.length := by
  induction js with
  | nil => intro b _ cur _ hcur; exact hcur
  | cons j js' ih =>
    intro b hext_st cur hjs hcur
    dsimp only [elimJLoop]
    exact ih _ _ _ _ _

private def buildStageNode {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hnodup : M.Nodup)
    (t : Nat) (ht_M : t < M.length) (m : Nat) (hm_t : m < t)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
    (prev : List Nat) (hprev : prev.length = t + 1)
    (hprev_lt : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < b.nodes.length) :
    PoolBuilder (ajpuGtCNF k) × Nat :=
  have hmt_ne : M[m] ≠ M[t] := fun h => (by omega : m ≠ t) ((List.Nodup.getElem_inj_iff hnodup).mp h)
  let prevM := prev[m]'(by omega)
  let prevT := prev[t]'(by omega)
  have hprevT_lt : prevT < b.nodes.length := hprev_lt t (by omega)
  let js := (List.range t).filter (fun j => decide (j ≠ m))
  have hjs : ∀ j ∈ js, j < t ∧ j ≠ m := fun j hj => by
    simp only [js, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
    exact hj
  let resE := elimJLoop st M ρ hnodup t ht_M m hm_t b hext_st prevT js hjs hprevT_lt
  let b1 := resE.1
  let cFinal := resE.2
  have hext01 : b.Extends b1 :=
    elimJLoop_extends st M ρ hnodup t ht_M m hm_t js b hext_st prevT hjs hprevT_lt
  have hlen01 : b.nodes.length ≤ b1.nodes.length := extends_len_le hext01
  have hprevM_1 : prevM < b1.nodes.length := Nat.lt_of_lt_of_le (hprev_lt m (by omega)) hlen01
  have hcF_1 : cFinal < b1.nodes.length :=
    elimJLoop_node_lt st M ρ hnodup t ht_M m hm_t js b hext_st prevT hjs hprevT_lt
  let b2 := b1.pushLeaf (gtAsymClause (ajpuN k) M[m] M[t]) (gtAsymClause_mem_ajpuGtCNF hmt_ne)
  let iAsym := b1.nodes.length
  have hprevM_2 : prevM < b2.nodes.length := by simp [b2, PoolBuilder.pushLeaf]; omega
  have hiAsym_2 : iAsym < b2.nodes.length := by simp [iAsym, b2, PoolBuilder.pushLeaf]
  have hcF_2 : cFinal < b2.nodes.length := by simp [b2, PoolBuilder.pushLeaf]; omega
  let b3 := resolveOnPivot b2 (gtVar (ajpuN k) M[m] M[t]) prevM iAsym true hprevM_2 hiAsym_2
  let iR1 := b2.nodes.length
  have hcF_3 : cFinal < b3.nodes.length := by
    rw [resolveOnPivot_length]; exact Nat.lt_trans hcF_2 (Nat.lt_succ_self _)
  have hiR1_3 : iR1 < b3.nodes.length := by simp [iR1, b3, resolveOnPivot_length]
  let b4 := b3.pushLeaf (gtTotClause (ajpuN k) M[m] M[t]) (gtTotClause_mem_ajpuGtCNF hmt_ne)
  let iTot := b3.nodes.length
  have hiTot_4 : iTot < b4.nodes.length := by simp [iTot, b4, PoolBuilder.pushLeaf]
  have hcF_4 : cFinal < b4.nodes.length := by simp [b4, PoolBuilder.pushLeaf]; omega
  have hiR1_4 : iR1 < b4.nodes.length := by simp [b4, PoolBuilder.pushLeaf]; omega
  let b5 := resolveOnPivot b4 (gtVar (ajpuN k) M[m] M[t]) iTot cFinal false hiTot_4 hcF_4
  let iR2 := b4.nodes.length
  have hiR2_5 : iR2 < b5.nodes.length := by simp [iR2, b5, resolveOnPivot_length]
  have hiR1_5 : iR1 < b5.nodes.length := by
    rw [resolveOnPivot_length]; exact Nat.lt_trans hiR1_4 (Nat.lt_succ_self _)
  let b6 := resolveOnPivot b5 (gtVar (ajpuN k) M[t] M[m]) iR2 iR1 true hiR2_5 hiR1_5
  (b6, b5.nodes.length)

private theorem buildStageNode_extends {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hnodup : M.Nodup)
    (t : Nat) (ht_M : t < M.length) (m : Nat) (hm_t : m < t)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
    (prev : List Nat) (hprev : prev.length = t + 1)
    (hprev_lt : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < b.nodes.length) :
    let res := buildStageNode st M ρ hnodup t ht_M m hm_t b hext_st prev hprev hprev_lt
    b.Extends res.1 ∧ res.2 < res.1.nodes.length := by
  dsimp only [buildStageNode]
  have hmt_ne : M[m] ≠ M[t] := fun h => (by omega : m ≠ t) ((List.Nodup.getElem_inj_iff hnodup).mp h)
  let prevM := prev[m]'(by omega)
  let prevT := prev[t]'(by omega)
  have hprevT_lt : prevT < b.nodes.length := hprev_lt t (by omega)
  let js := (List.range t).filter (fun j => decide (j ≠ m))
  have hjs : ∀ j ∈ js, j < t ∧ j ≠ m := fun j hj => by
    simp only [js, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj; exact hj
  let resE := elimJLoop st M ρ hnodup t ht_M m hm_t b hext_st prevT js hjs hprevT_lt
  let b1 := resE.1
  let cFinal := resE.2
  have hext01 : b.Extends b1 :=
    elimJLoop_extends st M ρ hnodup t ht_M m hm_t js b hext_st prevT hjs hprevT_lt
  have hlen01 : b.nodes.length ≤ b1.nodes.length := extends_len_le hext01
  have hprevM_1 : prevM < b1.nodes.length := Nat.lt_of_lt_of_le (hprev_lt m (by omega)) hlen01
  have hcF_1 : cFinal < b1.nodes.length :=
    elimJLoop_node_lt st M ρ hnodup t ht_M m hm_t js b hext_st prevT hjs hprevT_lt
  let b2 := b1.pushLeaf (gtAsymClause (ajpuN k) M[m] M[t]) (gtAsymClause_mem_ajpuGtCNF hmt_ne)
  let iAsym := b1.nodes.length
  have hprevM_2 : prevM < b2.nodes.length := by simp [b2, PoolBuilder.pushLeaf]; omega
  have hiAsym_2 : iAsym < b2.nodes.length := by simp [iAsym, b2, PoolBuilder.pushLeaf]
  have hcF_2 : cFinal < b2.nodes.length := by simp [b2, PoolBuilder.pushLeaf]; omega
  let b3 := resolveOnPivot b2 (gtVar (ajpuN k) M[m] M[t]) prevM iAsym true hprevM_2 hiAsym_2
  let iR1 := b2.nodes.length
  have hcF_3 : cFinal < b3.nodes.length := by
    rw [resolveOnPivot_length]; exact Nat.lt_trans hcF_2 (Nat.lt_succ_self _)
  have hiR1_3 : iR1 < b3.nodes.length := by simp [iR1, b3, resolveOnPivot_length]
  let b4 := b3.pushLeaf (gtTotClause (ajpuN k) M[m] M[t]) (gtTotClause_mem_ajpuGtCNF hmt_ne)
  let iTot := b3.nodes.length
  have hiTot_4 : iTot < b4.nodes.length := by simp [iTot, b4, PoolBuilder.pushLeaf]
  have hcF_4 : cFinal < b4.nodes.length := by simp [b4, PoolBuilder.pushLeaf]; omega
  have hiR1_4 : iR1 < b4.nodes.length := by simp [b4, PoolBuilder.pushLeaf]; omega
  let b5 := resolveOnPivot b4 (gtVar (ajpuN k) M[m] M[t]) iTot cFinal false hiTot_4 hcF_4
  let iR2 := b4.nodes.length
  have hiR2_5 : iR2 < b5.nodes.length := by simp [iR2, b5, resolveOnPivot_length]
  have hiR1_5 : iR1 < b5.nodes.length := by
    rw [resolveOnPivot_length]; exact Nat.lt_trans hiR1_4 (Nat.lt_succ_self _)
  have hext12 := b1.pushLeaf_extends (gtAsymClause (ajpuN k) M[m] M[t])
    (gtAsymClause_mem_ajpuGtCNF hmt_ne)
  have hext23 := resolveOnPivot_extends b2 (gtVar (ajpuN k) M[m] M[t]) prevM iAsym true hprevM_2 hiAsym_2
  have hext34 := b3.pushLeaf_extends (gtTotClause (ajpuN k) M[m] M[t])
    (gtTotClause_mem_ajpuGtCNF hmt_ne)
  have hext45 := resolveOnPivot_extends b4 (gtVar (ajpuN k) M[m] M[t]) iTot cFinal false hiTot_4 hcF_4
  have hext56 := resolveOnPivot_extends b5 (gtVar (ajpuN k) M[t] M[m]) iR2 iR1 true hiR2_5 hiR1_5
  refine ⟨PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext12
    (PoolBuilder.extends_trans hext23 (PoolBuilder.extends_trans hext34
      (PoolBuilder.extends_trans hext45 hext56)))), ?_⟩
  have hlen6 : (resolveOnPivot b5 (gtVar (ajpuN k) M[t] M[m]) iR2 iR1 true hiR2_5 hiR1_5).nodes.length =
      b5.nodes.length + 1 := resolveOnPivot_length _ _ _ _ _ _ _
  change b5.nodes.length <
    (resolveOnPivot b5 (gtVar (ajpuN k) M[t] M[m]) iR2 iR1 true hiR2_5 hiR1_5).nodes.length
  rw [hlen6]
  exact Nat.lt_succ_self _

private theorem buildStageNode_spec {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (hcoll : findCollision st M J ρ = none)
    (t : Nat) (ht_M : t < M.length) (m : Nat) (hm_t : m < t)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
    (prev : List Nat) (hprev : prev.length = t + 1)
    (hprev_lt : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < b.nodes.length)
    (hprev_cl : ∀ idx, (hi : idx < t + 1) →
      ∀ lt ∈ b.clauses.getD (prev[idx]'(by omega)) [], AllowedM M ρ (t + 1) M[idx] lt)
    (hprev_dfs : ∀ idx, (hi : idx < t + 1) →
      ∀ (bExt : PoolBuilder (ajpuGtCNF k)), b.Extends bExt →
        ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
          b.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
          (∀ v ∈ pv, v ∈ stageVars M (t + 1) ∨ ρ v ≠ none) →
          ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn (prev[idx]'(by omega)) = some pool' ∧
            PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') :
    let res := buildStageNode st M ρ hinv.M_nodup t ht_M m hm_t b hext_st prev hprev hprev_lt
    b.Extends res.1 ∧
    res.1.nodes.length ≤ b.nodes.length + 6 * t + 5 ∧
    res.2 < res.1.nodes.length ∧
    (∀ lt ∈ res.1.clauses.getD res.2 [], AllowedM M ρ t M[m] lt) ∧
    (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        res.1.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
        (∀ v ∈ pv, v ∈ stageVars M t ∨ ρ v ≠ none) →
        ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') := by
  have hnd := hinv.M_nodup
  have hm_M : m < M.length := Nat.lt_trans hm_t ht_M
  have hmt_ne : M[m] ≠ M[t] := fun h => (by omega : m ≠ t) ((List.Nodup.getElem_inj_iff hnd).mp h)
  have htm_ne : M[t] ≠ M[m] := hmt_ne.symm
  let prevM := prev[m]'(by omega)
  let prevT := prev[t]'(by omega)
  have hprevM_lt : prevM < b.nodes.length := hprev_lt m (by omega)
  have hprevT_lt : prevT < b.nodes.length := hprev_lt t (by omega)
  let js := (List.range t).filter (fun j => decide (j ≠ m))
  have hjs_nd : js.Nodup := (@List.nodup_range t).filter _
  have hjs : ∀ j ∈ js, j < t ∧ j ≠ m := fun j hj => by
    simp only [js, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
    exact hj
  have hjs_len : js.length ≤ t := by
    have hsub := nodup_length_le_of_subset js (List.range t) hjs_nd
      (fun x hx => (List.mem_filter.mp hx).1)
    simpa [List.length_range] using hsub
  have hcl_T : ∀ lt ∈ b.clauses.getD prevT [],
      AllowedM M ρ t M[m] lt ∨
      lt = ⟨gtVar (ajpuN k) M[t] M[m], true⟩ ∨
      lt = ⟨gtVar (ajpuN k) M[m] M[t], false⟩ ∨
      ∃ j ∈ js, ∃ hj : j < M.length,
        lt = ⟨gtVar (ajpuN k) M[t] M[j], true⟩ ∨ lt = ⟨gtVar (ajpuN k) M[j] M[t], false⟩ := by
    intro lt hlt
    rcases hprev_cl t (by omega) lt hlt with hfal | ⟨j, hjM, hjt1, hne, hor⟩
    · exact Or.inl (Or.inl hfal)
    · have hjt : j < t := by
        by_cases heq : j = t
        · subst heq; exact absurd rfl hne
        · omega
      by_cases hjm : j = m
      · subst hjm
        rcases hor with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · refine Or.inr (Or.inr (Or.inr ⟨j, ?_, hjM, hor⟩))
        simp only [js, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hjt, hjm⟩
  have hdfs_T : ∀ (bExt : PoolBuilder (ajpuGtCNF k)), b.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        b.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
        (∀ v ∈ pv, v ∈ stageVars M t ∨ v = gtVar (ajpuN k) M[t] M[m] ∨
          v = gtVar (ajpuN k) M[m] M[t] ∨
          (∃ w ∈ js, ∃ hw : w < M.length,
            v = gtVar (ajpuN k) M[t] M[w] ∨ v = gtVar (ajpuN k) M[w] M[t]) ∨ ρ v ≠ none) →
        ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn prevT = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' := by
    intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
    refine hprev_dfs t (by omega) bExt hextExt hfuel hclN hsub (fun v hv => ?_)
    rcases hpv v hv with hs | rfl | rfl | ⟨w, hw, hwM, hwt⟩ | hne
    · obtain ⟨a, b0, ha, hb0, ha_t, hb0_t, hne, rfl⟩ := mem_stageVars_iff.mp hs
      exact Or.inl (mem_stageVars_iff.mpr ⟨a, b0, ha, hb0, by omega, by omega, hne, rfl⟩)
    · exact Or.inl (mem_stageVars_iff.mpr ⟨t, m, ht_M, hm_M, by omega, by omega, by omega, rfl⟩)
    · exact Or.inl (mem_stageVars_iff.mpr ⟨m, t, hm_M, ht_M, by omega, by omega, by omega, rfl⟩)
    · have hw_t : w < t := (hjs w hw).1
      rcases hwt with rfl | rfl
      · exact Or.inl (mem_stageVars_iff.mpr ⟨t, w, ht_M, hwM, by omega, by omega, by omega, rfl⟩)
      · exact Or.inl (mem_stageVars_iff.mpr ⟨w, t, hwM, ht_M, by omega, by omega, by omega, rfl⟩)
    · exact Or.inr hne
  have hresE := elimJLoop_spec st M J ρ hinv hcoll t ht_M m hm_t js hjs_nd hjs
    b hext_st prevT hprevT_lt hcl_T hdfs_T
  dsimp only [buildStageNode]
  let resE := elimJLoop st M ρ hnd t ht_M m hm_t b hext_st prevT js hjs hprevT_lt
  let b1 := resE.1
  let cFinal := resE.2
  have hext01 : b.Extends b1 := hresE.1
  have hlen01 : b.nodes.length ≤ b1.nodes.length := extends_len_le hext01
  have hprevM_1 : prevM < b1.nodes.length := Nat.lt_of_lt_of_le hprevM_lt hlen01
  have hcF_1 : cFinal < b1.nodes.length := hresE.2.2.1
  let b2 := b1.pushLeaf (gtAsymClause (ajpuN k) M[m] M[t]) (gtAsymClause_mem_ajpuGtCNF hmt_ne)
  let iAsym := b1.nodes.length
  have hprevM_2 : prevM < b2.nodes.length := by simp [b2, PoolBuilder.pushLeaf]; omega
  have hiAsym_2 : iAsym < b2.nodes.length := by simp [iAsym, b2, PoolBuilder.pushLeaf]
  have hcF_2 : cFinal < b2.nodes.length := by simp [b2, PoolBuilder.pushLeaf]; omega
  let b3 := resolveOnPivot b2 (gtVar (ajpuN k) M[m] M[t]) prevM iAsym true hprevM_2 hiAsym_2
  let iR1 := b2.nodes.length
  have hcF_3 : cFinal < b3.nodes.length := by
    rw [resolveOnPivot_length]; exact Nat.lt_trans hcF_2 (Nat.lt_succ_self _)
  have hiR1_3 : iR1 < b3.nodes.length := by simp [iR1, b3, resolveOnPivot_length]
  let b4 := b3.pushLeaf (gtTotClause (ajpuN k) M[m] M[t]) (gtTotClause_mem_ajpuGtCNF hmt_ne)
  let iTot := b3.nodes.length
  have hiTot_4 : iTot < b4.nodes.length := by simp [iTot, b4, PoolBuilder.pushLeaf]
  have hcF_4 : cFinal < b4.nodes.length := by simp [b4, PoolBuilder.pushLeaf]; omega
  have hiR1_4 : iR1 < b4.nodes.length := by simp [b4, PoolBuilder.pushLeaf]; omega
  let b5 := resolveOnPivot b4 (gtVar (ajpuN k) M[m] M[t]) iTot cFinal false hiTot_4 hcF_4
  let iR2 := b4.nodes.length
  have hiR2_5 : iR2 < b5.nodes.length := by simp [iR2, b5, resolveOnPivot_length]
  have hiR1_5 : iR1 < b5.nodes.length := by
    rw [resolveOnPivot_length]; exact Nat.lt_trans hiR1_4 (Nat.lt_succ_self _)
  let b6 := resolveOnPivot b5 (gtVar (ajpuN k) M[t] M[m]) iR2 iR1 true hiR2_5 hiR1_5
  have hext12 : b1.Extends b2 := b1.pushLeaf_extends _ _
  have hext23 : b2.Extends b3 := resolveOnPivot_extends b2 _ _ _ _ hprevM_2 hiAsym_2
  have hext34 : b3.Extends b4 := b3.pushLeaf_extends _ _
  have hext45 : b4.Extends b5 := resolveOnPivot_extends b4 _ _ _ _ hiTot_4 hcF_4
  have hext56 : b5.Extends b6 := resolveOnPivot_extends b5 _ _ _ _ hiR2_5 hiR1_5
  have hext16 : b1.Extends b6 :=
    PoolBuilder.extends_trans hext12 (PoolBuilder.extends_trans hext23
      (PoolBuilder.extends_trans hext34 (PoolBuilder.extends_trans hext45 hext56)))
  have hlen2 : b2.nodes.length = b1.nodes.length + 1 := by simp [b2, PoolBuilder.pushLeaf]
  have hlen3 : b3.nodes.length = b2.nodes.length + 1 := resolveOnPivot_length _ _ _ _ _ _ _
  have hlen4 : b4.nodes.length = b3.nodes.length + 1 := by simp [b4, PoolBuilder.pushLeaf]
  have hlen5 : b5.nodes.length = b4.nodes.length + 1 := resolveOnPivot_length _ _ _ _ _ _ _
  have hlen6 : b6.nodes.length = b5.nodes.length + 1 := resolveOnPivot_length _ _ _ _ _ _ _
  have hR1_cl : ∀ lt ∈ b3.clauses.getD iR1 [],
      AllowedM M ρ t M[m] lt ∨ lt = ⟨gtVar (ajpuN k) M[t] M[m], false⟩ := by
    intro lt hlt
    rcases resolveOnPivot_clause_sub b2 (gtVar (ajpuN k) M[m] M[t]) prevM iAsym true
        hprevM_2 hiAsym_2 lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rw [PoolBuilder.clause_getD_eq_of_extends hext12 hprevM_1,
          PoolBuilder.clause_getD_eq_of_extends hext01 hprevM_lt] at hlL
      rcases hprev_cl m (by omega) lt hlL with hfal | ⟨j, hjM, hjt1, hne, hor⟩
      · exact Or.inl (Or.inl hfal)
      · by_cases hjt : j = t
        · subst hjt
          rcases hor with rfl | rfl
          · exact absurd rfl hneL
          · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨j, hjM, by omega, hne, hor⟩)
    · have hlR' : lt ∈ gtAsymClause (ajpuN k) M[m] M[t] := by
        rwa [b1.pushLeaf_clause _ _] at hlR
      dsimp only [gtAsymClause] at hlR'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlR'
      rcases hlR' with rfl | rfl
      · exact absurd rfl hneR
      · exact Or.inr rfl
  have hR2_cl : ∀ lt ∈ b5.clauses.getD iR2 [],
      AllowedM M ρ t M[m] lt ∨ lt = ⟨gtVar (ajpuN k) M[t] M[m], true⟩ := by
    intro lt hlt
    rcases resolveOnPivot_clause_sub b4 (gtVar (ajpuN k) M[m] M[t]) iTot cFinal false
        hiTot_4 hcF_4 lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · have hlL' : lt ∈ gtTotClause (ajpuN k) M[m] M[t] := by
        rwa [b3.pushLeaf_clause _ _] at hlL
      dsimp only [gtTotClause] at hlL'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlL'
      rcases hlL' with rfl | rfl
      · exact absurd rfl hneL
      · exact Or.inr rfl
    · rw [PoolBuilder.clause_getD_eq_of_extends hext34 hcF_3,
          PoolBuilder.clause_getD_eq_of_extends hext23 hcF_2,
          PoolBuilder.clause_getD_eq_of_extends hext12 hcF_1] at hlR
      rcases hresE.2.2.2.1 lt hlR with ha | rfl | rfl
      · exact Or.inl ha
      · exact Or.inr rfl
      · exact absurd rfl hneR
  have hnone_tm : ρ (gtVar (ajpuN k) M[t] M[m]) = none :=
    hinv.M_free _ (List.getElem_mem ht_M) _ (List.getElem_mem hm_M) htm_ne
  have hnone_mt : ρ (gtVar (ajpuN k) M[m] M[t]) = none :=
    hinv.M_free _ (List.getElem_mem hm_M) _ (List.getElem_mem ht_M) hmt_ne
  have hpivot_nin : ∀ {pv : List (Fin (ajpuN k * ajpuN k))} {u : Fin (ajpuN k * ajpuN k)},
      (u = gtVar (ajpuN k) M[t] M[m] ∨ u = gtVar (ajpuN k) M[m] M[t]) →
      ρ u = none →
      (∀ v ∈ pv, v ∈ stageVars M t ∨ ρ v ≠ none) →
      u ∉ pv := by
    intro pv u hu_eq hu_none hpv hmem
    rcases hpv u hmem with hs | hne
    · obtain ⟨a, b0, ha, hb0, ha_t, hb0_t, _, hgt⟩ := mem_stageVars_iff.mp hs
      rcases hu_eq with heq | heq
      · have : t = a := (List.Nodup.getElem_inj_iff hnd).mp (gtVar_injective (heq.symm.trans hgt)).1
        omega
      · have : t = b0 := (List.Nodup.getElem_inj_iff hnd).mp (gtVar_injective (heq.symm.trans hgt)).2
        omega
    · exact hne hu_none
  have hlt_res : b5.nodes.length < b6.nodes.length := by
    rw [hlen6]
    exact Nat.lt_succ_self _
  have hlen_res : b6.nodes.length ≤ b.nodes.length + 6 * t + 5 := by
    have hle1 : b1.nodes.length ≤ b.nodes.length + 6 * js.length := hresE.2.1
    have hmul : 6 * js.length ≤ 6 * t := Nat.mul_le_mul_left 6 hjs_len
    have hlen16 : b6.nodes.length = b1.nodes.length + 5 := by
      rw [hlen6, hlen5, hlen4, hlen3, hlen2]
    omega
  refine ⟨PoolBuilder.extends_trans hext01 hext16, hlen_res, hlt_res, ?_, ?_⟩
  · intro lt hlt
    rcases resolveOnPivot_clause_sub b5 (gtVar (ajpuN k) M[t] M[m]) iR2 iR1 true
        hiR2_5 hiR1_5 lt hlt with ⟨hlL, hneL⟩ | ⟨hlR, hneR⟩
    · rcases hR2_cl lt hlL with ha | rfl
      · exact ha
      · exact absurd rfl hneL
    · rw [PoolBuilder.clause_getD_eq_of_extends hext45 hiR1_4,
          PoolBuilder.clause_getD_eq_of_extends hext34 hiR1_3] at hlR
      rcases hR1_cl lt hlR with ha | rfl
      · exact ha
      · exact absurd rfl hneR
  · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
    have hnin_tm : gtVar (ajpuN k) M[t] M[m] ∉ pv :=
      hpivot_nin (Or.inl rfl) hnone_tm hpv
    have hnin_mt : gtVar (ajpuN k) M[m] M[t] ∉ gtVar (ajpuN k) M[t] M[m] :: pv := fun hm0 => by
      rcases List.mem_cons.mp hm0 with heq | hm_pv
      · exact hmt_ne (gtVar_injective heq).1
      · exact hpivot_nin (Or.inr rfl) hnone_mt hpv hm_pv
    have hfuel5 : b5.nodes.length + 1 ≤ fuel := by rw [← hlen6]; exact hfuel
    obtain ⟨pool', hdfs', hcl', hsub', _⟩ :=
      resolveOnPivot_dfs b5 (gtVar (ajpuN k) M[t] M[m]) iR2 iR1 true hiR2_5 hiR1_5
        bExt hextExt hfuel5 hnin_tm hclN
        (fun pool0 hcl0 hsub0 => by
          have hfuel4 : b4.nodes.length + 1 ≤ fuel - 1 := by omega
          obtain ⟨pool2, hdfs2, hcl2, hsub2, _⟩ :=
            resolveOnPivot_dfs b4 (gtVar (ajpuN k) M[m] M[t]) iTot cFinal false hiTot_4 hcF_4
              bExt (PoolBuilder.extends_trans hext56 hextExt)
              hfuel4 hnin_mt hcl0
              (fun poolC hclC hsubC => by
                have hle_b1 : b1.nodes.length ≤ fuel - 1 - 1 := by omega
                refine hresE.2.2.2.2 bExt (PoolBuilder.extends_trans hext16 hextExt) hle_b1 hclC
                  (fun x hx => hsubC (hsub0 (hsub hx))) (fun v hv => ?_)
                rcases List.mem_cons.mp hv with rfl | hv2
                · exact Or.inr (Or.inr (Or.inl rfl))
                · rcases List.mem_cons.mp hv2 with rfl | hvpv
                  · exact Or.inr (Or.inl rfl)
                  · rcases hpv v hvpv with hs | hne
                    · exact Or.inl hs
                    · exact Or.inr (Or.inr (Or.inr hne)))
              (fun poolT hclT _ => by
                cases hf : fuel - 1 - 1 with
                | zero => omega
                | succ f2 =>
                  by_cases hmemT : iTot ∈ poolT
                  · exact ⟨poolT, by simp [poolDFSCheck, hmemT], hclT, fun _ hx => hx⟩
                  · have hgetT : bExt.nodes[iTot]? =
                        some (.leaf (gtTotClause (ajpuN k) M[m] M[t])) := by
                      rw [PoolBuilder.getElem?_eq_of_extends
                        (PoolBuilder.extends_trans hext45 (PoolBuilder.extends_trans hext56 hextExt)) hiTot_4]
                      simp [iTot, b4, PoolBuilder.pushLeaf]
                    have hdfsT : poolDFSCheck bExt.nodes (f2 + 1)
                        (gtVar (ajpuN k) M[m] M[t] :: gtVar (ajpuN k) M[t] M[m] :: pv)
                        poolT iTot = some (iTot :: poolT) := by
                      simp [poolDFSCheck, hmemT, hgetT]
                    exact ⟨iTot :: poolT, by simpa [hf] using hdfsT,
                      poolDFSCheck_poolClosed bExt.nodes hclT (by simpa [hf] using hdfsT),
                      fun _ hx => List.mem_cons_of_mem _ hx⟩)
          exact ⟨pool2, hdfs2, hcl2, hsub2⟩)
        (fun pool1 hcl1 hsub1 => by
          have hfuel2 : b2.nodes.length + 1 ≤ fuel - 1 := by omega
          obtain ⟨poolR1, hdfsR1, hclR1, hsubR1, _⟩ :=
            resolveOnPivot_dfs b2 (gtVar (ajpuN k) M[m] M[t]) prevM iAsym true hprevM_2 hiAsym_2
              bExt (PoolBuilder.extends_trans hext34
                (PoolBuilder.extends_trans hext45 (PoolBuilder.extends_trans hext56 hextExt)))
              hfuel2 hnin_mt hcl1
              (fun poolM hclM hsubM => by
                have hle_b : b.nodes.length ≤ fuel - 1 - 1 := by
                  have := extends_len_le hext01
                  omega
                refine hprev_dfs m (by omega) bExt
                  (PoolBuilder.extends_trans hext01 (PoolBuilder.extends_trans hext16 hextExt))
                  hle_b hclM (fun x hx => hsubM (hsub1 (hsub hx))) (fun v hv => ?_)
                rcases List.mem_cons.mp hv with rfl | hv2
                · exact Or.inl (mem_stageVars_iff.mpr ⟨m, t, hm_M, ht_M, by omega, by omega, by omega, rfl⟩)
                · rcases List.mem_cons.mp hv2 with rfl | hvpv
                  · exact Or.inl (mem_stageVars_iff.mpr ⟨t, m, ht_M, hm_M, by omega, by omega, by omega, rfl⟩)
                  · rcases hpv v hvpv with hs | hne
                    · obtain ⟨a, b0, ha, hb0, ha_t, hb0_t, hne0, rfl⟩ := mem_stageVars_iff.mp hs
                      exact Or.inl (mem_stageVars_iff.mpr
                        ⟨a, b0, ha, hb0, by omega, by omega, hne0, rfl⟩)
                    · exact Or.inr hne)
              (fun poolA hclA _ => by
                cases hf : fuel - 1 - 1 with
                | zero => omega
                | succ f2 =>
                  by_cases hmemA : iAsym ∈ poolA
                  · exact ⟨poolA, by simp [poolDFSCheck, hmemA], hclA, fun _ hx => hx⟩
                  · have hgetA : bExt.nodes[iAsym]? =
                        some (.leaf (gtAsymClause (ajpuN k) M[m] M[t])) := by
                      rw [PoolBuilder.getElem?_eq_of_extends
                        (PoolBuilder.extends_trans hext23 (PoolBuilder.extends_trans hext34
                          (PoolBuilder.extends_trans hext45 (PoolBuilder.extends_trans hext56 hextExt))))
                        hiAsym_2]
                      simp [iAsym, b2, PoolBuilder.pushLeaf]
                    have hdfsA : poolDFSCheck bExt.nodes (f2 + 1)
                        (gtVar (ajpuN k) M[m] M[t] :: gtVar (ajpuN k) M[t] M[m] :: pv)
                        poolA iAsym = some (iAsym :: poolA) := by
                      simp [poolDFSCheck, hmemA, hgetA]
                    exact ⟨iAsym :: poolA, by simpa [hf] using hdfsA,
                      poolDFSCheck_poolClosed bExt.nodes hclA (by simpa [hf] using hdfsA),
                      fun _ hx => List.mem_cons_of_mem _ hx⟩)
          exact ⟨poolR1, hdfsR1, hclR1, hsubR1⟩)
    exact ⟨pool', hdfs', hcl', hsub'⟩

private def buildStageList {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hnodup : M.Nodup)
    (t : Nat) (ht_M : t < M.length) (prev : List Nat) (hprev : prev.length = t + 1)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
    (hprev_lt : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < b.nodes.length)
    (ms : List Nat) (hms : ∀ m ∈ ms, m < t) : PoolBuilder (ajpuGtCNF k) × List Nat :=
  match ms with
  | [] => (b, [])
  | m :: ms' =>
    have hm_t : m < t := hms m List.mem_cons_self
    have hms' : ∀ w ∈ ms', w < t := fun w hw => hms w (List.mem_cons_of_mem m hw)
    let r1 := buildStageNode st M ρ hnodup t ht_M m hm_t b hext_st prev hprev hprev_lt
    have hr1_ext := buildStageNode_extends st M ρ hnodup t ht_M m hm_t b hext_st prev hprev hprev_lt
    have hext_st1 : st.builder.Extends r1.1 := st.builder.extends_trans hext_st hr1_ext.1
    have hprev_lt1 : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < r1.1.nodes.length :=
      fun idx hi => Nat.lt_of_lt_of_le (hprev_lt idx hi) (extends_len_le hr1_ext.1)
    let r2 := buildStageList st M ρ hnodup t ht_M prev hprev r1.1 hext_st1 hprev_lt1 ms' hms'
    (r2.1, r1.2 :: r2.2)

private theorem buildStageList_extends {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hnodup : M.Nodup)
    (t : Nat) (ht_M : t < M.length) (prev : List Nat) (hprev : prev.length = t + 1)
    (ms : List Nat) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (hprev_lt : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < b.nodes.length)
      (hms : ∀ m ∈ ms, m < t),
      b.Extends (buildStageList st M ρ hnodup t ht_M prev hprev b hext_st hprev_lt ms hms).1 := by
  induction ms with
  | nil => intro b _ _ _; exact b.extends_refl
  | cons m ms' ih =>
    intro b hext_st hprev_lt hms
    dsimp only [buildStageList]
    have hr1_ext := buildStageNode_extends st M ρ hnodup t ht_M m (hms m List.mem_cons_self)
      b hext_st prev hprev hprev_lt
    exact b.extends_trans hr1_ext.1 (ih _ (st.builder.extends_trans hext_st hr1_ext.1)
      (fun idx hi => Nat.lt_of_lt_of_le (hprev_lt idx hi) (extends_len_le hr1_ext.1))
      (fun w hw => hms w (List.mem_cons_of_mem m hw)))

private theorem buildStageList_spec {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (hcoll : findCollision st M J ρ = none)
    (t : Nat) (ht_M : t < M.length) (prev : List Nat) (hprev : prev.length = t + 1)
    (ms : List Nat) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (hprev_lt : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < b.nodes.length),
      (∀ idx, (hi : idx < t + 1) →
        ∀ lt ∈ b.clauses.getD (prev[idx]'(by omega)) [], AllowedM M ρ (t + 1) M[idx] lt) →
      (∀ idx, (hi : idx < t + 1) →
        ∀ (bExt : PoolBuilder (ajpuGtCNF k)), b.Extends bExt →
          ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
            b.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
            (∀ v ∈ pv, v ∈ stageVars M (t + 1) ∨ ρ v ≠ none) →
            ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn (prev[idx]'(by omega)) = some pool' ∧
              PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') →
      ∀ (hms : ∀ m ∈ ms, m < t),
      let res := buildStageList st M ρ hinv.M_nodup t ht_M prev hprev b hext_st hprev_lt ms hms
      b.Extends res.1 ∧
      res.1.nodes.length ≤ b.nodes.length + ms.length * (6 * t + 5) ∧
      res.2.length = ms.length ∧
      (∀ (idx : Nat) (hidx : idx < ms.length),
        ∃ nodeIdx, res.2[idx]? = some nodeIdx ∧
        nodeIdx < res.1.nodes.length ∧
        (∀ lt ∈ res.1.clauses.getD nodeIdx [],
          AllowedM M ρ t (M[ms[idx]]'(Nat.lt_trans (hms ms[idx] (List.getElem_mem hidx)) ht_M)) lt) ∧
        (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.Extends bExt →
          ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
            res.1.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
            (∀ v ∈ pv, v ∈ stageVars M t ∨ ρ v ≠ none) →
            ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn nodeIdx = some pool' ∧
              PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool')) := by
  induction ms with
  | nil =>
    intro b _ _ _ _ _
    dsimp only [buildStageList]
    refine ⟨b.extends_refl, by simp, rfl, fun idx hidx => by simp at hidx⟩
  | cons m ms' ih =>
    intro b hext_st hprev_lt hprev_cl hprev_dfs hms
    have hm_t : m < t := hms m List.mem_cons_self
    have hms' : ∀ w ∈ ms', w < t := fun w hw => hms w (List.mem_cons_of_mem m hw)
    let r1 := buildStageNode st M ρ hinv.M_nodup t ht_M m hm_t b hext_st prev hprev hprev_lt
    have hr1 := buildStageNode_spec st M J ρ hinv hcoll t ht_M m hm_t b hext_st prev hprev
      hprev_lt hprev_cl hprev_dfs
    have hext_st1 : st.builder.Extends r1.1 := st.builder.extends_trans hext_st hr1.1
    have hlen01 : b.nodes.length ≤ r1.1.nodes.length := extends_len_le hr1.1
    have hprev_lt1 : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < r1.1.nodes.length :=
      fun idx hi => Nat.lt_of_lt_of_le (hprev_lt idx hi) hlen01
    have hprev_cl1 : ∀ idx, (hi : idx < t + 1) →
        ∀ lt ∈ r1.1.clauses.getD (prev[idx]'(by omega)) [], AllowedM M ρ (t + 1) M[idx] lt := by
      intro idx hi lt hlt
      rw [PoolBuilder.clause_getD_eq_of_extends hr1.1 (hprev_lt idx hi)] at hlt
      exact hprev_cl idx hi lt hlt
    have hprev_dfs1 : ∀ idx, (hi : idx < t + 1) →
        ∀ (bExt : PoolBuilder (ajpuGtCNF k)), r1.1.Extends bExt →
          ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
            r1.1.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
            (∀ v ∈ pv, v ∈ stageVars M (t + 1) ∨ ρ v ≠ none) →
            ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn (prev[idx]'(by omega)) = some pool' ∧
              PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' := by
      intro idx hi bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
      exact hprev_dfs idx hi bExt (PoolBuilder.extends_trans hr1.1 hextExt)
        (Nat.le_trans hlen01 hfuel) hclN hsub hpv
    have hr2 := ih r1.1 hext_st1 hprev_lt1 hprev_cl1 hprev_dfs1 hms'
    let r2 := buildStageList st M ρ hinv.M_nodup t ht_M prev hprev r1.1 hext_st1 hprev_lt1 ms' hms'
    have hlen12 : r1.1.nodes.length ≤ r2.1.nodes.length := extends_len_le hr2.1
    have hlen1 : r1.1.nodes.length ≤ b.nodes.length + 6 * t + 5 := hr1.2.1
    have hlen2 : r2.1.nodes.length ≤ r1.1.nodes.length + ms'.length * (6 * t + 5) := hr2.2.1
    have hr2_len : r2.2.length = ms'.length := hr2.2.2.1
    dsimp only [buildStageList]
    refine ⟨b.extends_trans hr1.1 hr2.1, ?_, ?_, ?_⟩
    · calc (buildStageList st M ρ hinv.M_nodup t ht_M prev hprev r1.1 _ hprev_lt1 ms' hms').1.nodes.length
          ≤ r1.1.nodes.length + ms'.length * (6 * t + 5) := hlen2
        _ ≤ b.nodes.length + (6 * t + 5) + ms'.length * (6 * t + 5) := by omega
        _ = b.nodes.length + (ms'.length + 1) * (6 * t + 5) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [List.length_cons]
      exact congrArg (· + 1) hr2_len
    · intro idx hidx
      cases idx with
      | zero =>
        refine ⟨r1.2, rfl, Nat.lt_of_lt_of_le hr1.2.2.1 hlen12, ?_, ?_⟩
        · intro lt hlt
          rw [PoolBuilder.clause_getD_eq_of_extends hr2.1 hr1.2.2.1] at hlt
          exact hr1.2.2.2.1 lt hlt
        · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
          exact hr1.2.2.2.2 bExt (PoolBuilder.extends_trans hr2.1 hextExt)
            (Nat.le_trans hlen12 hfuel) hclN hsub hpv
      | succ j =>
        exact hr2.2.2.2 j (by simp at hidx; exact hidx)

private theorem buildGtBaseLoop_node_lt {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (i : Fin (ajpuN k)) (hiM : i ∈ M)
    (us : List (Fin (ajpuN k))) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (cur : Nat) (hus : ∀ u ∈ us, u ∉ M) (hcur : cur < b.nodes.length),
      (buildGtBaseLoop st M J ρ hinv i hiM b hext_st cur us hus hcur).2 <
        (buildGtBaseLoop st M J ρ hinv i hiM b hext_st cur us hus hcur).1.nodes.length := by
  induction us with
  | nil => intro b _ cur _ hcur; exact hcur
  | cons u us' ih =>
    intro b hext_st cur hus hcur
    dsimp only [buildGtBaseLoop]
    split
    · exact ih _ _ _ _ _
    · exact ih _ _ _ _ _

private theorem buildGtBaseM_node_lt {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (i : Fin (ajpuN k)) (hiM : i ∈ M)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) :
    (buildGtBaseM st M J ρ hinv i hiM b hext_st).2 <
      (buildGtBaseM st M J ρ hinv i hiM b hext_st).1.nodes.length :=
  buildGtBaseLoop_node_lt st M J ρ hinv i hiM _ _ _ _ _ _

private theorem buildBaseList_len_lt {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (ms : List (Fin (ajpuN k))) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (hms : ∀ m ∈ ms, m ∈ M),
      let res := buildBaseList st M J ρ hinv b hext_st ms hms
      res.2.length = ms.length ∧ ∀ x ∈ res.2, x < res.1.nodes.length := by
  induction ms with
  | nil =>
    intro b _ _
    exact ⟨rfl, fun x hx => by cases hx⟩
  | cons m ms' ih =>
    intro b hext_st hms
    have hmM : m ∈ M := hms m List.mem_cons_self
    have hms' : ∀ w ∈ ms', w ∈ M := fun w hw => hms w (List.mem_cons_of_mem m hw)
    let r1 := buildGtBaseM st M J ρ hinv m hmM b hext_st
    have hr1_lt := buildGtBaseM_node_lt st M J ρ hinv m hmM b hext_st
    have hext_st1 : st.builder.Extends r1.1 :=
      st.builder.extends_trans hext_st (buildGtBaseM_extends st M J ρ hinv m hmM b hext_st)
    have hr2 := ih r1.1 hext_st1 hms'
    have hext12 := buildBaseList_extends st M J ρ hinv ms' r1.1 hext_st1 hms'
    have hlen12 : r1.1.nodes.length ≤
        (buildBaseList st M J ρ hinv r1.1 hext_st1 ms' hms').1.nodes.length :=
      extends_len_le hext12
    dsimp only [buildBaseList]
    have hr2_len :
        (buildBaseList st M J ρ hinv r1.1 hext_st1 ms' hms').2.length = ms'.length := hr2.1
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, List.length_cons, hr2_len]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact Nat.lt_of_lt_of_le hr1_lt hlen12
    · exact hr2.2 x hxs

private theorem buildStageList_len_lt {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hnodup : M.Nodup)
    (t : Nat) (ht_M : t < M.length) (prev : List Nat) (hprev : prev.length = t + 1)
    (ms : List Nat) :
    ∀ (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (hprev_lt : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < b.nodes.length)
      (hms : ∀ m ∈ ms, m < t),
      let res := buildStageList st M ρ hnodup t ht_M prev hprev b hext_st hprev_lt ms hms
      res.2.length = ms.length ∧ ∀ x ∈ res.2, x < res.1.nodes.length := by
  induction ms with
  | nil =>
    intro b _ _ _
    exact ⟨rfl, fun x hx => by cases hx⟩
  | cons m ms' ih =>
    intro b hext_st hprev_lt hms
    have hm_t : m < t := hms m List.mem_cons_self
    have hms' : ∀ w ∈ ms', w < t := fun w hw => hms w (List.mem_cons_of_mem m hw)
    let r1 := buildStageNode st M ρ hnodup t ht_M m hm_t b hext_st prev hprev hprev_lt
    have hr1_ext := buildStageNode_extends st M ρ hnodup t ht_M m hm_t b hext_st prev hprev hprev_lt
    have hext_st1 : st.builder.Extends r1.1 := st.builder.extends_trans hext_st hr1_ext.1
    have hprev_lt1 : ∀ idx, (hi : idx < t + 1) → prev[idx]'(by omega) < r1.1.nodes.length :=
      fun idx hi => Nat.lt_of_lt_of_le (hprev_lt idx hi) (extends_len_le hr1_ext.1)
    have hr2 := ih r1.1 hext_st1 hprev_lt1 hms'
    have hext12 := buildStageList_extends st M ρ hnodup t ht_M prev hprev ms'
      r1.1 hext_st1 hprev_lt1 hms'
    have hlen12 : r1.1.nodes.length ≤
        (buildStageList st M ρ hnodup t ht_M prev hprev r1.1 hext_st1 hprev_lt1 ms' hms').1.nodes.length :=
      extends_len_le hext12
    dsimp only [buildStageList]
    have hr2_len :
        (buildStageList st M ρ hnodup t ht_M prev hprev r1.1 hext_st1 hprev_lt1 ms' hms').2.length =
          ms'.length := hr2.1
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, List.length_cons, hr2_len]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact Nat.lt_of_lt_of_le hr1_ext.2 hlen12
    · exact hr2.2 x hxs

private def buildGtStages {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (ρ : PartialAssign (ajpuN k * ajpuN k)) (hnodup : M.Nodup) :
    ∀ (steps : Nat), steps < M.length →
      ∀ (b : PoolBuilder (ajpuGtCNF k)), st.builder.Extends b →
      ∀ (prev : List Nat) (hlen : prev.length = steps + 1),
      (∀ idx, (hi : idx < steps + 1) → prev[idx]'(by rw [hlen]; exact hi) < b.nodes.length) →
      PoolBuilder (ajpuGtCNF k) × Nat
  | 0, _, b, _, prev, hlen, _ => (b, prev[0]'(by rw [hlen]; omega))
  | t + 1, ht1_M, b, hext_st, prev, hlen, hprev_lt =>
    let tStage := t + 1
    let hjs := fun (w : Nat) (hw : w ∈ List.range tStage) => List.mem_range.mp hw
    let rList := buildStageList st M ρ hnodup tStage ht1_M prev hlen b hext_st hprev_lt
      (List.range tStage) hjs
    have hext01 : b.Extends rList.1 :=
      buildStageList_extends st M ρ hnodup tStage ht1_M prev hlen (List.range tStage)
        b hext_st hprev_lt hjs
    have hext_st1 : st.builder.Extends rList.1 := st.builder.extends_trans hext_st hext01
    have hrList_lt := buildStageList_len_lt st M ρ hnodup tStage ht1_M prev hlen
      (List.range tStage) b hext_st hprev_lt hjs
    have hnext_len : rList.2.length = t + 1 := by
      simpa [tStage, List.length_range] using hrList_lt.1
    have hnext_lt : ∀ idx, (hi : idx < t + 1) → rList.2[idx]'(by rw [hnext_len]; exact hi) <
        rList.1.nodes.length := fun idx hi =>
      hrList_lt.2 _ (List.getElem_mem (by rw [hnext_len]; exact hi))
    buildGtStages st M ρ hnodup t (by omega) rList.1 hext_st1 rList.2 hnext_len hnext_lt

private theorem buildGtStages_spec {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (hcoll : findCollision st M J ρ = none) :
    ∀ (steps : Nat) (hsteps_M : steps < M.length)
      (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b)
      (prev : List Nat) (hlen : prev.length = steps + 1)
      (hprev_lt : ∀ idx, (hi : idx < steps + 1) →
        prev[idx]'(by rw [hlen]; exact hi) < b.nodes.length),
      (∀ idx, (hi : idx < steps + 1) →
        ∀ lt ∈ b.clauses.getD (prev[idx]'(by rw [hlen]; exact hi)) [],
          AllowedM M ρ (steps + 1) (M[idx]'(by omega)) lt) →
      (∀ idx, (hi : idx < steps + 1) →
        ∀ (bExt : PoolBuilder (ajpuGtCNF k)), b.Extends bExt →
          ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
            b.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
            (∀ v ∈ pv, v ∈ stageVars M (steps + 1) ∨ ρ v ≠ none) →
            ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn
                (prev[idx]'(by rw [hlen]; exact hi)) = some pool' ∧
              PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') →
      let res := buildGtStages st M ρ hinv.M_nodup steps hsteps_M b hext_st prev hlen hprev_lt
      b.Extends res.1 ∧
      res.1.nodes.length ≤ b.nodes.length + steps * (M.length * (6 * M.length + 5)) ∧
      res.2 < res.1.nodes.length ∧
      (∀ lt ∈ res.1.clauses.getD res.2 [], litFalsified ρ lt) ∧
      (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.Extends bExt →
        ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
          res.1.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
          (∀ v ∈ pv, ρ v ≠ none) →
          ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
            PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') := by
  intro steps
  induction steps with
  | zero =>
    intro h0_M b hext_st prev hlen hprev_lt hprev_cl hprev_dfs
    dsimp only [buildGtStages]
    refine ⟨b.extends_refl, by simp, hprev_lt 0 (by omega), ?_, ?_⟩
    · intro lt hlt
      rcases hprev_cl 0 (by omega) lt hlt with hfal | ⟨j, _, hj1, hne, _⟩
      · exact hfal
      · have hj0 : j = 0 := by omega
        subst hj0
        exact absurd rfl hne
    · intro bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
      exact hprev_dfs 0 (by omega) bExt hextExt hfuel hclN hsub (fun v hv => Or.inr (hpv v hv))
  | succ t ih =>
    intro ht1_M b hext_st prev hlen hprev_lt hprev_cl hprev_dfs
    let tStage := t + 1
    let hjs := fun (w : Nat) (hw : w ∈ List.range tStage) => List.mem_range.mp hw
    let rList := buildStageList st M ρ hinv.M_nodup tStage ht1_M prev hlen b hext_st hprev_lt
      (List.range tStage) hjs
    have hrList := buildStageList_spec st M J ρ hinv hcoll tStage ht1_M prev hlen (List.range tStage)
      b hext_st hprev_lt hprev_cl hprev_dfs hjs
    have hext01 : b.Extends rList.1 := hrList.1
    have hext_st1 : st.builder.Extends rList.1 := st.builder.extends_trans hext_st hext01
    have hnext_len : rList.2.length = t + 1 := by
      simpa [tStage, List.length_range] using hrList.2.2.1
    have hnext_lt : ∀ idx, (hi : idx < t + 1) → rList.2[idx]'(by rw [hnext_len]; exact hi) <
        rList.1.nodes.length := fun idx hi => by
      have hspec := hrList.2.2.2 idx (by rw [List.length_range]; exact hi)
      rcases hspec with ⟨nodeIdx, hget, hlt, _, _⟩
      have heq : rList.2[idx]'(by rw [hnext_len]; exact hi) = nodeIdx := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by rw [hnext_len]; exact hi), hget]
      rw [heq]
      exact hlt
    have hnext_cl : ∀ idx, (hi : idx < t + 1) →
        ∀ lt ∈ rList.1.clauses.getD (rList.2[idx]'(by rw [hnext_len]; exact hi)) [],
          AllowedM M ρ (t + 1) (M[idx]'(by omega)) lt := fun idx hi lt hlt => by
      have hspec := hrList.2.2.2 idx (by rw [List.length_range]; exact hi)
      rcases hspec with ⟨nodeIdx, hget, _, hcl, _⟩
      have heq : rList.2[idx]'(by rw [hnext_len]; exact hi) = nodeIdx := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by rw [hnext_len]; exact hi), hget]
      rw [heq] at hlt
      have hcl' := hcl lt hlt
      simp only [List.getElem_range] at hcl'
      exact hcl'
    have hnext_dfs : ∀ idx, (hi : idx < t + 1) →
        ∀ (bExt : PoolBuilder (ajpuGtCNF k)), rList.1.Extends bExt →
          ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
            rList.1.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
            (∀ v ∈ pv, v ∈ stageVars M (t + 1) ∨ ρ v ≠ none) →
            ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn
                (rList.2[idx]'(by rw [hnext_len]; exact hi)) = some pool' ∧
              PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' := by
      intro idx hi bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
      have hspec := hrList.2.2.2 idx (by rw [List.length_range]; exact hi)
      rcases hspec with ⟨nodeIdx, hget, _, _, hdfs⟩
      have heq : rList.2[idx]'(by rw [hnext_len]; exact hi) = nodeIdx := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by rw [hnext_len]; exact hi), hget]
      rw [heq]
      exact hdfs bExt hextExt hfuel hclN hsub hpv
    have hih := ih (by omega) rList.1 hext_st1 rList.2 hnext_len hnext_lt hnext_cl hnext_dfs
    dsimp only [buildGtStages]
    refine ⟨PoolBuilder.extends_trans hext01 hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
    have h1 : rList.1.nodes.length ≤ b.nodes.length + (List.range tStage).length * (6 * tStage + 5) :=
      hrList.2.1
    rw [List.length_range] at h1
    have hm1 : tStage ≤ M.length := by dsimp [tStage]; omega
    have hmul1 : tStage * (6 * tStage + 5) ≤ M.length * (6 * tStage + 5) :=
      Nat.mul_le_mul_right _ hm1
    have hmul2 : M.length * (6 * tStage + 5) ≤ M.length * (6 * M.length + 5) :=
      Nat.mul_le_mul_left _ (by dsimp [tStage]; omega)
    have hlen_step : rList.1.nodes.length ≤ b.nodes.length + M.length * (6 * M.length + 5) :=
      Nat.le_trans h1 (Nat.add_le_add_left (Nat.le_trans hmul1 hmul2) _)
    have hle_ih : (buildGtStages st M ρ hinv.M_nodup t (by omega) rList.1 hext_st1
        rList.2 hnext_len hnext_lt).1.nodes.length ≤
        rList.1.nodes.length + t * (M.length * (6 * M.length + 5)) := hih.2.1
    calc (buildGtStages st M ρ hinv.M_nodup t (by omega) rList.1 hext_st1
            rList.2 hnext_len hnext_lt).1.nodes.length
        ≤ rList.1.nodes.length + t * (M.length * (6 * M.length + 5)) := hle_ih
      _ ≤ b.nodes.length + M.length * (6 * M.length + 5) +
            t * (M.length * (6 * M.length + 5)) := Nat.add_le_add_right hlen_step _
      _ = b.nodes.length + (t + 1) * (M.length * (6 * M.length + 5)) := by
            rw [Nat.add_mul t 1, Nat.one_mul]; ac_rfl

/-- Ordered stage-elimination derivation `P_π` (`≤ 7 * (ajpuN k)^3` nodes) under `findCollision = none`. -/
def buildPPi {k : Nat} (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) :
    PoolBuilder (ajpuGtCNF k) × Nat :=
  let rBase := buildBaseList st M J ρ hinv b hext_st M (fun _ h => h)
  have hext01 : b.Extends rBase.1 :=
    buildBaseList_extends st M J ρ hinv M b hext_st (fun _ h => h)
  have hext_st1 : st.builder.Extends rBase.1 := st.builder.extends_trans hext_st hext01
  have hrBase_lt := buildBaseList_len_lt st M J ρ hinv M b hext_st (fun _ h => h)
  have hM_pos : 0 < M.length := List.length_pos_of_ne_nil hinv.M_ne
  have hlen : rBase.2.length = (M.length - 1) + 1 := by rw [hrBase_lt.1]; omega
  have hbase_lt : ∀ idx, (hi : idx < (M.length - 1) + 1) →
      rBase.2[idx]'(by rw [hlen]; exact hi) < rBase.1.nodes.length := fun idx hi =>
    hrBase_lt.2 _ (List.getElem_mem (by rw [hlen]; exact hi))
  buildGtStages st M ρ hinv.M_nodup (M.length - 1) (by omega) rBase.1 hext_st1 rBase.2 hlen hbase_lt

/-- Correctness, `≤ 7 * (ajpuN k)^3` size bound, and regularity-under-`ρ` DFS closure for `buildPPi`. -/
theorem buildPPi_spec {k : Nat} (hk : 1 ≤ k) (st : PoolState k) (M : List (Fin (ajpuN k)))
    (J : Fin (ajpuN k) → Fin (ajpuN k)) (ρ : PartialAssign (ajpuN k * ajpuN k))
    (hinv : OrdPoolInv k M J ρ) (hcoll : findCollision st M J ρ = none)
    (b : PoolBuilder (ajpuGtCNF k)) (hext_st : st.builder.Extends b) :
    let res := buildPPi st M J ρ hinv b hext_st
    b.Extends res.1 ∧
    res.1.nodes.length ≤ b.nodes.length + 7 * (ajpuN k) ^ 3 ∧
    res.2 < res.1.nodes.length ∧
    (∀ lt ∈ res.1.clauses.getD res.2 [], litFalsified ρ lt) ∧
    (∀ (bExt : PoolBuilder (ajpuGtCNF k)), res.1.Extends bExt →
      ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
        res.1.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
        (∀ v ∈ pv, ρ v ≠ none) →
        ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn res.2 = some pool' ∧
          PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool') := by
  let rBase := buildBaseList st M J ρ hinv b hext_st M (fun _ h => h)
  have hrBase := buildBaseList_spec st M J ρ hinv hcoll M b hext_st (fun _ h => h)
  have hext01 : b.Extends rBase.1 := hrBase.1
  have hext_st1 : st.builder.Extends rBase.1 := st.builder.extends_trans hext_st hext01
  have hM_pos : 0 < M.length := List.length_pos_of_ne_nil hinv.M_ne
  have hlen : rBase.2.length = (M.length - 1) + 1 := by rw [hrBase.2.2.1]; omega
  have hbase_lt : ∀ idx, (hi : idx < (M.length - 1) + 1) →
      rBase.2[idx]'(by rw [hlen]; exact hi) < rBase.1.nodes.length := fun idx hi => by
    rcases hrBase.2.2.2 idx (by omega) with ⟨nodeIdx, hget, hlt, _, _⟩
    have heq : rBase.2[idx]'(by rw [hlen]; exact hi) = nodeIdx := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by rw [hlen]; exact hi), hget]
    rw [heq]; exact hlt
  have hbase_cl : ∀ idx, (hi : idx < (M.length - 1) + 1) →
      ∀ lt ∈ rBase.1.clauses.getD (rBase.2[idx]'(by rw [hlen]; exact hi)) [],
        AllowedM M ρ ((M.length - 1) + 1) (M[idx]'(by omega)) lt := fun idx hi lt hlt => by
    rcases hrBase.2.2.2 idx (by omega) with ⟨nodeIdx, hget, _, hcl, _⟩
    have heq : rBase.2[idx]'(by rw [hlen]; exact hi) = nodeIdx := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by rw [hlen]; exact hi), hget]
    rw [heq] at hlt
    have hsub_len : (M.length - 1) + 1 = M.length := by omega
    rw [hsub_len]
    exact hcl lt hlt
  have hbase_dfs : ∀ idx, (hi : idx < (M.length - 1) + 1) →
      ∀ (bExt : PoolBuilder (ajpuGtCNF k)), rBase.1.Extends bExt →
        ∀ {fuel : Nat} {pv : List (Fin (ajpuN k * ajpuN k))} {poolIn : List Nat},
          rBase.1.nodes.length ≤ fuel → PoolClosed bExt.nodes poolIn → st.pool ⊆ poolIn →
          (∀ v ∈ pv, v ∈ stageVars M ((M.length - 1) + 1) ∨ ρ v ≠ none) →
          ∃ pool', poolDFSCheck bExt.nodes fuel pv poolIn
              (rBase.2[idx]'(by rw [hlen]; exact hi)) = some pool' ∧
            PoolClosed bExt.nodes pool' ∧ poolIn ⊆ pool' := by
    intro idx hi bExt hextExt fuel pv poolIn hfuel hclN hsub hpv
    rcases hrBase.2.2.2 idx (by omega) with ⟨nodeIdx, hget, _, _, hdfs⟩
    have heq : rBase.2[idx]'(by rw [hlen]; exact hi) = nodeIdx := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by rw [hlen]; exact hi), hget]
    rw [heq]
    have hsub_len : (M.length - 1) + 1 = M.length := by omega
    rw [hsub_len] at hpv
    exact hdfs bExt hextExt hfuel hclN hsub hpv
  have hst := buildGtStages_spec st M J ρ hinv hcoll (M.length - 1) (by omega) rBase.1 hext_st1
    rBase.2 hlen hbase_lt hbase_cl hbase_dfs
  dsimp only [buildPPi]
  refine ⟨PoolBuilder.extends_trans hext01 hst.1, ?_, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2⟩
  have hM_le_N : M.length ≤ ajpuN k := by
    have h := nodup_length_le_of_subset M (List.finRange (ajpuN k)) hinv.M_nodup
      (fun x _ => List.mem_finRange x)
    simpa [List.length_finRange] using h
  let N := ajpuN k
  have hN27 : 27 ≤ N := by dsimp [N, ajpuN]; omega
  have h1 : rBase.1.nodes.length ≤ b.nodes.length + N * (4 * N + 1) := by
    refine Nat.le_trans hrBase.2.1 ?_
    dsimp only [N]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (4 * ajpuN k + 1) hM_le_N) _
  have h2 : (M.length - 1) * (M.length * (6 * M.length + 5)) ≤ N * (N * (6 * N + 5)) := by
    apply Nat.mul_le_mul (by omega)
    apply Nat.mul_le_mul hM_le_N
    dsimp only [N]
    omega
  have h3 := hst.2.1
  have hsq1 : N * (4 * N + 1) = 4 * (N * N) + N := by
    simp only [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_left_comm]
  have hsq2 : N * (N * (6 * N + 5)) = 6 * (N * (N * N)) + 5 * (N * N) := by
    simp only [Nat.mul_add]
    have ha : N * (N * (6 * N)) = 6 * (N * (N * N)) := by ac_rfl
    have hb : N * (N * 5) = 5 * (N * N) := by ac_rfl
    rw [ha, hb]
  have h10 : 9 * (N * N) + N ≤ N * (N * N) := by
    have hN_le_NN : N ≤ N * N := Nat.le_mul_self N
    have h10_le : 10 * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right (N * N) (by omega)
    omega
  have hpow : N ^ 3 = N * (N * N) := by simp [Nat.pow_succ, Nat.mul_assoc]
  calc (buildGtStages st M ρ hinv.M_nodup (M.length - 1) (by omega) rBase.1 hext_st1
          rBase.2 hlen hbase_lt).1.nodes.length
      ≤ rBase.1.nodes.length + (M.length - 1) * (M.length * (6 * M.length + 5)) := h3
    _ ≤ b.nodes.length + N * (4 * N + 1) + N * (N * (6 * N + 5)) := by omega
    _ ≤ b.nodes.length + 7 * (ajpuN k) ^ 3 := by
        change b.nodes.length + N * (4 * N + 1) + N * (N * (6 * N + 5)) ≤
          b.nodes.length + 7 * N ^ 3
        rw [hsq1, hsq2, hpow]
        omega

end PNP.PoolResStageElim
