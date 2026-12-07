/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robertson–Webb Cake-Cutting Query Model and Lower Bounds (`Edmonds–Pruhs` & `Procaccia`)

This module formalizes the adaptive Robertson–Webb (`cut`/`eval`) query model for fair division
of the heterogeneous cake `[0, 1]` and proves two foundational unconditional query lower bounds
for arbitrary (possibly non-contiguous) allocations:

1. **Robertson–Webb Query Model & Piecewise-Linear Valuations (`Section 1`):**
   - Defines rational cake valuations (`CakeVal`) over `[0, 1]` with monotone cumulative
     distribution functions (`cdf`) and exact Robertson–Webb `cut` oracles (`cutFn`), together
     with piecewise-linear cell valuations (`PLCell`, `plCellsToCakeVal`) and transcript-preserving
     `cut`-oracle specialization (`CakeVal.withCutOverrides`).
   - Defines general multi-piece allocations (`Allocation n`), contiguous allocations
     (`ContiguousAllocation n`), proportionality (`IsProportional`), and envy-freeness
     (`IsEnvyFree`), proving `isEnvyFree_implies_isProportional` and
     `uniform_envyFree_complete_len`.
   - Defines adaptive Robertson–Webb query protocols (`RWQuery n`, `RWProtocol n Out`),
     exact execution (`RWProtocol.run`), query-count accounting (`RWProtocol.queriesUsed`,
     `RWProtocol.agentQueriesUsed`), and the `2`-query Cut-and-Choose exact envy-free protocol
     (`cutAndChooseRWProtocol`, `cutAndChoose_envyFree`, `cutAndChoose_queries_eq_two`).
   - Credits Even–Paz (*Discrete Appl. Math.* 1984, `doi:10.1016/0166-218x(84)90005-2`),
     Brams–Taylor (*Amer. Math. Monthly* 1995, `doi:10.1080/00029890.1995.11990526`), and
     Robertson–Webb (*Cake-Cutting Algorithms: Be Fair If You Can*, A K Peters, 1998,
     `doi:10.1201/9781439863855`).

2. **Edmonds–Pruhs ('06/'11) `Ω(n log n)` Proportional Query Lower Bound (`Section 2`):**
   - Formalizes the adaptive longest-cell / midpoint-cut adversary (`EPGrid`, `epInsertPoint`,
     `epCutStep`, `epRunProtocol`) maintaining for each agent `i` a finite grid partition of
     `[0, 1]` whose positive-mass cells all have width at least `4 ^ (-q_i)` after `q_i`
     queries to agent `i`.
   - Proves the unqueried-cell concentration lemma (`ep_cell_concentration`): if an agent `i`
     receives total piece length `< 4 ^ (-q_i)`, the adversary constructs a consistent
     piecewise-linear valuation `v_i'` agreeing on every `eval` and `cut` query yet giving
     agent `i` total value `≤ 1 / (2 n) < 1 / n`.
   - Proves the unconditional `Ω(n log n)` lower bound `edmonds_pruhs_proportional_rw_lb`:
     for every `n ≥ 4` and every proportional Robertson–Webb protocol (even allowing non-contiguous
     pieces), there exists a profile on which `4 * totalQueries ≥ 3 * n * Nat.log 4 n`, crediting
     Edmonds–Pruhs (*SODA '06*, `doi:10.1145/1109557.1109588`; *ACM Trans. Algorithms* 2011,
     `doi:10.1145/2000807.2000819`).

3. **Procaccia ('09/'13/'16) `Ω(n²)` Envy-Free Query Lower Bound (`Section 3`):**
   - Formalizes the uniform-query adversary (`uniformCakeVal`) and proves the split-cell
     envy-injection lemma (`procaccia_split_cell_envy`): if any unqueried cell `C` of agent `i`
     partially overlaps another agent `j`'s piece (`0 < overlapLen C (A.pieces j) < C.len`),
     a strictly-positive-density perturbation consistent with all `eval` and `cut` queries makes
     agent `i` strictly envy agent `j`.
   - Proves `procaccia_envy_free_rw_lb`: for every `n ≥ 2` and every complete envy-free
     Robertson–Webb protocol (even allowing non-contiguous pieces), there exists a profile on
     which `2 * totalQueries ≥ n * (n - 1)`, crediting Procaccia (*Commun. ACM* 2013,
     `doi:10.1145/2483852.2483870`; *Handbook of Computational Social Choice* 2016,
     `doi:10.1017/CBO9781107446984.014`) and Deng–Qi–Saberi (*Oper. Res.* 2012,
     `doi:10.1287/opre.1120.1116`) for algorithmic solutions and complexity context.

4. **Concrete Adversarial-Oracle Witnesses & Negative Controls (`Section 4`):**
   - Kernel-checked witnesses for `n = 2` Cut-and-Choose (`2` queries), the free-disposal
     negative control (`0`-query empty envy-free allocation), the `n = 4` Edmonds–Pruhs
     query-budget threshold, and the `n = 3` Procaccia cell-straddle envy witness.

## External Prior-Art Attribution

Complements (without duplicating) existing Lean 4 fair-division upper-bound and mechanism
formalizations in:
- `https://github.com/cslib-community/cslib-frontier` (`GameTheory/FairDivision/*`,
  `SpernerHardness`)
- `https://github.com/facebookresearch/atlas-lean` (`RobertsonWebb`, `RentalHarmony`)
- `https://github.com/nikhgarg/EconCSLib` (`LMMS04FairDivision`)
- `https://github.com/Shreyas4991/Algolean` (`Algolean/Models/RobertsonWebb.lean`,
  Robertson–Webb model definitions only, with no query lower bounds)
- `https://github.com/YQL-Skorpion/cubic-EF-cake-cutting-slop` (non-contiguous multi-agent
  Robertson–Webb `Ω(n³)` deterministic lower bound and `O(n³)` / `O(n³ log n)` upper bounds)
-/

set_option autoImplicit false

namespace PNP.CakeCuttingQueryLBsCore

open scoped BigOperators

/-! ## Section 1: Cake Valuations, Allocations, and the Robertson–Webb Query Model -/

/-- A closed subinterval `[l, r] ⊆ [0, 1]` of the rational cake. -/
abbrev CakeInterval : Type := ℚ × ℚ

/-- Validity predicate for a cake subinterval `[l, r] ⊆ [0, 1]`. -/
def CakeInterval.Valid (I : CakeInterval) : Prop :=
  0 ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ 1

/-- Length `r - l` of a cake subinterval `[l, r]`. -/
def CakeInterval.len (I : CakeInterval) : ℚ :=
  I.2 - I.1

/-- Interior-disjointness of two cake subintervals: one ends at or before the other starts. -/
def CakeInterval.Disjoint (I J : CakeInterval) : Prop :=
  I.2 ≤ J.1 ∨ J.2 ≤ I.1

/-- Total length of a finite list of cake subintervals. -/
def intervalsLen (ps : List CakeInterval) : ℚ :=
  (ps.map CakeInterval.len).sum

/-- Intersection of two cake intervals, clamped to an empty interval if they do not overlap. -/
def CakeInterval.inter (I J : CakeInterval) : CakeInterval :=
  if max I.1 J.1 ≤ min I.2 J.2 then (max I.1 J.1, min I.2 J.2)
  else (max I.1 J.1, max I.1 J.1)

/-- Length of the intersection of two intervals `I` and `J`. -/
def CakeInterval.interLen (I J : CakeInterval) : ℚ :=
  (I.inter J).len

/-- Total overlap length between a single interval `C` and a list of intervals `ps`. -/
def overlapLen (C : CakeInterval) (ps : List CakeInterval) : ℚ :=
  (ps.map (CakeInterval.interLen C)).sum

/-- Length of a valid interval is non-negative. -/
theorem CakeInterval.len_nonneg {I : CakeInterval} (h : I.Valid) : 0 ≤ I.len := by
  dsimp only [CakeInterval.len]
  linarith [h.2.1]

/-- Total length of a list of valid intervals is non-negative. -/
theorem intervalsLen_nonneg {ps : List CakeInterval} (h : ∀ I ∈ ps, I.Valid) :
    0 ≤ intervalsLen ps := by
  induction ps with
  | nil => simp [intervalsLen]
  | cons I rest ih =>
    have h1 : 0 ≤ I.len := CakeInterval.len_nonneg (h I List.mem_cons_self)
    have h2 : 0 ≤ intervalsLen rest := ih (fun J hJ => h J (List.mem_cons_of_mem I hJ))
    simp only [intervalsLen, List.map_cons, List.sum_cons] at h2 ⊢
    linarith

/-- Intersection length is always non-negative. -/
theorem CakeInterval.interLen_nonneg (I J : CakeInterval) : 0 ≤ I.interLen J := by
  unfold CakeInterval.interLen CakeInterval.inter CakeInterval.len
  split_ifs with h
  · linarith
  · simp

/-- Intersection length is bounded above by the second interval's length when `J.1 ≤ J.2`. -/
theorem CakeInterval.interLen_le_right (I J : CakeInterval) (hJ : J.1 ≤ J.2) :
    I.interLen J ≤ J.len := by
  unfold CakeInterval.interLen CakeInterval.inter CakeInterval.len
  split_ifs with h
  · have h1 : J.1 ≤ max I.1 J.1 := le_max_right _ _
    have h2 : min I.2 J.2 ≤ J.2 := min_le_right _ _
    linarith
  · linarith

/-- Intersection length is bounded above by the first interval's length when `I.1 ≤ I.2`. -/
theorem CakeInterval.interLen_le_left (I J : CakeInterval) (hI : I.1 ≤ I.2) :
    I.interLen J ≤ I.len := by
  unfold CakeInterval.interLen CakeInterval.inter CakeInterval.len
  split_ifs with h
  · have h1 : I.1 ≤ max I.1 J.1 := le_max_left _ _
    have h2 : min I.2 J.2 ≤ I.2 := min_le_left _ _
    linarith
  · linarith

/-- Disjoint intervals have zero intersection length. -/
theorem CakeInterval.interLen_eq_zero_of_disjoint {I J : CakeInterval} (h : I.Disjoint J) :
    I.interLen J = 0 := by
  unfold CakeInterval.interLen CakeInterval.inter CakeInterval.len
  rcases h with h1 | h2
  · split_ifs with hle
    · have ha : J.1 ≤ max I.1 J.1 := le_max_right _ _
      have hb : min I.2 J.2 ≤ I.2 := min_le_left _ _
      linarith
    · ring
  · split_ifs with hle
    · have ha : I.1 ≤ max I.1 J.1 := le_max_left _ _
      have hb : min I.2 J.2 ≤ J.2 := min_le_right _ _
      linarith
    · ring

/-- Overlap length with any list of intervals is non-negative. -/
theorem overlapLen_nonneg (C : CakeInterval) (ps : List CakeInterval) :
    0 ≤ overlapLen C ps := by
  induction ps with
  | nil => simp [overlapLen]
  | cons I rest ih =>
    simp only [overlapLen, List.map_cons, List.sum_cons] at ih ⊢
    linarith [CakeInterval.interLen_nonneg C I]

/-- Overlap length of `C` with `ps` is bounded above by the total length of `ps`. -/
theorem overlapLen_le_intervalsLen (C : CakeInterval) {ps : List CakeInterval}
    (hps : ∀ I ∈ ps, I.Valid) :
    overlapLen C ps ≤ intervalsLen ps := by
  induction ps with
  | nil => simp [overlapLen, intervalsLen]
  | cons I rest ih =>
    have hI := CakeInterval.interLen_le_right C I (hps I List.mem_cons_self).2.1
    have hrest := ih (fun J hJ => hps J (List.mem_cons_of_mem I hJ))
    simp only [overlapLen, intervalsLen, List.map_cons, List.sum_cons] at hrest ⊢
    linarith

/-- Swap the order of summation in a nested `List.map ... |>.sum`. -/
theorem list_sum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → ℚ) :
    (A.map fun a => (B.map fun b => f a b).sum).sum =
      (B.map fun b => (A.map fun a => f a b).sum).sum := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    clear ih
    induction A with
    | nil => simp
    | cons a as iha =>
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- Pointwise monotonicity of `List.sum` over mapped rational functions. -/
theorem list_map_sum_le {α : Type} (L : List α) (f g : α → ℚ) (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Closed form for `interLen (a, b) I` as a difference of clamped endpoints. -/
theorem CakeInterval.interLen_eq_sub {a b : ℚ} (hab : a ≤ b) {I : CakeInterval} (hI : I.Valid) :
    CakeInterval.interLen (a, b) I = max a (min b I.2) - max a (min b I.1) := by
  unfold CakeInterval.interLen CakeInterval.inter CakeInterval.len
  by_cases hle : max a I.1 ≤ min b I.2
  · simp only [hle, ↓reduceIte]
    have h1 : max a (min b I.2) = min b I.2 :=
      max_eq_right (le_trans (le_max_left _ _) hle)
    have h2 : max a (min b I.1) = max a I.1 := by
      have : I.1 ≤ b := le_trans (le_max_right _ _) (le_trans hle (min_le_left _ _))
      rw [min_eq_right this]
    rw [h1, h2]
  · simp only [hle, ↓reduceIte, sub_self]
    by_cases hI2a : I.2 ≤ a
    · have hI1a : I.1 ≤ a := le_trans hI.2.1 hI2a
      rw [min_eq_right (le_trans hI2a hab), max_eq_left hI2a,
        min_eq_right (le_trans hI1a hab), max_eq_left hI1a, sub_self]
    · have hI1b : b ≤ I.1 := by
        by_contra hlt'
        push Not at hlt'
        exact hle (max_le (le_min hab (le_of_lt (lt_of_not_ge hI2a)))
          (le_min (le_of_lt hlt') hI.2.1))
      rw [min_eq_left (le_trans hI1b hI.2.1), min_eq_left hI1b, max_eq_right hab, sub_self]

/-- Additivity of `interLen` when splitting `[a, b]` at an interior point `m ∈ [a, b]`. -/
theorem CakeInterval.interLen_add_split {a m b : ℚ} (ham : a ≤ m) (hmb : m ≤ b)
    {I : CakeInterval} (hI : I.Valid) :
    CakeInterval.interLen (a, m) I + CakeInterval.interLen (m, b) I =
      CakeInterval.interLen (a, b) I := by
  rw [CakeInterval.interLen_eq_sub ham hI, CakeInterval.interLen_eq_sub hmb hI,
    CakeInterval.interLen_eq_sub (le_trans ham hmb) hI]
  have htri : ∀ t : ℚ, max a (min m t) + max m (min b t) = m + max a (min b t) := by
    intro t
    by_cases h1 : t ≤ a
    · rw [min_eq_right (le_trans h1 ham), max_eq_left h1,
        min_eq_right (le_trans h1 (le_trans ham hmb)),
        max_eq_left (le_trans h1 ham), max_eq_left h1]
      ring
    · by_cases h2 : t ≤ m
      · rw [min_eq_right h2, max_eq_right (le_of_lt (lt_of_not_ge h1)),
          min_eq_right (le_trans h2 hmb), max_eq_left h2,
          max_eq_right (le_of_lt (lt_of_not_ge h1))]
        ring
      · by_cases h3 : t ≤ b
        · rw [min_eq_left (le_of_lt (lt_of_not_ge h2)), max_eq_right ham,
            min_eq_right h3, max_eq_right (le_of_lt (lt_of_not_ge h2)),
            max_eq_right (le_of_lt (lt_of_not_ge h1))]
        · rw [min_eq_left (le_of_lt (lt_of_not_ge h2)), max_eq_right ham,
            min_eq_left (le_of_lt (lt_of_not_ge h3)), max_eq_right hmb,
            max_eq_right (le_trans ham hmb)]
  linarith [htri I.2, htri I.1]

/-- Consecutive intervals of a list of points. -/
def consecutiveGaps : List ℚ → List CakeInterval
  | [] => []
  | [_] => []
  | x :: y :: rest => (x, y) :: consecutiveGaps (y :: rest)

/-- Structural specification of every gap in `consecutiveGaps L` for a strictly increasing list `L`
contained in `[a, b]`. -/
theorem consecutiveGaps_mem_spec {a b : ℚ} {L : List ℚ} (hpw : L.Pairwise (· < ·))
    (hbnd : ∀ z ∈ L, a ≤ z ∧ z ≤ b) {g : CakeInterval} (hg : g ∈ consecutiveGaps L) :
    a ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ b ∧ ∀ z ∈ L, z ≤ g.1 ∨ g.2 ≤ z := by
  induction L with
  | nil => cases hg
  | cons x xs ih =>
    cases xs with
    | nil => cases hg
    | cons y ys =>
      simp only [consecutiveGaps, List.mem_cons] at hg
      rcases List.pairwise_cons.mp hpw with ⟨hxlt, hpw_y⟩
      rcases hg with rfl | hrest
      · refine ⟨(hbnd x List.mem_cons_self).1, hxlt y List.mem_cons_self,
          (hbnd y (List.mem_cons_of_mem _ List.mem_cons_self)).2, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl (le_refl _)
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact Or.inr (le_refl _)
          · exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_y).1 z hz''))
      · have ⟨h1, h2, h3, h4⟩ :=
          ih hpw_y (fun z hz => hbnd z (List.mem_cons_of_mem _ hz)) hrest
        refine ⟨h1, h2, h3, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · have hmem_g1 : g.1 ∈ y :: ys := by
            clear ih h4 h3 h2 h1 hxlt hbnd hpw_y hpw hz
            induction ys generalizing y with
            | nil => cases hrest
            | cons w ws ihw =>
              simp only [consecutiveGaps, List.mem_cons] at hrest
              rcases hrest with rfl | hr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ihw w hr)
          exact Or.inl (le_of_lt (hxlt g.1 hmem_g1))
        · exact h4 z hz'

/-- Telescoping sum of gap lengths for a strictly increasing list starting at `u` and ending at
`b`. -/
theorem consecutiveGaps_sum_len {b : ℚ} {u : ℚ} {ys : List ℚ}
    (hpw : (u :: ys).Pairwise (· < ·)) (hbnd : ∀ z ∈ u :: ys, z ≤ b) (hb : b ∈ u :: ys) :
    ((consecutiveGaps (u :: ys)).map CakeInterval.len).sum = b - u := by
  induction ys generalizing u with
  | nil =>
    simp only [List.mem_singleton] at hb
    subst hb
    simp [consecutiveGaps]
  | cons v vs ih =>
    have huv : u < v := (List.pairwise_cons.mp hpw).1 v List.mem_cons_self
    have hpw_v : (v :: vs).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hbv : b ∈ v :: vs := by
      rcases List.mem_cons.mp hb with rfl | hmem
      · have hvb : v ≤ b := hbnd v (List.mem_cons_of_mem _ List.mem_cons_self)
        linarith
      · exact hmem
    have hrec := ih hpw_v (fun z hz => hbnd z (List.mem_cons_of_mem _ hz)) hbv
    simp only [consecutiveGaps, List.map_cons, List.sum_cons, CakeInterval.len]
    linarith

/-- Insert `x : ℚ` into a strictly increasing list without duplicates. -/
def insertUnique (x : ℚ) : List ℚ → List ℚ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insertUnique x ys

/-- Sort a list of rationals in strictly increasing order while removing duplicates. -/
def sortUnique : List ℚ → List ℚ
  | [] => []
  | x :: xs => insertUnique x (sortUnique xs)

/-- Membership specification of `insertUnique`. -/
theorem mem_insertUnique {x z : ℚ} {L : List ℚ} :
    z ∈ insertUnique x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertUnique]
  | cons y ys ih =>
    unfold insertUnique
    split_ifs with h1 h2
    · simp
    · subst h2; simp
    · simp only [List.mem_cons, ih]; tauto

/-- Length bound for `insertUnique`. -/
theorem length_insertUnique_le (x : ℚ) (L : List ℚ) :
    (insertUnique x L).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertUnique]
  | cons y ys ih =>
    unfold insertUnique
    split_ifs
    · simp
    · simp
    · simp; omega

/-- `insertUnique` preserves strict pairwise ordering. -/
theorem pairwise_lt_insertUnique (x : ℚ) {L : List ℚ} (h : L.Pairwise (· < ·)) :
    (insertUnique x L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [insertUnique]
  | cons y ys ih =>
    rcases List.pairwise_cons.mp h with ⟨hylt, hys⟩
    unfold insertUnique
    split_ifs with h1 h2
    · exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact h1
        · exact lt_trans h1 (hylt z hmem), List.pairwise_cons.mpr ⟨hylt, hys⟩⟩
    · exact List.pairwise_cons.mpr ⟨hylt, hys⟩
    · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases mem_insertUnique.mp hz with rfl | hmem
        · exact hyx
        · exact hylt z hmem, ih hys⟩

/-- Membership specification of `sortUnique`. -/
theorem mem_sortUnique {z : ℚ} {L : List ℚ} : z ∈ sortUnique L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortUnique]
  | cons x xs ih => simp [sortUnique, mem_insertUnique, ih]

/-- Length bound for `sortUnique`. -/
theorem length_sortUnique_le (L : List ℚ) : (sortUnique L).length ≤ L.length := by
  induction L with
  | nil => simp [sortUnique]
  | cons x xs ih =>
    simp only [sortUnique, List.length_cons]
    have h := length_insertUnique_le x (sortUnique xs)
    omega

/-- `sortUnique L` is strictly increasing. -/
theorem pairwise_lt_sortUnique (L : List ℚ) : (sortUnique L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [sortUnique]
  | cons x xs ih => exact pairwise_lt_insertUnique x ih

/-- Sorted duplicate-free clipped endpoints of a list of intervals `ps` inside `[a, b]`. -/
def clippedPts (a b : ℚ) (ps : List CakeInterval) : List ℚ :=
  sortUnique (a :: b :: ps.flatMap (fun I => [max a (min b I.1), max a (min b I.2)]))

/-- Basic specification of `clippedPts a b ps` whenever `a < b`. -/
theorem clippedPts_spec {a b : ℚ} (hab : a < b) (ps : List CakeInterval) :
    let pts := clippedPts a b ps
    a ∈ pts ∧ b ∈ pts ∧
    (∀ I ∈ ps, max a (min b I.1) ∈ pts ∧ max a (min b I.2) ∈ pts) ∧
    (∀ z ∈ pts, a ≤ z ∧ z ≤ b) ∧
    pts.Pairwise (· < ·) := by
  refine ⟨?_, ?_, ?_, ?_, pairwise_lt_sortUnique _⟩
  · exact mem_sortUnique.mpr List.mem_cons_self
  · exact mem_sortUnique.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro I hI
    constructor <;> {
      apply mem_sortUnique.mpr
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨I, hI, by simp⟩
    }
  · intro z hz
    have h1 := mem_sortUnique.mp hz
    rcases List.mem_cons.mp h1 with rfl | h2
    · exact ⟨le_refl _, le_of_lt hab⟩
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact ⟨le_of_lt hab, le_refl _⟩
      · rcases List.mem_flatMap.mp h3 with ⟨I, _, hI⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
        rcases hI with rfl | rfl <;>
          exact ⟨le_max_left _ _, max_le (le_of_lt hab) (min_le_left _ _)⟩

/-- The head of `clippedPts a b ps` is `a`, decomposing `clippedPts a b ps = a :: rest`. -/
theorem clippedPts_head_eq {a b : ℚ} (hab : a < b) (ps : List CakeInterval) :
    ∃ rest : List ℚ, clippedPts a b ps = a :: rest := by
  have ⟨ha, _, _, hbnd, hpw⟩ := clippedPts_spec hab ps
  cases h : clippedPts a b ps with
  | nil => rw [h] at ha; cases ha
  | cons x xs =>
    rw [h] at ha hbnd hpw
    have hxa : x = a := by
      rcases List.mem_cons.mp ha with rfl | hmem
      · rfl
      · have hxlt : x < a := (List.pairwise_cons.mp hpw).1 a hmem
        linarith [(hbnd x List.mem_cons_self).1]
    exact ⟨xs, by rw [hxa]⟩

/-- Every gap of `clippedPts a b ps` is either contained in `I` or interior-disjoint from `I`, for
every `I ∈ ps`. -/
theorem clippedPts_gap_dich {a b : ℚ} (hab : a < b) {ps : List CakeInterval}
    {g : CakeInterval} (hg : g ∈ consecutiveGaps (clippedPts a b ps)) {I : CakeInterval} (hI : I ∈ ps) :
    (I.1 ≤ g.1 ∧ g.2 ≤ I.2) ∨ CakeInterval.Disjoint g I := by
  have ⟨_, _, hclip, hbnd, hpw⟩ := clippedPts_spec hab ps
  have ⟨hga, hglt, hgb, hno⟩ := consecutiveGaps_mem_spec hpw hbnd hg
  have ⟨hc1, hc2⟩ := hclip I hI
  by_cases h1 : g.2 ≤ I.1
  · exact Or.inr (Or.inl h1)
  · by_cases h2 : I.2 ≤ g.1
    · exact Or.inr (Or.inr h2)
    · left; constructor
      · rcases hno (max a (min b I.1)) hc1 with hle | hge
        · have hmin : min b I.1 ≤ g.1 := le_trans (le_max_right _ _) hle
          by_cases hbI : b ≤ I.1
          · linarith
          · rwa [min_eq_right (le_of_lt (lt_of_not_ge hbI))] at hmin
        · by_cases haI : a ≤ min b I.1
          · rw [max_eq_right haI] at hge; exact absurd (le_trans hge (min_le_right _ _)) h1
          · rw [max_eq_left (le_of_lt (lt_of_not_ge haI))] at hge; linarith
      · rcases hno (max a (min b I.2)) hc2 with hle | hge
        · have hmin : min b I.2 ≤ g.1 := le_trans (le_max_right _ _) hle
          by_cases hbI : b ≤ I.2
          · rw [min_eq_left hbI] at hmin; linarith
          · rw [min_eq_right (le_of_lt (lt_of_not_ge hbI))] at hmin; exact absurd hmin h2
        · by_cases haI : a ≤ min b I.2
          · rw [max_eq_right haI] at hge; exact le_trans hge (min_le_right _ _)
          · rw [max_eq_left (le_of_lt (lt_of_not_ge haI))] at hge; linarith

/-- Sum of `interLen g I` across `consecutiveGaps (clippedPts a b ps)` equals
`interLen (a, b) I`. -/
theorem clippedPts_sum_interLen {a b : ℚ} (hab : a < b) (ps : List CakeInterval)
    {I : CakeInterval} (hIv : I.Valid) :
    ((consecutiveGaps (clippedPts a b ps)).map fun g => CakeInterval.interLen g I).sum =
      CakeInterval.interLen (a, b) I := by
  have ⟨_, hb, _, hbnd, hpw⟩ := clippedPts_spec hab ps
  obtain ⟨xs, hxs⟩ := clippedPts_head_eq hab ps
  have hb' : b ∈ a :: xs := hxs ▸ hb
  have hpw' : (a :: xs).Pairwise (· < ·) := hxs ▸ hpw
  have hbnd' : ∀ z ∈ a :: xs, a ≤ z ∧ z ≤ b := hxs ▸ hbnd
  rw [hxs]
  have haux : ∀ (u : ℚ) (ys : List ℚ), (u :: ys).Pairwise (· < ·) →
      (∀ z ∈ u :: ys, z ≤ b) → b ∈ u :: ys →
      ((consecutiveGaps (u :: ys)).map fun g => CakeInterval.interLen g I).sum =
        CakeInterval.interLen (u, b) I := by
    intro u ys
    induction ys generalizing u with
    | nil =>
      intro _ _ hbu; simp only [List.mem_singleton] at hbu; subst hbu
      simp only [consecutiveGaps, List.map_nil, List.sum_nil]
      rw [CakeInterval.interLen_eq_sub (le_refl _) hIv,
        max_eq_left (min_le_left b I.2), max_eq_left (min_le_left b I.1), sub_self]
    | cons v vs ih =>
      intro hpw'' hbnd'' hbu
      have huv : u < v := (List.pairwise_cons.mp hpw'').1 v List.mem_cons_self
      have hbv : b ∈ v :: vs := by
        rcases List.mem_cons.mp hbu with rfl | hmem
        · linarith [hbnd'' v (List.mem_cons_of_mem _ List.mem_cons_self)]
        · exact hmem
      have hvb : v ≤ b := hbnd'' v (List.mem_cons_of_mem _ List.mem_cons_self)
      have hrec := ih v (List.pairwise_cons.mp hpw'').2
        (fun z hz => hbnd'' z (List.mem_cons_of_mem _ hz)) hbv
      simp only [consecutiveGaps, List.map_cons, List.sum_cons, hrec]
      exact CakeInterval.interLen_add_split (le_of_lt huv) hvb hIv
  exact haux a xs hpw' (fun z hz => (hbnd' z hz).2) hb'

/-- For any monotone function `f : ℚ → ℚ` and any pairwise-disjoint list `L` of valid intervals
contained in `[lo, hi]`, the sum of increments `f I.2 - f I.1` is at most `f hi - f lo`. -/
theorem monotone_disjoint_sum_le (f : ℚ → ℚ) (hf : ∀ x y : ℚ, x ≤ y → f x ≤ f y) :
    ∀ (k : Nat) (L : List CakeInterval) (lo hi : ℚ), L.length ≤ k → lo ≤ hi →
      (∀ I ∈ L, I.Valid ∧ lo ≤ I.1 ∧ I.2 ≤ hi) →
      L.Pairwise CakeInterval.Disjoint →
      (L.map (fun I => f I.2 - f I.1)).sum ≤ f hi - f lo := by
  intro k
  induction k with
  | zero =>
    intro L lo hi hlen hlo _ _
    cases L with
    | nil => simp [hf lo hi hlo]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro L lo hi hlen hlo hall hpw
    cases L with
    | nil => simp [hf lo hi hlo]
    | cons I rest =>
      rcases List.pairwise_cons.mp hpw with ⟨hIdisj, hrest_pw⟩
      have hIv : I.Valid := (hall I List.mem_cons_self).1
      have hIlo : lo ≤ I.1 := (hall I List.mem_cons_self).2.1
      have hIhi : I.2 ≤ hi := (hall I List.mem_cons_self).2.2
      let Lleft := rest.filter (fun J => decide (J.2 ≤ I.1))
      let Lright := rest.filter (fun J => !decide (J.2 ≤ I.1))
      have hsum_part : (rest.map (fun J => f J.2 - f J.1)).sum =
          (Lleft.map (fun J => f J.2 - f J.1)).sum +
          (Lright.map (fun J => f J.2 - f J.1)).sum := by
        dsimp only [Lleft, Lright]
        clear ih hIdisj hrest_pw hall hlen hpw
        induction rest with
        | nil => simp
        | cons J Js ihJ =>
          by_cases hJ : J.2 ≤ I.1
          · simp only [List.filter_cons, hJ, decide_true, Bool.not_true, ↓reduceIte,
              Bool.false_eq_true, List.map_cons, List.sum_cons]
            linarith [ihJ]
          · simp only [List.filter_cons, hJ, decide_false, Bool.not_false, ↓reduceIte,
              Bool.false_eq_true, List.map_cons, List.sum_cons]
            linarith [ihJ]
      have hlen_rest : rest.length ≤ k := Nat.le_of_succ_le_succ hlen
      have hlenL : Lleft.length ≤ k := le_trans (List.length_filter_le _ _) hlen_rest
      have hlenR : Lright.length ≤ k := le_trans (List.length_filter_le _ _) hlen_rest
      have hallL : ∀ J ∈ Lleft, J.Valid ∧ lo ≤ J.1 ∧ J.2 ≤ I.1 := by
        intro J hJ
        have h1 := List.mem_filter.mp hJ
        have h2 := hall J (List.mem_cons_of_mem I h1.1)
        exact ⟨h2.1, h2.2.1, of_decide_eq_true h1.2⟩
      have hallR : ∀ J ∈ Lright, J.Valid ∧ I.2 ≤ J.1 ∧ J.2 ≤ hi := by
        intro J hJ
        have h1 := List.mem_filter.mp hJ
        have h2 := hall J (List.mem_cons_of_mem I h1.1)
        have hnot : ¬ J.2 ≤ I.1 := by
          simpa using h1.2
        have hge : I.2 ≤ J.1 := by
          rcases hIdisj J h1.1 with hle | hle
          · exact hle
          · exact absurd hle hnot
        exact ⟨h2.1, hge, h2.2.2⟩
      have hpwL : Lleft.Pairwise CakeInterval.Disjoint :=
        List.Pairwise.filter _ hrest_pw
      have hpwR : Lright.Pairwise CakeInterval.Disjoint :=
        List.Pairwise.filter _ hrest_pw
      have hL := ih Lleft lo I.1 hlenL hIlo hallL hpwL
      have hR := ih Lright I.2 hi hlenR hIhi hallR hpwR
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- Specialization of `monotone_disjoint_sum_le` to `f = id`: any pairwise-disjoint list of
intervals inside `[lo, hi]` has total length at most `hi - lo`. -/
theorem intervalsLen_le_of_pairwise_disjoint {L : List CakeInterval} {lo hi : ℚ} (hlo : lo ≤ hi)
    (hall : ∀ I ∈ L, I.Valid ∧ lo ≤ I.1 ∧ I.2 ≤ hi) (hpw : L.Pairwise CakeInterval.Disjoint) :
    intervalsLen L ≤ hi - lo := by
  exact monotone_disjoint_sum_le (fun x => x) (fun _ _ h => h) L.length L lo hi (le_refl _) hlo
    hall hpw

/-- Overlap of a valid interval `C` with any pairwise-disjoint list `ps` of valid intervals is at
most `C.len`. -/
theorem overlapLen_le_len_of_pairwise_disjoint {C : CakeInterval} (hC : C.Valid)
    {ps : List CakeInterval} (hps : ∀ I ∈ ps, I.Valid) (hpw : ps.Pairwise CakeInterval.Disjoint) :
    overlapLen C ps ≤ C.len := by
  let f (z : ℚ) : ℚ := max C.1 (min C.2 z)
  have hf : ∀ x y : ℚ, x ≤ y → f x ≤ f y := fun _ _ hxy =>
    max_le_max_left C.1 (min_le_min_left C.2 hxy)
  have heq : overlapLen C ps = (ps.map fun I => f I.2 - f I.1).sum := by
    dsimp only [overlapLen]
    congr 1
    exact List.map_congr_left (fun I hI => CakeInterval.interLen_eq_sub hC.2.1 (hps I hI))
  rw [heq]
  have hle := monotone_disjoint_sum_le f hf ps.length ps 0 1 (le_refl _) (by norm_num)
    (fun I hI => ⟨hps I hI, (hps I hI).1, (hps I hI).2.2⟩) hpw
  have hf0 : f 0 = C.1 := by
    dsimp only [f]
    rw [min_eq_right (le_trans hC.1 hC.2.1), max_eq_left hC.1]
  have hf1 : f 1 = C.2 := by
    dsimp only [f]
    rw [min_eq_left hC.2.2, max_eq_right hC.2.1]
  rw [hf0, hf1] at hle
  exact hle

/-- A rational additive cake valuation on `[0, 1]` equipped with a normalized monotone cumulative
distribution function `cdf` and an exact Robertson–Webb `cut` oracle `cutFn`. -/
structure CakeVal where
  -- Cumulative value `v([0, x])` for `x ∈ [0, 1]`.
  cdf : ℚ → ℚ
  -- Boundary normalization at `0`.
  cdf_zero : cdf 0 = 0
  -- Boundary normalization at `1`.
  cdf_one : cdf 1 = 1
  -- Monotonicity on `[0, 1]`.
  mono : ∀ x y : ℚ, 0 ≤ x → x ≤ y → y ≤ 1 → cdf x ≤ cdf y
  -- Exact Robertson–Webb `cut(x, α)` oracle returning `y ∈ [x, 1]` with `cdf y = cdf x + α`.
  cutFn : ℚ → ℚ → ℚ
  -- Correctness of `cutFn` whenever `0 ≤ x ≤ 1`, `0 ≤ α`, and `cdf x + α ≤ 1`.
  cutFn_spec : ∀ x α : ℚ, 0 ≤ x → x ≤ 1 → 0 ≤ α → cdf x + α ≤ 1 →
    x ≤ cutFn x α ∧ cutFn x α ≤ 1 ∧ cdf (cutFn x α) = cdf x + α

/-- Value of a single interval `[l, r]` under valuation `v` (zero if `r < l`). -/
def CakeVal.pieceVal (v : CakeVal) (l r : ℚ) : ℚ :=
  if l ≤ r then v.cdf r - v.cdf l else 0

/-- Value of a list of cake intervals under valuation `v`. -/
def CakeVal.allocVal (v : CakeVal) (ps : List CakeInterval) : ℚ :=
  (ps.map (fun I => v.pieceVal I.1 I.2)).sum

/-- `pieceVal` is non-negative for any valid interval. -/
theorem CakeVal.pieceVal_nonneg (v : CakeVal) {I : CakeInterval} (h : I.Valid) :
    0 ≤ v.pieceVal I.1 I.2 := by
  simp only [CakeVal.pieceVal, h.2.1, ↓reduceIte]
  linarith [v.mono I.1 I.2 h.1 h.2.1 h.2.2]

/-- `allocVal` is non-negative for any list of valid intervals. -/
theorem CakeVal.allocVal_nonneg (v : CakeVal) {ps : List CakeInterval}
    (h : ∀ I ∈ ps, I.Valid) : 0 ≤ v.allocVal ps := by
  induction ps with
  | nil => simp [CakeVal.allocVal]
  | cons I rest ih =>
    have h1 := v.pieceVal_nonneg (h I List.mem_cons_self)
    have h2 := ih (fun J hJ => h J (List.mem_cons_of_mem I hJ))
    simp only [CakeVal.allocVal, List.map_cons, List.sum_cons] at h2 ⊢
    linarith

/-- `pieceVal` over `[0, 1]` equals `1`. -/
@[simp]
theorem CakeVal.pieceVal_zero_one (v : CakeVal) : v.pieceVal 0 1 = 1 := by
  simp [CakeVal.pieceVal, v.cdf_zero, v.cdf_one]

/-- Additivity of `pieceVal` at an intermediate cutpoint `x ≤ y ≤ z`. -/
theorem CakeVal.pieceVal_add (v : CakeVal) {x y z : ℚ} (hxy : x ≤ y) (hyz : y ≤ z) :
    v.pieceVal x y + v.pieceVal y z = v.pieceVal x z := by
  have hxz : x ≤ z := le_trans hxy hyz
  simp only [CakeVal.pieceVal, hxy, hyz, hxz, ↓reduceIte]
  ring

/-- Lookup a recorded `(x, α) ↦ y` cut reply from a finite override table. -/
def lookupCutOverride (tbl : List (ℚ × ℚ × ℚ)) (x α : ℚ) : Option ℚ :=
  match tbl with
  | [] => none
  | (x', α', y') :: rest => if x' = x ∧ α' = α then some y' else lookupCutOverride rest x α

/-- Override a `CakeVal`'s `cutFn` on a finite table of valid recorded `(x, α, y)` triples without
changing `cdf`. -/
def CakeVal.withCutOverrides (v : CakeVal) (tbl : List (ℚ × ℚ × ℚ))
    (hvalid : ∀ t ∈ tbl, 0 ≤ t.1 → t.1 ≤ 1 → 0 ≤ t.2.1 → v.cdf t.1 + t.2.1 ≤ 1 →
      t.1 ≤ t.2.2 ∧ t.2.2 ≤ 1 ∧ v.cdf t.2.2 = v.cdf t.1 + t.2.1) : CakeVal where
  cdf := v.cdf
  cdf_zero := v.cdf_zero
  cdf_one := v.cdf_one
  mono := v.mono
  cutFn x α := match lookupCutOverride tbl x α with | some y => y | none => v.cutFn x α
  cutFn_spec x α hx hx1 hα hsum := by
    have hlookup : ∀ (L : List (ℚ × ℚ × ℚ)) (y : ℚ),
        lookupCutOverride L x α = some y → (x, α, y) ∈ L := by
      intro L y
      induction L with
      | nil => intro h; cases h
      | cons t ts ih =>
        intro h
        rcases t with ⟨x', α', y'⟩
        simp only [lookupCutOverride] at h
        split_ifs at h with heq
        · injection h with hy
          rcases heq with ⟨rfl, rfl⟩
          rw [← hy]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
    cases h : lookupCutOverride tbl x α with
    | none => exact v.cutFn_spec x α hx hx1 hα hsum
    | some y => exact hvalid (x, α, y) (hlookup tbl y h) hx hx1 hα hsum

/-- The canonical uniform valuation `v([0, x]) = clamp(x, 0, 1)` on `[0, 1]`. -/
def uniformCakeVal : CakeVal where
  cdf x := max 0 (min 1 x)
  cdf_zero := by norm_num
  cdf_one := by norm_num
  mono x y hx hxy hy := by
    have h1 : min 1 x = x := min_eq_right (le_trans hxy hy)
    have h2 : min 1 y = y := min_eq_right hy
    rw [h1, h2, max_eq_right hx, max_eq_right (le_trans hx hxy)]
    exact hxy
  cutFn x α := max 0 (min 1 (x + α))
  cutFn_spec x α hx hx1 hα hsum := by
    have hcx : max 0 (min 1 x) = x := by rw [min_eq_right hx1, max_eq_right hx]
    rw [hcx] at hsum
    have hxa0 : 0 ≤ x + α := by linarith
    have hcut : max 0 (min 1 (x + α)) = x + α := by
      rw [min_eq_right hsum, max_eq_right hxa0]
    rw [hcut, hcut, hcx]
    exact ⟨by linarith, hsum, rfl⟩

/-- On any valid interval `I`, the uniform valuation equals its length `I.len`. -/
theorem uniformCakeVal_pieceVal {I : CakeInterval} (h : I.Valid) :
    uniformCakeVal.pieceVal I.1 I.2 = I.len := by
  simp only [CakeVal.pieceVal, uniformCakeVal, CakeInterval.len, h.2.1, ↓reduceIte]
  rw [min_eq_right h.2.2, max_eq_right (le_trans h.1 h.2.1)]
  rw [min_eq_right (le_trans h.2.1 h.2.2), max_eq_right h.1]

/-- On any list of valid intervals, the uniform valuation equals `intervalsLen`. -/
theorem uniformCakeVal_allocVal {ps : List CakeInterval} (h : ∀ I ∈ ps, I.Valid) :
    uniformCakeVal.allocVal ps = intervalsLen ps := by
  induction ps with
  | nil => simp [CakeVal.allocVal, intervalsLen]
  | cons I rest ih =>
    have hrec := ih (fun J hJ => h J (List.mem_cons_of_mem I hJ))
    simp only [CakeVal.allocVal, intervalsLen, List.map_cons, List.sum_cons] at hrec ⊢
    rw [uniformCakeVal_pieceVal (h I List.mem_cons_self), hrec]

/-! ### Piecewise-Linear Cake Valuations & Cell Refinements -/

/-- A piecewise-linear cell `(l, r, w)` specifying interval `[l, r]` carrying rational mass `w`. -/
structure PLCell where
  -- Left endpoint of the cell.
  l : ℚ
  -- Right endpoint of the cell.
  r : ℚ
  -- Total valuation mass placed on `[l, r]`.
  w : ℚ

/-- A finite list of contiguous cells partitioning `[a, b]` with strictly positive widths. -/
def PLCellsPartition (a b : ℚ) : List PLCell → Prop
  | [] => a = b
  | c :: cs => c.l = a ∧ c.l < c.r ∧ PLCellsPartition c.r b cs

/-- Every cell list partitioning `[a, b]` satisfies `a ≤ b`. -/
theorem plCellsPartition_le {a b : ℚ} {cs : List PLCell} (hp : PLCellsPartition a b cs) :
    a ≤ b := by
  induction cs generalizing a with
  | nil => exact le_of_eq hp
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    have hrb := ih hrest
    linarith

/-- Every cell in a partition of `[a, b]` lies within `[a, b]` with `c.l < c.r`. -/
theorem plCellsPartition_mem_bounds {a b : ℚ} {cs : List PLCell} (hp : PLCellsPartition a b cs)
    {c : PLCell} (hc : c ∈ cs) : a ≤ c.l ∧ c.l < c.r ∧ c.r ≤ b := by
  induction cs generalizing a with
  | nil => cases hc
  | cons d rest ih =>
    rcases hp with ⟨hdl, hdlt, hrest⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ⟨le_of_eq hdl.symm, hdlt, plCellsPartition_le hrest⟩
    · have ⟨h1, h2, h3⟩ := ih hrest hmem
      exact ⟨by linarith, h2, h3⟩

/-- Total mass of a list of piecewise-linear cells. -/
def plCellsMass (cs : List PLCell) : ℚ :=
  (cs.map PLCell.w).sum

/-- Total mass is non-negative when all cell weights are non-negative. -/
theorem plCellsMass_nonneg {cs : List PLCell} (hw : ∀ c ∈ cs, 0 ≤ c.w) :
    0 ≤ plCellsMass cs := by
  induction cs with
  | nil => simp [plCellsMass]
  | cons c rest ih =>
    have h1 := hw c List.mem_cons_self
    have h2 := ih (fun d hd => hw d (List.mem_cons_of_mem c hd))
    simp only [plCellsMass, List.map_cons, List.sum_cons] at h2 ⊢
    linarith

/-- Cumulative mass up to `x` accumulated linearly across a cell list. -/
def plCdfAux (x : ℚ) : List PLCell → ℚ
  | [] => 0
  | c :: cs =>
    if x ≤ c.l then 0
    else if x ≤ c.r then c.w * ((x - c.l) / (c.r - c.l))
    else c.w + plCdfAux x cs

/-- Exact leftmost inverse of `plCdfAux` for a target cumulative mass `t`. -/
def plInvAux (t : ℚ) : List PLCell → ℚ
  | [] => 1
  | c :: cs =>
    if t ≤ 0 then c.l
    else if t ≤ c.w then c.l + (c.r - c.l) * (t / c.w)
    else plInvAux (t - c.w) cs

/-- `plCdfAux x cs` is `0` whenever `x ≤ a` for a partition of `[a, b]`. -/
theorem plCdfAux_eq_zero_of_le {a b x : ℚ} {cs : List PLCell}
    (hp : PLCellsPartition a b cs) (hx : x ≤ a) :
    plCdfAux x cs = 0 := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    rcases hp with ⟨hcl, _, _⟩
    simp only [plCdfAux, hcl, hx, ↓reduceIte]

/-- `plCdfAux x cs` equals `plCellsMass cs` whenever `b ≤ x` for a partition of `[a, b]`. -/
theorem plCdfAux_eq_mass_of_ge {a b x : ℚ} {cs : List PLCell}
    (hp : PLCellsPartition a b cs) (hx : b ≤ x) :
    plCdfAux x cs = plCellsMass cs := by
  induction cs generalizing a with
  | nil => simp [plCdfAux, plCellsMass]
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    have hrb : c.r ≤ b := plCellsPartition_le hrest
    have hnot1 : ¬ x ≤ c.l := by linarith
    simp only [plCdfAux, plCellsMass, List.map_cons, List.sum_cons, hnot1, ↓reduceIte]
    by_cases hcr : x ≤ c.r
    · have hxeq : x = c.r := le_antisymm hcr (le_trans hrb hx)
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons d ds =>
          rcases hrest with ⟨hdl, hdlt, hds⟩
          have hdb := plCellsPartition_le hds
          linarith
      subst hrest_nil
      have hne : c.r - c.l ≠ 0 := by linarith
      simp only [hxeq, le_refl, ↓reduceIte, div_self hne, mul_one, List.map_nil, List.sum_nil, add_zero]
    · simp only [hcr, ↓reduceIte]
      have hrec := ih hrest
      dsimp only [plCellsMass] at hrec
      rw [hrec]

/-- Monotonicity of `plCdfAux` for any cell list with non-negative weights. -/
theorem plCdfAux_mono {a b x y : ℚ} {cs : List PLCell}
    (hp : PLCellsPartition a b cs) (hw : ∀ c ∈ cs, 0 ≤ c.w) (hxy : x ≤ y) :
    plCdfAux x cs ≤ plCdfAux y cs := by
  induction cs generalizing a x y with
  | nil => simp [plCdfAux]
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    have hcw : 0 ≤ c.w := hw c List.mem_cons_self
    have hrestw : ∀ d ∈ rest, 0 ≤ d.w := fun d hd => hw d (List.mem_cons_of_mem c hd)
    have hpos : 0 < c.r - c.l := by linarith
    unfold plCdfAux
    by_cases hx1 : x ≤ c.l
    · simp only [hx1, ↓reduceIte]
      by_cases hy1 : y ≤ c.l
      · simp [hy1]
      · simp only [hy1, ↓reduceIte]
        by_cases hy2 : y ≤ c.r
        · simp only [hy2, ↓reduceIte]
          exact mul_nonneg hcw (div_nonneg (by linarith) (le_of_lt hpos))
        · simp only [hy2, ↓reduceIte]
          have h0 : 0 ≤ plCdfAux y rest := by
            have := ih hrest hrestw (show c.r ≤ y by linarith)
            rw [plCdfAux_eq_zero_of_le hrest (le_refl c.r)] at this
            exact this
          linarith
    · simp only [hx1, ↓reduceIte]
      have hy1 : ¬ y ≤ c.l := by linarith
      simp only [hy1, ↓reduceIte]
      by_cases hx2 : x ≤ c.r
      · simp only [hx2, ↓reduceIte]
        by_cases hy2 : y ≤ c.r
        · simp only [hy2, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)) hcw
        · simp only [hy2, ↓reduceIte]
          have hle1 : (x - c.l) / (c.r - c.l) ≤ 1 := by
            rw [div_le_one hpos]; linarith
          have hmul : c.w * ((x - c.l) / (c.r - c.l)) ≤ c.w := by
            calc c.w * ((x - c.l) / (c.r - c.l)) ≤ c.w * 1 :=
                  mul_le_mul_of_nonneg_left hle1 hcw
              _ = c.w := mul_one _
          have h0 : 0 ≤ plCdfAux y rest := by
            have := ih hrest hrestw (show c.r ≤ y by linarith)
            rw [plCdfAux_eq_zero_of_le hrest (le_refl c.r)] at this
            exact this
          linarith
      · simp only [hx2, ↓reduceIte]
        have hy2 : ¬ y ≤ c.r := by linarith
        simp only [hy2, ↓reduceIte]
        linarith [ih hrest hrestw hxy]

/-- `plInvAux` lands in `[a, b]` and hits the exact cumulative mass `t` whenever
`0 ≤ t ≤ plCellsMass cs` and `cs ≠ []`. -/
theorem plInvAux_spec {a b t : ℚ} {cs : List PLCell}
    (hp : PLCellsPartition a b cs) (hw : ∀ c ∈ cs, 0 ≤ c.w) (hne : cs ≠ [])
    (ht0 : 0 ≤ t) (ht1 : t ≤ plCellsMass cs) :
    a ≤ plInvAux t cs ∧ plInvAux t cs ≤ b ∧ plCdfAux (plInvAux t cs) cs = t := by
  induction cs generalizing a t with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    have hrb : c.r ≤ b := plCellsPartition_le hrest
    unfold plInvAux
    by_cases h0 : t ≤ 0
    · have ht_eq : t = 0 := le_antisymm h0 ht0
      simp only [h0, ↓reduceIte]
      refine ⟨le_of_eq hcl.symm, by linarith, ?_⟩
      have hpc : PLCellsPartition a b (c :: rest) := ⟨hcl, hlt, hrest⟩
      rw [ht_eq, plCdfAux_eq_zero_of_le hpc (le_of_eq hcl)]
    · simp only [h0, ↓reduceIte]
      have ht_pos : 0 < t := lt_of_not_ge h0
      by_cases hcw_le : t ≤ c.w
      · simp only [hcw_le, ↓reduceIte]
        have hcw_pos : 0 < c.w := lt_of_lt_of_le ht_pos hcw_le
        have hratio_pos : 0 < t / c.w := div_pos ht_pos hcw_pos
        have hratio_le : t / c.w ≤ 1 := (div_le_one hcw_pos).mpr hcw_le
        have hwidth_pos : 0 < c.r - c.l := by linarith
        have hwidth_ne : c.r - c.l ≠ 0 := ne_of_gt hwidth_pos
        let y := c.l + (c.r - c.l) * (t / c.w)
        have hyl : c.l < y := by
          dsimp only [y]
          have : 0 < (c.r - c.l) * (t / c.w) := mul_pos hwidth_pos hratio_pos
          linarith
        have hyr : y ≤ c.r := by
          dsimp only [y]
          have : (c.r - c.l) * (t / c.w) ≤ (c.r - c.l) * 1 :=
            mul_le_mul_of_nonneg_left hratio_le (le_of_lt hwidth_pos)
          linarith
        refine ⟨by linarith, by linarith, ?_⟩
        change plCdfAux y (c :: rest) = t
        unfold plCdfAux
        have hnot1 : ¬ y ≤ c.l := not_le.mpr hyl
        simp only [hnot1, hyr, ↓reduceIte]
        dsimp only [y]
        have hcw_ne : c.w ≠ 0 := ne_of_gt hcw_pos
        field_simp [hwidth_ne, hcw_ne]
        ring
      · simp only [hcw_le, ↓reduceIte]
        have hrest_ne : rest ≠ [] := by
          intro hr
          subst hr
          simp [plCellsMass] at ht1
          linarith
        have hrestw : ∀ d ∈ rest, 0 ≤ d.w := fun d hd => hw d (List.mem_cons_of_mem c hd)
        have ht1' : t - c.w ≤ plCellsMass rest := by
          simp only [plCellsMass, List.map_cons, List.sum_cons] at ht1 ⊢
          linarith
        obtain ⟨hy1, hy2, hy3⟩ := ih hrest hrestw hrest_ne (by linarith) ht1'
        have hy_gt_cr : c.r < plInvAux (t - c.w) rest := by
          by_contra hle
          push Not at hle
          have hzero := plCdfAux_eq_zero_of_le hrest hle
          rw [hy3] at hzero
          linarith
        refine ⟨by linarith, hy2, ?_⟩
        unfold plCdfAux
        have hnot1 : ¬ plInvAux (t - c.w) rest ≤ c.l := by linarith
        have hnot2 : ¬ plInvAux (t - c.w) rest ≤ c.r := not_le.mpr hy_gt_cr
        simp only [hnot1, hnot2, ↓reduceIte, hy3]
        ring

/-- Construct a `CakeVal` from any partition `cs` of `[0, 1]` with non-negative weights summing
to `1`. -/
def plCellsToCakeVal (cs : List PLCell) (hp : PLCellsPartition 0 1 cs)
    (hw : ∀ c ∈ cs, 0 ≤ c.w) (hmass : plCellsMass cs = 1) : CakeVal where
  cdf x := plCdfAux x cs
  cdf_zero := plCdfAux_eq_zero_of_le hp (le_refl 0)
  cdf_one := by rw [plCdfAux_eq_mass_of_ge hp (le_refl 1), hmass]
  mono _ _ _ hxy _ := plCdfAux_mono hp hw hxy
  cutFn x α := if α ≤ 0 then x else plInvAux (plCdfAux x cs + α) cs
  cutFn_spec x α hx hx1 hα hsum := by
    by_cases hα0 : α ≤ 0
    · have heq : α = 0 := le_antisymm hα0 hα
      simp [heq, hx1]
    · simp only [hα0, ↓reduceIte]
      have hα_pos : 0 < α := lt_of_not_ge hα0
      have hne : cs ≠ [] := by
        intro hnil; subst hnil; simp [plCellsMass] at hmass
      have hx0 : 0 ≤ plCdfAux x cs := by
        have := plCdfAux_mono hp hw hx
        rwa [plCdfAux_eq_zero_of_le hp (le_refl 0)] at this
      have ht1 : plCdfAux x cs + α ≤ plCellsMass cs := by rw [hmass]; exact hsum
      obtain ⟨_, hy1, hycdf⟩ := plInvAux_spec hp hw hne (by linarith) ht1
      have hxy : x ≤ plInvAux (plCdfAux x cs + α) cs := by
        by_contra hlt
        push Not at hlt
        have hmono := plCdfAux_mono hp hw (le_of_lt hlt)
        rw [hycdf] at hmono
        linarith
      exact ⟨hxy, hy1, hycdf⟩

/-- Append preserves `PLCellsPartition`. -/
theorem plCellsPartition_append {a m b : ℚ} {cs₁ cs₂ : List PLCell}
    (h1 : PLCellsPartition a m cs₁) (h2 : PLCellsPartition m b cs₂) :
    PLCellsPartition a b (cs₁ ++ cs₂) := by
  induction cs₁ generalizing a with
  | nil =>
    rw [List.nil_append]
    rw [show a = m from h1]
    exact h2
  | cons c rest ih =>
    rcases h1 with ⟨hcl, hlt, hrest⟩
    exact ⟨hcl, hlt, ih hrest⟩

/-- `plCellsMass` is additive over list append. -/
theorem plCellsMass_append (cs₁ cs₂ : List PLCell) :
    plCellsMass (cs₁ ++ cs₂) = plCellsMass cs₁ + plCellsMass cs₂ := by
  simp [plCellsMass, List.map_append, List.sum_append]

/-- `plCdfAux` splits cleanly across `cs₁ ++ cs₂` at the boundary `m`. -/
theorem plCdfAux_append {a m b x : ℚ} {cs₁ cs₂ : List PLCell}
    (h1 : PLCellsPartition a m cs₁) (h2 : PLCellsPartition m b cs₂) :
    plCdfAux x (cs₁ ++ cs₂) =
      if x ≤ m then plCdfAux x cs₁ else plCellsMass cs₁ + plCdfAux x cs₂ := by
  induction cs₁ generalizing a with
  | nil =>
    have ham : a = m := h1
    subst ham
    simp only [List.nil_append, plCdfAux, plCellsMass, List.map_nil, List.sum_nil, zero_add]
    split_ifs with hx
    · exact plCdfAux_eq_zero_of_le h2 hx
    · rfl
  | cons c rest ih =>
    rcases h1 with ⟨hcl, hlt, hrest⟩
    have hrm : c.r ≤ m := plCellsPartition_le hrest
    simp only [List.cons_append, plCdfAux, plCellsMass, List.map_cons, List.sum_cons]
    by_cases hx1 : x ≤ c.l
    · have hxm : x ≤ m := by linarith
      simp [hx1, hxm]
    · simp only [hx1, ↓reduceIte]
      by_cases hx2 : x ≤ c.r
      · have hxm : x ≤ m := le_trans hx2 hrm
        simp [hx2, hxm]
      · simp only [hx2, ↓reduceIte]
        rw [ih hrest]
        split_ifs with hxm
        · rfl
        · dsimp only [plCellsMass]; ring

/-- Additivity of `plCdfAux I.2 - plCdfAux I.1` across `cs₁ ++ cs₂` for any `I.1 ≤ I.2`. -/
theorem plCdfAux_diff_append {a m b : ℚ} {cs₁ cs₂ : List PLCell}
    (h1 : PLCellsPartition a m cs₁) (h2 : PLCellsPartition m b cs₂)
    {x y : ℚ} (hxy : x ≤ y) :
    plCdfAux y (cs₁ ++ cs₂) - plCdfAux x (cs₁ ++ cs₂) =
      (plCdfAux y cs₁ - plCdfAux x cs₁) + (plCdfAux y cs₂ - plCdfAux x cs₂) := by
  rw [plCdfAux_append h1 h2, plCdfAux_append h1 h2]
  by_cases hy : y ≤ m
  · have hx : x ≤ m := le_trans hxy hy
    simp only [hy, hx, ↓reduceIte]
    rw [plCdfAux_eq_zero_of_le h2 hy, plCdfAux_eq_zero_of_le h2 hx]
    ring
  · by_cases hx : x ≤ m
    · simp only [hy, hx, ↓reduceIte]
      rw [plCdfAux_eq_mass_of_ge h1 (le_of_lt (lt_of_not_ge hy)),
        plCdfAux_eq_zero_of_le h2 hx]
      ring
    · simp only [hy, hx, ↓reduceIte]
      rw [plCdfAux_eq_mass_of_ge h1 (le_of_lt (lt_of_not_ge hy)),
        plCdfAux_eq_mass_of_ge h1 (le_of_lt (lt_of_not_ge hx))]
      ring

/-- A refinement relation `CellRefines c sub`: `sub` partitions `[c.l, c.r]`, preserves mass
`plCellsMass sub = c.w`, and keeps non-negative weights. -/
structure CellRefines (c : PLCell) (sub : List PLCell) : Prop where
  -- `sub` partitions `[c.l, c.r]`.
  part : PLCellsPartition c.l c.r sub
  -- Total mass is preserved.
  mass : plCellsMass sub = c.w
  -- Every subcell weight is non-negative.
  nonneg : ∀ d ∈ sub, 0 ≤ d.w

/-- Cell-by-cell refinement of a full cell list `cs` into `(cs.map ref).flatten`. -/
def refineCells (ref : PLCell → List PLCell) (cs : List PLCell) : List PLCell :=
  (cs.map ref).flatten

/-- Refinement preserves `PLCellsPartition`. -/
theorem refineCells_part {a b : ℚ} {cs : List PLCell} {ref : PLCell → List PLCell}
    (hp : PLCellsPartition a b cs) (href : ∀ c ∈ cs, CellRefines c (ref c)) :
    PLCellsPartition a b (refineCells ref cs) := by
  induction cs generalizing a with
  | nil => exact hp
  | cons c rest ih =>
    rcases hp with ⟨hcl, _, hrest⟩
    have hc := href c List.mem_cons_self
    have h1 : PLCellsPartition a c.r (ref c) := by rw [← hcl]; exact hc.part
    have h2 : PLCellsPartition c.r b (refineCells ref rest) :=
      ih hrest (fun d hd => href d (List.mem_cons_of_mem c hd))
    simpa [refineCells] using plCellsPartition_append h1 h2

/-- Refinement preserves total mass `plCellsMass`. -/
theorem refineCells_mass {cs : List PLCell} {ref : PLCell → List PLCell}
    (href : ∀ c ∈ cs, CellRefines c (ref c)) :
    plCellsMass (refineCells ref cs) = plCellsMass cs := by
  induction cs with
  | nil => simp [refineCells, plCellsMass]
  | cons c rest ih =>
    have h1 := (href c List.mem_cons_self).mass
    have h2 := ih (fun d hd => href d (List.mem_cons_of_mem c hd))
    change plCellsMass (ref c ++ refineCells ref rest) = c.w + plCellsMass rest
    rw [plCellsMass_append, h1, h2]

/-- Refinement preserves non-negativity of cell weights. -/
theorem refineCells_nonneg {cs : List PLCell} {ref : PLCell → List PLCell}
    (href : ∀ c ∈ cs, CellRefines c (ref c)) :
    ∀ d ∈ refineCells ref cs, 0 ≤ d.w := by
  intro d hd
  simp only [refineCells, List.mem_flatten, List.mem_map] at hd
  rcases hd with ⟨sub, ⟨c, hc, rfl⟩, hdsub⟩
  exact (href c hc).nonneg d hdsub

/-- Grid endpoints of a cell list `cs`: all left and right endpoints of cells in `cs`, plus any
point outside `(0, 1)`. -/
def isOutsideCellInteriors (cs : List PLCell) (x : ℚ) : Prop :=
  ∀ c ∈ cs, x ≤ c.l ∨ c.r ≤ x

/-- Refinement preserves `plCdfAux` at every point outside all open cell interiors of `cs`. -/
theorem refineCells_cdf_outside {a b x : ℚ} {cs : List PLCell} {ref : PLCell → List PLCell}
    (hp : PLCellsPartition a b cs) (href : ∀ c ∈ cs, CellRefines c (ref c))
    (hx : isOutsideCellInteriors cs x) :
    plCdfAux x (refineCells ref cs) = plCdfAux x cs := by
  induction cs generalizing a with
  | nil => simp [refineCells, plCdfAux]
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    have hc := href c List.mem_cons_self
    have hrest_ref : ∀ d ∈ rest, CellRefines d (ref d) :=
      fun d hd => href d (List.mem_cons_of_mem c hd)
    have h1 : PLCellsPartition a c.r (ref c) := by rw [← hcl]; exact hc.part
    have h2 : PLCellsPartition c.r b (refineCells ref rest) := refineCells_part hrest hrest_ref
    change plCdfAux x (ref c ++ refineCells ref rest) = plCdfAux x (c :: rest)
    rw [plCdfAux_append h1 h2]
    rcases hx c List.mem_cons_self with hle | hge
    · have hle_r : x ≤ c.r := le_trans hle (le_of_lt hlt)
      simp only [hle_r, ↓reduceIte]
      rw [plCdfAux_eq_zero_of_le hc.part hle]
      simp [plCdfAux, hle]
    · by_cases heq : x = c.r
      · subst heq
        simp only [le_refl, ↓reduceIte]
        rw [plCdfAux_eq_mass_of_ge hc.part (le_refl c.r), hc.mass]
        have hnotl : ¬ c.r ≤ c.l := not_le.mpr hlt
        have hne : c.r - c.l ≠ 0 := by linarith
        simp [plCdfAux, hnotl, div_self hne]
      · have hgt : ¬ x ≤ c.r := by intro hle; exact heq (le_antisymm hle hge)
        have hnotl : ¬ x ≤ c.l := by linarith
        simp only [hgt, ↓reduceIte, hc.mass]
        simp only [plCdfAux, hnotl, hgt, ↓reduceIte]
        rw [ih hrest hrest_ref (fun d hd => hx d (List.mem_cons_of_mem c hd))]

/-- `plCdfAux I.2 - plCdfAux I.1` decomposes additively across refined cells. -/
theorem refineCells_diff_sum {a b : ℚ} {cs : List PLCell} {ref : PLCell → List PLCell}
    (hp : PLCellsPartition a b cs) (href : ∀ c ∈ cs, CellRefines c (ref c))
    {x y : ℚ} (hxy : x ≤ y) :
    plCdfAux y (refineCells ref cs) - plCdfAux x (refineCells ref cs) =
      (cs.map (fun c => plCdfAux y (ref c) - plCdfAux x (ref c))).sum := by
  induction cs generalizing a with
  | nil => simp [refineCells, plCdfAux]
  | cons c rest ih =>
    rcases hp with ⟨hcl, _, hrest⟩
    have hc := href c List.mem_cons_self
    have hrest_ref : ∀ d ∈ rest, CellRefines d (ref d) :=
      fun d hd => href d (List.mem_cons_of_mem c hd)
    have h1 : PLCellsPartition a c.r (ref c) := by rw [← hcl]; exact hc.part
    have h2 : PLCellsPartition c.r b (refineCells ref rest) := refineCells_part hrest hrest_ref
    change plCdfAux y (ref c ++ refineCells ref rest) - plCdfAux x (ref c ++ refineCells ref rest) =
      (plCdfAux y (ref c) - plCdfAux x (ref c)) +
      (rest.map (fun d => plCdfAux y (ref d) - plCdfAux x (ref d))).sum
    rw [plCdfAux_diff_append h1 h2 hxy]
    congr 1
    exact ih hrest hrest_ref

/-- For any partition `cs` of `[a, b]` where `c.w = c.r - c.l` (uniform density `1`), `plCdfAux`
equals `max 0 (min b x - a)` on `[a, b]` (specifically `x` when `a = 0, b = 1, 0 ≤ x ≤ 1`). -/
theorem plCdfAux_uniform {a b x : ℚ} {cs : List PLCell}
    (hp : PLCellsPartition a b cs) (hu : ∀ c ∈ cs, c.w = c.r - c.l) :
    plCdfAux x cs = max 0 (min b x - a) := by
  induction cs generalizing a with
  | nil =>
    have hab : a = b := hp
    subst hab
    simp only [plCdfAux]
    symm
    apply max_eq_left
    linarith [min_le_left a x]
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    have hcw : c.w = c.r - c.l := hu c List.mem_cons_self
    have hrb : c.r ≤ b := plCellsPartition_le hrest
    unfold plCdfAux
    by_cases hx1 : x ≤ c.l
    · simp only [hx1, ↓reduceIte]
      symm
      apply max_eq_left
      have : min b x ≤ x := min_le_right _ _
      linarith
    · simp only [hx1, ↓reduceIte]
      by_cases hx2 : x ≤ c.r
      · simp only [hx2, ↓reduceIte]
        have hne : c.r - c.l ≠ 0 := by linarith
        have hmin : min b x = x := min_eq_right (le_trans hx2 hrb)
        rw [hcw, mul_div_cancel₀ _ hne, hmin, hcl]
        symm
        exact max_eq_right (by linarith)
      · simp only [hx2, ↓reduceIte]
        rw [ih hrest (fun d hd => hu d (List.mem_cons_of_mem c hd)), hcw]
        have hbx : c.r ≤ min b x := le_min hrb (le_of_lt (lt_of_not_ge hx2))
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        linarith

/-! ### Allocations, Proportionality, Envy-Freeness, and Robertson–Webb Protocols -/

/-- A general (possibly non-contiguous) cake allocation assigning each of `n` agents a finite
list of pairwise-disjoint valid intervals in `[0, 1]`. -/
structure Allocation (n : Nat) where
  -- Pieces allocated to each agent `i : Fin n`.
  pieces : Fin n → List CakeInterval
  -- Every allocated interval is valid in `[0, 1]`.
  valid : ∀ i, ∀ I ∈ pieces i, I.Valid
  -- Pieces of distinct agents are interior-disjoint.
  disjoint_agents : ∀ i j, i ≠ j → ∀ I ∈ pieces i, ∀ J ∈ pieces j, I.Disjoint J
  -- Pieces within the same agent's bundle are pairwise interior-disjoint.
  disjoint_self : ∀ i, (pieces i).Pairwise CakeInterval.Disjoint

/-- A contiguous allocation cuts `[0, 1]` into `n` disjoint intervals, one per agent. -/
structure ContiguousAllocation (n : Nat) where
  -- Single interval assigned to each agent `i : Fin n`.
  piece : Fin n → CakeInterval
  -- Every assigned interval is valid in `[0, 1]`.
  valid : ∀ i, (piece i).Valid
  -- Distinct agents receive interior-disjoint intervals.
  disjoint : ∀ i j, i ≠ j → (piece i).Disjoint (piece j)

/-- Embed any contiguous allocation as a general allocation with singleton piece lists. -/
def ContiguousAllocation.toAllocation {n : Nat} (A : ContiguousAllocation n) : Allocation n where
  pieces i := [A.piece i]
  valid i I hI := by
    simp only [List.mem_singleton] at hI
    rw [hI]
    exact A.valid i
  disjoint_agents i j hij I hI J hJ := by
    simp only [List.mem_singleton] at hI hJ
    rw [hI, hJ]
    exact A.disjoint i j hij
  disjoint_self _ := List.pairwise_singleton _ _

/-- Total cake length allocated across all agents in `A` is at most `1`. -/
theorem Allocation.sum_intervalsLen_le_one {n : Nat} (A : Allocation n) :
    (∑ i : Fin n, intervalsLen (A.pieces i)) ≤ 1 := by
  let allP : List CakeInterval := (List.finRange n).flatMap A.pieces
  have hsum : (∑ i : Fin n, intervalsLen (A.pieces i)) = intervalsLen allP := by
    have haux : ∀ (L : List (Fin n)),
        (L.map (fun i => intervalsLen (A.pieces i))).sum =
          intervalsLen (L.flatMap A.pieces) := by
      intro L
      induction L with
      | nil => simp [intervalsLen]
      | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, intervalsLen,
          List.map_append, List.sum_append] at ih ⊢
        linarith
    rw [← haux (List.finRange n)]
    rw [← Fin.sum_univ_def]
  rw [hsum]
  have hall : ∀ I ∈ allP, I.Valid ∧ 0 ≤ I.1 ∧ I.2 ≤ 1 := by
    intro I hI
    rcases List.mem_flatMap.mp hI with ⟨i, _, hIi⟩
    have hv := A.valid i I hIi
    exact ⟨hv, hv.1, hv.2.2⟩
  have hpw : allP.Pairwise CakeInterval.Disjoint := by
    have haux : ∀ (L : List (Fin n)), L.Nodup →
        (L.flatMap A.pieces).Pairwise CakeInterval.Disjoint := by
      intro L hnd
      induction L with
      | nil => simp
      | cons i rest ih =>
        rcases List.nodup_cons.mp hnd with ⟨hni, hnd_rest⟩
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨A.disjoint_self i, ih hnd_rest, ?_⟩
        intro I hI J hJ
        rcases List.mem_flatMap.mp hJ with ⟨j, hj, hJj⟩
        have hij : i ≠ j := fun h => hni (h ▸ hj)
        exact A.disjoint_agents i j hij I hI J hJj
    exact haux (List.finRange n) (List.nodup_finRange n)
  have hle := intervalsLen_le_of_pairwise_disjoint (by norm_num : (0 : ℚ) ≤ 1) hall hpw
  linarith

/-- Completeness predicate: the allocation distributes the full cake length `1`. -/
def Allocation.IsComplete {n : Nat} (A : Allocation n) : Prop :=
  (∑ i : Fin n, intervalsLen (A.pieces i)) = 1

/-- Proportionality: every agent values their own bundle at least `1 / n` (written multiplicatively
as `1 ≤ n * v_i(A_i)`). -/
def IsProportional {n : Nat} (v : Fin n → CakeVal) (A : Allocation n) : Prop :=
  ∀ i : Fin n, (1 : ℚ) ≤ (n : ℚ) * (v i).allocVal (A.pieces i)

/-- Exact envy-freeness: no agent strictly prefers another agent's bundle to their own. -/
def IsEnvyFree {n : Nat} (v : Fin n → CakeVal) (A : Allocation n) : Prop :=
  ∀ i j : Fin n, (v i).allocVal (A.pieces j) ≤ (v i).allocVal (A.pieces i)

/-- Under the uniform valuation, completeness plus envy-freeness forces every agent's bundle to
have exact total length `1 / n`. -/
theorem uniform_envyFree_complete_len {n : Nat} (A : Allocation n)
    (hcomp : A.IsComplete) (hef : IsEnvyFree (fun _ => uniformCakeVal) A) (i : Fin n) :
    (n : ℚ) * intervalsLen (A.pieces i) = 1 := by
  have heq : ∀ j : Fin n, intervalsLen (A.pieces j) = intervalsLen (A.pieces i) := by
    intro j
    have h1 := hef i j
    have h2 := hef j i
    rw [uniformCakeVal_allocVal (A.valid i), uniformCakeVal_allocVal (A.valid j)] at h1 h2
    exact le_antisymm h1 h2
  have hsum : ∑ j : Fin n, intervalsLen (A.pieces j) = (n : ℚ) * intervalsLen (A.pieces i) := by
    calc ∑ j : Fin n, intervalsLen (A.pieces j)
        = ∑ _j : Fin n, intervalsLen (A.pieces i) := Finset.sum_congr rfl (fun j _ => heq j)
      _ = (n : ℚ) * intervalsLen (A.pieces i) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [← hsum]
  exact hcomp

/-- Envy-freeness implies proportionality whenever every valuation sums to `1` over the allocated
pieces. -/
theorem isEnvyFree_implies_isProportional {n : Nat} {v : Fin n → CakeVal} {A : Allocation n}
    (hsum : ∀ i : Fin n, (∑ j : Fin n, (v i).allocVal (A.pieces j)) = 1)
    (hef : IsEnvyFree v A) : IsProportional v A := by
  intro i
  have hle : ∑ j : Fin n, (v i).allocVal (A.pieces j) ≤
      ∑ _j : Fin n, (v i).allocVal (A.pieces i) :=
    Finset.sum_le_sum (fun j _ => hef i j)
  rw [hsum i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact hle

/-- A single Robertson–Webb query to one of `n` agents: either `eval(i, x, y)` or `cut(i, x, α)`. -/
inductive RWQuery (n : Nat) where
  -- Query `v_i([x, y])` for agent `i`.
  | eval (i : Fin n) (x y : ℚ) : RWQuery n
  -- Query `y` such that `v_i([x, y]) = α` for agent `i`.
  | cut (i : Fin n) (x α : ℚ) : RWQuery n

/-- The agent addressed by a Robertson–Webb query. -/
def RWQuery.agent {n : Nat} : RWQuery n → Fin n
  | .eval i _ _ => i
  | .cut i _ _ => i

/-- Exact oracle answer to a Robertson–Webb query on valuation profile `v`. -/
def rwAnswer {n : Nat} (v : Fin n → CakeVal) : RWQuery n → ℚ
  | .eval i x y => (v i).pieceVal x y
  | .cut i x α => (v i).cutFn x α

/-- An adaptive finite Robertson–Webb protocol returning `Out`. -/
inductive RWProtocol (n : Nat) (Out : Type) where
  -- Terminate and output `out`.
  | output (out : Out) : RWProtocol n Out
  -- Ask query `q` and branch adaptively on the rational oracle reply.
  | query (q : RWQuery n) (next : ℚ → RWProtocol n Out) : RWProtocol n Out

/-- Execute a Robertson–Webb protocol against valuation profile `v`. -/
def RWProtocol.run {n : Nat} {Out : Type} :
    RWProtocol n Out → (Fin n → CakeVal) → Out
  | .output out, _ => out
  | .query q next, v => (next (rwAnswer v q)).run v

/-- Number of queries asked by `p` on valuation profile `v`. -/
def RWProtocol.queriesUsed {n : Nat} {Out : Type} :
    RWProtocol n Out → (Fin n → CakeVal) → Nat
  | .output _, _ => 0
  | .query q next, v => 1 + (next (rwAnswer v q)).queriesUsed v

/-- Number of queries directed specifically to agent `i` during execution of `p` on `v`. -/
def RWProtocol.agentQueriesUsed {n : Nat} {Out : Type} (i : Fin n) :
    RWProtocol n Out → (Fin n → CakeVal) → Nat
  | .output _, _ => 0
  | .query q next, v =>
    (if q.agent = i then 1 else 0) + (next (rwAnswer v q)).agentQueriesUsed i v

/-- The sum of per-agent query counts equals `queriesUsed`. -/
theorem RWProtocol.sum_agentQueriesUsed {n : Nat} {Out : Type} (p : RWProtocol n Out)
    (v : Fin n → CakeVal) :
    (∑ i : Fin n, p.agentQueriesUsed i v) = p.queriesUsed v := by
  induction p with
  | output _ => simp [RWProtocol.agentQueriesUsed, RWProtocol.queriesUsed]
  | query q next ih =>
    simp only [RWProtocol.agentQueriesUsed, RWProtocol.queriesUsed, Finset.sum_add_distrib, ih]
    have h1 : (∑ i : Fin n, if q.agent = i then (1 : Nat) else 0) = 1 := by
      simp
    omega

/-- Depth bound predicate: every execution branch of `p` asks at most `d` queries. -/
def RWProtocol.DepthLe {n : Nat} {Out : Type} : Nat → RWProtocol n Out → Prop
  | _, .output _ => True
  | 0, .query _ _ => False
  | d + 1, .query _ next => ∀ r : ℚ, (next r).DepthLe d

/-- Every protocol with `DepthLe d` uses at most `d` queries on every profile `v`. -/
theorem RWProtocol.queriesUsed_le_of_depthLe {n : Nat} {Out : Type} {d : Nat}
    {p : RWProtocol n Out} (hd : p.DepthLe d) (v : Fin n → CakeVal) :
    p.queriesUsed v ≤ d := by
  induction p generalizing d with
  | output _ => simp [RWProtocol.queriesUsed]
  | query q next ih =>
    cases d with
    | zero => cases hd
    | succ d =>
      simp only [RWProtocol.queriesUsed]
      have hsub := ih (rwAnswer v q) (hd (rwAnswer v q))
      omega

/-- **Cut-and-Choose (`n = 2`) Exact Envy-Free Robertson–Webb Protocol (`2` Queries):**
Agent `0` cuts at `x = cut(0, 0, 1/2)`, then Agent `1` evaluates `v_1([0, x])` and takes the
higher-valued side while Agent `0` takes the other side. -/
def cutAndChooseRWProtocol : RWProtocol 2 (ContiguousAllocation 2) :=
  .query (.cut 0 0 (1 / 2)) fun x =>
    let xc := max 0 (min 1 x)
    .query (.eval 1 0 xc) fun vL =>
      if (1 : ℚ) / 2 ≤ vL then
        .output {
          piece := fun i => if i = 0 then (xc, 1) else (0, xc)
          valid := fun i => by
            have h0 : 0 ≤ xc := le_max_left _ _
            have h1 : xc ≤ 1 := max_le (by norm_num) (min_le_left _ _)
            split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
          disjoint := fun i j hij => by
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact Or.inr (le_refl xc)
            · exact Or.inl (le_refl xc)
            · exact absurd rfl hij
        }
      else
        .output {
          piece := fun i => if i = 0 then (0, xc) else (xc, 1)
          valid := fun i => by
            have h0 : 0 ≤ xc := le_max_left _ _
            have h1 : xc ≤ 1 := max_le (by norm_num) (min_le_left _ _)
            split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
          disjoint := fun i j hij => by
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact Or.inl (le_refl xc)
            · exact Or.inr (le_refl xc)
            · exact absurd rfl hij
        }

/-- Cut-and-Choose uses exactly `2` Robertson–Webb queries on every 2-agent profile. -/
theorem cutAndChoose_queries_eq_two (v : Fin 2 → CakeVal) :
    cutAndChooseRWProtocol.queriesUsed v = 2 := by
  simp only [cutAndChooseRWProtocol, RWProtocol.queriesUsed]
  split_ifs <;> rfl

/-- Cut-and-Choose is exact envy-free on every 2-agent `CakeVal` profile. -/
theorem cutAndChoose_envyFree (v : Fin 2 → CakeVal) :
    IsEnvyFree v (cutAndChooseRWProtocol.run v).toAllocation := by
  have hspec := (v 0).cutFn_spec 0 (1 / 2) (le_refl 0) (by norm_num) (by norm_num)
    (by rw [(v 0).cdf_zero]; norm_num)
  rcases hspec with ⟨hx0, hx1, hxcdf⟩
  rw [(v 0).cdf_zero, zero_add] at hxcdf
  set x := (v 0).cutFn 0 (1 / 2)
  have hxc : max 0 (min 1 x) = x := by rw [min_eq_right hx1, max_eq_right hx0]
  have h0L : (v 0).pieceVal 0 x = 1 / 2 := by
    simp [CakeVal.pieceVal, hx0, (v 0).cdf_zero, hxcdf]
  have h0R : (v 0).pieceVal x 1 = 1 / 2 := by
    simp [CakeVal.pieceVal, hx1, (v 0).cdf_one, hxcdf]; norm_num
  have h1sum : (v 1).pieceVal 0 x + (v 1).pieceVal x 1 = 1 := by
    rw [CakeVal.pieceVal_add (v 1) hx0 hx1, CakeVal.pieceVal_zero_one]
  intro i j
  simp only [cutAndChooseRWProtocol, RWProtocol.run]
  have hxc' : max 0 (min 1 ((v 0).cutFn 0 (1 / 2))) = x := hxc
  split_ifs with h1L
  · simp only [RWProtocol.run, rwAnswer, ContiguousAllocation.toAllocation, CakeVal.allocVal,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hxc'] at h1L ⊢
    fin_cases i <;> fin_cases j <;> (simp [h0L, h0R]; try linarith)
  · simp only [RWProtocol.run, rwAnswer, ContiguousAllocation.toAllocation, CakeVal.allocVal,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hxc'] at h1L ⊢
    fin_cases i <;> fin_cases j <;> (simp [h0L, h0R]; try linarith)

/-! ## Section 2: Edmonds–Pruhs ('06/'11) `Ω(n log n)` Proportional Query Lower Bound -/

/-- Geometric unqueried-subinterval lemma: given `[a, b]` with `a < b` and valid intervals `ps`
with `intervalsLen ps < b - a`, there exists `[u, v] ⊆ [a, b]` (`a ≤ u < v ≤ b`)
interior-disjoint from every interval in `ps`. -/
theorem exists_disjoint_subinterval_of_len_lt {a b : ℚ} (hab : a < b)
    {ps : List CakeInterval} (hps : ∀ I ∈ ps, I.Valid) (hlt : intervalsLen ps < b - a) :
    ∃ u v : ℚ, a ≤ u ∧ u < v ∧ v ≤ b ∧ ∀ I ∈ ps, CakeInterval.Disjoint (u, v) I := by
  let pts : List ℚ := clippedPts a b ps
  have ⟨_, hb_mem, _, hpts_bounds, hlt_pw⟩ := clippedPts_spec hab ps
  have hsum_gaps : ((consecutiveGaps pts).map CakeInterval.len).sum = b - a := by
    obtain ⟨xs, hxs⟩ := clippedPts_head_eq hab ps
    have hb' : b ∈ a :: xs := hxs ▸ hb_mem
    have hpw' : (a :: xs).Pairwise (· < ·) := hxs ▸ hlt_pw
    have hbnd' : ∀ z ∈ a :: xs, a ≤ z ∧ z ≤ b := hxs ▸ hpts_bounds
    change ((consecutiveGaps (clippedPts a b ps)).map CakeInterval.len).sum = b - a
    rw [hxs]
    exact consecutiveGaps_sum_len hpw' (fun z hz => (hbnd' z hz).2) hb'
  by_contra hall
  push Not at hall
  have hcov : ∀ g ∈ consecutiveGaps pts, ∃ I ∈ ps, I.1 ≤ g.1 ∧ g.2 ≤ I.2 := by
    intro g hg
    have ⟨hga, hglt, hgb, _⟩ := consecutiveGaps_mem_spec hlt_pw hpts_bounds hg
    obtain ⟨I, hI, hnd⟩ := hall g.1 g.2 hga hglt hgb
    rcases clippedPts_gap_dich hab hg hI with hsub | hdisj
    · exact ⟨I, hI, hsub⟩
    · exact absurd hdisj hnd
  have hsum_le : ((consecutiveGaps pts).map CakeInterval.len).sum ≤ intervalsLen ps := by
    have hstep1 : ((consecutiveGaps pts).map CakeInterval.len).sum ≤
        ((consecutiveGaps pts).map (fun g => overlapLen g ps)).sum := by
      apply list_map_sum_le
      intro g hg
      obtain ⟨I, hI, h1, h2⟩ := hcov g hg
      have hgle : g.1 ≤ g.2 := le_of_lt (consecutiveGaps_mem_spec hlt_pw hpts_bounds hg).2.1
      have hinter : CakeInterval.interLen g I = g.len := by
        unfold CakeInterval.interLen CakeInterval.inter CakeInterval.len
        simp only [max_eq_left h1, min_eq_left h2, hgle, ↓reduceIte]
      have hmem : CakeInterval.interLen g I ≤ overlapLen g ps := by
        have haux : ∀ (qs : List CakeInterval), I ∈ qs → CakeInterval.interLen g I ≤ overlapLen g qs := by
          intro qs
          induction qs with
          | nil => intro h; cases h
          | cons J Js ihJ =>
            intro hmem'
            simp only [overlapLen, List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem' with rfl | hJs
            · have hnn := overlapLen_nonneg g Js; dsimp only [overlapLen] at hnn; linarith
            · have hnn := CakeInterval.interLen_nonneg g J
              have hrec := ihJ hJs; dsimp only [overlapLen] at hrec; linarith
        exact haux ps hI
      linarith
    have hstep2 : ((consecutiveGaps pts).map (fun g => overlapLen g ps)).sum ≤ intervalsLen ps := by
      change ((consecutiveGaps pts).map fun g => (ps.map fun I => CakeInterval.interLen g I).sum).sum ≤
        intervalsLen ps
      rw [list_sum_swap]; dsimp only [intervalsLen]
      apply list_map_sum_le; intro I hI
      rw [clippedPts_sum_interLen hab ps (hps I hI)]
      exact CakeInterval.interLen_le_right (a, b) I (hps I hI).2.1
    exact le_trans hstep1 hstep2
  linarith

/-- Build a refinement of cell `c` concentrating `(1 - δ)` of `c.w` inside `[u, v] ⊆ [c.l, c.r]`
and spreading `δ` across the remaining side(s). -/
def concentrateCell (c : PLCell) (u v δ : ℚ) : List PLCell :=
  if c.l < u then
    if v < c.r then
      [⟨c.l, u, c.w * (δ / 2)⟩, ⟨u, v, c.w * (1 - δ)⟩, ⟨v, c.r, c.w * (δ / 2)⟩]
    else
      [⟨c.l, u, c.w * δ⟩, ⟨u, c.r, c.w * (1 - δ)⟩]
  else
    if v < c.r then
      [⟨c.l, v, c.w * (1 - δ)⟩, ⟨v, c.r, c.w * δ⟩]
    else
      [c]

/-- `concentrateCell c u v δ` satisfies `CellRefines c` whenever `c.l ≤ u < v ≤ c.r`, `0 ≤ c.w`,
and `0 < δ < 1`. -/
theorem concentrateCell_refines {c : PLCell} {u v δ : ℚ}
    (hcu : c.l ≤ u) (huv : u < v) (hvc : v ≤ c.r) (hcw : 0 ≤ c.w) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    CellRefines c (concentrateCell c u v δ) := by
  unfold concentrateCell
  split_ifs with h1 h2 h3
  · refine ⟨⟨rfl, h1, rfl, huv, rfl, h2, rfl⟩, ?_, ?_⟩
    · simp [plCellsMass]; ring
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> nlinarith
  · have hvr : v = c.r := le_antisymm hvc (le_of_not_gt h2)
    refine ⟨⟨rfl, h1, rfl, by linarith, rfl⟩, ?_, ?_⟩
    · simp [plCellsMass]; ring
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> nlinarith
  · have hlu : c.l = u := le_antisymm hcu (le_of_not_gt h1)
    refine ⟨⟨rfl, by linarith, rfl, h3, rfl⟩, ?_, ?_⟩
    · simp [plCellsMass]; ring
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> nlinarith
  · have hlu : c.l = u := le_antisymm hcu (le_of_not_gt h1)
    have hvr : v = c.r := le_antisymm hvc (le_of_not_gt h3)
    refine ⟨⟨rfl, by linarith, rfl⟩, ?_, ?_⟩
    · simp [plCellsMass]
    · intro d hd; simp only [List.mem_singleton] at hd; rw [hd]; exact hcw

/-- Total value assigned by `concentrateCell c u v δ` to any pairwise-disjoint list `ps` of valid
intervals all interior-disjoint from `[u, v]` is at most `c.w * δ`. -/
theorem concentrateCell_allocVal_le {c : PLCell} {u v δ : ℚ}
    (hc0 : 0 ≤ c.l) (hcu : c.l ≤ u) (huv : u < v) (hvc : v ≤ c.r) (hc1 : c.r ≤ 1)
    (hcw : 0 ≤ c.w) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ps : List CakeInterval} (hps : ∀ I ∈ ps, I.Valid)
    (hpw : ps.Pairwise CakeInterval.Disjoint)
    (hdisj : ∀ I ∈ ps, CakeInterval.Disjoint (u, v) I) :
    (ps.map (fun I => plCdfAux I.2 (concentrateCell c u v δ) -
        plCdfAux I.1 (concentrateCell c u v δ))).sum ≤ c.w * δ := by
  have href := concentrateCell_refines hcu huv hvc hcw hδ0 hδ1
  let f (x : ℚ) : ℚ := plCdfAux x (concentrateCell c u v δ)
  have hf_mono : ∀ x y, x ≤ y → f x ≤ f y := fun _ _ hxy =>
    plCdfAux_mono href.part href.nonneg hxy
  let psL := ps.filter (fun I => decide (I.2 ≤ u))
  let psR := ps.filter (fun I => !decide (I.2 ≤ u))
  have hsum_part : (ps.map (fun I => f I.2 - f I.1)).sum =
      (psL.map (fun I => f I.2 - f I.1)).sum + (psR.map (fun I => f I.2 - f I.1)).sum := by
    dsimp only [psL, psR]
    clear hpw hdisj hps
    induction ps with
    | nil => simp
    | cons I rest ih =>
      by_cases hI : I.2 ≤ u
      · simp only [List.filter_cons, hI, decide_true, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true, List.map_cons, List.sum_cons]
        linarith [ih]
      · simp only [List.filter_cons, hI, decide_false, Bool.not_false, ↓reduceIte,
          Bool.false_eq_true, List.map_cons, List.sum_cons]
        linarith [ih]
  have hL : (psL.map (fun I => f I.2 - f I.1)).sum ≤ f u - f 0 := by
    apply monotone_disjoint_sum_le f hf_mono psL.length psL 0 u (le_refl _) (by linarith)
    · intro I hI
      have h1 := List.mem_filter.mp hI
      have hv := hps I h1.1
      exact ⟨hv, hv.1, of_decide_eq_true h1.2⟩
    · exact List.Pairwise.filter _ hpw
  have hR : (psR.map (fun I => f I.2 - f I.1)).sum ≤ f 1 - f v := by
    apply monotone_disjoint_sum_le f hf_mono psR.length psR v 1 (le_refl _) (by linarith)
    · intro I hI
      have h1 := List.mem_filter.mp hI
      have hv := hps I h1.1
      have hnot : ¬ I.2 ≤ u := by simpa using h1.2
      have hge : v ≤ I.1 := by
        rcases hdisj I h1.1 with hle | hle
        · exact hle
        · exact absurd hle hnot
      exact ⟨hv, hge, hv.2.2⟩
    · exact List.Pairwise.filter _ hpw
  have hf0 : f 0 = 0 := plCdfAux_eq_zero_of_le href.part hc0
  have hf1 : f 1 = c.w := by dsimp only [f]; rw [plCdfAux_eq_mass_of_ge href.part hc1, href.mass]
  have hfv_sub_fu : c.w * (1 - δ) ≤ f v - f u := by
    dsimp only [f]; unfold concentrateCell
    split_ifs with h1 h2 h3
    · have huval : plCdfAux u [⟨c.l, u, c.w * (δ / 2)⟩, ⟨u, v, c.w * (1 - δ)⟩, ⟨v, c.r, c.w * (δ / 2)⟩] =
          c.w * (δ / 2) := by
        simp [plCdfAux, not_le.mpr h1, div_self (show u - c.l ≠ 0 by linarith)]
      have hvval : plCdfAux v [⟨c.l, u, c.w * (δ / 2)⟩, ⟨u, v, c.w * (1 - δ)⟩, ⟨v, c.r, c.w * (δ / 2)⟩] =
          c.w * (δ / 2) + c.w * (1 - δ) := by
        simp [plCdfAux, not_le.mpr (lt_trans h1 huv), not_le.mpr huv, div_self (show v - u ≠ 0 by linarith)]
      linarith
    · have hvr : v = c.r := le_antisymm hvc (le_of_not_gt h2)
      have huval : plCdfAux u [⟨c.l, u, c.w * δ⟩, ⟨u, c.r, c.w * (1 - δ)⟩] = c.w * δ := by
        simp [plCdfAux, not_le.mpr h1, div_self (show u - c.l ≠ 0 by linarith)]
      have hvval : plCdfAux v [⟨c.l, u, c.w * δ⟩, ⟨u, c.r, c.w * (1 - δ)⟩] = c.w := by
        rw [hvr]
        simp [plCdfAux, not_le.mpr (by linarith : c.l < c.r), not_le.mpr (by linarith : u < c.r),
          div_self (show c.r - u ≠ 0 by linarith)]; ring
      linarith
    · have hlu : c.l = u := le_antisymm hcu (le_of_not_gt h1)
      have huval : plCdfAux u [⟨c.l, v, c.w * (1 - δ)⟩, ⟨v, c.r, c.w * δ⟩] = 0 := by
        simp [plCdfAux, hlu]
      have hvval : plCdfAux v [⟨c.l, v, c.w * (1 - δ)⟩, ⟨v, c.r, c.w * δ⟩] = c.w * (1 - δ) := by
        simp [plCdfAux, not_le.mpr (by linarith : c.l < v), div_self (show v - c.l ≠ 0 by linarith)]
      linarith
    · have hlu : c.l = u := le_antisymm hcu (le_of_not_gt h1)
      have hvr : v = c.r := le_antisymm hvc (le_of_not_gt h3)
      have huval : plCdfAux u [c] = 0 := by simp [plCdfAux, hlu]
      have hvval : plCdfAux v [c] = c.w := by
        rw [hvr]
        simp [plCdfAux, not_le.mpr (by linarith : c.l < c.r), div_self (show c.r - c.l ≠ 0 by linarith)]
      nlinarith
  linarith

/-- Split a cell list at a single point `x` in the Edmonds–Pruhs adversary: if `x` falls strictly
inside a cell `c`, place all of `c.w` on the longer of `[c.l, x]` and `[x, c.r]` and `0` on the
shorter half. -/
def epInsertPoint (x : ℚ) : List PLCell → List PLCell
  | [] => []
  | c :: cs =>
    if c.l < x ∧ x < c.r then
      if x - c.l ≤ c.r - x then
        ⟨c.l, x, 0⟩ :: ⟨x, c.r, c.w⟩ :: cs
      else
        ⟨c.l, x, c.w⟩ :: ⟨x, c.r, 0⟩ :: cs
    else
      c :: epInsertPoint x cs

/-- `epInsertPoint` preserves `PLCellsPartition`. -/
theorem epInsertPoint_part {a b : ℚ} (x : ℚ) {cs : List PLCell} (hp : PLCellsPartition a b cs) :
    PLCellsPartition a b (epInsertPoint x cs) := by
  induction cs generalizing a with
  | nil => exact hp
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    unfold epInsertPoint
    split_ifs with h1 h2
    · exact ⟨hcl, h1.1, rfl, h1.2, hrest⟩
    · exact ⟨hcl, h1.1, rfl, h1.2, hrest⟩
    · exact ⟨hcl, hlt, ih hrest⟩

/-- `epInsertPoint` preserves total mass. -/
theorem epInsertPoint_mass (x : ℚ) (cs : List PLCell) :
    plCellsMass (epInsertPoint x cs) = plCellsMass cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold epInsertPoint
    split_ifs
    · simp [plCellsMass]
    · simp [plCellsMass]
    · simp only [plCellsMass, List.map_cons, List.sum_cons] at ih ⊢; linarith

/-- `epInsertPoint` preserves non-negativity of cell weights. -/
theorem epInsertPoint_nonneg (x : ℚ) {cs : List PLCell} (hw : ∀ c ∈ cs, 0 ≤ c.w) :
    ∀ c ∈ epInsertPoint x cs, 0 ≤ c.w := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons c rest ih =>
    have hcw := hw c List.mem_cons_self
    have hrestw := fun d hd => hw d (List.mem_cons_of_mem c hd)
    unfold epInsertPoint
    split_ifs with h1 h2
    · intro d hd; simp only [List.mem_cons] at hd
      exact hd.elim (fun h => h ▸ le_refl 0) (fun h => h.elim (fun h' => h' ▸ hcw) (hrestw d))
    · intro d hd; simp only [List.mem_cons] at hd
      exact hd.elim (fun h => h ▸ hcw) (fun h => h.elim (fun h' => h' ▸ le_refl 0) (hrestw d))
    · intro d hd; exact (List.mem_cons.mp hd).elim (fun h => h ▸ hcw) (ih hrestw d)

/-- `epInsertPoint` puts `x` outside all open cell interiors of the updated partition. -/
theorem epInsertPoint_outside_self {a b : ℚ} (x : ℚ) {cs : List PLCell}
    (hp : PLCellsPartition a b cs) :
    isOutsideCellInteriors (epInsertPoint x cs) x := by
  induction cs generalizing a with
  | nil => intro c hc; cases hc
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    unfold epInsertPoint
    split_ifs with h1 h2
    · intro d hd; simp only [List.mem_cons] at hd
      exact hd.elim (fun h => h ▸ Or.inr (le_refl x)) (fun h => h.elim (fun h' => h' ▸ Or.inl (le_refl x))
        (fun hr => Or.inl (by linarith [h1.2, (plCellsPartition_mem_bounds hrest hr).1])))
    · intro d hd; simp only [List.mem_cons] at hd
      exact hd.elim (fun h => h ▸ Or.inr (le_refl x)) (fun h => h.elim (fun h' => h' ▸ Or.inl (le_refl x))
        (fun hr => Or.inl (by linarith [h1.2, (plCellsPartition_mem_bounds hrest hr).1])))
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hr
      · by_cases hxl : x ≤ d.l
        · exact Or.inl hxl
        · exact Or.inr (by linarith [not_and.mp h1 (lt_of_not_ge hxl)])
      · exact ih hrest d hr

/-- `epInsertPoint` preserves `isOutsideCellInteriors` for every point `y` already outside all open
cell interiors of `cs`. -/
theorem epInsertPoint_outside_old (x y : ℚ) {cs : List PLCell}
    (hy : isOutsideCellInteriors cs y) :
    isOutsideCellInteriors (epInsertPoint x cs) y := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons c rest ih =>
    have hyc := hy c List.mem_cons_self
    have hyrest := fun d hd => hy d (List.mem_cons_of_mem c hd)
    unfold epInsertPoint
    split_ifs with h1 h2
    · intro d hd; simp only [List.mem_cons] at hd
      exact hd.elim (fun h => h ▸ hyc.elim Or.inl (fun hge => Or.inr (le_trans (le_of_lt h1.2) hge)))
        (fun h => h.elim (fun h' => h' ▸ hyc.elim (fun hle => Or.inl (le_trans hle (le_of_lt h1.1))) Or.inr)
          (hyrest d))
    · intro d hd; simp only [List.mem_cons] at hd
      exact hd.elim (fun h => h ▸ hyc.elim Or.inl (fun hge => Or.inr (le_trans (le_of_lt h1.2) hge)))
        (fun h => h.elim (fun h' => h' ▸ hyc.elim (fun hle => Or.inl (le_trans hle (le_of_lt h1.1))) Or.inr)
          (hyrest d))
    · intro d hd; exact (List.mem_cons.mp hd).elim (fun h => h ▸ hyc) (ih hyrest d)

/-- `epInsertPoint` preserves `plCdfAux y` for every point `y` already outside all open cell
interiors of `cs`. -/
theorem epInsertPoint_cdf_old {a b : ℚ} (x y : ℚ) {cs : List PLCell}
    (hp : PLCellsPartition a b cs) (hy : isOutsideCellInteriors cs y) :
    plCdfAux y (epInsertPoint x cs) = plCdfAux y cs := by
  induction cs generalizing a with
  | nil => rfl
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    have hyc := hy c List.mem_cons_self
    have hyrest := fun d hd => hy d (List.mem_cons_of_mem c hd)
    unfold epInsertPoint
    split_ifs with h1 h2
    · rcases hyc with hle | hge
      · simp [plCdfAux, hle]
      · by_cases heq : y = c.r
        · subst heq
          have h1' : ¬ c.r ≤ c.l := by linarith
          have h2' : ¬ c.r ≤ x := by linarith [h1.2]
          have hne1 : c.r - x ≠ 0 := by linarith [h1.2]
          have hne2 : c.r - c.l ≠ 0 := by linarith
          simp [plCdfAux, h1', h2', div_self hne1, div_self hne2]
        · have hgt : ¬ y ≤ c.r := fun hle => heq (le_antisymm hle hge)
          have h1' : ¬ y ≤ c.l := by linarith
          have h2' : ¬ y ≤ x := by linarith [h1.2]
          simp [plCdfAux, h1', h2', hgt]
    · rcases hyc with hle | hge
      · simp [plCdfAux, hle]
      · by_cases heq : y = c.r
        · subst heq
          have h1' : ¬ c.r ≤ c.l := by linarith
          have h2' : ¬ c.r ≤ x := by linarith [h1.2]
          have hne2 : c.r - c.l ≠ 0 := by linarith
          simp [plCdfAux, h1', h2', div_self hne2]
        · have hgt : ¬ y ≤ c.r := fun hle => heq (le_antisymm hle hge)
          have h1' : ¬ y ≤ c.l := by linarith
          have h2' : ¬ y ≤ x := by linarith [h1.2]
          simp [plCdfAux, h1', h2', hgt]
    · unfold plCdfAux
      split_ifs with h3 h4
      · rfl
      · rfl
      · congr 1; exact ih hrest hyrest

/-- `epInsertPoint` halves the minimum width of positive-mass cells by at most `1/2` (under `0 ≤ L`). -/
theorem epInsertPoint_minWidth_nonneg (x L : ℚ) (hL0 : 0 ≤ L) {cs : List PLCell}
    (hL : ∀ c ∈ cs, 0 < c.w → L ≤ c.r - c.l) :
    ∀ c ∈ epInsertPoint x cs, 0 < c.w → L / 2 ≤ c.r - c.l := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons c rest ih =>
    have hcL := hL c List.mem_cons_self
    have hrestL := fun d hd => hL d (List.mem_cons_of_mem c hd)
    unfold epInsertPoint
    split_ifs with h1 h2
    · intro d hd hdw; simp only [List.mem_cons] at hd
      rcases hd with rfl | rfl | hr
      · linarith
      · linarith [hcL hdw]
      · linarith [hrestL d hr hdw]
    · intro d hd hdw; simp only [List.mem_cons] at hd
      rcases hd with rfl | rfl | hr
      · linarith [hcL hdw]
      · linarith
      · linarith [hrestL d hr hdw]
    · intro d hd hdw; rcases List.mem_cons.mp hd with rfl | hr
      · linarith [hcL hdw]
      · exact ih hrestL d hr hdw

/-- Midpoint-cut helper for the Edmonds–Pruhs adversary: given a remaining target `t` (`0 ≤ t`),
find the cell where cumulative mass hits `t` and, if `0 < t < c.w`, split `c` at its midpoint
`m = (c.l + c.r) / 2` with weights `t` and `c.w - t`, returning `(y, updated_cells)`. -/
def epSplitTarget (t : ℚ) : List PLCell → ℚ × List PLCell
  | [] => (1, [])
  | c :: cs =>
    if t ≤ 0 then (c.l, c :: cs)
    else if t < c.w then
      let m := (c.l + c.r) / 2
      (m, ⟨c.l, m, t⟩ :: ⟨m, c.r, c.w - t⟩ :: cs)
    else if t = c.w then
      (c.r, c :: cs)
    else
      let res := epSplitTarget (t - c.w) cs
      (res.1, c :: res.2)

/-- Properties of `epSplitTarget`: preserves partition, mass, non-negativity, old endpoints/cdfs,
halves positive-cell width by at most `1/2`, and returns `y ∈ [a, b]` outside all open interiors
with `plCdfAux y cs' = t`. -/
theorem epSplitTarget_spec {a b t L : ℚ} {cs : List PLCell}
    (hp : PLCellsPartition a b cs) (hw : ∀ c ∈ cs, 0 ≤ c.w)
    (hL0 : 0 ≤ L) (hL : ∀ c ∈ cs, 0 < c.w → L ≤ c.r - c.l)
    (hne : cs ≠ []) (ht0 : 0 ≤ t) (ht1 : t ≤ plCellsMass cs) :
    let res := epSplitTarget t cs
    PLCellsPartition a b res.2 ∧
    plCellsMass res.2 = plCellsMass cs ∧
    (∀ c ∈ res.2, 0 ≤ c.w) ∧
    (∀ c ∈ res.2, 0 < c.w → L / 2 ≤ c.r - c.l) ∧
    a ≤ res.1 ∧ res.1 ≤ b ∧
    isOutsideCellInteriors res.2 res.1 ∧
    plCdfAux res.1 res.2 = t ∧
    (∀ y, isOutsideCellInteriors cs y →
      isOutsideCellInteriors res.2 y ∧ plCdfAux y res.2 = plCdfAux y cs) := by
  induction cs generalizing a t with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    rcases hp with ⟨hcl, hlt, hrest⟩
    have hcw : 0 ≤ c.w := hw c List.mem_cons_self
    have hrestw : ∀ d ∈ rest, 0 ≤ d.w := fun d hd => hw d (List.mem_cons_of_mem c hd)
    have hrestL : ∀ d ∈ rest, 0 < d.w → L ≤ d.r - d.l :=
      fun d hd => hL d (List.mem_cons_of_mem c hd)
    have hrb : c.r ≤ b := plCellsPartition_le hrest
    dsimp only [epSplitTarget]
    by_cases h0 : t ≤ 0
    · have hteq : t = 0 := le_antisymm h0 ht0
      simp only [h0, ↓reduceIte]
      have hpc : PLCellsPartition a b (c :: rest) := ⟨hcl, hlt, hrest⟩
      refine ⟨hpc, trivial, hw,
        fun d hd hdw => by have := hL d hd hdw; linarith,
        le_of_eq hcl.symm, by linarith, ?_, ?_, fun y hy => ⟨hy, trivial⟩⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hr
        · exact Or.inl (le_refl _)
        · exact Or.inl (by linarith [(plCellsPartition_mem_bounds hrest hr).1])
      · rw [hteq, plCdfAux_eq_zero_of_le hpc (le_of_eq hcl)]
    · simp only [h0, ↓reduceIte]
      have ht_pos : 0 < t := lt_of_not_ge h0
      by_cases hltw : t < c.w
      · simp only [hltw, ↓reduceIte]
        set m := (c.l + c.r) / 2
        have hlm : c.l < m := by dsimp only [m]; linarith
        have hmr : m < c.r := by dsimp only [m]; linarith
        have hcw_pos : 0 < c.w := lt_trans ht_pos hltw
        have hcL : L ≤ c.r - c.l := hL c List.mem_cons_self hcw_pos
        refine ⟨⟨hcl, hlm, rfl, hmr, hrest⟩, by simp only [plCellsMass, List.map_cons, List.sum_cons]; ring,
          ?_, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
        · intro d hd; simp only [List.mem_cons] at hd
          exact hd.elim (fun h => h ▸ le_of_lt ht_pos) (fun h => h.elim (fun h' => h' ▸ by linarith) (hrestw d))
        · intro d hd hdw; simp only [List.mem_cons] at hd
          exact hd.elim (fun h => h ▸ by dsimp only [m]; linarith)
            (fun h => h.elim (fun h' => h' ▸ by dsimp only [m]; linarith)
              (fun hr => by have := hrestL d hr hdw; linarith))
        · intro d hd; simp only [List.mem_cons] at hd
          exact hd.elim (fun h => h ▸ Or.inr (le_refl m)) (fun h => h.elim (fun h' => h' ▸ Or.inl (le_refl m))
            (fun hr => Or.inl (by linarith [(plCellsPartition_mem_bounds hrest hr).1])))
        · simp [plCdfAux, not_le.mpr hlm, div_self (show m - c.l ≠ 0 by linarith)]
        · intro y hy
          have hyc := hy c List.mem_cons_self
          have hyrest := fun d hd => hy d (List.mem_cons_of_mem c hd)
          constructor
          · intro d hd; simp only [List.mem_cons] at hd
            exact hd.elim (fun h => h ▸ hyc.elim Or.inl (fun hge => Or.inr (by linarith)))
              (fun h => h.elim (fun h' => h' ▸ hyc.elim (fun hle => Or.inl (by linarith)) Or.inr)
                (hyrest d))
          · rcases hyc with hle | hge
            · simp [plCdfAux, hle]
            · by_cases heq : y = c.r
              · subst heq
                simp [plCdfAux, not_le.mpr hlt, not_le.mpr hmr,
                  div_self (show c.r - m ≠ 0 by linarith), div_self (show c.r - c.l ≠ 0 by linarith)]
              · have hgt : ¬ y ≤ c.r := fun hle => heq (le_antisymm hle hge)
                simp [plCdfAux, (show ¬ y ≤ c.l by linarith), (show ¬ y ≤ m by linarith), hgt]; ring
      · simp only [hltw, ↓reduceIte]
        by_cases heqw : t = c.w
        · simp only [heqw, ↓reduceIte]
          refine ⟨⟨hcl, hlt, hrest⟩, trivial, hw,
            fun d hd hdw => by have := hL d hd hdw; linarith,
            by linarith, hrb, ?_, ?_, fun y hy => ⟨hy, trivial⟩⟩
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hr
            · exact Or.inr (le_refl _)
            · exact Or.inl (plCellsPartition_mem_bounds hrest hr).1
          · have hnot1 : ¬ c.r ≤ c.l := not_le.mpr hlt
            have hne : c.r - c.l ≠ 0 := by linarith
            simp [plCdfAux, hnot1, div_self hne]
        · simp only [heqw, ↓reduceIte]
          have hgtw : c.w < t := lt_of_le_of_ne (le_of_not_gt hltw) (Ne.symm heqw)
          have hrest_ne : rest ≠ [] := by
            intro hr; subst hr; simp [plCellsMass] at ht1; linarith
          have ht1' : t - c.w ≤ plCellsMass rest := by
            simp only [plCellsMass, List.map_cons, List.sum_cons] at ht1 ⊢; linarith
          have hrec := ih hrest hrestw hrestL hrest_ne (by linarith) ht1'
          rcases hrec with ⟨hp', hm', hw', hL', hy1, hy2, hout', hcdf', hold'⟩
          refine ⟨⟨hcl, hlt, hp'⟩, ?_, ?_, ?_, by linarith, hy2, ?_, ?_, ?_⟩
          · simp only [plCellsMass, List.map_cons, List.sum_cons] at hm' ⊢; linarith
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hr
            · exact hcw
            · exact hw' d hr
          · intro d hd hdw
            rcases List.mem_cons.mp hd with rfl | hr
            · have := hL d List.mem_cons_self hdw; linarith
            · exact hL' d hr hdw
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hr
            · exact Or.inr hy1
            · exact hout' d hr
          · have hy_gt_cr : c.r < (epSplitTarget (t - c.w) rest).1 := by
              by_contra hle
              push Not at hle
              have hzero := plCdfAux_eq_zero_of_le hp' hle
              rw [hcdf'] at hzero
              linarith
            have h1' : ¬ (epSplitTarget (t - c.w) rest).1 ≤ c.l := by linarith
            have h2' : ¬ (epSplitTarget (t - c.w) rest).1 ≤ c.r := not_le.mpr hy_gt_cr
            simp only [plCdfAux, h1', h2', ↓reduceIte, hcdf']
            ring
          · intro y hy
            have hyc := hy c List.mem_cons_self
            have ⟨houty, hcdfy⟩ := hold' y (fun d hd => hy d (List.mem_cons_of_mem c hd))
            constructor
            · intro d hd
              rcases List.mem_cons.mp hd with rfl | hr
              · exact hyc
              · exact houty d hr
            · unfold plCdfAux
              split_ifs with h3 h4
              · rfl
              · rfl
              · rw [hcdfy]

/-- State maintained by the Edmonds–Pruhs adversary for a single agent `i`. -/
structure EPAgentState where
  -- Current partition of `[0, 1]` into piecewise-linear cells.
  cells : List PLCell
  -- Number of Robertson–Webb queries answered for this agent so far.
  qCount : Nat
  -- Recorded `(x, α, y)` cut replies for exact transcript replay.
  cutLog : List (ℚ × ℚ × ℚ)
  -- Partition invariant.
  part : PLCellsPartition 0 1 cells
  -- Non-negativity of cell weights.
  nonneg : ∀ c ∈ cells, 0 ≤ c.w
  -- Unit total mass.
  mass : plCellsMass cells = 1
  -- Minimum width invariant: every positive-mass cell has width `≥ (1 / 4) ^ qCount`.
  minWidth : ∀ c ∈ cells, 0 < c.w → ((1 : ℚ) / 4) ^ qCount ≤ c.r - c.l
  -- Every logged cut query has endpoints outside all open cell interiors and matches `plCdfAux`.
  cutLog_valid : ∀ t ∈ cutLog,
    isOutsideCellInteriors cells t.1 ∧
    isOutsideCellInteriors cells t.2.2 ∧
    (0 ≤ t.1 → t.1 ≤ 1 → 0 ≤ t.2.1 → plCdfAux t.1 cells + t.2.1 ≤ 1 →
      t.1 ≤ t.2.2 ∧ t.2.2 ≤ 1 ∧ plCdfAux t.2.2 cells = plCdfAux t.1 cells + t.2.1)

/-- Initial Edmonds–Pruhs adversary state for one agent: single cell `[0, 1]` of mass `1`. -/
def epInitAgentState : EPAgentState where
  cells := [⟨0, 1, 1⟩]
  qCount := 0
  cutLog := []
  part := ⟨rfl, by norm_num, rfl⟩
  nonneg c hc := by simp only [List.mem_singleton] at hc; rw [hc]; norm_num
  mass := by simp [plCellsMass]
  minWidth c hc _ := by simp only [List.mem_singleton] at hc; rw [hc]; norm_num
  cutLog_valid _ h := nomatch h

/-- `epStepEval`: Edmonds–Pruhs adversary transition for an `eval(x, y)` query on one agent. -/
def epStepEval (st : EPAgentState) (x y : ℚ) : ℚ × EPAgentState :=
  let cs1 := epInsertPoint x st.cells
  let cs2 := epInsertPoint y cs1
  let ans := if x ≤ y then plCdfAux y cs2 - plCdfAux x cs2 else 0
  have hL0 : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ st.qCount := by positivity
  have hp1 : PLCellsPartition 0 1 cs1 := epInsertPoint_part x st.part
  have hw1 : ∀ c ∈ cs1, 0 ≤ c.w := epInsertPoint_nonneg x st.nonneg
  have hmin1 : ∀ c ∈ cs1, 0 < c.w → ((1 : ℚ) / 4) ^ st.qCount / 2 ≤ c.r - c.l :=
    epInsertPoint_minWidth_nonneg x _ hL0 st.minWidth
  (ans, {
    cells := cs2, qCount := st.qCount + 1, cutLog := st.cutLog
    part := epInsertPoint_part y hp1, nonneg := epInsertPoint_nonneg y hw1
    mass := by rw [epInsertPoint_mass, epInsertPoint_mass, st.mass]
    minWidth := fun c hc hcw => by
      have h := epInsertPoint_minWidth_nonneg y _ (by linarith) hmin1 c hc hcw
      have heq : ((1 : ℚ) / 4) ^ (st.qCount + 1) = (((1 : ℚ) / 4) ^ st.qCount / 2) / 2 := by rw [pow_succ]; ring
      linarith
    cutLog_valid := fun t ht => by
      obtain ⟨ho1, ho2, hsp⟩ := st.cutLog_valid t ht
      have ho1' := epInsertPoint_outside_old x t.1 ho1
      have ho2' := epInsertPoint_outside_old x t.2.2 ho2
      refine ⟨epInsertPoint_outside_old y t.1 ho1', epInsertPoint_outside_old y t.2.2 ho2', ?_⟩
      rw [epInsertPoint_cdf_old y t.1 hp1 ho1', epInsertPoint_cdf_old x t.1 st.part ho1,
        epInsertPoint_cdf_old y t.2.2 hp1 ho2', epInsertPoint_cdf_old x t.2.2 st.part ho2]
      exact hsp })

/-- Edmonds–Pruhs adversary transition for a `cut(x, α)` query on one agent. -/
def epStepCut (st : EPAgentState) (x α : ℚ) : ℚ × EPAgentState :=
  match lookupCutOverride st.cutLog x α with
  | some y =>
    (y, { st with
      qCount := st.qCount + 1
      minWidth := fun c hc hcw => by
        have h := st.minWidth c hc hcw
        have hpos : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ st.qCount := by positivity
        rw [pow_succ]; linarith })
  | none =>
    let cs1 := epInsertPoint x st.cells
    have hL0 : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ st.qCount := by positivity
    have hp1 : PLCellsPartition 0 1 cs1 := epInsertPoint_part x st.part
    have hw1 : ∀ c ∈ cs1, 0 ≤ c.w := epInsertPoint_nonneg x st.nonneg
    have hm1 : plCellsMass cs1 = 1 := by rw [epInsertPoint_mass, st.mass]
    have hmin1 : ∀ c ∈ cs1, 0 < c.w → ((1 : ℚ) / 4) ^ st.qCount / 2 ≤ c.r - c.l :=
      epInsertPoint_minWidth_nonneg x _ hL0 st.minWidth
    have hne1 : cs1 ≠ [] := by intro h; rw [h] at hm1; simp [plCellsMass] at hm1
    if hrange : 0 ≤ x ∧ x ≤ 1 ∧ 0 < α ∧ plCdfAux x cs1 + α ≤ 1 then
      let target := plCdfAux x cs1 + α
      have hx0 : 0 ≤ plCdfAux x cs1 := by
        have := plCdfAux_mono hp1 hw1 hrange.1
        rwa [plCdfAux_eq_zero_of_le hp1 (le_refl 0)] at this
      let res := epSplitTarget target cs1
      have hspec := epSplitTarget_spec hp1 hw1 (by linarith) hmin1 hne1
        (by dsimp only [target]; linarith [hrange.2.2.1]) (by rw [hm1]; exact hrange.2.2.2)
      have hox := epInsertPoint_outside_self x st.part
      have hox2 := hspec.2.2.2.2.2.2.2.2 x hox
      have hxy : x ≤ res.1 := by
        by_contra hlt; push Not at hlt
        have hmono := plCdfAux_mono hspec.1 hspec.2.2.1 (le_of_lt hlt)
        rw [hspec.2.2.2.2.2.2.2.1, hox2.2] at hmono; linarith [hrange.2.2.1]
      (res.1, {
        cells := res.2, qCount := st.qCount + 1, cutLog := (x, α, res.1) :: st.cutLog
        part := hspec.1, nonneg := hspec.2.2.1, mass := by rw [hspec.2.1, hm1]
        minWidth := fun c hc hcw => by
          have h := hspec.2.2.2.1 c hc hcw
          have heq : ((1 : ℚ) / 4) ^ (st.qCount + 1) = (((1 : ℚ) / 4) ^ st.qCount / 2) / 2 := by
            rw [pow_succ]; ring
          linarith
        cutLog_valid := fun t ht => by
          rcases List.mem_cons.mp ht with rfl | hmem
          · refine ⟨hox2.1, hspec.2.2.2.2.2.2.1, fun _ _ _ _ => ⟨hxy, hspec.2.2.2.2.2.1, ?_⟩⟩
            rw [hspec.2.2.2.2.2.2.2.1, hox2.2]
          · obtain ⟨ho1, ho2, hsp⟩ := st.cutLog_valid t hmem
            have h1 := hspec.2.2.2.2.2.2.2.2 t.1 (epInsertPoint_outside_old x t.1 ho1)
            have h2 := hspec.2.2.2.2.2.2.2.2 t.2.2 (epInsertPoint_outside_old x t.2.2 ho2)
            refine ⟨h1.1, h2.1, ?_⟩
            rw [h1.2, h2.2, epInsertPoint_cdf_old x t.1 st.part ho1,
              epInsertPoint_cdf_old x t.2.2 st.part ho2]
            exact hsp })
    else
      have hox := epInsertPoint_outside_self x st.part
      (x, {
        cells := cs1, qCount := st.qCount + 1, cutLog := (x, α, x) :: st.cutLog
        part := hp1, nonneg := hw1, mass := hm1
        minWidth := fun c hc hcw => by
          have h := hmin1 c hc hcw; rw [pow_succ]; linarith
        cutLog_valid := fun t ht => by
          rcases List.mem_cons.mp ht with rfl | hmem
          · refine ⟨hox, hox, fun hx0 hx1 hα0 hsum => ?_⟩
            have hαeq : α = 0 := by
              by_contra hne; exact hrange ⟨hx0, hx1, lt_of_le_of_ne hα0 (Ne.symm hne), hsum⟩
            subst hαeq; exact ⟨le_refl x, hx1, by ring⟩
          · obtain ⟨ho1, ho2, hsp⟩ := st.cutLog_valid t hmem
            refine ⟨epInsertPoint_outside_old x t.1 ho1, epInsertPoint_outside_old x t.2.2 ho2, ?_⟩
            rw [epInsertPoint_cdf_old x t.1 st.part ho1, epInsertPoint_cdf_old x t.2.2 st.part ho2]
            exact hsp })

/-- Consistency of a `CakeVal` `v` with an `EPAgentState` `st`: `v.cdf` agrees with `st.cells` on
every grid point outside open interiors and `v.cutFn` agrees with every entry in `st.cutLog`. -/
def EPAgentState.Consistent (st : EPAgentState) (v : CakeVal) : Prop :=
  (∀ x, isOutsideCellInteriors st.cells x → v.cdf x = plCdfAux x st.cells) ∧
  (∀ x α y, lookupCutOverride st.cutLog x α = some y → v.cutFn x α = y)

/-- Realize any `EPAgentState` as a concrete `CakeVal` consistent with it. -/
def EPAgentState.toCakeVal (st : EPAgentState) : CakeVal :=
  (plCellsToCakeVal st.cells st.part st.nonneg st.mass).withCutOverrides st.cutLog
    (fun t ht => (st.cutLog_valid t ht).2.2)

/-- `st.toCakeVal` is consistent with `st`. -/
theorem EPAgentState.toCakeVal_consistent (st : EPAgentState) :
    st.Consistent st.toCakeVal := by
  refine ⟨fun x _ => rfl, fun x α y h => ?_⟩
  simp [EPAgentState.toCakeVal, CakeVal.withCutOverrides, h]

/-- Consistency is preserved backwards across `epStepEval`, and `v` produces the exact same
`eval` answer as `epStepEval`. -/
theorem epStepEval_consistent (st : EPAgentState) (x y : ℚ) {v : CakeVal}
    (hc : (epStepEval st x y).2.Consistent v) :
    st.Consistent v ∧ v.pieceVal x y = (epStepEval st x y).1 := by
  dsimp only [epStepEval] at hc ⊢
  set cs1 := epInsertPoint x st.cells
  set cs2 := epInsertPoint y cs1
  have hp1 : PLCellsPartition 0 1 cs1 := epInsertPoint_part x st.part
  have hox : isOutsideCellInteriors cs2 x :=
    epInsertPoint_outside_old y x (epInsertPoint_outside_self x st.part)
  have hoy : isOutsideCellInteriors cs2 y := epInsertPoint_outside_self y hp1
  constructor
  · refine ⟨fun z hz => ?_, hc.2⟩
    have hz1 := epInsertPoint_outside_old x z hz
    have hz2 := epInsertPoint_outside_old y z hz1
    rw [hc.1 z hz2, epInsertPoint_cdf_old y z hp1 hz1, epInsertPoint_cdf_old x z st.part hz]
  · simp only [CakeVal.pieceVal]
    split_ifs with hxy
    · rw [hc.1 y hoy, hc.1 x hox]
    · rfl

/-- Consistency is preserved backwards across `epStepCut`, and `v` produces the exact same `cut`
answer as `epStepCut`. -/
theorem epStepCut_consistent (st : EPAgentState) (x α : ℚ) {v : CakeVal}
    (hc : (epStepCut st x α).2.Consistent v) :
    st.Consistent v ∧ v.cutFn x α = (epStepCut st x α).1 := by
  unfold epStepCut at hc ⊢
  cases hlook : lookupCutOverride st.cutLog x α with
  | some y =>
    simp only [hlook] at hc ⊢
    exact ⟨hc, hc.2 x α y hlook⟩
  | none =>
    simp only [hlook] at hc ⊢
    set cs1 := epInsertPoint x st.cells
    have hp1 : PLCellsPartition 0 1 cs1 := epInsertPoint_part x st.part
    have hw1 : ∀ c ∈ cs1, 0 ≤ c.w := epInsertPoint_nonneg x st.nonneg
    have hm1 : plCellsMass cs1 = 1 := by rw [epInsertPoint_mass, st.mass]
    have hL0 : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ st.qCount := by positivity
    have hmin1 : ∀ c ∈ cs1, 0 < c.w → ((1 : ℚ) / 4) ^ st.qCount / 2 ≤ c.r - c.l :=
      epInsertPoint_minWidth_nonneg x _ hL0 st.minWidth
    have hne1 : cs1 ≠ [] := by intro h; rw [h] at hm1; simp [plCellsMass] at hm1
    split_ifs at hc ⊢ with hrange
    · have hx0 : 0 ≤ plCdfAux x cs1 := by
        have := plCdfAux_mono hp1 hw1 hrange.1
        rwa [plCdfAux_eq_zero_of_le hp1 (le_refl 0)] at this
      have hspec := epSplitTarget_spec (t := plCdfAux x cs1 + α) hp1 hw1 (by linarith) hmin1 hne1
        (by linarith [hrange.2.2.1]) (by rw [hm1]; exact hrange.2.2.2)
      constructor
      · refine ⟨fun z hz => ?_, fun x' α' y' h' => ?_⟩
        · have hz1 := epInsertPoint_outside_old x z hz
          have hz2 := hspec.2.2.2.2.2.2.2.2 z hz1
          rw [hc.1 z hz2.1, hz2.2, epInsertPoint_cdf_old x z st.part hz]
        · apply hc.2 x' α' y'
          simp only [lookupCutOverride]
          split_ifs with heq
          · rcases heq with ⟨rfl, rfl⟩
            rw [hlook] at h'; cases h'
          · exact h'
      · apply hc.2
        simp [lookupCutOverride]
    · constructor
      · refine ⟨fun z hz => ?_, fun x' α' y' h' => ?_⟩
        · have hz1 := epInsertPoint_outside_old x z hz
          rw [hc.1 z hz1, epInsertPoint_cdf_old x z st.part hz]
        · apply hc.2 x' α' y'
          simp only [lookupCutOverride]
          split_ifs with heq
          · rcases heq with ⟨rfl, rfl⟩
            rw [hlook] at h'; cases h'
          · exact h'
      · apply hc.2
        simp [lookupCutOverride]

/-- Multi-agent Edmonds–Pruhs adversary execution of a protocol `p`, returning the final output
and final per-agent adversary states. -/
def epRunProtocol {n : Nat} {Out : Type} :
    RWProtocol n Out → (Fin n → EPAgentState) → Out × (Fin n → EPAgentState)
  | .output out, sts => (out, sts)
  | .query (.eval i x y) next, sts =>
    let res := epStepEval (sts i) x y
    epRunProtocol (next res.1) (Function.update sts i res.2)
  | .query (.cut i x α) next, sts =>
    let res := epStepCut (sts i) x α
    epRunProtocol (next res.1) (Function.update sts i res.2)

/-- Consistency pulls back from the final `epRunProtocol` states to the starting states. -/
theorem epRunProtocol_consistent_back {n : Nat} {Out : Type} (p : RWProtocol n Out)
    (sts : Fin n → EPAgentState) (v : Fin n → CakeVal)
    (hcons : ∀ j, ((epRunProtocol p sts).2 j).Consistent (v j)) :
    ∀ j, (sts j).Consistent (v j) := by
  induction p generalizing sts with
  | output _ => exact hcons
  | query q next ih =>
    intro j
    cases q with
    | eval k x y =>
      have hmid := ih (epStepEval (sts k) x y).1
        (Function.update sts k (epStepEval (sts k) x y).2) hcons
      by_cases hjk : j = k
      · subst hjk
        have hk := hmid j
        simp only [Function.update_self] at hk
        exact (epStepEval_consistent (sts j) x y hk).1
      · simpa [Function.update_of_ne hjk] using hmid j
    | cut k x α =>
      have hmid := ih (epStepCut (sts k) x α).1
        (Function.update sts k (epStepCut (sts k) x α).2) hcons
      by_cases hjk : j = k
      · subst hjk
        have hk := hmid j
        simp only [Function.update_self] at hk
        exact (epStepCut_consistent (sts j) x α hk).1
      · simpa [Function.update_of_ne hjk] using hmid j

/-- Replay theorem for `epRunProtocol`: ANY valuation profile `v` consistent with the final
adversary states produces the EXACT same output and per-agent query counts as `epRunProtocol`. -/
theorem epRunProtocol_replay {n : Nat} {Out : Type} (p : RWProtocol n Out)
    (sts : Fin n → EPAgentState) (v : Fin n → CakeVal)
    (hcons : ∀ i, ((epRunProtocol p sts).2 i).Consistent (v i)) :
    p.run v = (epRunProtocol p sts).1 ∧
    ∀ i, (sts i).qCount + p.agentQueriesUsed i v = ((epRunProtocol p sts).2 i).qCount := by
  induction p generalizing sts with
  | output out =>
    refine ⟨rfl, fun i => by simp [epRunProtocol, RWProtocol.agentQueriesUsed]⟩
  | query q next ih =>
    cases q with
    | eval i x y =>
      simp only [epRunProtocol] at hcons ⊢
      set res := epStepEval (sts i) x y
      set sts' := Function.update sts i res.2
      have ⟨hrun, hcnt⟩ := ih res.1 sts' hcons
      have hi_mid : res.2.Consistent (v i) := by
        simpa [sts'] using epRunProtocol_consistent_back (next res.1) sts' v hcons i
      have hans : rwAnswer v (.eval i x y) = res.1 :=
        (epStepEval_consistent (sts i) x y hi_mid).2
      refine ⟨by simp only [RWProtocol.run, hans]; exact hrun, fun j => ?_⟩
      simp only [RWProtocol.agentQueriesUsed, RWQuery.agent, hans]
      have hcj := hcnt j
      by_cases hji : j = i
      · subst hji
        have hqeq : (sts' j).qCount = (sts j).qCount + 1 := by simp [sts', res, epStepEval]
        rw [hqeq] at hcj; simp only [↓reduceIte]; omega
      · have hne : i ≠ j := Ne.symm hji
        have hqeq : (sts' j).qCount = (sts j).qCount := by simp [sts', Function.update_of_ne hji]
        rw [hqeq] at hcj; simp only [hne, ↓reduceIte]; omega
    | cut i x α =>
      simp only [epRunProtocol] at hcons ⊢
      set res := epStepCut (sts i) x α
      set sts' := Function.update sts i res.2
      have ⟨hrun, hcnt⟩ := ih res.1 sts' hcons
      have hi_mid : res.2.Consistent (v i) := by
        simpa [sts'] using epRunProtocol_consistent_back (next res.1) sts' v hcons i
      have hans : rwAnswer v (.cut i x α) = res.1 :=
        (epStepCut_consistent (sts i) x α hi_mid).2
      refine ⟨by simp only [RWProtocol.run, hans]; exact hrun, fun j => ?_⟩
      simp only [RWProtocol.agentQueriesUsed, RWQuery.agent, hans]
      have hcj := hcnt j
      by_cases hji : j = i
      · subst hji
        have hqeq : (sts' j).qCount = (sts j).qCount + 1 := by
          simp only [sts', res, Function.update_self]
          unfold epStepCut
          cases lookupCutOverride (sts j).cutLog x α with
          | some _ => rfl
          | none => dsimp only; split_ifs <;> rfl
        rw [hqeq] at hcj; simp only [↓reduceIte]; omega
      · have hne : i ≠ j := Ne.symm hji
        have hqeq : (sts' j).qCount = (sts j).qCount := by simp [sts', Function.update_of_ne hji]
        rw [hqeq] at hcj; simp only [hne, ↓reduceIte]; omega

open Classical in
/-- **Unqueried-Cell Concentration Lemma (`ep_cell_concentration`):**
If agent `i`'s final adversary state `st` has every positive-mass cell of width
`≥ (1 / 4) ^ st.qCount` and `intervalsLen ps < (1 / 4) ^ st.qCount`, then for every `δ ∈ (0, 1)`
there exists a `CakeVal` `v` consistent with `st` assigning `v.allocVal ps ≤ δ`. -/
theorem ep_cell_concentration (st : EPAgentState) {ps : List CakeInterval}
    (hps : ∀ I ∈ ps, I.Valid) (hpw : ps.Pairwise CakeInterval.Disjoint)
    (hlt : intervalsLen ps < ((1 : ℚ) / 4) ^ st.qCount) {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ v : CakeVal, st.Consistent v ∧ v.allocVal ps ≤ δ := by
  have hex : ∀ c ∈ st.cells, 0 < c.w →
      ∃ u v : ℚ, c.l ≤ u ∧ u < v ∧ v ≤ c.r ∧ ∀ I ∈ ps, CakeInterval.Disjoint (u, v) I := by
    intro c hc hcw
    have hwid : ((1 : ℚ) / 4) ^ st.qCount ≤ c.r - c.l := st.minWidth c hc hcw
    have hlt_c : intervalsLen ps < c.r - c.l := lt_of_lt_of_le hlt hwid
    have hbd := plCellsPartition_mem_bounds st.part hc
    exact exists_disjoint_subinterval_of_len_lt hbd.2.1 hps hlt_c
  let ref : PLCell → List PLCell := fun c =>
    if h : c ∈ st.cells ∧ 0 < c.w then
      let u := Classical.choose (hex c h.1 h.2)
      let v := Classical.choose (Classical.choose_spec (hex c h.1 h.2))
      concentrateCell c u v δ
    else
      [c]
  have href : ∀ c ∈ st.cells, CellRefines c (ref c) := by
    intro c hc
    dsimp only [ref]
    by_cases hcw : 0 < c.w
    · have h : c ∈ st.cells ∧ 0 < c.w := ⟨hc, hcw⟩
      simp only [h]
      have hsp := Classical.choose_spec (Classical.choose_spec (hex c hc hcw))
      exact concentrateCell_refines hsp.1 hsp.2.1 hsp.2.2.1 (le_of_lt hcw) hδ0 hδ1
    · have h : ¬ (c ∈ st.cells ∧ 0 < c.w) := fun h' => hcw h'.2
      simp only [h, ↓reduceDIte]
      have hbd := plCellsPartition_mem_bounds st.part hc
      exact ⟨⟨rfl, hbd.2.1, rfl⟩, by simp [plCellsMass],
        fun d hd => by simp only [List.mem_singleton] at hd; rw [hd]; exact st.nonneg c hc⟩
  let cs' := refineCells ref st.cells
  have hp' : PLCellsPartition 0 1 cs' := refineCells_part st.part href
  have hw' : ∀ d ∈ cs', 0 ≤ d.w := refineCells_nonneg href
  have hm' : plCellsMass cs' = 1 := by rw [refineCells_mass href, st.mass]
  have hbase_cdf : ∀ x, isOutsideCellInteriors st.cells x → plCdfAux x cs' = plCdfAux x st.cells :=
    fun x hx => refineCells_cdf_outside st.part href hx
  let vbase := plCellsToCakeVal cs' hp' hw' hm'
  let v : CakeVal := vbase.withCutOverrides st.cutLog (fun t ht => by
    obtain ⟨ho1, ho2, hsp⟩ := st.cutLog_valid t ht
    change 0 ≤ t.1 → t.1 ≤ 1 → 0 ≤ t.2.1 → plCdfAux t.1 cs' + t.2.1 ≤ 1 →
      t.1 ≤ t.2.2 ∧ t.2.2 ≤ 1 ∧ plCdfAux t.2.2 cs' = plCdfAux t.1 cs' + t.2.1
    rw [hbase_cdf t.1 ho1, hbase_cdf t.2.2 ho2]
    exact hsp)
  refine ⟨v, ⟨fun x hx => hbase_cdf x hx, fun x α y h => by
    simp [v, CakeVal.withCutOverrides, h]⟩, ?_⟩
  -- Bound `v.allocVal ps` cell-by-cell by `∑ c ∈ st.cells, c.w * δ = δ`:
  have hval_eq : v.allocVal ps =
      (st.cells.map (fun c =>
        (ps.map (fun I => plCdfAux I.2 (ref c) - plCdfAux I.1 (ref c))).sum)).sum := by
    have h1 : v.allocVal ps =
        (ps.map (fun I => (st.cells.map (fun c =>
          plCdfAux I.2 (ref c) - plCdfAux I.1 (ref c))).sum)).sum := by
      dsimp only [CakeVal.allocVal]
      have hmap : ps.map (fun I => v.pieceVal I.1 I.2) =
          ps.map (fun I => (st.cells.map (fun c =>
            plCdfAux I.2 (ref c) - plCdfAux I.1 (ref c))).sum) := by
        apply List.map_congr_left
        intro I hI
        have hIv := hps I hI
        simp only [CakeVal.pieceVal, hIv.2.1, ↓reduceIte]
        exact refineCells_diff_sum st.part href hIv.2.1
      rw [hmap]
    rw [h1, list_sum_swap]
  rw [hval_eq]
  have hcell_le : ∀ c ∈ st.cells,
      (ps.map (fun I => plCdfAux I.2 (ref c) - plCdfAux I.1 (ref c))).sum ≤ c.w * δ := by
    intro c hc
    dsimp only [ref]
    by_cases hcw : 0 < c.w
    · have h : c ∈ st.cells ∧ 0 < c.w := ⟨hc, hcw⟩
      simp only [h]
      have hsp := Classical.choose_spec (Classical.choose_spec (hex c hc hcw))
      have hbd := plCellsPartition_mem_bounds st.part hc
      exact concentrateCell_allocVal_le hbd.1 hsp.1 hsp.2.1 hsp.2.2.1 hbd.2.2
        (le_of_lt hcw) hδ0 hδ1 hps hpw hsp.2.2.2
    · have h : ¬ (c ∈ st.cells ∧ 0 < c.w) := fun h' => hcw h'.2
      simp only [h, ↓reduceDIte]
      have hcw0 : c.w = 0 := le_antisymm (le_of_not_gt hcw) (st.nonneg c hc)
      have hsum0 : (ps.map (fun I => plCdfAux I.2 [c] - plCdfAux I.1 [c])).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => (0 : ℚ)) (fun _ _ => by simp [plCdfAux, hcw0])]; simp
      rw [hsum0, hcw0, zero_mul]
  have hsum_le : (st.cells.map (fun c =>
      (ps.map (fun I => plCdfAux I.2 (ref c) - plCdfAux I.1 (ref c))).sum)).sum ≤
      (st.cells.map (fun c => c.w * δ)).sum :=
    list_map_sum_le st.cells _ _ hcell_le
  have hfactor : (st.cells.map (fun c => c.w * δ)).sum = plCellsMass st.cells * δ := by
    dsimp only [plCellsMass]
    clear hsum_le hcell_le hval_eq
    induction st.cells with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.sum_cons]; linarith
  rw [hfactor, st.mass, one_mul] at hsum_le
  exact hsum_le

/-- **Kraft-Threshold Counting Lemma (`kraft_sum_quarter_lower_bound`):**
If `n ≥ 4` and `∑_{i : Fin n} (1 / 4) ^ (q i) ≤ 1`, then `4 * ∑ i, q i ≥ 3 * n * Nat.log 4 n`. -/
theorem kraft_sum_quarter_lower_bound {n : Nat} (hn : 4 ≤ n) (q : Fin n → Nat)
    (hkraft : (∑ i : Fin n, ((1 : ℚ) / 4) ^ (q i)) ≤ 1) :
    3 * n * Nat.log 4 n ≤ 4 * (∑ i : Fin n, q i) := by
  let k := Nat.log 4 n
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 4) (by omega)
  have h4k_le : 4 ^ k ≤ n := Nat.pow_log_le_self 4 (by omega)
  let S : Finset (Fin n) := Finset.univ.filter (fun i => q i < k)
  let T : Finset (Fin n) := Finset.univ.filter (fun i => k ≤ q i)
  have hScard_le : S.card ≤ 4 ^ (k - 1) := by
    have hpow_le : ∀ i ∈ S, ((1 : ℚ) / 4) ^ (k - 1) ≤ ((1 : ℚ) / 4) ^ (q i) := fun i hi => by
      have hlt : q i < k := (Finset.mem_filter.mp hi).2
      have hpow4 : (4 : ℚ) ^ (q i) ≤ (4 : ℚ) ^ (k - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 4) (by omega)
      rw [one_div_pow, one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hpow4
    have hsumS : (S.card : ℚ) * ((1 : ℚ) / 4) ^ (k - 1) ≤ ∑ i ∈ S, ((1 : ℚ) / 4) ^ (q i) := by
      calc (S.card : ℚ) * ((1 : ℚ) / 4) ^ (k - 1)
          = ∑ _i ∈ S, ((1 : ℚ) / 4) ^ (k - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, ((1 : ℚ) / 4) ^ (q i) := Finset.sum_le_sum hpow_le
    have hle1 : (S.card : ℚ) * ((1 : ℚ) / 4) ^ (k - 1) ≤ 1 :=
      le_trans (le_trans hsumS (Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity))) hkraft
    rw [one_div_pow] at hle1
    have hpos : (0 : ℚ) < (4 : ℚ) ^ (k - 1) := by positivity
    have hmul : (S.card : ℚ) ≤ (4 : ℚ) ^ (k - 1) := by
      have := mul_le_mul_of_nonneg_right hle1 (le_of_lt hpos)
      rwa [mul_assoc, one_div_mul_cancel (ne_of_gt hpos), mul_one, one_mul] at this
    exact_mod_cast hmul
  have h4S : 4 * S.card ≤ n := by
    calc 4 * S.card ≤ 4 * 4 ^ (k - 1) := Nat.mul_le_mul_left 4 hScard_le
      _ = 4 ^ k := by conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      _ ≤ n := h4k_le
  have hST : S.card + T.card = n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => q i < k)
    have hT_eq : T = Finset.univ.filter (fun i => ¬ q i < k) := by ext i; simp [T, not_lt]
    rwa [← hT_eq, Finset.card_univ, Fintype.card_fin] at h1
  have h4T : 3 * n ≤ 4 * T.card := by omega
  have hsumT : T.card * k ≤ ∑ i ∈ T, q i := by
    calc T.card * k = ∑ _i ∈ T, k := by simp [Finset.sum_const]
      _ ≤ ∑ i ∈ T, q i := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
  have hT_le : ∑ i ∈ T, q i ≤ ∑ i : Fin n, q i :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  calc 3 * n * k ≤ (4 * T.card) * k := Nat.mul_le_mul_right k h4T
    _ = 4 * (T.card * k) := by ring
    _ ≤ 4 * (∑ i ∈ T, q i) := Nat.mul_le_mul_left 4 hsumT
    _ ≤ 4 * (∑ i : Fin n, q i) := Nat.mul_le_mul_left 4 hT_le

/-- **Edmonds–Pruhs ('06/'11) `Ω(n log n)` Proportional Cake-Cutting Lower Bound
(`edmonds_pruhs_proportional_rw_lb`):**
For every `n ≥ 4` and every Robertson–Webb protocol `p : RWProtocol n (Allocation n)` that
guarantees a proportional (possibly non-contiguous) allocation on all `CakeVal` profiles, there
exists a valuation profile `v : Fin n → CakeVal` on which
`3 * n * Nat.log 4 n ≤ 4 * p.queriesUsed v`. -/
theorem edmonds_pruhs_proportional_rw_lb {n : Nat} (hn : 4 ≤ n)
    (p : RWProtocol n (Allocation n))
    (hprop : ∀ v : Fin n → CakeVal, IsProportional v (p.run v)) :
    ∃ v : Fin n → CakeVal, 3 * n * Nat.log 4 n ≤ 4 * p.queriesUsed v := by
  let runRes := epRunProtocol p (fun _ => epInitAgentState)
  let A := runRes.1; let sts := runRes.2
  let v0 : Fin n → CakeVal := fun i => (sts i).toCakeVal
  have hcons0 : ∀ i, (sts i).Consistent (v0 i) := fun i => (sts i).toCakeVal_consistent
  have ⟨_, hcnt0⟩ := epRunProtocol_replay p (fun _ => epInitAgentState) v0 hcons0
  have hlen_ge : ∀ i : Fin n, ((1 : ℚ) / 4) ^ (sts i).qCount ≤ intervalsLen (A.pieces i) := by
    intro i; by_contra hlt; push Not at hlt
    have hn_pos : (0 : ℚ) < n := by positivity
    let δ : ℚ := 1 / (2 * (n : ℚ))
    have hδ1 : δ < 1 := by
      dsimp only [δ]; rw [div_lt_one (by positivity)]
      have hn4 : (4 : ℚ) ≤ n := by exact_mod_cast hn
      linarith
    obtain ⟨vi', hci', hval_le⟩ :=
      ep_cell_concentration (sts i) (A.valid i) (A.disjoint_self i) hlt (by dsimp only [δ]; positivity) hδ1
    let v' : Fin n → CakeVal := Function.update v0 i vi'
    have hcons' : ∀ j, (sts j).Consistent (v' j) := fun j => by
      by_cases hji : j = i
      · subst hji; simpa [v'] using hci'
      · simpa [v', Function.update_of_ne hji] using hcons0 j
    have ⟨hrun', _⟩ := epRunProtocol_replay p (fun _ => epInitAgentState) v' hcons'
    have hpi := hprop v' i
    rw [hrun'] at hpi
    have hv'i : v' i = vi' := Function.update_self i vi' v0
    rw [hv'i] at hpi
    have hmul := mul_le_mul_of_nonneg_left hval_le (le_of_lt hn_pos)
    have hnd : (n : ℚ) * δ = 1 / 2 := by dsimp only [δ]; field_simp [ne_of_gt hn_pos]
    linarith
  have hkraft : (∑ i : Fin n, ((1 : ℚ) / 4) ^ (sts i).qCount) ≤ 1 :=
    le_trans (Finset.sum_le_sum (fun i _ => hlen_ge i)) A.sum_intervalsLen_le_one
  have hlb := kraft_sum_quarter_lower_bound hn (fun i => (sts i).qCount) hkraft
  have hqeq : (∑ i : Fin n, (sts i).qCount) = p.queriesUsed v0 := by
    rw [← p.sum_agentQueriesUsed v0]
    exact Finset.sum_congr rfl (fun i _ => by
      have hci := hcnt0 i; simp only [epInitAgentState, zero_add] at hci; exact hci.symm)
  rw [hqeq] at hlb
  exact ⟨v0, hlb⟩

/-! ## Section 3: Procaccia ('09/'13/'16) `Ω(n²)` Envy-Free Query Lower Bound -/

/-- Collect clamped endpoints queried on agent `i` during execution of `p` on `uniformCakeVal`,
together with recorded `(x, α, y)` cut replies. -/
def uniformQueryTrace {n : Nat} {Out : Type} (i : Fin n) :
    RWProtocol n Out → List ℚ × List (ℚ × ℚ × ℚ)
  | .output _ => ([0, 1], [])
  | .query (.eval j x y) next =>
    let ans := rwAnswer (fun _ => uniformCakeVal) (.eval j x y)
    let res := uniformQueryTrace i (next ans)
    if j = i then (max 0 (min 1 x) :: max 0 (min 1 y) :: res.1, res.2) else res
  | .query (.cut j x α) next =>
    let ans := rwAnswer (fun _ => uniformCakeVal) (.cut j x α)
    let res := uniformQueryTrace i (next ans)
    if j = i then
      (max 0 (min 1 x) :: max 0 (min 1 ans) :: res.1, (x, α, ans) :: res.2)
    else res

/-- The number of endpoints collected by `uniformQueryTrace` is at most
`2 * p.agentQueriesUsed i (fun _ => uniformCakeVal) + 2`. -/
theorem uniformQueryTrace_length_le {n : Nat} {Out : Type} (i : Fin n) (p : RWProtocol n Out) :
    (uniformQueryTrace i p).1.length ≤
      2 * p.agentQueriesUsed i (fun _ => uniformCakeVal) + 2 := by
  induction p with
  | output _ => simp [uniformQueryTrace, RWProtocol.agentQueriesUsed]
  | query q next ih =>
    cases q with
    | eval j x y =>
      by_cases hji : j = i
      · subst hji
        have hrec := ih (rwAnswer (fun _ => uniformCakeVal) (.eval j x y))
        simp only [uniformQueryTrace, RWProtocol.agentQueriesUsed, RWQuery.agent,
          ↓reduceIte, List.length_cons]
        omega
      · have hrec := ih (rwAnswer (fun _ => uniformCakeVal) (.eval j x y))
        simp only [uniformQueryTrace, RWProtocol.agentQueriesUsed, RWQuery.agent, hji, ↓reduceIte]
        omega
    | cut j x α =>
      by_cases hji : j = i
      · subst hji
        have hrec := ih (rwAnswer (fun _ => uniformCakeVal) (.cut j x α))
        simp only [uniformQueryTrace, RWProtocol.agentQueriesUsed, RWQuery.agent,
          ↓reduceIte, List.length_cons]
        omega
      · have hrec := ih (rwAnswer (fun _ => uniformCakeVal) (.cut j x α))
        simp only [uniformQueryTrace, RWProtocol.agentQueriesUsed, RWQuery.agent, hji, ↓reduceIte]
        omega

/-- Build a uniform-density `PLCell` list from a sorted duplicate-free list of breakpoints. -/
def breakpointsToUniformCells : List ℚ → List PLCell
  | [] => []
  | [_] => []
  | x :: y :: rest => ⟨x, y, y - x⟩ :: breakpointsToUniformCells (y :: rest)

/-- `breakpointsToUniformCells` has length at most `L.length - 1`. -/
theorem breakpointsToUniformCells_length_le (L : List ℚ) :
    (breakpointsToUniformCells L).length ≤ L.length - 1 := by
  induction L with
  | nil => simp [breakpointsToUniformCells]
  | cons x xs ih =>
    cases xs with
    | nil => simp [breakpointsToUniformCells]
    | cons y ys =>
      simp only [breakpointsToUniformCells, List.length_cons] at ih ⊢
      omega

/-- Every cell in `breakpointsToUniformCells L` has weight `c.w = c.r - c.l`. -/
theorem breakpointsToUniformCells_uniform (L : List ℚ) :
    ∀ c ∈ breakpointsToUniformCells L, c.w = c.r - c.l := by
  induction L with
  | nil => intro c hc; cases hc
  | cons x xs ih =>
    cases xs with
    | nil => intro c hc; cases hc
    | cons y ys =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hr
      · rfl
      · exact ih c hr

/-- Every point `z ∈ L` lies outside all open cell interiors of `breakpointsToUniformCells L` when
`L` is strictly increasing. -/
theorem breakpointsToUniformCells_outside {L : List ℚ} (hpw : L.Pairwise (· < ·))
    {z : ℚ} (hz : z ∈ L) :
    isOutsideCellInteriors (breakpointsToUniformCells L) z := by
  induction L with
  | nil => cases hz
  | cons x xs ih =>
    cases xs with
    | nil => intro c hc; cases hc
    | cons y ys =>
      rcases List.pairwise_cons.mp hpw with ⟨hxlt, hpw_y⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hr
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl (le_refl _)
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact Or.inr (le_refl _)
          · exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_y).1 z hz''))
      · rcases List.mem_cons.mp hz with rfl | hz'
        · have hmem_cl : c.l ∈ y :: ys := by
            clear ih hxlt hpw_y hpw hz hc
            induction ys generalizing y with
            | nil => cases hr
            | cons w ws ihw =>
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ihw w hr')
          exact Or.inl (le_of_lt (hxlt c.l hmem_cl))
        · exact ih hpw_y hz' c hr

/-- A strictly increasing list `L` in `[0, 1]` containing `0` and `1` produces a valid
`PLCellsPartition 0 1` of mass `1`. -/
theorem breakpointsToUniformCells_part_and_mass {L : List ℚ} (hpw : L.Pairwise (· < ·))
    (hbnd : ∀ z ∈ L, 0 ≤ z ∧ z ≤ 1) (h0 : (0 : ℚ) ∈ L) (h1 : (1 : ℚ) ∈ L) :
    PLCellsPartition 0 1 (breakpointsToUniformCells L) ∧
    (∀ c ∈ breakpointsToUniformCells L, 0 ≤ c.w) ∧
    plCellsMass (breakpointsToUniformCells L) = 1 := by
  cases L with
  | nil => cases h0
  | cons x xs =>
    have hx0 : x = 0 := by
      rcases List.mem_cons.mp h0 with rfl | hmem
      · rfl
      · have hxlt : x < 0 := (List.pairwise_cons.mp hpw).1 0 hmem
        have hge : 0 ≤ x := (hbnd x List.mem_cons_self).1
        linarith
    subst hx0
    have haux : ∀ (u : ℚ) (ys : List ℚ), (u :: ys).Pairwise (· < ·) →
        (∀ z ∈ u :: ys, z ≤ 1) → (1 : ℚ) ∈ u :: ys →
        PLCellsPartition u 1 (breakpointsToUniformCells (u :: ys)) ∧
        plCellsMass (breakpointsToUniformCells (u :: ys)) = 1 - u := by
      intro u ys
      induction ys generalizing u with
      | nil =>
        intro _ _ h1u
        simp only [List.mem_singleton] at h1u
        subst h1u
        exact ⟨rfl, by simp [breakpointsToUniformCells, plCellsMass]⟩
      | cons v vs ih =>
        intro hpw' hbnd' h1u
        have huv : u < v := (List.pairwise_cons.mp hpw').1 v List.mem_cons_self
        have hpw_v : (v :: vs).Pairwise (· < ·) := (List.pairwise_cons.mp hpw').2
        have h1v : (1 : ℚ) ∈ v :: vs := by
          rcases List.mem_cons.mp h1u with rfl | hmem
          · have hv1 : v ≤ 1 := hbnd' v (List.mem_cons_of_mem _ List.mem_cons_self)
            linarith
          · exact hmem
        have ⟨hpv, hmv⟩ := ih v hpw_v (fun z hz => hbnd' z (List.mem_cons_of_mem _ hz)) h1v
        refine ⟨⟨rfl, huv, hpv⟩, ?_⟩
        simp only [breakpointsToUniformCells, plCellsMass, List.map_cons, List.sum_cons] at hmv ⊢
        linarith
    have ⟨hp, hm⟩ := haux 0 xs hpw (fun z hz => (hbnd z hz).2) h1
    refine ⟨hp, ?_, by linarith⟩
    intro c hc
    have hbd := plCellsPartition_mem_bounds hp hc
    rw [breakpointsToUniformCells_uniform (0 :: xs) c hc]
    linarith [hbd.2.1]

/-- Split a single uniform cell `c` (`c.w = c.r - c.l`) along `clippedPts c.l c.r psJ` into subcells,
boosting density to `ρ_in = 1 + L_out / (2 * L_in)` on subcells covered by `psJ` and lowering
density to `ρ_out = 1/2` on subcells disjoint from `psJ`. -/
def procacciaBoostCell (c : PLCell) (psJ : List CakeInterval) (L_in L_out : ℚ) : List PLCell :=
  let pts : List ℚ := clippedPts c.l c.r psJ
  let ρ_in : ℚ := 1 + L_out / (2 * L_in)
  let ρ_out : ℚ := 1 / 2
  (consecutiveGaps pts).map fun g =>
    if psJ.any (fun J => decide (J.1 ≤ g.1 ∧ g.2 ≤ J.2)) then
      ⟨g.1, g.2, ρ_in * g.len⟩
    else
      ⟨g.1, g.2, ρ_out * g.len⟩

/-- Exact overlap additivity and envy-injection specification for `procacciaBoostCell`. -/
theorem procacciaBoostCell_spec {c : PLCell} (hcu : c.w = c.r - c.l) (hclt : c.l < c.r)
    {psJ psI : List CakeInterval}
    (hJ_valid : ∀ J ∈ psJ, J.Valid) (hJ_pw : psJ.Pairwise CakeInterval.Disjoint)
    (hI_valid : ∀ I ∈ psI, I.Valid)
    (hIJ_disj : ∀ I ∈ psI, ∀ J ∈ psJ, I.Disjoint J)
    (hLin_pos : 0 < overlapLen (c.l, c.r) psJ)
    (hLout_pos : overlapLen (c.l, c.r) psJ < c.r - c.l) :
    let L_in := overlapLen (c.l, c.r) psJ
    let L_out := (c.r - c.l) - L_in
    let sub := procacciaBoostCell c psJ L_in L_out
    CellRefines c sub ∧
    (psJ.map (fun J => plCdfAux J.2 sub - plCdfAux J.1 sub)).sum = L_in + L_out / 2 ∧
    (psI.map (fun I => plCdfAux I.2 sub - plCdfAux I.1 sub)).sum ≤ overlapLen (c.l, c.r) psI := by
  let L_in := overlapLen (c.l, c.r) psJ
  let L_out := (c.r - c.l) - L_in
  let pts : List ℚ := clippedPts c.l c.r psJ
  let ρ_in : ℚ := 1 + L_out / (2 * L_in)
  let ρ_out : ℚ := 1 / 2
  let isCov (g : CakeInterval) : Bool := psJ.any (fun J => decide (J.1 ≤ g.1 ∧ g.2 ≤ J.2))
  have hLout_gt : 0 < L_out := by dsimp only [L_out, L_in]; linarith
  have hρin_pos : 0 < ρ_in := by
    dsimp only [ρ_in]
    have : 0 < L_out / (2 * L_in) := div_pos hLout_gt (by linarith)
    linarith
  have hρout_pos : (0 : ℚ) < ρ_out := by dsimp only [ρ_out]; norm_num
  have ⟨ha_mem, hb_mem, hclip_mem, hpts_bounds, hlt_pw⟩ := clippedPts_spec hclt psJ
  obtain ⟨xs, hxs⟩ := clippedPts_head_eq hclt psJ
  have hb' : c.r ∈ c.l :: xs := hxs ▸ hb_mem
  have hpw' : (c.l :: xs).Pairwise (· < ·) := hxs ▸ hlt_pw
  have hbnd' : ∀ z ∈ c.l :: xs, c.l ≤ z ∧ z ≤ c.r := hxs ▸ hpts_bounds
  have hpart : PLCellsPartition c.l c.r (procacciaBoostCell c psJ L_in L_out) := by
    have haux : ∀ (u : ℚ) (ys : List ℚ), (u :: ys).Pairwise (· < ·) →
        (∀ z ∈ u :: ys, z ≤ c.r) → c.r ∈ u :: ys →
        PLCellsPartition u c.r ((consecutiveGaps (u :: ys)).map fun g =>
          if isCov g then ⟨g.1, g.2, ρ_in * g.len⟩ else ⟨g.1, g.2, ρ_out * g.len⟩) := by
      intro u ys
      induction ys generalizing u with
      | nil =>
        intro _ _ hru
        simp only [List.mem_singleton] at hru
        subst hru; rfl
      | cons v vs ih =>
        intro hpw'' hbnd'' hru
        have huv : u < v := (List.pairwise_cons.mp hpw'').1 v List.mem_cons_self
        have hrv : c.r ∈ v :: vs := by
          rcases List.mem_cons.mp hru with rfl | hmem
          · have hv := hbnd'' v (List.mem_cons_of_mem _ List.mem_cons_self); linarith
          · exact hmem
        have hpv := ih v (List.pairwise_cons.mp hpw'').2
          (fun z hz => hbnd'' z (List.mem_cons_of_mem _ hz)) hrv
        simp only [consecutiveGaps, List.map_cons]
        split_ifs <;> exact ⟨rfl, huv, hpv⟩
    change PLCellsPartition c.l c.r ((consecutiveGaps (clippedPts c.l c.r psJ)).map fun g =>
      if isCov g then ⟨g.1, g.2, ρ_in * g.len⟩ else ⟨g.1, g.2, ρ_out * g.len⟩)
    rw [hxs]
    exact haux c.l xs hpw' (fun z hz => (hbnd' z hz).2) hb'
  have hsum_gaps : ((consecutiveGaps pts).map CakeInterval.len).sum = c.r - c.l := by
    change ((consecutiveGaps (clippedPts c.l c.r psJ)).map CakeInterval.len).sum = c.r - c.l
    rw [hxs]; exact consecutiveGaps_sum_len hpw' (fun z hz => (hbnd' z hz).2) hb'
  have hgap_dich : ∀ g ∈ consecutiveGaps pts, ∀ J ∈ psJ,
      (J.1 ≤ g.1 ∧ g.2 ≤ J.2) ∨ CakeInterval.Disjoint g J :=
    fun _ hg _ hJ => clippedPts_gap_dich hclt hg hJ
  have hsum_inter : ∀ I : CakeInterval, I.Valid →
      ((consecutiveGaps pts).map fun g => CakeInterval.interLen g I).sum =
        CakeInterval.interLen (c.l, c.r) I :=
    fun _ hIv => clippedPts_sum_interLen hclt psJ hIv
  have hcov_sum_J : ∀ J ∈ psJ,
      ((consecutiveGaps pts).map fun g =>
        if J.1 ≤ g.1 ∧ g.2 ≤ J.2 then g.len else 0).sum =
      CakeInterval.interLen (c.l, c.r) J := by
    intro J hJ
    rw [← hsum_inter J (hJ_valid J hJ)]
    congr 1
    apply List.map_congr_left
    intro g hg
    have hglt := (consecutiveGaps_mem_spec hlt_pw hpts_bounds hg).2.1
    rcases hgap_dich g hg J hJ with ⟨h1, h2⟩ | hdisj
    · simp only [h1, h2, and_self, ↓reduceIte]
      unfold CakeInterval.interLen CakeInterval.inter CakeInterval.len
      simp only [max_eq_left h1, min_eq_left h2, le_of_lt hglt, ↓reduceIte]
    · have hnot : ¬ (J.1 ≤ g.1 ∧ g.2 ≤ J.2) := by
        rintro ⟨h1, h2⟩; rcases hdisj with hd | hd <;> linarith
      simp only [hnot, ↓reduceIte]
      exact (CakeInterval.interLen_eq_zero_of_disjoint hdisj).symm
  have hsum_cov : ((consecutiveGaps pts).map fun g => if isCov g then g.len else 0).sum = L_in := by
    have hptwise : ∀ g ∈ consecutiveGaps pts,
        (if isCov g then g.len else 0) =
        (psJ.map fun J => if J.1 ≤ g.1 ∧ g.2 ≤ J.2 then g.len else 0).sum := by
      intro g hg
      have hglt : g.1 < g.2 := (consecutiveGaps_mem_spec hlt_pw hpts_bounds hg).2.1
      have haux : ∀ (qs : List CakeInterval), qs.Pairwise CakeInterval.Disjoint →
          (if qs.any (fun J => decide (J.1 ≤ g.1 ∧ g.2 ≤ J.2)) then g.len else 0) =
          (qs.map fun J => if J.1 ≤ g.1 ∧ g.2 ≤ J.2 then g.len else 0).sum := by
        intro qs hqpw
        induction qs with
        | nil => simp
        | cons J Js ih =>
          rcases List.pairwise_cons.mp hqpw with ⟨hJdisj, hJspw⟩
          simp only [List.any_cons, List.map_cons, List.sum_cons]
          by_cases hJg : J.1 ≤ g.1 ∧ g.2 ≤ J.2
          · have hnone : ∀ K ∈ Js, ¬ (K.1 ≤ g.1 ∧ g.2 ≤ K.2) := by
              intro K hK ⟨h1, h2⟩; rcases hJdisj K hK with hd | hd <;> linarith
            have hsum0 : (Js.map fun K => if K.1 ≤ g.1 ∧ g.2 ≤ K.2 then g.len else 0).sum = 0 := by
              rw [List.map_congr_left (g := fun _ => (0 : ℚ))
                (fun K hK => by simp only [hnone K hK, ↓reduceIte])]
              simp
            simp [hJg, hsum0]
          · simp only [hJg, decide_false, Bool.false_or, ↓reduceIte, zero_add]
            exact ih hJspw
      exact haux psJ hJ_pw
    rw [List.map_congr_left hptwise, list_sum_swap]
    dsimp only [L_in, overlapLen]
    congr 1
    exact List.map_congr_left hcov_sum_J
  have hsum_uncov : ((consecutiveGaps pts).map fun g => if isCov g then 0 else g.len).sum = L_out := by
    have hadd : ∀ (gs : List CakeInterval),
        (gs.map fun g => if isCov g then g.len else 0).sum +
        (gs.map fun g => if isCov g then 0 else g.len).sum =
        (gs.map CakeInterval.len).sum := by
      intro gs
      induction gs with
      | nil => simp
      | cons g gs' ih =>
        simp only [List.map_cons, List.sum_cons]
        cases isCov g <;> simp <;> linarith
    linarith [hadd (consecutiveGaps pts), hsum_gaps, hsum_cov]
  have hmass : plCellsMass (procacciaBoostCell c psJ L_in L_out) = c.w := by
    have hsplit : ∀ (gs : List CakeInterval),
        plCellsMass (gs.map fun g =>
          if isCov g then ⟨g.1, g.2, ρ_in * g.len⟩ else ⟨g.1, g.2, ρ_out * g.len⟩) =
        ρ_in * (gs.map fun g => if isCov g then g.len else 0).sum +
        ρ_out * (gs.map fun g => if isCov g then 0 else g.len).sum := by
      intro gs
      induction gs with
      | nil => simp [plCellsMass]
      | cons g gs' ih =>
        simp only [plCellsMass, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        cases isCov g <;> simp <;> ring
    change plCellsMass ((consecutiveGaps pts).map fun g =>
      if isCov g then ⟨g.1, g.2, ρ_in * g.len⟩ else ⟨g.1, g.2, ρ_out * g.len⟩) = c.w
    rw [hsplit (consecutiveGaps pts), hsum_cov, hsum_uncov, hcu]
    dsimp only [ρ_in, ρ_out, L_out]
    have hneL : L_in ≠ 0 := by linarith
    field_simp [hneL]
    ring
  have hnonneg : ∀ d ∈ procacciaBoostCell c psJ L_in L_out, 0 ≤ d.w := by
    intro d hd
    dsimp only [procacciaBoostCell] at hd
    rcases List.mem_map.mp hd with ⟨g, hg, rfl⟩
    have hglt := (consecutiveGaps_mem_spec hlt_pw hpts_bounds hg).2.1
    have hglen : 0 < g.len := by dsimp only [CakeInterval.len]; linarith
    split_ifs <;> nlinarith
  have hsingle_val : ∀ (g : CakeInterval) (ρ : ℚ) (hglt : g.1 < g.2) (I : CakeInterval) (hIv : I.Valid),
      plCdfAux I.2 [⟨g.1, g.2, ρ * g.len⟩] - plCdfAux I.1 [⟨g.1, g.2, ρ * g.len⟩] =
        ρ * CakeInterval.interLen g I := by
    intro g ρ hglt I hIv
    have hne : g.2 - g.1 ≠ 0 := by linarith
    have hlin : ∀ z : ℚ, plCdfAux z [⟨g.1, g.2, ρ * g.len⟩] = ρ * (max g.1 (min g.2 z) - g.1) := by
      intro z
      unfold plCdfAux CakeInterval.len
      by_cases hz1 : z ≤ g.1
      · simp only [hz1, ↓reduceIte]
        rw [min_eq_right (le_trans hz1 (le_of_lt hglt)), max_eq_left hz1, sub_self, mul_zero]
      · simp only [hz1, ↓reduceIte]
        by_cases hz2 : z ≤ g.2
        · simp only [hz2, ↓reduceIte]
          rw [min_eq_right hz2, max_eq_right (le_of_lt (lt_of_not_ge hz1))]
          field_simp [hne]
        · simp only [hz2, ↓reduceIte]
          rw [min_eq_left (le_of_lt (lt_of_not_ge hz2)), max_eq_right (le_of_lt hglt)]
          unfold plCdfAux; ring
    rw [hlin I.2, hlin I.1, CakeInterval.interLen_eq_sub (le_of_lt hglt) hIv]
    ring
  have hdecomp : ∀ (I : CakeInterval), I.Valid →
      plCdfAux I.2 (procacciaBoostCell c psJ L_in L_out) -
        plCdfAux I.1 (procacciaBoostCell c psJ L_in L_out) =
      ((consecutiveGaps pts).map fun g =>
        (if isCov g then ρ_in else ρ_out) * CakeInterval.interLen g I).sum := by
    intro I hIv
    have haux : ∀ (a' : ℚ) (L : List PLCell), PLCellsPartition a' c.r L →
        plCdfAux I.2 L - plCdfAux I.1 L =
          (L.map fun d => plCdfAux I.2 [d] - plCdfAux I.1 [d]).sum := by
      intro a' L hpL
      induction L generalizing a' with
      | nil => simp [plCdfAux]
      | cons d ds ih =>
        rcases hpL with ⟨hdl, hdlt, hds⟩
        have h1 : PLCellsPartition a' d.r [d] := ⟨hdl, hdlt, rfl⟩
        have hdiff := plCdfAux_diff_append h1 hds hIv.2.1
        change plCdfAux I.2 ([d] ++ ds) - plCdfAux I.1 ([d] ++ ds) =
          (plCdfAux I.2 [d] - plCdfAux I.1 [d]) +
          (ds.map fun e => plCdfAux I.2 [e] - plCdfAux I.1 [e]).sum
        rw [hdiff]
        congr 1; exact ih d.r hds
    rw [haux c.l _ hpart]
    change (((consecutiveGaps pts).map fun g =>
      if isCov g then ⟨g.1, g.2, ρ_in * g.len⟩ else ⟨g.1, g.2, ρ_out * g.len⟩).map
        fun d => plCdfAux I.2 [d] - plCdfAux I.1 [d]).sum = _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro g hg
    have hglt := (consecutiveGaps_mem_spec hlt_pw hpts_bounds hg).2.1
    cases hcovg : isCov g
    · simp only [Function.comp_apply, hcovg, Bool.false_eq_true, ↓reduceIte]
      exact hsingle_val g ρ_out hglt I hIv
    · simp only [Function.comp_apply, hcovg, ↓reduceIte]
      exact hsingle_val g ρ_in hglt I hIv
  refine ⟨⟨hpart, hmass, hnonneg⟩, ?_, ?_⟩
  · have hcell_J : ∀ J ∈ psJ,
        plCdfAux J.2 (procacciaBoostCell c psJ L_in L_out) -
          plCdfAux J.1 (procacciaBoostCell c psJ L_in L_out) =
        ρ_in * CakeInterval.interLen (c.l, c.r) J := by
      intro J hJ
      rw [hdecomp J (hJ_valid J hJ)]
      have hpt : ((consecutiveGaps pts).map fun g =>
          (if isCov g then ρ_in else ρ_out) * CakeInterval.interLen g J) =
          ((consecutiveGaps pts).map fun g => ρ_in * CakeInterval.interLen g J) := by
        apply List.map_congr_left
        intro g hg
        rcases hgap_dich g hg J hJ with ⟨h1, h2⟩ | hdisj
        · have hcovg : isCov g = true := List.any_eq_true.mpr ⟨J, hJ, decide_eq_true ⟨h1, h2⟩⟩
          simp [hcovg]
        · rw [CakeInterval.interLen_eq_zero_of_disjoint hdisj, mul_zero, mul_zero]
      rw [hpt]
      have hfac : ∀ (gs : List CakeInterval),
          (gs.map fun g => ρ_in * CakeInterval.interLen g J).sum =
          ρ_in * (gs.map fun g => CakeInterval.interLen g J).sum := fun gs => by
        induction gs with
        | nil => simp
        | cons g gs' ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hfac, hsum_inter J (hJ_valid J hJ)]
    rw [List.map_congr_left hcell_J]
    have hfacJ : ∀ (qs : List CakeInterval),
        (qs.map fun J => ρ_in * CakeInterval.interLen (c.l, c.r) J).sum =
        ρ_in * (qs.map fun J => CakeInterval.interLen (c.l, c.r) J).sum := fun qs => by
      induction qs with
      | nil => simp
      | cons J Js ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hfacJ]
    change ρ_in * L_in = L_in + L_out / 2; dsimp only [ρ_in]
    have hneL : L_in ≠ 0 := by linarith
    field_simp [hneL]
  · dsimp only [overlapLen]; apply list_map_sum_le; intro I hI
    change plCdfAux I.2 (procacciaBoostCell c psJ L_in L_out) -
      plCdfAux I.1 (procacciaBoostCell c psJ L_in L_out) ≤ CakeInterval.interLen (c.l, c.r) I
    rw [hdecomp I (hI_valid I hI), ← hsum_inter I (hI_valid I hI)]
    apply list_map_sum_le; intro g hg
    cases hcovg : isCov g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [ρ_out]; linarith [CakeInterval.interLen_nonneg g I]
    · simp only [↓reduceIte]
      obtain ⟨J, hJ, hJg⟩ := List.any_eq_true.mp hcovg
      have ⟨h1, h2⟩ := of_decide_eq_true hJg
      have hdisj_gI : CakeInterval.Disjoint g I :=
        (hIJ_disj I hI J hJ).elim (fun hd => Or.inr (le_trans hd h1)) (fun hd => Or.inl (le_trans h2 hd))
      rw [CakeInterval.interLen_eq_zero_of_disjoint hdisj_gI, mul_zero]

/-- Sum of `overlapLen (c.l, c.r) ps` over all cells `c` of a partition of `[0, 1]` equals
`intervalsLen ps`. -/
theorem sum_overlapLen_partition {cs : List PLCell} (hp : PLCellsPartition 0 1 cs)
    {ps : List CakeInterval} (hps : ∀ I ∈ ps, I.Valid) :
    (cs.map (fun c => overlapLen (c.l, c.r) ps)).sum = intervalsLen ps := by
  have hsingle : ∀ I ∈ ps,
      (cs.map (fun c => CakeInterval.interLen (c.l, c.r) I)).sum = I.len := by
    intro I hI
    have hIv := hps I hI
    have haux : ∀ (a : ℚ) (L : List PLCell), PLCellsPartition a 1 L →
        (L.map (fun c => CakeInterval.interLen (c.l, c.r) I)).sum =
          CakeInterval.interLen (a, 1) I := by
      intro a L
      induction L generalizing a with
      | nil =>
        intro ha1
        have heq : a = 1 := ha1
        subst heq
        simp only [List.map_nil, List.sum_nil]
        rw [CakeInterval.interLen_eq_sub (le_refl _) hIv,
          min_eq_right hIv.2.2, min_eq_right (le_trans hIv.2.1 hIv.2.2),
          max_eq_left hIv.2.2, max_eq_left (le_trans hIv.2.1 hIv.2.2), sub_self]
      | cons c rest ih =>
        intro hpL
        rcases hpL with ⟨hcl, hlt, hrest⟩
        subst hcl
        have hr1 : c.r ≤ 1 := plCellsPartition_le hrest
        simp only [List.map_cons, List.sum_cons, ih c.r hrest]
        exact CakeInterval.interLen_add_split (le_of_lt hlt) hr1 hIv
    rw [haux 0 cs hp]
    unfold CakeInterval.interLen CakeInterval.inter CakeInterval.len
    simp only [max_eq_right hIv.1, min_eq_right hIv.2.2, hIv.2.1, ↓reduceIte]
  change (cs.map fun c => (ps.map fun I => CakeInterval.interLen (c.l, c.r) I).sum).sum = intervalsLen ps
  rw [list_sum_swap]
  dsimp only [intervalsLen]
  congr 1
  exact List.map_congr_left hsingle

/-- Every point `z : ℚ` whose clamped value `max 0 (min 1 z)` lies in `L` is outside all open cell
interiors of `breakpointsToUniformCells L`. -/
theorem breakpointsToUniformCells_outside_clamped {L : List ℚ} (hpw : L.Pairwise (· < ·))
    (hbnd : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1) (h0 : (0 : ℚ) ∈ L) (h1 : (1 : ℚ) ∈ L)
    {z : ℚ} (hz : max 0 (min 1 z) ∈ L) :
    isOutsideCellInteriors (breakpointsToUniformCells L) z := by
  have hp := (breakpointsToUniformCells_part_and_mass hpw hbnd h0 h1).1
  by_cases hz0 : z ≤ 0
  · intro c hc
    exact Or.inl (le_trans hz0 (plCellsPartition_mem_bounds hp hc).1)
  · by_cases hz1 : 1 ≤ z
    · intro c hc
      exact Or.inr (le_trans (plCellsPartition_mem_bounds hp hc).2.2 hz1)
    · have hclamp : max 0 (min 1 z) = z := by
        rw [min_eq_right (le_of_lt (lt_of_not_ge hz1)),
          max_eq_right (le_of_lt (lt_of_not_ge hz0))]
      rw [hclamp] at hz
      exact breakpointsToUniformCells_outside hpw hz

/-- Every `(x, α, y)` logged in `(uniformQueryTrace i p).2` satisfies `y = uniformCakeVal.cutFn x α`
and has its clamped endpoints `max 0 (min 1 x)`, `max 0 (min 1 y)` in `(uniformQueryTrace i p).1`. -/
theorem uniformQueryTrace_spec {n : Nat} {Out : Type} (i : Fin n) (p : RWProtocol n Out) :
    (0 : ℚ) ∈ (uniformQueryTrace i p).1 ∧
    (1 : ℚ) ∈ (uniformQueryTrace i p).1 ∧
    (∀ z ∈ (uniformQueryTrace i p).1, 0 ≤ z ∧ z ≤ 1) ∧
    (∀ t ∈ (uniformQueryTrace i p).2,
      t.2.2 = uniformCakeVal.cutFn t.1 t.2.1 ∧
      max 0 (min 1 t.1) ∈ (uniformQueryTrace i p).1 ∧
      max 0 (min 1 t.2.2) ∈ (uniformQueryTrace i p).1) := by
  have hcl : ∀ w : ℚ, 0 ≤ max 0 (min 1 w) ∧ max 0 (min 1 w) ≤ 1 :=
    fun _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  induction p with
  | output _ =>
    refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, ?_, fun _ h => nomatch h⟩
    intro z hz; simp only [uniformQueryTrace, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> norm_num
  | query q next ih =>
    cases q with
    | eval j x y =>
      have ⟨h0, h1, hbnd, hlog⟩ := ih (rwAnswer (fun _ => uniformCakeVal) (.eval j x y))
      simp only [uniformQueryTrace]; by_cases hji : j = i
      · simp only [hji, ↓reduceIte]
        refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
          fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hcl x)
            (fun hz' => (List.mem_cons.mp hz').elim (fun h => h ▸ hcl y) (hbnd z)),
          fun t ht => let ⟨heq, hm1, hm2⟩ := hlog t ht
            ⟨heq, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm1),
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2)⟩⟩
      · simp only [hji, ↓reduceIte]; exact ⟨h0, h1, hbnd, hlog⟩
    | cut j x α =>
      have ⟨h0, h1, hbnd, hlog⟩ := ih (rwAnswer (fun _ => uniformCakeVal) (.cut j x α))
      simp only [uniformQueryTrace]; by_cases hji : j = i
      · simp only [hji, ↓reduceIte]
        refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
          fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hcl x)
            (fun hz' => (List.mem_cons.mp hz').elim (fun h => h ▸ hcl _) (hbnd z)),
          fun t ht => (List.mem_cons.mp ht).elim
            (fun h => h ▸ ⟨rfl, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩)
            (fun ht' => let ⟨heq, hm1, hm2⟩ := hlog t ht'
              ⟨heq, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm1),
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2)⟩)⟩
      · simp only [hji, ↓reduceIte]; exact ⟨h0, h1, hbnd, hlog⟩

/-- Replay invariance on `uniformQueryTrace`: if `vi.cdf z = uniformCakeVal.cdf z` whenever
`max 0 (min 1 z) ∈ (uniformQueryTrace i p).1` and `vi.cutFn t.1 t.2.1 = t.2.2` for all
`t ∈ (uniformQueryTrace i p).2`, then `p` outputs the exact same allocation when agent `i` is
replaced by `vi`. -/
theorem uniformQueryTrace_replay {n : Nat} {Out : Type} (i : Fin n) (p : RWProtocol n Out)
    (vi : CakeVal)
    (hcdf : ∀ z : ℚ, max 0 (min 1 z) ∈ (uniformQueryTrace i p).1 → vi.cdf z = uniformCakeVal.cdf z)
    (hcut : ∀ t ∈ (uniformQueryTrace i p).2, vi.cutFn t.1 t.2.1 = t.2.2) :
    p.run (Function.update (fun _ => uniformCakeVal) i vi) = p.run (fun _ => uniformCakeVal) := by
  induction p with
  | output out => rfl
  | query q next ih =>
    cases q with
    | eval j x y =>
      simp only [uniformQueryTrace] at hcdf hcut; by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hcdf hcut
        have hans : rwAnswer (Function.update (fun _ => uniformCakeVal) j vi) (.eval j x y) =
            rwAnswer (fun _ => uniformCakeVal) (.eval j x y) := by
          simp [rwAnswer, CakeVal.pieceVal, hcdf x List.mem_cons_self,
            hcdf y (List.mem_cons_of_mem _ List.mem_cons_self)]
        simp only [RWProtocol.run, hans]
        exact ih _ (fun z hz => hcdf z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) hcut
      · simp only [hji, ↓reduceIte] at hcdf hcut
        simp only [RWProtocol.run, rwAnswer, Function.update_of_ne hji]; exact ih _ hcdf hcut
    | cut j x α =>
      simp only [uniformQueryTrace] at hcdf hcut; by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hcdf hcut
        have hans : rwAnswer (Function.update (fun _ => uniformCakeVal) j vi) (.cut j x α) =
            rwAnswer (fun _ => uniformCakeVal) (.cut j x α) := by
          simpa [rwAnswer] using
            hcut (x, α, rwAnswer (fun _ => uniformCakeVal) (.cut j x α)) List.mem_cons_self
        simp only [RWProtocol.run, hans]
        exact ih _ (fun z hz => hcdf z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
          (fun t ht => hcut t (List.mem_cons_of_mem _ ht))
      · simp only [hji, ↓reduceIte] at hcdf hcut
        simp only [RWProtocol.run, rwAnswer, Function.update_of_ne hji]; exact ih _ hcdf hcut

/-- Helper: if `lookupCutOverride tbl x α = some y` and every entry `t ∈ tbl` has
`t.2.2 = uniformCakeVal.cutFn t.1 t.2.1`, then `y = uniformCakeVal.cutFn x α`. -/
theorem lookupCutOverride_eq_of_mem_uniform {tbl : List (ℚ × ℚ × ℚ)}
    (huni : ∀ t ∈ tbl, t.2.2 = uniformCakeVal.cutFn t.1 t.2.1)
    {x α : ℚ} (hmem : (x, α, uniformCakeVal.cutFn x α) ∈ tbl) :
    lookupCutOverride tbl x α = some (uniformCakeVal.cutFn x α) := by
  induction tbl with
  | nil => cases hmem
  | cons t ts ih =>
    rcases t with ⟨x', α', y'⟩
    simp only [lookupCutOverride]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩
      have hy := huni (x', α', y') List.mem_cons_self
      exact congrArg some hy
    · rcases List.mem_cons.mp hmem with hhead | htail
      · injection hhead with hx' hrest
        injection hrest with hα' _
        exact absurd ⟨hx'.symm, hα'.symm⟩ heq
      · exact ih (fun s hs => huni s (List.mem_cons_of_mem _ hs)) htail

/-- **Procaccia Split-Cell Envy-Injection Lemma (`procaccia_split_cell_envy`):**
On a complete envy-free protocol `p`, let `A = p.run (fun _ => uniformCakeVal)` and let `cs` be the
uniform breakpoint partition from `uniformQueryTrace i p`. Then NO cell `c ∈ cs` can strictly
partially overlap `A.pieces j` for any `j ≠ i`. -/
theorem procaccia_split_cell_envy {n : Nat} (p : RWProtocol n (Allocation n))
    (hef : ∀ v : Fin n → CakeVal, IsEnvyFree v (p.run v))
    (i j : Fin n) (hji : j ≠ i) :
    let pts := sortUnique (uniformQueryTrace i p).1
    let cs := breakpointsToUniformCells pts
    let A := p.run (fun _ => uniformCakeVal)
    ∀ c ∈ cs, 0 < overlapLen (c.l, c.r) (A.pieces j) →
      overlapLen (c.l, c.r) (A.pieces j) = c.r - c.l := by
  intro pts cs A c hc hpos
  have ⟨h0tr, h1tr, hbndtr, hlogtr⟩ := uniformQueryTrace_spec i p
  have h0pts : (0 : ℚ) ∈ pts := mem_sortUnique.mpr h0tr
  have h1pts : (1 : ℚ) ∈ pts := mem_sortUnique.mpr h1tr
  have hbndpts : ∀ z ∈ pts, 0 ≤ z ∧ z ≤ 1 := fun z hz => hbndtr z (mem_sortUnique.mp hz)
  have hlt_pw : pts.Pairwise (· < ·) := pairwise_lt_sortUnique _
  have ⟨hp_cs, hw_cs, hm_cs⟩ := breakpointsToUniformCells_part_and_mass hlt_pw hbndpts h0pts h1pts
  have huni_cs : ∀ d ∈ cs, d.w = d.r - d.l := breakpointsToUniformCells_uniform pts
  have hc_bd := plCellsPartition_mem_bounds hp_cs hc
  have hle_len : overlapLen (c.l, c.r) (A.pieces j) ≤ c.r - c.l :=
    overlapLen_le_len_of_pairwise_disjoint ⟨hc_bd.1, le_of_lt hc_bd.2.1, hc_bd.2.2⟩
      (A.valid j) (A.disjoint_self j)
  by_contra hne
  have hlt_len : overlapLen (c.l, c.r) (A.pieces j) < c.r - c.l := lt_of_le_of_ne hle_len hne
  let L_in := overlapLen (c.l, c.r) (A.pieces j)
  let L_out := (c.r - c.l) - L_in
  have hboost := procacciaBoostCell_spec (huni_cs c hc) hc_bd.2.1 (A.valid j) (A.disjoint_self j)
    (A.valid i) (A.disjoint_agents i j hji.symm) hpos hlt_len
  let ref : PLCell → List PLCell := fun d =>
    if d.l = c.l ∧ d.r = c.r then procacciaBoostCell c (A.pieces j) L_in L_out else [d]
  have href : ∀ d ∈ cs, CellRefines d (ref d) := by
    intro d hd
    dsimp only [ref]
    split_ifs with heq
    · have hdw : d.w = c.w := by rw [huni_cs d hd, huni_cs c hc, heq.1, heq.2]
      exact ⟨by rw [heq.1, heq.2]; exact hboost.1.part, by rw [hdw]; exact hboost.1.mass,
        hboost.1.nonneg⟩
    · have hbd := plCellsPartition_mem_bounds hp_cs hd
      exact ⟨⟨rfl, hbd.2.1, rfl⟩, by simp [plCellsMass],
        fun e he => by simp only [List.mem_singleton] at he; rw [he]; exact hw_cs d hd⟩
  let cs' := refineCells ref cs
  have hp' : PLCellsPartition 0 1 cs' := refineCells_part hp_cs href
  have hw' : ∀ d ∈ cs', 0 ≤ d.w := refineCells_nonneg href
  have hm' : plCellsMass cs' = 1 := by rw [refineCells_mass href, hm_cs]
  have hcdf_out : ∀ z : ℚ, max 0 (min 1 z) ∈ (uniformQueryTrace i p).1 →
      plCdfAux z cs' = uniformCakeVal.cdf z := by
    intro z hz
    have hout := breakpointsToUniformCells_outside_clamped hlt_pw hbndpts h0pts h1pts
      (mem_sortUnique.mpr hz)
    rw [refineCells_cdf_outside hp_cs href hout, plCdfAux_uniform hp_cs huni_cs]
    simp [uniformCakeVal]
  let vbase := plCellsToCakeVal cs' hp' hw' hm'
  let tbl := (uniformQueryTrace i p).2
  let vi' : CakeVal := vbase.withCutOverrides tbl (fun t ht => by
    obtain ⟨hteq, hm1, hm2⟩ := hlogtr t ht
    intro hx0 hx1 hα0 hsum
    have hc1 : vbase.cdf t.1 = uniformCakeVal.cdf t.1 := hcdf_out t.1 hm1
    have hc2 : vbase.cdf t.2.2 = uniformCakeVal.cdf t.2.2 := hcdf_out t.2.2 hm2
    have hsum' : uniformCakeVal.cdf t.1 + t.2.1 ≤ 1 := by rwa [← hc1]
    have hspec := uniformCakeVal.cutFn_spec t.1 t.2.1 hx0 hx1 hα0 hsum'
    rw [← hteq] at hspec
    exact ⟨hspec.1, hspec.2.1, by rw [hc1, hc2]; exact hspec.2.2⟩)
  have hvi_cut : ∀ t ∈ tbl, vi'.cutFn t.1 t.2.1 = t.2.2 := by
    intro t ht
    obtain ⟨hteq, _, _⟩ := hlogtr t ht
    have hmem' : (t.1, t.2.1, uniformCakeVal.cutFn t.1 t.2.1) ∈ tbl := by
      rw [← hteq]; exact ht
    have hlook := lookupCutOverride_eq_of_mem_uniform (fun s hs => (hlogtr s hs).1) hmem'
    dsimp only [vi', CakeVal.withCutOverrides]
    rw [hlook, hteq]
  have hrun_eq : p.run (Function.update (fun _ => uniformCakeVal) i vi') = A :=
    uniformQueryTrace_replay i p vi' hcdf_out hvi_cut
  -- Compute `vi'.allocVal` of `A.pieces j` vs `A.pieces i` cell-by-cell:
  have hval_decomp : ∀ (ps : List CakeInterval), (∀ I ∈ ps, I.Valid) →
      vi'.allocVal ps = (cs.map fun d =>
        (ps.map fun I => plCdfAux I.2 (ref d) - plCdfAux I.1 (ref d)).sum).sum := by
    intro ps hps
    have h1 : vi'.allocVal ps = (ps.map fun I =>
        (cs.map fun d => plCdfAux I.2 (ref d) - plCdfAux I.1 (ref d)).sum).sum := by
      dsimp only [CakeVal.allocVal]
      congr 1
      apply List.map_congr_left
      intro I hI
      have hIv := hps I hI
      simp only [CakeVal.pieceVal, hIv.2.1, ↓reduceIte]
      exact refineCells_diff_sum hp_cs href hIv.2.1
    rw [h1, list_sum_swap]
  have hsingle_unif : ∀ (d : PLCell) (hd : d ∈ cs) (ps : List CakeInterval), (∀ I ∈ ps, I.Valid) →
      (ps.map fun I => plCdfAux I.2 [d] - plCdfAux I.1 [d]).sum = overlapLen (d.l, d.r) ps := by
    intro d hd ps hps
    dsimp only [overlapLen]
    congr 1
    apply List.map_congr_left
    intro I hI
    have hIv := hps I hI
    have hbd := plCellsPartition_mem_bounds hp_cs hd
    have hdw := huni_cs d hd
    have h1 : PLCellsPartition d.l d.r [d] := ⟨rfl, hbd.2.1, rfl⟩
    have hu1 : ∀ e ∈ ([d] : List PLCell), e.w = e.r - e.l := fun e he => by
      simp only [List.mem_singleton] at he; rw [he]; exact hdw
    rw [plCdfAux_uniform h1 hu1, plCdfAux_uniform h1 hu1,
      CakeInterval.interLen_eq_sub (le_of_lt hbd.2.1) hIv]
    have hmx : ∀ z : ℚ, max 0 (min d.r z - d.l) = max d.l (min d.r z) - d.l := by
      intro z
      by_cases h : d.l ≤ min d.r z
      · rw [max_eq_right h, max_eq_right (by linarith)]
      · rw [max_eq_left (le_of_lt (lt_of_not_ge h)), max_eq_left (by linarith)]; ring
    rw [hmx I.2, hmx I.1]; ring
  -- Distinct cells in `cs` have distinct left endpoints (from `PLCellsPartition`):
  have hcs_nodup_l : ∀ (a : ℚ) (L : List PLCell), PLCellsPartition a 1 L →
      ∀ c0 ∈ L, ((L.map fun d => if d.l = c0.l ∧ d.r = c0.r then (1 : ℚ) else 0).sum) = 1 := by
    intro a L
    induction L generalizing a with
    | nil => intro _ c0 hc0; cases hc0
    | cons d ds ih =>
      intro hpL c0 hc0
      rcases hpL with ⟨hdl, hdlt, hds⟩
      rcases List.mem_cons.mp hc0 with rfl | hmem
      · have hnone : ∀ e ∈ ds, ¬ (e.l = c0.l ∧ e.r = c0.r) := by
          intro e he ⟨he1, _⟩
          have hbe := plCellsPartition_mem_bounds hds he
          linarith
        have hzero : (ds.map fun e => if e.l = c0.l ∧ e.r = c0.r then (1 : ℚ) else 0).sum = 0 := by
          rw [List.map_congr_left (g := fun _ => (0 : ℚ))
            (fun e he => by simp only [hnone e he, ↓reduceIte])]
          simp
        simp only [List.map_cons, List.sum_cons, and_self, ↓reduceIte, hzero, add_zero]
      · have hbe := plCellsPartition_mem_bounds hds hmem
        have hne_d : ¬ (d.l = c0.l ∧ d.r = c0.r) := fun ⟨h1, _⟩ => by linarith
        simp only [List.map_cons, List.sum_cons, hne_d, ↓reduceIte, zero_add]
        exact ih d.r hds c0 hmem
  have hval_j : vi'.allocVal (A.pieces j) = intervalsLen (A.pieces j) + L_out / 2 := by
    rw [hval_decomp (A.pieces j) (A.valid j)]
    have hpt : (cs.map fun d =>
        (A.pieces j |>.map fun I => plCdfAux I.2 (ref d) - plCdfAux I.1 (ref d)).sum) =
        (cs.map fun d => overlapLen (d.l, d.r) (A.pieces j) +
          if d.l = c.l ∧ d.r = c.r then L_out / 2 else 0) := by
      apply List.map_congr_left
      intro d hd
      dsimp only [ref]
      split_ifs with heq
      · rw [hboost.2.1, heq.1, heq.2]
      · rw [hsingle_unif d hd (A.pieces j) (A.valid j), add_zero]
    rw [hpt]
    have hsplit_sum : ∀ (L : List PLCell),
        (L.map fun d => overlapLen (d.l, d.r) (A.pieces j) +
          if d.l = c.l ∧ d.r = c.r then L_out / 2 else 0).sum =
        (L.map fun d => overlapLen (d.l, d.r) (A.pieces j)).sum +
        (L_out / 2) * (L.map fun d => if d.l = c.l ∧ d.r = c.r then (1 : ℚ) else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        split_ifs <;> ring
    rw [hsplit_sum cs, sum_overlapLen_partition hp_cs (A.valid j), hcs_nodup_l 0 cs hp_cs c hc,
      mul_one]
  have hval_i : vi'.allocVal (A.pieces i) ≤ intervalsLen (A.pieces i) := by
    rw [hval_decomp (A.pieces i) (A.valid i), ← sum_overlapLen_partition hp_cs (A.valid i)]
    apply list_map_sum_le
    intro d hd
    dsimp only [ref]
    split_ifs with heq
    · rw [heq.1, heq.2]; exact hboost.2.2
    · exact le_of_eq (hsingle_unif d hd (A.pieces i) (A.valid i))
  -- Compare `intervalsLen (A.pieces j)` and `intervalsLen (A.pieces i)` (both equal `1 / n`):
  have hlen_eq : intervalsLen (A.pieces j) = intervalsLen (A.pieces i) := by
    have h1 := hef (fun _ => uniformCakeVal) i j
    have h2 := hef (fun _ => uniformCakeVal) j i
    rw [uniformCakeVal_allocVal (A.valid i), uniformCakeVal_allocVal (A.valid j)] at h1 h2
    exact le_antisymm h1 h2
  have hef' := hef (Function.update (fun _ => uniformCakeVal) i vi') i j
  rw [hrun_eq, Function.update_self] at hef'
  have hLout_pos : 0 < L_out := by dsimp only [L_out, L_in]; linarith
  linarith

/-- Pigeonhole helper: any injective map `f : Fin n → α` landing in a list `L` forces
`n ≤ L.length`. -/
theorem fin_card_le_list_length_of_inj {n : Nat} {α : Type} [DecidableEq α]
    (f : Fin n → α) (L : List α) (hmem : ∀ k, f k ∈ L) (hinj : Function.Injective f) :
    n ≤ L.length := by
  let S : Finset α := L.foldr insert ∅
  have hScard : S.card ≤ L.length := by
    dsimp only [S]
    clear hmem hinj f
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, List.length_cons]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih)
  have hSmem : ∀ a ∈ L, a ∈ S := by
    intro a ha
    dsimp only [S]
    clear hScard hmem hinj f
    induction L with
    | nil => cases ha
    | cons x xs ih =>
      simp only [List.foldr_cons, Finset.mem_insert]
      rcases List.mem_cons.mp ha with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (ih hr)
  have hcard : (Finset.univ.image f).card ≤ S.card :=
    Finset.card_le_card (fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
      exact hSmem (f k) (hmem k))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact le_trans hcard hScard

/-- **Procaccia ('09/'13/'16) `Ω(n²)` Envy-Free Query Lower Bound (`procaccia_envy_free_rw_lb`):**
For every `n ≥ 2` and every Robertson–Webb protocol `p : RWProtocol n (Allocation n)` that outputs
a complete envy-free allocation (even allowing non-contiguous pieces) on every profile, the
uniform profile `fun _ => uniformCakeVal` forces `n * (n - 1) ≤ 2 * p.queriesUsed (fun _ => uniformCakeVal)`. -/
theorem procaccia_envy_free_rw_lb {n : Nat} (hn : 2 ≤ n)
    (p : RWProtocol n (Allocation n))
    (hcomp : (p.run (fun _ => uniformCakeVal)).IsComplete)
    (hef : ∀ v : Fin n → CakeVal, IsEnvyFree v (p.run v)) :
    n * (n - 1) ≤ 2 * p.queriesUsed (fun _ => uniformCakeVal) := by
  let u : Fin n → CakeVal := fun _ => uniformCakeVal
  let A := p.run u
  have hagent_lb : ∀ i : Fin n, n - 1 ≤ 2 * p.agentQueriesUsed i u := by
    intro i
    let pts := sortUnique (uniformQueryTrace i p).1
    let cs := breakpointsToUniformCells pts
    have ⟨h0tr, h1tr, hbndtr, _⟩ := uniformQueryTrace_spec i p
    have hlt_pw : pts.Pairwise (· < ·) := pairwise_lt_sortUnique _
    have ⟨hp_cs, _, _⟩ := breakpointsToUniformCells_part_and_mass hlt_pw
      (fun z hz => hbndtr z (mem_sortUnique.mp hz)) (mem_sortUnique.mpr h0tr) (mem_sortUnique.mpr h1tr)
    have hlen_pos : ∀ k : Fin n, 0 < intervalsLen (A.pieces k) := fun k => by
      have hmul := uniform_envyFree_complete_len A hcomp (hef u) k
      have hn_pos : (0 : ℚ) < n := by positivity
      nlinarith
    have hex_cell : ∀ k : Fin n, ∃ c ∈ cs, 0 < overlapLen (c.l, c.r) (A.pieces k) := fun k => by
      by_contra hnone; push Not at hnone
      have hsum_le : (cs.map fun c => overlapLen (c.l, c.r) (A.pieces k)).sum ≤ 0 := by
        simpa using list_map_sum_le cs (fun c => overlapLen (c.l, c.r) (A.pieces k)) (fun _ => (0 : ℚ)) hnone
      rw [sum_overlapLen_partition hp_cs (A.valid k)] at hsum_le; linarith [hlen_pos k]
    classical
    let f : Fin n → PLCell := fun k => Classical.choose (hex_cell k)
    have hf_mem : ∀ k : Fin n, f k ∈ cs := fun k => (Classical.choose_spec (hex_cell k)).1
    have hf_pos : ∀ k : Fin n, 0 < overlapLen ((f k).l, (f k).r) (A.pieces k) :=
      fun k => (Classical.choose_spec (hex_cell k)).2
    have hf_full : ∀ j : Fin n, j ≠ i → overlapLen ((f j).l, (f j).r) (A.pieces j) = (f j).r - (f j).l :=
      fun j hji => procaccia_split_cell_envy p hef i j hji (f j) (hf_mem j) (hf_pos j)
    have hf_inj : Function.Injective f := fun j k hjk => by
      by_contra hne
      have hdisj_sum : overlapLen ((f j).l, (f j).r) (A.pieces j) +
          overlapLen ((f j).l, (f j).r) (A.pieces k) ≤ (f j).r - (f j).l := by
        have hbd := plCellsPartition_mem_bounds hp_cs (hf_mem j)
        have hpw_app : (A.pieces j ++ A.pieces k).Pairwise CakeInterval.Disjoint :=
          List.pairwise_append.mpr ⟨A.disjoint_self j, A.disjoint_self k,
            fun I hI J hJ => A.disjoint_agents j k hne I hI J hJ⟩
        have hval_app : ∀ I ∈ A.pieces j ++ A.pieces k, I.Valid := fun I hI =>
          (List.mem_append.mp hI).elim (A.valid j I) (A.valid k I)
        simpa [overlapLen, List.map_append, List.sum_append, CakeInterval.len] using
          overlapLen_le_len_of_pairwise_disjoint (C := ((f j).l, (f j).r))
            ⟨hbd.1, le_of_lt hbd.2.1, hbd.2.2⟩ hval_app hpw_app
      by_cases hji : j = i
      · have hfk := hf_full k (fun h => hne (hji.trans h.symm)); rw [← hjk] at hfk; linarith [hf_pos j]
      · have hfj := hf_full j hji; have hfk := hf_pos k; rw [← hjk] at hfk; linarith
    have hn_le_cs : n ≤ cs.length := fin_card_le_list_length_of_inj f cs hf_mem hf_inj
    have hcs_le : cs.length ≤ 2 * p.agentQueriesUsed i u + 1 := by
      have h1 : cs.length ≤ pts.length - 1 := breakpointsToUniformCells_length_le pts
      have h2 : pts.length ≤ (uniformQueryTrace i p).1.length := length_sortUnique_le _
      have h3 : (uniformQueryTrace i p).1.length ≤ 2 * p.agentQueriesUsed i u + 2 :=
        uniformQueryTrace_length_le i p
      omega
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hagent_lb i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
    p.sum_agentQueriesUsed u] at hsum
  exact hsum

/-! ## Section 4: Concrete Adversarial-Oracle Witnesses & Negative Controls -/

/-- **Negative Control (Free Disposal):** Without completeness, the `0`-query protocol that assigns
every agent the empty bundle `[]` is trivially envy-free on every valuation profile. This proves
that completeness is essential for Procaccia's `Ω(n²)` envy-free lower bound. -/
def freeDisposalEmptyProtocol (n : Nat) : RWProtocol n (Allocation n) :=
  .output {
    pieces := fun _ => []
    valid := fun _ _ h => nomatch h
    disjoint_agents := fun _ _ _ _ h => nomatch h
    disjoint_self := fun _ => List.Pairwise.nil
  }

/-- `freeDisposalEmptyProtocol` uses `0` Robertson–Webb queries and is exact envy-free on every
valuation profile. -/
theorem freeDisposalEmptyProtocol_zero_queries_envyFree (n : Nat) (v : Fin n → CakeVal) :
    (freeDisposalEmptyProtocol n).queriesUsed v = 0 ∧
    IsEnvyFree v ((freeDisposalEmptyProtocol n).run v) := by
  refine ⟨rfl, fun i j => ?_⟩
  simp [freeDisposalEmptyProtocol, RWProtocol.run, CakeVal.allocVal]

/-- **Concrete `n = 4` Edmonds–Pruhs Threshold:** Every proportional Robertson–Webb protocol for
`4` agents admits a profile requiring at least `3` queries (`3 * 4 * log_4 4 = 12 ≤ 4 * q`). -/
theorem edmonds_pruhs_n4_concrete_threshold (p : RWProtocol 4 (Allocation 4))
    (hprop : ∀ v : Fin 4 → CakeVal, IsProportional v (p.run v)) :
    ∃ v : Fin 4 → CakeVal, 3 ≤ p.queriesUsed v := by
  obtain ⟨v, hlb⟩ := edmonds_pruhs_proportional_rw_lb (le_refl 4) p hprop
  have hlog : Nat.log 4 4 = 1 := by decide
  rw [hlog] at hlb
  exact ⟨v, by omega⟩

/-- **Concrete `n = 3` Procaccia Threshold:** Every complete envy-free Robertson–Webb protocol for
`3` agents requires at least `3` queries on the uniform valuation profile (`3 * 2 ≤ 2 * q`). -/
theorem procaccia_n3_concrete_threshold (p : RWProtocol 3 (Allocation 3))
    (hcomp : (p.run (fun _ => uniformCakeVal)).IsComplete)
    (hef : ∀ v : Fin 3 → CakeVal, IsEnvyFree v (p.run v)) :
    3 ≤ p.queriesUsed (fun _ => uniformCakeVal) := by
  have hlb := procaccia_envy_free_rw_lb (by decide : 2 ≤ 3) p hcomp hef
  omega

/-- **Concrete `n = 3` Split-Cell Envy Witness:** When a single uniform cell `[0, 1]` is straddled
by agent `j`'s piece `[(0, 1/3)]` and agent `i`'s piece `[(1/3, 2/3)]`, `procacciaBoostCell`
preserves total mass `1` on `[0, 1]` while raising agent `i`'s valuation of `j`'s piece to `2/3`
and keeping agent `i`'s own piece at `≤ 1/3` (strict envy of at least `1/3`). -/
theorem procaccia_n3_split_cell_envy_witness :
    let c : PLCell := ⟨0, 1, 1⟩
    let psJ : List CakeInterval := [(0, 1 / 3)]
    let psI : List CakeInterval := [(1 / 3, 2 / 3)]
    let L_in := overlapLen (c.l, c.r) psJ
    let L_out := (c.r - c.l) - L_in
    let sub := procacciaBoostCell c psJ L_in L_out
    CellRefines c sub ∧
    (psJ.map (fun J => plCdfAux J.2 sub - plCdfAux J.1 sub)).sum = 2 / 3 ∧
    (psI.map (fun I => plCdfAux I.2 sub - plCdfAux I.1 sub)).sum ≤ 1 / 3 := by
  let c : PLCell := ⟨0, 1, 1⟩
  let psJ : List CakeInterval := [(0, 1 / 3)]
  let psI : List CakeInterval := [(1 / 3, 2 / 3)]
  have hLin : overlapLen (c.l, c.r) psJ = 1 / 3 := by
    simp [c, psJ, overlapLen, CakeInterval.interLen, CakeInterval.inter, CakeInterval.len]
    norm_num
  have hIov : overlapLen (c.l, c.r) psI = 1 / 3 := by
    simp [c, psI, overlapLen, CakeInterval.interLen, CakeInterval.inter, CakeInterval.len]
    norm_num
  have hspec := procacciaBoostCell_spec (c := c) (by norm_num) (by norm_num)
    (psJ := psJ) (psI := psI)
    (fun J hJ => by simp only [psJ, List.mem_singleton] at hJ; rw [hJ]; norm_num [CakeInterval.Valid])
    (List.pairwise_singleton _ _)
    (fun I hI => by simp only [psI, List.mem_singleton] at hI; rw [hI]; norm_num [CakeInterval.Valid])
    (fun I hI J hJ => by
      simp only [psI, psJ, List.mem_singleton] at hI hJ
      rw [hI, hJ]; exact Or.inr (le_refl (1 / 3)))
    (by rw [hLin]; norm_num) (by rw [hLin]; norm_num [c])
  refine ⟨hspec.1, ?_, ?_⟩
  · have h2 := hspec.2.1
    change (psJ.map (fun J => plCdfAux J.2 (procacciaBoostCell c psJ (overlapLen (c.l, c.r) psJ)
        ((c.r - c.l) - overlapLen (c.l, c.r) psJ)) -
      plCdfAux J.1 (procacciaBoostCell c psJ (overlapLen (c.l, c.r) psJ)
        ((c.r - c.l) - overlapLen (c.l, c.r) psJ)))).sum = 2 / 3
    rw [h2, hLin]
    norm_num [c]
  · have h3 := hspec.2.2
    rw [hIov] at h3
    exact h3

end PNP.CakeCuttingQueryLBsCore
