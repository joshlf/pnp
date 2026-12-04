/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cook74PathSystemCore
import Mathlib.Data.Nat.Log

/-!
# Cook (1974) Pyramid Pebbling Lower Bound and Space-Hierarchy Contrast

This module proves Theorem 2 of Stephen A. Cook (1974), *"An observation on time-storage
trade off"* (*J. Comput. System Sci.* 9(3):308–316, `doi:10.1016/s0022-0000(74)80046-2`),
establishing the exact black-pebble (marking-game) space complexity of the height-`h` pyramid
path system and contrasting it against complete binary trees and linear chains:

1. **Cook's Exact Pyramid Pebbling Lower Bound (`cook74_pyramid_pebble_exact_lb`):**
   Every valid `MarkingStrategy (pyramidPS h)` that pebbles the apex uses at least `h + 1`
   pebbles (`h + 1 ≤ strat.pebSpace`), matching `pyramidPS_upper_bound` with zero gap even
   when pebble sliding (`slideLeft` / `slideRight`) is allowed. The proof tracks open
   source-to-apex paths: at the first step `t + 1` where all open paths vanish, the transition
   must be `placeSource` on the bottom node of an open path `π` at step `t`, and the `h`
   canonical diagonal detour rays off `π` are pairwise vertex-disjoint and disjoint from `π`,
   forcing `h` additional pebbles in `cfg (t + 1)` for a total of at least `h + 1`.
2. **Complete Binary Tree Path System (`completeBinTree h`):**
   `2 ^ (h + 1) - 1` nodes, exact minimum marking-game space `h + 1 = Θ(log n)`
   (`completeBinTree_exact_min_space`), proved via subtree projection and the last-empty-subtree
   argument.
3. **Linear Chain Path System (`chainPS m`):**
   `m + 1` nodes, exact minimum marking-game space `1 = O(1)` (`chainPS_exact_min_space`).
4. **Exact Minimum-Space Hierarchy & Polylog Separation (`cook74_pyramid_exact_min_space`):**
   Unites the `Θ(√n)` pyramid, `Θ(log n)` binary tree, and `O(1)` chain space bounds and
   proves that `h + 1` on `pyramidPS h` asymptotically exceeds `C * (Nat.log 2 (pyramidSize h) + 1) ^ k`
   for every constant `C` and polylogarithmic exponent `k`.
-/

namespace PNP

namespace Cook74PyramidPebbleLowerBoundCore

open Cook74PathSystemCore

/-! ## Section 1: Exact Minimum Pebble Space Predicate and Stutter Compression -/

/-- `HasMinPebbleSpace P s` asserts that `P` is solvable in the marking game with at most `s`
pebbles (`MarkingGame P s`) and that *every* target-pebbling marking strategy uses at least `s`
pebbles. -/
def HasMinPebbleSpace {n : Nat} (P : PathSystem n) (s : Nat) : Prop :=
  MarkingGame P s ∧ ∀ strat : MarkingStrategy P, PebblesTarget P strat → s ≤ strat.pebSpace

/-- Helper: given a stuttering trace (`MarkingStep P (cfg t) (cfg (t + 1)) ∨ cfg (t + 1) = cfg t`)
starting from `∅`, produce a genuine `MarkingStrategy P` reaching the same final configuration
without increasing peak pebble count. -/
private theorem compressStutter {n : Nat} {P : PathSystem n} :
    ∀ (L : Nat) (f : Nat → Finset (Fin n)),
      f 0 = ∅ →
      (∀ t < L, MarkingStep P (f t) (f (t + 1)) ∨ f (t + 1) = f t) →
      ∃ seg : MarkingSeg P ∅ (f L),
        seg.pebSpace ≤ (Finset.range (L + 1)).sup (fun t => (f t).card) := by
  intro L
  induction L with
  | zero =>
    intro f h0 _
    refine ⟨(MarkingSeg.refl P ∅).cast rfl h0.symm, ?_⟩
    rw [MarkingSeg.cast_pebSpace, MarkingSeg.pebSpace_le_iff]
    intro t ht
    have hcard : ((MarkingSeg.refl P ∅).cfg t).card = 0 := by simp [MarkingSeg.refl]
    rw [hcard]
    exact Nat.zero_le _
  | succ L ih =>
    intro f h0 hsteps
    obtain ⟨seg, hseg⟩ := ih f h0 (fun t ht => hsteps t (Nat.lt_succ_of_lt ht))
    have hsup_mono :
        (Finset.range (L + 1)).sup (fun t => (f t).card) ≤
        (Finset.range (L + 2)).sup (fun t => (f t).card) := by
      apply Finset.sup_mono
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    rcases hsteps L (Nat.lt_succ_self L) with hstep | heq
    · refine ⟨seg.trans (MarkingSeg.single hstep), ?_⟩
      apply MarkingSeg.trans_pebSpace_le
      · exact le_trans hseg hsup_mono
      · apply MarkingSeg.single_pebSpace_le
        · exact Finset.le_sup (f := fun t => (f t).card) (Finset.mem_range.mpr (by omega))
        · exact Finset.le_sup (f := fun t => (f t).card) (Finset.mem_range.mpr (by omega))
    · refine ⟨seg.cast rfl heq.symm, ?_⟩
      rw [MarkingSeg.cast_pebSpace]
      exact le_trans hseg hsup_mono

/-! ## Section 2: Cook's Exact Pyramid Pebbling Lower Bound (`h + 1` Pebbles) -/

/-- Column coordinate at row `r` along a top-down binary path `π : Fin h → Bool`
(`false` = step down-left, `true` = step down-right). -/
def pathCol {h : Nat} (π : Fin h → Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => pathCol π r + if hr : r < h then (if π ⟨r, hr⟩ then 1 else 0) else 0

/-- Along any pyramid path, the column index never exceeds the row index. -/
theorem pathCol_le {h : Nat} (π : Fin h → Bool) (r : Nat) :
    pathCol π r ≤ r := by
  induction r with
  | zero => exact le_refl 0
  | succ r ih =>
    dsimp only [pathCol]
    split_ifs <;> omega

/-- `pathCol π r` is weakly increasing in `r`. -/
theorem pathCol_mono {h : Nat} (π : Fin h → Bool) {r₁ r₂ : Nat} (h12 : r₁ ≤ r₂) :
    pathCol π r₁ ≤ pathCol π r₂ := by
  induction h12 with
  | refl => exact le_refl _
  | @step m _ ih =>
    dsimp only [pathCol]
    split_ifs <;> omega

/-- `r - pathCol π r` (the diagonal index) is weakly increasing in `r`. -/
theorem row_sub_pathCol_mono {h : Nat} (π : Fin h → Bool) {r₁ r₂ : Nat} (h12 : r₁ ≤ r₂) :
    r₁ - pathCol π r₁ ≤ r₂ - pathCol π r₂ := by
  induction h12 with
  | refl => exact le_refl _
  | @step m _ ih =>
    have hle := pathCol_le π m
    dsimp only [pathCol]
    split_ifs <;> omega

/-- One-step recurrence for `pathCol` when `r < h`. -/
theorem pathCol_succ_of_lt {h : Nat} (π : Fin h → Bool) (r : Fin h) :
    pathCol π (r.val + 1) = pathCol π r.val + if π r then 1 else 0 := by
  dsimp only [pathCol]
  simp only [r.isLt, ↓reduceDIte]

/-- The vertex of `pyramidPS h` visited by path `π` at row `r ≤ h`. -/
def pathNode (h : Nat) (π : Fin h → Bool) (r : Nat) (hr : r ≤ h) : Fin (pyramidSize h) :=
  pyrNode h r (pathCol π r) hr (pathCol_le π r)

/-- At row `0`, every pyramid path starts at `pyrApex h`. -/
theorem pathNode_zero {h : Nat} (π : Fin h → Bool) :
    pathNode h π 0 (Nat.zero_le h) = pyrApex h := rfl

/-- Decoded coordinates of `pathNode h π r hr`. -/
theorem pyrCoord_pathNode {h : Nat} (π : Fin h → Bool) (r : Nat) (hr : r ≤ h) :
    pyrCoord (pathNode h π r hr).val = (r, pathCol π r) :=
  pyrCoord_pyrNode h r (pathCol π r) hr (pathCol_le π r)

/-- A pyramid path `π` is open in configuration `C` if none of its vertices is pebbled in `C`. -/
def IsOpenPath {h : Nat} (C : Finset (Fin (pyramidSize h))) (π : Fin h → Bool) : Prop :=
  ∀ r (hr : r ≤ h), pathNode h π r hr ∉ C

/-- A configuration `C` leaves some source-to-apex path open. -/
def HasOpenPath {h : Nat} (C : Finset (Fin (pyramidSize h))) : Prop :=
  ∃ π : Fin h → Bool, IsOpenPath C π

/-- Every non-source marking step (`placeRule`, `slideLeft`, `slideRight`, `remove`) preserves
every open path of `pyramidPS h`. -/
theorem openPath_of_nonSource_step {h : Nat} {C C' : Finset (Fin (pyramidSize h))}
    {π : Fin h → Bool} (hopen : IsOpenPath C π) (hstep : MarkingStep (pyramidPS h) C C')
    (hnotSrc : ¬ ∃ s ∈ (pyramidPS h).S, C' = insert s C) :
    IsOpenPath C' π := by
  have hRuleAvoid : ∀ {u v w : Fin (pyramidSize h)},
      u ∈ C → v ∈ C → (pyramidPS h).R u v w = true →
      ∀ r (hr : r ≤ h), pathNode h π r hr ≠ w := by
    intro u v w hu hv hR r hr heq
    rw [pyramidPS_R_iff] at hR
    have hcw : pyrCoord w.val = (r, pathCol π r) := by
      rw [← heq, pyrCoord_pathNode]
    rw [hcw] at hR
    dsimp only at hR
    have hu_row : (pyrCoord u.val).1 ≤ h := pyrCoord_row_le u
    have hr1 : r + 1 ≤ h := by omega
    have hrlt : r < h := Nat.lt_of_succ_le hr1
    have hchild : pathNode h π (r + 1) hr1 = u ∨ pathNode h π (r + 1) hr1 = v := by
      cases hbit : π ⟨r, hrlt⟩ with
      | false =>
        left
        apply Fin.ext
        rw [← triNum_pyrCoord (pathNode h π (r + 1) hr1).val, ← triNum_pyrCoord u.val,
          pyrCoord_pathNode]
        have hstep_col := pathCol_succ_of_lt π ⟨r, hrlt⟩
        rw [hbit] at hstep_col
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep_col
        dsimp only
        rw [hstep_col, hR.1, hR.2.1]
      | true =>
        right
        apply Fin.ext
        rw [← triNum_pyrCoord (pathNode h π (r + 1) hr1).val, ← triNum_pyrCoord v.val,
          pyrCoord_pathNode]
        have hstep_col := pathCol_succ_of_lt π ⟨r, hrlt⟩
        rw [hbit] at hstep_col
        simp only [↓reduceIte] at hstep_col
        dsimp only
        rw [hstep_col, hR.2.2.1, hR.2.2.2]
    rcases hchild with hcu | hcv
    · exact hopen (r + 1) hr1 (hcu ▸ hu)
    · exact hopen (r + 1) hr1 (hcv ▸ hv)
  cases hstep with
  | @placeSource s hs =>
    exact absurd ⟨s, hs, rfl⟩ hnotSrc
  | @placeRule u v w hu hv hR =>
    intro r hr hmem
    rcases Finset.mem_insert.mp hmem with heq | hC
    · exact hRuleAvoid hu hv hR r hr heq
    · exact hopen r hr hC
  | @slideLeft u v w hu hv hR =>
    intro r hr hmem
    rcases Finset.mem_insert.mp hmem with heq | hC
    · exact hRuleAvoid hu hv hR r hr heq
    · exact hopen r hr (Finset.mem_of_mem_erase hC)
  | @slideRight u v w hu hv hR =>
    intro r hr hmem
    rcases Finset.mem_insert.mp hmem with heq | hC
    · exact hRuleAvoid hu hv hR r hr heq
    · exact hopen r hr (Finset.mem_of_mem_erase hC)
  | remove x =>
    intro r hr hmem
    exact hopen r hr (Finset.mem_of_mem_erase hmem)

/-- Canonical detour path branching off `π` at row `r : Fin h`: follows `π` down to row `r`,
then flips the branch direction `!(π r)` and continues straight along that diagonal to row `h`. -/
def detourPath {h : Nat} (π : Fin h → Bool) (r : Fin h) : Fin h → Bool :=
  fun i => if i.val < r.val then π i else !(π r)

/-- For every row `j ≤ r`, `detourPath π r` agrees in column with `π`. -/
theorem pathCol_detourPath_le {h : Nat} (π : Fin h → Bool) (r : Fin h) :
    ∀ j : Nat, j ≤ r.val → pathCol (detourPath π r) j = pathCol π j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hjr
    have hlt : j < r.val := by omega
    have hjh : j < h := lt_trans hlt r.isLt
    rw [pathCol_succ_of_lt _ ⟨j, hjh⟩, pathCol_succ_of_lt _ ⟨j, hjh⟩]
    dsimp only [detourPath]
    simp only [hlt, ↓reduceIte]
    rw [ih (by omega)]

/-- If `π r = false` (so `π` steps left at row `r`), then for all `r ≤ j ≤ h`, `detourPath π r`
steps right at every row `≥ r`, giving `pathCol (detourPath π r) j = pathCol π r + (j - r)`. -/
theorem pathCol_detourPath_false {h : Nat} (π : Fin h → Bool) (r : Fin h)
    (hfalse : π r = false) :
    ∀ j : Nat, j ≤ h → r.val ≤ j →
      pathCol (detourPath π r) j = pathCol π r.val + (j - r.val) := by
  intro j
  induction j with
  | zero =>
    intro _ hr0
    have hr_eq : r.val = 0 := by omega
    rw [hr_eq]
    rfl
  | succ j ih =>
    intro hj hrj
    by_cases heq : r.val = j + 1
    · rw [← heq, pathCol_detourPath_le π r r.val (le_refl _), Nat.sub_self, Nat.add_zero]
    · have hrj' : r.val ≤ j := by omega
      have hjh : j < h := by omega
      have hprev := ih (by omega) hrj'
      rw [pathCol_succ_of_lt _ ⟨j, hjh⟩]
      dsimp only [detourPath]
      have hnot : ¬ (j < r.val) := by omega
      simp only [hnot, ↓reduceIte, hfalse, Bool.not_false]
      omega

/-- If `π r = true` (so `π` steps right at row `r`), then for all `r ≤ j ≤ h`, `detourPath π r`
steps left at every row `≥ r`, keeping column constant at `pathCol π r`. -/
theorem pathCol_detourPath_true {h : Nat} (π : Fin h → Bool) (r : Fin h)
    (htrue : π r = true) :
    ∀ j : Nat, j ≤ h → r.val ≤ j →
      pathCol (detourPath π r) j = pathCol π r.val := by
  intro j
  induction j with
  | zero =>
    intro _ hr0
    have hr_eq : r.val = 0 := by omega
    rw [hr_eq]
    rfl
  | succ j ih =>
    intro hj hrj
    by_cases heq : r.val = j + 1
    · rw [← heq, pathCol_detourPath_le π r r.val (le_refl _)]
    · have hrj' : r.val ≤ j := by omega
      have hjh : j < h := by omega
      have hprev := ih (by omega) hrj'
      rw [pathCol_succ_of_lt _ ⟨j, hjh⟩]
      dsimp only [detourPath]
      have hnot : ¬ (j < r.val) := by omega
      simp only [hnot, ↓reduceIte, htrue, Bool.not_true, Bool.false_eq_true, Nat.add_zero]
      exact hprev

/-- Every vertex on `detourPath π r` strictly below row `r` lies strictly to the right of `π`
when `π r = false`, and strictly to the left of `π` when `π r = true`. -/
theorem detourPath_strict_side {h : Nat} (π : Fin h → Bool) (r : Fin h)
    {j : Nat} (hj : j ≤ h) (hgt : r.val < j) :
    (π r = false → pathCol π j < pathCol (detourPath π r) j) ∧
    (π r = true → pathCol (detourPath π r) j < pathCol π j) := by
  constructor
  · intro hfalse
    have hdet := pathCol_detourPath_false π r hfalse j hj (Nat.le_of_lt hgt)
    have hmono := row_sub_pathCol_mono π (r₁ := r.val + 1) (r₂ := j) (by omega)
    have hstep := pathCol_succ_of_lt π r
    rw [hfalse] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep
    have hle_r := pathCol_le π r.val
    have hle_j := pathCol_le π j
    omega
  · intro htrue
    have hdet := pathCol_detourPath_true π r htrue j hj (Nat.le_of_lt hgt)
    have hmono := pathCol_mono π (r₁ := r.val + 1) (r₂ := j) (by omega)
    have hstep := pathCol_succ_of_lt π r
    rw [htrue] at hstep
    simp only [↓reduceIte] at hstep
    omega

/-- Any two distinct detour rays `detourPath π r₁` (at row `j₁ > r₁`) and `detourPath π r₂`
(at row `j₂ > r₂`) visit distinct vertices of `pyramidPS h`. -/
theorem detourPath_disjoint {h : Nat} (π : Fin h → Bool) {r₁ r₂ : Fin h} (hne : r₁ ≠ r₂)
    {j₁ j₂ : Nat} (hj₁ : j₁ ≤ h) (hj₂ : j₂ ≤ h) (hg₁ : r₁.val < j₁) (hg₂ : r₂.val < j₂) :
    pathNode h (detourPath π r₁) j₁ hj₁ ≠ pathNode h (detourPath π r₂) j₂ hj₂ := by
  intro heq
  have hc := congrArg (fun v => pyrCoord v.val) heq
  rw [pyrCoord_pathNode, pyrCoord_pathNode] at hc
  have hrow : j₁ = j₂ := congrArg Prod.fst hc
  subst hrow
  have hcol : pathCol (detourPath π r₁) j₁ = pathCol (detourPath π r₂) j₁ :=
    congrArg Prod.snd hc
  have hside₁ := detourPath_strict_side π r₁ hj₁ hg₁
  have hside₂ := detourPath_strict_side π r₂ hj₂ hg₂
  have horder : r₁.val < r₂.val ∨ r₂.val < r₁.val := by
    have : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
    omega
  cases hb₁ : π r₁ <;> cases hb₂ : π r₂
  · -- Both `false`: compare `row - col`
    have hd₁ := pathCol_detourPath_false π r₁ hb₁ j₁ hj₁ (Nat.le_of_lt hg₁)
    have hd₂ := pathCol_detourPath_false π r₂ hb₂ j₁ hj₂ (Nat.le_of_lt hg₂)
    have hle₁ := pathCol_le π r₁.val
    have hle₂ := pathCol_le π r₂.val
    rcases horder with hlt | hgt
    · have hmono := row_sub_pathCol_mono π (r₁ := r₁.val + 1) (r₂ := r₂.val) (by omega)
      have hstep := pathCol_succ_of_lt π r₁
      rw [hb₁] at hstep
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep
      omega
    · have hmono := row_sub_pathCol_mono π (r₁ := r₂.val + 1) (r₂ := r₁.val) (by omega)
      have hstep := pathCol_succ_of_lt π r₂
      rw [hb₂] at hstep
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep
      omega
  · -- `r₁` false (strictly right), `r₂` true (strictly left)
    have h1 := hside₁.1 hb₁
    have h2 := hside₂.2 hb₂
    omega
  · -- `r₁` true (strictly left), `r₂` false (strictly right)
    have h1 := hside₁.2 hb₁
    have h2 := hside₂.1 hb₂
    omega
  · -- Both `true`: compare `col`
    have hd₁ := pathCol_detourPath_true π r₁ hb₁ j₁ hj₁ (Nat.le_of_lt hg₁)
    have hd₂ := pathCol_detourPath_true π r₂ hb₂ j₁ hj₂ (Nat.le_of_lt hg₂)
    rcases horder with hlt | hgt
    · have hmono := pathCol_mono π (r₁ := r₁.val + 1) (r₂ := r₂.val) (by omega)
      have hstep := pathCol_succ_of_lt π r₁
      rw [hb₁] at hstep
      simp only [↓reduceIte] at hstep
      omega
    · have hmono := pathCol_mono π (r₁ := r₂.val + 1) (r₂ := r₁.val) (by omega)
      have hstep := pathCol_succ_of_lt π r₂
      rw [hb₂] at hstep
      simp only [↓reduceIte] at hstep
      omega

/-- Core cut-cardinality lemma: if `C` blocks every path of `pyramidPS h` (`¬ HasOpenPath C`),
contains the bottom vertex `pathNode h π h`, and avoids all upper vertices `pathNode h π r`
(`r < h`), then `h + 1 ≤ C.card`. -/
theorem blocked_with_open_prefix_card_ge {h : Nat} (C : Finset (Fin (pyramidSize h)))
    (π : Fin h → Bool)
    (hblocked : ¬ HasOpenPath C)
    (hbot : pathNode h π h (le_refl h) ∈ C)
    (hupper : ∀ r (hr : r < h), pathNode h π r (Nat.le_of_lt hr) ∉ C) :
    h + 1 ≤ C.card := by
  have hex : ∀ r : Fin h, ∃ j : Nat, ∃ hj : j ≤ h,
      r.val < j ∧ pathNode h (detourPath π r) j hj ∈ C := by
    intro r
    have hnotOpen : ¬ IsOpenPath C (detourPath π r) := fun hopen => hblocked ⟨detourPath π r, hopen⟩
    unfold IsOpenPath at hnotOpen
    push Not at hnotOpen
    obtain ⟨j, hj, hmem⟩ := hnotOpen
    refine ⟨j, hj, ?_, hmem⟩
    by_contra hle
    have hjr : j ≤ r.val := by omega
    have hcol := pathCol_detourPath_le π r j hjr
    have heq : pathNode h (detourPath π r) j hj = pathNode h π j hj := by
      apply Fin.ext
      dsimp only [pathNode, pyrNode]
      rw [hcol]
    rw [heq] at hmem
    exact hupper j (by omega) hmem
  choose jSpec hjSpec hgtSpec hmemSpec using hex
  let witness : Fin (h + 1) → Fin (pyramidSize h) := fun k =>
    if hk : k.val < h then
      pathNode h (detourPath π ⟨k.val, hk⟩) (jSpec ⟨k.val, hk⟩) (hjSpec ⟨k.val, hk⟩)
    else
      pathNode h π h (le_refl h)
  have hmem : ∀ k : Fin (h + 1), witness k ∈ C := by
    intro k
    dsimp only [witness]
    split_ifs with hk
    · exact hmemSpec ⟨k.val, hk⟩
    · exact hbot
  have hne_bot : ∀ (r : Fin h),
      pathNode h (detourPath π r) (jSpec r) (hjSpec r) ≠ pathNode h π h (le_refl h) := by
    intro r heq
    have hc := congrArg (fun v => pyrCoord v.val) heq
    rw [pyrCoord_pathNode, pyrCoord_pathNode] at hc
    have hrow : jSpec r = h := congrArg Prod.fst hc
    have hcol : pathCol (detourPath π r) (jSpec r) = pathCol π h :=
      congrArg Prod.snd hc
    have hside := detourPath_strict_side π r (hjSpec r) (hgtSpec r)
    rw [hrow] at hside hcol
    cases hb : π r with
    | false =>
      have hlt := hside.1 hb
      omega
    | true =>
      have hlt := hside.2 hb
      omega
  have hinj : Function.Injective witness := by
    intro k₁ k₂ heq
    dsimp only [witness] at heq
    by_cases hk₁ : k₁.val < h
    · by_cases hk₂ : k₂.val < h
      · simp only [hk₁, hk₂, ↓reduceDIte] at heq
        by_contra hne
        have hrne : (⟨k₁.val, hk₁⟩ : Fin h) ≠ ⟨k₂.val, hk₂⟩ := by
          intro hfin
          apply hne
          exact Fin.ext (congrArg (fun x : Fin h => x.val) hfin)
        exact detourPath_disjoint π hrne (hjSpec _) (hjSpec _) (hgtSpec _) (hgtSpec _) heq
      · simp only [hk₁, hk₂, ↓reduceDIte] at heq
        exact absurd heq (hne_bot ⟨k₁.val, hk₁⟩)
    · by_cases hk₂ : k₂.val < h
      · simp only [hk₁, hk₂, ↓reduceDIte] at heq
        exact absurd heq.symm (hne_bot ⟨k₂.val, hk₂⟩)
      · apply Fin.ext
        omega
  calc
    h + 1 = (Finset.univ : Finset (Fin (h + 1))).card := by simp
    _ = ((Finset.univ : Finset (Fin (h + 1))).image witness).card := by
      rw [Finset.card_image_of_injective _ hinj]
    _ ≤ C.card := by
      apply Finset.card_le_card
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      exact hmem k

/-- **Cook (1974) Theorem 2 — Exact Pyramid Pebbling Lower Bound:**
Every valid marking-game strategy pebbling the apex of `pyramidPS h` uses at least `h + 1`
simultaneous pebbles (`h + 1 ≤ strat.pebSpace`), even with pebble sliding enabled. -/
theorem cook74_pyramid_pebble_exact_lb (h : Nat) (strat : MarkingStrategy (pyramidPS h))
    (hT : PebblesTarget (pyramidPS h) strat) :
    h + 1 ≤ strat.pebSpace := by
  obtain ⟨target, htT, k, hk_len, ht_mem⟩ := hT
  have ht_apex : target = pyrApex h := (mem_pyramidPS_T target).mp htT
  subst ht_apex
  have hopen0 : HasOpenPath (strat.cfg 0) := by
    refine ⟨fun _ => false, fun r hr hmem => ?_⟩
    rw [strat.init_empty] at hmem
    exact Finset.notMem_empty _ hmem
  have hclosedk : ¬ HasOpenPath (strat.cfg k) := by
    rintro ⟨π, hopen⟩
    exact hopen 0 (Nat.zero_le h) (by rwa [pathNode_zero])
  have htransition : ∀ m : Nat, HasOpenPath (strat.cfg 0) → ¬ HasOpenPath (strat.cfg m) →
      ∃ t < m, HasOpenPath (strat.cfg t) ∧ ¬ HasOpenPath (strat.cfg (t + 1)) := by
    intro m
    induction m with
    | zero => intro h0 hn0; exact absurd h0 hn0
    | succ m ih =>
      intro h0 hnm1
      by_cases hm : HasOpenPath (strat.cfg m)
      · exact ⟨m, Nat.lt_succ_self m, hm, hnm1⟩
      · obtain ⟨t, htm, ht, ht1⟩ := ih h0 hm
        exact ⟨t, Nat.lt_succ_of_lt htm, ht, ht1⟩
  obtain ⟨t, htk, ⟨π, hopen_t⟩, hclosed_t1⟩ := htransition k hopen0 hclosedk
  have ht_lt : t < strat.len := lt_of_lt_of_le htk hk_len
  have hstep := strat.step_valid t ht_lt
  have hsrc : ∃ s ∈ (pyramidPS h).S, strat.cfg (t + 1) = insert s (strat.cfg t) := by
    by_contra hnotSrc
    exact hclosed_t1 ⟨π, openPath_of_nonSource_step hopen_t hstep hnotSrc⟩
  obtain ⟨s, hsS, hcfg_eq⟩ := hsrc
  have hs_row : (pyrCoord s.val).1 = h := (mem_pyramidPS_S s).mp hsS
  have hs_eq_bot : s = pathNode h π h (le_refl h) := by
    have hnot_open_π : ¬ IsOpenPath (strat.cfg (t + 1)) π := fun ho => hclosed_t1 ⟨π, ho⟩
    unfold IsOpenPath at hnot_open_π
    push Not at hnot_open_π
    obtain ⟨r, hr, hmem⟩ := hnot_open_π
    rw [hcfg_eq] at hmem
    rcases Finset.mem_insert.mp hmem with hreq | hprev
    · have hrc := congrArg (fun v => pyrCoord v.val) hreq
      rw [pyrCoord_pathNode] at hrc
      have hr_eq : r = h := by
        have := congrArg Prod.fst hrc
        dsimp only at this
        omega
      subst hr_eq
      exact hreq.symm
    · exact absurd hprev (hopen_t r hr)
  have hbot : pathNode h π h (le_refl h) ∈ strat.cfg (t + 1) := by
    rw [hcfg_eq, hs_eq_bot]
    exact Finset.mem_insert_self _ _
  have hupper : ∀ r (hr : r < h), pathNode h π r (Nat.le_of_lt hr) ∉ strat.cfg (t + 1) := by
    intro r hr hmem
    rw [hcfg_eq] at hmem
    rcases Finset.mem_insert.mp hmem with hreq | hprev
    · have hrc := congrArg (fun v => pyrCoord v.val) hreq
      rw [pyrCoord_pathNode] at hrc
      have := congrArg Prod.fst hrc
      dsimp only at this
      omega
    · exact hopen_t r (Nat.le_of_lt hr) hprev
  have hcard := blocked_with_open_prefix_card_ge (strat.cfg (t + 1)) π hclosed_t1 hbot hupper
  exact le_trans hcard (strat.card_le_pebSpace (by omega))

/-- Exact minimum pebble space of `pyramidPS h` is `h + 1`. -/
theorem pyramidPS_exact_min_space (h : Nat) :
    HasMinPebbleSpace (pyramidPS h) (h + 1) :=
  ⟨pyramidPS_upper_bound h, cook74_pyramid_pebble_exact_lb h⟩

/-! ## Section 3: Complete Binary Tree Path System (`Θ(log n)` Exact Space) -/

/-- Number of nodes in a complete binary tree of height `h`: `2 ^ (h + 1) - 1`. -/
def binTreeSize : Nat → Nat
  | 0 => 1
  | h + 1 => 1 + binTreeSize h + binTreeSize h

/-- Closed-form node count of `completeBinTree h`: `2 ^ (h + 1) - 1`. -/
theorem card_completeBinTree (h : Nat) : binTreeSize h = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    dsimp only [binTreeSize]
    have hpos : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    rw [ih, pow_succ]
    omega

/-- `binTreeSize h` is always positive (`≥ 1`). -/
theorem binTreeSize_pos (h : Nat) : 0 < binTreeSize h := by
  cases h <;> simp [binTreeSize]

/-- Bound helper for right-subtree index subtraction. -/
private theorem sub_right_lt {h : Nat} (x : Fin (binTreeSize (h + 1))) :
    x.val - (1 + binTreeSize h) < binTreeSize h := by
  have hx : x.val < 1 + binTreeSize h + binTreeSize h := x.isLt
  have hpos := binTreeSize_pos h
  omega

/-- Left subtree vertex index embedding `Fin (binTreeSize h) → Fin (binTreeSize (h + 1))`. -/
def treeLeftIdx (h : Nat) (x : Fin (binTreeSize h)) : Fin (binTreeSize (h + 1)) :=
  ⟨1 + x.val, by dsimp only [binTreeSize]; omega⟩

/-- Right subtree vertex index embedding `Fin (binTreeSize h) → Fin (binTreeSize (h + 1))`. -/
def treeRightIdx (h : Nat) (x : Fin (binTreeSize h)) : Fin (binTreeSize (h + 1)) :=
  ⟨1 + binTreeSize h + x.val, by dsimp only [binTreeSize]; omega⟩

/-- The root node `0` of `completeBinTree h`. -/
def treeRoot (h : Nat) : Fin (binTreeSize h) :=
  ⟨0, binTreeSize_pos h⟩

/-- Concrete height-`h` complete binary tree path system (`completeBinTree h`):
- `binTreeSize h = 2 ^ (h + 1) - 1` nodes;
- leaves are sources `S`;
- root `0` is the unique target `T = {0}`;
- each internal node `w` is derivable solely from its unique pair of children `(u, v)`. -/
def completeBinTree : (h : Nat) → PathSystem (binTreeSize h)
  | 0 => {
      S := {treeRoot 0}
      T := {treeRoot 0}
      R := fun _ _ _ => false
    }
  | h + 1 =>
    let sub := completeBinTree h
    let sz := binTreeSize h
    {
      S := sub.S.image (treeLeftIdx h) ∪ sub.S.image (treeRightIdx h)
      T := {treeRoot (h + 1)}
      R := fun u v w =>
        if w.val = 0 then
          decide (u.val = 1 ∧ v.val = 1 + sz)
        else if hwL : w.val ≤ sz then
          if huL : 1 ≤ u.val ∧ u.val ≤ sz then
            if hvL : 1 ≤ v.val ∧ v.val ≤ sz then
              sub.R ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩ ⟨w.val - 1, by omega⟩
            else false
          else false
        else
          if huR : 1 + sz ≤ u.val then
            if hvR : 1 + sz ≤ v.val then
              sub.R ⟨u.val - (1 + sz), sub_right_lt u⟩
                ⟨v.val - (1 + sz), sub_right_lt v⟩
                ⟨w.val - (1 + sz), sub_right_lt w⟩
            else false
          else false
    }

/-- Left subtree embedding as a `PathSystemHom`. -/
def treeEmbedLeft (h : Nat) : PathSystemHom (completeBinTree h) (completeBinTree (h + 1)) where
  toFun := treeLeftIdx h
  inj := by
    intro a b heq
    apply Fin.ext
    have := congrArg Fin.val heq
    dsimp only [treeLeftIdx] at this
    omega
  map_source := by
    intro s hs
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
  map_rel := by
    intro u v w hR
    dsimp only [completeBinTree, treeLeftIdx]
    have hw0 : ¬ (1 + w.val = 0) := by omega
    have hwL : 1 + w.val ≤ binTreeSize h := by omega
    have huL : 1 ≤ 1 + u.val ∧ 1 + u.val ≤ binTreeSize h := by omega
    have hvL : 1 ≤ 1 + v.val ∧ 1 + v.val ≤ binTreeSize h := by omega
    simp only [hw0, ↓reduceIte, hwL, huL, hvL, Nat.add_sub_cancel_left]
    exact hR

/-- Right subtree embedding as a `PathSystemHom`. -/
def treeEmbedRight (h : Nat) : PathSystemHom (completeBinTree h) (completeBinTree (h + 1)) where
  toFun := treeRightIdx h
  inj := by
    intro a b heq
    apply Fin.ext
    have := congrArg Fin.val heq
    dsimp only [treeRightIdx] at this
    omega
  map_source := by
    intro s hs
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  map_rel := by
    intro u v w hR
    dsimp only [completeBinTree, treeRightIdx]
    have hw0 : ¬ (1 + binTreeSize h + w.val = 0) := by omega
    have hwL : ¬ (1 + binTreeSize h + w.val ≤ binTreeSize h) := by omega
    have huR : 1 + binTreeSize h ≤ 1 + binTreeSize h + u.val := by omega
    have hvR : 1 + binTreeSize h ≤ 1 + binTreeSize h + v.val := by omega
    simp only [hw0, ↓reduceIte, hwL, huR, hvR, Nat.add_sub_cancel_left]
    exact hR

/-- Recursive `(h + 1)`-pebble segment pebbling the root of `completeBinTree h`. -/
def binTreePebbleSeg : (h : Nat) → MarkingSeg (completeBinTree h) ∅ {treeRoot h}
  | 0 =>
    have hEq : insert (treeRoot 0) (∅ : Finset (Fin (binTreeSize 0))) = {treeRoot 0} := rfl
    hEq ▸ MarkingSeg.single (MarkingStep.placeSource ∅ (Finset.mem_singleton_self _))
  | h + 1 =>
    let leftRoot : Fin (binTreeSize (h + 1)) := treeLeftIdx h (treeRoot h)
    let rightRoot : Fin (binTreeSize (h + 1)) := treeRightIdx h (treeRoot h)
    let sub := binTreePebbleSeg h
    have hL_init : (∅ : Finset (Fin (binTreeSize h))).image (treeEmbedLeft h).toFun = ∅ :=
      Finset.image_empty _
    have hL_end : ({treeRoot h} : Finset (Fin (binTreeSize h))).image (treeEmbedLeft h).toFun =
        {leftRoot} := by
      rw [Finset.image_singleton]; rfl
    let segL := (sub.map (treeEmbedLeft h)).cast hL_init hL_end
    have hdisj : ∀ x : Fin (binTreeSize h),
        (treeEmbedRight h).toFun x ∉ ({leftRoot} : Finset _) := by
      intro x hx
      have heq := Finset.mem_singleton.mp hx
      have hv := congrArg Fin.val heq
      dsimp only [treeEmbedRight, treeRightIdx, leftRoot, treeLeftIdx, treeRoot] at hv
      have := binTreeSize_pos h
      omega
    have hR_init : (∅ : Finset (Fin (binTreeSize h))).image (treeEmbedRight h).toFun ∪
        {leftRoot} = {leftRoot} := by simp
    have hR_end : ({treeRoot h} : Finset (Fin (binTreeSize h))).image (treeEmbedRight h).toFun ∪
        {leftRoot} = {leftRoot, rightRoot} := by
      rw [Finset.image_singleton]
      ext x; simp [treeEmbedRight, rightRoot, or_comm]
    let segR := (sub.mapWithBystander (treeEmbedRight h) {leftRoot} hdisj).cast hR_init hR_end
    have hR_root : (completeBinTree (h + 1)).R leftRoot rightRoot (treeRoot (h + 1)) = true := by
      simp [completeBinTree, leftRoot, rightRoot, treeLeftIdx, treeRightIdx, treeRoot]
    have hLR_ne : leftRoot ≠ rightRoot := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [leftRoot, rightRoot, treeLeftIdx, treeRightIdx, treeRoot] at hv
      have := binTreeSize_pos h
      omega
    have hSlideStep : MarkingStep (completeBinTree (h + 1)) {leftRoot, rightRoot}
        {treeRoot (h + 1), rightRoot} := by
      have heq : insert (treeRoot (h + 1)) (({leftRoot, rightRoot} : Finset _).erase leftRoot) =
          {treeRoot (h + 1), rightRoot} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hxl, rfl | rfl⟩)
          · exact Or.inl rfl
          · exact absurd rfl hxl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨hLR_ne.symm, Or.inr rfl⟩
      rw [← heq]
      exact MarkingStep.slideLeft {leftRoot, rightRoot} (by simp) (by simp) hR_root
    have hRemStep : MarkingStep (completeBinTree (h + 1)) {treeRoot (h + 1), rightRoot}
        {treeRoot (h + 1)} := by
      have hne : treeRoot (h + 1) ≠ rightRoot := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only [treeRoot, rightRoot, treeRightIdx] at hv
        omega
      have heq : ({treeRoot (h + 1), rightRoot} : Finset _).erase rightRoot =
          {treeRoot (h + 1)} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxr, rfl | rfl⟩
          · rfl
          · exact absurd rfl hxr
        · rintro rfl
          exact ⟨hne, Or.inl rfl⟩
      rw [← heq]
      exact MarkingStep.remove {treeRoot (h + 1), rightRoot} rightRoot
    segL.trans (segR.trans ((MarkingSeg.single hSlideStep).trans (MarkingSeg.single hRemStep)))

/-- Peak pebble count of `binTreePebbleSeg h` is at most `h + 1`. -/
theorem binTreePebbleSeg_pebSpace_le (h : Nat) :
    (binTreePebbleSeg h).pebSpace ≤ h + 1 := by
  induction h with
  | zero =>
    unfold binTreePebbleSeg
    exact MarkingSeg.single_pebSpace_le _ (by simp) (by simp)
  | succ h ih =>
    unfold binTreePebbleSeg
    dsimp only
    apply MarkingSeg.trans_pebSpace_le
    · rw [MarkingSeg.cast_pebSpace]
      have hL := (binTreePebbleSeg h).map_pebSpace_le (treeEmbedLeft h)
      omega
    · apply MarkingSeg.trans_pebSpace_le
      · rw [MarkingSeg.cast_pebSpace]
        have hR := (binTreePebbleSeg h).mapWithBystander_pebSpace_le (treeEmbedRight h)
          {treeLeftIdx h (treeRoot h)} (fun x hx => by
            have heq := Finset.mem_singleton.mp hx
            have hv := congrArg Fin.val heq
            dsimp only [treeEmbedRight, treeRightIdx, treeLeftIdx, treeRoot] at hv
            have := binTreeSize_pos h
            omega)
        simp only [Finset.card_singleton] at hR
        omega
      · apply MarkingSeg.trans_pebSpace_le
        · exact MarkingSeg.single_pebSpace_le _ (by
            calc ({_, _} : Finset _).card ≤ 2 := Finset.card_le_two
              _ ≤ h + 1 + 1 := by omega) (by
            calc ({_, _} : Finset _).card ≤ 2 := Finset.card_le_two
              _ ≤ h + 1 + 1 := by omega)
        · exact MarkingSeg.single_pebSpace_le _ (by
            calc ({_, _} : Finset _).card ≤ 2 := Finset.card_le_two
              _ ≤ h + 1 + 1 := by omega) (by
            simp only [Finset.card_singleton]; omega)

/-- Upper bound: `completeBinTree h` can be pebbled with at most `h + 1` pebbles. -/
theorem completeBinTree_upper_bound (h : Nat) : MarkingGame (completeBinTree h) (h + 1) := by
  refine ⟨(binTreePebbleSeg h).toStrategy, ⟨treeRoot h, ?_, (binTreePebbleSeg h).len, le_refl _, ?_⟩,
    binTreePebbleSeg_pebSpace_le h⟩
  · cases h <;> exact Finset.mem_singleton_self _
  · change treeRoot h ∈ (binTreePebbleSeg h).cfg (binTreePebbleSeg h).len
    rw [(binTreePebbleSeg h).final_eq]
    exact Finset.mem_singleton_self _

/-- Project a configuration on `completeBinTree (h + 1)` onto its left subtree `completeBinTree h`. -/
def projLeft (h : Nat) (C : Finset (Fin (binTreeSize (h + 1)))) : Finset (Fin (binTreeSize h)) :=
  Finset.univ.filter (fun x => treeLeftIdx h x ∈ C)

/-- Project a configuration on `completeBinTree (h + 1)` onto its right subtree `completeBinTree h`. -/
def projRight (h : Nat) (C : Finset (Fin (binTreeSize (h + 1)))) : Finset (Fin (binTreeSize h)) :=
  Finset.univ.filter (fun x => treeRightIdx h x ∈ C)

/-- Disjoint cardinality lower bound: `(projLeft h C).card + (projRight h C).card ≤ C.card`. -/
theorem card_projLeft_add_projRight_le (h : Nat) (C : Finset (Fin (binTreeSize (h + 1)))) :
    (projLeft h C).card + (projRight h C).card ≤ C.card := by
  let L := (projLeft h C).image (treeLeftIdx h)
  let R := (projRight h C).image (treeRightIdx h)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro y hyL hyR
    rcases Finset.mem_image.mp hyL with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hyR with ⟨b, _, heq⟩
    have hv := congrArg Fin.val heq
    dsimp only [treeLeftIdx, treeRightIdx] at hv
    omega
  have hsub : L ∪ R ⊆ C := by
    intro y hy
    rcases Finset.mem_union.mp hy with hyL | hyR
    · rcases Finset.mem_image.mp hyL with ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2
    · rcases Finset.mem_image.mp hyR with ⟨b, hb, rfl⟩
      exact (Finset.mem_filter.mp hb).2
  calc
    (projLeft h C).card + (projRight h C).card
      = L.card + R.card := by
        dsimp only [L, R]
        have hLi : Function.Injective (treeLeftIdx h) := (treeEmbedLeft h).inj
        have hRi : Function.Injective (treeRightIdx h) := (treeEmbedRight h).inj
        rw [Finset.card_image_of_injective _ hLi, Finset.card_image_of_injective _ hRi]
    _ = (L ∪ R).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ C.card := Finset.card_le_card hsub

/-- Helper: `projLeft` commutes with `insert` on vertices in the left subtree and ignores others. -/
private theorem projLeft_insert (h : Nat) (C : Finset (Fin (binTreeSize (h + 1))))
    (y : Fin (binTreeSize (h + 1))) :
    (∀ x, y = treeLeftIdx h x → projLeft h (insert y C) = insert x (projLeft h C)) ∧
    ((∀ x, y ≠ treeLeftIdx h x) → projLeft h (insert y C) = projLeft h C) := by
  constructor
  · intro x rfl
    ext z
    simp only [projLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro (heq | hC)
      · exact Or.inl ((treeEmbedLeft h).inj heq)
      · exact Or.inr hC
    · rintro (rfl | hC)
      · exact Or.inl rfl
      · exact Or.inr hC
  · intro hne
    ext z
    simp only [projLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h => h.resolve_left (fun heq => hne z heq.symm), Or.inr⟩

/-- Helper: `projLeft` commutes with `erase`. -/
private theorem projLeft_erase (h : Nat) (C : Finset (Fin (binTreeSize (h + 1))))
    (y : Fin (binTreeSize (h + 1))) :
    (∀ x, y = treeLeftIdx h x → projLeft h (C.erase y) = (projLeft h C).erase x) ∧
    ((∀ x, y ≠ treeLeftIdx h x) → projLeft h (C.erase y) = projLeft h C) := by
  constructor
  · intro x rfl
    ext z
    simp only [projLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun ⟨hne, hC⟩ => ⟨fun hzx => hne (congrArg (treeLeftIdx h) hzx), hC⟩,
      fun ⟨hne, hC⟩ => ⟨fun hzx => hne ((treeEmbedLeft h).inj hzx), hC⟩⟩
  · intro hne
    ext z
    simp only [projLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun hC => hC.2, fun hC => ⟨fun heq => hne z heq.symm, hC⟩⟩

/-- Helper: `projRight` commutes with `insert`. -/
private theorem projRight_insert (h : Nat) (C : Finset (Fin (binTreeSize (h + 1))))
    (y : Fin (binTreeSize (h + 1))) :
    (∀ x, y = treeRightIdx h x → projRight h (insert y C) = insert x (projRight h C)) ∧
    ((∀ x, y ≠ treeRightIdx h x) → projRight h (insert y C) = projRight h C) := by
  constructor
  · intro x rfl
    ext z
    simp only [projRight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro (heq | hC)
      · exact Or.inl ((treeEmbedRight h).inj heq)
      · exact Or.inr hC
    · rintro (rfl | hC)
      · exact Or.inl rfl
      · exact Or.inr hC
  · intro hne
    ext z
    simp only [projRight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hC => hC.resolve_left (fun heq => hne z heq.symm), Or.inr⟩

/-- Helper: `projRight` commutes with `erase`. -/
private theorem projRight_erase (h : Nat) (C : Finset (Fin (binTreeSize (h + 1))))
    (y : Fin (binTreeSize (h + 1))) :
    (∀ x, y = treeRightIdx h x → projRight h (C.erase y) = (projRight h C).erase x) ∧
    ((∀ x, y ≠ treeRightIdx h x) → projRight h (C.erase y) = projRight h C) := by
  constructor
  · intro x rfl
    ext z
    simp only [projRight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun ⟨hne, hC⟩ => ⟨fun hzx => hne (congrArg (treeRightIdx h) hzx), hC⟩,
      fun ⟨hne, hC⟩ => ⟨fun hzx => hne ((treeEmbedRight h).inj hzx), hC⟩⟩
  · intro hne
    ext z
    simp only [projRight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun hC => hC.2, fun hC => ⟨fun heq => hne z heq.symm, hC⟩⟩

/-- Projecting any valid step on `completeBinTree (h + 1)` onto the left subtree yields either a
valid step on `completeBinTree h` or a stutter. -/
theorem projLeft_step (h : Nat) {C C' : Finset (Fin (binTreeSize (h + 1)))}
    (hstep : MarkingStep (completeBinTree (h + 1)) C C') :
    MarkingStep (completeBinTree h) (projLeft h C) (projLeft h C') ∨
      projLeft h C' = projLeft h C := by
  have hRelLeft : ∀ {u v w : Fin (binTreeSize (h + 1))},
      (completeBinTree (h + 1)).R u v w = true →
      1 ≤ w.val → w.val ≤ binTreeSize h →
      ∃ u' v' w' : Fin (binTreeSize h),
        u = treeLeftIdx h u' ∧ v = treeLeftIdx h v' ∧ w = treeLeftIdx h w' ∧
        (completeBinTree h).R u' v' w' = true := by
    intro u v w hR hw1 hw2
    dsimp only [completeBinTree] at hR
    have hw0 : ¬ (w.val = 0) := by omega
    simp only [hw0, ↓reduceIte, hw2, ↓reduceDIte] at hR
    split_ifs at hR with huL hvL
    refine ⟨⟨u.val - 1, by omega⟩, ⟨v.val - 1, by omega⟩, ⟨w.val - 1, by omega⟩, ?_, ?_, ?_, hR⟩
    · apply Fin.ext; dsimp only [treeLeftIdx]; omega
    · apply Fin.ext; dsimp only [treeLeftIdx]; omega
    · apply Fin.ext; dsimp only [treeLeftIdx]; omega
  cases hstep with
  | @placeSource s hs =>
    rcases Finset.mem_union.mp hs with hsL | hsR
    · rcases Finset.mem_image.mp hsL with ⟨s', hs', rfl⟩
      left
      rw [(projLeft_insert h C _).1 s' rfl]
      exact MarkingStep.placeSource _ hs'
    · rcases Finset.mem_image.mp hsR with ⟨s', _, rfl⟩
      right
      exact (projLeft_insert h C _).2 (fun x heq => by
        have := congrArg Fin.val heq; dsimp only [treeRightIdx, treeLeftIdx] at this; omega)
  | @placeRule u v w hu hv hR =>
    by_cases hwL : 1 ≤ w.val ∧ w.val ≤ binTreeSize h
    · obtain ⟨u', v', w', rfl, rfl, rfl, hR'⟩ := hRelLeft hR hwL.1 hwL.2
      left
      rw [(projLeft_insert h C _).1 w' rfl]
      exact MarkingStep.placeRule _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hR'
    · right
      exact (projLeft_insert h C w).2 (fun x heq => by
        have := congrArg Fin.val heq; dsimp only [treeLeftIdx] at this; omega)
  | @slideLeft u v w hu hv hR =>
    by_cases hwL : 1 ≤ w.val ∧ w.val ≤ binTreeSize h
    · obtain ⟨u', v', w', rfl, rfl, rfl, hR'⟩ := hRelLeft hR hwL.1 hwL.2
      left
      rw [(projLeft_insert h _ _).1 w' rfl, (projLeft_erase h C _).1 u' rfl]
      exact MarkingStep.slideLeft _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hR'
    · have hwNot : ∀ x, w ≠ treeLeftIdx h x := fun x heq => by
        have := congrArg Fin.val heq; dsimp only [treeLeftIdx] at this; omega
      rw [(projLeft_insert h _ w).2 hwNot]
      by_cases huL : 1 ≤ u.val ∧ u.val ≤ binTreeSize h
      · let u' : Fin (binTreeSize h) := ⟨u.val - 1, by omega⟩
        have hueq : u = treeLeftIdx h u' := by apply Fin.ext; dsimp only [treeLeftIdx, u']; omega
        left
        rw [(projLeft_erase h C u).1 u' hueq]
        exact MarkingStep.remove _ u'
      · right
        exact (projLeft_erase h C u).2 (fun x heq => by
          have := congrArg Fin.val heq; dsimp only [treeLeftIdx] at this; omega)
  | @slideRight u v w hu hv hR =>
    by_cases hwL : 1 ≤ w.val ∧ w.val ≤ binTreeSize h
    · obtain ⟨u', v', w', rfl, rfl, rfl, hR'⟩ := hRelLeft hR hwL.1 hwL.2
      left
      rw [(projLeft_insert h _ _).1 w' rfl, (projLeft_erase h C _).1 v' rfl]
      exact MarkingStep.slideRight _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hR'
    · have hwNot : ∀ x, w ≠ treeLeftIdx h x := fun x heq => by
        have := congrArg Fin.val heq; dsimp only [treeLeftIdx] at this; omega
      rw [(projLeft_insert h _ w).2 hwNot]
      by_cases hvL : 1 ≤ v.val ∧ v.val ≤ binTreeSize h
      · let v' : Fin (binTreeSize h) := ⟨v.val - 1, by omega⟩
        have hveq : v = treeLeftIdx h v' := by apply Fin.ext; dsimp only [treeLeftIdx, v']; omega
        left
        rw [(projLeft_erase h C v).1 v' hveq]
        exact MarkingStep.remove _ v'
      · right
        exact (projLeft_erase h C v).2 (fun x heq => by
          have := congrArg Fin.val heq; dsimp only [treeLeftIdx] at this; omega)
  | remove x =>
    by_cases hxL : 1 ≤ x.val ∧ x.val ≤ binTreeSize h
    · let x' : Fin (binTreeSize h) := ⟨x.val - 1, by omega⟩
      have hxeq : x = treeLeftIdx h x' := by apply Fin.ext; dsimp only [treeLeftIdx, x']; omega
      left
      rw [(projLeft_erase h C x).1 x' hxeq]
      exact MarkingStep.remove _ x'
    · right
      exact (projLeft_erase h C x).2 (fun z heq => by
        have := congrArg Fin.val heq; dsimp only [treeLeftIdx] at this; omega)

/-- Projecting any valid step on `completeBinTree (h + 1)` onto the right subtree yields either a
valid step on `completeBinTree h` or a stutter. -/
theorem projRight_step (h : Nat) {C C' : Finset (Fin (binTreeSize (h + 1)))}
    (hstep : MarkingStep (completeBinTree (h + 1)) C C') :
    MarkingStep (completeBinTree h) (projRight h C) (projRight h C') ∨
      projRight h C' = projRight h C := by
  have hRelRight : ∀ {u v w : Fin (binTreeSize (h + 1))},
      (completeBinTree (h + 1)).R u v w = true →
      1 + binTreeSize h ≤ w.val →
      ∃ u' v' w' : Fin (binTreeSize h),
        u = treeRightIdx h u' ∧ v = treeRightIdx h v' ∧ w = treeRightIdx h w' ∧
        (completeBinTree h).R u' v' w' = true := by
    intro u v w hR hwR
    dsimp only [completeBinTree] at hR
    have hw0 : ¬ (w.val = 0) := by omega
    have hwL : ¬ (w.val ≤ binTreeSize h) := by omega
    simp only [hw0, ↓reduceIte, hwL, ↓reduceDIte] at hR
    split_ifs at hR with huR hvR
    refine ⟨⟨u.val - (1 + binTreeSize h), sub_right_lt u⟩,
      ⟨v.val - (1 + binTreeSize h), sub_right_lt v⟩,
      ⟨w.val - (1 + binTreeSize h), sub_right_lt w⟩,
      ?_, ?_, ?_, hR⟩
    · apply Fin.ext; dsimp only [treeRightIdx]; omega
    · apply Fin.ext; dsimp only [treeRightIdx]; omega
    · apply Fin.ext; dsimp only [treeRightIdx]; omega
  cases hstep with
  | @placeSource s hs =>
    rcases Finset.mem_union.mp hs with hsL | hsR
    · rcases Finset.mem_image.mp hsL with ⟨s', _, rfl⟩
      right
      exact (projRight_insert h C _).2 (fun x heq => by
        have := congrArg Fin.val heq; dsimp only [treeLeftIdx, treeRightIdx] at this; omega)
    · rcases Finset.mem_image.mp hsR with ⟨s', hs', rfl⟩
      left
      rw [(projRight_insert h C _).1 s' rfl]
      exact MarkingStep.placeSource _ hs'
  | @placeRule u v w hu hv hR =>
    by_cases hwR : 1 + binTreeSize h ≤ w.val
    · obtain ⟨u', v', w', rfl, rfl, rfl, hR'⟩ := hRelRight hR hwR
      left
      rw [(projRight_insert h C _).1 w' rfl]
      exact MarkingStep.placeRule _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hR'
    · right
      exact (projRight_insert h C w).2 (fun x heq => by
        have := congrArg Fin.val heq; dsimp only [treeRightIdx] at this; omega)
  | @slideLeft u v w hu hv hR =>
    by_cases hwR : 1 + binTreeSize h ≤ w.val
    · obtain ⟨u', v', w', rfl, rfl, rfl, hR'⟩ := hRelRight hR hwR
      left
      rw [(projRight_insert h _ _).1 w' rfl, (projRight_erase h C _).1 u' rfl]
      exact MarkingStep.slideLeft _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hR'
    · have hwNot : ∀ x, w ≠ treeRightIdx h x := fun x heq => by
        have := congrArg Fin.val heq; dsimp only [treeRightIdx] at this; omega
      rw [(projRight_insert h _ w).2 hwNot]
      by_cases huR : 1 + binTreeSize h ≤ u.val
      · let u' : Fin (binTreeSize h) := ⟨u.val - (1 + binTreeSize h), sub_right_lt u⟩
        have hueq : u = treeRightIdx h u' := by apply Fin.ext; dsimp only [treeRightIdx, u']; omega
        left
        rw [(projRight_erase h C u).1 u' hueq]
        exact MarkingStep.remove _ u'
      · right
        exact (projRight_erase h C u).2 (fun x heq => by
          have := congrArg Fin.val heq; dsimp only [treeRightIdx] at this; omega)
  | @slideRight u v w hu hv hR =>
    by_cases hwR : 1 + binTreeSize h ≤ w.val
    · obtain ⟨u', v', w', rfl, rfl, rfl, hR'⟩ := hRelRight hR hwR
      left
      rw [(projRight_insert h _ _).1 w' rfl, (projRight_erase h C _).1 v' rfl]
      exact MarkingStep.slideRight _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hR'
    · have hwNot : ∀ x, w ≠ treeRightIdx h x := fun x heq => by
        have := congrArg Fin.val heq; dsimp only [treeRightIdx] at this; omega
      rw [(projRight_insert h _ w).2 hwNot]
      by_cases hvR : 1 + binTreeSize h ≤ v.val
      · let v' : Fin (binTreeSize h) := ⟨v.val - (1 + binTreeSize h), sub_right_lt v⟩
        have hveq : v = treeRightIdx h v' := by apply Fin.ext; dsimp only [treeRightIdx, v']; omega
        left
        rw [(projRight_erase h C v).1 v' hveq]
        exact MarkingStep.remove _ v'
      · right
        exact (projRight_erase h C v).2 (fun x heq => by
          have := congrArg Fin.val heq; dsimp only [treeRightIdx] at this; omega)
  | remove x =>
    by_cases hxR : 1 + binTreeSize h ≤ x.val
    · let x' : Fin (binTreeSize h) := ⟨x.val - (1 + binTreeSize h), sub_right_lt x⟩
      have hxeq : x = treeRightIdx h x' := by apply Fin.ext; dsimp only [treeRightIdx, x']; omega
      left
      rw [(projRight_erase h C x).1 x' hxeq]
      exact MarkingStep.remove _ x'
    · right
      exact (projRight_erase h C x).2 (fun z heq => by
        have := congrArg Fin.val heq; dsimp only [treeRightIdx] at this; omega)

/-- Last-empty-index helper on `0 .. m`: if `P 0` holds and `¬ P m` holds, there is a largest
`t < m` with `P t` and `∀ j, t < j → j ≤ m → ¬ P j`. -/
private theorem exists_last_true (P : Nat → Prop) [DecidablePred P] :
    ∀ m : Nat, P 0 → ¬ P m → ∃ t < m, P t ∧ ∀ j, t < j → j ≤ m → ¬ P j := by
  intro m
  induction m with
  | zero => intro h0 hn0; exact absurd h0 hn0
  | succ m ih =>
    intro h0 hnm1
    by_cases hm : P m
    · refine ⟨m, Nat.lt_succ_self m, hm, fun j hmj hjle => ?_⟩
      have : j = m + 1 := by omega
      subst this
      exact hnm1
    · obtain ⟨t, htm, ht, hmax⟩ := ih h0 hm
      refine ⟨t, Nat.lt_succ_of_lt htm, ht, fun j htj hjle => ?_⟩
      by_cases hjeq : j = m + 1
      · subst hjeq; exact hnm1
      · exact hmax j htj (by omega)

/-- **Exact Complete Binary Tree Pebbling Lower Bound:**
Every marking strategy pebbling the root of `completeBinTree h` uses at least `h + 1` pebbles. -/
theorem completeBinTree_lower_bound :
    ∀ (h : Nat) (strat : MarkingStrategy (completeBinTree h)),
      PebblesTarget (completeBinTree h) strat → h + 1 ≤ strat.pebSpace := by
  intro h
  induction h with
  | zero =>
    intro strat ⟨t, htT, k, hk, hmem⟩
    have hcard : 1 ≤ (strat.cfg k).card := Finset.card_pos.mpr ⟨t, hmem⟩
    exact le_trans hcard (strat.card_le_pebSpace hk)
  | succ h ih =>
    intro strat ⟨target, htT, k, hk_len, ht_mem⟩
    have ht_root : target = treeRoot (h + 1) := Finset.mem_singleton.mp htT
    subst ht_root
    -- Find first step `t₀ + 1 ≤ k` where `treeRoot (h + 1)` enters the configuration
    have h0_not : treeRoot (h + 1) ∉ strat.cfg 0 := by
      rw [strat.init_empty]; exact Finset.notMem_empty _
    have hfirst : ∀ m, treeRoot (h + 1) ∉ strat.cfg 0 → treeRoot (h + 1) ∈ strat.cfg m →
        ∃ t₀ < m, treeRoot (h + 1) ∉ strat.cfg t₀ ∧ treeRoot (h + 1) ∈ strat.cfg (t₀ + 1) := by
      intro m
      induction m with
      | zero => intro h0 hm; exact absurd hm h0
      | succ m ih_m =>
        intro h0 hm1
        by_cases hm : treeRoot (h + 1) ∈ strat.cfg m
        · obtain ⟨t₀, ht₀, h1, h2⟩ := ih_m h0 hm
          exact ⟨t₀, Nat.lt_succ_of_lt ht₀, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, hm, hm1⟩
    obtain ⟨t₀, ht₀k, hnot_t₀, hmem_t₀1⟩ := hfirst k h0_not ht_mem
    have hstep := strat.step_valid t₀ (lt_of_lt_of_le ht₀k hk_len)
    have hroot_not_src : treeRoot (h + 1) ∉ (completeBinTree (h + 1)).S := by
      intro hs
      rcases Finset.mem_union.mp hs with hsL | hsR
      · rcases Finset.mem_image.mp hsL with ⟨x, _, heq⟩
        have hv := congrArg Fin.val heq
        dsimp only [treeLeftIdx, treeRoot] at hv; omega
      · rcases Finset.mem_image.mp hsR with ⟨x, _, heq⟩
        have hv := congrArg Fin.val heq
        dsimp only [treeRightIdx, treeRoot] at hv; omega
    -- Hence both `leftRoot` and `rightRoot` are pebbled at `t₀`
    have hchildren : treeLeftIdx h (treeRoot h) ∈ strat.cfg t₀ ∧
        treeRightIdx h (treeRoot h) ∈ strat.cfg t₀ := by
      rcases hstep.mem_cases hmem_t₀1 with hprev | hsrc | ⟨u, hu, v, hv, hR⟩
      · exact absurd hprev hnot_t₀
      · exact absurd hsrc hroot_not_src
      · dsimp only [completeBinTree, treeRoot] at hR
        simp only [↓reduceIte, decide_eq_true_eq] at hR
        have hu_eq : u = treeLeftIdx h (treeRoot h) := by
          apply Fin.ext; dsimp only [treeLeftIdx, treeRoot]; exact hR.1
        have hv_eq : v = treeRightIdx h (treeRoot h) := by
          apply Fin.ext; dsimp only [treeRightIdx, treeRoot]; omega
        exact ⟨hu_eq ▸ hu, hv_eq ▸ hv⟩
    have hL0 : projLeft h (strat.cfg 0) = ∅ := by
      rw [strat.init_empty]; ext x; simp [projLeft]
    have hR0 : projRight h (strat.cfg 0) = ∅ := by
      rw [strat.init_empty]; ext x; simp [projRight]
    have hLt₀ : projLeft h (strat.cfg t₀) ≠ ∅ := by
      intro hemp
      have hmemL : treeRoot h ∈ projLeft h (strat.cfg t₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchildren.1⟩
      rw [hemp] at hmemL
      exact Finset.notMem_empty _ hmemL
    have hRt₀ : projRight h (strat.cfg t₀) ≠ ∅ := by
      intro hemp
      have hmemR : treeRoot h ∈ projRight h (strat.cfg t₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchildren.2⟩
      rw [hemp] at hmemR
      exact Finset.notMem_empty _ hmemR
    obtain ⟨tL, htLt₀, hL_empty, hL_after⟩ :=
      exists_last_true (fun t => projLeft h (strat.cfg t) = ∅) t₀ hL0 hLt₀
    obtain ⟨tR, htRt₀, hR_empty, hR_after⟩ :=
      exists_last_true (fun t => projRight h (strat.cfg t) = ∅) t₀ hR0 hRt₀
    by_cases horder : tL ≤ tR
    · -- Right subtree is pebbled from scratch on `[tR, t₀]` while left subtree is non-empty on `(tR, t₀]`
      let Llen := t₀ - tR
      let fR : Nat → Finset (Fin (binTreeSize h)) := fun i => projRight h (strat.cfg (tR + i))
      have hfR0 : fR 0 = ∅ := by simpa [fR] using hR_empty
      have hfR_steps : ∀ i < Llen, MarkingStep (completeBinTree h) (fR i) (fR (i + 1)) ∨
          fR (i + 1) = fR i := by
        intro i hi
        have hti : tR + i < strat.len := by omega
        have hEq : tR + (i + 1) = (tR + i) + 1 := by omega
        dsimp only [fR]
        rw [hEq]
        exact projRight_step h (strat.step_valid (tR + i) hti)
      obtain ⟨segR, hsegR_le⟩ := compressStutter Llen fR hfR0 hfR_steps
      have hTargetR : PebblesTarget (completeBinTree h) segR.toStrategy := by
        refine ⟨treeRoot h, ?_, segR.len, le_refl _, ?_⟩
        · cases h <;> exact Finset.mem_singleton_self _
        · change treeRoot h ∈ segR.cfg segR.len
          rw [segR.final_eq]
          dsimp only [fR, Llen]
          have heq : tR + (t₀ - tR) = t₀ := by omega
          rw [heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchildren.2⟩
      have hlb := ih segR.toStrategy hTargetR
      rw [MarkingSeg.toStrategy_pebSpace] at hlb
      have hsup_ge : h + 1 ≤ (Finset.range (Llen + 1)).sup (fun i => (fR i).card) :=
        le_trans hlb hsegR_le
      have hne_range : (Finset.range (Llen + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup _ hne_range (fun i => (fR i).card)
      have hi_le : i ≤ Llen := by
        have := Finset.mem_range.mp hi_mem; omega
      have hR_card : h + 1 ≤ (fR i).card := by omega
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        rw [hfR0, Finset.card_empty] at hR_card
        omega
      have hL_nonempty : (projLeft h (strat.cfg (tR + i))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        exact hL_after (tR + i) (by omega) (by omega)
      have hL_card : 1 ≤ (projLeft h (strat.cfg (tR + i))).card :=
        Finset.card_pos.mpr hL_nonempty
      have hboth := card_projLeft_add_projRight_le h (strat.cfg (tR + i))
      have hcard_le := strat.card_le_pebSpace (t := tR + i) (by omega)
      dsimp only [fR] at hR_card
      omega
    · -- Symmetric case `tR < tL`: left subtree is pebbled on `[tL, t₀]` while right is non-empty on `(tL, t₀]`
      let Llen := t₀ - tL
      let fL : Nat → Finset (Fin (binTreeSize h)) := fun i => projLeft h (strat.cfg (tL + i))
      have hfL0 : fL 0 = ∅ := by simpa [fL] using hL_empty
      have hfL_steps : ∀ i < Llen, MarkingStep (completeBinTree h) (fL i) (fL (i + 1)) ∨
          fL (i + 1) = fL i := by
        intro i hi
        have hti : tL + i < strat.len := by omega
        have hEq : tL + (i + 1) = (tL + i) + 1 := by omega
        dsimp only [fL]
        rw [hEq]
        exact projLeft_step h (strat.step_valid (tL + i) hti)
      obtain ⟨segL, hsegL_le⟩ := compressStutter Llen fL hfL0 hfL_steps
      have hTargetL : PebblesTarget (completeBinTree h) segL.toStrategy := by
        refine ⟨treeRoot h, ?_, segL.len, le_refl _, ?_⟩
        · cases h <;> exact Finset.mem_singleton_self _
        · change treeRoot h ∈ segL.cfg segL.len
          rw [segL.final_eq]
          dsimp only [fL, Llen]
          have heq : tL + (t₀ - tL) = t₀ := by omega
          rw [heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchildren.1⟩
      have hlb := ih segL.toStrategy hTargetL
      rw [MarkingSeg.toStrategy_pebSpace] at hlb
      have hsup_ge : h + 1 ≤ (Finset.range (Llen + 1)).sup (fun i => (fL i).card) :=
        le_trans hlb hsegL_le
      have hne_range : (Finset.range (Llen + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup _ hne_range (fun i => (fL i).card)
      have hi_le : i ≤ Llen := by
        have := Finset.mem_range.mp hi_mem; omega
      have hL_card : h + 1 ≤ (fL i).card := by omega
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        rw [hfL0, Finset.card_empty] at hL_card
        omega
      have hR_nonempty : (projRight h (strat.cfg (tL + i))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        exact hR_after (tL + i) (by omega) (by omega)
      have hR_card : 1 ≤ (projRight h (strat.cfg (tL + i))).card :=
        Finset.card_pos.mpr hR_nonempty
      have hboth := card_projLeft_add_projRight_le h (strat.cfg (tL + i))
      have hcard_le := strat.card_le_pebSpace (t := tL + i) (by omega)
      dsimp only [fL] at hL_card
      omega

/-- Exact minimum pebble space of `completeBinTree h` is `h + 1 = Nat.log 2 (binTreeSize h + 1)`. -/
theorem completeBinTree_exact_min_space (h : Nat) :
    HasMinPebbleSpace (completeBinTree h) (h + 1) ∧
    h + 1 = Nat.log 2 (binTreeSize h + 1) := by
  refine ⟨⟨completeBinTree_upper_bound h, completeBinTree_lower_bound h⟩, ?_⟩
  rw [card_completeBinTree]
  have hpos : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
  have heq : 2 ^ (h + 1) - 1 + 1 = 2 ^ (h + 1) := by omega
  rw [heq, Nat.log_pow (by omega)]

/-! ## Section 4: Linear Chain Path System (`O(1)` Exact Space) -/

/-- Linear chain path system `chainPS m` on `m + 1` nodes `0 → 1 → ... → m`:
- source `S = {0}`;
- target `T = {m}`;
- relation `R u v w = true` iff `u = v` and `w = u + 1`. -/
def chainPS (m : Nat) : PathSystem (m + 1) where
  S := {⟨0, Nat.zero_lt_succ m⟩}
  T := {⟨m, Nat.lt_succ_self m⟩}
  R := fun u v w => decide (u.val = v.val ∧ w.val = u.val + 1)

/-- Explicit `1`-pebble sliding strategy for `chainPS m`: places `0`, then slides the single
pebble forward along `0 → 1 → ... → m`. -/
def chainStrategy (m : Nat) : MarkingStrategy (chainPS m) where
  len := m + 1
  cfg := fun t =>
    if t = 0 then ∅
    else if ht : t - 1 < m + 1 then {⟨t - 1, ht⟩}
    else {⟨m, Nat.lt_succ_self m⟩}
  init_empty := rfl
  step_valid := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0
      simp only [↓reduceIte, Nat.zero_add, one_ne_zero, Nat.sub_self, Nat.zero_lt_succ, ↓reduceDIte]
      have hEq : ({⟨0, Nat.zero_lt_succ m⟩} : Finset (Fin (m + 1))) =
          insert ⟨0, Nat.zero_lt_succ m⟩ ∅ := rfl
      rw [hEq]
      exact MarkingStep.placeSource ∅ (Finset.mem_singleton_self _)
    · have ht1 : t - 1 < m + 1 := by omega
      have ht2 : t < m + 1 := by omega
      have hsucc : t + 1 - 1 = t := Nat.add_sub_cancel t 1
      have hneq0 : t + 1 ≠ 0 := by omega
      simp only [h0, ↓reduceIte, ht1, ↓reduceDIte, hneq0, hsucc, ht2]
      let u : Fin (m + 1) := ⟨t - 1, ht1⟩
      let w : Fin (m + 1) := ⟨t, ht2⟩
      have hR : (chainPS m).R u u w = true := by
        simp [chainPS, u, w]; omega
      have hEq : ({w} : Finset (Fin (m + 1))) = insert w (({u} : Finset (Fin (m + 1))).erase u) := by
        simp
      rw [hEq]
      exact MarkingStep.slideLeft {u} (Finset.mem_singleton_self u) (Finset.mem_singleton_self u) hR

/-- `chainPS m` has exact minimum marking-game space `1 = O(1)`. -/
theorem chainPS_exact_min_space (m : Nat) :
    HasMinPebbleSpace (chainPS m) 1 := by
  constructor
  · refine ⟨chainStrategy m, ⟨⟨m, Nat.lt_succ_self m⟩, Finset.mem_singleton_self _, m + 1,
      le_refl _, ?_⟩, ?_⟩
    · dsimp only [chainStrategy]
      have h2 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      simp [h2]
    · rw [MarkingStrategy.pebSpace_le_iff]
      intro t _
      dsimp only [chainStrategy]
      split_ifs <;> simp
  · intro strat ⟨target, _, k, hk, hmem⟩
    have hcard : 1 ≤ (strat.cfg k).card := Finset.card_pos.mpr ⟨target, hmem⟩
    exact le_trans hcard (strat.card_le_pebSpace hk)

/-! ## Section 5: Polylogarithmic Separation and Exact Space-Hierarchy Theorem -/

/-- Auxiliary elementary bound: for every `a ≥ 1`, `a + 1 ≤ 2 ^ a`. -/
private theorem add_one_le_two_pow (a : Nat) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    omega

/-- Auxiliary quadratic-vs-exponential bound: `3 * r ^ 2 ≤ 2 ^ r` for all `r ≥ 8`. -/
private theorem three_mul_sq_le_two_pow : ∀ r : Nat, 8 ≤ r → 3 * r ^ 2 ≤ 2 ^ r := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro hr
    by_cases h8 : r < 8
    · have hr7 : r = 7 := by omega
      subst hr7
      decide
    · have hr8 : 8 ≤ r := by omega
      have hih := ih hr8
      have hsq : 3 * (r + 1) ^ 2 ≤ 2 * (3 * r ^ 2) := by nlinarith
      rw [pow_succ 2 r]
      omega

/-- Auxiliary exponential-vs-polynomial separation: for every constant `C` and degree `k`,
there exists `m ≥ 1` such that `C * (2 * m + 3) ^ k < 2 ^ m`. -/
theorem exists_two_pow_gt_poly (C k : Nat) :
    ∃ m : Nat, 1 ≤ m ∧ C * (2 * m + 3) ^ k < 2 ^ m := by
  let r := C + k + 8
  refine ⟨2 ^ r, Nat.one_le_two_pow, ?_⟩
  have hr8 : 8 ≤ r := by omega
  have h2r : 3 * r ^ 2 ≤ 2 ^ r := three_mul_sq_le_two_pow r hr8
  have hbase : 2 * 2 ^ r + 3 ≤ 2 ^ (r + 2) := by
    have hpow_ge : 4 ≤ 2 ^ r := by
      calc 4 ≤ 3 * r ^ 2 := by nlinarith
        _ ≤ 2 ^ r := h2r
    have h4 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
    omega
  have hC : C < 2 ^ C := by
    have := add_one_le_two_pow C
    omega
  have hpow : (2 * 2 ^ r + 3) ^ k ≤ 2 ^ (k * (r + 2)) := by
    calc
      (2 * 2 ^ r + 3) ^ k ≤ (2 ^ (r + 2)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 2 ^ ((r + 2) * k) := (pow_mul 2 (r + 2) k).symm
      _ = 2 ^ (k * (r + 2)) := by rw [Nat.mul_comm]
  have hexp : C + k * (r + 2) ≤ 2 ^ r := by
    have hCr : C ≤ r := by omega
    have hkr : k ≤ r := by omega
    have h1 : C + k * (r + 2) ≤ 3 * r ^ 2 := by nlinarith
    exact le_trans h1 h2r
  have hpos : 0 < 2 ^ (k * (r + 2)) := Nat.pos_of_ne_zero (by positivity)
  calc
    C * (2 * 2 ^ r + 3) ^ k
      ≤ C * 2 ^ (k * (r + 2)) := Nat.mul_le_mul_left C hpow
    _ < 2 ^ C * 2 ^ (k * (r + 2)) := Nat.mul_lt_mul_of_pos_right hC hpos
    _ = 2 ^ (C + k * (r + 2)) := (pow_add 2 C (k * (r + 2))).symm
    _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by omega) hexp

/-- **Cook (1974) Exact Pyramid Space vs. Tree and Chain Hierarchy (`cook74_pyramid_exact_min_space`):**
Unites the exact marking-game pebble complexities of the three canonical path-system families:
1. **Pyramid (`pyramidPS h`):** `(h + 1)(h + 2) / 2` nodes (`(h + 1)^2 ≤ 2 * n ≤ 2 * (h + 1)^2`),
   exact minimum pebble space `h + 1 = Θ(√n)`;
2. **Complete binary tree (`completeBinTree h`):** `2^(h + 1) - 1` nodes, exact minimum pebble
   space `h + 1 = Nat.log 2 (n + 1) = Θ(log n)`;
3. **Linear chain (`chainPS m`):** `m + 1` nodes, exact minimum pebble space `1 = O(1)`;
4. **Super-polylogarithmic pyramid lower bound:** for every constant `C` and exponent `k`,
   there exists a height `h` such that every target-pebbling strategy for `pyramidPS h` uses
   strictly more than `C * (Nat.log 2 (pyramidSize h) + 1) ^ k` pebbles. -/
theorem cook74_pyramid_exact_min_space :
    (∀ h : Nat,
      HasMinPebbleSpace (pyramidPS h) (h + 1) ∧
      (h + 1) ^ 2 ≤ 2 * pyramidSize h ∧
      2 * pyramidSize h ≤ 2 * (h + 1) ^ 2) ∧
    (∀ h : Nat,
      HasMinPebbleSpace (completeBinTree h) (h + 1) ∧
      binTreeSize h = 2 ^ (h + 1) - 1 ∧
      h + 1 = Nat.log 2 (binTreeSize h + 1)) ∧
    (∀ m : Nat, HasMinPebbleSpace (chainPS m) 1) ∧
    (∀ C k : Nat, ∃ h : Nat,
      C * (Nat.log 2 (pyramidSize h) + 1) ^ k < h + 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun m => chainPS_exact_min_space m, fun C k => ?_⟩
  · refine ⟨pyramidPS_exact_min_space h, ?_, ?_⟩
    · have heven : 2 ∣ (h + 1) * (h + 2) := by
        rcases Nat.even_or_odd h with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨(q + 1) * (2 * q + 1), by ring⟩
        · exact ⟨(q + 1) * (2 * q + 3), by ring⟩
      have h2 : 2 * pyramidSize h = (h + 1) * (h + 2) := by
        rw [card_pyramidPS]
        exact Nat.mul_div_cancel' heven
      rw [h2]
      nlinarith
    · have heven : 2 ∣ (h + 1) * (h + 2) := by
        rcases Nat.even_or_odd h with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨(q + 1) * (2 * q + 1), by ring⟩
        · exact ⟨(q + 1) * (2 * q + 3), by ring⟩
      have h2 : 2 * pyramidSize h = (h + 1) * (h + 2) := by
        rw [card_pyramidPS]
        exact Nat.mul_div_cancel' heven
      rw [h2]
      nlinarith
  · obtain ⟨hmin, hlog⟩ := completeBinTree_exact_min_space h
    exact ⟨hmin, card_completeBinTree h, hlog⟩
  · obtain ⟨m, hm1, hgt⟩ := exists_two_pow_gt_poly C k
    refine ⟨2 ^ m - 1, ?_⟩
    have hm_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hh1 : (2 ^ m - 1) + 1 = 2 ^ m := by omega
    have hsz_le : pyramidSize (2 ^ m - 1) ≤ 2 ^ (2 * m + 1) := by
      have heven : 2 ∣ ((2 ^ m - 1) + 1) * ((2 ^ m - 1) + 2) := by
        rw [hh1]
        have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
        exact dvd_mul_of_dvd_left h2 _
      have h2 : 2 * pyramidSize (2 ^ m - 1) = 2 ^ m * (2 ^ m + 1) := by
        rw [card_pyramidPS, Nat.mul_div_cancel' heven, hh1]
        have : 2 ^ m - 1 + 2 = 2 ^ m + 1 := by omega
        rw [this]
      have hle : 2 ^ m * (2 ^ m + 1) ≤ 2 * 2 ^ (2 * m + 1) := by
        have h1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
        calc
          2 ^ m * (2 ^ m + 1) ≤ 2 ^ m * 2 ^ (m + 1) := Nat.mul_le_mul_left _ h1
          _ = 2 ^ (m + (m + 1)) := (pow_add 2 m (m + 1)).symm
          _ = 2 ^ (2 * m + 1) := by congr 1; omega
          _ ≤ 2 * 2 ^ (2 * m + 1) := by omega
      omega
    have hlog_le : Nat.log 2 (pyramidSize (2 ^ m - 1)) ≤ 2 * m + 1 := by
      calc
        Nat.log 2 (pyramidSize (2 ^ m - 1))
          ≤ Nat.log 2 (2 ^ (2 * m + 1)) := Nat.log_mono_right hsz_le
        _ = 2 * m + 1 := Nat.log_pow (by omega) _
    have hbase : Nat.log 2 (pyramidSize (2 ^ m - 1)) + 1 ≤ 2 * m + 3 := by omega
    have hpow_le : (Nat.log 2 (pyramidSize (2 ^ m - 1)) + 1) ^ k ≤ (2 * m + 3) ^ k :=
      Nat.pow_le_pow_left hbase k
    have hmul_le : C * (Nat.log 2 (pyramidSize (2 ^ m - 1)) + 1) ^ k ≤ C * (2 * m + 3) ^ k :=
      Nat.mul_le_mul_left C hpow_le
    rw [hh1]
    exact lt_of_le_of_lt hmul_le hgt

end Cook74PyramidPebbleLowerBoundCore

end PNP
