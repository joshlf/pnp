/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MM69HonestyTheoremCore

/-!
# McCreight–Meyer Union Theorem, Structural Corollaries, and Sharpness

This module formalizes **Flagship Theorem 2** of Edward M. McCreight and Albert R. Meyer,
*"Classes of computable functions defined by bounds on computation"*,
*Proceedings of the 1st Annual ACM Symposium on Theory of Computing (STOC '69)*,
pp. 79–88 (1969), `doi:10.1145/800169.805423`:

## Main Results

1. **Executable Finite-Injury Priority-Queue Construction (`unionStage`, `unionBound`):**
   - Parameterized over an arbitrary decidable step-bound oracle `stepLeB : ℕ → ℕ → ℕ → Bool` and
     bound family `t : ℕ → ℕ → ℕ`, so the exact same code supports both the general abstract
     theorem (`stepLeB := Φ.stepLeCheck`) and kernel-checked `rfl`/`decide` prefix simulations.
   - Proves permanent cancellation (`not_mem_after_chosen`), strict injectivity of chosen pairs
     (`unionChosen_injective`), and finite-cutoff stabilization (`exists_after_chosen_le`).
2. **Flagship Theorem 2 — McCreight–Meyer Union Theorem (`mccreight_meyer_union_theorem`):**
   - For every abstract Blum complexity measure `Φ` and every computably indexed pointwise
     non-decreasing sequence `t : ℕ → ℕ → ℕ` (`∀ i x, t i x ≤ t (i + 1) x`), constructs a single
     total computable bound `T := unionBound Φ.stepLeCheck t` satisfying
     `ComplexityClass Φ T = ⋃ i, ComplexityClass Φ (t i)`.
   - Combines with Flagship Theorem 1 (`mccreight_meyer_honest_union_theorem`) to produce a single
     `g`-honest bound `H` naming the exact union `⋃ i, ComplexityClass Φ (t i)`.
3. **Immediate Structural Corollaries (`P`, `EXP`, `PSPACE`, `L_poly` Analogues):**
   - Instantiates the Union Theorem on the polynomial family `n ^ k + k` (`PolyClass Φ`, modeling
     `P` for time measures and `PSPACE` for space measures), the exponential family
     `2 ^ (n ^ k + k)` (`ExpClass Φ`, modeling `EXP`), and the polylogarithmic family
     `(Nat.log2 n + 1) ^ k + k` (`PolyLogClass Φ`, modeling `L_poly`).
4. **Strictness & Sharpness Counterexamples:**
   - Proves `poly_union_bound_escapes_every_tier`: the polynomial union bound `T` eventually
     strictly dominates every `polyFamily k` (and even every constant multiple `c * polyFamily k`).
   - Proves `union_all_computable_not_single_class`: dropping the computably indexed / r.e.
     hypothesis fails because the union over all total computable bounds equals all computable
     functions, whereas every `ComplexityClass Φ T` omits a computable function.
   - Proves `non_monotone_family_breaks_union_construction`: dropping monotonicity on an explicit
     computable family collapses `unionBound` to `0` almost everywhere in `stepCountMeasure`,
     yielding an empty complexity class while tier `0` is nonempty.
   - Provides kernel-checked `rfl`/`decide` witnesses simulating finite prefixes of `unionStage` /
     `unionBound` and exact `stepCountCheck` evaluations on sample `Nat.Partrec.Code` programs.
-/

namespace PNP.MM69UnionTheoremAndSharpnessTheorem

open Nat.Partrec (Code)
open PNP.MM69BlumMeasureAndHonestyCore
open PNP.MM69HonestyTheoremCore

/-! ## Section 1: Executable Priority-Queue Construction and Invariants -/

/-- New candidate pairs `(0, x), (1, x), ..., (x, x)` entering the priority queue at stage `x`. -/
def stageNewPairs (x : ℕ) : List (ℕ × ℕ) :=
  (List.range (x + 1)).map (fun e => (e, x))

/-- Membership characterization for `stageNewPairs x`. -/
theorem mem_stageNewPairs (x : ℕ) (p : ℕ × ℕ) :
    p ∈ stageNewPairs x ↔ p.1 ≤ x ∧ p.2 = x := by
  simp only [stageNewPairs, List.mem_map, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨he, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, by cases p; cases h2; rfl⟩

/-- Qualifying test at stage `x`: checks whether `t p.2 x < Φ_{p.1}(x) ≤ t x x`. -/
def unionQual (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ) (p : ℕ × ℕ) : Bool :=
  !stepLeB p.1 x (t p.2 x) && stepLeB p.1 x (t x x)

/-- Single fold step selecting a qualifying pair with minimal second coordinate. -/
def pickStep (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ)
    (best : Option (ℕ × ℕ)) (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if unionQual stepLeB t x p then
    match best with
    | none => some p
    | some q => if p.2 < q.2 then some p else some q
  else
    best

/-- Picks a qualifying pair `(e*, i*)` from `pool` with minimal second coordinate `i*`,
or `none` if no pair in `pool` qualifies. -/
def pickMinQual (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ)
    (pool : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  pool.foldl (pickStep stepLeB t x) none

/-- Removes all occurrences of `target` from `pool`. -/
def removePair (target : ℕ × ℕ) (pool : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  pool.filter (fun p => p != target)

/-- One stage of the McCreight–Meyer Union priority queue: returns `(chosen?, nextActiveList)`. -/
def unionStage (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ)
    (active : List (ℕ × ℕ)) : Option (ℕ × ℕ) × List (ℕ × ℕ) :=
  let pool := active ++ stageNewPairs x
  match pickMinQual stepLeB t x pool with
  | none => (none, pool)
  | some chosen => (some chosen, removePair chosen pool)

/-- Active pair list immediately before stage `x` (initially empty at `x = 0`). -/
def unionActiveBefore (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | x + 1 => (unionStage stepLeB t x (unionActiveBefore stepLeB t x)).2

/-- The optional cancelled pair `(e*, i*)` selected at stage `x`. -/
def unionChosen (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ) : Option (ℕ × ℕ) :=
  (unionStage stepLeB t x (unionActiveBefore stepLeB t x)).1

/-- The McCreight–Meyer Union bound `T(x)`: equals `t chosen.2 x` when `chosen` is cancelled at
stage `x`, and `t x x` when no pair qualifies. -/
def unionBound (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ) : ℕ :=
  match unionChosen stepLeB t x with
  | none => t x x
  | some chosen => t chosen.2 x

/-- Helper invariant for `List.foldl (pickStep ...)`: every returned `some r` either came from
`init` or is a qualifying element of `L`, and its second coordinate is at most that of every
qualifying element of `L` (and of `init`, if `init = some q`). -/
theorem foldl_pickStep_spec (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (init : Option (ℕ × ℕ)),
      (∀ r, L.foldl (pickStep stepLeB t x) init = some r →
        (init = some r ∨ (r ∈ L ∧ unionQual stepLeB t x r = true)) ∧
        (∀ q, init = some q → r.2 ≤ q.2) ∧
        (∀ q ∈ L, unionQual stepLeB t x q = true → r.2 ≤ q.2)) ∧
      (L.foldl (pickStep stepLeB t x) init = none →
        init = none ∧ ∀ q ∈ L, unionQual stepLeB t x q = false)
  | [], init => by
    constructor
    · intro r hr
      simp only [List.foldl_nil] at hr
      refine ⟨Or.inl hr, fun q hq => by rw [hr] at hq; cases hq; exact le_rfl, fun _ h => by cases h⟩
    · intro h
      simp only [List.foldl_nil] at h
      exact ⟨h, fun _ hm => by cases hm⟩
  | p :: rest, init => by
    have ih := foldl_pickStep_spec stepLeB t x rest (pickStep stepLeB t x init p)
    constructor
    · intro r hr
      simp only [List.foldl_cons] at hr
      obtain ⟨hsrc, hle_init, hle_rest⟩ := ih.1 r hr
      have hp_step : ∀ {q}, pickStep stepLeB t x init p = some q →
          (init = some q ∨ (q = p ∧ unionQual stepLeB t x p = true)) ∧
          (∀ q₀, init = some q₀ → q.2 ≤ q₀.2) ∧
          (unionQual stepLeB t x p = true → q.2 ≤ p.2) := by
        intro q hq
        unfold pickStep at hq
        by_cases hqp : unionQual stepLeB t x p = true
        · simp only [hqp, ↓reduceIte] at hq
          cases init with
          | none =>
            cases hq
            exact ⟨Or.inr ⟨rfl, hqp⟩, fun _ h => absurd h (by simp), fun _ => le_rfl⟩
          | some q₀ =>
            by_cases hlt : p.2 < q₀.2
            · simp only [hlt, ↓reduceIte, Option.some.injEq] at hq
              subst hq
              refine ⟨Or.inr ⟨rfl, hqp⟩, fun q₁ h1 => ?_, fun _ => le_rfl⟩
              cases h1; exact le_of_lt hlt
            · simp only [hlt, ↓reduceIte, Option.some.injEq] at hq
              subst hq
              refine ⟨Or.inl rfl, fun q₁ h1 => ?_, fun _ => Nat.le_of_not_lt hlt⟩
              cases h1; exact le_rfl
        · have hbf : unionQual stepLeB t x p = false := Bool.eq_false_iff.mpr hqp
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hq
          exact ⟨Or.inl hq, fun q₁ h1 => by rw [hq] at h1; cases h1; exact le_rfl,
            fun ht => absurd ht hqp⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hsrc with hfrom | ⟨hmem, hqual⟩
        · rcases (hp_step hfrom).1 with hi | ⟨rfl, hqp⟩
          · exact Or.inl hi
          · exact Or.inr ⟨List.mem_cons_self, hqp⟩
        · exact Or.inr ⟨List.mem_cons_of_mem p hmem, hqual⟩
      · intro q₀ hq₀
        cases hps : pickStep stepLeB t x init p with
        | none =>
          unfold pickStep at hps
          by_cases hqp : unionQual stepLeB t x p = true
          · simp only [hqp, ↓reduceIte, hq₀] at hps
            split_ifs at hps
          · simp [hqp, hq₀] at hps
        | some q₁ =>
          exact le_trans (hle_init q₁ hps) ((hp_step hps).2.1 q₀ hq₀)
      · intro q hq hqq
        rcases List.mem_cons.mp hq with hEq | hmem
        · subst hEq
          cases hps : pickStep stepLeB t x init q with
          | none =>
            unfold pickStep at hps
            simp only [hqq, ↓reduceIte] at hps
            cases init with
            | none => cases hps
            | some q₀ =>
              dsimp only at hps
              split_ifs at hps
          | some q₁ =>
            exact le_trans (hle_init q₁ hps) ((hp_step hps).2.2 hqq)
        · exact hle_rest q hmem hqq
    · intro hnone
      simp only [List.foldl_cons] at hnone
      obtain ⟨hps_none, hrest_false⟩ := ih.2 hnone
      unfold pickStep at hps_none
      by_cases hqp : unionQual stepLeB t x p = true
      · simp only [hqp, ↓reduceIte] at hps_none
        cases init with
        | none => cases hps_none
        | some q₀ =>
          dsimp only at hps_none
          split_ifs at hps_none
      · have hbf : unionQual stepLeB t x p = false := Bool.eq_false_iff.mpr hqp
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hps_none
        refine ⟨hps_none, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact hbf
        · exact hrest_false q hmem

/-- Specification of `pickMinQual` when returning `some r`. -/
theorem pickMinQual_eq_some {stepLeB : ℕ → ℕ → ℕ → Bool} {t : ℕ → ℕ → ℕ} {x : ℕ}
    {pool : List (ℕ × ℕ)} {r : ℕ × ℕ} (h : pickMinQual stepLeB t x pool = some r) :
    r ∈ pool ∧ unionQual stepLeB t x r = true ∧
      ∀ q ∈ pool, unionQual stepLeB t x q = true → r.2 ≤ q.2 := by
  obtain ⟨hsrc, _, hmin⟩ := (foldl_pickStep_spec stepLeB t x pool none).1 r h
  rcases hsrc with hnone | ⟨hmem, hqual⟩
  · cases hnone
  · exact ⟨hmem, hqual, hmin⟩

/-- Specification of `pickMinQual` when returning `none`. -/
theorem pickMinQual_eq_none {stepLeB : ℕ → ℕ → ℕ → Bool} {t : ℕ → ℕ → ℕ} {x : ℕ}
    {pool : List (ℕ × ℕ)} (h : pickMinQual stepLeB t x pool = none) :
    ∀ q ∈ pool, unionQual stepLeB t x q = false :=
  ((foldl_pickStep_spec stepLeB t x pool none).2 h).2

/-- Membership in `removePair target pool`. -/
theorem mem_removePair (target : ℕ × ℕ) (pool : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ removePair target pool ↔ p ∈ pool ∧ p ≠ target := by
  simp [removePair]

/-- Invariant 1: every pair `(e, i)` active before stage `x` satisfies `e ≤ i < x`. -/
theorem mem_unionActiveBefore_bounds (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) :
    ∀ (x : ℕ) (p : ℕ × ℕ), p ∈ unionActiveBefore stepLeB t x → p.1 ≤ p.2 ∧ p.2 < x
  | 0, _, hp => by cases hp
  | x + 1, p, hp => by
    simp only [unionActiveBefore, unionStage] at hp
    have hpool : p ∈ unionActiveBefore stepLeB t x ++ stageNewPairs x := by
      cases hpick : pickMinQual stepLeB t x (unionActiveBefore stepLeB t x ++ stageNewPairs x) with
      | none => simpa [hpick] using hp
      | some chosen =>
        simp only [hpick] at hp
        exact ((mem_removePair chosen _ p).mp hp).1
    rcases List.mem_append.mp hpool with hold | hnew
    · obtain ⟨h1, h2⟩ := mem_unionActiveBefore_bounds stepLeB t x p hold
      exact ⟨h1, Nat.lt_succ_of_lt h2⟩
    · obtain ⟨h1, h2⟩ := (mem_stageNewPairs x p).mp hnew
      exact ⟨by omega, by omega⟩

/-- Invariant 2: any pair `p` chosen at stage `x` belongs to the stage-`x` pool, satisfies
`p.1 ≤ p.2 ≤ x`, qualifies at `x`, and minimizes `q.2` among all qualifying pool elements. -/
theorem unionChosen_spec {stepLeB : ℕ → ℕ → ℕ → Bool} {t : ℕ → ℕ → ℕ} {x : ℕ} {p : ℕ × ℕ}
    (h : unionChosen stepLeB t x = some p) :
    p ∈ unionActiveBefore stepLeB t x ++ stageNewPairs x ∧
    p.1 ≤ p.2 ∧ p.2 ≤ x ∧
    unionQual stepLeB t x p = true ∧
    ∀ q ∈ unionActiveBefore stepLeB t x ++ stageNewPairs x,
      unionQual stepLeB t x q = true → p.2 ≤ q.2 := by
  unfold unionChosen unionStage at h
  cases hpick : pickMinQual stepLeB t x (unionActiveBefore stepLeB t x ++ stageNewPairs x) with
  | none => simp [hpick] at h
  | some r =>
    simp only [hpick, Option.some.injEq] at h
    subst h
    obtain ⟨hmem, hqual, hmin⟩ := pickMinQual_eq_some hpick
    have hbnd : r.1 ≤ r.2 ∧ r.2 ≤ x := by
      rcases List.mem_append.mp hmem with hold | hnew
      · obtain ⟨h1, h2⟩ := mem_unionActiveBefore_bounds stepLeB t x r hold
        exact ⟨h1, le_of_lt h2⟩
      · obtain ⟨h1, h2⟩ := (mem_stageNewPairs x r).mp hnew
        exact ⟨by omega, by omega⟩
    exact ⟨hmem, hbnd.1, hbnd.2, hqual, hmin⟩

/-- Invariant 3 (permanent cancellation): once `p` is chosen at stage `x`, `p` never appears in
`unionActiveBefore` at any later stage `y > x`. -/
theorem not_mem_after_chosen {stepLeB : ℕ → ℕ → ℕ → Bool} {t : ℕ → ℕ → ℕ} {x : ℕ} {p : ℕ × ℕ}
    (h : unionChosen stepLeB t x = some p) :
    ∀ y > x, p ∉ unionActiveBefore stepLeB t y := by
  have hp_le : p.2 ≤ x := (unionChosen_spec h).2.2.1
  intro y hy
  induction y with
  | zero => exact False.elim (Nat.not_lt_zero x hy)
  | succ y ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
    · -- `y > x`: by IH, `p ∉ active y`; and `p ∉ stageNewPairs y` since `p.2 ≤ x < y`:
      have hnot_old : p ∉ unionActiveBefore stepLeB t y := ih hlt
      have hnot_new : p ∉ stageNewPairs y := by
        rw [mem_stageNewPairs]
        omega
      intro hmem
      simp only [unionActiveBefore, unionStage] at hmem
      have hpool : p ∈ unionActiveBefore stepLeB t y ++ stageNewPairs y := by
        cases hpick : pickMinQual stepLeB t y (unionActiveBefore stepLeB t y ++ stageNewPairs y) with
        | none => simpa [hpick] using hmem
        | some chosen =>
          simp only [hpick] at hmem
          exact ((mem_removePair chosen _ p).mp hmem).1
      rcases List.mem_append.mp hpool with h1 | h2
      · exact hnot_old h1
      · exact hnot_new h2
    · -- `y = x`: `p` was removed at stage `x`:
      unfold unionChosen unionStage at h
      cases hpick : pickMinQual stepLeB t x (unionActiveBefore stepLeB t x ++ stageNewPairs x) with
      | none => simp [hpick] at h
      | some r =>
        simp only [hpick, Option.some.injEq] at h
        subst h
        simp only [unionActiveBefore, unionStage, hpick, mem_removePair, ne_eq, not_true_eq_false,
          and_false, not_false_eq_true]

/-- Strict injectivity of `unionChosen`: no pair `p` can be cancelled at two distinct stages. -/
theorem unionChosen_injective {stepLeB : ℕ → ℕ → ℕ → Bool} {t : ℕ → ℕ → ℕ} {x₁ x₂ : ℕ}
    {p : ℕ × ℕ} (h1 : unionChosen stepLeB t x₁ = some p)
    (h2 : unionChosen stepLeB t x₂ = some p) : x₁ = x₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hnot_act := not_mem_after_chosen h1 x₂ hlt
    have hp_le := (unionChosen_spec h1).2.2.1
    have hmem := (unionChosen_spec h2).1
    rcases List.mem_append.mp hmem with hact | hnew
    · exact hnot_act hact
    · have := ((mem_stageNewPairs x₂ p).mp hnew).2
      omega
  · have hnot_act := not_mem_after_chosen h2 x₁ hgt
    have hp_le := (unionChosen_spec h2).2.2.1
    have hmem := (unionChosen_spec h1).1
    rcases List.mem_append.mp hmem with hact | hnew
    · exact hnot_act hact
    · have := ((mem_stageNewPairs x₁ p).mp hnew).2
      omega

/-- Finiteness cutoff: for every tier bound `B : ℕ`, there exists a stage `X_B` after which no
pair `(e, i)` with `i ≤ B` is ever chosen again. -/
theorem exists_after_chosen_le (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (B : ℕ) :
    ∃ X_B : ℕ, ∀ x ≥ X_B, ∀ p, unionChosen stepLeB t x = some p → B < p.2 := by
  classical
  let N := (B + B + 1) ^ 2
  let stageOf : ℕ → ℕ := fun k =>
    if h : ∃ x, unionChosen stepLeB t x = some k.unpair then Classical.choose h + 1 else 0
  obtain ⟨X_B, hX_B⟩ := exists_fin_max N (fun _ => True) stageOf
  refine ⟨X_B, fun x hx p hp => ?_⟩
  by_contra hle
  have hp2 : p.2 ≤ B := Nat.le_of_not_lt hle
  have hp1 : p.1 ≤ B := le_trans (unionChosen_spec hp).2.1 hp2
  let k := Nat.pair p.1 p.2
  have hk_le : k ≤ N := by
    have h1 := pair_lt_sq p.1 p.2
    have h2 : (p.1 + p.2 + 1) ^ 2 ≤ (B + B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact le_of_lt (lt_of_lt_of_le h1 h2)
  have hEx : ∃ x', unionChosen stepLeB t x' = some k.unpair :=
    ⟨x, by simpa [k] using hp⟩
  have huniq : Classical.choose hEx = x :=
    unionChosen_injective (Classical.choose_spec hEx) (by simpa [k] using hp)
  have hst : stageOf k = x + 1 := by
    dsimp only [stageOf]
    rw [dite_eq_left_of_eq_true (eq_true hEx), huniq]
  have hx_lt : x + 1 ≤ X_B := hst ▸ hX_B k hk_le trivial
  omega

/-! ## Section 2: Computability of `unionBound` via Flat Packed-List Recursion -/

/-- Packed `List ℕ` version of `stageNewPairs x`, encoding each `(e, x)` as `Nat.pair e x`. -/
def stageNewPairsPacked (x : ℕ) : List ℕ :=
  (List.range (x + 1)).map (fun e => Nat.pair e x)

/-- Unpairing `stageNewPairsPacked x` recovers `stageNewPairs x`. -/
theorem map_unpair_stageNewPairsPacked (x : ℕ) :
    (stageNewPairsPacked x).map Nat.unpair = stageNewPairs x := by
  simp [stageNewPairsPacked, stageNewPairs]

/-- Packed fold step over `List ℕ` encoding `Option (ℕ × ℕ)` as `Option ℕ`. -/
def pickStepPacked (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ)
    (best : Option ℕ) (pn : ℕ) : Option ℕ :=
  if unionQual stepLeB t x pn.unpair then
    match best with
    | none => some pn
    | some qn => if pn.unpair.2 < qn.unpair.2 then some pn else some qn
  else
    best

/-- Packed version of `pickMinQual` returning `Option ℕ`. -/
def pickMinQualPacked (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ)
    (pool : List ℕ) : Option ℕ :=
  pool.foldl (pickStepPacked stepLeB t x) none

/-- Packed list removal of `target : ℕ` from `pool : List ℕ`. -/
def removePacked (target : ℕ) (pool : List ℕ) : List ℕ :=
  pool.filter (fun pn => pn != target)

/-- Packed version of `unionStage` operating on `List ℕ`. -/
def unionStagePacked (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ)
    (active : List ℕ) : Option ℕ × List ℕ :=
  let pool := active ++ stageNewPairsPacked x
  match pickMinQualPacked stepLeB t x pool with
  | none => (none, pool)
  | some chosen => (some chosen, removePacked chosen pool)

/-- Packed active list before stage `x`. -/
def unionActivePacked (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | x + 1 => (unionStagePacked stepLeB t x (unionActivePacked stepLeB t x)).2

/-- Packed chosen element at stage `x`. -/
def unionChosenPacked (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ) : Option ℕ :=
  (unionStagePacked stepLeB t x (unionActivePacked stepLeB t x)).1

/-- Exact correspondence between `pickMinQualPacked` and `pickMinQual`. -/
theorem map_unpair_pickMinQualPacked (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ)
    (L : List ℕ) :
    (pickMinQualPacked stepLeB t x L).map Nat.unpair =
      pickMinQual stepLeB t x (L.map Nat.unpair) := by
  have hgen : ∀ (L : List ℕ) (init : Option ℕ),
      (L.foldl (pickStepPacked stepLeB t x) init).map Nat.unpair =
        (L.map Nat.unpair).foldl (pickStep stepLeB t x) (init.map Nat.unpair) := by
    intro L
    induction L with
    | nil => intro init; rfl
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]
      congr 1
      unfold pickStepPacked pickStep
      by_cases hq : unionQual stepLeB t x a.unpair = true
      · simp only [hq, ↓reduceIte]
        cases init with
        | none => rfl
        | some qn =>
          by_cases hlt : a.unpair.2 < qn.unpair.2 <;> simp [hlt]
      · have hbf : unionQual stepLeB t x a.unpair = false := Bool.eq_false_iff.mpr hq
        simp [hbf]
  exact hgen L none

/-- Exact correspondence between `removePacked` and `removePair`. -/
theorem map_unpair_removePacked (target : ℕ) (L : List ℕ) :
    (removePacked target L).map Nat.unpair = removePair target.unpair (L.map Nat.unpair) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [removePacked, removePair, List.filter_cons, List.map_cons]
    have hbeq : (a != target) = (a.unpair != target.unpair) := by
      by_cases h : a = target
      · subst h; simp
      · have hne : a.unpair ≠ target.unpair := fun hu => h (by
          rw [← Nat.pair_unpair a, ← Nat.pair_unpair target, hu])
        rw [bne_iff_ne.mpr h, bne_iff_ne.mpr hne]
    rw [hbeq]
    cases h : (a.unpair != target.unpair) with
    | true => simpa [removePacked, removePair] using ih
    | false => simpa [removePacked, removePair] using ih

/-- Exact correspondence between `unionActivePacked` and `unionActiveBefore`. -/
theorem map_unpair_unionActivePacked (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ) :
    (unionActivePacked stepLeB t x).map Nat.unpair = unionActiveBefore stepLeB t x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    simp only [unionActivePacked, unionActiveBefore, unionStagePacked, unionStage]
    have hpool : (unionActivePacked stepLeB t x ++ stageNewPairsPacked x).map Nat.unpair =
        unionActiveBefore stepLeB t x ++ stageNewPairs x := by
      rw [List.map_append, ih, map_unpair_stageNewPairsPacked]
    have hpick := map_unpair_pickMinQualPacked stepLeB t x
      (unionActivePacked stepLeB t x ++ stageNewPairsPacked x)
    rw [hpool] at hpick
    cases hp : pickMinQualPacked stepLeB t x
        (unionActivePacked stepLeB t x ++ stageNewPairsPacked x) with
    | none =>
      rw [hp] at hpick
      simpa [← hpick] using hpool
    | some chosen =>
      rw [hp] at hpick
      have hpick' : pickMinQual stepLeB t x (unionActiveBefore stepLeB t x ++ stageNewPairs x) =
          some chosen.unpair := hpick.symm
      rw [hpick']
      simpa [hpool] using map_unpair_removePacked chosen
        (unionActivePacked stepLeB t x ++ stageNewPairsPacked x)

/-- Exact correspondence between `unionChosenPacked` and `unionChosen`. -/
theorem map_unpair_unionChosenPacked (stepLeB : ℕ → ℕ → ℕ → Bool) (t : ℕ → ℕ → ℕ) (x : ℕ) :
    (unionChosenPacked stepLeB t x).map Nat.unpair = unionChosen stepLeB t x := by
  unfold unionChosenPacked unionChosen unionStagePacked unionStage
  dsimp only
  have hpool : (unionActivePacked stepLeB t x ++ stageNewPairsPacked x).map Nat.unpair =
      unionActiveBefore stepLeB t x ++ stageNewPairs x := by
    rw [List.map_append, map_unpair_unionActivePacked, map_unpair_stageNewPairsPacked]
  have hpick := map_unpair_pickMinQualPacked stepLeB t x
    (unionActivePacked stepLeB t x ++ stageNewPairsPacked x)
  rw [hpool] at hpick
  cases hp : pickMinQualPacked stepLeB t x
      (unionActivePacked stepLeB t x ++ stageNewPairsPacked x) with
  | none =>
    rw [hp] at hpick
    have hpick' : pickMinQual stepLeB t x (unionActiveBefore stepLeB t x ++ stageNewPairs x) = none :=
      hpick.symm
    simp [hpick']
  | some chosen =>
    rw [hp] at hpick
    have hpick' : pickMinQual stepLeB t x (unionActiveBefore stepLeB t x ++ stageNewPairs x) =
        some chosen.unpair := hpick.symm
    simp [hpick']

/-- Helper expressing `List.foldl f init l` via `Nat.rec` on `l.length` and `l[k]?`. -/
theorem list_foldl_eq_nat_rec {β σ : Type*} (f : σ → β → σ) (init : σ) (l : List β) :
    l.foldl f init =
      Nat.rec (motive := fun _ => σ) init
        (fun k acc => match l[k]? with | none => acc | some b => f acc b) l.length := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (f init a)]
    have hshift : ∀ (n : ℕ) (acc₀ : σ),
        Nat.rec (motive := fun _ => σ) (f acc₀ a)
          (fun k acc => match rest[k]? with | none => acc | some b => f acc b) n =
        Nat.rec (motive := fun _ => σ) acc₀
          (fun k acc => match (a :: rest)[k]? with | none => acc | some b => f acc b) (n + 1) := by
      intro n acc₀
      induction n with
      | zero => rfl
      | succ n ihn =>
        change (match rest[n]? with | none => _ | some b => f _ b) =
          (match (a :: rest)[n + 1]? with | none => _ | some b => f _ b)
        rw [ihn, List.getElem?_cons_succ]
    exact hshift rest.length init

/-- Computability of `List.foldl` with an extra `ℕ` parameter, keeping all `Primcodable`
types flat (`ℕ`, `List ℕ`, `Option ℕ`). -/
theorem computable_list_foldl_nat {σ : Type*} [Primcodable σ]
    {f : ℕ → σ → ℕ → σ}
    (hf : Computable (fun p : ℕ × σ => f p.1.unpair.1 p.2 p.1.unpair.2))
    {init : ℕ → σ} (hinit : Computable init) :
    Computable (fun p : ℕ × List ℕ => p.2.foldl (f p.1) (init p.1)) := by
  -- Encode `(a, l) : ℕ × List ℕ` into a single `ℕ` so `Computable.nat_rec` stays flat (`ℕ × (ℕ × σ)`):
  let encPair : ℕ × List ℕ → ℕ := fun p => Nat.pair p.1 (Encodable.encode p.2)
  have henc : Computable encPair :=
    Computable₂.comp Primrec₂.natPair.to_comp Computable.fst
      (Primrec.encode.to_comp.comp Computable.snd)
  let getList : ℕ → List ℕ := fun code => (Encodable.decode (α := List ℕ) code).getD []
  have hgetList : Computable getList := by
    have hdec : Computable (Encodable.decode (α := List ℕ)) := Computable.decode
    exact (Computable.option_casesOn hdec (Computable.const ([] : List ℕ))
      Computable.snd.to₂).of_eq fun code => by
        dsimp only [getList]
        cases Encodable.decode (α := List ℕ) code <;> rfl
  let stepFn : ℕ → ℕ × σ → σ := fun al ks =>
    let a := al.unpair.1
    let l := getList al.unpair.2
    match l[ks.1]? with
    | none => ks.2
    | some b => f a ks.2 b
  have hstep : Computable₂ stepFn := by
    have ha : Computable (fun q : ℕ × (ℕ × σ) => q.1.unpair.1) :=
      unpair1_primrec.to_comp.comp Computable.fst
    have hl : Computable (fun q : ℕ × (ℕ × σ) => getList q.1.unpair.2) :=
      hgetList.comp (unpair2_primrec.to_comp.comp Computable.fst)
    have hk : Computable (fun q : ℕ × (ℕ × σ) => q.2.1) :=
      Computable.fst.comp Computable.snd
    have hs : Computable (fun q : ℕ × (ℕ × σ) => q.2.2) :=
      Computable.snd.comp Computable.snd
    have hopt : Computable (fun q : ℕ × (ℕ × σ) => (getList q.1.unpair.2)[q.2.1]?) :=
      Computable₂.comp Computable.list_getElem? hl hk
    have hsome : Computable₂ (fun q : ℕ × (ℕ × σ) => fun b : ℕ => f q.1.unpair.1 q.2.2 b) := by
      have hab : Computable (fun r : (ℕ × (ℕ × σ)) × ℕ => Nat.pair r.1.1.unpair.1 r.2) :=
        Computable₂.comp Primrec₂.natPair.to_comp
          (ha.comp Computable.fst) Computable.snd
      have harg : Computable (fun r : (ℕ × (ℕ × σ)) × ℕ => (Nat.pair r.1.1.unpair.1 r.2, r.1.2.2)) :=
        hab.pair (hs.comp Computable.fst)
      exact (hf.comp harg).of_eq fun ⟨q, b⟩ => by simp
    exact (Computable.option_casesOn hopt hs hsome).of_eq fun ⟨al, ks⟩ => by
      dsimp only [stepFn]
      cases (getList al.unpair.2)[ks.1]? <;> rfl
  have hrec := Computable.nat_rec
    (f := fun al : ℕ => (getList al.unpair.2).length)
    (g := fun al : ℕ => init al.unpair.1)
    (h := stepFn)
    (Computable.list_length.comp (hgetList.comp unpair2_primrec.to_comp))
    (hinit.comp unpair1_primrec.to_comp)
    hstep
  refine (hrec.comp henc).of_eq fun ⟨a, l⟩ => ?_
  have hgl : getList (Encodable.encode l) = l := by
    simp [getList]
  change Nat.rec (motive := fun _ => σ) (init (encPair (a, l)).unpair.1)
      (fun y IH => stepFn (encPair (a, l)) (y, IH))
      (getList (encPair (a, l)).unpair.2).length = l.foldl (f a) (init a)
  simp only [encPair, Nat.unpair_pair, hgl, stepFn]
  rw [list_foldl_eq_nat_rec]
  congr 1
  funext k acc
  cases l[k]? <;> rfl

/-- `stageNewPairsPacked` is primitive recursive. -/
theorem stageNewPairsPacked_primrec : Primrec stageNewPairsPacked :=
  Primrec.list_map (Primrec.list_range.comp Primrec.succ)
    (Primrec₂.natPair.comp Primrec.snd Primrec.fst)

/-- `removePacked` is primitive recursive in `(target, pool)`. -/
theorem removePacked_primrec₂ : Primrec₂ removePacked := by
  have hpred : PrimrecRel (fun (p : ℕ) (target : ℕ) => p ≠ target) :=
    Primrec.eq.not
  have hfil := PrimrecRel.listFilter (R := fun (p : ℕ) (target : ℕ) => p ≠ target) hpred
  exact (hfil.comp Primrec.snd Primrec.fst).of_eq fun ⟨target, pool⟩ => by
    simp only [removePacked]
    congr 1
    funext a
    by_cases h : a = target <;> simp [h]

/-- `pickMinQualPacked Φ.stepLeCheck t` is computable in `(x, pool)` whenever `t` is computable. -/
theorem pickMinQualPacked_computable (Φ : BlumMeasure) {t : ℕ → ℕ → ℕ} (ht : Computable₂ t) :
    Computable (fun p : ℕ × List ℕ => pickMinQualPacked Φ.stepLeCheck t p.1 p.2) := by
  have hstep : Computable (fun q : ℕ × Option ℕ =>
      pickStepPacked Φ.stepLeCheck t q.1.unpair.1 q.2 q.1.unpair.2) := by
    have hx : Computable (fun q : ℕ × Option ℕ => q.1.unpair.1) :=
      unpair1_primrec.to_comp.comp Computable.fst
    have hpn : Computable (fun q : ℕ × Option ℕ => q.1.unpair.2) :=
      unpair2_primrec.to_comp.comp Computable.fst
    have he : Computable (fun q : ℕ × Option ℕ => q.1.unpair.2.unpair.1) :=
      unpair1_primrec.to_comp.comp hpn
    have hi : Computable (fun q : ℕ × Option ℕ => q.1.unpair.2.unpair.2) :=
      unpair2_primrec.to_comp.comp hpn
    have htix := Computable₂.comp ht hi hx
    have htxx := Computable₂.comp ht hx hx
    have hc1 := (Primrec.dom_bool (!·)).to_comp.comp (stepLeCheck_comp Φ he hx htix)
    have hc2 := stepLeCheck_comp Φ he hx htxx
    have hqual := Computable₂.comp (Primrec.dom_bool₂ (· && ·)).to_comp hc1 hc2
    have hthen : Computable (fun q : ℕ × Option ℕ =>
        match q.2 with
        | none => some q.1.unpair.2
        | some qn =>
          if q.1.unpair.2.unpair.2 < qn.unpair.2 then some q.1.unpair.2 else some qn) := by
      have hsome : Computable₂ (fun q : ℕ × Option ℕ => fun qn : ℕ =>
          if q.1.unpair.2.unpair.2 < qn.unpair.2 then some q.1.unpair.2 else some qn) := by
        have hlt := Computable₂.comp natLtBool_primrec₂.to_comp
          (hi.comp Computable.fst) (unpair2_primrec.to_comp.comp Computable.snd)
        have h1 : Computable (fun r : (ℕ × Option ℕ) × ℕ => Option.some r.1.1.unpair.2) :=
          Computable.option_some.comp (hpn.comp Computable.fst)
        have h2 : Computable (fun r : (ℕ × Option ℕ) × ℕ => Option.some r.2) :=
          Computable.option_some.comp Computable.snd
        exact (Computable.cond hlt h1 h2).of_eq fun ⟨q, qn⟩ => by
          by_cases h : q.1.unpair.2.unpair.2 < qn.unpair.2 <;> simp [h]
      exact (Computable.option_casesOn Computable.snd (Computable.option_some.comp hpn) hsome).of_eq
        fun ⟨_, o⟩ => by cases o <;> rfl
    exact (Computable.cond hqual hthen Computable.snd).of_eq fun ⟨xp, best⟩ => by
      dsimp only [pickStepPacked, unionQual]
      by_cases hq : (!Φ.stepLeCheck xp.unpair.2.unpair.1 xp.unpair.1
        (t xp.unpair.2.unpair.2 xp.unpair.1) &&
        Φ.stepLeCheck xp.unpair.2.unpair.1 xp.unpair.1 (t xp.unpair.1 xp.unpair.1)) = true
      · simp [hq]
      · have hbf : (!Φ.stepLeCheck xp.unpair.2.unpair.1 xp.unpair.1
          (t xp.unpair.2.unpair.2 xp.unpair.1) &&
          Φ.stepLeCheck xp.unpair.2.unpair.1 xp.unpair.1 (t xp.unpair.1 xp.unpair.1)) = false :=
          Bool.eq_false_iff.mpr hq
        simp [hbf]
  exact computable_list_foldl_nat hstep (Computable.const (none : Option ℕ))

/-- `unionActivePacked Φ.stepLeCheck t` is computable whenever `t` is computable. -/
theorem unionActivePacked_computable (Φ : BlumMeasure) {t : ℕ → ℕ → ℕ} (ht : Computable₂ t) :
    Computable (unionActivePacked Φ.stepLeCheck t) := by
  have hstep : Computable₂ (fun (_ : Unit) (xa : ℕ × List ℕ) =>
      (unionStagePacked Φ.stepLeCheck t xa.1 xa.2).2) := by
    have hx : Computable (fun q : Unit × (ℕ × List ℕ) => q.2.1) :=
      Computable.fst.comp Computable.snd
    have hact : Computable (fun q : Unit × (ℕ × List ℕ) => q.2.2) :=
      Computable.snd.comp Computable.snd
    have hpool : Computable (fun q : Unit × (ℕ × List ℕ) =>
        q.2.2 ++ stageNewPairsPacked q.2.1) :=
      Computable₂.comp Computable.list_append hact (stageNewPairsPacked_primrec.to_comp.comp hx)
    have hpick : Computable (fun q : Unit × (ℕ × List ℕ) =>
        pickMinQualPacked Φ.stepLeCheck t q.2.1 (q.2.2 ++ stageNewPairsPacked q.2.1)) :=
      (pickMinQualPacked_computable Φ ht).comp (hx.pair hpool)
    have hsome : Computable₂ (fun q : Unit × (ℕ × List ℕ) => fun chosen : ℕ =>
        removePacked chosen (q.2.2 ++ stageNewPairsPacked q.2.1)) :=
      Computable₂.comp removePacked_primrec₂.to_comp Computable.snd (hpool.comp Computable.fst)
    exact (Computable.option_casesOn hpick hpool hsome).of_eq fun ⟨_, xa⟩ => by
      dsimp only [unionStagePacked]
      cases pickMinQualPacked Φ.stepLeCheck t xa.1 (xa.2 ++ stageNewPairsPacked xa.1) <;> rfl
  have hrec' := Computable.nat_rec (f := id)
    (g := fun _ : ℕ => ([] : List ℕ))
    (h := fun (_ : ℕ) (xa : ℕ × List ℕ) => (unionStagePacked Φ.stepLeCheck t xa.1 xa.2).2)
    Computable.id (Computable.const ([] : List ℕ))
    (Computable₂.comp hstep (Computable.const ()) Computable.snd).to₂
  refine hrec'.of_eq fun x => ?_
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg (fun L => (unionStagePacked Φ.stepLeCheck t x L).2) ih

/-- The McCreight–Meyer Union bound `unionBound Φ.stepLeCheck t` is total computable whenever
`t : ℕ → ℕ → ℕ` is computably indexed (`Computable₂ t`). -/
theorem unionBound_computable (Φ : BlumMeasure) {t : ℕ → ℕ → ℕ} (ht : Computable₂ t) :
    Computable (unionBound Φ.stepLeCheck t) := by
  have hact := unionActivePacked_computable Φ ht
  have hpool : Computable (fun x : ℕ =>
      unionActivePacked Φ.stepLeCheck t x ++ stageNewPairsPacked x) :=
    Computable₂.comp Computable.list_append hact stageNewPairsPacked_primrec.to_comp
  have hch : Computable (unionChosenPacked Φ.stepLeCheck t) :=
    ((pickMinQualPacked_computable Φ ht).comp (Computable.id.pair hpool)).of_eq fun x => by
      dsimp only [id, unionChosenPacked, unionStagePacked]
      cases pickMinQualPacked Φ.stepLeCheck t x
        (unionActivePacked Φ.stepLeCheck t x ++ stageNewPairsPacked x) <;> rfl
  have hnone : Computable (fun x : ℕ => t x x) :=
    Computable₂.comp ht Computable.id Computable.id
  have hsome : Computable₂ (fun x : ℕ => fun pn : ℕ => t pn.unpair.2 x) :=
    Computable₂.comp ht (unpair2_primrec.to_comp.comp Computable.snd) Computable.fst
  refine (Computable.option_casesOn hch hnone hsome).of_eq fun x => ?_
  have hcorr := map_unpair_unionChosenPacked Φ.stepLeCheck t x
  unfold unionBound
  cases hc : unionChosenPacked Φ.stepLeCheck t x with
  | none =>
    rw [hc] at hcorr
    simp [← hcorr]
  | some pn =>
    rw [hc] at hcorr
    simp [← hcorr]

/-! ## Section 3: Flagship Theorem 2 — McCreight–Meyer Union Theorem -/

/-- Transitive monotonicity of a pointwise non-decreasing bound sequence `t`. -/
theorem seq_mono_le {t : ℕ → ℕ → ℕ} (hmono : ∀ i x, t i x ≤ t (i + 1) x)
    {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) (x : ℕ) : t i₁ x ≤ t i₂ x := by
  induction i₂ with
  | zero =>
    have : i₁ = 0 := Nat.eq_zero_of_le_zero h
    subst this; exact le_rfl
  | succ i₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with hlt | rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (hmono i₂ x)
    · exact le_rfl

/-- Upper bound: for a monotone sequence `t`, `unionBound` never exceeds the diagonal `t x x`. -/
theorem unionBound_le_diag (stepLeB : ℕ → ℕ → ℕ → Bool) {t : ℕ → ℕ → ℕ}
    (hmono : ∀ i x, t i x ≤ t (i + 1) x) (x : ℕ) :
    unionBound stepLeB t x ≤ t x x := by
  unfold unionBound
  cases hc : unionChosen stepLeB t x with
  | none => exact le_rfl
  | some p => exact seq_mono_le hmono (unionChosen_spec hc).2.2.1 x

/-- Almost-everywhere domination: for every tier `k`, `t k x ≤ unionBound stepLeB t x` holds
for all sufficiently large `x`. -/
theorem unionBound_ge_ae (stepLeB : ℕ → ℕ → ℕ → Bool) {t : ℕ → ℕ → ℕ}
    (hmono : ∀ i x, t i x ≤ t (i + 1) x) (k : ℕ) :
    AE (fun x => t k x ≤ unionBound stepLeB t x) := by
  obtain ⟨X_k, hX_k⟩ := exists_after_chosen_le stepLeB t k
  refine ⟨max k X_k, fun x hx => ?_⟩
  have hkx : k ≤ x := le_trans (le_max_left k X_k) hx
  have hXk : X_k ≤ x := le_trans (le_max_right k X_k) hx
  dsimp only
  unfold unionBound
  cases hc : unionChosen stepLeB t x with
  | none => exact seq_mono_le hmono hkx x
  | some p => exact seq_mono_le hmono (le_of_lt (hX_k x hXk p hc)) x

/-- **Flagship Theorem 2 (McCreight–Meyer Union Theorem, STOC '69, Theorem 4):**
Given any abstract Blum complexity measure `Φ` and any computably indexed pointwise
non-decreasing sequence of total computable bounds `t : ℕ → ℕ → ℕ`, the single total computable
bound `T := unionBound Φ.stepLeCheck t` defines the exact union of all complexity classes:
`ComplexityClass Φ T = ⋃ i, ComplexityClass Φ (t i)`. -/
theorem mccreight_meyer_union_theorem (Φ : BlumMeasure) {t : ℕ → ℕ → ℕ}
    (ht : Computable₂ t) (hmono : ∀ i x, t i x ≤ t (i + 1) x) :
    ∃ T : ℕ → ℕ, Computable T ∧
      (∀ k, AE (fun x => t k x ≤ T x)) ∧
      ComplexityClass Φ T = ⋃ i, ComplexityClass Φ (t i) := by
  let T := unionBound Φ.stepLeCheck t
  refine ⟨T, unionBound_computable Φ ht, fun k => unionBound_ge_ae Φ.stepLeCheck hmono k, ?_⟩
  ext f
  simp only [Set.mem_iUnion]
  constructor
  · -- Inclusion `(⊆)`: every `f ∈ C_Φ(T)` lies in `C_Φ(t i₀)` for `i₀ := max e x₀`.
    rintro ⟨e, he, ⟨x₀, hx₀⟩⟩
    let i₀ := max e x₀
    have hei : e ≤ i₀ := le_max_left e x₀
    have hx0i : x₀ ≤ i₀ := le_max_right e x₀
    -- Claim: `(e, i₀)` enters at stage `i₀` and is never cancelled at any stage `x ≥ i₀`.
    have hstay : ∀ x ≥ i₀, (e, i₀) ∈ unionActiveBefore Φ.stepLeCheck t x ++ stageNewPairs x := by
      intro x hx
      induction x with
      | zero =>
        have hi0 : i₀ = 0 := Nat.eq_zero_of_le_zero hx
        rw [hi0]
        exact List.mem_append_right _ ((mem_stageNewPairs 0 (e, 0)).mpr ⟨hi0 ▸ hei, rfl⟩)
      | succ x ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hx) with hlt | heq
        · have hx_ge : i₀ ≤ x := Nat.lt_succ_iff.mp hlt
          have hpool := ih hx_ge
          -- Show `(e, i₀)` is not chosen at stage `x`:
          have hne_chosen : unionChosen Φ.stepLeCheck t x ≠ some (e, i₀) := by
            intro hch
            have hqual := (unionChosen_spec hch).2.2.2.1
            simp only [unionQual, Bool.and_eq_true, Bool.not_eq_true'] at hqual
            have hT_eq : T x = t i₀ x := by
              change unionBound Φ.stepLeCheck t x = t i₀ x
              unfold unionBound
              rw [hch]
            have hstep : Φ.stepLe e x (t i₀ x) := hT_eq ▸ hx₀ x (le_trans hx0i hx_ge)
            have hchk := (Φ.stepLeCheck_iff e x (t i₀ x)).mpr hstep
            rw [hchk] at hqual
            exact Bool.noConfusion hqual.1
          -- Therefore `(e, i₀) ∈ unionActiveBefore ... (x + 1)`:
          have hact_next : (e, i₀) ∈ unionActiveBefore Φ.stepLeCheck t (x + 1) := by
            simp only [unionActiveBefore, unionStage]
            cases hpick : pickMinQual Φ.stepLeCheck t x
                (unionActiveBefore Φ.stepLeCheck t x ++ stageNewPairs x) with
            | none => simpa [hpick] using hpool
            | some chosen =>
              have hne : (e, i₀) ≠ chosen := by
                intro heq2
                apply hne_chosen
                unfold unionChosen unionStage
                dsimp only
                rw [hpick, heq2]
              exact (mem_removePair chosen _ (e, i₀)).mpr ⟨hpool, hne⟩
          exact List.mem_append_left _ hact_next
        · exact List.mem_append_right _ ((mem_stageNewPairs (x + 1) (e, i₀)).mpr ⟨heq ▸ hei, heq⟩)
    -- After the finite cutoff `X_i` for tier `i₀`, `(e, i₀)` can never qualify, so `Φ_e(x) ≤ t i₀ x`:
    obtain ⟨X_i, hX_i⟩ := exists_after_chosen_le Φ.stepLeCheck t i₀
    refine ⟨i₀, e, he, max i₀ X_i, fun x hx => ?_⟩
    have hx_i0 : i₀ ≤ x := le_trans (le_max_left i₀ X_i) hx
    have hx_Xi : X_i ≤ x := le_trans (le_max_right i₀ X_i) hx
    have hstepT : Φ.stepLe e x (T x) := hx₀ x (le_trans hx0i hx_i0)
    have hstepDiag : Φ.stepLe e x (t x x) :=
      Φ.stepLe_mono hstepT (unionBound_le_diag Φ.stepLeCheck hmono x)
    by_contra hnot
    have hqual : unionQual Φ.stepLeCheck t x (e, i₀) = true := by
      simp only [unionQual, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, (Φ.stepLeCheck_iff e x (t x x)).mpr hstepDiag⟩
      cases hb : Φ.stepLeCheck e x (t i₀ x) with
      | false => rfl
      | true => exact False.elim (hnot ((Φ.stepLeCheck_iff e x (t i₀ x)).mp hb))
    have hpool := hstay x hx_i0
    cases hch : unionChosen Φ.stepLeCheck t x with
    | none =>
      unfold unionChosen unionStage at hch
      cases hpick : pickMinQual Φ.stepLeCheck t x
          (unionActiveBefore Φ.stepLeCheck t x ++ stageNewPairs x) with
      | none =>
        have hfalse := pickMinQual_eq_none hpick (e, i₀) hpool
        rw [hqual] at hfalse
        exact Bool.noConfusion hfalse
      | some chosen => simp [hpick] at hch
    | some chosen =>
      have hle_i0 : chosen.2 ≤ i₀ := (unionChosen_spec hch).2.2.2.2 (e, i₀) hpool hqual
      have hgt_i0 : i₀ < chosen.2 := hX_i x hx_Xi chosen hch
      omega
  · -- Inclusion `(⊇)`: every `f ∈ C_Φ(t k)` lies in `C_Φ(T)` via `unionBound_ge_ae`.
    rintro ⟨k, hk⟩
    exact complexityClass_mono Φ (unionBound_ge_ae Φ.stepLeCheck hmono k) hk

/-- **Combined McCreight–Meyer Honest Union Theorem:** For every Blum measure `Φ`, there exists
a single fixed computable `g : ℕ × ℕ → ℕ` such that for every computably indexed monotone
sequence `t`, there exists a **`g`-honest** total computable bound `H` with
`ComplexityClass Φ H = ⋃ i, ComplexityClass Φ (t i)`. -/
theorem mccreight_meyer_honest_union_theorem (Φ : BlumMeasure) :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧
      ∀ {t : ℕ → ℕ → ℕ}, Computable₂ t → (∀ i x, t i x ≤ t (i + 1) x) →
        ∃ H : ℕ → ℕ, Computable H ∧ IsGHonest Φ g H ∧
          ComplexityClass Φ H = ⋃ i, ComplexityClass Φ (t i) := by
  obtain ⟨g, hg, hhon⟩ := mccreight_meyer_honesty_theorem Φ
  refine ⟨g, hg, fun {t} ht hmono => ?_⟩
  obtain ⟨T, hT_comp, _, hT_eq⟩ := mccreight_meyer_union_theorem Φ ht hmono
  obtain ⟨H, hH_comp, hH_hon, hH_eq⟩ := hhon T hT_comp
  exact ⟨H, hH_comp, hH_hon, hH_eq.trans hT_eq⟩

/-! ## Section 4: Structural Corollaries (`P`, `EXP`, `PSPACE`, `L_poly` Analogues) -/

/-- Primitive recursiveness of exponentiation `(a, b) ↦ a ^ b`. -/
theorem nat_pow_primrec₂ : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have hstep : Primrec₂ (fun (ab : ℕ × ℕ) (r : ℕ × ℕ) => r.2 * ab.1) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hrec := Primrec.nat_rec' Primrec.snd (Primrec.const 1) hstep
  refine hrec.of_eq fun ⟨a, b⟩ => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp [pow_succ, ih]

/-- Computability of `Nat.log2` via `boundedMax`. -/
theorem nat_log2_computable : Computable Nat.log2 := by
  have hpow2 : Computable (fun p : ℕ × ℕ => 2 ^ p.2) :=
    Computable₂.comp nat_pow_primrec₂.to_comp (Computable.const 2) Computable.snd
  have hle : Computable (fun p : ℕ × ℕ => natLeBool (2 ^ p.2) p.1) :=
    Computable₂.comp natLeBool_primrec₂.to_comp hpow2 Computable.fst
  have hbody : Computable₂ (fun n k : ℕ => if natLeBool (2 ^ k) n then k else 0) :=
    (Computable.cond hle Computable.snd (Computable.const (0 : ℕ))).of_eq fun ⟨n, k⟩ => by
      dsimp only
      cases natLeBool (2 ^ k) n <;> rfl
  have hbm := Computable₂.comp (computable_boundedMax hbody) Computable.id Computable.succ
  refine hbm.of_eq fun n => ?_
  dsimp only [id]
  by_cases hn : n = 0
  · subst hn
    simp [boundedMax, natLeBool]
  · apply le_antisymm
    · rw [boundedMax_le_iff]
      intro k _
      by_cases h : natLeBool (2 ^ k) n = true
      · simp only [h, ↓reduceIte]
        have h2k : 2 ^ k ≤ n := (natLeBool_eq_true _ _).mp h
        by_contra hgt
        have hlt : Nat.log2 n < k := Nat.lt_of_not_ge hgt
        have hstep : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlt
        have hupper : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
        omega
      · simp [h]
    · have hself : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn
      have hlt_n : Nat.log2 n < n + 1 := by
        have hlt_pow : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
        omega
      have hterm := le_boundedMax (fun m k => if natLeBool (2 ^ k) m then k else 0) n hlt_n
      have hc : natLeBool (2 ^ Nat.log2 n) n = true := (natLeBool_eq_true _ _).mpr hself
      simpa [hc] using hterm

/-- Canonical polynomial resource bound family `polyFamily k n = n ^ k + k`
(matching `PolyBounded` in `PNP.CKSAPTimeEqPSPACETheorem`). -/
def polyFamily (k n : ℕ) : ℕ :=
  n ^ k + k

/-- Canonical exponential resource bound family `expFamily k n = 2 ^ (n ^ k + k)`. -/
def expFamily (k n : ℕ) : ℕ :=
  2 ^ (n ^ k + k)

/-- Canonical polylogarithmic resource bound family `polyLogFamily k n = (Nat.log2 n + 1) ^ k + k`. -/
def polyLogFamily (k n : ℕ) : ℕ :=
  (Nat.log2 n + 1) ^ k + k

/-- `polyFamily` is primitive recursive (hence computable). -/
theorem polyFamily_computable : Computable₂ polyFamily :=
  (Primrec.nat_add.comp (nat_pow_primrec₂.comp Primrec.snd Primrec.fst) Primrec.fst).to_comp

/-- `polyFamily` is pointwise non-decreasing in `k`. -/
theorem polyFamily_mono (k n : ℕ) : polyFamily k n ≤ polyFamily (k + 1) n := by
  unfold polyFamily
  cases n with
  | zero =>
    cases k <;> simp
  | succ n' =>
    have hpow : (n' + 1) ^ k ≤ (n' + 1) ^ (k + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n')
    omega

/-- `expFamily` is computable. -/
theorem expFamily_computable : Computable₂ expFamily :=
  (Computable₂.comp nat_pow_primrec₂.to_comp (Computable.const 2) polyFamily_computable).of_eq
    fun ⟨_, _⟩ => rfl

/-- `expFamily` is pointwise non-decreasing in `k`. -/
theorem expFamily_mono (k n : ℕ) : expFamily k n ≤ expFamily (k + 1) n :=
  Nat.pow_le_pow_right (by omega) (polyFamily_mono k n)

/-- `polyLogFamily` is computable. -/
theorem polyLogFamily_computable : Computable₂ polyLogFamily := by
  have hbase : Computable (fun p : ℕ × ℕ => Nat.log2 p.2 + 1) :=
    (Computable.succ.comp (nat_log2_computable.comp Computable.snd)).of_eq fun _ => rfl
  have hpow := Computable₂.comp nat_pow_primrec₂.to_comp hbase Computable.fst
  exact (Computable₂.comp Primrec.nat_add.to_comp hpow Computable.fst).of_eq fun ⟨_, _⟩ => rfl

/-- `polyLogFamily` is pointwise non-decreasing in `k`. -/
theorem polyLogFamily_mono (k n : ℕ) : polyLogFamily k n ≤ polyLogFamily (k + 1) n := by
  unfold polyLogFamily
  have hpow : (Nat.log2 n + 1) ^ k ≤ (Nat.log2 n + 1) ^ (k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

/-- Polynomial Blum complexity class `⋃ k, C_Φ(n ^ k + k)` (models `P` for time measures and
`PSPACE` for space measures). -/
def PolyClass (Φ : BlumMeasure) : Set (ℕ → ℕ) :=
  ⋃ k, ComplexityClass Φ (polyFamily k)

/-- Exponential Blum complexity class `⋃ k, C_Φ(2 ^ (n ^ k + k))` (models `EXP`). -/
def ExpClass (Φ : BlumMeasure) : Set (ℕ → ℕ) :=
  ⋃ k, ComplexityClass Φ (expFamily k)

/-- Polylogarithmic Blum complexity class `⋃ k, C_Φ((log₂ n + 1) ^ k + k)` (models `L_poly`). -/
def PolyLogClass (Φ : BlumMeasure) : Set (ℕ → ℕ) :=
  ⋃ k, ComplexityClass Φ (polyLogFamily k)

/-- **Corollary (`P` / `PSPACE` Single-Bound Naming):** `PolyClass Φ` is an exact single-bound
complexity class `ComplexityClass Φ T` for a single total computable bound `T`. -/
theorem polyClass_single_bound (Φ : BlumMeasure) :
    ∃ T : ℕ → ℕ, Computable T ∧
      (∀ k, AE (fun x => polyFamily k x ≤ T x)) ∧
      ComplexityClass Φ T = PolyClass Φ :=
  mccreight_meyer_union_theorem Φ polyFamily_computable polyFamily_mono

/-- **Corollary (`EXP` Single-Bound Naming):** `ExpClass Φ` is an exact single-bound complexity
class `ComplexityClass Φ T` for a single total computable bound `T`. -/
theorem expClass_single_bound (Φ : BlumMeasure) :
    ∃ T : ℕ → ℕ, Computable T ∧
      (∀ k, AE (fun x => expFamily k x ≤ T x)) ∧
      ComplexityClass Φ T = ExpClass Φ :=
  mccreight_meyer_union_theorem Φ expFamily_computable expFamily_mono

/-- **Corollary (`L_poly` Single-Bound Naming):** `PolyLogClass Φ` is an exact single-bound
complexity class `ComplexityClass Φ T` for a single total computable bound `T`. -/
theorem polyLogClass_single_bound (Φ : BlumMeasure) :
    ∃ T : ℕ → ℕ, Computable T ∧
      (∀ k, AE (fun x => polyLogFamily k x ≤ T x)) ∧
      ComplexityClass Φ T = PolyLogClass Φ :=
  mccreight_meyer_union_theorem Φ polyLogFamily_computable polyLogFamily_mono

/-! ## Section 5: Strictness & Sharpness Counterexamples -/

/-- **Strictness (Super-Polynomial Escape):** For the McCreight–Meyer Union bound
`T := unionBound Φ.stepLeCheck polyFamily`, `T` is not bounded (even almost everywhere, and even
up to an arbitrary constant factor `c`) by any single polynomial tier `polyFamily k`. -/
theorem poly_union_bound_escapes_every_tier (Φ : BlumMeasure) :
    let T := unionBound Φ.stepLeCheck polyFamily
    (∀ k, AE (fun x => polyFamily k x < T x)) ∧
    (∀ k c, AE (fun x => c * polyFamily k x < T x)) ∧
    (∀ k, ¬ AE (fun x => T x ≤ polyFamily k x)) := by
  intro T
  have hge : ∀ m, AE (fun x => polyFamily m x ≤ T x) := fun m =>
    unionBound_ge_ae Φ.stepLeCheck polyFamily_mono m
  have hstrict : ∀ k, AE (fun x => polyFamily k x < T x) := by
    intro k
    obtain ⟨X, hX⟩ := hge (k + 1)
    refine ⟨max 1 X, fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left 1 X) hx
    have hxX : X ≤ x := le_trans (le_max_right 1 X) hx
    have hlt : polyFamily k x < polyFamily (k + 1) x := by
      unfold polyFamily
      have hp : x ^ k ≤ x ^ (k + 1) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact lt_of_lt_of_le hlt (hX x hxX)
  have hsuper : ∀ k c, AE (fun x => c * polyFamily k x < T x) := by
    intro k c
    obtain ⟨X, hX⟩ := hge (k + 2)
    refine ⟨max (max 2 (c * (k + 1) + 1)) X, fun x hx => ?_⟩
    have hx2 : 2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hxc : c * (k + 1) + 1 ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hxX : X ≤ x := le_trans (le_max_right _ _) hx
    have hpow_ge : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
    have h1 : polyFamily k x ≤ (k + 1) * x ^ k := by
      unfold polyFamily
      have hk : k ≤ k * x ^ k := Nat.le_mul_of_pos_right k (by omega)
      have : (k + 1) * x ^ k = k * x ^ k + x ^ k := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : c * polyFamily k x ≤ c * (k + 1) * x ^ k := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left c h1
    have h3 : c * (k + 1) * x ^ k < x * x ^ k :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h4 : x * x ^ k ≤ x ^ (k + 2) := by
      have hx_pow : x ^ (k + 2) = x ^ k * x * x := by rw [pow_succ, pow_succ]
      rw [hx_pow, Nat.mul_comm x (x ^ k)]
      exact Nat.le_mul_of_pos_right (x ^ k * x) (by omega)
    have h5 : c * polyFamily k x < polyFamily (k + 2) x :=
      calc
        c * polyFamily k x ≤ c * (k + 1) * x ^ k := h2
        _ < x * x ^ k := h3
        _ ≤ x ^ (k + 2) := h4
        _ ≤ polyFamily (k + 2) x := Nat.le_add_right _ _
    exact lt_of_lt_of_le h5 (hX x hxX)
  refine ⟨hstrict, hsuper, fun k hle => ?_⟩
  obtain ⟨X₁, hX₁⟩ := hstrict k
  obtain ⟨X₂, hX₂⟩ := hle
  have h1 := hX₁ (max X₁ X₂) (le_max_left _ _)
  have h2 := hX₂ (max X₁ X₂) (le_max_right _ _)
  omega

/-- **Sharpness Counterexample (a1) — Dropping the Computably-Indexed / r.e. Hypothesis Fails:**
The union of `ComplexityClass Φ t` over ALL total computable bounds `t` equals the set of all
total computable functions `{ f | Computable f }`, which cannot be represented as
`ComplexityClass Φ T` for any single total computable `T`. -/
theorem union_all_computable_not_single_class (Φ : BlumMeasure) :
    (⋃ t : { f : ℕ → ℕ // Computable f }, ComplexityClass Φ t.1) = { f | Computable f } ∧
    ∀ T : ℕ → ℕ, Computable T →
      ComplexityClass Φ T ≠ ⋃ t : { f : ℕ → ℕ // Computable f }, ComplexityClass Φ t.1 := by
  have hunion : (⋃ t : { f : ℕ → ℕ // Computable f }, ComplexityClass Φ t.1) =
      { f | Computable f } := by
    ext f
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, hf⟩
      exact computable_of_mem_complexityClass Φ hf
    · intro hf
      obtain ⟨t, ht, hmem⟩ := exists_bound_of_computable Φ hf
      exact ⟨⟨t, ht⟩, hmem⟩
  refine ⟨hunion, fun T hT heq => ?_⟩
  rw [hunion] at heq
  obtain ⟨f, hf_comp, hf_not⟩ := blum_diagonalization Φ hT
  apply hf_not
  rw [heq]
  exact hf_comp

/-- Explicit computable non-monotone bound sequence: `t 0 x = x + 2`, `t (i + 1) x = 0`. -/
def nonMonotoneSeq : ℕ → ℕ → ℕ
  | 0, x => x + 2
  | _ + 1, _ => 0

/-- `nonMonotoneSeq` is computable (in fact primitive recursive). -/
theorem nonMonotoneSeq_computable : Computable₂ nonMonotoneSeq := by
  have h := Primrec.nat_casesOn Primrec.fst
    (Primrec.succ.comp (Primrec.succ.comp Primrec.snd))
    (Primrec.const 0).to₂
  exact h.to_comp.of_eq fun ⟨i, x⟩ => by cases i <;> rfl

/-- **Sharpness Counterexample (a2) — Dropping Monotonicity Breaks the Union Construction:**
On `nonMonotoneSeq` in `stepCountMeasure`, tier `0` contains `fun _ => 0` (via `Code.zero`),
whereas `unionBound stepCountMeasure.stepLeCheck nonMonotoneSeq` equals `0` for all `x ≥ 1`,
yielding an empty complexity class `ComplexityClass stepCountMeasure T = ∅`. -/
theorem non_monotone_family_breaks_union_construction :
    let T := unionBound stepCountMeasure.stepLeCheck nonMonotoneSeq
    (fun _ => 0) ∈ ComplexityClass stepCountMeasure (nonMonotoneSeq 0) ∧
    (∀ x ≥ 1, T x = 0) ∧
    ComplexityClass stepCountMeasure T = ∅ ∧
    ComplexityClass stepCountMeasure T ≠ ⋃ i, ComplexityClass stepCountMeasure (nonMonotoneSeq i) := by
  intro T
  have hzero_in : (fun _ => 0) ∈ ComplexityClass stepCountMeasure (nonMonotoneSeq 0) := by
    refine ⟨idxOf Code.zero, fun x => by simp [phi, Code.eval, pure, PFun.pure], 0, fun x _ => ?_⟩
    have hstep := stepCount_zero x
    exact stepCountMeasure.stepLe_of_mem (Part.eq_some_iff.mp hstep) (by simp [nonMonotoneSeq])
  have hT_zero : ∀ x ≥ 1, T x = 0 := by
    intro x hx
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0) with ⟨x', rfl⟩
    have hdiag : nonMonotoneSeq (x' + 1) (x' + 1) = 0 := rfl
    have hno_qual : ∀ q, unionQual stepCountMeasure.stepLeCheck nonMonotoneSeq (x' + 1) q = false := by
      intro q
      unfold unionQual
      rw [hdiag]
      have hfalse : stepCountMeasure.stepLeCheck q.1 (x' + 1) 0 = false := by
        cases hb : stepCountMeasure.stepLeCheck q.1 (x' + 1) 0 with
        | false => rfl
        | true =>
          have hs := (stepCountMeasure.stepLeCheck_iff q.1 (x' + 1) 0).mp hb
          have hsome := (stepCountMeasure_stepLe_iff q.1 (x' + 1) 0).mp hs
          simp [Code.evaln] at hsome
      simp [hfalse]
    have hnone : unionChosen stepCountMeasure.stepLeCheck nonMonotoneSeq (x' + 1) = none := by
      unfold unionChosen unionStage
      cases hp : pickMinQual stepCountMeasure.stepLeCheck nonMonotoneSeq (x' + 1)
          (unionActiveBefore stepCountMeasure.stepLeCheck nonMonotoneSeq (x' + 1) ++
            stageNewPairs (x' + 1)) with
      | none => simp [hp]
      | some r =>
        have hqt := (pickMinQual_eq_some hp).2.1
        rw [hno_qual r] at hqt
        exact Bool.noConfusion hqt
    change unionBound stepCountMeasure.stepLeCheck nonMonotoneSeq (x' + 1) = 0
    unfold unionBound
    rw [hnone, hdiag]
  have hempty : ComplexityClass stepCountMeasure T = ∅ := by
    ext f
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨e, _, ⟨x₀, hx₀⟩⟩
    let x := max 1 x₀
    have hstep : stepCountMeasure.stepLe e x (T x) := hx₀ x (le_max_right 1 x₀)
    rw [hT_zero x (le_max_left 1 x₀)] at hstep
    have hsome := (stepCountMeasure_stepLe_iff e x 0).mp hstep
    simp [Code.evaln] at hsome
  refine ⟨hzero_in, hT_zero, hempty, ?_⟩
  intro heq
  have hmem : (fun _ => 0) ∈ ComplexityClass stepCountMeasure T := by
    rw [heq]
    exact Set.mem_iUnion.mpr ⟨0, hzero_in⟩
  rw [hempty] at hmem
  exact hmem

/-! ## Section 6: Concrete Kernel-Checked `rfl` / `decide` Witnesses -/

/-- Sample decidable step-cost oracle for concrete prefix simulation of the McCreight–Meyer
Union priority queue: program `0` costs `x + 2`, program `1` costs `2 * x + 2`, others cost `0`. -/
def sampleOracle (e x b : ℕ) : Bool :=
  match e with
  | 0 => decide (x + 2 ≤ b)
  | 1 => decide (2 * x + 2 ≤ b)
  | _ => decide (0 ≤ b)

/-- Sample monotone bound family for prefix simulation: `sampleSeq i x = (i + 1) * x + i`. -/
def sampleSeq (i x : ℕ) : ℕ :=
  (i + 1) * x + i

/-- Kernel-checked `rfl` witness: at stage `0`, `(0, 0)` does not qualify since `sampleOracle 0 0 0 = false`,
so `unionChosen = none`, `unionBound = 0`, and `(0, 0)` remains active entering stage `1`. -/
theorem witness_union_stage0 :
    unionChosen sampleOracle sampleSeq 0 = none ∧
    unionBound sampleOracle sampleSeq 0 = 0 ∧
    unionActiveBefore sampleOracle sampleSeq 1 = [(0, 0)] := by
  decide

/-- Kernel-checked `rfl` witness: at stage `1`, pool is `[(0, 0), (0, 1), (1, 1)]`;
`(0, 0)` satisfies `sampleSeq 0 1 = 1 < 3 = cost(0, 1) ≤ 3 = sampleSeq 1 1`, so `(0, 0)` is
cancelled, `unionBound` drops to `sampleSeq 0 1 = 1`, and `(0, 0)` is permanently removed. -/
theorem witness_union_stage1 :
    unionChosen sampleOracle sampleSeq 1 = some (0, 0) ∧
    unionBound sampleOracle sampleSeq 1 = 1 ∧
    unionActiveBefore sampleOracle sampleSeq 2 = [(0, 1), (1, 1)] := by
  decide

/-- Kernel-checked `rfl` witness: at stage `2`, `(1, 1)` qualifies (`sampleSeq 1 2 = 5 < 6 ≤ 8 = sampleSeq 2 2`),
minimizing `i* = 1`, so `(1, 1)` is cancelled and `unionBound = sampleSeq 1 2 = 5`. -/
theorem witness_union_stage2 :
    unionChosen sampleOracle sampleSeq 2 = some (1, 1) ∧
    unionBound sampleOracle sampleSeq 2 = 5 ∧
    unionActiveBefore sampleOracle sampleSeq 3 = [(0, 1), (0, 2), (1, 2), (2, 2)] := by
  decide

/-- Kernel-checked `decide` witnesses verifying exact `stepCountCheck` step counts on concrete
`Nat.Partrec.Code` programs (`zero`, `succ`, `left`, `right`, `id`, `const 2`, `comp succ succ`,
and `pair zero succ`). -/
theorem witness_stepCountCheck_programs :
    stepCountCheck (idxOf Code.zero) 4 5 = true ∧
    stepCountCheck (idxOf Code.zero) 4 4 = false ∧
    stepCountCheck (idxOf Code.succ) 7 8 = true ∧
    stepCountCheck (idxOf Code.left) 6 7 = true ∧
    stepCountCheck (idxOf Code.right) 6 7 = true ∧
    stepCountCheck (idxOf Code.id) 3 4 = true ∧
    stepCountCheck (idxOf (Code.const 2)) 0 2 = true ∧
    stepCountCheck (idxOf (Code.const 2)) 0 1 = false ∧
    stepCountCheck (idxOf (Code.comp Code.succ Code.succ)) 2 4 = true ∧
    stepCountCheck (idxOf (Code.pair Code.zero Code.succ)) 3 4 = true := by
  simp only [stepCountCheck, codeOf_idxOf, Code.id, Code.const, Code.evaln]
  decide

end PNP.MM69UnionTheoremAndSharpnessTheorem
