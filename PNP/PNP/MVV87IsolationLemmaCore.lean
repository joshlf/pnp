/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Mulmuley–Vazirani–Vazirani (1987) Isolation Lemma and Exact 2-Adic Valuation Core

Formalizes the combinatorial core of Ketan Mulmuley, Umesh V. Vazirani, and Vijay V. Vazirani,
*"Matching is as easy as matrix inversion"*, *Combinatorica* **7**(1):105–113 (1987),
`doi:10.1007/bf02579206` (conference version: *19th ACM STOC '87*, `doi:10.1145/28395.383347`):

1. **Weight Functions and Minimum-Weight Sets (`Section 1`):**
   For an arbitrary finite ground set `Fin m` and non-empty set family
   `ℱ : Finset (Finset (Fin m))`, defines `setWeightNat`, `setWeight`, `minWeight`,
   `IsMinSet`, `HasUniqueMin`, and `HasUniqueMinFin`, along with computable decidability
   criteria and basic monotonicity/update identities.

2. **The MVV Threshold Function (`Section 2`):**
   For each element `e : Fin m` that splits `ℱ` (appears in at least one set of `ℱ` and is
   omitted from at least one set of `ℱ`), defines the threshold
   `threshold ℱ e w : ℤ := min_{S ∈ ℱ, e ∉ S} w(S) - min_{S ∈ ℱ, e ∈ S} w(S \ {e})`,
   proves that `threshold ℱ e w` is completely independent of `w e` (`threshold_update`), and
   proves the key MVV characterization (`ambiguous_implies_exists_hit_threshold`): whenever `ℱ`
   lacks a unique minimum-weight set under `w`, some splitting element `e` must satisfy
   `(w e : ℤ) = threshold ℱ e w`.

3. **Exact Finite Counting & Flagship Theorem (`Section 3`):**
   Uses an explicit injective fiber embedding `(BadAt ℱ W e) × Fin W ↪ (Fin m → Fin W)` to prove
   `card_badAt_mul_le : W * (BadAt ℱ W e).card ≤ W ^ m` for every `m, W : ℕ` without index
   re-indexing, yielding:
   - `mvv87_isolation_lemma`: `W * (nonIsolatedSet ℱ W).card ≤ m * W ^ m` (completely independent
     of `|ℱ|`, even when `|ℱ| = 2 ^ m`);
   - `mvv87_isolation_half_prob`: at `W = 2 * m`, `(2 * m) ^ m ≤ 2 * (isolatedSet ℱ (2 * m)).card`;
   - `mvv87_isolation_prob_rat`: over `ℚ`, `1 - m / W ≤ |isolatedSet ℱ W| / W ^ m`;
   - `mvv87_isolation_amplification`: across `t` independent trials,
     `W ^ t * (allNonIsolatedTrials ℱ W t).card ≤ m ^ t * W ^ (m * t)`.

4. **Exact 2-Adic Valuation Isolation & Computable `twoValNat` (`Section 4`):**
   Defines `hasExactTwoPowDiv k x` (`2 ^ k ∣ x ∧ ¬ 2 ^ (k + 1) ∣ x`), proves its uniqueness and
   multiplicative/cancellation rules (including squaring `hasExactTwoPowDiv_sq_iff` for general-graph
   Tutte adjugate recovery), defines a computable `twoValNat : ℕ → ℕ` verified equivalent to
   `hasExactTwoPowDiv`, and proves `mvv87_unique_min_pow2_sum_odd` and its generalized index-type
   form `unique_min_pow2_sum_odd_general`: any `{±1}`-signed sum `∑ S ∈ ℱ, σ S * 2 ^ (w S)` with a
   unique minimum-weight set `S*` of weight `W*` has exact `2`-adic valuation `W*` and is nonzero.
-/

namespace PNP.MVV87IsolationLemma

open scoped BigOperators

/-! ## Section 1: Weight Functions, Minimum-Weight Sets, and Isolation Predicates -/

/-- The natural-number weight of a subset `S ⊆ Fin m` under weight function `w : Fin m → ℕ`. -/
def setWeightNat {m : ℕ} (w : Fin m → ℕ) (S : Finset (Fin m)) : ℕ :=
  ∑ e ∈ S, w e

/-- The natural-number weight of a subset `S ⊆ Fin m` under bounded weight function
`w : Fin m → Fin W`. -/
def setWeight {m W : ℕ} (w : Fin m → Fin W) (S : Finset (Fin m)) : ℕ :=
  setWeightNat (fun e => (w e).val) S

/-- Coerce a bounded weight function `w : Fin m → Fin W` to `Fin m → ℕ`. -/
def valWeight {m W : ℕ} (w : Fin m → Fin W) : Fin m → ℕ :=
  fun e => (w e).val

/-- `setWeight` unfolds directly to `setWeightNat` on `valWeight`. -/
theorem setWeight_eq_setWeightNat {m W : ℕ} (w : Fin m → Fin W) (S : Finset (Fin m)) :
    setWeight w S = setWeightNat (valWeight w) S := rfl

/-- Zero out coordinate `e` of weight function `w : Fin m → ℕ`. -/
def zeroAt {m : ℕ} (w : Fin m → ℕ) (e : Fin m) : Fin m → ℕ :=
  Function.update w e 0

/-- Zeroing coordinate `e` is invariant under changing `w` at `e`. -/
theorem zeroAt_update {m : ℕ} (w : Fin m → ℕ) (e : Fin m) (v : ℕ) :
    zeroAt (Function.update w e v) e = zeroAt w e := by
  ext i
  by_cases hi : i = e
  · subst hi; simp [zeroAt]
  · simp [zeroAt, hi]

/-- Two weight functions that agree outside `e` have the same `zeroAt · e`. -/
theorem zeroAt_eq_of_eq_ne {m : ℕ} {w₁ w₂ : Fin m → ℕ} {e : Fin m}
    (h : ∀ i, i ≠ e → w₁ i = w₂ i) : zeroAt w₁ e = zeroAt w₂ e := by
  ext i
  by_cases hi : i = e
  · subst hi; simp [zeroAt]
  · simp [zeroAt, hi, h i hi]

/-- If `e ∉ S`, then `setWeightNat w S` does not depend on `w e`. -/
theorem setWeightNat_zeroAt_of_not_mem {m : ℕ} (w : Fin m → ℕ) {e : Fin m}
    {S : Finset (Fin m)} (he : e ∉ S) :
    setWeightNat (zeroAt w e) S = setWeightNat w S := by
  unfold setWeightNat
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ e := fun h => he (h ▸ hi)
  simp [zeroAt, hne]

/-- If `e ∈ S`, then `setWeightNat w S` splits into `setWeightNat (zeroAt w e) S + w e`. -/
theorem setWeightNat_eq_zeroAt_add_of_mem {m : ℕ} (w : Fin m → ℕ) {e : Fin m}
    {S : Finset (Fin m)} (he : e ∈ S) :
    setWeightNat w S = setWeightNat (zeroAt w e) S + w e := by
  unfold setWeightNat
  rw [← Finset.add_sum_erase S w he, ← Finset.add_sum_erase S (zeroAt w e) he]
  have hzero : zeroAt w e e = 0 := by simp [zeroAt]
  have hsum : ∑ i ∈ S.erase e, zeroAt w e i = ∑ i ∈ S.erase e, w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ e := (Finset.mem_erase.mp hi).1
    simp [zeroAt, hne]
  rw [hzero, zero_add, hsum, add_comm]

/-- If `e ∈ S`, then `setWeightNat (zeroAt w e) S = setWeightNat w (S.erase e)`. -/
theorem setWeightNat_zeroAt_eq_erase {m : ℕ} (w : Fin m → ℕ) {e : Fin m}
    {S : Finset (Fin m)} (he : e ∈ S) :
    setWeightNat (zeroAt w e) S = setWeightNat w (S.erase e) := by
  have h1 := setWeightNat_eq_zeroAt_add_of_mem w he
  have h2 : setWeightNat w S = setWeightNat w (S.erase e) + w e := by
    unfold setWeightNat
    rw [← Finset.add_sum_erase S w he, add_comm]
  omega

/-- Upper bound on the weight of any subset when every coordinate weight is bounded by `B`. -/
theorem setWeightNat_le_card_mul {m : ℕ} {w : Fin m → ℕ} {B : ℕ}
    (hw : ∀ e, w e ≤ B) (S : Finset (Fin m)) :
    setWeightNat w S ≤ S.card * B := by
  calc setWeightNat w S = ∑ e ∈ S, w e := rfl
    _ ≤ ∑ _e ∈ S, B := Finset.sum_le_sum fun e _ => hw e
    _ = S.card * B := by simp

/-- Upper bound `setWeightNat w S ≤ m * B` when every coordinate weight is bounded by `B`. -/
theorem setWeightNat_le_m_mul {m : ℕ} {w : Fin m → ℕ} {B : ℕ}
    (hw : ∀ e, w e ≤ B) (S : Finset (Fin m)) :
    setWeightNat w S ≤ m * B := by
  have hcard : S.card ≤ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S
      _ = m := Fintype.card_fin m
  exact (setWeightNat_le_card_mul hw S).trans (Nat.mul_le_mul_right B hcard)

/-- The minimum weight achieved by any set in a non-empty family `ℱ`. -/
def minWeight {m : ℕ} (ℱ : Finset (Finset (Fin m))) (hℱ : ℱ.Nonempty)
    (w : Fin m → ℕ) : ℕ :=
  (ℱ.image (setWeightNat w)).min' (hℱ.image _)

/-- Every set in `ℱ` has weight at least `minWeight ℱ hℱ w`. -/
theorem minWeight_le {m : ℕ} {ℱ : Finset (Finset (Fin m))} (hℱ : ℱ.Nonempty)
    (w : Fin m → ℕ) {S : Finset (Fin m)} (hS : S ∈ ℱ) :
    minWeight ℱ hℱ w ≤ setWeightNat w S :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem (setWeightNat w) hS)

/-- Some set in `ℱ` attains `minWeight ℱ hℱ w`. -/
theorem exists_mem_minWeight {m : ℕ} {ℱ : Finset (Finset (Fin m))} (hℱ : ℱ.Nonempty)
    (w : Fin m → ℕ) :
    ∃ S ∈ ℱ, setWeightNat w S = minWeight ℱ hℱ w := by
  have hmem : minWeight ℱ hℱ w ∈ ℱ.image (setWeightNat w) := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨S, hS, hEq⟩
  exact ⟨S, hS, hEq⟩

/-- If every set in `ℱ` has weight at least `k`, then `k ≤ minWeight ℱ hℱ w`. -/
theorem le_minWeight {m : ℕ} {ℱ : Finset (Finset (Fin m))} (hℱ : ℱ.Nonempty)
    (w : Fin m → ℕ) {k : ℕ} (hk : ∀ S ∈ ℱ, k ≤ setWeightNat w S) :
    k ≤ minWeight ℱ hℱ w := by
  rcases exists_mem_minWeight hℱ w with ⟨S, hS, hEq⟩
  rw [← hEq]
  exact hk S hS

/-- Predicate asserting that `S` is a minimum-weight member of `ℱ` under `w`. -/
def IsMinSet {m : ℕ} (ℱ : Finset (Finset (Fin m))) (w : Fin m → ℕ)
    (S : Finset (Fin m)) : Prop :=
  S ∈ ℱ ∧ ∀ T ∈ ℱ, setWeightNat w S ≤ setWeightNat w T

/-- `IsMinSet` is decidable. -/
instance instDecidableIsMinSet {m : ℕ} (ℱ : Finset (Finset (Fin m))) (w : Fin m → ℕ)
    (S : Finset (Fin m)) : Decidable (IsMinSet ℱ w S) := by
  unfold IsMinSet
  infer_instance

/-- For non-empty `ℱ`, `S` is a minimum-weight set iff `S ∈ ℱ` and its weight equals `minWeight`. -/
theorem isMinSet_iff_eq_minWeight {m : ℕ} {ℱ : Finset (Finset (Fin m))} (hℱ : ℱ.Nonempty)
    (w : Fin m → ℕ) (S : Finset (Fin m)) :
    IsMinSet ℱ w S ↔ S ∈ ℱ ∧ setWeightNat w S = minWeight ℱ hℱ w := by
  constructor
  · rintro ⟨hS, hle⟩
    refine ⟨hS, le_antisymm ?_ (minWeight_le hℱ w hS)⟩
    rcases exists_mem_minWeight hℱ w with ⟨T, hT, hEq⟩
    rw [← hEq]
    exact hle T hT
  · rintro ⟨hS, hEq⟩
    refine ⟨hS, fun T hT => ?_⟩
    rw [hEq]
    exact minWeight_le hℱ w hT

/-- Every non-empty family `ℱ` contains at least one minimum-weight set. -/
theorem exists_isMinSet {m : ℕ} {ℱ : Finset (Finset (Fin m))} (hℱ : ℱ.Nonempty)
    (w : Fin m → ℕ) : ∃ S, IsMinSet ℱ w S := by
  rcases exists_mem_minWeight hℱ w with ⟨S, hS, hEq⟩
  exact ⟨S, (isMinSet_iff_eq_minWeight hℱ w S).mpr ⟨hS, hEq⟩⟩

/-- Any two minimum-weight sets in `ℱ` have equal weight. -/
theorem isMinSet_weight_eq {m : ℕ} {ℱ : Finset (Finset (Fin m))} {w : Fin m → ℕ}
    {S₁ S₂ : Finset (Fin m)} (h₁ : IsMinSet ℱ w S₁) (h₂ : IsMinSet ℱ w S₂) :
    setWeightNat w S₁ = setWeightNat w S₂ :=
  le_antisymm (h₁.2 S₂ h₂.1) (h₂.2 S₁ h₁.1)

/-- The sub-family of all minimum-weight sets of `ℱ` under `w`. -/
def minSetFamily {m : ℕ} (ℱ : Finset (Finset (Fin m))) (w : Fin m → ℕ) :
    Finset (Finset (Fin m)) :=
  ℱ.filter (fun S => IsMinSet ℱ w S)

/-- Membership in `minSetFamily ℱ w` is equivalent to `IsMinSet ℱ w`. -/
theorem mem_minSetFamily_iff {m : ℕ} (ℱ : Finset (Finset (Fin m))) (w : Fin m → ℕ)
    (S : Finset (Fin m)) :
    S ∈ minSetFamily ℱ w ↔ IsMinSet ℱ w S := by
  simp only [minSetFamily, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => h.1

/-- `minSetFamily ℱ w` is non-empty whenever `ℱ` is non-empty. -/
theorem minSetFamily_nonempty {m : ℕ} {ℱ : Finset (Finset (Fin m))} (hℱ : ℱ.Nonempty)
    (w : Fin m → ℕ) : (minSetFamily ℱ w).Nonempty := by
  rcases exists_isMinSet hℱ w with ⟨S, hS⟩
  exact ⟨S, (mem_minSetFamily_iff ℱ w S).mpr hS⟩

/-- Predicate asserting that `ℱ` has a unique minimum-weight set under `w : Fin m → ℕ`. -/
def HasUniqueMin {m : ℕ} (ℱ : Finset (Finset (Fin m))) (w : Fin m → ℕ) : Prop :=
  ∃! S, IsMinSet ℱ w S

/-- `HasUniqueMin ℱ w` holds iff `minSetFamily ℱ w` has cardinality `1`. -/
theorem hasUniqueMin_iff_card_eq_one {m : ℕ} (ℱ : Finset (Finset (Fin m))) (w : Fin m → ℕ) :
    HasUniqueMin ℱ w ↔ (minSetFamily ℱ w).card = 1 := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨S, hS, huniq⟩
    refine ⟨S, ?_⟩
    ext T
    rw [mem_minSetFamily_iff, Finset.mem_singleton]
    exact ⟨fun hT => huniq T hT, fun hEq => hEq ▸ hS⟩
  · rintro ⟨S, hEq⟩
    refine ⟨S, ?_, ?_⟩
    · dsimp only
      rw [← mem_minSetFamily_iff, hEq]
      exact Finset.mem_singleton_self S
    · intro T hT
      have hmem : T ∈ minSetFamily ℱ w := (mem_minSetFamily_iff ℱ w T).mpr hT
      rw [hEq, Finset.mem_singleton] at hmem
      exact hmem

/-- `HasUniqueMin` is decidable via `minSetFamily`. -/
instance instDecidableHasUniqueMin {m : ℕ} (ℱ : Finset (Finset (Fin m))) (w : Fin m → ℕ) :
    Decidable (HasUniqueMin ℱ w) :=
  decidable_of_iff ((minSetFamily ℱ w).card = 1) (hasUniqueMin_iff_card_eq_one ℱ w).symm

/-- Predicate asserting that `ℱ` has a unique minimum-weight set under bounded weights
`w : Fin m → Fin W`. -/
def HasUniqueMinFin {m W : ℕ} (ℱ : Finset (Finset (Fin m))) (w : Fin m → Fin W) : Prop :=
  HasUniqueMin ℱ (valWeight w)

/-- `HasUniqueMinFin` is decidable. -/
instance instDecidableHasUniqueMinFin {m W : ℕ} (ℱ : Finset (Finset (Fin m)))
    (w : Fin m → Fin W) : Decidable (HasUniqueMinFin ℱ w) :=
  instDecidableHasUniqueMin ℱ (valWeight w)

/-- If `S*` is the unique minimum-weight set in `ℱ`, then every other set `T ∈ ℱ` has strictly
larger weight. -/
theorem lt_weight_of_unique_min {m : ℕ} {ℱ : Finset (Finset (Fin m))} {w : Fin m → ℕ}
    {Sstar : Finset (Fin m)} (hmin : IsMinSet ℱ w Sstar)
    (huniq : ∀ T, IsMinSet ℱ w T → T = Sstar) {T : Finset (Fin m)}
    (hT : T ∈ ℱ) (hne : T ≠ Sstar) :
    setWeightNat w Sstar < setWeightNat w T := by
  have hle : setWeightNat w Sstar ≤ setWeightNat w T := hmin.2 T hT
  rcases Nat.lt_or_eq_of_le hle with hlt | hEq
  · exact hlt
  · exfalso
    apply hne
    apply huniq T
    refine ⟨hT, fun U hU => ?_⟩
    rw [← hEq]
    exact hmin.2 U hU

/-! ## Section 2: The MVV Threshold Function and Ambiguity Characterization -/

/-- The sub-family of sets in `ℱ` containing element `e`. -/
def withElem {m : ℕ} (ℱ : Finset (Finset (Fin m))) (e : Fin m) : Finset (Finset (Fin m)) :=
  ℱ.filter (fun S => e ∈ S)

/-- The sub-family of sets in `ℱ` omitting element `e`. -/
def withoutElem {m : ℕ} (ℱ : Finset (Finset (Fin m))) (e : Fin m) : Finset (Finset (Fin m)) :=
  ℱ.filter (fun S => e ∉ S)

/-- Element `e` splits `ℱ` if some set in `ℱ` contains `e` and some set in `ℱ` omits `e`. -/
def IsSplit {m : ℕ} (ℱ : Finset (Finset (Fin m))) (e : Fin m) : Prop :=
  (withElem ℱ e).Nonempty ∧ (withoutElem ℱ e).Nonempty

/-- `IsSplit` is decidable. -/
instance instDecidableIsSplit {m : ℕ} (ℱ : Finset (Finset (Fin m))) (e : Fin m) :
    Decidable (IsSplit ℱ e) := by
  unfold IsSplit
  infer_instance

/-- The Mulmuley–Vazirani–Vazirani threshold function `α(e)`:
for a splitting element `e`,
`α(e) = min_{S ∈ ℱ, e ∉ S} w(S) - min_{S ∈ ℱ, e ∈ S} w(S \ {e})`,
computed on `zeroAt w e` so that it depends only on coordinates `i ≠ e`. -/
def threshold {m : ℕ} (ℱ : Finset (Finset (Fin m))) (e : Fin m) (w : Fin m → ℕ) : ℤ :=
  if h : IsSplit ℱ e then
    (minWeight (withoutElem ℱ e) h.2 (zeroAt w e) : ℤ) -
      (minWeight (withElem ℱ e) h.1 (zeroAt w e) : ℤ)
  else 0

/-- The threshold `threshold ℱ e w` is strictly independent of the weight `w e`. -/
theorem threshold_update {m : ℕ} (ℱ : Finset (Finset (Fin m))) (e : Fin m)
    (w : Fin m → ℕ) (v : ℕ) :
    threshold ℱ e (Function.update w e v) = threshold ℱ e w := by
  unfold threshold
  rw [zeroAt_update]

/-- Two weight functions agreeing on all coordinates `i ≠ e` have identical thresholds at `e`. -/
theorem threshold_eq_of_eq_ne {m : ℕ} (ℱ : Finset (Finset (Fin m))) (e : Fin m)
    {w₁ w₂ : Fin m → ℕ} (h : ∀ i, i ≠ e → w₁ i = w₂ i) :
    threshold ℱ e w₁ = threshold ℱ e w₂ := by
  unfold threshold
  rw [zeroAt_eq_of_eq_ne h]

/-- **Key MVV Ambiguity Lemma (`ambiguous_implies_exists_hit_threshold`):**
If a non-empty family `ℱ` does not have a unique minimum-weight set under `w`, then there exists
a splitting element `e : Fin m` whose weight hits the exact threshold `threshold ℱ e w`
(which depends only on the weights of coordinates other than `e`). -/
theorem ambiguous_implies_exists_hit_threshold {m : ℕ}
    {ℱ : Finset (Finset (Fin m))} (hℱ : ℱ.Nonempty) (w : Fin m → ℕ)
    (hamb : ¬ HasUniqueMin ℱ w) :
    ∃ e : Fin m, IsSplit ℱ e ∧ (w e : ℤ) = threshold ℱ e w := by
  -- Extract two distinct minimum-weight sets `S₁ ≠ S₂`.
  rcases exists_isMinSet hℱ w with ⟨S₁, hS₁⟩
  have hex₂ : ∃ S₂, IsMinSet ℱ w S₂ ∧ S₂ ≠ S₁ := by
    by_contra hnone
    push Not at hnone
    exact hamb ⟨S₁, hS₁, hnone⟩
  rcases hex₂ with ⟨S₂, hS₂, hne⟩
  -- Since `S₁ ≠ S₂`, find an element in the symmetric difference and orient `A` (with `e`) vs
  -- `B` (without `e`).
  have hdiff : ∃ e : Fin m, ∃ A B : Finset (Fin m),
      IsMinSet ℱ w A ∧ IsMinSet ℱ w B ∧ e ∈ A ∧ e ∉ B := by
    by_contra hno
    apply hne
    ext e
    constructor
    · intro he₂
      by_contra he₁
      exact hno ⟨e, S₂, S₁, hS₂, hS₁, he₂, he₁⟩
    · intro he₁
      by_contra he₂
      exact hno ⟨e, S₁, S₂, hS₁, hS₂, he₁, he₂⟩
  rcases hdiff with ⟨e, A, B, hA, hB, heA, heB⟩
  have hA_with : A ∈ withElem ℱ e := Finset.mem_filter.mpr ⟨hA.1, heA⟩
  have hB_without : B ∈ withoutElem ℱ e := Finset.mem_filter.mpr ⟨hB.1, heB⟩
  have hsplit : IsSplit ℱ e := ⟨⟨A, hA_with⟩, ⟨B, hB_without⟩⟩
  refine ⟨e, hsplit, ?_⟩
  -- Identify both sub-family minima on `zeroAt w e`.
  have hmin_without : minWeight (withoutElem ℱ e) hsplit.2 (zeroAt w e) = setWeightNat w B := by
    apply le_antisymm
    · calc minWeight (withoutElem ℱ e) hsplit.2 (zeroAt w e)
          ≤ setWeightNat (zeroAt w e) B := minWeight_le hsplit.2 (zeroAt w e) hB_without
        _ = setWeightNat w B := setWeightNat_zeroAt_of_not_mem w heB
    · refine le_minWeight hsplit.2 (zeroAt w e) fun T hT => ?_
      rcases Finset.mem_filter.mp hT with ⟨hTℱ, heT⟩
      rw [setWeightNat_zeroAt_of_not_mem w heT]
      exact hB.2 T hTℱ
  have hmin_with :
      minWeight (withElem ℱ e) hsplit.1 (zeroAt w e) = setWeightNat (zeroAt w e) A := by
    apply le_antisymm
    · exact minWeight_le hsplit.1 (zeroAt w e) hA_with
    · refine le_minWeight hsplit.1 (zeroAt w e) fun T hT => ?_
      rcases Finset.mem_filter.mp hT with ⟨hTℱ, heT⟩
      have hle : setWeightNat w A ≤ setWeightNat w T := hA.2 T hTℱ
      rw [setWeightNat_eq_zeroAt_add_of_mem w heA, setWeightNat_eq_zeroAt_add_of_mem w heT] at hle
      omega
  have hEqAB : setWeightNat w A = setWeightNat w B := isMinSet_weight_eq hA hB
  have hSplitA : setWeightNat w A = setWeightNat (zeroAt w e) A + w e :=
    setWeightNat_eq_zeroAt_add_of_mem w heA
  unfold threshold
  simp only [hsplit, ↓reduceDIte]
  rw [hmin_without, hmin_with]
  omega

/-! ## Section 3: Exact Finite Counting and the MVV (1987) Isolation Lemma -/

/-- The finset of bounded weight assignments `w : Fin m → Fin W` hitting the MVV threshold at `e`. -/
def badAt {m : ℕ} (ℱ : Finset (Finset (Fin m))) (W : ℕ) (e : Fin m) :
    Finset (Fin m → Fin W) :=
  Finset.univ.filter fun w => IsSplit ℱ e ∧ ((w e).val : ℤ) = threshold ℱ e (valWeight w)

/-- The finset of bounded weight assignments `w : Fin m → Fin W` that fail to isolate a unique
minimum-weight set in `ℱ`. -/
def nonIsolatedSet {m : ℕ} (ℱ : Finset (Finset (Fin m))) (W : ℕ) :
    Finset (Fin m → Fin W) :=
  Finset.univ.filter fun w => ¬ HasUniqueMinFin ℱ w

/-- The finset of bounded weight assignments `w : Fin m → Fin W` that isolate a unique
minimum-weight set in `ℱ`. -/
def isolatedSet {m : ℕ} (ℱ : Finset (Finset (Fin m))) (W : ℕ) :
    Finset (Fin m → Fin W) :=
  Finset.univ.filter fun w => HasUniqueMinFin ℱ w

/-- `isolatedSet` and `nonIsolatedSet` partition all `W ^ m` weight assignments. -/
theorem card_isolated_add_nonIsolated {m : ℕ} (ℱ : Finset (Finset (Fin m))) (W : ℕ) :
    (isolatedSet ℱ W).card + (nonIsolatedSet ℱ W).card = W ^ m := by
  have hdisj : Disjoint (isolatedSet ℱ W) (nonIsolatedSet ℱ W) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : isolatedSet ℱ W ∪ nonIsolatedSet ℱ W = Finset.univ := by
    ext w
    simp [isolatedSet, nonIsolatedSet, em]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simp [Fintype.card_pi, Fintype.card_fin]

/-- Every non-isolating bounded weight assignment belongs to `badAt ℱ W e` for some `e : Fin m`. -/
theorem nonIsolatedSet_subset_biUnion_badAt {m : ℕ} {ℱ : Finset (Finset (Fin m))}
    (hℱ : ℱ.Nonempty) (W : ℕ) :
    nonIsolatedSet ℱ W ⊆ Finset.univ.biUnion (badAt ℱ W) := by
  intro w hw
  rw [Finset.mem_biUnion]
  have hamb : ¬ HasUniqueMin ℱ (valWeight w) := (Finset.mem_filter.mp hw).2
  rcases ambiguous_implies_exists_hit_threshold hℱ (valWeight w) hamb with ⟨e, hsplit, hhit⟩
  exact ⟨e, Finset.mem_univ e, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hsplit, hhit⟩⟩

/-- **Exact Fiber Counting Lemma (`card_badAt_mul_le`):**
For every element `e : Fin m` and weight bound `W : ℕ`, at most a `1 / W` fraction of all
weight assignments hit the threshold at `e`: `W * (badAt ℱ W e).card ≤ W ^ m`.
Proved cleanly via the injective fiber map `(w, v) ↦ Function.update w e v` on
`(badAt ℱ W e) ×ˢ Finset.univ`. -/
theorem card_badAt_mul_le {m : ℕ} (ℱ : Finset (Finset (Fin m))) (W : ℕ) (e : Fin m) :
    W * (badAt ℱ W e).card ≤ W ^ m := by
  let S := badAt ℱ W e ×ˢ (Finset.univ : Finset (Fin W))
  let φ : (Fin m → Fin W) × Fin W → (Fin m → Fin W) := fun p => Function.update p.1 e p.2
  have hinj : Set.InjOn φ (S : Set ((Fin m → Fin W) × Fin W)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h₁ : p₁.1 ∈ badAt ℱ W e := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1
    have h₂ : p₂.1 ∈ badAt ℱ W e := (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1
    -- Evaluating `φ p₁ = φ p₂` at `e` gives `p₁.2 = p₂.2`.
    have hv : p₁.2 = p₂.2 := by
      have h := congrFun hEq e
      simpa [φ] using h
    -- Evaluating at `i ≠ e` gives `p₁.1 i = p₂.1 i`.
    have hne : ∀ i, i ≠ e → p₁.1 i = p₂.1 i := by
      intro i hi
      have h := congrFun hEq i
      simpa [φ, hi] using h
    -- Therefore the thresholds at `e` coincide, forcing `p₁.1 e = p₂.1 e`.
    have hthr : threshold ℱ e (valWeight p₁.1) = threshold ℱ e (valWeight p₂.1) :=
      threshold_eq_of_eq_ne ℱ e fun i hi => by
        simp only [valWeight, hne i hi]
    have hhit₁ : ((p₁.1 e).val : ℤ) = threshold ℱ e (valWeight p₁.1) :=
      (Finset.mem_filter.mp h₁).2.2
    have hhit₂ : ((p₂.1 e).val : ℤ) = threshold ℱ e (valWeight p₂.1) :=
      (Finset.mem_filter.mp h₂).2.2
    have he : p₁.1 e = p₂.1 e := by
      apply Fin.ext
      have hval : ((p₁.1 e).val : ℤ) = ((p₂.1 e).val : ℤ) := by rw [hhit₁, hthr, ← hhit₂]
      exact Int.ofNat.inj hval
    have hw : p₁.1 = p₂.1 := by
      ext i
      by_cases hi : i = e
      · subst hi; rw [he]
      · rw [hne i hi]
    exact Prod.ext hw hv
  have hmaps : Set.MapsTo φ (S : Set ((Fin m → Fin W) × Fin W))
      ((Finset.univ : Finset (Fin m → Fin W)) : Set (Fin m → Fin W)) :=
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  have hS : S.card = (badAt ℱ W e).card * W := by
    simp [S, Finset.card_product, Fintype.card_fin]
  have huniv : (Finset.univ : Finset (Fin m → Fin W)).card = W ^ m := by
    simp [Fintype.card_pi, Fintype.card_fin]
  rw [hS, huniv, mul_comm] at hcard
  exact hcard

/-- **Flagship Theorem 1 — The Mulmuley–Vazirani–Vazirani (1987) Isolation Lemma
(`mvv87_isolation_lemma`):**
For every finite ground set `Fin m`, every non-empty set family `ℱ : Finset (Finset (Fin m))`,
and every weight range `W : ℕ`,
`W * |{w : Fin m → Fin W | ¬ HasUniqueMinFin ℱ w}| ≤ m * W ^ m`,
completely independent of `|ℱ|` (even when `|ℱ| = 2 ^ m`). -/
theorem mvv87_isolation_lemma {m : ℕ} (ℱ : Finset (Finset (Fin m))) (hℱ : ℱ.Nonempty)
    (W : ℕ) :
    W * (nonIsolatedSet ℱ W).card ≤ m * W ^ m := by
  have hsub : (nonIsolatedSet ℱ W).card ≤ ∑ e : Fin m, (badAt ℱ W e).card := by
    calc (nonIsolatedSet ℱ W).card
        ≤ (Finset.univ.biUnion (badAt ℱ W)).card :=
          Finset.card_le_card (nonIsolatedSet_subset_biUnion_badAt hℱ W)
      _ ≤ ∑ e : Fin m, (badAt ℱ W e).card := Finset.card_biUnion_le
  calc W * (nonIsolatedSet ℱ W).card
      ≤ W * ∑ e : Fin m, (badAt ℱ W e).card := Nat.mul_le_mul_left W hsub
    _ = ∑ e : Fin m, W * (badAt ℱ W e).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _e : Fin m, W ^ m := Finset.sum_le_sum fun e _ => card_badAt_mul_le ℱ W e
    _ = m * W ^ m := by simp

/-- Complementary lower bound on the number of isolating weight functions:
`(W - m) * W ^ m ≤ W * |isolatedSet ℱ W|` whenever `m ≤ W`. -/
theorem mvv87_isolation_lemma_isolated_count {m : ℕ} (ℱ : Finset (Finset (Fin m)))
    (hℱ : ℱ.Nonempty) {W : ℕ} (hmW : m ≤ W) :
    (W - m) * W ^ m ≤ W * (isolatedSet ℱ W).card := by
  have hbad := mvv87_isolation_lemma ℱ hℱ W
  have hpart := card_isolated_add_nonIsolated ℱ W
  have htot : W * (isolatedSet ℱ W).card + W * (nonIsolatedSet ℱ W).card = W * W ^ m := by
    rw [← Nat.mul_add, hpart]
  have hsub : (W - m) * W ^ m + m * W ^ m = W * W ^ m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hmW]
  omega

/-- **MVV Half-Probability Corollary at `W = 2 * m` (`mvv87_isolation_half_prob`):**
Choosing weights uniformly from `{0, …, 2 m - 1}` isolates a unique minimum-weight set in `ℱ`
on at least half of all `(2 m) ^ m` assignments:
`(2 * m) ^ m ≤ 2 * |isolatedSet ℱ (2 * m)|`. -/
theorem mvv87_isolation_half_prob {m : ℕ} (ℱ : Finset (Finset (Fin m))) (hℱ : ℱ.Nonempty) :
    (2 * m) ^ m ≤ 2 * (isolatedSet ℱ (2 * m)).card := by
  by_cases hm : m = 0
  · subst hm
    have huniv : ∀ w : Fin 0 → Fin 0, HasUniqueMinFin ℱ w := by
      intro w
      have hF : ℱ = {∅} := by
        ext S
        constructor
        · intro _
          rw [Finset.mem_singleton]
          ext x
          exact Fin.elim0 x
        · intro hS
          rw [Finset.mem_singleton.mp hS]
          rcases hℱ with ⟨T, hT⟩
          have hTe : T = ∅ := by ext x; exact Fin.elim0 x
          exact hTe ▸ hT
      refine ⟨∅, ⟨by rw [hF]; exact Finset.mem_singleton_self _, fun T hT => ?_⟩, ?_⟩
      · rw [hF, Finset.mem_singleton] at hT; subst hT; exact le_rfl
      · intro T hT; have h1 := hT.1; rw [hF, Finset.mem_singleton] at h1; exact h1
    have hcard : (isolatedSet ℱ 0).card = 1 := by
      have hEq : isolatedSet ℱ 0 = Finset.univ := by
        ext w; simp [isolatedSet, huniv w]
      rw [hEq]
      simp
    simp [hcard]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hcnt := mvv87_isolation_lemma_isolated_count ℱ hℱ (W := 2 * m) (by omega)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at hcnt
    have hmul : m * (2 * m) ^ m ≤ m * (2 * (isolatedSet ℱ (2 * m)).card) := by
      calc m * (2 * m) ^ m ≤ (2 * m) * (isolatedSet ℱ (2 * m)).card := hcnt
        _ = m * (2 * (isolatedSet ℱ (2 * m)).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Rational Probability Form of the Isolation Lemma (`mvv87_isolation_prob_rat`):**
For every `W ≥ 1` and non-empty family `ℱ`,
`1 - (m : ℚ) / W ≤ |isolatedSet ℱ W| / W ^ m`. -/
theorem mvv87_isolation_prob_rat {m : ℕ} (ℱ : Finset (Finset (Fin m))) (hℱ : ℱ.Nonempty)
    {W : ℕ} (hW : 1 ≤ W) :
    (1 : ℚ) - (m : ℚ) / (W : ℚ) ≤
      ((isolatedSet ℱ W).card : ℚ) / ((W ^ m : ℕ) : ℚ) := by
  have hWq : (0 : ℚ) < (W : ℚ) := by exact_mod_cast (show 0 < W by omega)
  have hWmq : (0 : ℚ) < ((W ^ m : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_pos (show 0 < W by omega) (n := m)
  have hbad : (W : ℚ) * ((nonIsolatedSet ℱ W).card : ℚ) ≤ (m : ℚ) * ((W ^ m : ℕ) : ℚ) := by
    exact_mod_cast mvv87_isolation_lemma ℱ hℱ W
  have hpart : ((isolatedSet ℱ W).card : ℚ) + ((nonIsolatedSet ℱ W).card : ℚ) =
      ((W ^ m : ℕ) : ℚ) := by
    exact_mod_cast card_isolated_add_nonIsolated ℱ W
  have hmul : (W : ℚ) * ((W ^ m : ℕ) : ℚ) - (m : ℚ) * ((W ^ m : ℕ) : ℚ) ≤
      (W : ℚ) * ((isolatedSet ℱ W).card : ℚ) := by
    nlinarith
  have hdiv : ((W : ℚ) - (m : ℚ)) / (W : ℚ) ≤
      ((isolatedSet ℱ W).card : ℚ) / ((W ^ m : ℕ) : ℚ) := by
    rw [div_le_div_iff₀ hWq hWmq]
    nlinarith
  have h1 : (1 : ℚ) - (m : ℚ) / (W : ℚ) = ((W : ℚ) - (m : ℚ)) / (W : ℚ) := by
    field_simp
  rw [h1]
  exact hdiv

/-- The finset of `t`-tuples of independent bounded weight assignments where all `t` trials fail
to isolate a unique minimum-weight set in `ℱ`. -/
def allNonIsolatedTrials {m : ℕ} (ℱ : Finset (Finset (Fin m))) (W t : ℕ) :
    Finset (Fin t → Fin m → Fin W) :=
  Finset.univ.filter fun ws => ∀ k : Fin t, ¬ HasUniqueMinFin ℱ (ws k)

/-- The cardinality of `allNonIsolatedTrials ℱ W t` is exactly `(nonIsolatedSet ℱ W).card ^ t`. -/
theorem card_allNonIsolatedTrials {m : ℕ} (ℱ : Finset (Finset (Fin m))) (W t : ℕ) :
    (allNonIsolatedTrials ℱ W t).card = (nonIsolatedSet ℱ W).card ^ t := by
  have hEq : allNonIsolatedTrials ℱ W t =
      Fintype.piFinset (fun _ : Fin t => nonIsolatedSet ℱ W) := by
    ext ws
    simp [allNonIsolatedTrials, nonIsolatedSet, Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset]
  simp

/-- **Parallel Amplification of the Isolation Lemma (`mvv87_isolation_amplification`):**
Across `t` independent random weight trials, the fraction of outcomes in which every trial fails
isolation is bounded by `(m / W) ^ t`:
`W ^ t * |allNonIsolatedTrials ℱ W t| ≤ m ^ t * W ^ (m * t)`. -/
theorem mvv87_isolation_amplification {m : ℕ} (ℱ : Finset (Finset (Fin m))) (hℱ : ℱ.Nonempty)
    (W t : ℕ) :
    W ^ t * (allNonIsolatedTrials ℱ W t).card ≤ m ^ t * W ^ (m * t) := by
  rw [card_allNonIsolatedTrials]
  have h1 := Nat.pow_le_pow_left (mvv87_isolation_lemma ℱ hℱ W) t
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at h1
  exact h1

/-- At `W = 2 * m`, `t` independent trials fail simultaneously on at most a `2 ^ (-t)` fraction
of all `(2 * m) ^ (m * t)` outcomes. -/
theorem mvv87_isolation_amplification_half {m : ℕ} (ℱ : Finset (Finset (Fin m)))
    (hℱ : ℱ.Nonempty) (t : ℕ) :
    2 ^ t * (allNonIsolatedTrials ℱ (2 * m) t).card ≤ (2 * m) ^ (m * t) := by
  by_cases hm : m = 0
  · subst hm
    have hbad0 : (nonIsolatedSet ℱ 0).card = 0 := by
      have hhalf := mvv87_isolation_half_prob ℱ hℱ
      have hpart := card_isolated_add_nonIsolated ℱ 0
      simp only [Nat.mul_zero, Nat.pow_zero] at hhalf hpart
      omega
    rw [card_allNonIsolatedTrials, hbad0]
    cases t with
    | zero => simp
    | succ k => simp
  · have hpos : 0 < m ^ t := Nat.pow_pos (Nat.pos_of_ne_zero hm)
    have hamp := mvv87_isolation_amplification ℱ hℱ (2 * m) t
    have hsplit : (2 * m) ^ t = m ^ t * 2 ^ t := by rw [Nat.mul_pow, mul_comm]
    rw [hsplit, mul_assoc] at hamp
    exact Nat.le_of_mul_le_mul_left hamp hpos

/-! ## Section 4: Exact 2-Adic Valuation Isolation and Computable `twoValNat` -/

/-- Exact `2`-adic valuation predicate over `ℤ`: `hasExactTwoPowDiv k x` asserts that
`2 ^ k ∣ x` and `¬ (2 ^ (k + 1) ∣ x)`. -/
def hasExactTwoPowDiv (k : ℕ) (x : ℤ) : Prop :=
  ((2 : ℤ) ^ k ∣ x) ∧ ¬ ((2 : ℤ) ^ (k + 1) ∣ x)

/-- `hasExactTwoPowDiv` is decidable. -/
instance instDecidableHasExactTwoPowDiv (k : ℕ) (x : ℤ) : Decidable (hasExactTwoPowDiv k x) := by
  unfold hasExactTwoPowDiv
  infer_instance

/-- Any integer with an exact `2`-adic valuation is nonzero. -/
theorem hasExactTwoPowDiv_ne_zero {k : ℕ} {x : ℤ} (h : hasExactTwoPowDiv k x) : x ≠ 0 := by
  intro hx
  subst hx
  exact h.2 (dvd_zero _)

/-- If `2 ^ (k + 1) ∣ x`, then `x` cannot have exact `2`-adic valuation `k`. -/
theorem not_hasExactTwoPowDiv_of_dvd_succ {k : ℕ} {x : ℤ} (hdvd : (2 : ℤ) ^ (k + 1) ∣ x) :
    ¬ hasExactTwoPowDiv k x :=
  fun h => h.2 hdvd

/-- Exact `2`-adic valuation is unique: if `hasExactTwoPowDiv k₁ x` and `hasExactTwoPowDiv k₂ x`,
then `k₁ = k₂`. -/
theorem hasExactTwoPowDiv_unique {k₁ k₂ : ℕ} {x : ℤ}
    (h₁ : hasExactTwoPowDiv k₁ x) (h₂ : hasExactTwoPowDiv k₂ x) : k₁ = k₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℤ) ^ (k₁ + 1) ∣ (2 : ℤ) ^ k₂ := pow_dvd_pow (2 : ℤ) hlt
    exact h₁.2 (dvd_trans hpow h₂.1)
  · have hpow : (2 : ℤ) ^ (k₂ + 1) ∣ (2 : ℤ) ^ k₁ := pow_dvd_pow (2 : ℤ) hgt
    exact h₂.2 (dvd_trans hpow h₁.1)

/-- Negating an integer preserves exact `2`-adic valuation. -/
theorem hasExactTwoPowDiv_neg {k : ℕ} {x : ℤ} :
    hasExactTwoPowDiv k (-x) ↔ hasExactTwoPowDiv k x := by
  simp [hasExactTwoPowDiv]

/-- Shifting by `2 ^ r` shifts exact `2`-adic valuation by `r`. -/
theorem hasExactTwoPowDiv_mul_pow2 {k r : ℕ} {x : ℤ} :
    hasExactTwoPowDiv (k + r) ((2 : ℤ) ^ r * x) ↔ hasExactTwoPowDiv k x := by
  have hne : (2 : ℤ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have h1 : (2 : ℤ) ^ (k + r) = (2 : ℤ) ^ r * (2 : ℤ) ^ k := by rw [pow_add, mul_comm]
  have h2 : (2 : ℤ) ^ (k + r + 1) = (2 : ℤ) ^ r * (2 : ℤ) ^ (k + 1) := by
    rw [show k + r + 1 = (k + 1) + r by omega, pow_add, mul_comm]
  unfold hasExactTwoPowDiv
  rw [h1, h2, mul_dvd_mul_iff_left hne, mul_dvd_mul_iff_left hne]

/-- Shifted version with `r + k` order. -/
theorem hasExactTwoPowDiv_pow2_mul {r k : ℕ} {x : ℤ} :
    hasExactTwoPowDiv (r + k) ((2 : ℤ) ^ r * x) ↔ hasExactTwoPowDiv k x := by
  rw [Nat.add_comm r k]
  exact hasExactTwoPowDiv_mul_pow2

/-- An odd integer `2 * q + 1` or `2 * q - 1` is not divisible by `2`. -/
theorem not_two_dvd_unit_add_two_mul {s q : ℤ} (hs : s = 1 ∨ s = -1) :
    ¬ ((2 : ℤ) ∣ s + 2 * q) := by
  rintro ⟨t, ht⟩
  rcases hs with rfl | rfl <;> omega

/-- Primality of `2` over `ℤ`: if `2 ∣ a * b` then `2 ∣ a` or `2 ∣ b`. -/
theorem two_dvd_mul_int {a b : ℤ} (h : (2 : ℤ) ∣ a * b) : (2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b := by
  rcases h with ⟨k, hk⟩
  by_cases ha : a % 2 = 0
  · left; exact Int.dvd_of_emod_eq_zero ha
  · right
    by_cases hb : b % 2 = 0
    · exact Int.dvd_of_emod_eq_zero hb
    · exfalso
      have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have h1 : (a * b) % 2 = 1 := by
        rw [Int.mul_emod, ha1, hb1]
        decide
      have h0 : (a * b) % 2 = 0 := by omega
      omega

/-- Exact `2`-adic valuation of a product of two integers is the sum of their valuations. -/
theorem hasExactTwoPowDiv_mul {k₁ k₂ : ℕ} {x₁ x₂ : ℤ}
    (h₁ : hasExactTwoPowDiv k₁ x₁) (h₂ : hasExactTwoPowDiv k₂ x₂) :
    hasExactTwoPowDiv (k₁ + k₂) (x₁ * x₂) := by
  rcases h₁.1 with ⟨q₁, rfl⟩
  rcases h₂.1 with ⟨q₂, rfl⟩
  have hodd₁ : ¬ ((2 : ℤ) ∣ q₁) := by
    intro hq; apply h₁.2
    rw [pow_succ]; exact mul_dvd_mul_left ((2 : ℤ) ^ k₁) hq
  have hodd₂ : ¬ ((2 : ℤ) ∣ q₂) := by
    intro hq; apply h₂.2
    rw [pow_succ]; exact mul_dvd_mul_left ((2 : ℤ) ^ k₂) hq
  constructor
  · refine ⟨q₁ * q₂, ?_⟩
    rw [pow_add]; ring
  · intro hdvd
    have hprod : (2 : ℤ) ^ k₁ * q₁ * ((2 : ℤ) ^ k₂ * q₂) =
        (2 : ℤ) ^ (k₁ + k₂) * (q₁ * q₂) := by rw [pow_add]; ring
    rw [hprod, pow_succ] at hdvd
    have h2 : (2 : ℤ) ∣ q₁ * q₂ := by
      have hne : (2 : ℤ) ^ (k₁ + k₂) ≠ 0 := pow_ne_zero (k₁ + k₂) (by norm_num)
      exact (mul_dvd_mul_iff_left hne).mp hdvd
    rcases two_dvd_mul_int h2 with h | h
    · exact hodd₁ h
    · exact hodd₂ h

/-- If `2 ^ (2 * k) ∣ x ^ 2`, then `2 ^ k ∣ x`. -/
theorem pow2_dvd_of_pow2_two_mul_dvd_sq {k : ℕ} {x : ℤ}
    (h : (2 : ℤ) ^ (2 * k) ∣ x ^ 2) : (2 : ℤ) ^ k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h2 : (2 : ℤ) ∣ x * x := by
      have hpow : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * (k + 1)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        exact dvd_mul_left _ _
      rw [← sq]
      exact dvd_trans hpow h
    have h2x : (2 : ℤ) ∣ x := by
      rcases two_dvd_mul_int h2 with h' | h' <;> exact h'
    rcases h2x with ⟨z, rfl⟩
    have hz : (2 : ℤ) ^ (2 * k) ∣ z ^ 2 := by
      have hEq : (2 * z) ^ 2 = (2 : ℤ) ^ 2 * z ^ 2 := by ring
      have hpow : (2 : ℤ) ^ (2 * (k + 1)) = (2 : ℤ) ^ 2 * (2 : ℤ) ^ (2 * k) := by
        rw [← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]
      rw [hEq, hpow] at h
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ^ 2 ≠ 0)).mp h
    rcases ih hz with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    rw [pow_succ]; ring

/-- **Squaring Criterion for Exact 2-Adic Valuation (`hasExactTwoPowDiv_sq_iff`):**
For every `k : ℕ` and `x : ℤ`, `x ^ 2` has exact `2`-adic valuation `2 * k` if and only if
`x` has exact `2`-adic valuation `k`. Used for general-graph Tutte adjugate recovery. -/
theorem hasExactTwoPowDiv_sq_iff {k : ℕ} {x : ℤ} :
    hasExactTwoPowDiv (2 * k) (x ^ 2) ↔ hasExactTwoPowDiv k x := by
  constructor
  · intro hsq
    refine ⟨pow2_dvd_of_pow2_two_mul_dvd_sq hsq.1, fun hsucc => ?_⟩
    rcases hsucc with ⟨q, rfl⟩
    apply hsq.2
    refine ⟨2 * q ^ 2, ?_⟩
    rw [mul_pow, ← pow_mul]
    have hpow : (2 : ℤ) ^ ((k + 1) * 2) = (2 : ℤ) ^ (2 * k + 1) * 2 := by
      rw [← pow_succ, show (k + 1) * 2 = 2 * k + 1 + 1 by omega]
    rw [hpow]; ring
  · intro hx
    rw [sq, show 2 * k = k + k by omega]
    exact hasExactTwoPowDiv_mul hx hx

/-- If every term in a finite `{±1}`-weighted (or arbitrary integer-weighted) sum has exponent at
least `K`, then `2 ^ K` divides the sum. -/
theorem pow2_sum_dvd_of_all_ge {α : Type*} (A : Finset α) (wt : α → ℕ) (σ : α → ℤ) (K : ℕ)
    (hge : ∀ a ∈ A, K ≤ wt a) :
    (2 : ℤ) ^ K ∣ ∑ a ∈ A, σ a * (2 : ℤ) ^ (wt a) := by
  refine Finset.dvd_sum fun a ha => ?_
  have hpow : (2 : ℤ) ^ K ∣ (2 : ℤ) ^ (wt a) := pow_dvd_pow (2 : ℤ) (hge a ha)
  exact dvd_mul_of_dvd_right hpow (σ a)

/-- **Generalized 2-Adic Valuation Isolation Lemma (`unique_min_pow2_sum_odd_general`):**
For any finite index set `A : Finset α`, natural weights `wt : α → ℕ`, and signs `σ : α → ℤ`
with `σ a* ∈ {-1, +1}`, if `a* ∈ A` is strictly lighter than every other element of `A`, then
`∑ a ∈ A, σ a * 2 ^ (wt a)` has exact `2`-adic valuation `wt a*` (and in particular is nonzero). -/
theorem unique_min_pow2_sum_odd_general {α : Type*} [DecidableEq α]
    (A : Finset α) (wt : α → ℕ) (σ : α → ℤ) {astar : α}
    (hmem : astar ∈ A) (hsign : σ astar = 1 ∨ σ astar = -1)
    (hstrict : ∀ b ∈ A, b ≠ astar → wt astar < wt b) :
    hasExactTwoPowDiv (wt astar) (∑ a ∈ A, σ a * (2 : ℤ) ^ (wt a)) := by
  rw [← Finset.add_sum_erase A (fun a => σ a * (2 : ℤ) ^ (wt a)) hmem]
  have hrest : (2 : ℤ) ^ (wt astar + 1) ∣ ∑ b ∈ A.erase astar, σ b * (2 : ℤ) ^ (wt b) := by
    apply pow2_sum_dvd_of_all_ge
    intro b hb
    rcases Finset.mem_erase.mp hb with ⟨hne, hbA⟩
    exact hstrict b hbA hne
  rcases hrest with ⟨q, hq⟩
  rw [hq, pow_succ]
  have hfactor : σ astar * (2 : ℤ) ^ wt astar + (2 : ℤ) ^ wt astar * 2 * q =
      (2 : ℤ) ^ wt astar * (σ astar + 2 * q) := by ring
  rw [hfactor]
  constructor
  · exact dvd_mul_right _ _
  · intro hdvd
    rw [pow_succ] at hdvd
    have hne : (2 : ℤ) ^ wt astar ≠ 0 := pow_ne_zero (wt astar) (by norm_num)
    have h2 : (2 : ℤ) ∣ σ astar + 2 * q := (mul_dvd_mul_iff_left hne).mp hdvd
    exact not_two_dvd_unit_add_two_mul hsign h2

/-- **MVV 2-Adic Valuation Isolation Corollary (`mvv87_unique_min_pow2_sum_odd`):**
For any non-empty set family `ℱ : Finset (Finset (Fin m))`, weight function `w : Fin m → ℕ`, and
signed coefficients `σ : Finset (Fin m) → ℤ` with `σ S ∈ {-1, +1}` for all `S ∈ ℱ`, if `S*` is
the unique minimum-weight set in `ℱ` of weight `W* = setWeightNat w S*`, then
`∑ S ∈ ℱ, σ S * 2 ^ (setWeightNat w S)` is divisible by `2 ^ W*`, not divisible by `2 ^ (W* + 1)`,
and in particular nonzero. -/
theorem mvv87_unique_min_pow2_sum_odd {m : ℕ} (ℱ : Finset (Finset (Fin m)))
    (w : Fin m → ℕ) (σ : Finset (Fin m) → ℤ) {Sstar : Finset (Fin m)}
    (hmin : IsMinSet ℱ w Sstar) (huniq : ∀ T, IsMinSet ℱ w T → T = Sstar)
    (hsign : ∀ S ∈ ℱ, σ S = 1 ∨ σ S = -1) :
    hasExactTwoPowDiv (setWeightNat w Sstar)
      (∑ S ∈ ℱ, σ S * (2 : ℤ) ^ (setWeightNat w S)) ∧
    (∑ S ∈ ℱ, σ S * (2 : ℤ) ^ (setWeightNat w S)) ≠ 0 := by
  have hval := unique_min_pow2_sum_odd_general ℱ (setWeightNat w) σ hmin.1 (hsign Sstar hmin.1)
    (fun T hT hne => lt_weight_of_unique_min hmin huniq hT hne)
  exact ⟨hval, hasExactTwoPowDiv_ne_zero hval⟩

/-- Computable `2`-adic valuation on natural numbers: returns the largest `k` with `2 ^ k ∣ n`
for `n > 0`, and `0` for `n = 0`. -/
def twoValNat (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + twoValNat (n / 2)
  else 0
termination_by n
decreasing_by omega

/-- For every positive natural number `n`, `2 ^ (twoValNat n) ∣ n` and
`¬ (2 ^ (twoValNat n + 1) ∣ n)`. -/
theorem twoValNat_spec : ∀ n : ℕ, n ≠ 0 →
    (2 ^ twoValNat n ∣ n) ∧ ¬ (2 ^ (twoValNat n + 1) ∣ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [twoValNat]
    simp only [hn, ↓reduceDIte]
    by_cases heven : n % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hhalf_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hhalf_ne : n / 2 ≠ 0 := by omega
      have hsub := ih (n / 2) hhalf_lt hhalf_ne
      have hn_eq : n = 2 * (n / 2) := by omega
      constructor
      · have h1 : 2 ^ (1 + twoValNat (n / 2)) = 2 * 2 ^ twoValNat (n / 2) := by
          rw [show 1 + twoValNat (n / 2) = twoValNat (n / 2) + 1 by omega, pow_succ, mul_comm]
        rw [h1]
        conv_rhs => rw [hn_eq]
        exact Nat.mul_dvd_mul_left 2 hsub.1
      · intro hdvd
        apply hsub.2
        have h1 : 2 ^ (1 + twoValNat (n / 2) + 1) = 2 * 2 ^ (twoValNat (n / 2) + 1) := by
          rw [show 1 + twoValNat (n / 2) + 1 = (twoValNat (n / 2) + 1) + 1 by omega,
            pow_succ, mul_comm]
        rw [h1] at hdvd
        conv_rhs at hdvd => rw [hn_eq]
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
    · simp only [heven, ↓reduceIte]
      constructor
      · simp
      · intro hdvd
        have h2 : 2 ∣ n := by simpa using hdvd
        exact heven (Nat.dvd_iff_mod_eq_zero.mp h2)

/-- For any nonzero integer `x`, `hasExactTwoPowDiv k x` holds if and only if
`twoValNat x.natAbs = k`. -/
theorem hasExactTwoPowDiv_iff_twoValNat {k : ℕ} {x : ℤ} (hx : x ≠ 0) :
    hasExactTwoPowDiv k x ↔ twoValNat x.natAbs = k := by
  have hna : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hspec := twoValNat_spec x.natAbs hna
  have hint : hasExactTwoPowDiv (twoValNat x.natAbs) x := by
    constructor
    · have h1 : ((2 ^ twoValNat x.natAbs : ℕ) : ℤ) ∣ x := Int.ofNat_dvd_left.mpr hspec.1
      simpa using h1
    · intro hdvd
      have h1 : ((2 ^ (twoValNat x.natAbs + 1) : ℕ) : ℤ) ∣ x := by simpa using hdvd
      exact hspec.2 (Int.ofNat_dvd_left.mp h1)
  constructor
  · intro hk
    exact hasExactTwoPowDiv_unique hint hk
  · intro hEq
    exact hEq ▸ hint

end PNP.MVV87IsolationLemma
