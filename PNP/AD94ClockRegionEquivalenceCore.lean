/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AD94TimedAutomataClockCore
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Alur–Dill Clock-Region Equivalence, Finite Quotient, and Time-Abstract Bisimulation

This module formalizes Section 4.1 of Rajeev Alur and David L. Dill's *A theory of timed automata*
(*Theoretical Computer Science* **126**(2):183–235, April 1994,
`doi:10.1016/0304-3975(94)90010-8`), establishing the finite clock-region quotient that collapses
the uncountable/dense valuation space `Val k := Fin k → ℚ≥0` into a finite time-abstract
bisimulation:

1. **Clock-Region Equivalence (`RegionEquiv c v w`, `v ∼_c w`):**
   - Two clock valuations `v, w : Val k` are `c`-region-equivalent iff for every clock `x`, either
     both exceed `c x` or both lie in `[0, c x]` with equal integer floor; active clocks agree on
     having zero fractional part; and active clock pairs agree on the weak fractional order
     `tfrac (v x) ≤ tfrac (v y)`.
2. **Concrete Finite Clock Regions (`ClockRegion c`) & Exact Bijection:**
   - Explicit finite, decidable encoding `RawClockRegion k c` pairing capped integer parts
     `Fin (c x + 2)` with contiguous fractional ranks `Fin (k + 1)`, restricted by `ValidRegion` to
     inhabited regions `ClockRegion c`.
   - Computable quotient map `regionOf c : Val k → ClockRegion c` and canonical representative
     valuation `repVal : ClockRegion c → Val k` proving:
     - `regionOf_repVal`: `regionOf c (repVal r) = r` (zero ghost regions),
     - `regionOf_eq_iff_regionEquiv`: `regionOf c v = regionOf c w ↔ RegionEquiv c v w`,
     - `ad94_region_card_le` and `ad94_region_card_le_alur_dill`:
       `Fintype.card (ClockRegion c) ≤ k! · 2^k · ∏ (c x + 2) ≤ k! · 2^k · ∏ (2 c x + 2)`.
3. **Flagship Theorem 1 (Time-Abstract Bisimulation — Alur–Dill Lemma 4.3):**
   - `ad94_region_guard_iff`: guard invariance for all guards bounded by `c`,
   - `ad94_region_reset_congr`: exact congruence under arbitrary clock resets `R`,
   - `ad94_region_delay_bisim`: time-elapse bisimulation (`v ∼_c w → ∀ d, ∃ d', v + d ∼_c w + d'`).
4. **Computable Time-Successor & Potential Convergence:**
   - Computable `timeSucc : ClockRegion c → ClockRegion c` with strict potential decrease
     (`regionPotential`), proving every continuous delay `delayVal v d` lands in
     `timeSucc^[n] (regionOf c v)` for some `n ≤ maxTimeSteps c := 2 * ∑ x, (c x + 1)`.
-/

namespace PNP.AD94TimedAutomata

open Finset

/-! ## Clock-Region Equivalence Relation `RegionEquiv` (Alur–Dill 1994 §4.1) -/

/-- Alur–Dill clock-region equivalence `v ∼_c w` relative to maximal constant vector `c : Fin k → ℕ`. -/
def RegionEquiv {k : ℕ} (c : Fin k → ℕ) (v w : Val k) : Prop :=
  (∀ x : Fin k,
    ((c x : Time) < v x ∧ (c x : Time) < w x) ∨
    (v x ≤ (c x : Time) ∧ w x ≤ (c x : Time) ∧ tfloor (v x) = tfloor (w x))) ∧
  (∀ x : Fin k, v x ≤ (c x : Time) → (tfrac (v x) = 0 ↔ tfrac (w x) = 0)) ∧
  (∀ x y : Fin k, v x ≤ (c x : Time) → v y ≤ (c y : Time) →
    (tfrac (v x) ≤ tfrac (v y) ↔ tfrac (w x) ≤ tfrac (w y)))

/-- Active-clock predicate `v x ≤ c x` is preserved by `RegionEquiv`. -/
theorem RegionEquiv.le_iff {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) (x : Fin k) :
    v x ≤ (c x : Time) ↔ w x ≤ (c x : Time) := by
  rcases h.1 x with ⟨hv, hw⟩ | ⟨hv, hw, _⟩
  · exact ⟨fun hle => False.elim (not_lt_of_ge hle hv), fun hle => False.elim (not_lt_of_ge hle hw)⟩
  · exact ⟨fun _ => hw, fun _ => hv⟩

/-- Overflow predicate `c x < v x` is preserved by `RegionEquiv`. -/
theorem RegionEquiv.gt_iff {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) (x : Fin k) :
    (c x : Time) < v x ↔ (c x : Time) < w x := by
  rw [← not_le, ← not_le, h.le_iff x]

/-- Active clocks in equivalent valuations share the exact same integer floor. -/
theorem RegionEquiv.tfloor_eq {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) {x : Fin k} (hx : v x ≤ (c x : Time)) :
    tfloor (v x) = tfloor (w x) := by
  rcases h.1 x with ⟨hv, _⟩ | ⟨_, _, hf⟩
  · exact False.elim (not_lt_of_ge hx hv)
  · exact hf

/-- Active clocks in equivalent valuations agree on having strictly positive fractional part. -/
theorem RegionEquiv.tfrac_pos_iff {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) {x : Fin k} (hx : v x ≤ (c x : Time)) :
    0 < tfrac (v x) ↔ 0 < tfrac (w x) := by
  have h0 := h.2.1 x hx
  have hv := tfrac_nonneg (v x)
  have hw := tfrac_nonneg (w x)
  constructor <;> intro hp
  · have hne : tfrac (w x) ≠ 0 := fun hz => ne_of_gt hp (h0.mpr hz)
    exact lt_of_le_of_ne hw hne.symm
  · have hne : tfrac (v x) ≠ 0 := fun hz => ne_of_gt hp (h0.mp hz)
    exact lt_of_le_of_ne hv hne.symm

/-- Active clock pairs in equivalent valuations agree on strict fractional inequality. -/
theorem RegionEquiv.tfrac_lt_iff {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) {x y : Fin k} (hx : v x ≤ (c x : Time)) (hy : v y ≤ (c y : Time)) :
    tfrac (v x) < tfrac (v y) ↔ tfrac (w x) < tfrac (w y) := by
  rw [← not_le, ← not_le, h.2.2 y x hy hx]

/-- Active clock pairs in equivalent valuations agree on fractional equality. -/
theorem RegionEquiv.tfrac_eq_iff {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) {x y : Fin k} (hx : v x ≤ (c x : Time)) (hy : v y ≤ (c y : Time)) :
    tfrac (v x) = tfrac (v y) ↔ tfrac (w x) = tfrac (w y) := by
  rw [le_antisymm_iff, le_antisymm_iff, h.2.2 x y hx hy, h.2.2 y x hy hx]

/-- Reflexivity of `RegionEquiv c`. -/
theorem regionEquiv_refl {k : ℕ} (c : Fin k → ℕ) (v : Val k) : RegionEquiv c v v := by
  refine ⟨fun x => ?_, fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  by_cases h : v x ≤ (c x : Time)
  · exact Or.inr ⟨h, h, rfl⟩
  · exact Or.inl ⟨lt_of_not_ge h, lt_of_not_ge h⟩

/-- Symmetry of `RegionEquiv c`. -/
theorem regionEquiv_symm {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) : RegionEquiv c w v := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
  · rcases h.1 x with ⟨hv, hw⟩ | ⟨hv, hw, hf⟩
    · exact Or.inl ⟨hw, hv⟩
    · exact Or.inr ⟨hw, hv, hf.symm⟩
  · exact (h.2.1 x ((h.le_iff x).mpr hx)).symm
  · exact (h.2.2 x y ((h.le_iff x).mpr hx) ((h.le_iff y).mpr hy)).symm

/-- Transitivity of `RegionEquiv c`. -/
theorem regionEquiv_trans {k : ℕ} {c : Fin k → ℕ} {u v w : Val k}
    (h₁ : RegionEquiv c u v) (h₂ : RegionEquiv c v w) : RegionEquiv c u w := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
  · rcases h₁.1 x with ⟨hu, hv⟩ | ⟨hu, hv, hf₁⟩
    · exact Or.inl ⟨hu, (h₂.gt_iff x).mp hv⟩
    · exact Or.inr ⟨hu, (h₂.le_iff x).mp hv, hf₁.trans (h₂.tfloor_eq hv)⟩
  · exact (h₁.2.1 x hx).trans (h₂.2.1 x ((h₁.le_iff x).mp hx))
  · exact (h₁.2.2 x y hx hy).trans (h₂.2.2 x y ((h₁.le_iff x).mp hx) ((h₁.le_iff y).mp hy))

/-- `RegionEquiv c` is an equivalence relation on `Val k`. -/
theorem regionEquiv_equivalence {k : ℕ} (c : Fin k → ℕ) : Equivalence (RegionEquiv c) :=
  ⟨regionEquiv_refl c, regionEquiv_symm, regionEquiv_trans⟩

/-! ## Concrete Finite Clock Regions (`ClockRegion c`) -/

/-- Unvalidated clock-region record storing capped integer parts and fractional ranks. -/
structure RawClockRegion (k : ℕ) (c : Fin k → ℕ) where
  -- Integer floor (`0..c x`) for active clocks, or `c x + 1` when clock `x` exceeds `c x`.
  intPart : (x : Fin k) → Fin (c x + 2)
  -- `0` for inactive or integer-valued clocks; contiguous ranks `1..m` for positive fracs.
  fracRank : Fin k → Fin (k + 1)
  deriving DecidableEq

/-- Equivalence between `RawClockRegion k c` and its underlying product of finite function types. -/
def rawClockRegionEquiv {k : ℕ} (c : Fin k → ℕ) :
    RawClockRegion k c ≃ (((x : Fin k) → Fin (c x + 2)) × (Fin k → Fin (k + 1))) where
  toFun r := (r.intPart, r.fracRank)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `RawClockRegion k c`. -/
instance instFintypeRawClockRegion {k : ℕ} (c : Fin k → ℕ) : Fintype (RawClockRegion k c) :=
  Fintype.ofEquiv _ (rawClockRegionEquiv c).symm

/-- Validity predicate characterizing inhabited Alur–Dill clock regions:
    1. Any clock at or above `c x` has fractional rank `0`.
    2. Positive fractional ranks form a contiguous initial segment `{1, ..., m}`. -/
def ValidRegion {k : ℕ} {c : Fin k → ℕ} (r : RawClockRegion k c) : Bool :=
  decide (
    (∀ x : Fin k, c x ≤ (r.intPart x).val → (r.fracRank x).val = 0) ∧
    (∀ x : Fin k, ∀ j : Fin (k + 1),
      0 < j.val → j.val < (r.fracRank x).val → ∃ y : Fin k, r.fracRank y = j)
  )

/-- Concrete finite type of inhabited Alur–Dill clock regions for constant ceiling `c`. -/
abbrev ClockRegion {k : ℕ} (c : Fin k → ℕ) : Type :=
  { r : RawClockRegion k c // ValidRegion r = true }

/-- Capped integer-part coordinate of valuation `v` at clock `x`. -/
def intPartOf {k : ℕ} (c : Fin k → ℕ) (v : Val k) (x : Fin k) : Fin (c x + 2) :=
  if h : v x ≤ (c x : Time) then
    ⟨tfloor (v x), Nat.lt_of_le_of_lt (tfloor_le_of_le_nat h) (by omega)⟩
  else
    ⟨c x + 1, by omega⟩

/-- Canonical fractional-rank finset: minimal clock indices of distinct positive fractional parts
    strictly smaller than `tfrac (v x)` among active clocks. -/
def smallerFracReps {k : ℕ} (c : Fin k → ℕ) (v : Val k) (x : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun y : Fin k =>
    v y ≤ (c y : Time) ∧ 0 < tfrac (v y) ∧ tfrac (v y) < tfrac (v x) ∧
    ∀ z : Fin k, v z ≤ (c z : Time) → tfrac (v z) = tfrac (v y) → y ≤ z

/-- Natural-number fractional rank of clock `x` in valuation `v`: `0` if inactive or integer,
    else `1 + (smallerFracReps c v x).card`. -/
def fracRankNat {k : ℕ} (c : Fin k → ℕ) (v : Val k) (x : Fin k) : ℕ :=
  if v x ≤ (c x : Time) ∧ 0 < tfrac (v x) then
    1 + (smallerFracReps c v x).card
  else
    0

/-- `fracRankNat c v x` is always strictly less than `k + 1`. -/
theorem fracRankNat_lt_succ {k : ℕ} (c : Fin k → ℕ) (v : Val k) (x : Fin k) :
    fracRankNat c v x < k + 1 := by
  unfold fracRankNat
  split_ifs with h
  · have hsub : smallerFracReps c v x ⊆ Finset.univ.erase x := by
      intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hxy
      subst hxy
      simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact lt_irrefl _ hy.2.2.1
    have hcard : (smallerFracReps c v x).card ≤ (Finset.univ.erase x).card :=
      Finset.card_le_card hsub
    have herase : (Finset.univ.erase x).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt)
    omega
  · omega

/-- Fractional-rank coordinate of valuation `v` at clock `x` in `Fin (k + 1)`. -/
def fracRankOf {k : ℕ} (c : Fin k → ℕ) (v : Val k) (x : Fin k) : Fin (k + 1) :=
  ⟨fracRankNat c v x, fracRankNat_lt_succ c v x⟩

/-- Unvalidated region record extracted from valuation `v`. -/
def rawRegionOf {k : ℕ} (c : Fin k → ℕ) (v : Val k) : RawClockRegion k c where
  intPart := intPartOf c v
  fracRank := fracRankOf c v

/-- Helper: on any finite set `S` where `f : α → ℚ` is injective, the rank map
    `y ↦ (S.filter (fun u => f u < f y)).card` hits every `m < S.card`. -/
private theorem exists_filter_lt_card_eq {α : Type} [DecidableEq α] (f : α → ℚ) :
    ∀ (n : ℕ) (S : Finset α),
      S.card = n →
      (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) →
      ∀ m < n, ∃ y ∈ S, (S.filter fun u => f u < f y).card = m := by
  intro n
  induction n with
  | zero =>
    intro S _ _ m hm
    omega
  | succ n ih =>
    intro S hcard hinj m hm
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀S, hy₀min⟩ := Finset.exists_min_image S f hne
    cases m with
    | zero =>
      refine ⟨y₀, hy₀S, ?_⟩
      have hemp : (S.filter fun u => f u < f y₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu
        exact not_lt.mpr (hy₀min u hu)
      rw [hemp, Finset.card_empty]
    | succ m' =>
      let S' := S.erase y₀
      have hcard' : S'.card = n := by
        rw [Finset.card_erase_of_mem hy₀S, hcard]
        omega
      have hinj' : ∀ a ∈ S', ∀ b ∈ S', f a = f b → a = b := fun a ha b hb =>
        hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      obtain ⟨y, hyS', hycard⟩ := ih S' hcard' hinj' m' (Nat.lt_of_succ_lt_succ hm)
      have hyS : y ∈ S := Finset.mem_of_mem_erase hyS'
      have hyne : y ≠ y₀ := Finset.ne_of_mem_erase hyS'
      have hlt : f y₀ < f y :=
        lt_of_le_of_ne (hy₀min y hyS) (fun heq => hyne (hinj y hyS y₀ hy₀S heq.symm))
      refine ⟨y, hyS, ?_⟩
      have heq : (S.filter fun u => f u < f y) =
          insert y₀ (S'.filter fun u => f u < f y) := by
        ext u
        simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨huS, hfu⟩
          by_cases huy : u = y₀
          · exact Or.inl huy
          · exact Or.inr ⟨⟨huy, huS⟩, hfu⟩
        · rintro (rfl | ⟨⟨_, huS⟩, hfu⟩)
          · exact ⟨hy₀S, hlt⟩
          · exact ⟨huS, hfu⟩
      have hnotmem : y₀ ∉ S'.filter (fun u => f u < f y) := by
        simp [S']
      rw [heq, Finset.card_insert_of_notMem hnotmem, hycard]

/-- Helper: `smallerFracReps` of an element `y ∈ smallerFracReps c v x` is the `<`-filter of
    `smallerFracReps c v x`. -/
private theorem smallerFracReps_eq_filter_of_mem {k : ℕ} (c : Fin k → ℕ) (v : Val k)
    {x y : Fin k} (hy : y ∈ smallerFracReps c v x) :
    smallerFracReps c v y =
      (smallerFracReps c v x).filter (fun u => tfrac (v u) < tfrac (v y)) := by
  simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  ext u
  simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hu1, hu2, hu3, hu4⟩
    exact ⟨⟨hu1, hu2, lt_trans hu3 hy.2.2.1, hu4⟩, hu3⟩
  · rintro ⟨⟨hu1, hu2, _, hu4⟩, hu3⟩
    exact ⟨hu1, hu2, hu3, hu4⟩

/-- Every valuation `v : Val k` maps into a valid `ClockRegion c`. -/
theorem validRegion_rawRegionOf {k : ℕ} (c : Fin k → ℕ) (v : Val k) :
    ValidRegion (rawRegionOf c v) = true := by
  unfold ValidRegion
  rw [decide_eq_true_eq]
  constructor
  · intro x hx
    simp only [rawRegionOf, intPartOf, fracRankOf, fracRankNat] at hx ⊢
    by_cases hle : v x ≤ (c x : Time)
    · simp only [hle, ↓reduceDIte] at hx
      have hfl : tfloor (v x) = c x := le_antisymm (tfloor_le_of_le_nat hle) hx
      have hfz : tfrac (v x) = 0 := tfrac_eq_zero_of_le_and_floor_eq hle hfl
      simp [hle, hfz]
    · simp [hle]
  · intro x j hj0 hjlt
    simp only [rawRegionOf, fracRankOf, fracRankNat] at hjlt
    split_ifs at hjlt with hx
    · let S := smallerFracReps c v x
      have hinj : ∀ a ∈ S, ∀ b ∈ S, tfrac (v a) = tfrac (v b) → a = b := by
        intro a ha b hb heq
        simp only [S, smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact le_antisymm (ha.2.2.2 b hb.1 heq.symm) (hb.2.2.2 a ha.1 heq)
      have hm : j.val - 1 < S.card := by
        change j.val - 1 < (smallerFracReps c v x).card
        omega
      obtain ⟨y, hyS, hycard⟩ :=
        exists_filter_lt_card_eq (fun u : Fin k => tfrac (v u)) S.card S rfl hinj (j.val - 1) hm
      refine ⟨y, ?_⟩
      apply Fin.ext
      have hyprops := hyS
      simp only [S, smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and] at hyprops
      simp only [rawRegionOf, fracRankOf, fracRankNat, hyprops.1, hyprops.2.1, and_self,
        ↓reduceIte]
      rw [smallerFracReps_eq_filter_of_mem c v hyS, hycard]
      omega
    · omega

/-- Computable quotient map assigning every valuation `v : Val k` its concrete `ClockRegion c`. -/
def regionOf {k : ℕ} (c : Fin k → ℕ) (v : Val k) : ClockRegion c :=
  ⟨rawRegionOf c v, validRegion_rawRegionOf c v⟩

/-- Active-clock test on a `ClockRegion`: `(r.val.intPart x).val ≤ c x`. -/
theorem intPartOf_le_iff {k : ℕ} (c : Fin k → ℕ) (v : Val k) (x : Fin k) :
    (intPartOf c v x).val ≤ c x ↔ v x ≤ (c x : Time) := by
  unfold intPartOf
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => tfloor_le_of_le_nat h⟩
  · exact ⟨fun hle => False.elim (by simp at hle), fun hv => False.elim (h hv)⟩

/-- Equality of `intPartOf c v x` and `intPartOf c w x` is equivalent to Alur–Dill condition (1). -/
theorem intPartOf_eq_iff {k : ℕ} (c : Fin k → ℕ) (v w : Val k) (x : Fin k) :
    intPartOf c v x = intPartOf c w x ↔
      ((c x : Time) < v x ∧ (c x : Time) < w x) ∨
      (v x ≤ (c x : Time) ∧ w x ≤ (c x : Time) ∧ tfloor (v x) = tfloor (w x)) := by
  unfold intPartOf
  by_cases hv : v x ≤ (c x : Time) <;> by_cases hw : w x ≤ (c x : Time)
  · conv_lhs => simp only [hv, hw, ↓reduceDIte, Fin.mk.injEq]
    constructor
    · intro h; exact Or.inr ⟨hv, hw, h⟩
    · rintro (⟨hgt, _⟩ | ⟨_, _, hf⟩)
      · exact False.elim (not_lt_of_ge hv hgt)
      · exact hf
  · conv_lhs => simp only [hv, hw, ↓reduceDIte, Fin.mk.injEq]
    have hfl : tfloor (v x) ≤ c x := tfloor_le_of_le_nat hv
    constructor
    · intro heq; omega
    · rintro (⟨hgt, _⟩ | ⟨_, hw', _⟩)
      · exact False.elim (not_lt_of_ge hv hgt)
      · exact False.elim (hw hw')
  · conv_lhs => simp only [hv, hw, ↓reduceDIte, Fin.mk.injEq]
    have hfl : tfloor (w x) ≤ c x := tfloor_le_of_le_nat hw
    constructor
    · intro heq; omega
    · rintro (⟨_, hgt⟩ | ⟨hv', _, _⟩)
      · exact False.elim (not_lt_of_ge hw hgt)
      · exact False.elim (hv hv')
  · conv_lhs => simp only [hv, hw, ↓reduceDIte]
    exact ⟨fun _ => Or.inl ⟨lt_of_not_ge hv, lt_of_not_ge hw⟩, fun _ => trivial⟩

/-- For an active clock `x`, `fracRankNat c v x = 0 ↔ tfrac (v x) = 0`. -/
theorem fracRankNat_eq_zero_iff {k : ℕ} (c : Fin k → ℕ) (v : Val k) {x : Fin k}
    (hx : v x ≤ (c x : Time)) :
    fracRankNat c v x = 0 ↔ tfrac (v x) = 0 := by
  unfold fracRankNat
  by_cases hp : 0 < tfrac (v x)
  · simp only [hx, hp, and_self, ↓reduceIte]
    exact ⟨fun h => False.elim (by omega), fun hz => False.elim (ne_of_gt hp hz)⟩
  · simp only [hx, hp, and_false, ↓reduceIte, true_iff]
    exact le_antisymm (not_lt.mp hp) (tfrac_nonneg (v x))

/-- Strict monotonicity of `fracRankNat` in `tfrac` on active clocks. -/
theorem fracRankNat_lt_of_tfrac_lt {k : ℕ} (c : Fin k → ℕ) (v : Val k) {x y : Fin k}
    (hx : v x ≤ (c x : Time)) (hy : v y ≤ (c y : Time))
    (hlt : tfrac (v x) < tfrac (v y)) :
    fracRankNat c v x < fracRankNat c v y := by
  have hpy : 0 < tfrac (v y) := lt_of_le_of_lt (tfrac_nonneg (v x)) hlt
  by_cases hpx : 0 < tfrac (v x)
  · simp only [fracRankNat, hx, hy, hpx, hpy, and_self, ↓reduceIte]
    have hsub : smallerFracReps c v x ⊂ smallerFracReps c v y := by
      rw [Finset.ssubset_iff_of_subset]
      · let eqSet := Finset.univ.filter fun z : Fin k =>
          v z ≤ (c z : Time) ∧ tfrac (v z) = tfrac (v x)
        have hne : eqSet.Nonempty := ⟨x, by simp [eqSet, hx]⟩
        obtain ⟨z₀, hz₀, hz₀min⟩ := Finset.exists_min_image eqSet id hne
        simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz₀
        refine ⟨z₀, ?_, ?_⟩
        · simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hz₀.1, by rwa [hz₀.2], by rwa [hz₀.2], ?_⟩
          intro z hz heq
          have hzmem : z ∈ eqSet := by simp [eqSet, hz, heq, hz₀.2]
          exact hz₀min z hzmem
        · simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hmem
          rw [hz₀.2] at hmem
          exact lt_irrefl _ hmem.2.2.1
      · intro u hu
        simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨hu.1, hu.2.1, lt_trans hu.2.2.1 hlt, hu.2.2.2⟩
    have hcard := Finset.card_lt_card hsub
    omega
  · simp only [fracRankNat, hx, hy, hpx, hpy, and_false, and_self, ↓reduceIte]
    omega

/-- Equality of `tfrac` on active clocks implies equality of `fracRankNat`. -/
theorem fracRankNat_eq_of_tfrac_eq {k : ℕ} (c : Fin k → ℕ) (v : Val k) {x y : Fin k}
    (hx : v x ≤ (c x : Time)) (hy : v y ≤ (c y : Time))
    (heq : tfrac (v x) = tfrac (v y)) :
    fracRankNat c v x = fracRankNat c v y := by
  simp only [fracRankNat, smallerFracReps, hx, hy, heq]

/-- Order equivalence: on active clocks, `fracRankNat` preserves and reflects `≤` on `tfrac`. -/
theorem fracRankNat_le_iff_tfrac_le {k : ℕ} (c : Fin k → ℕ) (v : Val k) {x y : Fin k}
    (hx : v x ≤ (c x : Time)) (hy : v y ≤ (c y : Time)) :
    fracRankNat c v x ≤ fracRankNat c v y ↔ tfrac (v x) ≤ tfrac (v y) := by
  constructor
  · intro hle
    by_contra hnot
    have hgt : tfrac (v y) < tfrac (v x) := lt_of_not_ge hnot
    have hlt := fracRankNat_lt_of_tfrac_lt c v hy hx hgt
    omega
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Nat.le_of_lt (fracRankNat_lt_of_tfrac_lt c v hx hy hlt)
    · rw [fracRankNat_eq_of_tfrac_eq c v hx hy heq]

/-- **Exact Quotient Characterization:** two valuations map to the same concrete `ClockRegion c`
    iff they are Alur–Dill `c`-region-equivalent. -/
theorem regionOf_eq_iff_regionEquiv {k : ℕ} (c : Fin k → ℕ) (v w : Val k) :
    regionOf c v = regionOf c w ↔ RegionEquiv c v w := by
  constructor
  · intro heq
    have hraw : rawRegionOf c v = rawRegionOf c w := congr_arg Subtype.val heq
    have hint : ∀ x, intPartOf c v x = intPartOf c w x := fun x =>
      congr_fun (congr_arg RawClockRegion.intPart hraw) x
    have hfrac : ∀ x, fracRankNat c v x = fracRankNat c w x := fun x =>
      congr_arg Fin.val (congr_fun (congr_arg RawClockRegion.fracRank hraw) x)
    refine ⟨fun x => (intPartOf_eq_iff c v w x).mp (hint x), fun x hx => ?_, fun x y hx hy => ?_⟩
    · have hwx : w x ≤ (c x : Time) := by
        rcases (intPartOf_eq_iff c v w x).mp (hint x) with ⟨hgt, _⟩ | ⟨_, hwx, _⟩
        · exact False.elim (not_lt_of_ge hx hgt)
        · exact hwx
      rw [← fracRankNat_eq_zero_iff c v hx, ← fracRankNat_eq_zero_iff c w hwx, hfrac x]
    · have hwx : w x ≤ (c x : Time) := by
        rcases (intPartOf_eq_iff c v w x).mp (hint x) with ⟨hgt, _⟩ | ⟨_, hwx, _⟩
        · exact False.elim (not_lt_of_ge hx hgt)
        · exact hwx
      have hwy : w y ≤ (c y : Time) := by
        rcases (intPartOf_eq_iff c v w y).mp (hint y) with ⟨hgt, _⟩ | ⟨_, hwy, _⟩
        · exact False.elim (not_lt_of_ge hy hgt)
        · exact hwy
      rw [← fracRankNat_le_iff_tfrac_le c v hx hy, ← fracRankNat_le_iff_tfrac_le c w hwx hwy,
        hfrac x, hfrac y]
  · intro heq
    apply Subtype.ext
    change rawRegionOf c v = rawRegionOf c w
    have hint : intPartOf c v = intPartOf c w := by
      funext x
      exact (intPartOf_eq_iff c v w x).mpr (heq.1 x)
    have hfrac : fracRankOf c v = fracRankOf c w := by
      funext x
      apply Fin.ext
      change fracRankNat c v x = fracRankNat c w x
      unfold fracRankNat
      have hcond : (v x ≤ (c x : Time) ∧ 0 < tfrac (v x)) ↔
          (w x ≤ (c x : Time) ∧ 0 < tfrac (w x)) := by
        constructor
        · rintro ⟨hvx, hpx⟩
          exact ⟨(heq.le_iff x).mp hvx, (heq.tfrac_pos_iff hvx).mp hpx⟩
        · rintro ⟨hwx, hpw⟩
          have hvx := (heq.le_iff x).mpr hwx
          exact ⟨hvx, (heq.tfrac_pos_iff hvx).mpr hpw⟩
      by_cases hcx : v x ≤ (c x : Time) ∧ 0 < tfrac (v x)
      · have hcw := hcond.mp hcx
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcx), ite_eq_left_of_eq_true _ _ (eq_true hcw)]
        congr 1
        congr 1
        ext y
        simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hvy, hpy, hlt, hmin⟩
          refine ⟨(heq.le_iff y).mp hvy, (heq.tfrac_pos_iff hvy).mp hpy,
            (heq.tfrac_lt_iff hvy hcx.1).mp hlt, ?_⟩
          intro z hwz hfz
          have hvz := (heq.le_iff z).mpr hwz
          exact hmin z hvz ((heq.tfrac_eq_iff hvz hvy).mpr hfz)
        · rintro ⟨hwy, hpy, hlt, hmin⟩
          have hvy := (heq.le_iff y).mpr hwy
          refine ⟨hvy, (heq.tfrac_pos_iff hvy).mpr hpy,
            (heq.tfrac_lt_iff hvy hcx.1).mpr hlt, ?_⟩
          intro z hvz hfz
          exact hmin z ((heq.le_iff z).mp hvz) ((heq.tfrac_eq_iff hvz hvy).mp hfz)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcx),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mpr hcx))]
    unfold rawRegionOf
    exact congrArg₂ RawClockRegion.mk hint hfrac

/-! ## Canonical Representative Valuation `repVal` (Zero Ghost Regions) -/

/-- Canonical rational representative valuation `repVal r : Val k` inside clock region `r`. -/
def repVal {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) : Val k :=
  fun x =>
    if (r.val.intPart x).val = c x + 1 then
      (c x : Time) + 1
    else
      ((r.val.intPart x).val : Time) +
        ((r.val.fracRank x).val : Time) / ((k + 1 : ℕ) : Time)

/-- Helper: validity bounds extracted from `r : ClockRegion c`. -/
private theorem clockRegion_valid_props {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) :
    (∀ x : Fin k, c x ≤ (r.val.intPart x).val → (r.val.fracRank x).val = 0) ∧
    (∀ x : Fin k, ∀ j : Fin (k + 1),
      0 < j.val → j.val < (r.val.fracRank x).val → ∃ y : Fin k, r.val.fracRank y = j) := by
  have hv := r.property
  unfold ValidRegion at hv
  exact decide_eq_true_eq.mp hv

/-- Active-clock characterization for `repVal r`. -/
theorem repVal_le_iff {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) (x : Fin k) :
    repVal r x ≤ (c x : Time) ↔ (r.val.intPart x).val ≤ c x := by
  have hvalid := (clockRegion_valid_props r).1
  have hlt : (r.val.intPart x).val < c x + 2 := (r.val.intPart x).isLt
  unfold repVal
  by_cases htop : (r.val.intPart x).val = c x + 1
  · simp only [htop, ↓reduceIte]
    constructor
    · intro h
      have hq : (c x : ℚ) + 1 ≤ (c x : ℚ) := by exact_mod_cast h
      linarith
    · intro h; omega
  · simp only [htop, ↓reduceIte]
    have hle : (r.val.intPart x).val ≤ c x := by omega
    refine ⟨fun _ => hle, fun _ => ?_⟩
    by_cases heq : (r.val.intPart x).val = c x
    · have hfz : (r.val.fracRank x).val = 0 := hvalid x (by omega)
      rw [heq, hfz]
      simp
    · have hltc : (r.val.intPart x).val < c x := by omega
      have hrf : (r.val.fracRank x).val < k + 1 := (r.val.fracRank x).isLt
      have hpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
      have hdiv : ((r.val.fracRank x).val : ℚ) / ((k + 1 : ℕ) : ℚ) < 1 := by
        rw [div_lt_one hpos]
        exact_mod_cast hrf
      have hq : ((r.val.intPart x).val : ℚ) +
          ((r.val.fracRank x).val : ℚ) / ((k + 1 : ℕ) : ℚ) ≤ (c x : ℚ) := by
        have hstep : ((r.val.intPart x).val : ℚ) + 1 ≤ (c x : ℚ) := by exact_mod_cast hltc
        linarith
      exact_mod_cast hq

/-- Floor of `repVal r x` for an active clock `x` equals `(r.val.intPart x).val`. -/
theorem tfloor_repVal {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) {x : Fin k}
    (hx : (r.val.intPart x).val ≤ c x) :
    tfloor (repVal r x) = (r.val.intPart x).val := by
  have htop : (r.val.intPart x).val ≠ c x + 1 := by omega
  have hrf : (r.val.fracRank x).val < k + 1 := (r.val.fracRank x).isLt
  have hpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hdiv0 : (0 : ℚ) ≤ ((r.val.fracRank x).val : ℚ) / ((k + 1 : ℕ) : ℚ) := by positivity
  have hdiv1 : ((r.val.fracRank x).val : ℚ) / ((k + 1 : ℕ) : ℚ) < 1 := by
    rw [div_lt_one hpos]
    exact_mod_cast hrf
  apply tfloor_eq_of_bounds
  · simp only [repVal, htop, ↓reduceIte]
    push_cast at hdiv0 ⊢
    linarith
  · simp only [repVal, htop, ↓reduceIte]
    push_cast at hdiv1 ⊢
    linarith

/-- Fractional part of `repVal r x` for an active clock `x` equals `(r.val.fracRank x).val / (k + 1)`. -/
theorem tfrac_repVal {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) {x : Fin k}
    (hx : (r.val.intPart x).val ≤ c x) :
    tfrac (repVal r x) = ((r.val.fracRank x).val : ℚ) / ((k + 1 : ℕ) : ℚ) := by
  have htop : (r.val.intPart x).val ≠ c x + 1 := by omega
  unfold tfrac
  rw [tfloor_repVal r hx]
  simp only [repVal, htop, ↓reduceIte]
  push_cast
  ring

/-- **Zero Ghost Regions:** `regionOf c (repVal r) = r` for every `r : ClockRegion c`. -/
theorem regionOf_repVal {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) :
    regionOf c (repVal r) = r := by
  have hvalid := clockRegion_valid_props r
  apply Subtype.ext
  cases hr : r.val with
  | mk ip fr =>
    simp only [regionOf, rawRegionOf]
    have hip : intPartOf c (repVal r) = ip := by
      funext x
      apply Fin.ext
      unfold intPartOf
      by_cases hle : repVal r x ≤ (c x : Time)
      · simp only [hle, ↓reduceDIte]
        have hx : (r.val.intPart x).val ≤ c x := (repVal_le_iff r x).mp hle
        rw [tfloor_repVal r hx, hr]
      · simp only [hle, ↓reduceDIte]
        have hgt : ¬ (r.val.intPart x).val ≤ c x := mt (repVal_le_iff r x).mpr hle
        have hlt : (r.val.intPart x).val < c x + 2 := (r.val.intPart x).isLt
        rw [hr] at hgt hlt
        dsimp only at hgt hlt
        change c x + 1 = (ip x).val
        omega
    have hfr : fracRankOf c (repVal r) = fr := by
      funext x
      apply Fin.ext
      change fracRankNat c (repVal r) x = (fr x).val
      have hposk : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
      by_cases htop : (r.val.intPart x).val ≤ c x
      · have hlex : repVal r x ≤ (c x : Time) := (repVal_le_iff r x).mpr htop
        have htfx : tfrac (repVal r x) = ((fr x).val : ℚ) / ((k + 1 : ℕ) : ℚ) := by
          simpa [hr] using tfrac_repVal r htop
        by_cases hfz : (fr x).val = 0
        · rw [hfz, fracRankNat_eq_zero_iff c (repVal r) hlex, htfx, hfz]
          simp
        · have hfxpos : 0 < (fr x).val := Nat.pos_of_ne_zero hfz
          have htfpos : 0 < tfrac (repVal r x) := by
            rw [htfx]
            exact div_pos (by exact_mod_cast hfxpos) hposk
          simp only [fracRankNat, hlex, htfpos, and_self, ↓reduceIte]
          -- Biject `smallerFracReps c (repVal r) x` onto `Ico 1 (fr x).val` via `y ↦ (fr y).val`.
          have hcard : (smallerFracReps c (repVal r) x).card = (fr x).val - 1 := by
            have hbi : (smallerFracReps c (repVal r) x).card =
                (Finset.Ico 1 (fr x).val).card := by
              refine Finset.card_bij (fun y _ => (fr y).val) ?_ ?_ ?_
              · intro y hy
                simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and] at hy
                have hytop : (r.val.intPart y).val ≤ c y := (repVal_le_iff r y).mp hy.1
                have htfy : tfrac (repVal r y) = ((fr y).val : ℚ) / ((k + 1 : ℕ) : ℚ) := by
                  simpa [hr] using tfrac_repVal r hytop
                rw [htfy] at hy
                rw [htfx] at hy
                have hltq : ((fr y).val : ℚ) < ((fr x).val : ℚ) :=
                  (div_lt_div_iff_of_pos_right hposk).mp hy.2.2.1
                have hposq : (0 : ℚ) < ((fr y).val : ℚ) := by
                  have := hy.2.1
                  rw [div_pos_iff_of_pos_right hposk] at this
                  exact this
                have hltN : (fr y).val < (fr x).val := by exact_mod_cast hltq
                have hposN : 0 < (fr y).val := by exact_mod_cast hposq
                rw [Finset.mem_Ico]
                omega
              · intro y₁ hy₁ y₂ hy₂ heq
                simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
                have hy₁top := (repVal_le_iff r y₁).mp hy₁.1
                have hy₂top := (repVal_le_iff r y₂).mp hy₂.1
                have htf1 : tfrac (repVal r y₁) = ((fr y₁).val : ℚ) / ((k + 1 : ℕ) : ℚ) := by
                  simpa [hr] using tfrac_repVal r hy₁top
                have htf2 : tfrac (repVal r y₂) = ((fr y₂).val : ℚ) / ((k + 1 : ℕ) : ℚ) := by
                  simpa [hr] using tfrac_repVal r hy₂top
                have htfeq : tfrac (repVal r y₁) = tfrac (repVal r y₂) := by
                  rw [htf1, htf2, heq]
                exact le_antisymm (hy₁.2.2.2 y₂ hy₂.1 htfeq.symm) (hy₂.2.2.2 y₁ hy₁.1 htfeq)
              · intro j hj
                rw [Finset.mem_Ico] at hj
                have hjlt : j < k + 1 := lt_trans hj.2 (fr x).isLt
                have hjfin : (⟨j, hjlt⟩ : Fin (k + 1)).val < (r.val.fracRank x).val := by
                  simpa [hr] using hj.2
                obtain ⟨y₁, hy₁eq⟩ := hvalid.2 x ⟨j, hjlt⟩ (show 0 < j by omega) hjfin
                let eqSet := Finset.univ.filter fun y : Fin k => r.val.fracRank y = ⟨j, hjlt⟩
                have hne : eqSet.Nonempty := ⟨y₁, by simp [eqSet, hy₁eq]⟩
                obtain ⟨y₀, hy₀, hy₀min⟩ := Finset.exists_min_image eqSet id hne
                simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy₀
                have hy₀val : (fr y₀).val = j := by
                  have := congr_arg Fin.val hy₀
                  simpa [hr] using this
                have hy₀act : (r.val.intPart y₀).val ≤ c y₀ := by
                  by_contra hnot
                  have hfz0 : (fr y₀).val = 0 := by
                    simpa [hr] using hvalid.1 y₀ (by omega)
                  omega
                have hy₀le : repVal r y₀ ≤ (c y₀ : Time) := (repVal_le_iff r y₀).mpr hy₀act
                have htfy₀ : tfrac (repVal r y₀) = (j : ℚ) / ((k + 1 : ℕ) : ℚ) := by
                  have := tfrac_repVal r hy₀act
                  simpa [hr, hy₀val] using this
                refine ⟨y₀, ?_, hy₀val⟩
                simp only [smallerFracReps, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hy₀le, ?_, ?_, ?_⟩
                · rw [htfy₀]
                  exact div_pos (by exact_mod_cast (show 0 < j by omega)) hposk
                · rw [htfy₀, htfx]
                  exact (div_lt_div_iff_of_pos_right hposk).mpr (by exact_mod_cast hj.2)
                · intro z hz hfz
                  have hzact := (repVal_le_iff r z).mp hz
                  have htfz : tfrac (repVal r z) = ((fr z).val : ℚ) / ((k + 1 : ℕ) : ℚ) := by
                    simpa [hr] using tfrac_repVal r hzact
                  rw [htfz, htfy₀] at hfz
                  have hqeq : ((fr z).val : ℚ) = (j : ℚ) :=
                    (div_left_inj' (ne_of_gt hposk)).mp hfz
                  have hneq : (fr z).val = j := by exact_mod_cast hqeq
                  have hzmem : z ∈ eqSet := by
                    simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and]
                    apply Fin.ext
                    simpa [hr] using hneq
                  exact hy₀min z hzmem
            rw [hbi, Nat.card_Ico]
          omega
      · have hnotle : ¬ repVal r x ≤ (c x : Time) := mt (repVal_le_iff r x).mp htop
        have hfz : (fr x).val = 0 := by
          have := hvalid.1 x (by omega)
          simpa [hr] using this
        simp [fracRankNat, hnotle, hfz]
    congr 1

/-- Every valuation `v` is region-equivalent to the canonical representative `repVal (regionOf c v)`. -/
theorem repVal_regionEquiv {k : ℕ} (c : Fin k → ℕ) (v : Val k) :
    RegionEquiv c (repVal (regionOf c v)) v :=
  (regionOf_eq_iff_regionEquiv c _ v).mp (regionOf_repVal (regionOf c v))

/-! ## Quantitative Alur–Dill Region-Count Bound (`ad94_region_card_le`) -/

/-- Prefix sum of `true` bits in `b : Fin k → Bool` up to index `i : Fin k`. -/
def bitPrefixCount {k : ℕ} (b : Fin k → Bool) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin k => j ≤ i ∧ b j = true).card

/-- `bitPrefixCount b i` is strictly less than `k + 1`. -/
theorem bitPrefixCount_lt_succ {k : ℕ} (b : Fin k → Bool) (i : Fin k) :
    bitPrefixCount b i < k + 1 := by
  have hle : bitPrefixCount b i ≤ k := by
    calc bitPrefixCount b i
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = k := by simp
  omega

/-- Reconstructs a `fracRank : Fin k → Fin (k + 1)` function from a sorting permutation `π` and
    step-increment bitvector `b`. -/
def decodeFracRank {k : ℕ} (π : Equiv.Perm (Fin k)) (b : Fin k → Bool) : Fin k → Fin (k + 1) :=
  fun x => ⟨bitPrefixCount b (π.symm x), bitPrefixCount_lt_succ b (π.symm x)⟩

/-- Helper: `bitPrefixCount b (i + 1)` increments by `1` iff `b (i + 1) = true`. -/
private theorem bitPrefixCount_succ {k : ℕ} (b : Fin k → Bool) (i : ℕ) (hi : i + 1 < k) :
    bitPrefixCount b ⟨i + 1, hi⟩ =
      bitPrefixCount b ⟨i, by omega⟩ + if b ⟨i + 1, hi⟩ = true then 1 else 0 := by
  let s₁ := Finset.univ.filter fun j : Fin k => j ≤ ⟨i, by omega⟩ ∧ b j = true
  let s₂ := Finset.univ.filter fun j : Fin k => j ≤ ⟨i + 1, hi⟩ ∧ b j = true
  change s₂.card = s₁.card + if b ⟨i + 1, hi⟩ = true then 1 else 0
  by_cases hb : b ⟨i + 1, hi⟩ = true
  · simp only [hb, ↓reduceIte]
    have heq : s₂ = insert ⟨i + 1, hi⟩ s₁ := by
      ext j
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      constructor
      · rintro ⟨hle, hbj⟩
        by_cases hj : j.val = i + 1
        · exact Or.inl hj
        · exact Or.inr ⟨by omega, hbj⟩
      · rintro (hj | ⟨hle, hbj⟩)
        · refine ⟨by omega, ?_⟩
          have hfin : j = ⟨i + 1, hi⟩ := Fin.ext hj
          rwa [hfin]
        · exact ⟨by omega, hbj⟩
    have hnot : (⟨i + 1, hi⟩ : Fin k) ∉ s₁ := by
      simp [s₁, Fin.le_iff_val_le_val]
    rw [heq, Finset.card_insert_of_notMem hnot]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    have heq : s₂ = s₁ := by
      ext j
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      constructor
      · rintro ⟨hle, hbj⟩
        have hne : j.val ≠ i + 1 := by
          intro he
          have hfin : j = ⟨i + 1, hi⟩ := Fin.ext he
          rw [hfin] at hbj
          exact hb hbj
        exact ⟨by omega, hbj⟩
      · rintro ⟨hle, hbj⟩
        exact ⟨by omega, hbj⟩
    rw [heq, add_zero]

/-- Helper: `bitPrefixCount b 0` is `1` if `b 0 = true` else `0`. -/
private theorem bitPrefixCount_zero {k : ℕ} (b : Fin k → Bool) (hk : 0 < k) :
    bitPrefixCount b ⟨0, hk⟩ = if b ⟨0, hk⟩ = true then 1 else 0 := by
  unfold bitPrefixCount
  by_cases hb : b ⟨0, hk⟩ = true
  · simp only [hb, ↓reduceIte]
    have heq : (Finset.univ.filter fun j : Fin k => j ≤ ⟨0, hk⟩ ∧ b j = true) = {⟨0, hk⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      constructor
      · rintro ⟨hle, _⟩; omega
      · intro hj
        have hfin : j = ⟨0, hk⟩ := Fin.ext hj
        rw [hfin]
        exact ⟨le_rfl, hb⟩
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    have heq : (Finset.univ.filter fun j : Fin k => j ≤ ⟨0, hk⟩ ∧ b j = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _
      rintro ⟨hle, hbj⟩
      have hj0 : j = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
      rw [hj0] at hbj
      exact hb hbj
    rw [heq, Finset.card_empty]

/-- Every valid `ClockRegion c` is hit by `decodeFracRank` from its `Tuple.sort` permutation and
    adjacent-increment bitvector. -/
theorem exists_perm_bits_of_clockRegion {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) :
    ∃ (π : Equiv.Perm (Fin k)) (b : Fin k → Bool),
      decodeFracRank π b = r.val.fracRank := by
  have hvalid := (clockRegion_valid_props r).2
  let f : Fin k → Fin (k + 1) := r.val.fracRank
  let π : Equiv.Perm (Fin k) := Tuple.sort f
  have hmono : Monotone (f ∘ π) := Tuple.monotone_sort f
  let b : Fin k → Bool := fun i =>
    if h0 : i.val = 0 then
      decide (0 < (f (π i)).val)
    else
      decide ((f (π ⟨i.val - 1, by omega⟩)).val < (f (π i)).val)
  -- Key step: `f (π 0) ≤ 1` and `f (π (i + 1)) ≤ f (π i) + 1` by contiguity!
  have hstep_val : ∀ (m : ℕ) (hm : m < k),
      bitPrefixCount b ⟨m, hm⟩ = (f (π ⟨m, hm⟩)).val := by
    intro m
    induction m with
    | zero =>
      intro h0
      rw [bitPrefixCount_zero b h0]
      have hle1 : (f (π ⟨0, h0⟩)).val ≤ 1 := by
        by_contra hgt
        have h1lt : (1 : ℕ) < (f (π ⟨0, h0⟩)).val := by omega
        obtain ⟨y, hy⟩ := hvalid (π ⟨0, h0⟩) ⟨1, by omega⟩ (show 0 < 1 by omega) h1lt
        have hle0 : (f (π ⟨0, h0⟩)).val ≤ (f (π (π.symm y))).val :=
          hmono (show (⟨0, h0⟩ : Fin k) ≤ π.symm y from Nat.zero_le _)
        simp only [Equiv.apply_symm_apply] at hle0
        have hyval : (f y).val = 1 := congr_arg Fin.val hy
        omega
      by_cases hpos : 0 < (f (π ⟨0, h0⟩)).val
      · have hb0 : b ⟨0, h0⟩ = true := by
          change (if h0' : (0 : ℕ) = 0 then decide (0 < (f (π ⟨0, h0⟩)).val) else _) = true
          simp [hpos]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb0)]
        omega
      · have hb0 : b ⟨0, h0⟩ ≠ true := by
          change (if h0' : (0 : ℕ) = 0 then decide (0 < (f (π ⟨0, h0⟩)).val) else _) ≠ true
          simp [hpos]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hb0)]
        omega
    | succ m ih =>
      intro hm1
      have hm : m < k := by omega
      rw [bitPrefixCount_succ b m hm1, ih hm]
      have hle_prev : (f (π ⟨m, hm⟩)).val ≤ (f (π ⟨m + 1, hm1⟩)).val :=
        hmono (show (⟨m, hm⟩ : Fin k) ≤ ⟨m + 1, hm1⟩ from Nat.le_succ m)
      have hle_succ : (f (π ⟨m + 1, hm1⟩)).val ≤ (f (π ⟨m, hm⟩)).val + 1 := by
        by_contra hgt
        have hjlt : (f (π ⟨m, hm⟩)).val + 1 < (f (π ⟨m + 1, hm1⟩)).val := by omega
        have hjbound : (f (π ⟨m, hm⟩)).val + 1 < k + 1 :=
          lt_trans hjlt (f (π ⟨m + 1, hm1⟩)).isLt
        obtain ⟨y, hy⟩ := hvalid (π ⟨m + 1, hm1⟩) ⟨(f (π ⟨m, hm⟩)).val + 1, hjbound⟩
          (Nat.succ_pos _) hjlt
        have hyval : (f y).val = (f (π ⟨m, hm⟩)).val + 1 := congr_arg Fin.val hy
        let idx := π.symm y
        have hidx_le_or_gt : idx.val ≤ m ∨ m + 1 ≤ idx.val := by omega
        rcases hidx_le_or_gt with hle_m | hge_m1
        · have h1 : (f (π idx)).val ≤ (f (π ⟨m, hm⟩)).val := hmono hle_m
          simp only [idx, Equiv.apply_symm_apply] at h1
          omega
        · have h1 : (f (π ⟨m + 1, hm1⟩)).val ≤ (f (π idx)).val := hmono hge_m1
          simp only [idx, Equiv.apply_symm_apply] at h1
          omega
      by_cases hlt : (f (π ⟨m, hm⟩)).val < (f (π ⟨m + 1, hm1⟩)).val
      · have hbm : b ⟨m + 1, hm1⟩ = true := by
          dsimp only [b]
          simp [hlt]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hbm)]
        omega
      · have hbm : b ⟨m + 1, hm1⟩ ≠ true := by
          dsimp only [b]
          simp [hlt]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hbm)]
        omega
  refine ⟨π, b, ?_⟩
  funext x
  apply Fin.ext
  change bitPrefixCount b (π.symm x) = (f x).val
  have h := hstep_val (π.symm x).val (π.symm x).isLt
  simpa using h

/-- **Alur–Dill Quantitative Region-Count Bound:**
    `Fintype.card (ClockRegion c) ≤ k! · 2^k · ∏ x, (c x + 2)`. -/
theorem ad94_region_card_le {k : ℕ} (c : Fin k → ℕ) :
    Fintype.card (ClockRegion c) ≤
      Nat.factorial k * 2 ^ k * ∏ x : Fin k, (c x + 2) := by
  let Dom := ((x : Fin k) → Fin (c x + 2)) × Equiv.Perm (Fin k) × (Fin k → Bool)
  let enc : ClockRegion c → Dom := fun r =>
    (r.val.intPart, (exists_perm_bits_of_clockRegion r).choose,
      (exists_perm_bits_of_clockRegion r).choose_spec.choose)
  have hinj : Function.Injective enc := by
    intro r₁ r₂ heq
    have hip : r₁.val.intPart = r₂.val.intPart := congr_arg Prod.fst heq
    have hπ : (exists_perm_bits_of_clockRegion r₁).choose =
        (exists_perm_bits_of_clockRegion r₂).choose :=
      congr_arg (fun p => p.2.1) heq
    have hb : (exists_perm_bits_of_clockRegion r₁).choose_spec.choose =
        (exists_perm_bits_of_clockRegion r₂).choose_spec.choose :=
      congr_arg (fun p => p.2.2) heq
    have hfr1 := (exists_perm_bits_of_clockRegion r₁).choose_spec.choose_spec
    have hfr2 := (exists_perm_bits_of_clockRegion r₂).choose_spec.choose_spec
    have hfr : r₁.val.fracRank = r₂.val.fracRank := by
      rw [← hfr1, ← hfr2]
      exact congrArg₂ decodeFracRank hπ hb
    apply Subtype.ext
    cases hr1 : r₁.val
    cases hr2 : r₂.val
    rw [hr1, hr2] at hip hfr
    exact congrArg₂ RawClockRegion.mk hip hfr
  have hle := Fintype.card_le_of_injective enc hinj
  have hdom : Fintype.card Dom =
      (∏ x : Fin k, (c x + 2)) * (Nat.factorial k * 2 ^ k) := by
    simp [Dom, Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
  rw [hdom, mul_comm] at hle
  exact hle

/-- **Alur–Dill (1994 §4.1) Textbook Region-Count Bound:**
    `Fintype.card (ClockRegion c) ≤ k! · 2^k · ∏ x, (2 * c x + 2)`. -/
theorem ad94_region_card_le_alur_dill {k : ℕ} (c : Fin k → ℕ) :
    Fintype.card (ClockRegion c) ≤
      Nat.factorial k * 2 ^ k * ∏ x : Fin k, (2 * c x + 2) := by
  refine le_trans (ad94_region_card_le c) ?_
  apply Nat.mul_le_mul_left
  exact Finset.prod_le_prod fun x _ => by omega

/-! ## Flagship Theorem 1: Time-Abstract Bisimulation (Alur–Dill Lemma 4.3) -/

/-- Helper: atomic natural-number comparisons are invariant under `RegionEquiv c` when `n ≤ c x`. -/
private theorem regionEquiv_atom_lt {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) {x : Fin k} {n : ℕ} (hn : n ≤ c x) :
    v x < (n : Time) ↔ w x < (n : Time) := by
  rcases h.1 x with ⟨hv, hw⟩ | ⟨_, _, hf⟩
  · have hnc : (n : Time) ≤ (c x : Time) := by exact_mod_cast hn
    exact ⟨fun hlt => False.elim (not_lt_of_ge hnc (lt_trans hv hlt)),
           fun hlt => False.elim (not_lt_of_ge hnc (lt_trans hw hlt))⟩
  · rw [lt_natCast_iff_tfloor_lt, lt_natCast_iff_tfloor_lt, hf]

/-- Helper: atomic `≤` comparisons are invariant under `RegionEquiv c` when `n ≤ c x`. -/
private theorem regionEquiv_atom_le {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) {x : Fin k} {n : ℕ} (hn : n ≤ c x) :
    v x ≤ (n : Time) ↔ w x ≤ (n : Time) := by
  rcases h.1 x with ⟨hv, hw⟩ | ⟨hv, _, hf⟩
  · have hnc : (n : Time) ≤ (c x : Time) := by exact_mod_cast hn
    exact ⟨fun hle => False.elim (not_lt_of_ge (le_trans hle hnc) hv),
           fun hle => False.elim (not_lt_of_ge (le_trans hle hnc) hw)⟩
  · rw [le_natCast_iff_tfloor_tfrac, le_natCast_iff_tfloor_tfrac, hf, h.2.1 x hv]

/-- Helper: atomic `=` comparisons are invariant under `RegionEquiv c` when `n ≤ c x`. -/
private theorem regionEquiv_atom_eq {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) {x : Fin k} {n : ℕ} (hn : n ≤ c x) :
    v x = (n : Time) ↔ w x = (n : Time) := by
  rcases h.1 x with ⟨hv, hw⟩ | ⟨hv, _, hf⟩
  · have hnc : (n : Time) ≤ (c x : Time) := by exact_mod_cast hn
    exact ⟨fun heq => False.elim (not_lt_of_ge (heq ▸ hnc) hv),
           fun heq => False.elim (not_lt_of_ge (heq ▸ hnc) hw)⟩
  · rw [eq_natCast_iff_tfloor_tfrac, eq_natCast_iff_tfloor_tfrac, hf, h.2.1 x hv]

/-- **Flagship Theorem 1a (Guard Invariance — Alur–Dill Lemma 4.3):**
    Region-equivalent valuations satisfy the exact same clock guards bounded by `c`. -/
theorem ad94_region_guard_iff {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) {g : ClockConstr k} (hb : ConstrBoundedBy c g) :
    satConstr v g ↔ satConstr w g := by
  induction g with
  | tt => exact Iff.rfl
  | lt x n => exact regionEquiv_atom_lt h hb
  | le x n => exact regionEquiv_atom_le h hb
  | eq x n => exact regionEquiv_atom_eq h hb
  | ge x n =>
    simp only [satConstr, ← not_lt]
    exact not_congr (regionEquiv_atom_lt h hb)
  | gt x n =>
    simp only [satConstr, ← not_le]
    exact not_congr (regionEquiv_atom_le h hb)
  | and g₁ g₂ ih₁ ih₂ =>
    exact and_congr (ih₁ hb.1) (ih₂ hb.2)

/-- **Flagship Theorem 1b (Reset Congruence — Alur–Dill Lemma 4.3):**
    Clock-region equivalence is a congruence under arbitrary clock resets `R`. -/
theorem ad94_region_reset_congr {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) (R : Finset (Fin k)) :
    RegionEquiv c (resetVal v R) (resetVal w R) := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
  · by_cases hxR : x ∈ R
    · rw [resetVal_mem v hxR, resetVal_mem w hxR]
      exact Or.inr ⟨zero_le, zero_le, rfl⟩
    · rw [resetVal_not_mem v hxR, resetVal_not_mem w hxR]
      exact h.1 x
  · by_cases hxR : x ∈ R
    · rw [resetVal_mem v hxR, resetVal_mem w hxR]
    · rw [resetVal_not_mem v hxR] at hx
      rw [resetVal_not_mem v hxR, resetVal_not_mem w hxR]
      exact h.2.1 x hx
  · by_cases hxR : x ∈ R <;> by_cases hyR : y ∈ R
    · rw [resetVal_mem v hxR, resetVal_mem w hxR, resetVal_mem v hyR, resetVal_mem w hyR]
    · rw [resetVal_mem v hxR, resetVal_mem w hxR, resetVal_not_mem v hyR, resetVal_not_mem w hyR]
      simp [tfrac_nonneg]
    · rw [resetVal_not_mem v hxR] at hx
      rw [resetVal_not_mem v hxR, resetVal_not_mem w hxR]
      rw [resetVal_mem v hyR, resetVal_mem w hyR]
      simp only [tfrac_zero]
      have hnv := tfrac_nonneg (v x)
      have hnw := tfrac_nonneg (w x)
      have h0 := h.2.1 x hx
      constructor <;> intro hle
      · exact le_of_eq (h0.mp (le_antisymm hle hnv))
      · exact le_of_eq (h0.mpr (le_antisymm hle hnw))
    · rw [resetVal_not_mem v hxR] at hx
      rw [resetVal_not_mem v hyR] at hy
      rw [resetVal_not_mem v hxR, resetVal_not_mem w hxR,
        resetVal_not_mem v hyR, resetVal_not_mem w hyR]
      exact h.2.2 x y hx hy

/-- Integer delays preserve `RegionEquiv c` exactly. -/
theorem ad94_region_delay_nat {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) (n : ℕ) :
    RegionEquiv c (delayVal v (n : Time)) (delayVal w (n : Time)) := by
  have hle_step : ∀ x : Fin k,
      delayVal v (n : Time) x ≤ (c x : Time) ↔ delayVal w (n : Time) x ≤ (c x : Time) := by
    intro x
    simp only [delayVal]
    by_cases hcn : n ≤ c x
    · have hiff1 : v x + (n : Time) ≤ (c x : Time) ↔ v x ≤ ((c x - n : ℕ) : Time) := by
        rw [← NNRat.coe_le_coe, ← NNRat.coe_le_coe, NNRat.coe_add,
          NNRat.coe_natCast, NNRat.coe_natCast, NNRat.coe_natCast, Nat.cast_sub hcn]
        constructor <;> intro hle <;> linarith
      have hiff2 : w x + (n : Time) ≤ (c x : Time) ↔ w x ≤ ((c x - n : ℕ) : Time) := by
        rw [← NNRat.coe_le_coe, ← NNRat.coe_le_coe, NNRat.coe_add,
          NNRat.coe_natCast, NNRat.coe_natCast, NNRat.coe_natCast, Nat.cast_sub hcn]
        constructor <;> intro hle <;> linarith
      rw [hiff1, hiff2]
      exact regionEquiv_atom_le h (Nat.sub_le (c x) n)
    · have hgt1 : (c x : Time) < v x + (n : Time) := by
        rw [← NNRat.coe_lt_coe]
        push_cast
        have hlt : (c x : ℚ) < (n : ℚ) := by exact_mod_cast (show c x < n by omega)
        have hv0 : (0 : ℚ) ≤ (v x : ℚ) := NNRat.coe_nonneg _
        linarith
      have hgt2 : (c x : Time) < w x + (n : Time) := by
        rw [← NNRat.coe_lt_coe]
        push_cast
        have hlt : (c x : ℚ) < (n : ℚ) := by exact_mod_cast (show c x < n by omega)
        have hw0 : (0 : ℚ) ≤ (w x : ℚ) := NNRat.coe_nonneg _
        linarith
      exact ⟨fun hle => False.elim (not_lt_of_ge hle hgt1),
             fun hle => False.elim (not_lt_of_ge hle hgt2)⟩
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
  · by_cases hx : delayVal v (n : Time) x ≤ (c x : Time)
    · have hwx := (hle_step x).mp hx
      have hvx : v x ≤ (c x : Time) := le_trans le_self_add hx
      refine Or.inr ⟨hx, hwx, ?_⟩
      simp only [delayVal, tfloor_add_nat]
      rw [h.tfloor_eq hvx]
    · have hwx : ¬ delayVal w (n : Time) x ≤ (c x : Time) := mt (hle_step x).mpr hx
      exact Or.inl ⟨lt_of_not_ge hx, lt_of_not_ge hwx⟩
  · have hvx : v x ≤ (c x : Time) := le_trans le_self_add hx
    simp only [delayVal, tfrac_add_nat]
    exact h.2.1 x hvx
  · have hvx : v x ≤ (c x : Time) := le_trans le_self_add hx
    have hvy : v y ≤ (c y : Time) := le_trans le_self_add hy
    simp only [delayVal, tfrac_add_nat]
    exact h.2.2 x y hvx hvy

/-- Helper: floor and fractional part after adding a sub-unit delay `d < 1`. -/
private theorem tfloor_tfrac_add_sub_unit (t d : Time) (hd : (d : ℚ) < 1) :
    (tfrac t + (d : ℚ) < 1 →
      tfloor (t + d) = tfloor t ∧ tfrac (t + d) = tfrac t + (d : ℚ)) ∧
    (1 ≤ tfrac t + (d : ℚ) →
      tfloor (t + d) = tfloor t + 1 ∧ tfrac (t + d) = tfrac t + (d : ℚ) - 1) := by
  have hd0 : (0 : ℚ) ≤ (d : ℚ) := NNRat.coe_nonneg d
  have htf0 : 0 ≤ tfrac t := tfrac_nonneg t
  have htf1 : tfrac t < 1 := tfrac_lt_one t
  have hcoe := coe_eq_tfloor_add_tfrac t
  constructor
  · intro hlt
    have hfl : tfloor (t + d) = tfloor t := by
      apply tfloor_eq_of_bounds <;> push_cast <;> linarith
    refine ⟨hfl, ?_⟩
    unfold tfrac
    rw [hfl]
    push_cast
    linarith
  · intro hge
    have hfl : tfloor (t + d) = tfloor t + 1 := by
      apply tfloor_eq_of_bounds <;> push_cast <;> linarith
    refine ⟨hfl, ?_⟩
    unfold tfrac
    rw [hfl]
    push_cast
    linarith

/-- Helper: if `v ∼_c w` and sub-unit delays `d, d' < 1` induce the exact same wrap/hit/unwrap
    partition on all active clocks, then `delayVal v d ∼_c delayVal w d'`. -/
private theorem regionEquiv_delay_sub_unit_of_cut {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) {d d' : Time} (hd : (d : ℚ) < 1) (hd' : (d' : ℚ) < 1)
    (hzero : d = 0 ↔ d' = 0)
    (hlt_iff : ∀ x : Fin k, v x ≤ (c x : Time) →
      (tfrac (v x) + (d : ℚ) < 1 ↔ tfrac (w x) + (d' : ℚ) < 1))
    (heq_iff : ∀ x : Fin k, v x ≤ (c x : Time) →
      (tfrac (v x) + (d : ℚ) = 1 ↔ tfrac (w x) + (d' : ℚ) = 1)) :
    RegionEquiv c (delayVal v d) (delayVal w d') := by
  have hge_iff : ∀ x : Fin k, v x ≤ (c x : Time) →
      (1 ≤ tfrac (v x) + (d : ℚ) ↔ 1 ≤ tfrac (w x) + (d' : ℚ)) := fun x hx => by
    rw [← not_lt, ← not_lt, hlt_iff x hx]
  have hgt_iff : ∀ x : Fin k, v x ≤ (c x : Time) →
      (1 < tfrac (v x) + (d : ℚ) ↔ 1 < tfrac (w x) + (d' : ℚ)) := fun x hx => by
    constructor <;> intro hgt
    · exact lt_of_le_of_ne ((hge_iff x hx).mp (le_of_lt hgt))
        (fun heq => ne_of_gt hgt ((heq_iff x hx).mpr heq.symm))
    · exact lt_of_le_of_ne ((hge_iff x hx).mpr (le_of_lt hgt))
        (fun heq => ne_of_gt hgt ((heq_iff x hx).mp heq.symm))
  have hfl_eq : ∀ x : Fin k, v x ≤ (c x : Time) →
      tfloor (v x + d) = tfloor (w x + d') := by
    intro x hx
    by_cases hlt : tfrac (v x) + (d : ℚ) < 1
    · have hlt' := (hlt_iff x hx).mp hlt
      rw [(tfloor_tfrac_add_sub_unit (v x) d hd).1 hlt |>.1,
          (tfloor_tfrac_add_sub_unit (w x) d' hd').1 hlt' |>.1, h.tfloor_eq hx]
    · have hge : 1 ≤ tfrac (v x) + (d : ℚ) := not_lt.mp hlt
      have hge' := (hge_iff x hx).mp hge
      rw [(tfloor_tfrac_add_sub_unit (v x) d hd).2 hge |>.1,
          (tfloor_tfrac_add_sub_unit (w x) d' hd').2 hge' |>.1, h.tfloor_eq hx]
  have hfr0_iff : ∀ x : Fin k, v x ≤ (c x : Time) →
      (tfrac (v x + d) = 0 ↔ tfrac (w x + d') = 0) := by
    intro x hx
    have hd0 : (0 : ℚ) ≤ (d : ℚ) := NNRat.coe_nonneg d
    have hd'0 : (0 : ℚ) ≤ (d' : ℚ) := NNRat.coe_nonneg d'
    have hdv0 : (d : ℚ) = 0 ↔ (d' : ℚ) = 0 := by
      rw [NNRat.coe_eq_zero, NNRat.coe_eq_zero]
      exact hzero
    by_cases hlt : tfrac (v x) + (d : ℚ) < 1
    · have hlt' := (hlt_iff x hx).mp hlt
      rw [(tfloor_tfrac_add_sub_unit (v x) d hd).1 hlt |>.2,
          (tfloor_tfrac_add_sub_unit (w x) d' hd').1 hlt' |>.2]
      have htv0 := tfrac_nonneg (v x)
      have htw0 := tfrac_nonneg (w x)
      have h0x := h.2.1 x hx
      constructor <;> intro hsum
      · have hv0 : tfrac (v x) = 0 := by linarith
        have hdz : (d : ℚ) = 0 := by linarith
        rw [h0x.mp hv0, hdv0.mp hdz, add_zero]
      · have hw0 : tfrac (w x) = 0 := by linarith
        have hdz' : (d' : ℚ) = 0 := by linarith
        rw [h0x.mpr hw0, hdv0.mpr hdz', add_zero]
    · have hge : 1 ≤ tfrac (v x) + (d : ℚ) := not_lt.mp hlt
      have hge' := (hge_iff x hx).mp hge
      rw [(tfloor_tfrac_add_sub_unit (v x) d hd).2 hge |>.2,
          (tfloor_tfrac_add_sub_unit (w x) d' hd').2 hge' |>.2]
      constructor <;> intro hsub
      · have heq1 : tfrac (v x) + (d : ℚ) = 1 := by linarith
        linarith [(heq_iff x hx).mp heq1]
      · have heq1 : tfrac (w x) + (d' : ℚ) = 1 := by linarith
        linarith [(heq_iff x hx).mpr heq1]
  have hle_after : ∀ x : Fin k,
      v x + d ≤ (c x : Time) ↔ w x + d' ≤ (c x : Time) := by
    intro x
    by_cases hv : v x ≤ (c x : Time)
    · rw [le_natCast_iff_tfloor_tfrac, le_natCast_iff_tfloor_tfrac, hfl_eq x hv, hfr0_iff x hv]
    · have hw : ¬ w x ≤ (c x : Time) := mt (h.le_iff x).mpr hv
      have hgt1 : (c x : Time) < v x + d := lt_of_lt_of_le (lt_of_not_ge hv) le_self_add
      have hgt2 : (c x : Time) < w x + d' := lt_of_lt_of_le (lt_of_not_ge hw) le_self_add
      exact ⟨fun hle => False.elim (not_lt_of_ge hle hgt1),
             fun hle => False.elim (not_lt_of_ge hle hgt2)⟩
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
  · by_cases hx : v x + d ≤ (c x : Time)
    · have hvx : v x ≤ (c x : Time) := le_trans le_self_add hx
      exact Or.inr ⟨hx, (hle_after x).mp hx, hfl_eq x hvx⟩
    · exact Or.inl ⟨lt_of_not_ge hx, lt_of_not_ge (mt (hle_after x).mpr hx)⟩
  · exact hfr0_iff x (le_trans le_self_add hx)
  · have hvx : v x ≤ (c x : Time) := le_trans le_self_add hx
    have hvy : v y ≤ (c y : Time) := le_trans le_self_add hy
    simp only [delayVal]
    by_cases hltx : tfrac (v x) + (d : ℚ) < 1 <;> by_cases hlty : tfrac (v y) + (d : ℚ) < 1
    · have hltx' := (hlt_iff x hvx).mp hltx
      have hlty' := (hlt_iff y hvy).mp hlty
      rw [(tfloor_tfrac_add_sub_unit (v x) d hd).1 hltx |>.2,
          (tfloor_tfrac_add_sub_unit (v y) d hd).1 hlty |>.2,
          (tfloor_tfrac_add_sub_unit (w x) d' hd').1 hltx' |>.2,
          (tfloor_tfrac_add_sub_unit (w y) d' hd').1 hlty' |>.2]
      have hiff := h.2.2 x y hvx hvy
      constructor <;> intro hle
      · have h1 : tfrac (v x) ≤ tfrac (v y) := by linarith
        linarith [hiff.mp h1]
      · have h1 : tfrac (w x) ≤ tfrac (w y) := by linarith
        linarith [hiff.mpr h1]
    · have hgey : 1 ≤ tfrac (v y) + (d : ℚ) := not_lt.mp hlty
      have hltx' := (hlt_iff x hvx).mp hltx
      have hgey' := (hge_iff y hvy).mp hgey
      rw [(tfloor_tfrac_add_sub_unit (v x) d hd).1 hltx |>.2,
          (tfloor_tfrac_add_sub_unit (v y) d hd).2 hgey |>.2,
          (tfloor_tfrac_add_sub_unit (w x) d' hd').1 hltx' |>.2,
          (tfloor_tfrac_add_sub_unit (w y) d' hd').2 hgey' |>.2]
      have hlt_v : tfrac (v y) + (d : ℚ) - 1 < tfrac (v x) + (d : ℚ) := by
        linarith [tfrac_lt_one (v y), tfrac_nonneg (v x)]
      have hlt_w : tfrac (w y) + (d' : ℚ) - 1 < tfrac (w x) + (d' : ℚ) := by
        linarith [tfrac_lt_one (w y), tfrac_nonneg (w x)]
      exact ⟨fun hle => False.elim (not_lt_of_ge hle hlt_v),
             fun hle => False.elim (not_lt_of_ge hle hlt_w)⟩
    · have hgex : 1 ≤ tfrac (v x) + (d : ℚ) := not_lt.mp hltx
      have hgex' := (hge_iff x hvx).mp hgex
      have hlty' := (hlt_iff y hvy).mp hlty
      rw [(tfloor_tfrac_add_sub_unit (v x) d hd).2 hgex |>.2,
          (tfloor_tfrac_add_sub_unit (v y) d hd).1 hlty |>.2,
          (tfloor_tfrac_add_sub_unit (w x) d' hd').2 hgex' |>.2,
          (tfloor_tfrac_add_sub_unit (w y) d' hd').1 hlty' |>.2]
      have hle_v : tfrac (v x) + (d : ℚ) - 1 ≤ tfrac (v y) + (d : ℚ) := by
        linarith [tfrac_lt_one (v x), tfrac_nonneg (v y)]
      have hle_w : tfrac (w x) + (d' : ℚ) - 1 ≤ tfrac (w y) + (d' : ℚ) := by
        linarith [tfrac_lt_one (w x), tfrac_nonneg (w y)]
      exact ⟨fun _ => hle_w, fun _ => hle_v⟩
    · have hgex : 1 ≤ tfrac (v x) + (d : ℚ) := not_lt.mp hltx
      have hgey : 1 ≤ tfrac (v y) + (d : ℚ) := not_lt.mp hlty
      have hgex' := (hge_iff x hvx).mp hgex
      have hgey' := (hge_iff y hvy).mp hgey
      rw [(tfloor_tfrac_add_sub_unit (v x) d hd).2 hgex |>.2,
          (tfloor_tfrac_add_sub_unit (v y) d hd).2 hgey |>.2,
          (tfloor_tfrac_add_sub_unit (w x) d' hd').2 hgex' |>.2,
          (tfloor_tfrac_add_sub_unit (w y) d' hd').2 hgey' |>.2]
      have hiff := h.2.2 x y hvx hvy
      constructor <;> intro hle
      · have h1 : tfrac (v x) ≤ tfrac (v y) := by linarith
        linarith [hiff.mp h1]
      · have h1 : tfrac (w x) ≤ tfrac (w y) := by linarith
        linarith [hiff.mpr h1]

/-- Helper: sub-unit delay bisimulation (`0 ≤ d < 1`). -/
private theorem ad94_region_delay_bisim_sub_unit {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) (d : Time) (hd : (d : ℚ) < 1) :
    ∃ d' : Time, RegionEquiv c (delayVal v d) (delayVal w d') := by
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨0, by simpa using h⟩
  · have hdpos : (0 : ℚ) < (d : ℚ) := by
      have hne : (d : ℚ) ≠ 0 := by rwa [ne_eq, NNRat.coe_eq_zero]
      exact lt_of_le_of_ne (NNRat.coe_nonneg d) hne.symm
    let θ : ℚ := 1 - (d : ℚ)
    have hθ0 : 0 < θ := by linarith
    have hθ1 : θ < 1 := by linarith
    by_cases hhit : ∃ x₀ : Fin k, v x₀ ≤ (c x₀ : Time) ∧ tfrac (v x₀) = θ
    · obtain ⟨x₀, hx₀, hfx₀⟩ := hhit
      have hwx₀pos : 0 < tfrac (w x₀) := (h.tfrac_pos_iff hx₀).mp (by linarith)
      have hwx₀lt1 : tfrac (w x₀) < 1 := tfrac_lt_one (w x₀)
      let d'q : ℚ := 1 - tfrac (w x₀)
      have hd'q0 : 0 ≤ d'q := by linarith
      let d' : Time := ⟨d'q, hd'q0⟩
      have hd'lt1 : (d' : ℚ) < 1 := by change 1 - tfrac (w x₀) < 1; linarith
      have hd'ne0 : d' ≠ 0 := by
        intro hz
        have : d'q = 0 := by simpa [d'] using congr_arg (fun t : Time => (t : ℚ)) hz
        linarith
      refine ⟨d', regionEquiv_delay_sub_unit_of_cut h hd hd'lt1
        ⟨fun h0 => False.elim (hd0 h0), fun h0 => False.elim (hd'ne0 h0)⟩ ?_ ?_⟩
      · intro x hx
        have h1 : tfrac (v x) + (d : ℚ) < 1 ↔ tfrac (v x) < tfrac (v x₀) := by
          rw [hfx₀]; constructor <;> intro h' <;> linarith
        have h2 : tfrac (w x) + (d' : ℚ) < 1 ↔ tfrac (w x) < tfrac (w x₀) := by
          change tfrac (w x) + (1 - tfrac (w x₀)) < 1 ↔ _; constructor <;> intro h' <;> linarith
        rw [h1, h2, h.tfrac_lt_iff hx hx₀]
      · intro x hx
        have h1 : tfrac (v x) + (d : ℚ) = 1 ↔ tfrac (v x) = tfrac (v x₀) := by
          rw [hfx₀]; constructor <;> intro h' <;> linarith
        have h2 : tfrac (w x) + (d' : ℚ) = 1 ↔ tfrac (w x) = tfrac (w x₀) := by
          change tfrac (w x) + (1 - tfrac (w x₀)) = 1 ↔ _; constructor <;> intro h' <;> linarith
        rw [h1, h2, h.tfrac_eq_iff hx hx₀]
    · push Not at hhit
      let L : Finset ℚ := insert (0 : ℚ)
        ((Finset.univ.filter fun x : Fin k => v x ≤ (c x : Time) ∧ tfrac (v x) < θ).image
          fun x => tfrac (w x))
      let U : Finset ℚ := insert (1 : ℚ)
        ((Finset.univ.filter fun x : Fin k => v x ≤ (c x : Time) ∧ θ < tfrac (v x)).image
          fun x => tfrac (w x))
      have hLne : L.Nonempty := Finset.insert_nonempty 0 _
      have hUne : U.Nonempty := Finset.insert_nonempty 1 _
      let lo : ℚ := L.max' hLne
      let hi : ℚ := U.min' hUne
      have h0lo : 0 ≤ lo := Finset.le_max' L 0 (Finset.mem_insert_self 0 _)
      have hhi1 : hi ≤ 1 := Finset.min'_le U 1 (Finset.mem_insert_self 1 _)
      have hlohi : lo < hi := by
        rw [Finset.max'_lt_iff]
        intro a ha
        rw [Finset.lt_min'_iff]
        intro b hb
        simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at ha
        simp only [U, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hb
        rcases ha with rfl | ⟨x, ⟨hvx, hltx⟩, rfl⟩
        · rcases hb with rfl | ⟨y, ⟨hvy, hgty⟩, rfl⟩
          · norm_num
          · exact (h.tfrac_pos_iff hvy).mp (lt_trans hθ0 hgty)
        · rcases hb with rfl | ⟨y, ⟨hvy, hgty⟩, rfl⟩
          · exact tfrac_lt_one (w x)
          · exact (h.tfrac_lt_iff hvx hvy).mp (lt_trans hltx hgty)
      let θ' : ℚ := (lo + hi) / 2
      have hθ'_def : θ' = (lo + hi) / 2 := rfl
      have hθ'0 : 0 < θ' := by linarith
      have hθ'1 : θ' < 1 := by linarith
      let d'q : ℚ := 1 - θ'
      have hd'q0 : 0 ≤ d'q := by linarith
      let d' : Time := ⟨d'q, hd'q0⟩
      have hd'lt1 : (d' : ℚ) < 1 := by change 1 - θ' < 1; linarith
      have hd'ne0 : d' ≠ 0 := by
        intro hz
        have : d'q = 0 := by simpa [d'] using congr_arg (fun t : Time => (t : ℚ)) hz
        linarith
      refine ⟨d', regionEquiv_delay_sub_unit_of_cut h hd hd'lt1
        ⟨fun h0 => False.elim (hd0 h0), fun h0 => False.elim (hd'ne0 h0)⟩ ?_ ?_⟩
      · intro x hx
        have h1 : tfrac (v x) + (d : ℚ) < 1 ↔ tfrac (v x) < θ := by
          constructor <;> intro h' <;> linarith
        have h2 : tfrac (w x) + (d' : ℚ) < 1 ↔ tfrac (w x) < θ' := by
          change tfrac (w x) + (1 - θ') < 1 ↔ _; constructor <;> intro h' <;> linarith
        rw [h1, h2]
        constructor
        · intro hlt
          have hmem : tfrac (w x) ∈ L := by
            simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inr ⟨x, ⟨hx, hlt⟩, rfl⟩
          have hle : tfrac (w x) ≤ lo := Finset.le_max' L _ hmem
          linarith
        · intro hlt
          by_contra hnot
          have hge : θ ≤ tfrac (v x) := not_lt.mp hnot
          have hgt : θ < tfrac (v x) := lt_of_le_of_ne hge (hhit x hx).symm
          have hmem : tfrac (w x) ∈ U := by
            simp only [U, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inr ⟨x, ⟨hx, hgt⟩, rfl⟩
          have hle : hi ≤ tfrac (w x) := Finset.min'_le U _ hmem
          linarith
      · intro x hx
        have h1 : tfrac (v x) + (d : ℚ) ≠ 1 := fun heq => hhit x hx (by linarith)
        have h2 : tfrac (w x) + (d' : ℚ) ≠ 1 := by
          change tfrac (w x) + (1 - θ') ≠ 1
          intro heq
          have hwxθ' : tfrac (w x) = θ' := by linarith
          rcases lt_or_gt_of_ne (hhit x hx) with hlt | hgt
          · have hmem : tfrac (w x) ∈ L := by
              simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr ⟨x, ⟨hx, hlt⟩, rfl⟩
            have hle : tfrac (w x) ≤ lo := Finset.le_max' L _ hmem
            linarith
          · have hmem : tfrac (w x) ∈ U := by
              simp only [U, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr ⟨x, ⟨hx, hgt⟩, rfl⟩
            have hle : hi ≤ tfrac (w x) := Finset.min'_le U _ hmem
            linarith
        exact ⟨fun heq => False.elim (h1 heq), fun heq => False.elim (h2 heq)⟩

/-- **Flagship Theorem 1c (Time-Elapse Bisimulation — Alur–Dill Lemma 4.3):**
    If `v ∼_c w`, then for every delay `d : Time`, there exists a matching delay `d' : Time` such
    that `delayVal v d ∼_c delayVal w d'`. -/
theorem ad94_region_delay_bisim {k : ℕ} {c : Fin k → ℕ} {v w : Val k}
    (h : RegionEquiv c v w) (d : Time) :
    ∃ d' : Time, RegionEquiv c (delayVal v d) (delayVal w d') := by
  let n : ℕ := tfloor d
  let d₀ : Time := ⟨tfrac d, tfrac_nonneg d⟩
  have hd_eq : d = (n : Time) + d₀ := by
    apply NNRat.coe_injective
    change (d : ℚ) = (tfloor d : ℚ) + tfrac d
    exact coe_eq_tfloor_add_tfrac d
  have hd₀_lt : (d₀ : ℚ) < 1 := tfrac_lt_one d
  have hnat : RegionEquiv c (delayVal v (n : Time)) (delayVal w (n : Time)) :=
    ad94_region_delay_nat h n
  obtain ⟨d₀', hsub⟩ := ad94_region_delay_bisim_sub_unit hnat d₀ hd₀_lt
  refine ⟨(n : Time) + d₀', ?_⟩
  rw [hd_eq, ← delayVal_add, ← delayVal_add]
  exact hsub

/-! ## Computable Region Operations, Time-Successor, and Potential Convergence -/

/-- The all-zero initial clock region `regionOf c (zeroVal k)`. -/
def zeroRegion {k : ℕ} (c : Fin k → ℕ) : ClockRegion c :=
  regionOf c (zeroVal k)

/-- Computable clock reset lifted to `ClockRegion c`. -/
def resetRegion {k : ℕ} (c : Fin k → ℕ) (r : ClockRegion c) (R : Finset (Fin k)) :
    ClockRegion c :=
  regionOf c (resetVal (repVal r) R)

/-- `resetRegion` commutes exactly with `regionOf`. -/
theorem resetRegion_regionOf {k : ℕ} (c : Fin k → ℕ) (v : Val k) (R : Finset (Fin k)) :
    resetRegion c (regionOf c v) R = regionOf c (resetVal v R) := by
  unfold resetRegion
  rw [regionOf_eq_iff_regionEquiv]
  exact ad94_region_reset_congr (repVal_regionEquiv c v) R

/-- Maximum fractional rank among active clocks of `r : ClockRegion c` (`0` if none). -/
def maxActiveFracRank {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) : ℕ :=
  (Finset.univ.filter fun x : Fin k => (r.val.intPart x).val ≤ c x).fold max 0
    (fun x => (r.val.fracRank x).val)

/-- Helper: `maxActiveFracRank r` dominates `(r.val.fracRank x).val` for every active `x`. -/
private theorem le_maxActiveFracRank {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c)
    {x : Fin k} (hx : (r.val.intPart x).val ≤ c x) :
    (r.val.fracRank x).val ≤ maxActiveFracRank r := by
  unfold maxActiveFracRank
  rw [Finset.le_fold_max]
  exact Or.inr ⟨x, by simp [hx], le_rfl⟩

/-- Helper: `maxActiveFracRank r` is bounded by `k`. -/
private theorem maxActiveFracRank_le_k {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) :
    maxActiveFracRank r ≤ k := by
  unfold maxActiveFracRank
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun x _ => ?_⟩
  have hlt := (r.val.fracRank x).isLt
  omega

/-- Helper: if some active clock exists, `maxActiveFracRank r` is achieved by an active clock. -/
private theorem exists_active_eq_maxActiveFracRank {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c)
    (hne : ∃ x : Fin k, (r.val.intPart x).val ≤ c x) :
    ∃ x : Fin k, (r.val.intPart x).val ≤ c x ∧ (r.val.fracRank x).val = maxActiveFracRank r := by
  let A := Finset.univ.filter fun x : Fin k => (r.val.intPart x).val ≤ c x
  have hAne : A.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, by simp [A, hx]⟩
  obtain ⟨x₀, hx₀A, hx₀max⟩ := Finset.exists_max_image A (fun x => (r.val.fracRank x).val) hAne
  have hx₀ : (r.val.intPart x₀).val ≤ c x₀ := by simpa [A] using hx₀A
  refine ⟨x₀, hx₀, le_antisymm (le_maxActiveFracRank r hx₀) ?_⟩
  unfold maxActiveFracRank
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun y hy => hx₀max y hy⟩

/-- Canonical elementary time delay advancing `repVal r` to the immediately adjacent successor
    clock region `timeSucc r`. -/
def nextDelay {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) : Time :=
  if ∃ x : Fin k, (r.val.intPart x).val ≤ c x then
    if ∃ x : Fin k, (r.val.intPart x).val ≤ c x ∧ (r.val.fracRank x).val = 0 then
      (1 : Time) / ((2 * (k + 1) : ℕ) : Time)
    else
      ((k + 1 - maxActiveFracRank r : ℕ) : Time) / ((k + 1 : ℕ) : Time)
  else
    0

/-- Computable immediate time-successor operation on `ClockRegion c`. -/
def timeSucc {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) : ClockRegion c :=
  regionOf c (delayVal (repVal r) (nextDelay r))

/-- Soundness of one `timeSucc` step from any valuation `v` in region `r`. -/
theorem timeSucc_exists_delay {k : ℕ} {c : Fin k → ℕ} {v : Val k} {r : ClockRegion c}
    (hr : regionOf c v = r) :
    ∃ d : Time, regionOf c (delayVal v d) = timeSucc r := by
  have heq : RegionEquiv c (repVal r) v := by
    rw [← hr]
    exact repVal_regionEquiv c v
  obtain ⟨d, hd⟩ := ad94_region_delay_bisim heq (nextDelay r)
  refine ⟨d, ?_⟩
  unfold timeSucc
  exact ((regionOf_eq_iff_regionEquiv c _ _).mpr hd).symm

/-- Soundness of iterated `timeSucc^[n]` from any valuation `v` in region `r`. -/
theorem timeSucc_iter_exists_delay {k : ℕ} {c : Fin k → ℕ} :
    ∀ (n : ℕ) {v : Val k} {r : ClockRegion c},
      regionOf c v = r →
      ∃ d : Time, regionOf c (delayVal v d) = timeSucc^[n] r := by
  intro n
  induction n with
  | zero =>
    intro v r hr
    exact ⟨0, by simp [hr]⟩
  | succ n ih =>
    intro v r hr
    obtain ⟨d₁, hd₁⟩ := timeSucc_exists_delay hr
    obtain ⟨d₂, hd₂⟩ := ih hd₁
    refine ⟨d₁ + d₂, ?_⟩
    rw [← delayVal_add, hd₂, Function.iterate_succ_apply]

/-- Strict non-negative potential of a clock region, counting remaining half-steps before all
    clocks exceed `c x`. -/
def regionPotential {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) : ℕ :=
  ∑ x : Fin k,
    if (r.val.intPart x).val ≤ c x then
      2 * (c x + 1 - (r.val.intPart x).val) -
        if (r.val.fracRank x).val = 0 then 0 else 1
    else
      0

/-- Upper bound `maxTimeSteps c := 2 * ∑ x, (c x + 1)` on the number of `timeSucc` iterations. -/
def maxTimeSteps {k : ℕ} (c : Fin k → ℕ) : ℕ :=
  2 * ∑ x : Fin k, (c x + 1)

/-- `regionPotential r` is always bounded above by `maxTimeSteps c`. -/
theorem regionPotential_le_maxTimeSteps {k : ℕ} {c : Fin k → ℕ} (r : ClockRegion c) :
    regionPotential r ≤ maxTimeSteps c := by
  unfold regionPotential maxTimeSteps
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs <;> omega

/-- Value of `regionPotential (regionOf c v)` directly in terms of `v`. -/
theorem regionPotential_regionOf {k : ℕ} (c : Fin k → ℕ) (v : Val k) :
    regionPotential (regionOf c v) =
      ∑ x : Fin k,
        if v x ≤ (c x : Time) then
          2 * (c x + 1 - tfloor (v x)) - if tfrac (v x) = 0 then 0 else 1
        else
          0 := by
  unfold regionPotential
  refine Finset.sum_congr rfl fun x _ => ?_
  have hle := intPartOf_le_iff c v x
  by_cases hv : v x ≤ (c x : Time)
  · have h1 : ((regionOf c v).val.intPart x).val ≤ c x := hle.mpr hv
    have hfl : ((regionOf c v).val.intPart x).val = tfloor (v x) := by
      simp [regionOf, rawRegionOf, intPartOf, hv]
    have hfr : ((regionOf c v).val.fracRank x).val = 0 ↔ tfrac (v x) = 0 :=
      fracRankNat_eq_zero_iff c v hv
    simp only [h1, hv, ↓reduceIte]
    rw [hfl]
    by_cases hfz : tfrac (v x) = 0
    · simp only [(hfr.mpr hfz), hfz, ↓reduceIte]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hfr.mp hfz)),
        ite_eq_right_of_eq_false _ _ (eq_false hfz)]
  · have h1 : ¬ ((regionOf c v).val.intPart x).val ≤ c x := mt hle.mp hv
    simp only [h1, hv, ↓reduceIte]

/-- Helper: when some active clock has `tfrac = 0`, any tiny positive delay `0 < ε` with
    `tfrac (v x) + ε < 1` for all active `x` advances `regionOf c v` by exactly one `timeSucc`
    step and strictly decreases `regionPotential`. -/
private theorem regionOf_delay_open_step {k : ℕ} (c : Fin k → ℕ) (v : Val k)
    (hzero : ∃ x : Fin k, v x ≤ (c x : Time) ∧ tfrac (v x) = 0)
    {ε : Time} (hεpos : (0 : ℚ) < (ε : ℚ))
    (hεlt : ∀ x : Fin k, v x ≤ (c x : Time) → tfrac (v x) + (ε : ℚ) < 1) :
    regionOf c (delayVal v ε) = timeSucc (regionOf c v) ∧
      regionPotential (regionOf c (delayVal v ε)) < regionPotential (regionOf c v) := by
  let r := regionOf c v
  have hr_act : ∃ x : Fin k, (r.val.intPart x).val ≤ c x := by
    obtain ⟨x, hx, _⟩ := hzero
    exact ⟨x, (intPartOf_le_iff c v x).mpr hx⟩
  have hr_zero : ∃ x : Fin k, (r.val.intPart x).val ≤ c x ∧ (r.val.fracRank x).val = 0 := by
    obtain ⟨x, hx, hfz⟩ := hzero
    exact ⟨x, (intPartOf_le_iff c v x).mpr hx, (fracRankNat_eq_zero_iff c v hx).mpr hfz⟩
  have hnd : nextDelay r = (1 : Time) / ((2 * (k + 1) : ℕ) : Time) := by
    unfold nextDelay
    simp only [hr_act, hr_zero, ↓reduceIte]
  have hεlt1 : (ε : ℚ) < 1 := by
    obtain ⟨x, hx, hfz⟩ := hzero
    have := hεlt x hx
    linarith
  have hnd_lt1 : (nextDelay r : ℚ) < 1 := by
    rw [hnd]
    push_cast
    have hpos : (0 : ℚ) < 2 * ((k : ℚ) + 1) := by positivity
    rw [div_lt_one hpos]
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith
  have hnd_lt_all : ∀ x : Fin k, repVal r x ≤ (c x : Time) →
      tfrac (repVal r x) + (nextDelay r : ℚ) < 1 := by
    intro x hx
    have hxtop := (repVal_le_iff r x).mp hx
    rw [tfrac_repVal r hxtop, hnd]
    push_cast
    have hrf : (r.val.fracRank x).val ≤ k := Nat.lt_succ_iff.mp (r.val.fracRank x).isLt
    have hrfq : ((r.val.fracRank x).val : ℚ) ≤ (k : ℚ) := by exact_mod_cast hrf
    have hk1pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have h2pos : (0 : ℚ) < 2 * ((k : ℚ) + 1) := by positivity
    have hcomb : ((r.val.fracRank x).val : ℚ) / ((k : ℚ) + 1) + 1 / (2 * ((k : ℚ) + 1)) =
        (2 * ((r.val.fracRank x).val : ℚ) + 1) / (2 * ((k : ℚ) + 1)) := by
      field_simp
    rw [hcomb, div_lt_one h2pos]
    linarith
  have hεne0 : ε ≠ 0 := by
    intro h0
    rw [h0] at hεpos
    simp at hεpos
  have hndne0 : nextDelay r ≠ 0 := by
    rw [hnd]
    intro h0
    have hq : (1 : ℚ) / (2 * ((k : ℚ) + 1)) = 0 := by
      simpa using congr_arg (fun t : Time => (t : ℚ)) h0
    have hpos : (0 : ℚ) < 1 / (2 * ((k : ℚ) + 1)) := by positivity
    linarith
  have heqv : RegionEquiv c (delayVal v ε) (delayVal (repVal r) (nextDelay r)) := by
    refine regionEquiv_delay_sub_unit_of_cut (regionEquiv_symm (repVal_regionEquiv c v))
      hεlt1 hnd_lt1 ⟨fun h => False.elim (hεne0 h), fun h => False.elim (hndne0 h)⟩ ?_ ?_
    · intro x hx
      have hrx : repVal r x ≤ (c x : Time) :=
        ((regionEquiv_symm (repVal_regionEquiv c v)).le_iff x).mp hx
      exact ⟨fun _ => hnd_lt_all x hrx, fun _ => hεlt x hx⟩
    · intro x hx
      have hrx : repVal r x ≤ (c x : Time) :=
        ((regionEquiv_symm (repVal_regionEquiv c v)).le_iff x).mp hx
      exact ⟨fun h => False.elim (ne_of_lt (hεlt x hx) h),
             fun h => False.elim (ne_of_lt (hnd_lt_all x hrx) h)⟩
  constructor
  · unfold timeSucc
    exact (regionOf_eq_iff_regionEquiv c _ _).mpr heqv
  · rw [regionPotential_regionOf, regionPotential_regionOf]
    refine Finset.sum_lt_sum ?_ ?_
    · intro x _
      by_cases hv : v x ≤ (c x : Time)
      · have hstep := (tfloor_tfrac_add_sub_unit (v x) ε hεlt1).1 (hεlt x hv)
        by_cases hv' : v x + ε ≤ (c x : Time)
        · simp only [delayVal, hv, hv', ↓reduceIte, hstep.1, hstep.2]
          have hpos : tfrac (v x) + (ε : ℚ) ≠ 0 := by linarith [tfrac_nonneg (v x)]
          simp only [hpos, ↓reduceIte]
          split_ifs <;> omega
        · simp only [delayVal, hv, hv', ↓reduceIte]
          omega
      · have hv' : ¬ v x + ε ≤ (c x : Time) := fun hle => hv (le_trans le_self_add hle)
        simp only [delayVal, hv, hv', ↓reduceIte]
        exact le_rfl
    · obtain ⟨x₀, hx₀, hfz₀⟩ := hzero
      refine ⟨x₀, Finset.mem_univ x₀, ?_⟩
      have hstep := (tfloor_tfrac_add_sub_unit (v x₀) ε hεlt1).1 (hεlt x₀ hx₀)
      have hflle : tfloor (v x₀) ≤ c x₀ := tfloor_le_of_le_nat hx₀
      by_cases hv' : v x₀ + ε ≤ (c x₀ : Time)
      · simp only [delayVal, hx₀, hv', hstep.1, hstep.2, hfz₀, ↓reduceIte, zero_add]
        have hpos : (ε : ℚ) ≠ 0 := ne_of_gt hεpos
        simp only [hpos, ↓reduceIte]
        omega
      · simp only [delayVal, hx₀, hv', hfz₀, ↓reduceIte]
        omega

/-- Helper: when active clocks exist and ALL active clocks have `tfrac > 0`, advancing by
    `step = 1 - max_frac` hits `timeSucc (regionOf c v)` and strictly decreases `regionPotential`. -/
private theorem regionOf_delay_close_step {k : ℕ} (c : Fin k → ℕ) (v : Val k)
    (hact : ∃ x : Fin k, v x ≤ (c x : Time))
    (hpos : ∀ x : Fin k, v x ≤ (c x : Time) → 0 < tfrac (v x))
    {x₀ : Fin k} (hx₀ : v x₀ ≤ (c x₀ : Time))
    (hmax : ∀ x : Fin k, v x ≤ (c x : Time) → tfrac (v x) ≤ tfrac (v x₀)) :
    let step : Time := ⟨1 - tfrac (v x₀), by linarith [tfrac_lt_one (v x₀)]⟩
    regionOf c (delayVal v step) = timeSucc (regionOf c v) ∧
      regionPotential (regionOf c (delayVal v step)) < regionPotential (regionOf c v) := by
  intro step
  let r := regionOf c v
  have hr_act : ∃ x : Fin k, (r.val.intPart x).val ≤ c x := by
    obtain ⟨x, hx⟩ := hact
    exact ⟨x, (intPartOf_le_iff c v x).mpr hx⟩
  have hr_nozero : ¬ ∃ x : Fin k, (r.val.intPart x).val ≤ c x ∧ (r.val.fracRank x).val = 0 := by
    rintro ⟨x, hx, hfz⟩
    have hvx := (intPartOf_le_iff c v x).mp hx
    have h0 := (fracRankNat_eq_zero_iff c v hvx).mp hfz
    exact ne_of_gt (hpos x hvx) h0
  have hnd : nextDelay r =
      ((k + 1 - maxActiveFracRank r : ℕ) : Time) / ((k + 1 : ℕ) : Time) := by
    unfold nextDelay
    simp only [hr_act, hr_nozero, ↓reduceIte]
  have hstep_lt1 : (step : ℚ) < 1 := by
    change 1 - tfrac (v x₀) < 1
    linarith [hpos x₀ hx₀]
  have hstep_pos : (0 : ℚ) < (step : ℚ) := by
    change 0 < 1 - tfrac (v x₀)
    linarith [tfrac_lt_one (v x₀)]
  have hmx_eq : (r.val.fracRank x₀).val = maxActiveFracRank r := by
    apply le_antisymm (le_maxActiveFracRank r ((intPartOf_le_iff c v x₀).mpr hx₀))
    obtain ⟨y, hy, hyeq⟩ := exists_active_eq_maxActiveFracRank r hr_act
    rw [← hyeq]
    have hvy := (intPartOf_le_iff c v y).mp hy
    exact (fracRankNat_le_iff_tfrac_le c v hvy hx₀).mpr (hmax y hvy)
  have hmx_pos : 0 < maxActiveFracRank r := by
    rw [← hmx_eq]
    by_contra h0
    have hfz : (r.val.fracRank x₀).val = 0 := by omega
    exact hr_nozero ⟨x₀, (intPartOf_le_iff c v x₀).mpr hx₀, hfz⟩
  have hmx_le : maxActiveFracRank r ≤ k := maxActiveFracRank_le_k r
  have hnd_val : (nextDelay r : ℚ) = 1 - tfrac (repVal r x₀) := by
    have hx₀top : (r.val.intPart x₀).val ≤ c x₀ := (intPartOf_le_iff c v x₀).mpr hx₀
    rw [tfrac_repVal r hx₀top, hnd, hmx_eq, NNRat.coe_div, NNRat.coe_natCast, NNRat.coe_natCast,
      Nat.cast_sub (by omega)]
    have hk1ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have hnd_lt1 : (nextDelay r : ℚ) < 1 := by
    rw [hnd_val]
    have hx₀top := (intPartOf_le_iff c v x₀).mpr hx₀
    rw [tfrac_repVal r hx₀top]
    have hposq : (0 : ℚ) < ((r.val.fracRank x₀).val : ℚ) / ((k + 1 : ℕ) : ℚ) := by
      rw [hmx_eq]
      exact div_pos (by exact_mod_cast hmx_pos) (by positivity)
    linarith
  have hstep_ne0 : step ≠ 0 := by
    intro h0; rw [h0] at hstep_pos; simp at hstep_pos
  have hnd_ne0 : nextDelay r ≠ 0 := by
    intro h0
    have hq : (nextDelay r : ℚ) = 0 := by simp [h0]
    rw [hnd_val] at hq
    have hx₀top := (intPartOf_le_iff c v x₀).mpr hx₀
    have hlt1 := tfrac_lt_one (repVal r x₀)
    linarith
  have heq_rv := regionEquiv_symm (repVal_regionEquiv c v)
  have heqv : RegionEquiv c (delayVal v step) (delayVal (repVal r) (nextDelay r)) := by
    refine regionEquiv_delay_sub_unit_of_cut heq_rv hstep_lt1 hnd_lt1
      ⟨fun h => False.elim (hstep_ne0 h), fun h => False.elim (hnd_ne0 h)⟩ ?_ ?_
    · intro x hx
      have h1 : tfrac (v x) + (step : ℚ) < 1 ↔ tfrac (v x) < tfrac (v x₀) := by
        change tfrac (v x) + (1 - tfrac (v x₀)) < 1 ↔ _; constructor <;> intro h' <;> linarith
      have h2 : tfrac (repVal r x) + (nextDelay r : ℚ) < 1 ↔
          tfrac (repVal r x) < tfrac (repVal r x₀) := by
        rw [hnd_val]; constructor <;> intro h' <;> linarith
      rw [h1, h2, heq_rv.tfrac_lt_iff hx hx₀]
    · intro x hx
      have h1 : tfrac (v x) + (step : ℚ) = 1 ↔ tfrac (v x) = tfrac (v x₀) := by
        change tfrac (v x) + (1 - tfrac (v x₀)) = 1 ↔ _; constructor <;> intro h' <;> linarith
      have h2 : tfrac (repVal r x) + (nextDelay r : ℚ) = 1 ↔
          tfrac (repVal r x) = tfrac (repVal r x₀) := by
        rw [hnd_val]; constructor <;> intro h' <;> linarith
      rw [h1, h2, heq_rv.tfrac_eq_iff hx hx₀]
  constructor
  · unfold timeSucc
    exact (regionOf_eq_iff_regionEquiv c _ _).mpr heqv
  · rw [regionPotential_regionOf, regionPotential_regionOf]
    refine Finset.sum_lt_sum ?_ ?_
    · intro x _
      by_cases hv : v x ≤ (c x : Time)
      · have hle_m := hmax x hv
        have hpx := hpos x hv
        by_cases heqm : tfrac (v x) = tfrac (v x₀)
        · have hge1 : 1 ≤ tfrac (v x) + (step : ℚ) := by
            change 1 ≤ tfrac (v x) + (1 - tfrac (v x₀)); linarith
          have hst := (tfloor_tfrac_add_sub_unit (v x) step hstep_lt1).2 hge1
          have hfl_lt : tfloor (v x) < c x := by
            have hle := tfloor_le_of_le_nat hv
            have hne : tfloor (v x) ≠ c x := fun he =>
              ne_of_gt hpx (tfrac_eq_zero_of_le_and_floor_eq hv he)
            omega
          have hfz' : tfrac (v x + step) = 0 := by
            rw [hst.2]; change tfrac (v x) + (1 - tfrac (v x₀)) - 1 = 0; linarith
          have hv' : v x + step ≤ (c x : Time) := by
            rw [le_natCast_iff_tfloor_tfrac, hst.1, hfz']
            by_cases hlt : tfloor (v x) + 1 < c x
            · exact Or.inl hlt
            · exact Or.inr ⟨by omega, rfl⟩
          simp only [delayVal, hv, hv', hst.1, hfz', ↓reduceIte,
            (ne_of_gt hpx)]
          omega
        · have hltm : tfrac (v x) < tfrac (v x₀) := lt_of_le_of_ne hle_m heqm
          have hlt1 : tfrac (v x) + (step : ℚ) < 1 := by
            change tfrac (v x) + (1 - tfrac (v x₀)) < 1; linarith
          have hst := (tfloor_tfrac_add_sub_unit (v x) step hstep_lt1).1 hlt1
          have hfl_lt : tfloor (v x) < c x := by
            have hle := tfloor_le_of_le_nat hv
            have hne : tfloor (v x) ≠ c x := fun he =>
              ne_of_gt hpx (tfrac_eq_zero_of_le_and_floor_eq hv he)
            omega
          have hv' : v x + step ≤ (c x : Time) := by
            rw [le_natCast_iff_tfloor_tfrac, hst.1]
            exact Or.inl hfl_lt
          have hpos' : tfrac (v x + step) ≠ 0 := by rw [hst.2]; linarith
          simp only [delayVal, hv, hv', ↓reduceIte, hst.1, hpos', ne_of_gt hpx]
          exact le_rfl
      · have hv' : ¬ v x + step ≤ (c x : Time) := fun hle => hv (le_trans le_self_add hle)
        simp only [delayVal, hv, hv', ↓reduceIte]
        exact le_rfl
    · refine ⟨x₀, Finset.mem_univ x₀, ?_⟩
      have hpx₀ := hpos x₀ hx₀
      have hge1 : 1 ≤ tfrac (v x₀) + (step : ℚ) := by
        change 1 ≤ tfrac (v x₀) + (1 - tfrac (v x₀)); linarith
      have hst := (tfloor_tfrac_add_sub_unit (v x₀) step hstep_lt1).2 hge1
      have hfl_lt : tfloor (v x₀) < c x₀ := by
        have hle := tfloor_le_of_le_nat hx₀
        have hne : tfloor (v x₀) ≠ c x₀ := fun he =>
          ne_of_gt hpx₀ (tfrac_eq_zero_of_le_and_floor_eq hx₀ he)
        omega
      have hfz' : tfrac (v x₀ + step) = 0 := by
        rw [hst.2]; change tfrac (v x₀) + (1 - tfrac (v x₀)) - 1 = 0; linarith
      have hv' : v x₀ + step ≤ (c x₀ : Time) := by
        rw [le_natCast_iff_tfloor_tfrac, hst.1, hfz']
        by_cases hlt : tfloor (v x₀) + 1 < c x₀
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, rfl⟩
      simp only [delayVal, hx₀, hv', hst.1, hfz', ↓reduceIte,
        (ne_of_gt hpx₀)]
      omega

/-- **Time-Successor Completeness:** every continuous delay `delayVal v d` lands in
    `timeSucc^[n] (regionOf c v)` for some `n ≤ maxTimeSteps c`. -/
theorem exists_iter_timeSucc_of_delay {k : ℕ} (c : Fin k → ℕ) :
    ∀ (p : ℕ) (v : Val k) (d : Time),
      regionPotential (regionOf c v) ≤ p →
      ∃ n ≤ p, regionOf c (delayVal v d) = timeSucc^[n] (regionOf c v) := by
  intro p
  induction p with
  | zero =>
    intro v d hp
    -- Potential 0 implies no active clocks at all, so any delay keeps the exact same region.
    have hnoact : ∀ x : Fin k, ¬ v x ≤ (c x : Time) := by
      intro x hx
      rw [regionPotential_regionOf] at hp
      have hterm : (if v x ≤ (c x : Time) then
          2 * (c x + 1 - tfloor (v x)) - if tfrac (v x) = 0 then 0 else 1 else 0) ≤ 0 := by
        have hle := Finset.single_le_sum (f := fun y : Fin k =>
          if v y ≤ (c y : Time) then
            2 * (c y + 1 - tfloor (v y)) - if tfrac (v y) = 0 then 0 else 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        omega
      simp only [hx, ↓reduceIte] at hterm
      have hfl := tfloor_le_of_le_nat hx
      split_ifs at hterm <;> omega
    refine ⟨0, le_rfl, ?_⟩
    simp only [Function.iterate_zero, id_eq]
    rw [regionOf_eq_iff_regionEquiv]
    refine ⟨fun x => Or.inl ⟨lt_of_lt_of_le (lt_of_not_ge (hnoact x)) le_self_add,
        lt_of_not_ge (hnoact x)⟩,
      fun x hx => False.elim (hnoact x (le_trans le_self_add hx)),
      fun x _ hx _ => False.elim (hnoact x (le_trans le_self_add hx))⟩
  | succ p ih =>
    intro v d hp
    by_cases hact : ∃ x : Fin k, v x ≤ (c x : Time)
    · let A := Finset.univ.filter fun x : Fin k => v x ≤ (c x : Time)
      have hAne : A.Nonempty := by
        obtain ⟨x, hx⟩ := hact
        exact ⟨x, by simp [A, hx]⟩
      obtain ⟨x₀, hx₀A, hx₀max⟩ := Finset.exists_max_image A (fun x => tfrac (v x)) hAne
      have hx₀ : v x₀ ≤ (c x₀ : Time) := by simpa [A] using hx₀A
      have hmax : ∀ x : Fin k, v x ≤ (c x : Time) → tfrac (v x) ≤ tfrac (v x₀) :=
        fun x hx => hx₀max x (by simp [A, hx])
      by_cases hzero : ∃ x : Fin k, v x ≤ (c x : Time) ∧ tfrac (v x) = 0
      · by_cases hd0 : d = 0
        · subst hd0
          exact ⟨0, Nat.zero_le _, by simp⟩
        · have hdpos : (0 : ℚ) < (d : ℚ) := by
            have hne : (d : ℚ) ≠ 0 := by rwa [ne_eq, NNRat.coe_eq_zero]
            exact lt_of_le_of_ne (NNRat.coe_nonneg d) hne.symm
          have hgap : (0 : ℚ) < 1 - tfrac (v x₀) := by linarith [tfrac_lt_one (v x₀)]
          let εq : ℚ := min (d : ℚ) ((1 - tfrac (v x₀)) / 2)
          have hεqpos : 0 < εq := lt_min hdpos (by linarith)
          let ε : Time := ⟨εq, le_of_lt hεqpos⟩
          have hεle : ε ≤ d := by
            rw [← NNRat.coe_le_coe]
            exact min_le_left _ _
          have hεlt : ∀ x : Fin k, v x ≤ (c x : Time) → tfrac (v x) + (ε : ℚ) < 1 := by
            intro x hx
            have h1 : (ε : ℚ) ≤ (1 - tfrac (v x₀)) / 2 := min_le_right _ _
            have h2 := hmax x hx
            linarith
          obtain ⟨hstep_eq, hpot_lt⟩ := regionOf_delay_open_step c v hzero hεqpos hεlt
          have hpot_le : regionPotential (regionOf c (delayVal v ε)) ≤ p := by omega
          obtain ⟨n', hn'le, hrec⟩ := ih (delayVal v ε) (d - ε) hpot_le
          refine ⟨n' + 1, Nat.succ_le_succ hn'le, ?_⟩
          have hd_split : ε + (d - ε) = d := add_tsub_cancel_of_le hεle
          rw [Function.iterate_succ_apply, ← hstep_eq, ← hrec, delayVal_add, hd_split]
      · push Not at hzero
        have hpos : ∀ x : Fin k, v x ≤ (c x : Time) → 0 < tfrac (v x) := fun x hx =>
          lt_of_le_of_ne (tfrac_nonneg (v x)) (hzero x hx).symm
        let step : Time := ⟨1 - tfrac (v x₀), by linarith [tfrac_lt_one (v x₀)]⟩
        by_cases hlt : d < step
        · -- No active clock reaches the next integer: region is unchanged (`n = 0`).
          have hltq : (d : ℚ) < 1 - tfrac (v x₀) := by exact_mod_cast hlt
          have hdlt1 : (d : ℚ) < 1 := by linarith [hpos x₀ hx₀]
          refine ⟨0, Nat.zero_le _, ?_⟩
          simp only [Function.iterate_zero, id_eq]
          rw [regionOf_eq_iff_regionEquiv]
          have hsame : ∀ x : Fin k, v x ≤ (c x : Time) →
              v x + d ≤ (c x : Time) ∧ tfloor (v x + d) = tfloor (v x) ∧
              tfrac (v x + d) = tfrac (v x) + (d : ℚ) := by
            intro x hx
            have hsumlt : tfrac (v x) + (d : ℚ) < 1 := by linarith [hmax x hx]
            have hst := (tfloor_tfrac_add_sub_unit (v x) d hdlt1).1 hsumlt
            have hfl_lt : tfloor (v x) < c x := by
              have hle := tfloor_le_of_le_nat hx
              have hne : tfloor (v x) ≠ c x := fun he =>
                ne_of_gt (hpos x hx) (tfrac_eq_zero_of_le_and_floor_eq hx he)
              omega
            have hle' : v x + d ≤ (c x : Time) := by
              rw [le_natCast_iff_tfloor_tfrac, hst.1]
              exact Or.inl hfl_lt
            exact ⟨hle', hst.1, hst.2⟩
          refine ⟨fun x => ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
          · by_cases hvx : v x ≤ (c x : Time)
            · obtain ⟨hle', hfl', _⟩ := hsame x hvx
              exact Or.inr ⟨hle', hvx, hfl'⟩
            · exact Or.inl ⟨lt_of_lt_of_le (lt_of_not_ge hvx) le_self_add, lt_of_not_ge hvx⟩
          · have hvx : v x ≤ (c x : Time) := le_trans le_self_add hx
            obtain ⟨_, _, hfr'⟩ := hsame x hvx
            simp only [delayVal, hfr']
            have hpx := hpos x hvx
            have hd0 := NNRat.coe_nonneg d
            exact ⟨fun h => False.elim (by linarith), fun h => False.elim (by linarith)⟩
          · have hvx : v x ≤ (c x : Time) := le_trans le_self_add hx
            have hvy : v y ≤ (c y : Time) := le_trans le_self_add hy
            obtain ⟨_, _, hfrx⟩ := hsame x hvx
            obtain ⟨_, _, hfry⟩ := hsame y hvy
            simp only [delayVal, hfrx, hfry]
            constructor <;> intro hle <;> linarith
        · have hstep_le : step ≤ d := not_lt.mp hlt
          obtain ⟨hstep_eq, hpot_lt⟩ := regionOf_delay_close_step c v hact hpos hx₀ hmax
          change regionOf c (delayVal v step) = timeSucc (regionOf c v) at hstep_eq
          change regionPotential (regionOf c (delayVal v step)) <
            regionPotential (regionOf c v) at hpot_lt
          have hpot_le : regionPotential (regionOf c (delayVal v step)) ≤ p := by omega
          obtain ⟨n', hn'le, hrec⟩ := ih (delayVal v step) (d - step) hpot_le
          refine ⟨n' + 1, Nat.succ_le_succ hn'le, ?_⟩
          have hd_split : step + (d - step) = d := add_tsub_cancel_of_le hstep_le
          rw [Function.iterate_succ_apply, ← hstep_eq, ← hrec, delayVal_add, hd_split]
    · -- No active clocks at all: region is invariant for any delay (`n = 0`).
      push Not at hact
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [Function.iterate_zero, id_eq]
      rw [regionOf_eq_iff_regionEquiv]
      refine ⟨fun x => Or.inl ⟨lt_of_lt_of_le (hact x) le_self_add, hact x⟩,
        fun x hx => False.elim (not_lt_of_ge (le_trans le_self_add hx) (hact x)),
        fun x _ hx _ => False.elim (not_lt_of_ge (le_trans le_self_add hx) (hact x))⟩

/-- Bounded-step corollary: every continuous delay `delayVal v d` reaches `timeSucc^[n] (regionOf c v)`
    in at most `maxTimeSteps c` steps. -/
theorem exists_iter_timeSucc_le_maxTimeSteps {k : ℕ} (c : Fin k → ℕ) (v : Val k) (d : Time) :
    ∃ n ≤ maxTimeSteps c, regionOf c (delayVal v d) = timeSucc^[n] (regionOf c v) :=
  exists_iter_timeSucc_of_delay c (maxTimeSteps c) v d (regionPotential_le_maxTimeSteps _)

end PNP.AD94TimedAutomata
