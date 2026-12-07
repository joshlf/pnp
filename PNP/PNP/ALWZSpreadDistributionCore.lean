/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RossmanThresholdGraphPatternCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spread Set Families, Core Restriction, and the Rao / ALWZ Single-Round Encoding Bound

This module develops the finite combinatorial and probabilistic core for the Alweiss–Lovett–Wu–Zhang
(*Annals of Mathematics* 194(3):795–815, 2021) / Rao (*Discrete Analysis*, 2020) spread lemma:

1. **`κ`-Spread Set Families and Maximal-Violating-Subset Restriction (`spread_reduction_core`):**
   Defines `IsSpread F κ` for finite set families `F : Finset (Finset α)` and proves that every
   nonempty family admits a maximal spread-violating core `T` whose link family
   `F_T = {S \ T | S ∈ F, T ⊆ S}` is nonempty, `κ`-spread, and satisfies `κ ^ (w - |T|) < |F_T|`
   whenever `|F| > κ ^ w` and every set in `F` has size at most `w`.

2. **Boolean Cube Support, Product Bernoulli Monotonicity, and `(p, ε)`-Robust Sunflowers:**
   Defines `boolSupp W`, `IsRobustSunflower F p ε` via `bernoulliProb` from
   `PNP.RossmanThresholdGraphPatternCore`, and proves bias monotonicity `bernoulliProb_antimono_p` /
   `bernoulliProb_mono_p` for decreasing and increasing predicates on finite Boolean cubes.

3. **Indexed `κ`-Spread Families and the Single-Round Rao / ALWZ Coding-Markov Bound:**
   Generalizes spreadness to indexed multisets `IsSpreadFn I R κ` (so residual sets collapsed by a
   random subset preserve `κ`-spreadness without deduplication loss), defines the weighted degree
   `raoWeightedDeg`, proves the exact finite expectation bound `rao_bad_expectation_bound`, and
   derives `rao_single_round_encoding_bound` together with its Markov concentration step
   `rao_single_round_goodW_prob`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ALWZSpreadDistributionCore

open scoped BigOperators
open PNP.RossmanThresholdGraphPatternCore

/-! ## Section 1: Spread Set Families and Maximal-Violating-Subset Restriction -/

/-- A finite family of finite sets `F` is `κ`-spread if every subset `T` is contained in at most
`|F| / κ ^ T.card` members of `F` (expressed multiplicatively to handle `κ = 0` uniformly). -/
def IsSpread {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (κ : ℝ) : Prop :=
  ∀ T : Finset α, ((F.filter (T ⊆ ·)).card : ℝ) * κ ^ T.card ≤ (F.card : ℝ)

/-- Spreadness over all subsets `T` is equivalent to spreadness over nonempty subsets `T`. -/
theorem isSpread_iff_nonempty {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (κ : ℝ) :
    IsSpread F κ ↔
      ∀ T : Finset α, T.Nonempty → ((F.filter (T ⊆ ·)).card : ℝ) * κ ^ T.card ≤ (F.card : ℝ) := by
  constructor
  · intro h T _
    exact h T
  · intro h T
    by_cases hne : T.Nonempty
    · exact h T hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp

/-- Division form of `IsSpread` for positive spread factor `κ > 0`. -/
theorem isSpread_iff_div {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {κ : ℝ}
    (hκ : 0 < κ) :
    IsSpread F κ ↔ ∀ T : Finset α, ((F.filter (T ⊆ ·)).card : ℝ) ≤ (F.card : ℝ) / κ ^ T.card := by
  constructor
  · intro h T
    exact (le_div_iff₀ (pow_pos hκ T.card)).mpr (h T)
  · intro h T
    exact (le_div_iff₀ (pow_pos hκ T.card)).mp (h T)

/-- Decreasing the spread parameter preserves `IsSpread`. -/
theorem isSpread_mono_κ {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {κ₁ κ₂ : ℝ}
    (h12 : κ₁ ≤ κ₂) (h0 : 0 ≤ κ₁) (hsp : IsSpread F κ₂) : IsSpread F κ₁ := by
  intro T
  have hpow : κ₁ ^ T.card ≤ κ₂ ^ T.card := pow_le_pow_left₀ h0 h12 T.card
  calc
    ((F.filter (T ⊆ ·)).card : ℝ) * κ₁ ^ T.card
        ≤ ((F.filter (T ⊆ ·)).card : ℝ) * κ₂ ^ T.card :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ ≤ (F.card : ℝ) := hsp T

private theorem sdiff_injOn_supset {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (T : Finset α) :
    Set.InjOn (· \ T) ↑(F.filter (T ⊆ ·)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
  have h1 : (S₁ \ T) ∪ T = S₁ := Finset.sdiff_union_of_subset hS₁.2
  have h2 : (S₂ \ T) ∪ T = S₂ := Finset.sdiff_union_of_subset hS₂.2
  rw [← h1, ← h2, heq]

/-- **Maximal-Violating-Subset Restriction (`spread_reduction_core`):**
For every nonempty family `F` and positive `κ`, there exists a subset `T` whose link family
`F_T := (F.filter (T ⊆ ·)).image (· \ T)` is nonempty, `κ`-spread, and satisfies
`|F| ≤ |F_T| * κ ^ |T|`. -/
theorem spread_reduction_core {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (κ : ℝ)
    (hκ : 0 < κ) (hF : F.Nonempty) :
    ∃ T : Finset α,
      (F.filter (T ⊆ ·)).Nonempty ∧
      (F.card : ℝ) ≤ ((F.filter (T ⊆ ·)).card : ℝ) * κ ^ T.card ∧
      IsSpread ((F.filter (T ⊆ ·)).image (· \ T)) κ := by
  let U : Finset α := F.biUnion id
  let Cand : Finset (Finset α) :=
    U.powerset.filter fun T =>
      (F.filter (T ⊆ ·)).Nonempty ∧ (F.card : ℝ) ≤ ((F.filter (T ⊆ ·)).card : ℝ) * κ ^ T.card
  have h0 : ∅ ∈ Cand := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), ?_, ?_⟩
    · simpa [Finset.filter_eq_self] using hF
    · simp
  obtain ⟨T, hTCand, hTmax⟩ := Finset.exists_max_image Cand Finset.card ⟨∅, h0⟩
  have hTmem := Finset.mem_filter.mp hTCand
  have hTne : (F.filter (T ⊆ ·)).Nonempty := hTmem.2.1
  have hTlb : (F.card : ℝ) ≤ ((F.filter (T ⊆ ·)).card : ℝ) * κ ^ T.card := hTmem.2.2
  refine ⟨T, hTne, hTlb, ?_⟩
  let FT := F.filter (T ⊆ ·)
  let F_T := FT.image (· \ T)
  have hFT_card : F_T.card = FT.card := Finset.card_image_of_injOn (sdiff_injOn_supset F T)
  rw [isSpread_iff_nonempty]
  intro R hR
  by_cases hFR_empty : ¬ (F_T.filter (R ⊆ ·)).Nonempty
  · rw [Finset.not_nonempty_iff_eq_empty] at hFR_empty
    rw [hFR_empty]
    simp
  · rw [not_not] at hFR_empty
    obtain ⟨S', hS'mem⟩ := hFR_empty
    rw [Finset.mem_filter, Finset.mem_image] at hS'mem
    rcases hS'mem with ⟨⟨S, hSFT, rfl⟩, hRS⟩
    have hSFT' := Finset.mem_filter.mp hSFT
    have hSF : S ∈ F := hSFT'.1
    have hTS : T ⊆ S := hSFT'.2
    have hdisj : Disjoint R T := Finset.disjoint_left.mpr fun x hxR hxT =>
      (Finset.mem_sdiff.mp (hRS hxR)).2 hxT
    have hRTS : R ∪ T ⊆ S := Finset.union_subset
      (Finset.Subset.trans hRS Finset.sdiff_subset) hTS
    have hRT_U : R ∪ T ⊆ U := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨S, hSF, hRTS hx⟩
    have hRT_not_cand : R ∪ T ∉ Cand := by
      intro hmem
      have hle : (R ∪ T).card ≤ T.card := hTmax (R ∪ T) hmem
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have hpos : 0 < R.card := Finset.card_pos.mpr hR
      omega
    have hRT_ne : (F.filter (R ∪ T ⊆ ·)).Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨hSF, hRTS⟩⟩
    have hRT_lt : ((F.filter (R ∪ T ⊆ ·)).card : ℝ) * κ ^ (R ∪ T).card < (F.card : ℝ) := by
      by_contra hge
      rw [not_lt] at hge
      exact hRT_not_cand (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRT_U, hRT_ne, hge⟩)
    have hfilter_eq : F_T.filter (R ⊆ ·) = (F.filter (R ∪ T ⊆ ·)).image (· \ T) := by
      ext A
      simp only [F_T, FT, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨B, ⟨hBF, hTB⟩, rfl⟩, hRB⟩
        refine ⟨B, ⟨hBF, Finset.union_subset
          (Finset.Subset.trans hRB Finset.sdiff_subset) hTB⟩, rfl⟩
      · rintro ⟨B, ⟨hBF, hRTB⟩, rfl⟩
        refine ⟨⟨B, ⟨hBF, Finset.Subset.trans Finset.subset_union_right hRTB⟩, rfl⟩, ?_⟩
        intro x hxR
        exact Finset.mem_sdiff.mpr ⟨hRTB (Finset.mem_union_left T hxR),
          fun hxT => (Finset.disjoint_left.mp hdisj hxR) hxT⟩
    have hcard_eq : (F_T.filter (R ⊆ ·)).card = (F.filter (R ∪ T ⊆ ·)).card := by
      rw [hfilter_eq]
      exact Finset.card_image_of_injOn (sdiff_injOn_supset F T |>.mono fun B hB => by
        rw [Finset.mem_coe, Finset.mem_filter] at hB ⊢
        exact ⟨hB.1, Finset.Subset.trans Finset.subset_union_right hB.2⟩)
    have hpow_κT : 0 < κ ^ T.card := pow_pos hκ T.card
    rw [Finset.card_union_of_disjoint hdisj, pow_add, ← hcard_eq] at hRT_lt
    have hcmp : ((F_T.filter (R ⊆ ·)).card : ℝ) * κ ^ R.card * κ ^ T.card <
        (F_T.card : ℝ) * κ ^ T.card := by
      rw [hFT_card]
      calc
        ((F_T.filter (R ⊆ ·)).card : ℝ) * κ ^ R.card * κ ^ T.card
            < (F.card : ℝ) := by linarith
        _ ≤ (FT.card : ℝ) * κ ^ T.card := hTlb
    exact le_of_lt ((mul_lt_mul_iff_left₀ hpow_κT).mp hcmp)

/-- Width-bounded corollary of `spread_reduction_core`: when `|F| > κ ^ w`, `1 ≤ κ`, and every
set in `F` has size at most `w`, the restricted family `F_T` satisfies `T.card < w`, all sets in
`F_T` have size at most `w - T.card`, and `κ ^ (w - T.card) < F_T.card`. -/
theorem spread_reduction_core_width {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (κ : ℝ) (w : Nat) (hκ : 1 ≤ κ) (hcard : ∀ S ∈ F, S.card ≤ w)
    (hbig : κ ^ w < (F.card : ℝ)) :
    ∃ T : Finset α,
      T.card < w ∧
      (F.filter (T ⊆ ·)).Nonempty ∧
      κ ^ (w - T.card) < (((F.filter (T ⊆ ·)).image (· \ T)).card : ℝ) ∧
      (∀ S' ∈ (F.filter (T ⊆ ·)).image (· \ T), S'.card ≤ w - T.card) ∧
      IsSpread ((F.filter (T ⊆ ·)).image (· \ T)) κ := by
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    subst hemp
    have h0 : (0 : ℝ) ≤ κ ^ w := pow_nonneg (le_of_lt hκ0) w
    simp only [Finset.card_empty, Nat.cast_zero] at hbig
    linarith
  obtain ⟨T, hTne, hTlb, hTsp⟩ := spread_reduction_core F κ hκ0 hFne
  let FT := F.filter (T ⊆ ·)
  let F_T := FT.image (· \ T)
  have hFT_card : F_T.card = FT.card := Finset.card_image_of_injOn (sdiff_injOn_supset F T)
  have hTw : T.card < w := by
    by_contra hge
    rw [not_lt] at hge
    have huniq : FT.card ≤ 1 := by
      obtain ⟨S0, hS0⟩ := hTne
      have hS0' := Finset.mem_filter.mp hS0
      have hsub1 : FT ⊆ {S0} := by
        intro S hS
        have hS' := Finset.mem_filter.mp hS
        have hlenS : S.card = T.card := le_antisymm (le_trans (hcard S hS'.1) hge)
          (Finset.card_le_card hS'.2)
        have hlenS0 : S0.card = T.card := le_antisymm (le_trans (hcard S0 hS0'.1) hge)
          (Finset.card_le_card hS0'.2)
        have hST : S = T := (Finset.eq_of_subset_of_card_le hS'.2 (le_of_eq hlenS)).symm
        have hS0T : S0 = T := (Finset.eq_of_subset_of_card_le hS0'.2 (le_of_eq hlenS0)).symm
        simp [hST, hS0T]
      exact (Finset.card_le_card hsub1).trans (by simp)
    have hcw : T.card = w := by
      obtain ⟨S0, hS0⟩ := hTne
      have hS0' := Finset.mem_filter.mp hS0
      exact le_antisymm (le_trans (Finset.card_le_card hS0'.2) (hcard S0 hS0'.1)) hge
    have hbad : (F.card : ℝ) ≤ κ ^ w := by
      calc
        (F.card : ℝ) ≤ (FT.card : ℝ) * κ ^ T.card := hTlb
        _ ≤ 1 * κ ^ w := by
          rw [hcw]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast huniq) (pow_nonneg (le_of_lt hκ0) w)
        _ = κ ^ w := one_mul _
    linarith
  have hsplit : w = (w - T.card) + T.card := (Nat.sub_add_cancel (le_of_lt hTw)).symm
  have hF_T_big : κ ^ (w - T.card) < (F_T.card : ℝ) := by
    have hpow_T : 0 < κ ^ T.card := pow_pos hκ0 T.card
    have hlt : κ ^ (w - T.card) * κ ^ T.card < (F_T.card : ℝ) * κ ^ T.card := by
      rw [← pow_add, ← hsplit, hFT_card]
      exact lt_of_lt_of_le hbig hTlb
    exact (mul_lt_mul_iff_left₀ hpow_T).mp hlt
  have hF_T_card : ∀ S' ∈ F_T, S'.card ≤ w - T.card := by
    intro S' hS'
    rw [Finset.mem_image] at hS'
    rcases hS' with ⟨S, hSFT, rfl⟩
    have hSFT' := Finset.mem_filter.mp hSFT
    rw [Finset.card_sdiff_of_subset hSFT'.2]
    exact Nat.sub_le_sub_right (hcard S hSFT'.1) T.card
  exact ⟨T, hTw, hTne, hF_T_big, hF_T_card, hTsp⟩

/-! ## Section 2: Boolean Cube Support, Robust Sunflowers, and Bias Monotonicity -/

/-- The subset of coordinates on which a Boolean assignment `W : ι → Bool` evaluates to `true`. -/
def boolSupp {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => W i = true

/-- Membership in `boolSupp W` equals `W i = true`. -/
@[simp] theorem mem_boolSupp {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → Bool) (i : ι) :
    i ∈ boolSupp W ↔ W i = true := by
  simp [boolSupp]

/-- Subset containment `S ⊆ boolSupp W` is equivalent to `∀ i ∈ S, W i = true`. -/
theorem subset_boolSupp_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (W : ι → Bool) :
    S ⊆ boolSupp W ↔ ∀ i ∈ S, W i = true := by
  simp [Finset.subset_iff]

/-- Pointwise OR of two Boolean assignments `W₁` and `W₂`. -/
def boolOr {ι : Type*} (W₁ W₂ : ι → Bool) : ι → Bool :=
  fun i => W₁ i || W₂ i

/-- Support of `boolOr W₁ W₂` is the union of `boolSupp W₁` and `boolSupp W₂`. -/
@[simp] theorem boolSupp_boolOr {ι : Type*} [Fintype ι] [DecidableEq ι] (W₁ W₂ : ι → Bool) :
    boolSupp (boolOr W₁ W₂) = boolSupp W₁ ∪ boolSupp W₂ := by
  ext i
  simp [boolOr, Bool.or_eq_true]

/-- Support of `fun i => decide (i ∈ S)` is `S`. -/
@[simp] theorem boolSupp_decide {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    boolSupp (fun i => decide (i ∈ S)) = S := by
  ext i
  simp

/-- A family `F` is a `(p, ε)`-robust sunflower if a `p`-random subset `W` contains some set
`S ∈ F` with probability at least `1 - ε`. -/
noncomputable def IsRobustSunflower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (p ε : ℝ) : Prop :=
  1 - ε ≤ bernoulliProb p (fun W => ∃ S ∈ F, S ⊆ boolSupp W)

/-- Complement characterization of `IsRobustSunflower`: failing to contain any member of `F`
occurs with probability at most `ε`. -/
theorem isRobustSunflower_iff_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (p ε : ℝ) :
    IsRobustSunflower F p ε ↔
      bernoulliProb p (fun W => ∀ S ∈ F, ¬ (S ⊆ boolSupp W)) ≤ ε := by
  unfold IsRobustSunflower
  have heq : (fun W => ∀ S ∈ F, ¬ (S ⊆ boolSupp W)) =
      (fun W => ¬ ∃ S ∈ F, S ⊆ boolSupp W) := by
    funext W
    simp
  rw [heq, bernoulliProb_not]
  constructor <;> intro h <;> linarith

/-- Exact probability that `boolSupp W` contains a fixed subset `S : Finset ι` under
`bernoulliProb q` is `q ^ S.card`. -/
theorem bernoulliProb_contains_boolSupp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (S : Finset ι) :
    bernoulliProb q (fun W => S ⊆ boolSupp W) = q ^ S.card := by
  have heq : (fun W : ι → Bool => S ⊆ boolSupp W) = fun W => ∀ i ∈ S, W i = true := by
    funext W
    exact propext (subset_boolSupp_iff S W)
  rw [heq]
  exact bernoulliProb_contains q S

/-- Finite-coordinate version of bias antimonotonicity for decreasing predicates: increasing the
Bernoulli parameter `p ≤ q` cannot increase the probability of a decreasing event. -/
private theorem bernoulliProb_antimono_p_fin (m : Nat) {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {E : (Fin m → Bool) → Prop} (hdec : IsDecreasing E) :
    bernoulliProb q E ≤ bernoulliProb p E := by
  induction m with
  | zero =>
      classical
      have hval : ∀ (r : ℝ), bernoulliProb r E = if E Fin.elim0 then 1 else 0 := by
        intro r
        unfold bernoulliProb bernoulliWeight
        rw [Finset.sum_eq_single Fin.elim0]
        · simp
        · intro x _ hne
          exfalso
          apply hne
          funext i
          exact Fin.elim0 i
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      rw [hval q, hval p]
  | succ m ih =>
      classical
      let e : Fin (m + 1) ≃ Unit ⊕ Fin m :=
        { toFun := fun i => Fin.cases (Sum.inl ()) Sum.inr i
          invFun := Sum.elim (fun _ => 0) Fin.succ
          left_inv := fun i => by refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun s => by rcases s with ⟨⟩ | j <;> rfl }
      let extB : Bool → (Fin m → Bool) → (Fin (m + 1) → Bool) :=
        fun b y i => Sum.elim (fun _ => b) y (e i)
      have hsplit : ∀ (r : ℝ), bernoulliProb r E =
          (1 - r) * bernoulliProb r (fun y => E (extB false y)) +
            r * bernoulliProb r (fun y => E (extB true y)) := by
        intro r
        rw [bernoulliProb_sum_equiv e r E]
        let fFalse : Unit → Bool := fun _ => false
        let fTrue : Unit → Bool := fun _ => true
        have huniv : (Finset.univ : Finset (Unit → Bool)) = {fFalse, fTrue} := by
          ext f
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          cases hf : f () with
          | false => left; funext ⟨⟩; exact hf
          | true => right; funext ⟨⟩; exact hf
        have hne : fFalse ≠ fTrue := by
          intro h
          have := congrFun h ()
          simp [fFalse, fTrue] at this
        rw [huniv, Finset.sum_pair hne]
        have hw0 : bernoulliWeight r fFalse = 1 - r := by simp [bernoulliWeight, fFalse]
        have hw1 : bernoulliWeight r fTrue = r := by simp [bernoulliWeight, fTrue]
        rw [hw0, hw1]
      have hdecb : ∀ b, IsDecreasing (fun y => E (extB b y)) := by
        intro b y₁ y₂ hle hy₂
        apply hdec (extB b y₁) (extB b y₂) _ hy₂
        intro i hi
        refine Fin.cases ?_ ?_ i hi
        · intro h; exact h
        · intro j hj; exact hle j hj
      have hq0 : 0 ≤ q := le_trans hp0 hpq
      have hp1 : p ≤ 1 := le_trans hpq hq1
      have hih0 : bernoulliProb q (fun y => E (extB false y)) ≤
          bernoulliProb p (fun y => E (extB false y)) := ih (hdecb false)
      have hih1 : bernoulliProb q (fun y => E (extB true y)) ≤
          bernoulliProb p (fun y => E (extB true y)) := ih (hdecb true)
      have ha : bernoulliProb p (fun y => E (extB true y)) ≤
          bernoulliProb p (fun y => E (extB false y)) := by
        apply bernoulliProb_mono hp0 hp1
        intro y hy
        apply hdec (extB false y) (extB true y) _ hy
        intro i hi
        refine Fin.cases ?_ ?_ i hi
        · intro h; simp [extB, e] at h
        · intro j hj; exact hj
      rw [hsplit q, hsplit p]
      have h1 : (1 - q) * bernoulliProb q (fun y => E (extB false y)) +
            q * bernoulliProb q (fun y => E (extB true y)) ≤
          (1 - q) * bernoulliProb p (fun y => E (extB false y)) +
            q * bernoulliProb p (fun y => E (extB true y)) :=
        add_le_add (mul_le_mul_of_nonneg_left hih0 (sub_nonneg.mpr hq1))
          (mul_le_mul_of_nonneg_left hih1 hq0)
      have h2 : 0 ≤ (q - p) * (bernoulliProb p (fun y => E (extB false y)) -
            bernoulliProb p (fun y => E (extB true y))) :=
        mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr ha)
      linarith

/-- Increasing the Bernoulli probability `p ≤ q` cannot increase `bernoulliProb` of a
decreasing predicate on any finite coordinate type `ι`. -/
theorem bernoulliProb_antimono_p {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {E : (ι → Bool) → Prop} (hdec : IsDecreasing E) :
    bernoulliProb q E ≤ bernoulliProb p E := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have htrans : ∀ (r : ℝ), bernoulliProb r E =
      bernoulliProb r (fun y : Fin (Fintype.card ι) → Bool => E (φ y)) := by
    intro r
    unfold bernoulliProb
    rw [← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hw : bernoulliWeight r (φ y) = bernoulliWeight r y := by
      unfold bernoulliWeight
      rw [← Equiv.prod_comp e.symm]
      refine Finset.prod_congr rfl fun j _ => by simp [φ]
    rw [hw]
  rw [htrans q, htrans p]
  refine bernoulliProb_antimono_p_fin (Fintype.card ι) hp0 hpq hq1 ?_
  intro y₁ y₂ hle hy₂
  exact hdec (φ y₁) (φ y₂) (fun i hi => hle (e i) hi) hy₂

/-- Increasing the Bernoulli probability `p ≤ q` preserves or increases `bernoulliProb` of an
increasing predicate on any finite coordinate type `ι`. -/
theorem bernoulliProb_mono_p {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {E : (ι → Bool) → Prop} (hinc : IsIncreasing E) :
    bernoulliProb p E ≤ bernoulliProb q E := by
  have hdec : IsDecreasing (fun x => ¬ E x) := fun x y hle hny hx => hny (hinc x y hle hx)
  have hanti := bernoulliProb_antimono_p hp0 hpq hq1 hdec
  rw [bernoulliProb_not, bernoulliProb_not] at hanti
  linarith

/-- Any avoidance predicate `∀ i ∈ I, ¬ (R i ⊆ boolSupp W)` is decreasing on `ι → Bool`. -/
theorem isDecreasing_avoid {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) :
    IsDecreasing (fun W : ι → Bool => ∀ i ∈ I, ¬ (R i ⊆ boolSupp W)) := by
  intro x y hle hy i hi hsub
  apply hy i hi
  intro u hu
  rw [mem_boolSupp]
  exact hle u ((mem_boolSupp x u).mp (hsub hu))

/-- Any hitting predicate `∃ i ∈ I, R i ⊆ boolSupp W` is increasing on `ι → Bool`. -/
theorem isIncreasing_hit {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) :
    IsIncreasing (fun W : ι → Bool => ∃ i ∈ I, R i ⊆ boolSupp W) := by
  intro x y hle ⟨i, hi, hsub⟩
  refine ⟨i, hi, fun u hu => ?_⟩
  rw [mem_boolSupp]
  exact hle u ((mem_boolSupp x u).mp (hsub hu))

/-! ## Section 3: Indexed Spread Families and the Single-Round Rao / ALWZ Bound -/

/-- Indexed `κ`-spreadness for a multiset / function `R : I → Finset α`: for every `T : Finset α`,
the number of indices `i ∈ I` with `T ⊆ R i` satisfies `#{i ∈ I | T ⊆ R i} * κ ^ |T| ≤ |I|`. -/
def IsSpreadFn {β α : Type*} [DecidableEq α]
    (I : Finset β) (R : β → Finset α) (κ : ℝ) : Prop :=
  ∀ T : Finset α, ((I.filter (fun i => T ⊆ R i)).card : ℝ) * κ ^ T.card ≤ (I.card : ℝ)

/-- A `Finset (Finset α)` family is `κ`-spread iff it is indexed `κ`-spread under `id`. -/
theorem isSpread_iff_isSpreadFn {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (κ : ℝ) :
    IsSpread F κ ↔ IsSpreadFn F id κ := Iff.rfl

/-- Passing to a subset `I' ⊆ I` of density at least `1 - δ` while shrinking every set
`R' i ⊆ R i` preserves spreadness with parameter `(1 - δ) * κ`. -/
theorem isSpreadFn_subset_drop {β α : Type*} [DecidableEq α]
    {I I' : Finset β} {R R' : β → Finset α} {κ δ : ℝ}
    (hI' : I' ⊆ I) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ : 0 ≤ κ)
    (hdense : (1 - δ) * (I.card : ℝ) ≤ (I'.card : ℝ))
    (hsub : ∀ i ∈ I', R' i ⊆ R i)
    (hsp : IsSpreadFn I R κ) :
    IsSpreadFn I' R' ((1 - δ) * κ) := by
  intro T
  by_cases hT : T.Nonempty
  · have hfilt : (I'.filter (fun i => T ⊆ R' i)).card ≤ (I.filter (fun i => T ⊆ R i)).card := by
      refine Finset.card_le_card fun i hi => ?_
      have hi' := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hI' hi'.1, Finset.Subset.trans hi'.2 (hsub i hi'.1)⟩
    have hpow_le : ((1 - δ) * κ) ^ T.card ≤ (1 - δ) * κ ^ T.card := by
      rw [mul_pow]
      have h1δ_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
      have h1δ_le1 : 1 - δ ≤ 1 := by linarith
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hT
      have hpow_drop : (1 - δ) ^ T.card ≤ 1 - δ := by
        calc
          (1 - δ) ^ T.card = (1 - δ) * (1 - δ) ^ (T.card - 1) := by
            cases hc : T.card with
            | zero => omega
            | succ k => simp [pow_succ']
          _ ≤ (1 - δ) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ h1δ_nonneg h1δ_le1) h1δ_nonneg
          _ = 1 - δ := mul_one _
      exact mul_le_mul_of_nonneg_right hpow_drop (pow_nonneg hκ T.card)
    calc
      ((I'.filter (fun i => T ⊆ R' i)).card : ℝ) * ((1 - δ) * κ) ^ T.card
          ≤ ((I.filter (fun i => T ⊆ R i)).card : ℝ) * ((1 - δ) * κ ^ T.card) :=
            mul_le_mul (Nat.cast_le.mpr hfilt) hpow_le
              (pow_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) hκ) _) (Nat.cast_nonneg _)
      _ = (1 - δ) * (((I.filter (fun i => T ⊆ R i)).card : ℝ) * κ ^ T.card) := by ring
      _ ≤ (1 - δ) * (I.card : ℝ) := mul_le_mul_of_nonneg_left (hsp T) (sub_nonneg.mpr hδ1)
      _ ≤ (I'.card : ℝ) := hdense
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    simp

/-- Weighted degree `degW(z) = ∑_{j ∈ I, R j ⊆ boolSupp z} q ^ (-|R j|)`. -/
noncomputable def raoWeightedDeg {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (q : ℝ) (z : ι → Bool) : ℝ :=
  ∑ j ∈ I, if R j ⊆ boolSupp z then (q ^ (R j).card)⁻¹ else 0

/-- Nonnegativity of `raoWeightedDeg` when `0 ≤ q`. -/
theorem raoWeightedDeg_nonneg {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) {q : ℝ} (hq : 0 ≤ q) (z : ι → Bool) :
    0 ≤ raoWeightedDeg I R q z := by
  unfold raoWeightedDeg
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- Expected value of `raoWeightedDeg` over `z ~ Bern(q)` equals `|I|`. -/
theorem sum_raoWeightedDeg_mul_bernoulliWeight {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) {q : ℝ} (hq : 0 < q) :
    ∑ z : ι → Bool, raoWeightedDeg I R q z * bernoulliWeight q z = (I.card : ℝ) := by
  classical
  unfold raoWeightedDeg
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  trans ∑ j ∈ I, (1 : ℝ)
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hpull : (∑ z : ι → Bool, (if R j ⊆ boolSupp z then (q ^ (R j).card)⁻¹ else 0) *
          bernoulliWeight q z) =
        (q ^ (R j).card)⁻¹ * ∑ z : ι → Bool, if R j ⊆ boolSupp z then bernoulliWeight q z else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hpull]
    have hprob : (∑ z : ι → Bool, if R j ⊆ boolSupp z then bernoulliWeight q z else 0) =
        q ^ (R j).card := by
      have h1 : (∑ z : ι → Bool, if R j ⊆ boolSupp z then bernoulliWeight q z else 0) =
          bernoulliProb q (fun W => R j ⊆ boolSupp W) := by
        unfold bernoulliProb
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> rfl
      rw [h1]
      exact bernoulliProb_contains_boolSupp q (R j)
    rw [hprob, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hq))]
  · simp

/-- Summing `bernoulliWeight q W` over all `W` whose union with `S` equals `boolSupp z` yields
`bernoulliWeight q z / q ^ S.card` when `S ⊆ boolSupp z` (and `0` otherwise). -/
theorem sum_bernoulliWeight_union_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (hq : 0 < q) (S : Finset ι) (z : ι → Bool) :
    ∑ W : ι → Bool, (if boolSupp W ∪ S = boolSupp z then bernoulliWeight q W else 0) =
      if S ⊆ boolSupp z then bernoulliWeight q z * (q ^ S.card)⁻¹ else 0 := by
  classical
  by_cases hSz : S ⊆ boolSupp z
  · simp only [hSz, ↓reduceIte]
    let compat (i : ι) (b : Bool) : Prop := (b = true ∨ i ∈ S) ↔ z i = true
    let g (i : ι) (b : Bool) : ℝ :=
      if compat i b then (if b then q else 1 - q) else 0
    have hrewrite : ∀ W : ι → Bool,
        (if boolSupp W ∪ S = boolSupp z then bernoulliWeight q W else 0) =
          ∏ i : ι, g i (W i) := by
      intro W
      have hiff : boolSupp W ∪ S = boolSupp z ↔ ∀ i : ι, compat i (W i) := by
        simp only [Finset.ext_iff, Finset.mem_union, mem_boolSupp, compat]
      by_cases hW : boolSupp W ∪ S = boolSupp z
      · simp only [hW, ↓reduceIte]
        have hcomp := hiff.mp hW
        unfold bernoulliWeight
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [g, hcomp i]
      · simp only [hW, ↓reduceIte]
        have hnot : ∃ i, ¬ compat i (W i) := by
          by_contra hall
          push Not at hall
          exact hW (hiff.mpr hall)
        obtain ⟨i0, hi0⟩ := hnot
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0])).symm
    simp_rw [hrewrite]
    rw [← Fintype.prod_sum g]
    have hmul : (∏ i : ι, (g i true + g i false)) * q ^ S.card = bernoulliWeight q z := by
      have hcard_prod : q ^ S.card = ∏ i : ι, if i ∈ S then q else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
        simp
      rw [hcard_prod, ← Finset.prod_mul_distrib]
      unfold bernoulliWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hiS : i ∈ S
      · have hzi : z i = true := (mem_boolSupp z i).mp (hSz hiS)
        simp [g, compat, hiS, hzi]
      · cases hzi : z i <;> simp [g, compat, hiS, hzi]
    have hqpow_ne : q ^ S.card ≠ 0 := pow_ne_zero _ (ne_of_gt hq)
    calc
      ∏ i : ι, ∑ b : Bool, g i b
          = (∏ i : ι, (g i true + g i false)) * q ^ S.card * (q ^ S.card)⁻¹ := by
              simp only [Fintype.sum_bool]
              rw [mul_assoc, mul_inv_cancel₀ hqpow_ne, mul_one]
      _ = bernoulliWeight q z * (q ^ S.card)⁻¹ := by rw [hmul]
  · simp only [hSz, ↓reduceIte]
    refine Finset.sum_eq_zero fun W _ => ?_
    have hneq : boolSupp W ∪ S ≠ boolSupp z := by
      intro heq
      apply hSz
      rw [← heq]
      exact Finset.subset_union_right
    simp [hneq]

/-- Single-round badness predicate for an indexed family `R : I → Finset ι` and sample `W`:
no index `j ∈ I` contained in `boolSupp W ∪ R i` shrinks below size `s` outside `boolSupp W`. -/
def BadStep {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (s : Nat) (W : ι → Bool) (i : β) : Prop :=
  ∀ j ∈ I, R j ⊆ boolSupp W ∪ R i → s ≤ (R j \ boolSupp W).card

instance instDecidableBadStep {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (s : Nat) (W : ι → Bool) (i : β) :
    Decidable (BadStep I R s W i) :=
  inferInstanceAs (Decidable (∀ j ∈ I, R j ⊆ boolSupp W ∪ R i → s ≤ (R j \ boolSupp W).card))

/-- Normalized probability distribution `P(z) = raoWeightedDeg I R q z * bernoulliWeight q z / |I|`
over `z : ι → Bool`, written in `P_bad(z)` form for any predicate `Bad : (ι → Bool) → β → Prop`. -/
noncomputable def raoBadMassAt {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (q : ℝ)
    (Bad : (ι → Bool) → β → Prop) (z : ι → Bool) : ℝ := by
  classical
  exact (I.card : ℝ)⁻¹ *
    ∑ i ∈ I, ∑ W : ι → Bool,
      if boolSupp W ∪ R i = boolSupp z ∧ Bad W i then bernoulliWeight q W else 0

/-- `raoBadMassAt` is nonnegative when `0 ≤ q ≤ 1`. -/
theorem raoBadMassAt_nonneg {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (Bad : (ι → Bool) → β → Prop) (z : ι → Bool) :
    0 ≤ raoBadMassAt I R q Bad z := by
  classical
  unfold raoBadMassAt
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun W _ => ?_)
  split_ifs
  · exact bernoulliWeight_nonneg hq0 hq1 W
  · exact le_rfl

/-- `raoBadMassAt` is bounded pointwise by `P(z) = (|I|⁻¹ * raoWeightedDeg I R q z) * bernoulliWeight q z`. -/
theorem raoBadMassAt_le_P {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (Bad : (ι → Bool) → β → Prop) (z : ι → Bool) :
    raoBadMassAt I R q Bad z ≤
      (I.card : ℝ)⁻¹ * raoWeightedDeg I R q z * bernoulliWeight q z := by
  classical
  unfold raoBadMassAt raoWeightedDeg
  calc
    (I.card : ℝ)⁻¹ *
        ∑ i ∈ I, ∑ W : ι → Bool,
          (if boolSupp W ∪ R i = boolSupp z ∧ Bad W i then bernoulliWeight q W else 0)
        ≤ (I.card : ℝ)⁻¹ *
            ∑ i ∈ I,
              (if R i ⊆ boolSupp z then (q ^ (R i).card)⁻¹ else 0) * bernoulliWeight q z := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) I.card))
          calc
            ∑ W : ι → Bool,
                (if boolSupp W ∪ R i = boolSupp z ∧ Bad W i then bernoulliWeight q W else 0)
                ≤ ∑ W : ι → Bool,
                    if boolSupp W ∪ R i = boolSupp z then bernoulliWeight q W else 0 := by
                  refine Finset.sum_le_sum fun W _ => ?_
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact False.elim (h2 h1.1)
                  · exact bernoulliWeight_nonneg (le_of_lt hq0) hq1 W
                  · exact le_rfl
            _ = if R i ⊆ boolSupp z then bernoulliWeight q z * (q ^ (R i).card)⁻¹ else 0 :=
                  sum_bernoulliWeight_union_eq q hq0 (R i) z
            _ = (if R i ⊆ boolSupp z then (q ^ (R i).card)⁻¹ else 0) * bernoulliWeight q z := by
                  split_ifs <;> ring
    _ = (I.card : ℝ)⁻¹ *
          (∑ j ∈ I, if R j ⊆ boolSupp z then (q ^ (R j).card)⁻¹ else 0) *
          bernoulliWeight q z := by
          rw [← Finset.sum_mul, mul_assoc]

/-- Total `raoBadMassAt` mass summed over all `z : ι → Bool` equals `(∑ i ∈ I, Pr[Bad · i]) / |I|`. -/
theorem sum_raoBadMassAt {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (q : ℝ)
    (Bad : (ι → Bool) → β → Prop) :
    ∑ z : ι → Bool, raoBadMassAt I R q Bad z =
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, bernoulliProb q (fun W => Bad W i) := by
  classical
  unfold raoBadMassAt
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  unfold bernoulliProb
  refine Finset.sum_congr rfl fun W _ => ?_
  let z0 : ι → Bool := fun x => W x || decide (x ∈ R i)
  have hz0 : boolSupp W ∪ R i = boolSupp z0 := by
    ext x
    simp [z0, Bool.or_eq_true]
  by_cases hBad : Bad W i
  · simp only [hBad, ↓reduceIte]
    rw [Finset.sum_eq_single z0]
    · simp [hz0, hBad]
    · intro z _ hne
      have hneq : boolSupp W ∪ R i ≠ boolSupp z := by
        intro heq
        apply hne
        funext x
        have hx := Finset.ext_iff.mp (hz0.symm.trans heq) x
        simp only [mem_boolSupp] at hx
        cases h0 : z0 x <;> cases h1 : z x <;> simp_all
      simp [hneq]
    · intro h
      exact False.elim (h (Finset.mem_univ z0))
  · simp only [hBad, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [hBad]

/-- Expectation of `raoWeightedDeg` against `raoBadMassAt` for `BadStep`:
`∑ z, raoBadMassAt I R q (BadStep I R s) z * raoWeightedDeg I R q z ≤ |I| * 2^w / (q * κ)^s`. -/
theorem rao_bad_expectation_bound {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (κ q : ℝ) (w s : Nat)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hκ : 0 < κ) (hqκ : 1 ≤ q * κ)
    (hwidth : ∀ i ∈ I, (R i).card ≤ w)
    (hsp : IsSpreadFn I R κ) :
    ∑ z : ι → Bool, raoBadMassAt I R q (BadStep I R s) z * raoWeightedDeg I R q z ≤
      (I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s) := by
  classical
  by_cases hIempty : I = ∅
  · subst hIempty
    simp [raoBadMassAt]
  have hIpos : 0 < (I.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIempty)
  -- Expand and collapse the `z` sum to `z0 = W ∪ R i`.
  have hexpand : ∑ z : ι → Bool, raoBadMassAt I R q (BadStep I R s) z * raoWeightedDeg I R q z =
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, ∑ W : ι → Bool,
        (if BadStep I R s W i then bernoulliWeight q W else 0) *
          ∑ j ∈ I, (if R j ⊆ boolSupp W ∪ R i then (q ^ (R j).card)⁻¹ else 0) := by
    unfold raoBadMassAt
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    let z0 : ι → Bool := fun x => W x || decide (x ∈ R i)
    have hz0 : boolSupp W ∪ R i = boolSupp z0 := by
      ext x
      simp [z0, Bool.or_eq_true]
    by_cases hBad : BadStep I R s W i
    · simp only [hBad, ↓reduceIte]
      rw [Finset.sum_eq_single z0]
      · simp [hz0, hBad, raoWeightedDeg]
      · intro z _ hne
        have hneq : boolSupp W ∪ R i ≠ boolSupp z := by
          intro heq
          apply hne
          funext x
          have hx := Finset.ext_iff.mp (hz0.symm.trans heq) x
          simp only [mem_boolSupp] at hx
          cases h0 : z0 x <;> cases h1 : z x <;> simp_all
        simp [hneq]
      · intro h
        exact False.elim (h (Finset.mem_univ z0))
    · simp only [hBad, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [hBad]
  rw [hexpand]
  -- Bound the inner double sum for each fixed `i ∈ I`.
  have hinner : ∀ i ∈ I,
      ∑ W : ι → Bool,
        (if BadStep I R s W i then bernoulliWeight q W else 0) *
          ∑ j ∈ I, (if R j ⊆ boolSupp W ∪ R i then (q ^ (R j).card)⁻¹ else 0) ≤
      (I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s) := by
    intro i hi
    have hstep1 :
        ∑ W : ι → Bool,
          (if BadStep I R s W i then bernoulliWeight q W else 0) *
            ∑ j ∈ I, (if R j ⊆ boolSupp W ∪ R i then (q ^ (R j).card)⁻¹ else 0) ≤
        ∑ T ∈ (R i).powerset.filter (s ≤ ·.card), ∑ j ∈ I,
          if T ⊆ R j then
            (q ^ (R j).card)⁻¹ *
              ∑ W : ι → Bool, (if (R j \ T) ⊆ boolSupp W then bernoulliWeight q W else 0)
          else 0 := by
      -- Pull `∑ j` and `∑ T` out via `T := R j \ boolSupp W`.
      have hterm : ∀ W : ι → Bool,
          (if BadStep I R s W i then bernoulliWeight q W else 0) *
            ∑ j ∈ I, (if R j ⊆ boolSupp W ∪ R i then (q ^ (R j).card)⁻¹ else 0) ≤
          ∑ T ∈ (R i).powerset.filter (s ≤ ·.card), ∑ j ∈ I,
            if T ⊆ R j ∧ (R j \ T) ⊆ boolSupp W then
              (q ^ (R j).card)⁻¹ * bernoulliWeight q W
            else 0 := by
        intro W
        by_cases hBad : BadStep I R s W i
        · simp only [hBad, ↓reduceIte, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun j hj => ?_
          by_cases hsub : R j ⊆ boolSupp W ∪ R i
          · simp only [hsub, ↓reduceIte]
            let T0 := R j \ boolSupp W
            have hT0_Ri : T0 ⊆ R i := by
              intro x hx
              have hx' := Finset.mem_sdiff.mp hx
              rcases Finset.mem_union.mp (hsub hx'.1) with hW | hRi
              · exact False.elim (hx'.2 hW)
              · exact hRi
            have hT0_card : s ≤ T0.card := hBad j hj hsub
            have hT0_mem : T0 ∈ (R i).powerset.filter (s ≤ ·.card) :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT0_Ri, hT0_card⟩
            have hT0_Rj : T0 ⊆ R j := Finset.sdiff_subset
            have hRj_sdiff : R j \ T0 ⊆ boolSupp W := by
              intro x hx
              have hx' := Finset.mem_sdiff.mp hx
              by_contra hnW
              exact hx'.2 (Finset.mem_sdiff.mpr ⟨hx'.1, hnW⟩)
            calc
              bernoulliWeight q W * (q ^ (R j).card)⁻¹
                  = (q ^ (R j).card)⁻¹ * bernoulliWeight q W := by ring
              _ ≤ ∑ T ∈ (R i).powerset.filter (s ≤ ·.card),
                    if T ⊆ R j ∧ (R j \ T) ⊆ boolSupp W then
                      (q ^ (R j).card)⁻¹ * bernoulliWeight q W
                    else 0 := by
                  refine Finset.single_le_sum (fun T _ => ?_) hT0_mem |>.trans_eq' ?_
                  · split_ifs
                    · exact mul_nonneg (by positivity)
                        (bernoulliWeight_nonneg (le_of_lt hq0) hq1 W)
                    · exact le_rfl
                  · simp [hT0_Rj, hRj_sdiff]
          · simp only [hsub, ↓reduceIte, mul_zero]
            refine Finset.sum_nonneg fun T _ => ?_
            split_ifs
            · exact mul_nonneg (by positivity) (bernoulliWeight_nonneg (le_of_lt hq0) hq1 W)
            · exact le_rfl
        · simp only [hBad, ↓reduceIte, zero_mul]
          refine Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun j _ => ?_
          split_ifs
          · exact mul_nonneg (by positivity) (bernoulliWeight_nonneg (le_of_lt hq0) hq1 W)
          · exact le_rfl
      calc
        ∑ W : ι → Bool,
            (if BadStep I R s W i then bernoulliWeight q W else 0) *
              ∑ j ∈ I, (if R j ⊆ boolSupp W ∪ R i then (q ^ (R j).card)⁻¹ else 0)
            ≤ ∑ W : ι → Bool, ∑ T ∈ (R i).powerset.filter (s ≤ ·.card), ∑ j ∈ I,
                if T ⊆ R j ∧ (R j \ T) ⊆ boolSupp W then
                  (q ^ (R j).card)⁻¹ * bernoulliWeight q W
                else 0 := Finset.sum_le_sum fun W _ => hterm W
        _ = ∑ T ∈ (R i).powerset.filter (s ≤ ·.card), ∑ j ∈ I,
              if T ⊆ R j then
                (q ^ (R j).card)⁻¹ *
                  ∑ W : ι → Bool, (if (R j \ T) ⊆ boolSupp W then bernoulliWeight q W else 0)
              else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hTRj : T ⊆ R j
            · simp only [hTRj, ↓reduceIte, true_and, Finset.mul_sum]
              refine Finset.sum_congr rfl fun W _ => ?_
              split_ifs <;> ring
            · simp only [hTRj, ↓reduceIte, false_and, Finset.sum_const_zero]
    have hstep2 :
        ∑ T ∈ (R i).powerset.filter (s ≤ ·.card), ∑ j ∈ I,
          (if T ⊆ R j then
            (q ^ (R j).card)⁻¹ *
              ∑ W : ι → Bool, (if (R j \ T) ⊆ boolSupp W then bernoulliWeight q W else 0)
          else 0) ≤
        ∑ T ∈ (R i).powerset.filter (s ≤ ·.card), (I.card : ℝ) * ((q * κ) ^ s)⁻¹ := by
      refine Finset.sum_le_sum fun T hT => ?_
      have hTcard : s ≤ T.card := (Finset.mem_filter.mp hT).2
      have hjsum :
          (∑ j ∈ I,
            if T ⊆ R j then
              (q ^ (R j).card)⁻¹ *
                ∑ W : ι → Bool, (if (R j \ T) ⊆ boolSupp W then bernoulliWeight q W else 0)
            else 0) =
          ((I.filter (fun j => T ⊆ R j)).card : ℝ) * (q ^ T.card)⁻¹ := by
        have htermj : ∀ j ∈ I,
            (if T ⊆ R j then
              (q ^ (R j).card)⁻¹ *
                ∑ W : ι → Bool, (if (R j \ T) ⊆ boolSupp W then bernoulliWeight q W else 0)
            else 0) =
            if T ⊆ R j then (q ^ T.card)⁻¹ else 0 := by
          intro j _
          by_cases hTRj : T ⊆ R j
          · simp only [hTRj, ↓reduceIte]
            have hprob : (∑ W : ι → Bool,
                if (R j \ T) ⊆ boolSupp W then bernoulliWeight q W else 0) =
                q ^ (R j \ T).card := by
              have h1 : (∑ W : ι → Bool,
                  if (R j \ T) ⊆ boolSupp W then bernoulliWeight q W else 0) =
                  bernoulliProb q (fun W => (R j \ T) ⊆ boolSupp W) := by
                unfold bernoulliProb
                refine Finset.sum_congr rfl fun W _ => ?_
                split_ifs <;> rfl
              rw [h1]
              exact bernoulliProb_contains_boolSupp q (R j \ T)
            rw [hprob, Finset.card_sdiff_of_subset hTRj]
            have hle : T.card ≤ (R j).card := Finset.card_le_card hTRj
            have hsplit : (R j).card = (R j).card - T.card + T.card :=
              (Nat.sub_add_cancel hle).symm
            conv_lhs => lhs; rw [hsplit, pow_add]
            have hqpow1 : q ^ ((R j).card - T.card) ≠ 0 := pow_ne_zero _ (ne_of_gt hq0)
            field_simp [hqpow1]
          · simp [hTRj]
        calc
          ∑ j ∈ I,
              (if T ⊆ R j then
                (q ^ (R j).card)⁻¹ *
                  ∑ W : ι → Bool, (if (R j \ T) ⊆ boolSupp W then bernoulliWeight q W else 0)
              else 0)
              = ∑ j ∈ I, (if T ⊆ R j then (q ^ T.card)⁻¹ else 0) :=
                Finset.sum_congr rfl htermj
          _ = ∑ j ∈ I.filter (fun j => T ⊆ R j), (q ^ T.card)⁻¹ := by
                rw [Finset.sum_filter]
          _ = ((I.filter (fun j => T ⊆ R j)).card : ℝ) * (q ^ T.card)⁻¹ := by
                simp
      rw [hjsum]
      have hspT : ((I.filter (fun j => T ⊆ R j)).card : ℝ) ≤ (I.card : ℝ) * (κ ^ T.card)⁻¹ := by
        calc
          ((I.filter (fun j => T ⊆ R j)).card : ℝ)
              = ((I.filter (fun j => T ⊆ R j)).card : ℝ) * κ ^ T.card * (κ ^ T.card)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hκ)), mul_one]
          _ ≤ (I.card : ℝ) * (κ ^ T.card)⁻¹ :=
                mul_le_mul_of_nonneg_right (hsp T) (by positivity)
      have hpow_qκ : ((q * κ) ^ T.card)⁻¹ ≤ ((q * κ) ^ s)⁻¹ := by
        exact inv_anti₀ (pow_pos (mul_pos hq0 hκ) s) (pow_le_pow_right₀ hqκ hTcard)
      calc
        ((I.filter (fun j => T ⊆ R j)).card : ℝ) * (q ^ T.card)⁻¹
            ≤ (I.card : ℝ) * (κ ^ T.card)⁻¹ * (q ^ T.card)⁻¹ :=
              mul_le_mul_of_nonneg_right hspT (by positivity)
        _ = (I.card : ℝ) * ((q * κ) ^ T.card)⁻¹ := by
              rw [mul_assoc, ← mul_inv, mul_pow, mul_comm (q ^ T.card) (κ ^ T.card)]
        _ ≤ (I.card : ℝ) * ((q * κ) ^ s)⁻¹ :=
              mul_le_mul_of_nonneg_left hpow_qκ (Nat.cast_nonneg _)
    have hstep2' :
        ∑ T ∈ (R i).powerset.filter (s ≤ ·.card), (I.card : ℝ) * ((q * κ) ^ s)⁻¹ ≤
          (I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s) := by
      have hTcount : (((R i).powerset.filter (s ≤ ·.card)).card : ℝ) ≤ (2 : ℝ) ^ w := by
        have hle : ((R i).powerset.filter (s ≤ ·.card)).card ≤ 2 ^ w := by
          calc
            ((R i).powerset.filter (s ≤ ·.card)).card ≤ (R i).powerset.card :=
              Finset.card_filter_le _ _
            _ = 2 ^ (R i).card := Finset.card_powerset _
            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (hwidth i hi)
        exact_mod_cast hle
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        (((R i).powerset.filter (s ≤ ·.card)).card : ℝ) * ((I.card : ℝ) * ((q * κ) ^ s)⁻¹)
            ≤ (2 : ℝ) ^ w * ((I.card : ℝ) * ((q * κ) ^ s)⁻¹) :=
              mul_le_mul_of_nonneg_right hTcount (by positivity)
        _ = (I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s) := by ring
    exact le_trans hstep1 (le_trans hstep2 hstep2')
  have hsum_inner :
      ∑ i ∈ I, ∑ W : ι → Bool,
        (if BadStep I R s W i then bernoulliWeight q W else 0) *
          ∑ j ∈ I, (if R j ⊆ boolSupp W ∪ R i then (q ^ (R j).card)⁻¹ else 0) ≤
      (I.card : ℝ) * ((I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s)) := by
    calc
      ∑ i ∈ I, ∑ W : ι → Bool,
          (if BadStep I R s W i then bernoulliWeight q W else 0) *
            ∑ j ∈ I, (if R j ⊆ boolSupp W ∪ R i then (q ^ (R j).card)⁻¹ else 0)
          ≤ ∑ _i ∈ I, (I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s) :=
            Finset.sum_le_sum hinner
      _ = (I.card : ℝ) * ((I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s)) := by simp
  calc
    (I.card : ℝ)⁻¹ * ∑ i ∈ I, ∑ W : ι → Bool,
        (if BadStep I R s W i then bernoulliWeight q W else 0) *
          ∑ j ∈ I, (if R j ⊆ boolSupp W ∪ R i then (q ^ (R j).card)⁻¹ else 0)
        ≤ (I.card : ℝ)⁻¹ * ((I.card : ℝ) * ((I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s))) :=
          mul_le_mul_of_nonneg_left hsum_inner (by positivity)
    _ = (I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hIpos), one_mul]

/-- **Single-Round Rao / ALWZ Encoding-Markov Bound (`rao_single_round_encoding_bound`):**
For a nonempty `κ`-spread indexed family `R : I → Finset ι` of sets of size at most `w ≥ 1`,
if `q ∈ (0, 1]` and `4 * M ^ 2 ≤ q * κ` (`1 ≤ M`), then for `s = (w + 1) / 2`, the average over
`i ∈ I` of `Pr_{W ~ Bern(q)}[BadStep I R s W i]` is at most `2 / M ^ s`. -/
theorem rao_single_round_encoding_bound {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (κ q M : ℝ) (w : Nat)
    (hI : I.Nonempty) (hw : 1 ≤ w)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hqκ : 4 * M ^ 2 ≤ q * κ)
    (hwidth : ∀ i ∈ I, (R i).card ≤ w)
    (hsp : IsSpreadFn I R κ) :
    ∑ i ∈ I, bernoulliProb q (fun W => BadStep I R ((w + 1) / 2) W i) ≤
      2 * (I.card : ℝ) / M ^ ((w + 1) / 2) := by
  classical
  let s : Nat := (w + 1) / 2
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hws : w ≤ 2 * s := by dsimp [s]; omega
  have h1qκ : 1 ≤ q * κ := by
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    linarith
  have hIpos : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  let δ : ℝ := (M ^ s)⁻¹
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hδpos : 0 < δ := inv_pos.mpr (pow_pos hMpos s)
  have hEbad :
      ∑ z : ι → Bool, raoBadMassAt I R q (BadStep I R s) z * raoWeightedDeg I R q z ≤
        (I.card : ℝ) * δ ^ 2 := by
    have hpow2 : (2 : ℝ) ^ w ≤ (4 : ℝ) ^ s := by
      calc
        (2 : ℝ) ^ w ≤ (2 : ℝ) ^ (2 * s) := pow_le_pow_right₀ (by norm_num) hws
        _ = ((2 : ℝ) ^ 2) ^ s := by rw [pow_mul]
        _ = (4 : ℝ) ^ s := by norm_num
    have hpow_qκ : (4 * M ^ 2) ^ s ≤ (q * κ) ^ s :=
      pow_le_pow_left₀ (by positivity) hqκ s
    have hqκ_pos : 0 < (q * κ) ^ s := pow_pos (mul_pos hq0 hκ) s
    have hM2_pos : 0 < (4 * M ^ 2) ^ s := by positivity
    have hfrac : (2 : ℝ) ^ w / (q * κ) ^ s ≤ δ ^ 2 := by
      calc
        (2 : ℝ) ^ w / (q * κ) ^ s ≤ (4 : ℝ) ^ s / (4 * M ^ 2) ^ s :=
          div_le_div₀ (by positivity) hpow2 hM2_pos hpow_qκ
        _ = (4 : ℝ) ^ s / ((4 : ℝ) ^ s * (M ^ s) ^ 2) := by
          rw [mul_pow, ← pow_mul, mul_comm 2 s, pow_mul]
        _ = ((M ^ s) ^ 2)⁻¹ := by
          have h4s : (4 : ℝ) ^ s ≠ 0 := by positivity
          field_simp [h4s]
        _ = δ ^ 2 := by rw [inv_pow]
    calc
      ∑ z : ι → Bool, raoBadMassAt I R q (BadStep I R s) z * raoWeightedDeg I R q z
          ≤ (I.card : ℝ) * ((2 : ℝ) ^ w / (q * κ) ^ s) :=
            rao_bad_expectation_bound I R κ q w s hq0 hq1 hκ h1qκ hwidth hsp
      _ ≤ (I.card : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_left hfrac (le_of_lt hIpos)
  let Small : Finset (ι → Bool) :=
    Finset.univ.filter (fun z => raoWeightedDeg I R q z ≤ δ * (I.card : ℝ))
  let Large : Finset (ι → Bool) :=
    Finset.univ.filter (fun z => ¬ (raoWeightedDeg I R q z ≤ δ * (I.card : ℝ)))
  have hsplit_sum :
      ∑ z : ι → Bool, raoBadMassAt I R q (BadStep I R s) z =
        ∑ z ∈ Small, raoBadMassAt I R q (BadStep I R s) z +
        ∑ z ∈ Large, raoBadMassAt I R q (BadStep I R s) z := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z => raoWeightedDeg I R q z ≤ δ * (I.card : ℝ))]
  have hSmall : ∑ z ∈ Small, raoBadMassAt I R q (BadStep I R s) z ≤ δ := by
    have hterm : ∀ z ∈ Small,
        raoBadMassAt I R q (BadStep I R s) z ≤ δ * bernoulliWeight q z := by
      intro z hz
      have hdeg : raoWeightedDeg I R q z ≤ δ * (I.card : ℝ) := (Finset.mem_filter.mp hz).2
      have hw_nn : 0 ≤ bernoulliWeight q z := bernoulliWeight_nonneg (le_of_lt hq0) hq1 z
      calc
        raoBadMassAt I R q (BadStep I R s) z
            ≤ (I.card : ℝ)⁻¹ * raoWeightedDeg I R q z * bernoulliWeight q z :=
              raoBadMassAt_le_P I R hq0 hq1 (BadStep I R s) z
        _ ≤ (I.card : ℝ)⁻¹ * (δ * (I.card : ℝ)) * bernoulliWeight q z := by
          gcongr
        _ = δ * bernoulliWeight q z := by
          have hIne : (I.card : ℝ) ≠ 0 := ne_of_gt hIpos
          field_simp [hIne]
    calc
      ∑ z ∈ Small, raoBadMassAt I R q (BadStep I R s) z
          ≤ ∑ z ∈ Small, δ * bernoulliWeight q z := Finset.sum_le_sum hterm
      _ ≤ ∑ z : ι → Bool, δ * bernoulliWeight q z := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Small) fun z _ _ => ?_
          exact mul_nonneg (le_of_lt hδpos) (bernoulliWeight_nonneg (le_of_lt hq0) hq1 z)
      _ = δ := by rw [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  have hLarge : ∑ z ∈ Large, raoBadMassAt I R q (BadStep I R s) z ≤ δ := by
    have hδI_pos : 0 < δ * (I.card : ℝ) := mul_pos hδpos hIpos
    have hterm : ∀ z ∈ Large,
        raoBadMassAt I R q (BadStep I R s) z ≤
          (raoBadMassAt I R q (BadStep I R s) z * raoWeightedDeg I R q z) / (δ * (I.card : ℝ)) := by
      intro z hz
      have hgt : δ * (I.card : ℝ) < raoWeightedDeg I R q z := by
        simpa [Large] using (Finset.mem_filter.mp hz).2
      have hbm : 0 ≤ raoBadMassAt I R q (BadStep I R s) z :=
        raoBadMassAt_nonneg I R (le_of_lt hq0) hq1 (BadStep I R s) z
      rw [le_div_iff₀ hδI_pos]
      exact mul_le_mul_of_nonneg_left (le_of_lt hgt) hbm
    calc
      ∑ z ∈ Large, raoBadMassAt I R q (BadStep I R s) z
          ≤ ∑ z ∈ Large,
              (raoBadMassAt I R q (BadStep I R s) z * raoWeightedDeg I R q z) /
                (δ * (I.card : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ ∑ z : ι → Bool,
              (raoBadMassAt I R q (BadStep I R s) z * raoWeightedDeg I R q z) /
                (δ * (I.card : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Large) fun z _ _ => ?_
          exact div_nonneg
            (mul_nonneg (raoBadMassAt_nonneg I R (le_of_lt hq0) hq1 _ z)
              (raoWeightedDeg_nonneg I R (le_of_lt hq0) z))
            (le_of_lt hδI_pos)
      _ = (∑ z : ι → Bool, raoBadMassAt I R q (BadStep I R s) z * raoWeightedDeg I R q z) /
            (δ * (I.card : ℝ)) := by rw [← Finset.sum_div]
      _ ≤ ((I.card : ℝ) * δ ^ 2) / (δ * (I.card : ℝ)) :=
          div_le_div_of_nonneg_right hEbad (le_of_lt hδI_pos)
      _ = δ := by
          have hIne : (I.card : ℝ) ≠ 0 := ne_of_gt hIpos
          have hδne : δ ≠ 0 := ne_of_gt hδpos
          field_simp [hIne, hδne]
  have hsum_bad :
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, bernoulliProb q (fun W => BadStep I R s W i) ≤ 2 * δ := by
    rw [← sum_raoBadMassAt I R q (BadStep I R s), hsplit_sum]
    linarith
  have hfinal : ∑ i ∈ I, bernoulliProb q (fun W => BadStep I R s W i) ≤ (I.card : ℝ) * (2 * δ) := by
    calc
      ∑ i ∈ I, bernoulliProb q (fun W => BadStep I R s W i)
          = (I.card : ℝ) * ((I.card : ℝ)⁻¹ * ∑ i ∈ I, bernoulliProb q (fun W => BadStep I R s W i)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hIpos), one_mul]
      _ ≤ (I.card : ℝ) * (2 * δ) := mul_le_mul_of_nonneg_left hsum_bad (le_of_lt hIpos)
  simpa [s, δ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hfinal

/-- Finite-set version of `rao_single_round_encoding_bound` directly on a `κ`-spread `Finset`
family `F : Finset (Finset ι)`. -/
theorem rao_single_round_encoding_bound_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (κ q M : ℝ) (w : Nat)
    (hF : F.Nonempty) (hw : 1 ≤ w)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hqκ : 4 * M ^ 2 ≤ q * κ)
    (hwidth : ∀ S ∈ F, S.card ≤ w)
    (hsp : IsSpread F κ) :
    ∑ S ∈ F, bernoulliProb q (fun W => BadStep F id ((w + 1) / 2) W S) ≤
      2 * (F.card : ℝ) / M ^ ((w + 1) / 2) :=
  rao_single_round_encoding_bound F id κ q M w hF hw hq0 hq1 hκ hM hqκ hwidth
    ((isSpread_iff_isSpreadFn F κ).mp hsp)

/-- Markov concentration corollary for one round with threshold `M = 32` (`4096 ≤ q * κ`):
the probability over `W ~ Bern(q)` that fewer than `(1 - 8 ^ (-s)) * |I|` indices succeed drops
to at most `(1 / 2) ^ s`, and whenever `W` succeeds, the shrinking witness map preserves
spreadness at `(1 - 8 ^ (-s)) * κ` while halving the width bound `w ↦ w / 2`. -/
theorem rao_single_round_goodW_prob {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (κ q : ℝ) (w : Nat)
    (hI : I.Nonempty) (hw : 1 ≤ w)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hκ : 0 < κ) (hqκ : 4096 ≤ q * κ)
    (hwidth : ∀ i ∈ I, (R i).card ≤ w)
    (hsp : IsSpreadFn I R κ) :
    let s := (w + 1) / 2
    bernoulliProb q (fun W =>
        ((I.filter (fun i => ¬ BadStep I R s W i)).card : ℝ) <
          (1 - (1 / 8 : ℝ) ^ s) * (I.card : ℝ)) ≤
      (1 / 2 : ℝ) ^ s := by
  classical
  intro s
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hIpos : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hbound : ∑ i ∈ I, bernoulliProb q (fun W => BadStep I R s W i) ≤
      2 * (I.card : ℝ) / (32 : ℝ) ^ s :=
    rao_single_round_encoding_bound I R κ q 32 w hI hw hq0 hq1 hκ (by norm_num)
      (by linarith) hwidth hsp
  let BadW (W : ι → Bool) : Prop :=
    ((I.filter (fun i => ¬ BadStep I R s W i)).card : ℝ) <
      (1 - (1 / 8 : ℝ) ^ s) * (I.card : ℝ)
  have hswap :
      ∑ i ∈ I, bernoulliProb q (fun W => BadStep I R s W i) =
        ∑ W : ι → Bool, bernoulliWeight q W *
          ((I.filter (fun i => BadStep I R s W i)).card : ℝ) := by
    unfold bernoulliProb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    have hdec : (∑ i ∈ I, @ite ℝ (BadStep I R s W i)
          (Classical.propDecidable (BadStep I R s W i)) (bernoulliWeight q W) 0) =
        ∑ i ∈ I, if BadStep I R s W i then bernoulliWeight q W else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    have hcount :
        (∑ i ∈ I, if BadStep I R s W i then bernoulliWeight q W else 0) =
          bernoulliWeight q W * ((I.filter (fun i => BadStep I R s W i)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact hdec.trans hcount
  have hmarkov :
      bernoulliProb q BadW * ((1 / 8 : ℝ) ^ s * (I.card : ℝ)) ≤
        ∑ i ∈ I, bernoulliProb q (fun W => BadStep I R s W i) := by
    rw [hswap]
    unfold bernoulliProb
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun W _ => ?_
    have hw_nn : 0 ≤ bernoulliWeight q W := bernoulliWeight_nonneg (le_of_lt hq0) hq1 W
    by_cases hBW : BadW W
    · simp only [hBW, ↓reduceIte]
      have hsplit_card :
          ((I.filter (fun i => BadStep I R s W i)).card : ℝ) +
            ((I.filter (fun i => ¬ BadStep I R s W i)).card : ℝ) = (I.card : ℝ) := by
        exact_mod_cast Finset.card_filter_add_card_filter_not
          (s := I) (p := fun i => BadStep I R s W i)
      have hbad_lt : (1 / 8 : ℝ) ^ s * (I.card : ℝ) <
          ((I.filter (fun i => BadStep I R s W i)).card : ℝ) := by
        have : ((I.filter (fun i => ¬ BadStep I R s W i)).card : ℝ) <
            (1 - (1 / 8 : ℝ) ^ s) * (I.card : ℝ) := hBW
        linarith
      exact mul_le_mul_of_nonneg_left (le_of_lt hbad_lt) hw_nn
    · simp only [hBW, ↓reduceIte, zero_mul]
      exact mul_nonneg hw_nn (Nat.cast_nonneg _)
  have hdenom_pos : 0 < (1 / 8 : ℝ) ^ s * (I.card : ℝ) := by positivity
  have hdiv : bernoulliProb q BadW ≤ (2 * (I.card : ℝ) / (32 : ℝ) ^ s) /
      ((1 / 8 : ℝ) ^ s * (I.card : ℝ)) :=
    (le_div_iff₀ hdenom_pos).mpr (le_trans hmarkov hbound)
  have hsimp : (2 * (I.card : ℝ) / (32 : ℝ) ^ s) / ((1 / 8 : ℝ) ^ s * (I.card : ℝ)) =
      2 * (1 / 4 : ℝ) ^ s := by
    have hIne : (I.card : ℝ) ≠ 0 := ne_of_gt hIpos
    have h32 : (32 : ℝ) ^ s = (8 : ℝ) ^ s * (4 : ℝ) ^ s := by
      rw [← mul_pow]; norm_num
    rw [h32, one_div_pow, one_div_pow]
    field_simp [hIne]
  have hpow_cmp : 2 * (1 / 4 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ s := by
    have h2s : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs1
    have hpos4 : 0 < (4 : ℝ) ^ s := by positivity
    rw [one_div_pow, one_div_pow, mul_one_div, div_le_div_iff₀ hpos4 (by positivity)]
    have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by rw [← mul_pow]; norm_num
    rw [h4]
    nlinarith
  exact le_trans hdiv (le_trans (le_of_eq hsimp) hpow_cmp)

/-- Extraction of the next-round `(1 - 8 ^ (-s)) * κ`-spread indexed family `(I', R')` from a
good Boolean subset `W` in `rao_single_round_goodW_prob`: every `i ∈ I'` satisfies `R' i ⊆ R i`,
`(R' i).card ≤ w / 2`, and `∃ j ∈ I, R j ⊆ R' i ∪ boolSupp W`. -/
theorem rao_single_round_goodW_witness {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (κ : ℝ) (w : Nat) (W : ι → Bool)
    (hI : I.Nonempty) (hw : 1 ≤ w) (hκ : 0 ≤ κ)
    (hsp : IsSpreadFn I R κ)
    (hgood : (1 - (1 / 8 : ℝ) ^ ((w + 1) / 2)) * (I.card : ℝ) ≤
      ((I.filter (fun i => ¬ BadStep I R ((w + 1) / 2) W i)).card : ℝ)) :
    let s := (w + 1) / 2
    let I' := I.filter (fun i => ¬ BadStep I R s W i)
    ∃ R' : β → Finset ι,
      I'.Nonempty ∧
      (∀ i ∈ I', R' i ⊆ R i) ∧
      (∀ i ∈ I', (R' i).card ≤ w / 2) ∧
      (∀ i ∈ I', ∃ j ∈ I, R j ⊆ R' i ∪ boolSupp W) ∧
      IsSpreadFn I' R' ((1 - (1 / 8 : ℝ) ^ s) * κ) := by
  classical
  intro s I'
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hpow8_le : (1 / 8 : ℝ) ^ s ≤ 1 / 8 := by
    calc
      (1 / 8 : ℝ) ^ s ≤ (1 / 8 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
      _ = 1 / 8 := pow_one _
  have hIpos : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hI'pos : 0 < (I'.card : ℝ) := by
    have h78 : (7 / 8 : ℝ) ≤ 1 - (1 / 8 : ℝ) ^ s := by linarith
    have hmul : (7 / 8 : ℝ) * (I.card : ℝ) ≤ (1 - (1 / 8 : ℝ) ^ s) * (I.card : ℝ) :=
      mul_le_mul_of_nonneg_right h78 (le_of_lt hIpos)
    linarith
  have hI'ne : I'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hI'pos)
  have hchoose : ∀ i, i ∈ I' → ∃ j ∈ I, R j ⊆ boolSupp W ∪ R i ∧ (R j \ boolSupp W).card < s := by
    intro i hi
    have hnot : ¬ BadStep I R s W i := (Finset.mem_filter.mp hi).2
    unfold BadStep at hnot
    push Not at hnot
    exact hnot
  let witnessJ (i : β) : β :=
    if hi : i ∈ I' then Classical.choose (hchoose i hi) else i
  let R' (i : β) : Finset ι :=
    if hi : i ∈ I' then R (witnessJ i) \ boolSupp W else ∅
  refine ⟨R', hI'ne, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [R', hi, ↓reduceDIte]
    have hj := Classical.choose_spec (hchoose i hi)
    have hsub : R (witnessJ i) ⊆ boolSupp W ∪ R i := by
      simpa [witnessJ, hi] using hj.2.1
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hsub hx'.1) with hW | hRi
    · exact False.elim (hx'.2 hW)
    · exact hRi
  · intro i hi
    simp only [R', hi, ↓reduceDIte]
    have hj := Classical.choose_spec (hchoose i hi)
    have hlt : (R (witnessJ i) \ boolSupp W).card < s := by
      simpa [witnessJ, hi] using hj.2.2
    dsimp [s] at hlt
    omega
  · intro i hi
    have hj := Classical.choose_spec (hchoose i hi)
    refine ⟨witnessJ i, ?_, ?_⟩
    · simpa [witnessJ, hi] using hj.1
    · simp only [R', hi, ↓reduceDIte]
      intro x hx
      by_cases hxW : x ∈ boolSupp W
      · exact Finset.mem_union_right _ hxW
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)
  · refine isSpreadFn_subset_drop (Finset.filter_subset _ I) (by positivity) ?_ hκ hgood ?_ hsp
    · exact le_trans hpow8_le (by norm_num)
    · intro i hi
      simp only [R', hi, ↓reduceDIte]
      have hj := Classical.choose_spec (hchoose i hi)
      have hsub : R (witnessJ i) ⊆ boolSupp W ∪ R i := by
        simpa [witnessJ, hi] using hj.2.1
      intro x hx
      have hx' := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp (hsub hx'.1) with hW | hRi
      · exact False.elim (hx'.2 hW)
      · exact hRi

end PNP.ALWZSpreadDistributionCore

