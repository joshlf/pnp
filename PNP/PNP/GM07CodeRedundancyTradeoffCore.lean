/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GM07SuccinctCellProbeCore
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Sum

/-!
# Gál–Miltersen (2007) Code & Prefix-Sum Redundancy–Query Lower-Bound Engine

This module proves the core combinatorial lower-bound engines and matching upper-bound
constructions from:
- Anna Gál and Peter Bro Miltersen, *The cell probe complexity of succinct data structures*,
  Theoretical Computer Science 379(3):405–417, 2007, `doi:10.1016/j.tcs.2007.02.047`.

## Contents

1. **Hypergeometric / Subset-Incidence Double Counting (`exists_unfixed_subset_bad_sum_le`):**
   - Pure `Nat` proof via the binomial identity `s · C(s - 1, d - 1) = d · C(s, d)` that for any
     family `ℱ` of inputs and any adaptive query map probing at most `t` of `s` cells per query,
     there exists an unfixed subset `U ⊆ Fin s` of size `d` whose average incidence against
     probed cell sets is at most `N · t · d / s`.
2. **Adaptive Publishing / Compression Master Lemma (`gm07_adaptive_publishing_card_bound`):**
   - For any code target with agreement threshold `M ≤ N` (`B = N - M + 1`), any subfamily `ℱ`
     solved by `t`-probe adaptive trees on `s` cells of alphabet `W`, and any `d ≤ s` with
     `2 · N · t · d ≤ s · B`, proves `|ℱ| · |W|^d ≤ 2 · |W|^s`.
   - Unifies the **non-systematic** lower bound (`gm07_nonsystematic_ecc_pow_bound`,
     `|W|^d ≤ 2^{r + 1}`) and the **systematic** lower bound (`gm07_systematic_ecc_pow_bound`,
     `|W|^d ≤ 2 · |Aux|`, plus `FullSystematicDS` corollary).
3. **Monte Carlo Randomized Cell-Probe Engine (`gm07_randomized_ecc_pow_bound`):**
   - Extends the adaptive publishing argument via Yao averaging to any finite randomized
     cell-probe ensemble with worst-case error `≤ 1 / 16` per `(x, q)` on codes with `4 · M ≤ N`,
     yielding `|D| · |W|^d ≤ 4 · |W|^s` (and `|W|^d ≤ 2^{r + 2}` under `r`-bit redundancy).
4. **Systematic Prefix-Sum / Prefix-Parity / Bit-Vector Rank Engine & Tight Upper Bounds:**
   - Block-partition partial-simulation lower bound (`gm07_systematic_prefixSum_pow_bound`):
     any adaptive `t`-probe systematic data structure for `PrefixSum` over `ZMod m` (`m ≥ 2`,
     `t ≥ 1`) satisfies `m ^ ⌈⌊n / (8 t)⌋ / 2⌉ ≤ 2 · |Aux|`.
   - Reductions to `Bool`-valued `PrefixParity` and integer `BitRank`.
   - Constructive block-checkpoint systematic upper bounds (`prefixSum_systematic_upper_bound`,
     `prefixParity_systematic_upper_bound`, `bitRank_systematic_upper_bound`) matching the lower
     bound up to constant factors, and the non-systematic zero-redundancy `1`-probe upper bound
     (`prefixSum_nonsystematic_zero_redundancy`).
-/

namespace PNP.GM07CodeRedundancyTradeoffCore

open scoped BigOperators
open PNP.GM07SuccinctCellProbeCore

/-! ### Section 1: Subset-Incidence Double Counting -/

/-- The number of `d`-element subsets of `Fin s` containing a fixed element `i : Fin s` is
`Nat.choose (s - 1) (d - 1)` whenever `1 ≤ d`. -/
theorem card_powersetCard_mem {s d : Nat} (hd : 1 ≤ d) (i : Fin s) :
    ((Finset.univ : Finset (Fin s)).powersetCard d |>.filter (fun U => i ∈ U)).card =
      Nat.choose (s - 1) (d - 1) := by
  have hbij :
      ((Finset.univ : Finset (Fin s)).powersetCard d |>.filter (fun U => i ∈ U)).card =
      ((Finset.univ : Finset (Fin s)).erase i |>.powersetCard (d - 1)).card := by
    refine Finset.card_bij (fun U _ => U.erase i) ?_ ?_ ?_
    · intro U hU
      have hUmem := (Finset.mem_filter.1 hU)
      have hUcard : U.card = d := (Finset.mem_powersetCard.1 hUmem.1).2
      have hiU : i ∈ U := hUmem.2
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hiU, hUcard]
    · intro U₁ hU₁ U₂ hU₂ heq
      have hi₁ : i ∈ U₁ := (Finset.mem_filter.1 hU₁).2
      have hi₂ : i ∈ U₂ := (Finset.mem_filter.1 hU₂).2
      have h1 := Finset.insert_erase hi₁
      have h2 := Finset.insert_erase hi₂
      rw [← h1, ← h2, heq]
    · intro V hV
      have hV' := Finset.mem_powersetCard.1 hV
      have hiV : i ∉ V := fun hi => (Finset.mem_erase.1 (hV'.1 hi)).1 rfl
      refine ⟨insert i V, ?_, Finset.erase_insert hiV⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i V⟩
      rw [Finset.card_insert_of_notMem hiV, hV'.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Exact binomial absorption identity `s * choose (s - 1) (d - 1) = d * choose s d` for
`1 ≤ d` and `1 ≤ s`. -/
theorem mul_choose_pred_eq {s d : Nat} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    s * Nat.choose (s - 1) (d - 1) = d * Nat.choose s d := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq s' d'

/-- For any set `P : Finset (Fin s)` of size at most `t` and any `1 ≤ d ≤ s`, the number of
`d`-element subsets `U ⊆ Fin s` intersecting `P` satisfies
`s * |{U | ¬ Disjoint P U}| ≤ t * d * Nat.choose s d`. -/
theorem mul_card_powersetCard_not_disjoint_le {s d t : Nat} (hd : 1 ≤ d) (hds : d ≤ s)
    (P : Finset (Fin s)) (hP : P.card ≤ t) :
    s * ((Finset.univ : Finset (Fin s)).powersetCard d |>.filter
      (fun U => ¬ Disjoint P U)).card ≤ t * d * Nat.choose s d := by
  have hs : 1 ≤ s := le_trans hd hds
  have hsub :
      ((Finset.univ : Finset (Fin s)).powersetCard d |>.filter (fun U => ¬ Disjoint P U)) ⊆
      P.biUnion (fun i =>
        (Finset.univ : Finset (Fin s)).powersetCard d |>.filter (fun U => i ∈ U)) := by
    intro U hU
    rw [Finset.mem_filter] at hU
    rw [Finset.not_disjoint_iff] at hU
    obtain ⟨i, hiP, hiU⟩ := hU.2
    exact Finset.mem_biUnion.2 ⟨i, hiP, Finset.mem_filter.2 ⟨hU.1, hiU⟩⟩
  have hcard :
      ((Finset.univ : Finset (Fin s)).powersetCard d |>.filter (fun U => ¬ Disjoint P U)).card ≤
      t * Nat.choose (s - 1) (d - 1) := by
    calc ((Finset.univ : Finset (Fin s)).powersetCard d |>.filter (fun U => ¬ Disjoint P U)).card
        ≤ (P.biUnion (fun i =>
            (Finset.univ : Finset (Fin s)).powersetCard d |>.filter (fun U => i ∈ U))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ P, ((Finset.univ : Finset (Fin s)).powersetCard d |>.filter (fun U => i ∈ U)).card :=
          Finset.card_biUnion_le
      _ = ∑ _i ∈ P, Nat.choose (s - 1) (d - 1) := by
          refine Finset.sum_congr rfl fun i _ => card_powersetCard_mem hd i
      _ = P.card * Nat.choose (s - 1) (d - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ t * Nat.choose (s - 1) (d - 1) := Nat.mul_le_mul_right _ hP
  calc s * ((Finset.univ : Finset (Fin s)).powersetCard d |>.filter (fun U => ¬ Disjoint P U)).card
      ≤ s * (t * Nat.choose (s - 1) (d - 1)) := Nat.mul_le_mul_left s hcard
    _ = t * (s * Nat.choose (s - 1) (d - 1)) := by ring
    _ = t * (d * Nat.choose s d) := by rw [mul_choose_pred_eq hs hd]
    _ = t * d * Nat.choose s d := by ring

/-- Pigeonhole on a finite sum: if `∑ a ∈ S, f a ≤ S.card * B` and `S` is nonempty, then some
`a ∈ S` satisfies `f a ≤ B`. -/
theorem exists_le_of_sum_le_card_mul {α : Type} (S : Finset α) (f : α → Nat) (B : Nat)
    (hne : S.Nonempty) (hsum : ∑ a ∈ S, f a ≤ S.card * B) :
    ∃ a ∈ S, f a ≤ B := by
  by_contra hall
  push Not at hall
  have hlt : S.card * B < ∑ a ∈ S, f a := by
    calc S.card * B = ∑ _a ∈ S, B := by rw [Finset.sum_const, smul_eq_mul]
      _ < ∑ a ∈ S, f a := Finset.sum_lt_sum_of_nonempty hne (fun a ha => hall a ha)
  omega

/-- Pigeonhole on a finite sum (upper direction): if `B * S.card ≤ ∑ a ∈ S, f a` and `S` is
nonempty, then some `a ∈ S` satisfies `B ≤ f a`. -/
theorem exists_ge_of_mul_card_le_sum {α : Type} (S : Finset α) (f : α → Nat) (B : Nat)
    (hne : S.Nonempty) (hsum : S.card * B ≤ ∑ a ∈ S, f a) :
    ∃ a ∈ S, B ≤ f a := by
  by_contra hall
  push Not at hall
  have hlt : ∑ a ∈ S, f a < S.card * B := by
    calc ∑ a ∈ S, f a < ∑ _a ∈ S, B := Finset.sum_lt_sum_of_nonempty hne (fun a ha => hall a ha)
      _ = S.card * B := by rw [Finset.sum_const, smul_eq_mul]
  omega

/-- **Unfixed-Subset Double-Counting Lemma:** Given a finite set `ℱ` of inputs, a finite query
set `Q`, a probed-cell map `P : X → Q → Finset (Fin s)` of size `≤ t`, and `1 ≤ d ≤ s`, there
exists an unfixed subset `U ⊆ Fin s` of size `d` such that
`s * ∑ x ∈ ℱ, |{q : Q | ¬ Disjoint (P x q) U}| ≤ ℱ.card * |Q| * t * d`. -/
theorem exists_unfixed_subset_bad_sum_le {X Q : Type} [Fintype Q] {s d t : Nat}
    (hd : 1 ≤ d) (hds : d ≤ s) (ℱ : Finset X) (P : X → Q → Finset (Fin s))
    (hP : ∀ (x : X) (q : Q), (P x q).card ≤ t) :
    ∃ U : Finset (Fin s), U.card = d ∧
      s * ∑ x ∈ ℱ, (Finset.univ.filter (fun q : Q => ¬ Disjoint (P x q) U)).card ≤
        ℱ.card * Fintype.card Q * t * d := by
  let 𝒰 : Finset (Finset (Fin s)) := (Finset.univ : Finset (Fin s)).powersetCard d
  have h𝒰_card : 𝒰.card = Nat.choose s d := by
    simp [𝒰, Finset.card_powersetCard]
  have h𝒰_ne : 𝒰.Nonempty := Finset.card_pos.1 (by rw [h𝒰_card]; exact Nat.choose_pos hds)
  have htot :
      ∑ U ∈ 𝒰, (s * ∑ x ∈ ℱ, (Finset.univ.filter (fun q : Q => ¬ Disjoint (P x q) U)).card) ≤
      𝒰.card * (ℱ.card * Fintype.card Q * t * d) := by
    have hswap :
        ∑ U ∈ 𝒰, (s * ∑ x ∈ ℱ, (Finset.univ.filter (fun q : Q => ¬ Disjoint (P x q) U)).card) =
        ∑ x ∈ ℱ, ∑ q : Q,
          s * (𝒰.filter (fun U => ¬ Disjoint (P x q) U)).card := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner :
          ∑ U ∈ 𝒰, (Finset.univ.filter (fun q : Q => ¬ Disjoint (P x q) U)).card =
          ∑ q : Q, (𝒰.filter (fun U => ¬ Disjoint (P x q) U)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hinner, Finset.mul_sum]
    rw [hswap]
    calc ∑ x ∈ ℱ, ∑ q : Q, s * (𝒰.filter (fun U => ¬ Disjoint (P x q) U)).card
        ≤ ∑ _x ∈ ℱ, ∑ _q : Q, (t * d * Nat.choose s d) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun q _ => ?_
          exact mul_card_powersetCard_not_disjoint_le hd hds (P x q) (hP x q)
      _ = ℱ.card * (Fintype.card Q * (t * d * Nat.choose s d)) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = 𝒰.card * (ℱ.card * Fintype.card Q * t * d) := by
          rw [h𝒰_card]; ring
  obtain ⟨U, hUmem, hUle⟩ := exists_le_of_sum_le_card_mul 𝒰 _ _ h𝒰_ne htot
  exact ⟨U, (Finset.mem_powersetCard.1 hUmem).2, hUle⟩

/-! ### Section 2: Adaptive Publishing / Compression Master Lemma -/

/-- Cardinality of functions from `{i : Fin s // i ∉ U}` into `W` equals `|W| ^ (s - U.card)`. -/
theorem card_outside_fun {s : Nat} {W : Type} [Fintype W] (U : Finset (Fin s)) :
    Fintype.card ({i : Fin s // i ∉ U} → W) = Fintype.card W ^ (s - U.card) := by
  have hsub : Fintype.card {i : Fin s // i ∉ U} = s - U.card := by
    have hcomp : (Finset.univ.filter (fun i : Fin s => i ∉ U)).card = s - U.card := by
      have h1 : Finset.univ.filter (fun i : Fin s => i ∉ U) = Finset.univ \ U := by
        ext i; simp
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    simpa [Fintype.card_subtype] using hcomp
  rw [Fintype.card_fun, hsub]

/-- **Master Adaptive Publishing / Compression Lemma:**
Let `ℱ ⊆ D` be any finite set of inputs whose answers to `target : D → Q → A` (having agreement
threshold `M ≤ |Q|`, with distance slack `B := |Q| - M + 1`) are computed by depth-`≤ t` adaptive
cell-probe trees over `s` cells of alphabet `W` via an encoding `enc : D → (Fin s → W)`.
Then for every `d ≤ s` satisfying `2 * |Q| * t * d ≤ s * B`,
`ℱ.card * |W|^d ≤ 2 * |W|^s`. -/
theorem gm07_adaptive_publishing_card_bound
    {D Q A W : Type} [Fintype Q] [DecidableEq A] [Fintype W]
    {s t M d : Nat} {target : D → Q → A}
    (hM : HasAgreementThreshold target M) (hMN : M ≤ Fintype.card Q)
    (ℱ : Finset D) (enc : D → (Fin s → W)) (query : Q → CellProbeTree s W A)
    (hdepth : ∀ q : Q, (query q).HasDepthLe t)
    (hcorr : ∀ x ∈ ℱ, ∀ q : Q, (query q).eval (enc x) = target x q)
    (hds : d ≤ s) (hcond : 2 * Fintype.card Q * t * d ≤ s * (Fintype.card Q - M + 1)) :
    ℱ.card * Fintype.card W ^ d ≤ 2 * Fintype.card W ^ s := by
  let N := Fintype.card Q
  let B := N - M + 1
  by_cases hd0 : d = 0
  · subst hd0
    rw [pow_zero, mul_one]
    have hinj : Function.Injective (fun x : ℱ => enc x.1) := by
      intro x₁ x₂ heq
      dsimp only at heq
      apply Subtype.ext
      apply hM x₁.1 x₂.1
      have hall : Finset.univ.filter (fun q : Q => target x₁.1 q = target x₂.1 q) = Finset.univ := by
        ext q
        simp [← hcorr x₁.1 x₁.2 q, ← hcorr x₂.1 x₂.2 q, heq]
      rw [hall, Finset.card_univ]
      exact hMN
    have hcard : ℱ.card ≤ Fintype.card W ^ s := by
      have h := Fintype.card_le_of_injective (fun x : ℱ => enc x.1) hinj
      simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using h
    omega
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hs1 : 1 ≤ s := le_trans hd1 hds
    have hB1 : 1 ≤ B := Nat.succ_pos _
    obtain ⟨U, hUcard, hUsum⟩ := exists_unfixed_subset_bad_sum_le hd1 hds ℱ
      (fun x q => (query q).probedCells (enc x))
      (fun x q => CellProbeTree.probedCells_card_le (hdepth q) (enc x))
    let badCnt : D → Nat := fun x =>
      (Finset.univ.filter (fun q : Q => ¬ Disjoint ((query q).probedCells (enc x)) U)).card
    let ℱ' : Finset D := ℱ.filter (fun x => badCnt x ≤ N - M)
    -- Step 1: Markov bound `ℱ.card ≤ 2 * ℱ'.card`.
    have hmarkov : ℱ.card ≤ 2 * ℱ'.card := by
      classical
      have hdiff : B * (ℱ \ ℱ').card ≤ ∑ x ∈ ℱ, badCnt x := by
        calc B * (ℱ \ ℱ').card
            = ∑ _x ∈ ℱ \ ℱ', B := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ ℱ \ ℱ', badCnt x := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hx1 := (Finset.mem_sdiff.1 hx).1
              have hx2 := (Finset.mem_sdiff.1 hx).2
              have hnot : ¬ (badCnt x ≤ N - M) := fun hle =>
                hx2 (Finset.mem_filter.2 ⟨hx1, hle⟩)
              omega
          _ ≤ ∑ x ∈ ℱ, badCnt x :=
              Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
      have hcard_sdiff : (ℱ \ ℱ').card = ℱ.card - ℱ'.card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      have hmul : 2 * (s * B) * (ℱ.card - ℱ'.card) ≤ (s * B) * ℱ.card := by
        calc 2 * (s * B) * (ℱ.card - ℱ'.card)
            = 2 * (s * (B * (ℱ \ ℱ').card)) := by rw [hcard_sdiff]; ring
          _ ≤ 2 * (s * ∑ x ∈ ℱ, badCnt x) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left s hdiff)
          _ ≤ 2 * (ℱ.card * N * t * d) := Nat.mul_le_mul_left 2 hUsum
          _ = (2 * N * t * d) * ℱ.card := by ring
          _ ≤ (s * B) * ℱ.card := Nat.mul_le_mul_right ℱ.card hcond
      have hsB_pos : 0 < s * B := Nat.mul_pos hs1 hB1
      have hcancel : 2 * (ℱ.card - ℱ'.card) ≤ ℱ.card := by
        have h' : (s * B) * (2 * (ℱ.card - ℱ'.card)) ≤ (s * B) * ℱ.card := by
          calc (s * B) * (2 * (ℱ.card - ℱ'.card))
              = 2 * (s * B) * (ℱ.card - ℱ'.card) := by ring
            _ ≤ (s * B) * ℱ.card := hmul
        exact Nat.le_of_mul_le_mul_left h' hsB_pos
      have hle' : ℱ'.card ≤ ℱ.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    -- Step 2: Restriction `x ↦ restrictOutside U (enc x)` is injective on `ℱ'`.
    have hinj : Function.Injective (fun x : ℱ' => restrictOutside U (enc x.1)) := by
      intro x₁ x₂ heq
      apply Subtype.ext
      have hx₁ℱ : x₁.1 ∈ ℱ := (Finset.mem_filter.1 x₁.2).1
      have hx₂ℱ : x₂.1 ∈ ℱ := (Finset.mem_filter.1 x₂.2).1
      have hx₁bad : badCnt x₁.1 ≤ N - M := (Finset.mem_filter.1 x₁.2).2
      apply hM x₁.1 x₂.1
      let G : Finset Q :=
        Finset.univ.filter (fun q : Q => Disjoint ((query q).probedCells (enc x₁.1)) U)
      have hGsub : G ⊆ Finset.univ.filter (fun q : Q => target x₁.1 q = target x₂.1 q) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        refine ⟨Finset.mem_univ q, ?_⟩
        have hdisj : Disjoint ((query q).probedCells (enc x₁.1)) U := hq.2
        have hsubC : (query q).probedCells (enc x₁.1) ⊆ Finset.univ \ U := by
          intro i hi
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ i, Finset.disjoint_left.1 hdisj hi⟩
        have hagree : ∀ i ∈ Finset.univ \ U, enc x₁.1 i = enc x₂.1 i := by
          intro i hi
          have hiU : i ∉ U := (Finset.mem_sdiff.1 hi).2
          exact congrFun heq ⟨i, hiU⟩
        have heval := (query q).eval_eq_of_agrees_on_probed (enc x₁.1) (enc x₂.1)
          (Finset.univ \ U) hsubC hagree
        rw [← hcorr x₁.1 hx₁ℱ q, ← hcorr x₂.1 hx₂ℱ q, heval]
      have hGpart : G.card + badCnt x₁.1 = N := by
        classical
        rw [← Finset.card_union_of_disjoint]
        · have hun : G ∪ Finset.univ.filter
              (fun q : Q => ¬ Disjoint ((query q).probedCells (enc x₁.1)) U) = Finset.univ := by
            ext q
            simp [G, em]
          rw [hun, Finset.card_univ]
        · rw [Finset.disjoint_left]
          intro q hq1 hq2
          exact (Finset.mem_filter.1 hq2).2 (Finset.mem_filter.1 hq1).2
      have hGM : M ≤ G.card := by omega
      exact le_trans hGM (Finset.card_le_card hGsub)
    -- Step 3: Cardinality bound `ℱ'.card ≤ |W|^(s - d)`.
    have hℱ'_le : ℱ'.card ≤ Fintype.card W ^ (s - d) := by
      have h := Fintype.card_le_of_injective
        (fun x : ℱ' => restrictOutside U (enc x.1)) hinj
      rw [Fintype.card_coe, card_outside_fun U, hUcard] at h
      exact h
    calc ℱ.card * Fintype.card W ^ d
        ≤ (2 * ℱ'.card) * Fintype.card W ^ d := Nat.mul_le_mul_right _ hmarkov
      _ ≤ (2 * Fintype.card W ^ (s - d)) * Fintype.card W ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hℱ'_le)
      _ = 2 * (Fintype.card W ^ (s - d) * Fintype.card W ^ d) := by ring
      _ = 2 * Fintype.card W ^ ((s - d) + d) := by rw [← pow_add]
      _ = 2 * Fintype.card W ^ s := by rw [Nat.sub_add_cancel hds]

/-- **Non-Systematic ECC Power Bound (Gál–Miltersen Theorem 1, General Form):**
For any non-systematic `SuccinctDS D Q A s W t target` solving a target with agreement
threshold `M ≤ |Q|` and any `d ≤ s` with `2 * |Q| * t * d ≤ s * (|Q| - M + 1)`,
`|D| * |W|^d ≤ 2 * |W|^s`. -/
theorem gm07_nonsystematic_ecc_pow_bound
    {D Q A W : Type} [Fintype D] [Fintype Q] [DecidableEq A] [Fintype W]
    {s t M d : Nat} {target : D → Q → A}
    (ds : SuccinctDS D Q A s W t target)
    (hM : HasAgreementThreshold target M) (hMN : M ≤ Fintype.card Q)
    (hds : d ≤ s) (hcond : 2 * Fintype.card Q * t * d ≤ s * (Fintype.card Q - M + 1)) :
    Fintype.card D * Fintype.card W ^ d ≤ 2 * Fintype.card W ^ s := by
  have h := gm07_adaptive_publishing_card_bound hM hMN (Finset.univ : Finset D)
    ds.encode ds.query ds.depth_le (fun x _ q => ds.correct x q) hds hcond
  simpa [Finset.card_univ] using h

/-- **Non-Systematic ECC Redundancy Bound:** Under `HasRedundancyBits D s W r` (`|W|^s ≤ |D| · 2^r`)
with nonempty input space `D`, every `d ≤ s` with `2 * |Q| * t * d ≤ s * (|Q| - M + 1)`
satisfies `|W|^d ≤ 2^(r + 1)`. -/
theorem gm07_nonsystematic_ecc_redundancy_bound
    {D Q A W : Type} [Fintype D] [Nonempty D] [Fintype Q] [DecidableEq A] [Fintype W]
    {s t M d r : Nat} {target : D → Q → A}
    (ds : SuccinctDS D Q A s W t target)
    (hred : HasRedundancyBits D s W r)
    (hM : HasAgreementThreshold target M) (hMN : M ≤ Fintype.card Q)
    (hds : d ≤ s) (hcond : 2 * Fintype.card Q * t * d ≤ s * (Fintype.card Q - M + 1)) :
    Fintype.card W ^ d ≤ 2 ^ (r + 1) := by
  have h1 := gm07_nonsystematic_ecc_pow_bound ds hM hMN hds hcond
  have h2 : Fintype.card D * Fintype.card W ^ d ≤ Fintype.card D * 2 ^ (r + 1) := by
    calc Fintype.card D * Fintype.card W ^ d
        ≤ 2 * Fintype.card W ^ s := h1
      _ ≤ 2 * (Fintype.card D * 2 ^ r) := Nat.mul_le_mul_left 2 hred
      _ = Fintype.card D * 2 ^ (r + 1) := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left h2 Fintype.card_pos

/-- Pigeonhole on fibers of a map `f : α → β`: there exists `b : β` whose fiber `f⁻¹(b)`
satisfies `|α| ≤ |β| * |f⁻¹(b)|`. -/
theorem exists_large_fiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) [Nonempty β] :
    ∃ b : β, Fintype.card α ≤ Fintype.card β * (Finset.univ.filter (fun x : α => f x = b)).card := by
  classical
  have hsum :
      ∑ b : β, (Finset.univ.filter (fun x : α => f x = b)).card = Fintype.card α := by
    rw [← Finset.card_biUnion]
    · have hun : (Finset.univ : Finset β).biUnion
          (fun b => Finset.univ.filter (fun x : α => f x = b)) = Finset.univ := by
        ext x
        simp
      rw [hun, Finset.card_univ]
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.1 hx1).2.symm.trans (Finset.mem_filter.1 hx2).2)
  by_contra hall
  push Not at hall
  have hlt :
      Fintype.card β * ∑ b : β, (Finset.univ.filter (fun x : α => f x = b)).card <
      Fintype.card β * Fintype.card α := by
    calc Fintype.card β * ∑ b : β, (Finset.univ.filter (fun x : α => f x = b)).card
        = ∑ b : β, Fintype.card β * (Finset.univ.filter (fun x : α => f x = b)).card := by
          rw [Finset.mul_sum]
      _ < ∑ _b : β, Fintype.card α :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ => hall b)
      _ = Fintype.card β * Fintype.card α := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsum] at hlt
  exact lt_irrefl _ hlt

/-- **Systematic ECC Power Bound (Gál–Miltersen Theorem 1, Systematic Form):**
For any adaptive `t`-probe `SystematicDS n W Q A Aux t target` solving a target on `Fin n → W`
with agreement threshold `M ≤ |Q|`, and any `d ≤ n` satisfying
`2 * |Q| * t * d ≤ n * (|Q| - M + 1)`, we have `|W|^d ≤ 2 * |Aux|`. -/
theorem gm07_systematic_ecc_pow_bound
    {n t M d : Nat} {W Q A Aux : Type}
    [Fintype W] [Nonempty W] [Fintype Q] [DecidableEq A] [Fintype Aux] [DecidableEq Aux]
    {target : (Fin n → W) → Q → A}
    (ds : SystematicDS n W Q A Aux t target)
    (hM : HasAgreementThreshold target M) (hMN : M ≤ Fintype.card Q)
    (hdn : d ≤ n) (hcond : 2 * Fintype.card Q * t * d ≤ n * (Fintype.card Q - M + 1)) :
    Fintype.card W ^ d ≤ 2 * Fintype.card Aux := by
  have : Nonempty (Fin n → W) := ⟨fun _ => Classical.arbitrary W⟩
  have : Nonempty Aux := ⟨ds.aux (Classical.arbitrary _)⟩
  obtain ⟨a₀, ha₀⟩ := exists_large_fiber ds.aux
  let ℱ : Finset (Fin n → W) := Finset.univ.filter (fun x => ds.aux x = a₀)
  have hℱ_lb : Fintype.card W ^ n ≤ Fintype.card Aux * ℱ.card := by
    simpa [Fintype.card_fun, Fintype.card_fin] using ha₀
  have hpub : ℱ.card * Fintype.card W ^ d ≤ 2 * Fintype.card W ^ n :=
    gm07_adaptive_publishing_card_bound hM hMN ℱ id (fun q => ds.query q a₀)
      (fun q => ds.depth_le q a₀)
      (fun x hx q => by
        have hax : ds.aux x = a₀ := (Finset.mem_filter.1 hx).2
        rw [← hax]
        exact ds.correct x q)
      hdn hcond
  have hWn_pos : 0 < Fintype.card W ^ n := pow_pos Fintype.card_pos n
  have hmul : Fintype.card W ^ n * Fintype.card W ^ d ≤ Fintype.card W ^ n * (2 * Fintype.card Aux) := by
    calc Fintype.card W ^ n * Fintype.card W ^ d
        ≤ (Fintype.card Aux * ℱ.card) * Fintype.card W ^ d :=
          Nat.mul_le_mul_right _ hℱ_lb
      _ = Fintype.card Aux * (ℱ.card * Fintype.card W ^ d) := by ring
      _ ≤ Fintype.card Aux * (2 * Fintype.card W ^ n) := Nat.mul_le_mul_left _ hpub
      _ = Fintype.card W ^ n * (2 * Fintype.card Aux) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hWn_pos

/-- **Full-Systematic ECC Power Bound:** Specialization of `gm07_systematic_ecc_pow_bound`
to `FullSystematicDS` (counting both raw and auxiliary cell probes). -/
theorem gm07_fullSystematic_ecc_pow_bound
    {n s_aux t M d : Nat} {W W_aux Q A : Type}
    [Fintype W] [Nonempty W] [Fintype W_aux] [DecidableEq W_aux] [Fintype Q] [DecidableEq A]
    {target : (Fin n → W) → Q → A}
    (ds : FullSystematicDS n s_aux W W_aux Q A t target)
    (hM : HasAgreementThreshold target M) (hMN : M ≤ Fintype.card Q)
    (hdn : d ≤ n) (hcond : 2 * Fintype.card Q * t * d ≤ n * (Fintype.card Q - M + 1)) :
    Fintype.card W ^ d ≤ 2 * Fintype.card W_aux ^ s_aux := by
  have h := gm07_systematic_ecc_pow_bound ds.toSystematicDS hM hMN hdn hcond
  simpa [Fintype.card_fun, Fintype.card_fin] using h

/-! ### Section 3: Monte Carlo Randomized Adaptive Cell-Probe Engine -/

/-- **Monte Carlo Randomized Adaptive Cell-Probe Lower Bound (Yao Averaging):**
For any finite randomized cell-probe data structure `rds : RandCellProbeDS D Q A s W t K`
with worst-case per-`(x, q)` error at most `1 / 16` solving a target with agreement threshold
`M` satisfying `4 * M ≤ |Q|`, and any `d ≤ s` with `4 * t * d ≤ s`, we have
`|D| * |W|^d ≤ 4 * |W|^s`. -/
theorem gm07_randomized_ecc_pow_bound
    {D Q A W : Type} [Fintype D] [Fintype Q] [DecidableEq A] [Fintype W]
    {s t K M d : Nat} {target : D → Q → A}
    (rds : RandCellProbeDS D Q A s W t K)
    (herr : rds.HasErrorLe target 1 16)
    (hM : HasAgreementThreshold target M) (h4M : 4 * M ≤ Fintype.card Q)
    (hds : d ≤ s) (h4td : 4 * t * d ≤ s) :
    Fintype.card D * Fintype.card W ^ d ≤ 4 * Fintype.card W ^ s := by
  let N := Fintype.card Q
  by_cases hN0 : N = 0
  · have hM0 : M = 0 := by omega
    by_cases hD0 : Fintype.card D = 0
    · rw [hD0, zero_mul]; exact Nat.zero_le _
    · have hDne : Nonempty D := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hD0)
      have hsub : Subsingleton D := ⟨fun x₁ x₂ => hM x₁ x₂ (by omega)⟩
      have hD1 : Fintype.card D ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
      have hpow : Fintype.card W ^ d ≤ Fintype.card W ^ s := by
        by_cases hW0 : Fintype.card W = 0
        · have hWemp : IsEmpty W := Fintype.card_eq_zero_iff.1 hW0
          by_cases hd0 : d = 0
          · by_cases hs0 : s = 0
            · subst hd0 hs0; simp
            · exfalso
              obtain ⟨x₀⟩ := hDne
              exact hWemp.false
                ((rds.inst ⟨0, rds.k_pos⟩).encode x₀ ⟨0, Nat.pos_of_ne_zero hs0⟩)
          · rw [hW0, zero_pow hd0]; exact Nat.zero_le _
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hW0) hds
      calc Fintype.card D * Fintype.card W ^ d
          ≤ 1 * Fintype.card W ^ s := Nat.mul_le_mul hD1 hpow
        _ ≤ 4 * Fintype.card W ^ s := by omega
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    -- Step 1: Yao averaging over coins `k : Fin K`.
    let errOf : Fin K → D → Nat := fun k x =>
      (Finset.univ.filter (fun q : Q =>
        ((rds.inst k).query q).eval ((rds.inst k).encode x) ≠ target x q)).card
    have htot_err :
        ∑ k : Fin K, (16 * ∑ x : D, errOf k x) ≤ K * (Fintype.card D * N) := by
      have hswap :
          ∑ k : Fin K, (16 * ∑ x : D, errOf k x) =
          ∑ x : D, ∑ q : Q,
            16 * (Finset.univ.filter (fun k : Fin K =>
              ((rds.inst k).query q).eval ((rds.inst k).encode x) ≠ target x q)).card := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hinner :
            ∑ k : Fin K, errOf k x =
            ∑ q : Q, (Finset.univ.filter (fun k : Fin K =>
              ((rds.inst k).query q).eval ((rds.inst k).encode x) ≠ target x q)).card := by
          simp_rw [errOf, Finset.card_filter]
          exact Finset.sum_comm
        rw [hinner, Finset.mul_sum]
      rw [hswap]
      calc ∑ x : D, ∑ q : Q,
              16 * (Finset.univ.filter (fun k : Fin K =>
                ((rds.inst k).query q).eval ((rds.inst k).encode x) ≠ target x q)).card
          ≤ ∑ _x : D, ∑ _q : Q, (1 * K) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun q _ => herr x q
        _ = K * (Fintype.card D * N) := by
            simp [Finset.sum_const, smul_eq_mul, N]; ring
    have hKne : (Finset.univ : Finset (Fin K)).Nonempty :=
      ⟨⟨0, rds.k_pos⟩, Finset.mem_univ _⟩
    have htot_err' :
        ∑ k ∈ (Finset.univ : Finset (Fin K)), (16 * ∑ x : D, errOf k x) ≤
        (Finset.univ : Finset (Fin K)).card * (Fintype.card D * N) := by
      simpa [Finset.card_univ, Fintype.card_fin] using htot_err
    obtain ⟨k₀, _, hk₀⟩ := exists_le_of_sum_le_card_mul Finset.univ _ _ hKne htot_err'
    let rawDS := rds.inst k₀
    -- Step 2: Markov on `x : D` to extract `D_acc` with `8 * errOf k₀ x ≤ N`.
    let D_acc : Finset D := Finset.univ.filter (fun x : D => 8 * errOf k₀ x ≤ N)
    have hD_acc_lb : Fintype.card D ≤ 2 * D_acc.card := by
      classical
      have hdiff : N * (Finset.univ \ D_acc).card ≤ 8 * ∑ x : D, errOf k₀ x := by
        calc N * (Finset.univ \ D_acc).card
            = ∑ _x ∈ Finset.univ \ D_acc, N := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ Finset.univ \ D_acc, (8 * errOf k₀ x) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hnot : ¬ (8 * errOf k₀ x ≤ N) := fun hle =>
                (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, hle⟩)
              omega
          _ ≤ ∑ x : D, (8 * errOf k₀ x) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = 8 * ∑ x : D, errOf k₀ x := by rw [← Finset.mul_sum]
      have hsdiff : (Finset.univ \ D_acc).card = Fintype.card D - D_acc.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have h2 : N * (2 * (Fintype.card D - D_acc.card)) ≤ N * Fintype.card D := by
        calc N * (2 * (Fintype.card D - D_acc.card))
            = 2 * (N * (Finset.univ \ D_acc).card) := by rw [hsdiff]; ring
          _ ≤ 2 * (8 * ∑ x : D, errOf k₀ x) := Nat.mul_le_mul_left 2 hdiff
          _ = 16 * ∑ x : D, errOf k₀ x := by ring
          _ ≤ Fintype.card D * N := hk₀
          _ = N * Fintype.card D := by ring
      have hcancel := Nat.le_of_mul_le_mul_left h2 hNpos
      have hle' : D_acc.card ≤ Fintype.card D := by
        simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ D_acc)
      omega
    -- Step 3: Split `d = 0` vs `1 ≤ d ≤ s`.
    by_cases hd0 : d = 0
    · subst hd0
      rw [pow_zero, mul_one]
      have hinj : Function.Injective (fun x : D_acc => rawDS.encode x.1) := by
        intro x₁ x₂ heq
        dsimp only at heq
        apply Subtype.ext
        have he1 : 8 * errOf k₀ x₁.1 ≤ N := (Finset.mem_filter.1 x₁.2).2
        have he2 : 8 * errOf k₀ x₂.1 ≤ N := (Finset.mem_filter.1 x₂.2).2
        apply hM x₁.1 x₂.1
        classical
        let E₁ := Finset.univ.filter (fun q : Q =>
          (rawDS.query q).eval (rawDS.encode x₁.1) ≠ target x₁.1 q)
        let E₂ := Finset.univ.filter (fun q : Q =>
          (rawDS.query q).eval (rawDS.encode x₂.1) ≠ target x₂.1 q)
        have hsub : Finset.univ \ (E₁ ∪ E₂) ⊆
            Finset.univ.filter (fun q : Q => target x₁.1 q = target x₂.1 q) := by
          intro q hq
          rw [Finset.mem_sdiff, Finset.mem_union] at hq
          push Not at hq
          have hc1 : (rawDS.query q).eval (rawDS.encode x₁.1) = target x₁.1 q := by
            by_contra hne
            exact hq.2.1 (Finset.mem_filter.2 ⟨Finset.mem_univ q, hne⟩)
          have hc2 : (rawDS.query q).eval (rawDS.encode x₂.1) = target x₂.1 q := by
            by_contra hne
            exact hq.2.2 (Finset.mem_filter.2 ⟨Finset.mem_univ q, hne⟩)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ q, ?_⟩
          rw [← hc1, ← hc2, heq]
        have hcard1 : (Finset.univ \ (E₁ ∪ E₂)).card ≥ N - (E₁.card + E₂.card) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          have hu := Finset.card_union_le E₁ E₂
          omega
        have hE1 : E₁.card = errOf k₀ x₁.1 := rfl
        have hE2 : E₂.card = errOf k₀ x₂.1 := rfl
        have hleM : M ≤ (Finset.univ \ (E₁ ∪ E₂)).card := by omega
        exact le_trans hleM (Finset.card_le_card hsub)
      have hcard : D_acc.card ≤ Fintype.card W ^ s := by
        have h := Fintype.card_le_of_injective (fun x : D_acc => rawDS.encode x.1) hinj
        simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using h
      omega
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hs1 : 1 ≤ s := le_trans hd1 hds
      obtain ⟨U, hUcard, hUsum⟩ := exists_unfixed_subset_bad_sum_le hd1 hds D_acc
        (fun x q => (rawDS.query q).probedCells (rawDS.encode x))
        (fun x q => CellProbeTree.probedCells_card_le (rawDS.depth_le q) (rawDS.encode x))
      let badCnt : D → Nat := fun x =>
        (Finset.univ.filter (fun q : Q =>
          ¬ Disjoint ((rawDS.query q).probedCells (rawDS.encode x)) U)).card
      let D' : Finset D := D_acc.filter (fun x => 2 * badCnt x ≤ N)
      -- Markov on `D_acc` to get `D_acc.card ≤ 2 * D'.card`.
      have hD'_lb : D_acc.card ≤ 2 * D'.card := by
        classical
        have hdiff : N * (D_acc \ D').card ≤ 2 * ∑ x ∈ D_acc, badCnt x := by
          calc N * (D_acc \ D').card
              = ∑ _x ∈ D_acc \ D', N := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ x ∈ D_acc \ D', (2 * badCnt x) := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hnot : ¬ (2 * badCnt x ≤ N) := fun hle =>
                  (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hx).1, hle⟩)
                omega
            _ ≤ ∑ x ∈ D_acc, (2 * badCnt x) := Finset.sum_le_sum_of_subset Finset.sdiff_subset
            _ = 2 * ∑ x ∈ D_acc, badCnt x := by rw [← Finset.mul_sum]
        have hsdiff : (D_acc \ D').card = D_acc.card - D'.card :=
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
        have h2 : (s * N) * (2 * (D_acc.card - D'.card)) ≤ (s * N) * D_acc.card := by
          calc (s * N) * (2 * (D_acc.card - D'.card))
              = 2 * (s * (N * (D_acc \ D').card)) := by rw [hsdiff]; ring
            _ ≤ 2 * (s * (2 * ∑ x ∈ D_acc, badCnt x)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left s hdiff)
            _ = 4 * (s * ∑ x ∈ D_acc, badCnt x) := by ring
            _ ≤ 4 * (D_acc.card * N * t * d) := Nat.mul_le_mul_left 4 hUsum
            _ = (4 * t * d) * (N * D_acc.card) := by ring
            _ ≤ s * (N * D_acc.card) := Nat.mul_le_mul_right _ h4td
            _ = (s * N) * D_acc.card := by ring
        have hcancel := Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hs1 hNpos)
        have hle' : D'.card ≤ D_acc.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      -- Injectivity of `x ↦ restrictOutside U (rawDS.encode x)` on `D'`.
      have hinj : Function.Injective (fun x : D' => restrictOutside U (rawDS.encode x.1)) := by
        intro x₁ x₂ heq
        apply Subtype.ext
        have hx₁acc : x₁.1 ∈ D_acc := (Finset.mem_filter.1 x₁.2).1
        have hx₂acc : x₂.1 ∈ D_acc := (Finset.mem_filter.1 x₂.2).1
        have he1 : 8 * errOf k₀ x₁.1 ≤ N := (Finset.mem_filter.1 hx₁acc).2
        have he2 : 8 * errOf k₀ x₂.1 ≤ N := (Finset.mem_filter.1 hx₂acc).2
        have hbad1 : 2 * badCnt x₁.1 ≤ N := (Finset.mem_filter.1 x₁.2).2
        apply hM x₁.1 x₂.1
        classical
        let G : Finset Q := Finset.univ.filter (fun q : Q =>
          Disjoint ((rawDS.query q).probedCells (rawDS.encode x₁.1)) U)
        let E₁ := Finset.univ.filter (fun q : Q =>
          (rawDS.query q).eval (rawDS.encode x₁.1) ≠ target x₁.1 q)
        let E₂ := Finset.univ.filter (fun q : Q =>
          (rawDS.query q).eval (rawDS.encode x₂.1) ≠ target x₂.1 q)
        have hsub : G \ (E₁ ∪ E₂) ⊆
            Finset.univ.filter (fun q : Q => target x₁.1 q = target x₂.1 q) := by
          intro q hq
          rw [Finset.mem_sdiff, Finset.mem_union] at hq
          push Not at hq
          have hdisj : Disjoint ((rawDS.query q).probedCells (rawDS.encode x₁.1)) U :=
            (Finset.mem_filter.1 hq.1).2
          have hsubC : (rawDS.query q).probedCells (rawDS.encode x₁.1) ⊆ Finset.univ \ U := by
            intro i hi
            exact Finset.mem_sdiff.2 ⟨Finset.mem_univ i, Finset.disjoint_left.1 hdisj hi⟩
          have hagree : ∀ i ∈ Finset.univ \ U, rawDS.encode x₁.1 i = rawDS.encode x₂.1 i := by
            intro i hi
            exact congrFun heq ⟨i, (Finset.mem_sdiff.1 hi).2⟩
          have heval := (rawDS.query q).eval_eq_of_agrees_on_probed
            (rawDS.encode x₁.1) (rawDS.encode x₂.1) (Finset.univ \ U) hsubC hagree
          have hc1 : (rawDS.query q).eval (rawDS.encode x₁.1) = target x₁.1 q := by
            by_contra hne
            exact hq.2.1 (Finset.mem_filter.2 ⟨Finset.mem_univ q, hne⟩)
          have hc2 : (rawDS.query q).eval (rawDS.encode x₂.1) = target x₂.1 q := by
            by_contra hne
            exact hq.2.2 (Finset.mem_filter.2 ⟨Finset.mem_univ q, hne⟩)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ q, ?_⟩
          rw [← hc1, ← hc2, heval]
        have hGpart : G.card + badCnt x₁.1 = N := by
          rw [← Finset.card_union_of_disjoint]
          · have hun : G ∪ Finset.univ.filter (fun q : Q =>
                ¬ Disjoint ((rawDS.query q).probedCells (rawDS.encode x₁.1)) U) = Finset.univ := by
              ext q; simp [G, em]
            rw [hun, Finset.card_univ]
          · rw [Finset.disjoint_left]
            intro q hq1 hq2
            exact (Finset.mem_filter.1 hq2).2 (Finset.mem_filter.1 hq1).2
        have hcard_sdiff : G.card - (E₁ ∪ E₂).card ≤ (G \ (E₁ ∪ E₂)).card := by
          have := Finset.card_sdiff_add_card_inter G (E₁ ∪ E₂)
          have hinter : (G ∩ (E₁ ∪ E₂)).card ≤ (E₁ ∪ E₂).card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        have hu : (E₁ ∪ E₂).card ≤ errOf k₀ x₁.1 + errOf k₀ x₂.1 := Finset.card_union_le E₁ E₂
        have hleM : M ≤ (G \ (E₁ ∪ E₂)).card := by omega
        exact le_trans hleM (Finset.card_le_card hsub)
      have hD'_le : D'.card ≤ Fintype.card W ^ (s - d) := by
        have h := Fintype.card_le_of_injective
          (fun x : D' => restrictOutside U (rawDS.encode x.1)) hinj
        rw [Fintype.card_coe, card_outside_fun U, hUcard] at h
        exact h
      have hD4 : Fintype.card D ≤ 4 * D'.card := by omega
      calc Fintype.card D * Fintype.card W ^ d
          ≤ (4 * D'.card) * Fintype.card W ^ d := Nat.mul_le_mul_right _ hD4
        _ ≤ (4 * Fintype.card W ^ (s - d)) * Fintype.card W ^ d :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hD'_le)
        _ = 4 * (Fintype.card W ^ (s - d) * Fintype.card W ^ d) := by ring
        _ = 4 * Fintype.card W ^ ((s - d) + d) := by rw [← pow_add]
        _ = 4 * Fintype.card W ^ s := by rw [Nat.sub_add_cancel hds]

/-- **Monte Carlo Randomized ECC Redundancy Bound:** Under `HasRedundancyBits D s W r`
(`|W|^s ≤ |D| · 2^r`) with nonempty `D`, every randomized `t`-probe data structure with
error `≤ 1 / 16` satisfies `|W|^d ≤ 2^(r + 2)` whenever `4 * M ≤ |Q|` and `4 * t * d ≤ s`. -/
theorem gm07_randomized_ecc_redundancy_bound
    {D Q A W : Type} [Fintype D] [Nonempty D] [Fintype Q] [DecidableEq A] [Fintype W]
    {s t K M d r : Nat} {target : D → Q → A}
    (rds : RandCellProbeDS D Q A s W t K)
    (herr : rds.HasErrorLe target 1 16)
    (hred : HasRedundancyBits D s W r)
    (hM : HasAgreementThreshold target M) (h4M : 4 * M ≤ Fintype.card Q)
    (hds : d ≤ s) (h4td : 4 * t * d ≤ s) :
    Fintype.card W ^ d ≤ 2 ^ (r + 2) := by
  have h1 := gm07_randomized_ecc_pow_bound rds herr hM h4M hds h4td
  have h2 : Fintype.card D * Fintype.card W ^ d ≤ Fintype.card D * 2 ^ (r + 2) := by
    calc Fintype.card D * Fintype.card W ^ d
        ≤ 4 * Fintype.card W ^ s := h1
      _ ≤ 4 * (Fintype.card D * 2 ^ r) := Nat.mul_le_mul_left 4 hred
      _ = Fintype.card D * 2 ^ (r + 2) := by rw [pow_succ, pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left h2 Fintype.card_pos

/-! ### Section 4: Systematic Prefix-Sum, Prefix-Parity, and Bit-Vector Rank -/

/-- **Prefix-Sum Target over `ZMod m`:** Given `x : Fin n → ZMod m` and query index `i : Fin n`,
returns `∑_{j ≤ i} x j` in `ZMod m`. -/
def prefixSumTarget (n m : Nat) (x : Fin n → ZMod m) (i : Fin n) : ZMod m :=
  ∑ j : Fin n, if j.1 ≤ i.1 then x j else 0

/-- **Bit-Vector Prefix-Parity Target (`Bool`):** Given `x : Fin n → Bool` and query index
`i : Fin n`, returns the parity of `{j ≤ i | x j = true}` in `ZMod 2`. -/
def prefixParityTarget (n : Nat) (x : Fin n → Bool) (i : Fin n) : ZMod 2 :=
  prefixSumTarget n 2 (fun j => if x j then 1 else 0) i

/-- **Bit-Vector `Rank` Target:** Given `x : Fin n → Bool` and query index `i : Fin n`,
returns the number of `1`-bits at positions `j ≤ i`. -/
def bitRankTarget (n : Nat) (x : Fin n → Bool) (i : Fin n) : Nat :=
  (Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1 ∧ x j = true)).card

/-- Reduction: `bitRankTarget` reduced modulo `2` equals `prefixParityTarget`. -/
theorem bitRankTarget_cast_zmod2 (n : Nat) (x : Fin n → Bool) (i : Fin n) :
    ((bitRankTarget n x i : Nat) : ZMod 2) = prefixParityTarget n x i := by
  unfold bitRankTarget prefixParityTarget prefixSumTarget
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j.1 ≤ i.1
  · cases hx : x j <;> simp [hji, hx]
  · simp [hji]

/-- Index of offset `o : Fin L` inside block `j : Fin k` when `k * L ≤ n`. -/
private def blockIdx {n k L : Nat} (hkL : k * L ≤ n) (j : Fin k) (o : Fin L) : Fin n :=
  ⟨j.1 * L + o.1, by
    have hj : j.1 + 1 ≤ k := j.2
    have ho : o.1 < L := o.2
    have hmul : (j.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L hj
    have hexp : j.1 * L + L = (j.1 + 1) * L := by ring
    omega⟩

/-- `blockIdx` is injective on pairs `(j, o)`. -/
private theorem blockIdx_injective {n k L : Nat} (hkL : k * L ≤ n)
    {j₁ j₂ : Fin k} {o₁ o₂ : Fin L}
    (heq : blockIdx hkL j₁ o₁ = blockIdx hkL j₂ o₂) :
    j₁ = j₂ ∧ o₁ = o₂ := by
  have hv : j₁.1 * L + o₁.1 = j₂.1 * L + o₂.1 := congrArg Fin.val heq
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) o₁.2
  have hdiv : j₁.1 = j₂.1 := by
    have h1 : (j₁.1 * L + o₁.1) / L = j₁.1 := by
      rw [Nat.mul_comm j₁.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt o₁.2, add_zero]
    have h2 : (j₂.1 * L + o₂.1) / L = j₂.1 := by
      rw [Nat.mul_comm j₂.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt o₂.2, add_zero]
    rw [← h1, ← h2, hv]
  have hmod : o₁.1 = o₂.1 := by
    rw [hdiv] at hv
    omega
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

/-- Right-endpoint query index `(j + 1) * L - 1` of block `j : Fin k` (for `1 ≤ L`). -/
private def bdryQuery {n k L : Nat} (hkL : k * L ≤ n) (hL : 1 ≤ L) (j : Fin k) : Fin n :=
  ⟨(j.1 + 1) * L - 1, by
    have hj : j.1 + 1 ≤ k := j.2
    have hmul : (j.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L hj
    have hpos : 1 ≤ (j.1 + 1) * L := Nat.mul_pos (Nat.succ_pos j.1) hL
    omega⟩

/-- The sum of elements inside block `0` equals the prefix sum at `bdryQuery 0`. -/
private theorem blockSum_zero {n m k L : Nat} (hkL : k * L ≤ n) (hL : 1 ≤ L)
    (hk : 0 < k) (x : Fin n → ZMod m) :
    ∑ o : Fin L, x (blockIdx hkL ⟨0, hk⟩ o) =
      prefixSumTarget n m x (bdryQuery hkL hL ⟨0, hk⟩) := by
  unfold prefixSumTarget
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun o _ => blockIdx hkL ⟨0, hk⟩ o) ?_ ?_ ?_ ?_
  · intro o _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [blockIdx, bdryQuery, zero_mul, zero_add, one_mul]
    have ho : o.1 < L := o.2
    omega
  · intro o₁ _ o₂ _ heq
    exact (blockIdx_injective hkL heq).2
  · intro i hi
    have hle : i.1 ≤ (0 + 1) * L - 1 := (Finset.mem_filter.1 hi).2
    have hiL : i.1 < L := by omega
    refine ⟨⟨i.1, hiL⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by simp [blockIdx])
  · intro _ _; rfl

/-- The sum of elements inside block `j` (`j > 0`) equals the difference of consecutive
boundary prefix sums `prefixSum(bdryQuery j) - prefixSum(bdryQuery (j - 1))`. -/
private theorem blockSum_succ {n m k L : Nat} (hkL : k * L ≤ n) (hL : 1 ≤ L)
    (j : Fin k) (hj0 : 0 < j.1) (x : Fin n → ZMod m) :
    ∑ o : Fin L, x (blockIdx hkL j o) =
      prefixSumTarget n m x (bdryQuery hkL hL j) -
      prefixSumTarget n m x (bdryQuery hkL hL ⟨j.1 - 1, by omega⟩) := by
  unfold prefixSumTarget
  rw [← Finset.sum_sub_distrib]
  have hdiff :
      ∑ i : Fin n,
        ((if i.1 ≤ (bdryQuery hkL hL j).1 then x i else 0) -
         (if i.1 ≤ (bdryQuery hkL hL ⟨j.1 - 1, by omega⟩).1 then x i else 0)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n =>
        j.1 * L ≤ i.1 ∧ i.1 ≤ (j.1 + 1) * L - 1), x i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprev : (bdryQuery hkL hL ⟨j.1 - 1, by omega⟩).1 = j.1 * L - 1 := by
      simp only [bdryQuery]
      have : j.1 - 1 + 1 = j.1 := by omega
      rw [this]
    have hcurr : (bdryQuery hkL hL j).1 = (j.1 + 1) * L - 1 := rfl
    have hpos_jL : 1 ≤ j.1 * L := Nat.mul_pos hj0 hL
    have hle_jL : j.1 * L ≤ (j.1 + 1) * L - 1 := by
      have hexp : (j.1 + 1) * L = j.1 * L + L := by ring
      omega
    rw [hprev, hcurr]
    by_cases h1 : i.1 ≤ j.1 * L - 1
    · have h2 : i.1 ≤ (j.1 + 1) * L - 1 := by omega
      have h3 : ¬ (j.1 * L ≤ i.1) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i.1 ≤ (j.1 + 1) * L - 1
      · have h3 : j.1 * L ≤ i.1 := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]
  rw [hdiff]
  refine Finset.sum_bij (fun o _ => blockIdx hkL j o) ?_ ?_ ?_ ?_
  · intro o _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [blockIdx]; omega
    · simp only [blockIdx]
      have ho : o.1 < L := o.2
      have hexp : (j.1 + 1) * L = j.1 * L + L := by ring
      omega
  · intro o₁ _ o₂ _ heq
    exact (blockIdx_injective hkL heq).2
  · intro i hi
    have ⟨hlo, hhi⟩ := (Finset.mem_filter.1 hi).2
    have hexp : (j.1 + 1) * L = j.1 * L + L := by ring
    have ho : i.1 - j.1 * L < L := by omega
    refine ⟨⟨i.1 - j.1 * L, ho⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by simp only [blockIdx]; omega)
  · intro _ _; rfl

/-- Counting helper: for a fixed index `j₀ : Fin k` and value `o₀ : Fin L`, the number of
tuples `u : Fin k → Fin L` with `u j₀ = o₀` multiplied by `L` equals `L ^ k`. -/
private theorem mul_card_tuple_eq_val {k L : Nat} (j₀ : Fin k) (o₀ : Fin L) :
    L * (Finset.univ.filter (fun u : Fin k → Fin L => u j₀ = o₀)).card = L ^ k := by
  have hconst : ∀ o : Fin L,
      (Finset.univ.filter (fun u : Fin k → Fin L => u j₀ = o)).card =
      (Finset.univ.filter (fun u : Fin k → Fin L => u j₀ = o₀)).card := by
    intro o
    refine Finset.card_bij (fun u _ => Function.update u j₀ o₀) ?_ ?_ ?_
    · intro u _
      simp
    · intro u₁ hu₁ u₂ hu₂ heq
      funext j
      by_cases hj : j = j₀
      · subst hj
        rw [(Finset.mem_filter.1 hu₁).2, (Finset.mem_filter.1 hu₂).2]
      · have h := congrFun heq j
        simpa [Function.update, hj] using h
    · intro v hv
      refine ⟨Function.update v j₀ o, ?_, ?_⟩
      · simp
      · funext j
        by_cases hj : j = j₀
        · subst hj; simpa using (Finset.mem_filter.1 hv).2.symm
        · simp [Function.update, hj]
  have hsum :
      ∑ o : Fin L, (Finset.univ.filter (fun u : Fin k → Fin L => u j₀ = o)).card = L ^ k := by
    rw [← Finset.card_biUnion]
    · have hun : (Finset.univ : Finset (Fin L)).biUnion
          (fun o => Finset.univ.filter (fun u : Fin k → Fin L => u j₀ = o)) = Finset.univ := by
        ext u; simp
      rw [hun, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    · intro o₁ _ o₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.1 hu1).2.symm.trans (Finset.mem_filter.1 hu2).2)
  calc L * (Finset.univ.filter (fun u : Fin k → Fin L => u j₀ = o₀)).card
      = ∑ _o : Fin L, (Finset.univ.filter (fun u : Fin k → Fin L => u j₀ = o₀)).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = ∑ o : Fin L, (Finset.univ.filter (fun u : Fin k → Fin L => u j₀ = o)).card := by
        refine Finset.sum_congr rfl fun o _ => (hconst o).symm
    _ = L ^ k := hsum

/-- Counting helper: for any cell `p : Fin n`, the number of block-selection tuples
`u : Fin k → Fin L` whose unfixed set `U(u) = {blockIdx j (u j)}` contains `p` satisfies
`L * |{u | p ∈ U(u)}| ≤ L ^ k`. -/
private theorem mul_card_tuple_mem_blockSet_le {n k L : Nat} (hkL : k * L ≤ n) (p : Fin n) :
    L * (Finset.univ.filter (fun u : Fin k → Fin L =>
      p ∈ Finset.univ.image (fun j : Fin k => blockIdx hkL j (u j)))).card ≤ L ^ k := by
  by_cases hhit : ∃ (j₀ : Fin k) (o₀ : Fin L), blockIdx hkL j₀ o₀ = p
  · obtain ⟨j₀, o₀, hjo⟩ := hhit
    have heq_filt :
        Finset.univ.filter (fun u : Fin k → Fin L =>
          p ∈ Finset.univ.image (fun j : Fin k => blockIdx hkL j (u j))) =
        Finset.univ.filter (fun u : Fin k → Fin L => u j₀ = o₀) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨j, hj⟩
        have ⟨hj', ho'⟩ := blockIdx_injective hkL (hj.trans hjo.symm)
        subst hj'
        exact ho'
      · intro hu
        exact ⟨j₀, by rw [hu, hjo]⟩
    rw [heq_filt, mul_card_tuple_eq_val j₀ o₀]
  · have hempty :
        Finset.univ.filter (fun u : Fin k → Fin L =>
          p ∈ Finset.univ.image (fun j : Fin k => blockIdx hkL j (u j))) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.notMem_empty, iff_false]
      rintro ⟨j, hj⟩
      exact hhit ⟨j, u j, hj⟩
    rw [hempty, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- **Systematic Prefix-Sum Lower Bound (Gál–Miltersen Block-Recovery Engine):**
Let `m ≥ 2` and `t ≥ 1`. Any adaptive `t`-probe `SystematicDS n (ZMod m) (Fin n) (ZMod m) Aux t`
computing `prefixSumTarget n m` satisfies `m ^ ((n / (8 * t) + 1) / 2) ≤ 2 * |Aux|`. -/
theorem gm07_systematic_prefixSum_pow_bound
    {n m t : Nat} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (hm : 2 ≤ m) (ht : 1 ≤ t)
    (ds : SystematicDS n (ZMod m) (Fin n) (ZMod m) Aux t (prefixSumTarget n m)) :
    m ^ ((n / (8 * t) + 1) / 2) ≤ 2 * Fintype.card Aux := by
  have : NeZero m := ⟨by omega⟩
  have : Nonempty (Fin n → ZMod m) := ⟨fun _ => 0⟩
  have : Nonempty Aux := ⟨ds.aux (fun _ => 0)⟩
  let L := 8 * t
  let k := n / L
  let c := (k + 1) / 2
  by_cases hk0 : k = 0
  · have hc0 : c = 0 := by simp [c, hk0]
    rw [show (n / (8 * t) + 1) / 2 = c from rfl, hc0, pow_zero]
    have hAux_pos : 1 ≤ Fintype.card Aux := Fintype.card_pos
    omega
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hL : 1 ≤ L := by omega
    have hkL : k * L ≤ n := Nat.div_mul_le_self n L
    -- Step 1: Fix the most popular auxiliary table `a₀ : Aux`.
    obtain ⟨a₀, ha₀⟩ := exists_large_fiber ds.aux
    let ℱ : Finset (Fin n → ZMod m) := Finset.univ.filter (fun x => ds.aux x = a₀)
    have hℱ_lb : m ^ n ≤ Fintype.card Aux * ℱ.card := by
      simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using ha₀
    -- Step 2: Define the unfixed block-selection set `U(u)` and block-badness predicate.
    let Uset : (Fin k → Fin L) → Finset (Fin n) :=
      fun u => Finset.univ.image (fun j : Fin k => blockIdx hkL j (u j))
    have hUset_card : ∀ u : Fin k → Fin L, (Uset u).card = k := by
      intro u
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        exact (blockIdx_injective hkL heq).1
    let Qcells : (Fin n → ZMod m) → Fin k → Finset (Fin n) := fun x j =>
      if hj : 0 < j.1 then
        (ds.query (bdryQuery hkL hL j) a₀).probedCells x ∪
        (ds.query (bdryQuery hkL hL ⟨j.1 - 1, by omega⟩) a₀).probedCells x
      else
        (ds.query (bdryQuery hkL hL j) a₀).probedCells x
    have hQcells_card : ∀ (x : Fin n → ZMod m) (j : Fin k), (Qcells x j).card ≤ 2 * t := by
      intro x j
      unfold Qcells
      split_ifs with hj
      · calc ((ds.query (bdryQuery hkL hL j) a₀).probedCells x ∪
              (ds.query (bdryQuery hkL hL ⟨j.1 - 1, by omega⟩) a₀).probedCells x).card
            ≤ ((ds.query (bdryQuery hkL hL j) a₀).probedCells x).card +
              ((ds.query (bdryQuery hkL hL ⟨j.1 - 1, by omega⟩) a₀).probedCells x).card :=
              Finset.card_union_le _ _
          _ ≤ t + t := Nat.add_le_add
              (CellProbeTree.probedCells_card_le (ds.depth_le _ a₀) x)
              (CellProbeTree.probedCells_card_le (ds.depth_le _ a₀) x)
          _ = 2 * t := by ring
      · have h1 := CellProbeTree.probedCells_card_le (ds.depth_le (bdryQuery hkL hL j) a₀) x
        omega
    let badBlocks : (Fin k → Fin L) → (Fin n → ZMod m) → Nat := fun u x =>
      (Finset.univ.filter (fun j : Fin k => ¬ Disjoint (Qcells x j) (Uset u))).card
    -- Step 3: Double-count `badBlocks u x` over all `u : Fin k → Fin L`.
    have htot :
        ∑ u : Fin k → Fin L, (L * ∑ x ∈ ℱ, badBlocks u x) ≤
        (Finset.univ : Finset (Fin k → Fin L)).card * (ℱ.card * k * (2 * t)) := by
      have hswap :
          ∑ u : Fin k → Fin L, (L * ∑ x ∈ ℱ, badBlocks u x) =
          ∑ x ∈ ℱ, ∑ j : Fin k,
            L * (Finset.univ.filter (fun u : Fin k → Fin L =>
              ¬ Disjoint (Qcells x j) (Uset u))).card := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hinner :
            ∑ u : Fin k → Fin L, badBlocks u x =
            ∑ j : Fin k, (Finset.univ.filter (fun u : Fin k → Fin L =>
              ¬ Disjoint (Qcells x j) (Uset u))).card := by
          simp_rw [badBlocks, Finset.card_filter]
          exact Finset.sum_comm
        rw [hinner, Finset.mul_sum]
      rw [hswap]
      have hper : ∀ (x : Fin n → ZMod m) (j : Fin k),
          L * (Finset.univ.filter (fun u : Fin k → Fin L =>
            ¬ Disjoint (Qcells x j) (Uset u))).card ≤ (2 * t) * L ^ k := by
        intro x j
        have hsub :
            Finset.univ.filter (fun u : Fin k → Fin L => ¬ Disjoint (Qcells x j) (Uset u)) ⊆
            (Qcells x j).biUnion (fun p =>
              Finset.univ.filter (fun u : Fin k → Fin L => p ∈ Uset u)) := by
          intro u hu
          rw [Finset.mem_filter, Finset.not_disjoint_iff] at hu
          obtain ⟨p, hpQ, hpU⟩ := hu.2
          exact Finset.mem_biUnion.2 ⟨p, hpQ, Finset.mem_filter.2 ⟨Finset.mem_univ u, hpU⟩⟩
        calc L * (Finset.univ.filter (fun u : Fin k → Fin L =>
                ¬ Disjoint (Qcells x j) (Uset u))).card
            ≤ L * ((Qcells x j).biUnion (fun p =>
                Finset.univ.filter (fun u : Fin k → Fin L => p ∈ Uset u))).card :=
              Nat.mul_le_mul_left L (Finset.card_le_card hsub)
          _ ≤ L * ∑ p ∈ Qcells x j,
                (Finset.univ.filter (fun u : Fin k → Fin L => p ∈ Uset u)).card :=
              Nat.mul_le_mul_left L Finset.card_biUnion_le
          _ = ∑ p ∈ Qcells x j,
                L * (Finset.univ.filter (fun u : Fin k → Fin L => p ∈ Uset u)).card :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _p ∈ Qcells x j, L ^ k :=
              Finset.sum_le_sum fun p _ => mul_card_tuple_mem_blockSet_le hkL p
          _ = (Qcells x j).card * L ^ k := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (2 * t) * L ^ k := Nat.mul_le_mul_right _ (hQcells_card x j)
      calc ∑ x ∈ ℱ, ∑ j : Fin k,
              L * (Finset.univ.filter (fun u : Fin k → Fin L =>
                ¬ Disjoint (Qcells x j) (Uset u))).card
          ≤ ∑ _x ∈ ℱ, ∑ _j : Fin k, ((2 * t) * L ^ k) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => hper x j
        _ = ℱ.card * (k * ((2 * t) * L ^ k)) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ = (Finset.univ : Finset (Fin k → Fin L)).card * (ℱ.card * k * (2 * t)) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
            ring
    have hUne : (Finset.univ : Finset (Fin k → Fin L)).Nonempty :=
      ⟨fun _ => ⟨0, hL⟩, Finset.mem_univ _⟩
    obtain ⟨u₀, _, hu₀⟩ := exists_le_of_sum_le_card_mul Finset.univ _ _ hUne htot
    -- Cancel `2 * t` from `8 * t * ∑ ≤ ℱ.card * k * (2 * t)` to get `4 * ∑ ≤ ℱ.card * k`.
    have h4sum : 4 * ∑ x ∈ ℱ, badBlocks u₀ x ≤ ℱ.card * k := by
      have h2t : 0 < 2 * t := by omega
      have h' : (2 * t) * (4 * ∑ x ∈ ℱ, badBlocks u₀ x) ≤ (2 * t) * (ℱ.card * k) := by
        calc (2 * t) * (4 * ∑ x ∈ ℱ, badBlocks u₀ x)
            = L * ∑ x ∈ ℱ, badBlocks u₀ x := by simp only [L]; ring
          _ ≤ ℱ.card * k * (2 * t) := hu₀
          _ = (2 * t) * (ℱ.card * k) := by ring
      exact Nat.le_of_mul_le_mul_left h' h2t
    -- Step 4: Markov gives `ℱ' ⊆ ℱ` with `ℱ.card ≤ 2 * ℱ'.card` and `badBlocks u₀ x ≤ k - c`.
    let ℱ' : Finset (Fin n → ZMod m) := ℱ.filter (fun x => 2 * badBlocks u₀ x ≤ k)
    have hmarkov : ℱ.card ≤ 2 * ℱ'.card := by
      classical
      have hdiff : k * (ℱ \ ℱ').card ≤ 2 * ∑ x ∈ ℱ, badBlocks u₀ x := by
        calc k * (ℱ \ ℱ').card
            = ∑ _x ∈ ℱ \ ℱ', k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ ℱ \ ℱ', (2 * badBlocks u₀ x) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hnot : ¬ (2 * badBlocks u₀ x ≤ k) := fun hle =>
                (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hx).1, hle⟩)
              omega
          _ ≤ ∑ x ∈ ℱ, (2 * badBlocks u₀ x) := Finset.sum_le_sum_of_subset Finset.sdiff_subset
          _ = 2 * ∑ x ∈ ℱ, badBlocks u₀ x := by rw [← Finset.mul_sum]
      have hsdiff : (ℱ \ ℱ').card = ℱ.card - ℱ'.card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      have h2 : k * (2 * (ℱ.card - ℱ'.card)) ≤ k * ℱ.card := by
        calc k * (2 * (ℱ.card - ℱ'.card))
            = 2 * (k * (ℱ \ ℱ').card) := by rw [hsdiff]; ring
          _ ≤ 2 * (2 * ∑ x ∈ ℱ, badBlocks u₀ x) := Nat.mul_le_mul_left 2 hdiff
          _ = 4 * ∑ x ∈ ℱ, badBlocks u₀ x := by ring
          _ ≤ ℱ.card * k := h4sum
          _ = k * ℱ.card := by ring
      have hcancel := Nat.le_of_mul_le_mul_left h2 hk1
      have hle' : ℱ'.card ≤ ℱ.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    -- Step 5: Bound `ℱ'.card ≤ m ^ (n - c)` by fiber-counting over `known = restrictOutside (Uset u₀)`.
    let U := Uset u₀
    have hUcard : U.card = k := hUset_card u₀
    have hkc : c ≤ k := by omega
    have hkn : k ≤ n := by
      have : k * 1 ≤ k * L := Nat.mul_le_mul_left k hL
      omega
    have hℱ'_le : ℱ'.card ≤ m ^ (n - c) := by
      -- Partition `ℱ'` by `restrictOutside U x`.
      have hpart :
          ℱ'.card = ∑ known : {i : Fin n // i ∉ U} → ZMod m,
            (ℱ'.filter (fun x => restrictOutside U x = known)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp
        · intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne ((Finset.mem_filter.1 hx1).2.symm.trans (Finset.mem_filter.1 hx2).2)
      -- Each fiber has size at most `m ^ (k - c)`.
      have hfiber : ∀ known : {i : Fin n // i ∉ U} → ZMod m,
          (ℱ'.filter (fun x => restrictOutside U x = known)).card ≤ m ^ (k - c) := by
        intro known
        set fib := ℱ'.filter (fun x => restrictOutside U x = known)
        by_cases hfib_emp : fib = ∅
        · rw [hfib_emp, Finset.card_empty]; exact Nat.zero_le _
        · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.2 hfib_emp
          -- Define the set of non-recoverable blocks purely from `known` via `evalPartial`.
          let badSet : Finset (Fin k) := Finset.univ.filter (fun j : Fin k =>
            (ds.query (bdryQuery hkL hL j) a₀).evalPartial U known = none ∨
            (∃ hj : 0 < j.1,
              (ds.query (bdryQuery hkL hL ⟨j.1 - 1, by omega⟩) a₀).evalPartial U known = none))
          -- Show `j ∈ badSet ↔ ¬ Disjoint (Qcells x j) U` for every `x ∈ fib`.
          have hbad_iff : ∀ x ∈ fib, ∀ j : Fin k,
              j ∈ badSet ↔ ¬ Disjoint (Qcells x j) U := by
            intro x hx j
            have hxk : restrictOutside U x = known := (Finset.mem_filter.1 hx).2
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, ← hxk]
            have heval_none : ∀ (q : Fin n),
                (ds.query q a₀).evalPartial U (restrictOutside U x) = none ↔
                  ¬ Disjoint ((ds.query q a₀).probedCells x) U := by
              intro q
              constructor
              · intro hnone hdisj
                have hsome := (ds.query q a₀).evalPartial_of_disjoint U x hdisj
                rw [hnone] at hsome
                cases hsome
              · intro hnd
                exact (ds.query q a₀).evalPartial_eq_none_of_not_disjoint U x hnd
            unfold Qcells
            by_cases hj : 0 < j.1
            · simp only [hj, dite_true, Finset.disjoint_union_left, not_and_or]
              constructor
              · rintro (h1 | ⟨_, h2⟩)
                · exact Or.inl ((heval_none _).1 h1)
                · exact Or.inr ((heval_none _).1 h2)
              · rintro (h1 | h2)
                · exact Or.inl ((heval_none _).2 h1)
                · exact Or.inr ⟨trivial, (heval_none _).2 h2⟩
            · simp only [hj, dite_false]
              constructor
              · rintro (h1 | ⟨hj', _⟩)
                · exact (heval_none _).1 h1
                · exact hj'.elim
              · intro h1
                exact Or.inl ((heval_none _).2 h1)
          -- Therefore `badSet.card = badBlocks u₀ x₀ ≤ k - c`.
          have hbad_le : badSet.card ≤ k - c := by
            have heq : badSet = Finset.univ.filter (fun j : Fin k => ¬ Disjoint (Qcells x₀ j) U) := by
              ext j
              simpa [Finset.mem_filter] using hbad_iff x₀ hx₀ j
            have h2b : 2 * badBlocks u₀ x₀ ≤ k :=
              (Finset.mem_filter.1 (Finset.mem_filter.1 hx₀).1).2
            have hbc : badSet.card = badBlocks u₀ x₀ := by rw [heq]
            omega
          -- Show `x ↦ (fun j : badSet => x (blockIdx hkL j.1 (u₀ j.1)))` is injective on `fib`.
          have hinj_fib :
              Function.Injective (fun x : fib => fun j : badSet =>
                x.1 (blockIdx hkL j.1 (u₀ j.1))) := by
            intro x₁ x₂ heq
            apply Subtype.ext
            have hx₁ℱ' : x₁.1 ∈ ℱ' := (Finset.mem_filter.1 x₁.2).1
            have hx₂ℱ' : x₂.1 ∈ ℱ' := (Finset.mem_filter.1 x₂.2).1
            have hx₁ℱ : x₁.1 ∈ ℱ := (Finset.mem_filter.1 hx₁ℱ').1
            have hx₂ℱ : x₂.1 ∈ ℱ := (Finset.mem_filter.1 hx₂ℱ').1
            have ha₁ : ds.aux x₁.1 = a₀ := (Finset.mem_filter.1 hx₁ℱ).2
            have ha₂ : ds.aux x₂.1 = a₀ := (Finset.mem_filter.1 hx₂ℱ).2
            have hk₁ : restrictOutside U x₁.1 = known := (Finset.mem_filter.1 x₁.2).2
            have hk₂ : restrictOutside U x₂.1 = known := (Finset.mem_filter.1 x₂.2).2
            have houtside : ∀ i : Fin n, i ∉ U → x₁.1 i = x₂.1 i := by
              intro i hi
              have h1 : restrictOutside U x₁.1 ⟨i, hi⟩ = known ⟨i, hi⟩ := congrFun hk₁ ⟨i, hi⟩
              have h2 : restrictOutside U x₂.1 ⟨i, hi⟩ = known ⟨i, hi⟩ := congrFun hk₂ ⟨i, hi⟩
              exact h1.trans h2.symm
            funext i
            by_cases hiU : i ∈ U
            · obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hiU
              rw [← hj]
              by_cases hjbad : j ∈ badSet
              · exact congrFun heq ⟨j, hjbad⟩
              · -- Block `j` is recoverable from `known`: its boundary queries avoid `U`!
                have hdisj_j : Disjoint (Qcells x₁.1 j) U := by
                  have hiff := hbad_iff x₁.1 x₁.2 j
                  tauto
                -- Helper: if `Disjoint (probedCells x₁) U`, then `prefixSum x₁ q = prefixSum x₂ q`.
                have hq_eq : ∀ q : Fin n,
                    Disjoint ((ds.query q a₀).probedCells x₁.1) U →
                    prefixSumTarget n m x₁.1 q = prefixSumTarget n m x₂.1 q := by
                  intro q hdq
                  have hsubC : (ds.query q a₀).probedCells x₁.1 ⊆ Finset.univ \ U := by
                    intro r hr
                    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ r, Finset.disjoint_left.1 hdq hr⟩
                  have hev := (ds.query q a₀).eval_eq_of_agrees_on_probed x₁.1 x₂.1
                    (Finset.univ \ U) hsubC (fun r hr => houtside r (Finset.mem_sdiff.1 hr).2)
                  rw [← ds.correct x₁.1 q, ← ds.correct x₂.1 q, ha₁, ha₂, hev]
                -- Therefore the block sums for `x₁` and `x₂` on block `j` are equal!
                have hbsum :
                    ∑ o : Fin L, x₁.1 (blockIdx hkL j o) =
                    ∑ o : Fin L, x₂.1 (blockIdx hkL j o) := by
                  by_cases hj0 : 0 < j.1
                  · have hd1 : Disjoint ((ds.query (bdryQuery hkL hL j) a₀).probedCells x₁.1) U ∧
                        Disjoint ((ds.query (bdryQuery hkL hL ⟨j.1 - 1, by omega⟩) a₀).probedCells x₁.1) U := by
                      unfold Qcells at hdisj_j
                      simpa [hj0, Finset.disjoint_union_left] using hdisj_j
                    rw [blockSum_succ hkL hL j hj0 x₁.1, blockSum_succ hkL hL j hj0 x₂.1,
                      hq_eq _ hd1.1, hq_eq _ hd1.2]
                  · have hjz : j = ⟨0, hk1⟩ := Fin.ext (by dsimp only; omega)
                    subst hjz
                    have hd1 : Disjoint ((ds.query (bdryQuery hkL hL ⟨0, hk1⟩) a₀).probedCells x₁.1) U := by
                      unfold Qcells at hdisj_j
                      simpa using hdisj_j
                    rw [blockSum_zero hkL hL hk1 x₁.1, blockSum_zero hkL hL hk1 x₂.1,
                      hq_eq _ hd1]
                -- All other offsets `o ≠ u₀ j` lie outside `U`, so `x₁` and `x₂` agree on them!
                have hother : ∀ o ∈ (Finset.univ : Finset (Fin L)).erase (u₀ j),
                    x₁.1 (blockIdx hkL j o) = x₂.1 (blockIdx hkL j o) := by
                  intro o ho
                  have hone : o ≠ u₀ j := (Finset.mem_erase.1 ho).1
                  apply houtside
                  intro hmem
                  obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 hmem
                  have ⟨hjeq, hoeq⟩ := blockIdx_injective hkL hj'
                  subst hjeq
                  exact hone hoeq.symm
                have hsplit1 := (Finset.add_sum_erase (Finset.univ : Finset (Fin L))
                  (fun o => x₁.1 (blockIdx hkL j o)) (Finset.mem_univ (u₀ j))).symm
                have hsplit2 := (Finset.add_sum_erase (Finset.univ : Finset (Fin L))
                  (fun o => x₂.1 (blockIdx hkL j o)) (Finset.mem_univ (u₀ j))).symm
                rw [hsplit1, hsplit2, Finset.sum_congr rfl hother] at hbsum
                exact add_right_cancel hbsum
            · exact houtside i hiU
          -- Cardinality of `fib` is bounded by `m ^ badSet.card ≤ m ^ (k - c)`.
          have hcard_fib : fib.card ≤ m ^ badSet.card := by
            have h := Fintype.card_le_of_injective
              (fun x : fib => fun j : badSet => x.1 (blockIdx hkL j.1 (u₀ j.1))) hinj_fib
            simpa [Fintype.card_coe, Fintype.card_fun, ZMod.card] using h
          exact le_trans hcard_fib (Nat.pow_le_pow_right (by omega) hbad_le)
      rw [hpart]
      calc ∑ known : {i : Fin n // i ∉ U} → ZMod m,
              (ℱ'.filter (fun x => restrictOutside U x = known)).card
          ≤ ∑ _known : {i : Fin n // i ∉ U} → ZMod m, m ^ (k - c) :=
            Finset.sum_le_sum fun known _ => hfiber known
        _ = Fintype.card ({i : Fin n // i ∉ U} → ZMod m) * m ^ (k - c) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = m ^ (n - k) * m ^ (k - c) := by
            rw [card_outside_fun U, hUcard, ZMod.card]
        _ = m ^ ((n - k) + (k - c)) := by rw [← pow_add]
        _ = m ^ (n - c) := by congr 1; omega
    -- Step 6: Combine `m^n ≤ |Aux| * ℱ.card ≤ 2 * |Aux| * ℱ'.card ≤ 2 * |Aux| * m^(n - c)`.
    have hmn_pos : 0 < m ^ (n - c) := pow_pos (by omega) _
    have hcn : c ≤ n := le_trans hkc hkn
    have hfinal : m ^ (n - c) * m ^ c ≤ m ^ (n - c) * (2 * Fintype.card Aux) := by
      calc m ^ (n - c) * m ^ c
          = m ^ ((n - c) + c) := by rw [← pow_add]
        _ = m ^ n := by rw [Nat.sub_add_cancel hcn]
        _ ≤ Fintype.card Aux * ℱ.card := hℱ_lb
        _ ≤ Fintype.card Aux * (2 * ℱ'.card) := Nat.mul_le_mul_left _ hmarkov
        _ ≤ Fintype.card Aux * (2 * m ^ (n - c)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hℱ'_le)
        _ = m ^ (n - c) * (2 * Fintype.card Aux) := by ring
    exact Nat.le_of_mul_le_mul_left hfinal hmn_pos

/-- Convert a `ZMod 2` value to `Bool` (`1 ↦ true`, `0 ↦ false`). -/
private def zmod2ToBool (v : ZMod 2) : Bool := decide (v = 1)

/-- Convert a `Bool` to `ZMod 2` (`true ↦ 1`, `false ↦ 0`). -/
private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem boolToZMod2_zmod2ToBool (v : ZMod 2) : boolToZMod2 (zmod2ToBool v) = v := by
  fin_cases v <;> rfl

/-- Reinterpret a `CellProbeTree n Bool A` as a `CellProbeTree n (ZMod 2) A` along `zmod2ToBool`. -/
private def treeOfBoolAlphabet {n : Nat} {A : Type} :
    CellProbeTree n Bool A → CellProbeTree n (ZMod 2) A
  | .leaf ans => .leaf ans
  | .branch c next => .branch c (fun v => treeOfBoolAlphabet (next (zmod2ToBool v)))

private theorem eval_treeOfBoolAlphabet {n : Nat} {A : Type}
    (T : CellProbeTree n Bool A) (x : Fin n → ZMod 2) :
    (treeOfBoolAlphabet T).eval x = T.eval (fun i => zmod2ToBool (x i)) := by
  induction T with
  | leaf _ => rfl
  | branch c next ih => exact ih (zmod2ToBool (x c))

private theorem hasDepthLe_treeOfBoolAlphabet {n : Nat} {A : Type}
    {T : CellProbeTree n Bool A} {t : Nat} (h : T.HasDepthLe t) :
    (treeOfBoolAlphabet T).HasDepthLe t := by
  induction h with
  | leaf ans t => exact .leaf ans t
  | branch c next t _ ih =>
      exact .branch c (fun v => treeOfBoolAlphabet (next (zmod2ToBool v))) t
        (fun v => ih (zmod2ToBool v))

/-- **Systematic Prefix-Parity Lower Bound (Binary Bit-Vector Form):**
Any adaptive `t`-probe `SystematicDS n Bool (Fin n) (ZMod 2) Aux t (prefixParityTarget n)`
satisfies `2 ^ ((n / (8 * t) + 1) / 2) ≤ 2 * |Aux|`. -/
theorem gm07_systematic_prefixParity_pow_bound
    {n t : Nat} {Aux : Type} [Fintype Aux] [DecidableEq Aux] (ht : 1 ≤ t)
    (ds : SystematicDS n Bool (Fin n) (ZMod 2) Aux t (prefixParityTarget n)) :
    2 ^ ((n / (8 * t) + 1) / 2) ≤ 2 * Fintype.card Aux := by
  let ds2 : SystematicDS n (ZMod 2) (Fin n) (ZMod 2) Aux t (prefixSumTarget n 2) :=
    { aux := fun x => ds.aux (fun i => zmod2ToBool (x i))
      query := fun q a => treeOfBoolAlphabet (ds.query q a)
      depth_le := fun q a => hasDepthLe_treeOfBoolAlphabet (ds.depth_le q a)
      correct := fun x q => by
        rw [eval_treeOfBoolAlphabet, ds.correct]
        unfold prefixParityTarget prefixSumTarget
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · exact boolToZMod2_zmod2ToBool (x j)
        · rfl }
  exact gm07_systematic_prefixSum_pow_bound (m := 2) (by omega) ht ds2

/-- **Systematic Bit-Vector `Rank` Lower Bound:**
Any adaptive `t`-probe `SystematicDS n Bool (Fin n) Nat Aux t (bitRankTarget n)` satisfies
`2 ^ ((n / (8 * t) + 1) / 2) ≤ 2 * |Aux|`. -/
theorem gm07_systematic_bitRank_pow_bound
    {n t : Nat} {Aux : Type} [Fintype Aux] [DecidableEq Aux] (ht : 1 ≤ t)
    (ds : SystematicDS n Bool (Fin n) Nat Aux t (bitRankTarget n)) :
    2 ^ ((n / (8 * t) + 1) / 2) ≤ 2 * Fintype.card Aux := by
  let dsPar : SystematicDS n Bool (Fin n) (ZMod 2) Aux t (prefixParityTarget n) :=
    { aux := ds.aux
      query := fun q a => (ds.query q a).map (fun v : Nat => (v : ZMod 2))
      depth_le := fun q a => (ds.depth_le q a).map _
      correct := fun x q => by
        rw [CellProbeTree.eval_map, ds.correct, bitRankTarget_cast_zmod2] }
  exact gm07_systematic_prefixParity_pow_bound ht dsPar

/-! ### Section 5: Matching Constructive Upper Bounds & Non-Systematic Separation -/

/-- Helper tree: starting from an accumulator `acc`, probe cells `start, start + 1, ..., start + len - 1`
and return `acc + ∑_{r < len} step (raw (start + r))`. -/
private def sumRangeTree {n : Nat} {W A : Type} [Add A] (step : W → A)
    (start : Nat) : (len : Nat) → (hbound : start + len ≤ n) → A → CellProbeTree n W A
  | 0, _, acc => .leaf acc
  | len + 1, hbound, acc =>
      .branch ⟨start, by omega⟩ (fun v =>
        sumRangeTree step (start + 1) len (by omega) (acc + step v))

private theorem sumRangeTree_depth {n : Nat} {W A : Type} [Add A] (step : W → A)
    (start len : Nat) (hbound : start + len ≤ n) (acc : A) :
    (sumRangeTree step start len hbound acc).HasDepthLe len := by
  induction len generalizing start acc with
  | zero => exact .leaf acc 0
  | succ l ih =>
      exact .branch ⟨start, by omega⟩ _ l (fun v => ih (start + 1) (by omega) (acc + step v))

private theorem sumRangeTree_eval {n : Nat} {W A : Type} [AddCommMonoid A] (step : W → A)
    (start len : Nat) (hbound : start + len ≤ n) (acc : A) (raw : Fin n → W) :
    (sumRangeTree step start len hbound acc).eval raw =
      acc + ∑ i : Fin n, if start ≤ i.1 ∧ i.1 < start + len then step (raw i) else 0 := by
  induction len generalizing start acc with
  | zero =>
      simp only [sumRangeTree, CellProbeTree.eval, add_zero]
      have hzero :
          ∑ i : Fin n, (if start ≤ i.1 ∧ i.1 < start then step (raw i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs <;> first | omega | rfl
      rw [hzero, add_zero]
  | succ l ih =>
      simp only [sumRangeTree, CellProbeTree.eval]
      rw [ih (start + 1) (by omega) (acc + step (raw ⟨start, by omega⟩))]
      rw [add_assoc]
      congr 1
      have hsplit :
          ∑ i : Fin n, (if start ≤ i.1 ∧ i.1 < start + (l + 1) then step (raw i) else 0) =
          step (raw ⟨start, by omega⟩) +
          ∑ i : Fin n, (if start + 1 ≤ i.1 ∧ i.1 < start + 1 + l then step (raw i) else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨start, by omega⟩ : Fin n))]
        have h0 : start ≤ start ∧ start < start + (l + 1) := ⟨le_rfl, by omega⟩
        simp only [h0]
        congr 1
        have h1 :
            (∑ i : Fin n, if start + 1 ≤ i.1 ∧ i.1 < start + 1 + l then step (raw i) else 0) =
            ∑ i ∈ Finset.univ.erase (⟨start, by omega⟩ : Fin n),
              if start + 1 ≤ i.1 ∧ i.1 < start + 1 + l then step (raw i) else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨start, by omega⟩ : Fin n))]
          simp
        rw [h1]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.1 ≠ start := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
        split_ifs <;> first | rfl | omega
      rw [hsplit]

/-- **Constructive Block-Checkpoint Upper Bound for Systematic `PrefixSum` over `ZMod m`:**
For any `n, m` and probe budget `t ≥ 1`, storing `n / t` checkpoint elements of `ZMod m`
(cardinality `m ^ (n / t)`, i.e. `r = n / t` bits when `m = 2`) solves `prefixSumTarget n m`
systematically in at most `t` raw cell probes. -/
def prefixSum_systematic_upper_bound (n m t : Nat) (ht : 1 ≤ t) :
    SystematicDS n (ZMod m) (Fin n) (ZMod m) (Fin (n / t) → ZMod m) t (prefixSumTarget n m) where
  aux x b :=
    prefixSumTarget n m x ⟨(b.1 + 1) * t - 1, by
      have hb : b.1 + 1 ≤ n / t := b.2
      have hmul : (b.1 + 1) * t ≤ (n / t) * t := Nat.mul_le_mul_right t hb
      have hdiv : (n / t) * t ≤ n := Nat.div_mul_le_self n t
      have hpos : 1 ≤ (b.1 + 1) * t := Nat.mul_pos (Nat.succ_pos b.1) ht
      omega⟩
  query i a :=
    let b := i.1 / t
    let start := b * t
    let len := i.1 - start + 1
    let init : ZMod m :=
      if hb : 0 < b then
        a ⟨b - 1, by
          have hi : i.1 < n := i.2
          have hbt : b * t ≤ i.1 := Nat.div_mul_le_self i.1 t
          have hlt : b ≤ n / t := Nat.div_le_div_right (Nat.le_of_lt hi)
          omega⟩
      else 0
    sumRangeTree id start len (by
      have hbt : b * t ≤ i.1 := Nat.div_mul_le_self i.1 t
      have hi : i.1 < n := i.2
      omega) init
  depth_le i a := by
    dsimp only
    apply CellProbeTree.HasDepthLe.mono (sumRangeTree_depth id _ _ _ _)
    have hrem : i.1 - (i.1 / t) * t = i.1 % t := by
      have := Nat.div_add_mod i.1 t
      have hm : i.1 / t * t = t * (i.1 / t) := Nat.mul_comm _ _
      omega
    have hmod : i.1 % t < t := Nat.mod_lt i.1 ht
    omega
  correct x i := by
    dsimp only
    rw [sumRangeTree_eval]
    have hbt : (i.1 / t) * t ≤ i.1 := Nat.div_mul_le_self i.1 t
    have hi : i.1 < n := i.2
    have hadd_len : (i.1 / t) * t + (i.1 - (i.1 / t) * t + 1) = i.1 + 1 := by omega
    rw [hadd_len]
    by_cases hb0 : 0 < i.1 / t
    · simp only [hb0, dite_true]
      unfold prefixSumTarget
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hckpt : (i.1 / t - 1 + 1) * t - 1 = (i.1 / t) * t - 1 := by
        have : i.1 / t - 1 + 1 = i.1 / t := by omega
        rw [this]
      have hpos_bt : 1 ≤ (i.1 / t) * t := Nat.mul_pos hb0 ht
      dsimp only
      split_ifs <;> first | omega | simp
    · simp only [hb0, dite_false, zero_add]
      have hb_zero : i.1 / t = 0 := Nat.eq_zero_of_not_pos hb0
      unfold prefixSumTarget
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb_zero, zero_mul, id]
      split_ifs <;> first | rfl | omega

/-- **Constructive Block-Checkpoint Upper Bound for Systematic `PrefixParity`:**
Storing `n / t` auxiliary bits (`Aux = Fin (n / t) → Bool`, i.e., `2^(n / t)` states) solves
`prefixParityTarget n` systematically in at most `t` raw bit probes. -/
def prefixParity_systematic_upper_bound (n t : Nat) (ht : 1 ≤ t) :
    SystematicDS n Bool (Fin n) (ZMod 2) (Fin (n / t) → Bool) t (prefixParityTarget n) where
  aux x b :=
    zmod2ToBool (prefixParityTarget n x ⟨(b.1 + 1) * t - 1, by
      have hb : b.1 + 1 ≤ n / t := b.2
      have hmul : (b.1 + 1) * t ≤ (n / t) * t := Nat.mul_le_mul_right t hb
      have hdiv : (n / t) * t ≤ n := Nat.div_mul_le_self n t
      have hpos : 1 ≤ (b.1 + 1) * t := Nat.mul_pos (Nat.succ_pos b.1) ht
      omega⟩)
  query i a :=
    let b := i.1 / t
    let start := b * t
    let len := i.1 - start + 1
    let init : ZMod 2 :=
      if hb : 0 < b then
        boolToZMod2 (a ⟨b - 1, by
          have hi : i.1 < n := i.2
          have hlt : b ≤ n / t := Nat.div_le_div_right (Nat.le_of_lt hi)
          omega⟩)
      else 0
    sumRangeTree boolToZMod2 start len (by
      have hbt : b * t ≤ i.1 := Nat.div_mul_le_self i.1 t
      have hi : i.1 < n := i.2
      omega) init
  depth_le i a := by
    dsimp only
    apply CellProbeTree.HasDepthLe.mono (sumRangeTree_depth boolToZMod2 _ _ _ _)
    have hrem : i.1 - (i.1 / t) * t = i.1 % t := by
      have := Nat.div_add_mod i.1 t
      have hm : i.1 / t * t = t * (i.1 / t) := Nat.mul_comm _ _
      omega
    have hmod : i.1 % t < t := Nat.mod_lt i.1 ht
    omega
  correct x i := by
    dsimp only
    rw [sumRangeTree_eval]
    have hbt : (i.1 / t) * t ≤ i.1 := Nat.div_mul_le_self i.1 t
    have hi : i.1 < n := i.2
    have hadd_len : (i.1 / t) * t + (i.1 - (i.1 / t) * t + 1) = i.1 + 1 := by omega
    rw [hadd_len]
    by_cases hb0 : 0 < i.1 / t
    · simp only [hb0, dite_true, boolToZMod2_zmod2ToBool]
      unfold prefixParityTarget prefixSumTarget
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hckpt : (i.1 / t - 1 + 1) * t - 1 = (i.1 / t) * t - 1 := by
        have : i.1 / t - 1 + 1 = i.1 / t := by omega
        rw [this]
      have hpos_bt : 1 ≤ (i.1 / t) * t := Nat.mul_pos hb0 ht
      dsimp only
      simp only [boolToZMod2]
      split_ifs <;> first | omega | simp
    · simp only [hb0, dite_false, zero_add]
      have hb_zero : i.1 / t = 0 := Nat.eq_zero_of_not_pos hb0
      unfold prefixParityTarget prefixSumTarget
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb_zero, zero_mul, boolToZMod2]
      split_ifs <;> first | rfl | omega

/-- **Constructive Block-Checkpoint Upper Bound for Systematic Bit-Vector `Rank`:**
Storing `n / t` checkpoint counts in `Fin (n + 1)` solves `bitRankTarget n` systematically in
at most `t` raw bit probes. -/
def bitRank_systematic_upper_bound (n t : Nat) (ht : 1 ≤ t) :
    SystematicDS n Bool (Fin n) Nat (Fin (n / t) → Fin (n + 1)) t (bitRankTarget n) where
  aux x b :=
    ⟨bitRankTarget n x ⟨(b.1 + 1) * t - 1, by
      have hb : b.1 + 1 ≤ n / t := b.2
      have hmul : (b.1 + 1) * t ≤ (n / t) * t := Nat.mul_le_mul_right t hb
      have hdiv : (n / t) * t ≤ n := Nat.div_mul_le_self n t
      have hpos : 1 ≤ (b.1 + 1) * t := Nat.mul_pos (Nat.succ_pos b.1) ht
      omega⟩, by
      unfold bitRankTarget
      have hle : (Finset.univ.filter (fun j : Fin n =>
          j.1 ≤ (b.1 + 1) * t - 1 ∧ x j = true)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      exact Nat.lt_succ_of_le hle⟩
  query i a :=
    let b := i.1 / t
    let start := b * t
    let len := i.1 - start + 1
    let init : Nat :=
      if hb : 0 < b then
        (a ⟨b - 1, by
          have hi : i.1 < n := i.2
          have hlt : b ≤ n / t := Nat.div_le_div_right (Nat.le_of_lt hi)
          omega⟩).1
      else 0
    sumRangeTree (fun v : Bool => if v then 1 else 0) start len (by
      have hbt : b * t ≤ i.1 := Nat.div_mul_le_self i.1 t
      have hi : i.1 < n := i.2
      omega) init
  depth_le i a := by
    dsimp only
    apply CellProbeTree.HasDepthLe.mono (sumRangeTree_depth _ _ _ _ _)
    have hrem : i.1 - (i.1 / t) * t = i.1 % t := by
      have := Nat.div_add_mod i.1 t
      have hm : i.1 / t * t = t * (i.1 / t) := Nat.mul_comm _ _
      omega
    have hmod : i.1 % t < t := Nat.mod_lt i.1 ht
    omega
  correct x i := by
    dsimp only
    rw [sumRangeTree_eval]
    have hbt : (i.1 / t) * t ≤ i.1 := Nat.div_mul_le_self i.1 t
    have hi : i.1 < n := i.2
    have hadd_len : (i.1 / t) * t + (i.1 - (i.1 / t) * t + 1) = i.1 + 1 := by omega
    rw [hadd_len]
    by_cases hb0 : 0 < i.1 / t
    · simp only [hb0, dite_true]
      unfold bitRankTarget
      simp_rw [Finset.card_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hckpt : (i.1 / t - 1 + 1) * t - 1 = (i.1 / t) * t - 1 := by
        have : i.1 / t - 1 + 1 = i.1 / t := by omega
        rw [this]
      have hpos_bt : 1 ≤ (i.1 / t) * t := Nat.mul_pos hb0 ht
      cases x j with
      | false => simp
      | true => simp; split_ifs <;> first | rfl | omega
    · simp only [hb0, dite_false, zero_add]
      have hb_zero : i.1 / t = 0 := Nat.eq_zero_of_not_pos hb0
      unfold bitRankTarget
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb_zero, zero_mul]
      cases x j <;> simp

/-- **Non-Systematic Zero-Redundancy `1`-Probe Upper Bound for `PrefixSum`:**
Storing the prefix-sum array directly in `n` cells of `ZMod m` gives a non-systematic
`SuccinctDS` with **zero redundancy** (`|W|^s = |D|`, i.e., `r = 0`) and **`t = 1`** cell probe. -/
def prefixSum_nonsystematic_zero_redundancy (n m : Nat) :
    SuccinctDS (Fin n → ZMod m) (Fin n) (ZMod m) n (ZMod m) 1 (prefixSumTarget n m) where
  encode x i := prefixSumTarget n m x i
  query i := .branch i .leaf
  depth_le i := .branch i .leaf 0 (fun v => .leaf v 0)
  correct _ _ := rfl

/-- The non-systematic `PrefixSum` structure has literally zero bits of redundancy (`r = 0`). -/
theorem prefixSum_nonsystematic_has_zero_redundancy (n m : Nat) [NeZero m] :
    HasRedundancyBits (Fin n → ZMod m) n (ZMod m) 0 := by
  unfold HasRedundancyBits
  simp [Fintype.card_fin]

/-- **Non-Systematic Zero-Redundancy `1`-Probe Upper Bound for `PrefixParity`:**
Storing the prefix-parity bit-vector directly in `n` bits gives `r = 0` redundancy and `t = 1`
bit probe. -/
def prefixParity_nonsystematic_zero_redundancy (n : Nat) :
    SuccinctDS (Fin n → Bool) (Fin n) (ZMod 2) n Bool 1 (prefixParityTarget n) where
  encode x i := zmod2ToBool (prefixParityTarget n x i)
  query i := .branch i (fun b => .leaf (boolToZMod2 b))
  depth_le i := .branch i _ 0 (fun b => .leaf (boolToZMod2 b) 0)
  correct x i := by
    simp [CellProbeTree.eval, boolToZMod2_zmod2ToBool]

/-- The non-systematic `PrefixParity` structure has literally zero bits of redundancy (`r = 0`). -/
theorem prefixParity_nonsystematic_has_zero_redundancy (n : Nat) :
    HasRedundancyBits (Fin n → Bool) n Bool 0 := by
  unfold HasRedundancyBits
  simp [Fintype.card_fin]

end PNP.GM07CodeRedundancyTradeoffCore
