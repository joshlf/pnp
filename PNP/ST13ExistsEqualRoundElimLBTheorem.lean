/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ST13SparseDisjointnessProtocolCore
import PNP.ST13DiscreteGridIsoperimetricCore
import PNP.ST13ExistsEqualRoundElimCore
import PNP.MNSW98RoundEliminationCore
import PNP.RandomizedQueryAndCommCore
import PNP.IK10MomentMethodChernoffCore

/-!
# Exists-Equal Round-Elimination `Ω(n log^(r) n)` LB (`ST13`, Lemma 8, Lemma 11, Theorems 4–5, Corollary 1)

This module completes Sections 3–4 (Lemmas 8, 10–11, Theorems 4–5, and Corollary 1) of
Mert Sağlam and Gábor Tardos, *"On the communication complexity of sparse set disjointness and
exists-equal problems"*, *FOCS 2013* (`doi:10.1109/focs.2013.78`, `arXiv:1304.1217v1`), atop
`PNP.ST13ExistsEqualRoundElimCore`:

1. **Repaired `[ST13-E1]` Level-Set Uniformity (`st13_lemma8_y_uniform`):**
   - Formalizes pushforward conditional entropy chain rules and Shearer averaging over `LSubSet`
     to prove `H(Y | X') ≥ 5 m ln t - 150` under `Match(u, v) = R`, `1448 ≤ M`, `80M ≤ k ≤ 81M`,
     and `M ≥ 100 ln(5m)`.
2. **Terminal `0`-Round LB & Round Elimination Lemma (`st13_lemma10_terminal`, `st13_lemma11_round_elim`):**
   - Establishes `[ST13-E3]` non-circular constants `ε_0`, `R_0`, `k_0 = 100 ⌈ln(2 R_0 / ε_0)⌉`,
     majority-amplified simulation, and KL data-processing round elimination.
3. **Main `Ω(n log^(r) n)` Lower Bounds (`st13_theorem5_det_lb`, `st13_theorem4_bpp_lb`, & Corollary 1):**
   - Proves deterministic and `1/3`-error `r`-round lower bounds `Ω(n log^(r) n)` and the
     `r ≥ log* n - O(1)` round lower bound for `O(n)`-bit messages.
-/

set_option autoImplicit false

namespace PNP.ST13ExistsEqualRoundElimLBTheorem

open scoped BigOperators
open PNP.ST13SparseDisjointnessProtocolCore (eeFn eeFn_symm expIterN expIterR expIterN_cast
  expIterN_pos expIterN_mono_right expIterN_two_ge expIterR_pos expIterR_mono
  expIterR_logIter_eq logIter logIter_ge_two_of_expIterR_le one_le_logIter_of_le_logStarN
  logIter_mono logIter_expIterR logStarN logStarN_le_iff expIterN_le_of_le_logStarN
  expIterN_le_of_lt_logStarN Player PlayerInput RoundCommProtocol PubRandRoundProtocol)
open PNP.ST13DiscreteGridIsoperimetricCore (GridVec muGrid matchCountOn ballI logZero
  st13_theorem3_isoperimetry gridMarg gridSubEntropy isDist_gridMarg st13_lemma1_shearer
  pairMargA pairMargB condPairB condEntropyPair isDist_pairMargA isDist_condPairB
  entropy_pair_eq_add_cond condEntropyPair_le_entropy_B condEntropyPair_of_proj_le
  klDivBin st13_lemma7_kl_err pushFinDist entropy_geom_cap)
open PNP.ST13ExistsEqualRoundElimCore (parallelCompose parallelCompose_eval
  parallelCompose_maxMsgBits collapseZero collapseZero_eval majBool coin_maj_hoeffding_le
  eeRowErr eeUnifErr eeUnifErrAny eeUnifErrAny_swapPlayers eeUnifErrAny_eq_avg_rowErr
  st13_lemma2_determine_s card_grid_eqOn choose_le_three_div_pow
  one_sub_inv4_pow_bounds pow_one_sub_gt_77 zeroRound_elem_err_ge_022
  st13_theorem2_elem_det st13_theorem2_elem_bpp EmbedCtx LSubSet EmbedRawSeed
  MatchSimSeed probEvent_eq_expect_ite probEvent_bool_add choose_sub_both_div_le
  card_lSubset entropy_le_log_support st13_lemma6_error st13_lemma9_x_uniform)
open PNP.MNSW98RoundEliminationCore (IsDist unifDist isDist_unifDist klDiv entropy
  entropy_le_log_card exists_le_of_weighted_sum_le)
open PNP.RandomizedQueryAndCommCore (InputDist detCommDistErr HasDistCCCost)
open PNP.CommunicationComplexityClassesCore (HasBPPCost countFin)
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist probEvent expect)

section LevelSetAndElimination

/-- Pushforward distribution of finite law `p : S → ℝ` along `φ : S → A`. -/
noncomputable def pushMapDist {S A : Type} [Fintype S] (p : S → ℝ) (φ : S → A) : A → ℝ := by
  classical
  exact fun a => ∑ s ∈ Finset.univ.filter (fun s => φ s = a), p s

private theorem isDist_pushMapDist {S A : Type} [Fintype S] [Fintype A]
    {p : S → ℝ} (hp : IsDist p) (φ : S → A) : IsDist (pushMapDist p φ) := by
  classical
  refine ⟨fun _ => Finset.sum_nonneg fun _ _ => hp.nonneg _, ?_⟩
  unfold pushMapDist
  rw [Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)]
  exact hp.sum_eq_one

private theorem pushMapDist_margA {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    (p : S → ℝ) (f : S → A) (g : S → B) :
    pairMargA (pushMapDist p (fun s => (f s, g s))) = pushMapDist p f := by
  classical
  funext a; unfold pairMargA pushMapDist
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s => f s = a) (t := Finset.univ)
    (g := g) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext s; simp [Finset.mem_filter, Prod.ext_iff]

private theorem pushMapDist_margB {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    (p : S → ℝ) (f : S → A) (g : S → B) :
    pairMargB (pushMapDist p (fun s => (f s, g s))) = pushMapDist p g := by
  classical
  funext b; unfold pairMargB pushMapDist
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s => g s = b) (t := Finset.univ)
    (g := f) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]; exact and_comm

private theorem entropy_pushMapDist_inj {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    (p : S → ℝ) (φ : S → A) (ι : A → B) (hι : Function.Injective ι) :
    entropy (pushMapDist p (fun s => ι (φ s))) = entropy (pushMapDist p φ) := by
  classical
  unfold entropy pushMapDist
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun b _ hb => by
    have h0 : Finset.univ.filter (fun s : S => ι (φ s) = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro s _ heq
      exact hb (heq ▸ Finset.mem_image_of_mem ι (Finset.mem_univ (φ s)))
    simp [h0])]
  rw [Finset.sum_image (fun _ _ _ _ h => hι h)]
  exact Finset.sum_congr rfl fun a _ => by congr 2; ext s; simp [hι.eq_iff]

private theorem pushMapDist_comp {S A B : Type} [Fintype S] [Fintype A]
    (p : S → ℝ) (φ : S → A) (ψ : A → B) :
    pushMapDist (pushMapDist p φ) ψ = pushMapDist p (fun s => ψ (φ s)) := by
  classical
  funext b; unfold pushMapDist
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s => ψ (φ s) = b)
    (t := Finset.univ.filter fun a => ψ a = b) (g := φ)
    (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr ?_ fun _ _ => rfl
  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.symm ▸ (Finset.mem_filter.mp ha).2, h⟩, fun h => h.2⟩

private theorem pushMapDist_unif_card {S A : Type} [Fintype S] (φ : S → A) (a : A)
    {p : S → Prop} [DecidablePred p] (hp : ∀ s, p s ↔ φ s = a) :
    pushMapDist (unifDist : S → ℝ) φ a =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card S : ℝ) := by
  classical
  unfold pushMapDist unifDist
  rw [show (Finset.univ.filter fun s : S => φ s = a) = Finset.univ.filter p from by ext s; simp [hp],
    Finset.sum_const, nsmul_eq_mul, one_div, ← div_eq_mul_inv]

private theorem pushMapDist_eq_sum {S A : Type} [Fintype S] (p : S → ℝ) (φ : S → A) (a : A)
    {q : S → Prop} [DecidablePred q] (hq : ∀ s, q s ↔ φ s = a) :
    pushMapDist p φ a = ∑ s ∈ Finset.univ.filter q, p s := by
  classical
  unfold pushMapDist; congr 1; ext s; simp [hq]

private theorem pushMapDist_id {A : Type} [Fintype A] (p : A → ℝ) :
    pushMapDist p (fun a => a) = p := by
  classical
  funext a; unfold pushMapDist
  rw [show (Finset.univ.filter fun s : A => s = a) = {a} by ext s; simp, Finset.sum_singleton]

private theorem condEntropyPair_triple {S A B C : Type} [Fintype S] [Fintype A] [Fintype B]
    [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    {p : S → ℝ} (hp : IsDist p) (f : S → A) (g : S → B) (h : S → C) :
    condEntropyPair (pushMapDist p (fun s => (f s, (g s, h s)))) =
      condEntropyPair (pushMapDist p (fun s => (f s, g s))) +
      condEntropyPair (pushMapDist p (fun s => ((f s, g s), h s))) := by
  classical
  have hc1 := entropy_pair_eq_add_cond (isDist_pushMapDist hp (fun s => (f s, (g s, h s))))
  have hc2 := entropy_pair_eq_add_cond (isDist_pushMapDist hp (fun s => ((f s, g s), h s)))
  have hc3 := entropy_pair_eq_add_cond (isDist_pushMapDist hp (fun s => (f s, g s)))
  have heq : entropy (pushMapDist p (fun s => ((f s, g s), h s))) =
      entropy (pushMapDist p (fun s => (f s, (g s, h s)))) :=
    entropy_pushMapDist_inj p (fun s => (f s, (g s, h s))) (fun t => ((t.1, t.2.1), t.2.2))
      (fun ⟨_, _, _⟩ ⟨_, _, _⟩ he => by
        simp only [Prod.mk.injEq] at he; exact Prod.ext he.1.1 (Prod.ext he.1.2 he.2))
  rw [pushMapDist_margA] at hc1; rw [pushMapDist_margA] at hc2; rw [pushMapDist_margA] at hc3
  linarith

private theorem condEntropyPair_swap12 {S A B C : Type} [Fintype S] [Fintype A] [Fintype B]
    [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    {p : S → ℝ} (hp : IsDist p) (f : S → A) (g : S → B) (h : S → C) :
    condEntropyPair (pushMapDist p (fun s => ((f s, g s), h s))) =
      condEntropyPair (pushMapDist p (fun s => ((g s, f s), h s))) := by
  classical
  have hc1 := entropy_pair_eq_add_cond (isDist_pushMapDist hp (fun s => ((f s, g s), h s)))
  have hc2 := entropy_pair_eq_add_cond (isDist_pushMapDist hp (fun s => ((g s, f s), h s)))
  have he1 : entropy (pushMapDist p (fun s => ((g s, f s), h s))) =
      entropy (pushMapDist p (fun s => ((f s, g s), h s))) :=
    entropy_pushMapDist_inj p (fun s => ((f s, g s), h s)) (fun x => ((x.1.2, x.1.1), x.2))
      (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ he => by
        simp only [Prod.mk.injEq] at he; exact Prod.ext (Prod.ext he.1.2 he.1.1) he.2)
  have he2 : entropy (pushMapDist p (fun s => (g s, f s))) =
      entropy (pushMapDist p (fun s => (f s, g s))) :=
    entropy_pushMapDist_inj p (fun s => (f s, g s)) (fun x => (x.2, x.1))
      (fun ⟨_, _⟩ ⟨_, _⟩ he => by simp only [Prod.mk.injEq] at he; exact Prod.ext he.2 he.1)
  rw [pushMapDist_margA] at hc1; rw [pushMapDist_margA] at hc2; linarith

private theorem condEntropyPair_prod {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    {p : A → ℝ} {q : B → ℝ} (hp : IsDist p) (hq : IsDist q) :
    condEntropyPair (fun ab : A × B => p ab.1 * q ab.2) = entropy q := by
  have hm : ∀ a, pairMargA (fun ab : A × B => p ab.1 * q ab.2) a = p a := fun a => by
    unfold pairMargA; dsimp only; rw [← Finset.mul_sum, hq.sum_eq_one, mul_one]
  unfold condEntropyPair
  calc ∑ a : A, pairMargA _ a * entropy (condPairB _ a)
      = ∑ a : A, p a * entropy q := Finset.sum_congr rfl fun a _ => by
          rw [hm a]; by_cases ha : p a = 0
          · simp [ha]
          · have hcb : condPairB (fun ab : A × B => p ab.1 * q ab.2) a = q := funext fun b => by
              unfold condPairB; rw [hm a]; simp only [ha, ↓reduceIte]; field_simp [ha]
            rw [hcb]
    _ = entropy q := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

private theorem condEntropyPair_avg_L {L Z A B : Type} [Fintype L] [Fintype Z] [Fintype A]
    [Fintype B] [Nonempty L] [Nonempty Z] [Nonempty A] [Nonempty B]
    (X : Z → A) (W : L → Z → B) :
    condEntropyPair (pushMapDist (unifDist : L × Z → ℝ) (fun s => ((s.1, X s.2), W s.1 s.2))) =
      (Fintype.card L : ℝ)⁻¹ * ∑ l : L,
        condEntropyPair (pushMapDist (unifDist : Z → ℝ) (fun z => (X z, W l z))) := by
  classical
  let qL (l : L) := pushMapDist (unifDist : Z → ℝ) (fun z => (X z, W l z))
  have hrel : ∀ l x' b,
      pushMapDist (unifDist : L × Z → ℝ) (fun s => ((s.1, X s.2), W s.1 s.2)) ((l, x'), b) =
        (Fintype.card L : ℝ)⁻¹ * qL l (x', b) := fun l x' b => by
    dsimp only [qL]
    rw [pushMapDist_unif_card _ _ (fun _ => Iff.rfl), pushMapDist_unif_card _ _ (fun _ => Iff.rfl)]
    have hc : (Finset.univ.filter fun s : L × Z => ((s.1, X s.2), W s.1 s.2) = ((l, x'), b)).card =
        (Finset.univ.filter fun z : Z => (X z, W l z) = (x', b)).card := by
      refine Finset.card_bij (fun s _ => s.2) ?_ ?_ ?_
      · intro ⟨l', z⟩ hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hs ⊢
        rcases hs with ⟨⟨rfl, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · intro ⟨l₁, z₁⟩ hs₁ ⟨l₂, z₂⟩ hs₂ hz
        have h1 := ((Prod.ext_iff.mp (Finset.mem_filter.mp hs₁).2).1 |> Prod.ext_iff.mp).1
        have h2 := ((Prod.ext_iff.mp (Finset.mem_filter.mp hs₂).2).1 |> Prod.ext_iff.mp).1
        exact Prod.ext (h1.trans h2.symm) hz
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hz
        exact ⟨(l, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext (Prod.ext rfl hz.1) hz.2⟩, rfl⟩
    have hcr : ((Finset.univ.filter fun s : L × Z => ((s.1, X s.2), W s.1 s.2) = ((l, x'), b)).card : ℝ) =
        ((Finset.univ.filter fun z : Z => (X z, W l z) = (x', b)).card : ℝ) := by exact_mod_cast hc
    rw [hcr]
    simp only [Fintype.card_prod, Nat.cast_mul]
    have hL0 : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hZ0 : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hL0, hZ0]
  have hmarg : ∀ l x', pairMargA (pushMapDist (unifDist : L × Z → ℝ)
      (fun s => ((s.1, X s.2), W s.1 s.2))) (l, x') = (Fintype.card L : ℝ)⁻¹ * pairMargA (qL l) x' :=
    fun l x' => by unfold pairMargA; simp_rw [hrel l x', ← Finset.mul_sum]
  have hcb : ∀ l x', pairMargA (qL l) x' ≠ 0 →
      condPairB (pushMapDist (unifDist : L × Z → ℝ) (fun s => ((s.1, X s.2), W s.1 s.2))) (l, x') =
        condPairB (qL l) x' := fun l x' hne => funext fun b => by
    have hcL : (Fintype.card L : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    unfold condPairB; rw [hmarg l x', hrel l x' b]
    simp only [mul_eq_zero, hcL, false_or, hne, ↓reduceIte]; field_simp [hcL]
  unfold condEntropyPair; rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases hne : pairMargA (qL l) x' = 0
  · rw [hmarg l x']; dsimp only [qL] at hne; rw [hne]; ring
  · rw [hmarg l x', hcb l x' hne]; ring

private theorem condEntropyPair_swap_avg_L {L Z A B : Type} [Fintype L] [Fintype Z] [Fintype A]
    [Fintype B] [Nonempty L] [Nonempty Z] [Nonempty A] [Nonempty B]
    (X : Z → A) (W : L → Z → B) :
    condEntropyPair (pushMapDist (unifDist : L × Z → ℝ) (fun s => ((X s.2, s.1), W s.1 s.2))) =
      (Fintype.card L : ℝ)⁻¹ * ∑ l : L,
        condEntropyPair (pushMapDist (unifDist : Z → ℝ) (fun z => (X z, W l z))) := by
  rw [condEntropyPair_swap12 (isDist_unifDist : IsDist (unifDist : L × Z → ℝ))
    (fun s : L × Z => X s.2) Prod.fst (fun s => W s.1 s.2)]
  exact condEntropyPair_avg_L X W

private theorem card_lSubset_mem_const {m sL : Nat} (j : Fin m) :
    m * (Finset.univ.filter fun L : LSubSet m sL => j ∈ L.1).card =
      sL * Fintype.card (LSubSet m sL) := by
  have hconst : ∀ j₁ j₂ : Fin m,
      (Finset.univ.filter fun L : LSubSet m sL => j₁ ∈ L.1).card =
      (Finset.univ.filter fun L : LSubSet m sL => j₂ ∈ L.1).card := fun j₁ j₂ => by
    have hj_card : ∀ k : Fin m,
        (Finset.univ.filter fun L : LSubSet m sL => k ∈ L.1).card =
          if sL = 0 then 0 else Nat.choose (m - 1) (sL - 1) := fun k => by
      split_ifs with hs0
      · subst hs0; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro L _; have h0 : L.1 = ∅ := Finset.card_eq_zero.mp L.2; simp [h0]
      · have heq : (Finset.univ.filter fun L : LSubSet m sL => k ∈ L.1).card =
            ((Finset.univ.erase k).powersetCard (sL - 1)).card := by
          refine Finset.card_bij (fun L _ => L.1.erase k) ?_ ?_ ?_
          · intro L hL; refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase k (Finset.subset_univ _), ?_⟩
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hL).2, L.2]
          · intro L₁ hL₁ L₂ hL₂ heq
            exact Subtype.ext (by rw [← Finset.insert_erase (Finset.mem_filter.mp hL₁).2, heq,
              Finset.insert_erase (Finset.mem_filter.mp hL₂).2])
          · intro B hB; obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
            have hkB : k ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
            exact ⟨⟨insert k B, by rw [Finset.card_insert_of_notMem hkB, hBcard]; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, Finset.erase_insert hkB⟩
        rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
    rw [hj_card j₁, hj_card j₂]
  have hsum : (∑ i : Fin m, (Finset.univ.filter fun L : LSubSet m sL => i ∈ L.1).card) =
      sL * Fintype.card (LSubSet m sL) := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    calc ∑ L : LSubSet m sL, ∑ i : Fin m, (if i ∈ L.1 then (1 : Nat) else 0)
        = ∑ L : LSubSet m sL, L.1.card := Finset.sum_congr rfl fun L _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
              show Finset.univ.filter (fun i : Fin m => i ∈ L.1) = L.1 by ext i; simp]
      _ = ∑ _L : LSubSet m sL, sL := Finset.sum_congr rfl fun L _ => L.2
      _ = sL * Fintype.card (LSubSet m sL) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  calc m * (Finset.univ.filter fun L : LSubSet m sL => j ∈ L.1).card
      = ∑ _i : Fin m, (Finset.univ.filter fun L : LSubSet m sL => j ∈ L.1).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = ∑ i : Fin m, (Finset.univ.filter fun L : LSubSet m sL => i ∈ L.1).card :=
        Finset.sum_congr rfl fun i _ => hconst j i
    _ = sL * Fintype.card (LSubSet m sL) := hsum

private theorem condPairB_shearer_lSubSet {t m sL : Nat} [NeZero t]
    {p : GridVec t (5 * m) × GridVec t m → ℝ} (hp : IsDist p)
    (r : Nat) (hcover : ∀ j : Fin m, r ≤ (Finset.univ.filter fun L : LSubSet m sL => j ∈ L.1).card)
    (x' : GridVec t (5 * m)) :
    (r : ℝ) * entropy (condPairB p x') ≤
      ∑ L : LSubSet m sL, gridSubEntropy (condPairB p x') L.1 := by
  have hs := @st13_lemma1_shearer m t (LSubSet m sL) _ (condPairB p x')
    (isDist_condPairB hp x') (fun L => L.1) r hcover
  exact hs

private theorem zcl_pt_bound (m sL : Nat) (hm : 1 ≤ m) (hsL_posN : 0 < sL) (hsL_le_m : sL ≤ m)
    (q : LSubSet m sL → ℝ) (hq : IsDist q)
    (z : Finset (Fin m)) (c : Fin (m + 1)) (L₀ : LSubSet m sL)
    (hcz_s0 : (z \ L₀.1).card = c.val)
    (hsupp : ∀ L : LSubSet m sL, (z \ L.1).card ≠ c.val → q L = 0) :
    entropy q - Real.log (Nat.choose m sL : ℝ) ≤
      (z.card : ℝ) * Real.log 2 - ((z.card - c.val : Nat) : ℝ) * Real.log ((m : ℝ) / (sL : ℝ)) := by
  have hcz : c.val ≤ z.card := hcz_s0 ▸ Finset.card_le_card Finset.sdiff_subset
  let a := z.card - c.val
  have ha_inter : (z ∩ L₀.1).card = a := by
    have hsd := Finset.card_sdiff_add_card_inter z L₀.1; omega
  have ha_le : a ≤ sL := ha_inter ▸ (Finset.card_le_card Finset.inter_subset_right).trans L₀.2.le
  have hsl_a : sL - a ≤ m - z.card := by
    have hdis : Disjoint (z ∩ L₀.1) (L₀.1 \ z) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hu : (z ∩ L₀.1) ∪ (L₀.1 \ z) = L₀.1 := by
      ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hj : j ∈ z <;> simp [hj]
    have hcs : (L₀.1 \ z).card = sL - a := by
      have := Finset.card_union_of_disjoint hdis; rw [hu, L₀.2, ha_inter] at this; omega
    rw [← hcs]
    have hsub : L₀.1 \ z ⊆ Finset.univ \ z := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
    have hcu := Finset.card_sdiff_of_subset (Finset.subset_univ z)
    rw [Finset.card_univ, Fintype.card_fin] at hcu
    exact (Finset.card_le_card hsub).trans hcu.le
  let S_zc := Finset.univ.filter fun L : LSubSet m sL => (z \ L.1).card = c.val
  have hs0_mem : L₀ ∈ S_zc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz_s0⟩
  have : Nonempty (LSubSet m sL) := ⟨L₀⟩
  have hle_supp := entropy_le_log_support hq S_zc ⟨L₀, hs0_mem⟩
    (fun L hL => hsupp L fun h => hL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hcard_zc : S_zc.card ≤ Nat.choose z.card a * Nat.choose (m - z.card) (sL - a) := by
    have hc_diff : (Finset.univ \ z).card = m - z.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ z), Finset.card_univ, Fintype.card_fin]
    have hc_prod : Nat.choose z.card a * Nat.choose (m - z.card) (sL - a) =
        ((z.powersetCard a) ×ˢ ((Finset.univ \ z).powersetCard (sL - a))).card := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hc_diff]
    rw [hc_prod]
    refine Finset.card_le_card_of_injOn (fun L => (z ∩ L.1, L.1 \ z)) ?_ ?_
    · intro L hL
      have hczL : (z \ L.1).card = c.val := (Finset.mem_filter.mp hL).2
      have hia : (z ∩ L.1).card = a := by have := Finset.card_sdiff_add_card_inter z L.1; omega
      have hdis : Disjoint (z ∩ L.1) (L.1 \ z) := by
        rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      have hu : (z ∩ L.1) ∪ (L.1 \ z) = L.1 := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hj : j ∈ z <;> simp [hj]
      have hsa : (L.1 \ z).card = sL - a := by
        have := Finset.card_union_of_disjoint hdis; rw [hu, L.2, hia] at this; omega
      have hsub_u : L.1 \ z ⊆ Finset.univ \ z := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hia⟩,
        Finset.mem_powersetCard.mpr ⟨hsub_u, hsa⟩⟩)
    · intro L₁ _ L₂ _ heq; apply Subtype.ext
      have hu1 : (z ∩ L₁.1) ∪ (L₁.1 \ z) = L₁.1 := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hj : j ∈ z <;> simp [hj]
      have hu2 : (z ∩ L₂.1) ∪ (L₂.1 \ z) = L₂.1 := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hj : j ∈ z <;> simp [hj]
      have h1 : z ∩ L₁.1 = z ∩ L₂.1 := congrArg Prod.fst heq
      have h2 : L₁.1 \ z = L₂.1 \ z := congrArg Prod.snd heq
      rw [← hu1, ← hu2, h1, h2]
  have hcard_le2 : (S_zc.card : ℝ) ≤ (2 : ℝ) ^ z.card * (Nat.choose (m - a) (sL - a) : ℝ) := by
    have hch2 : Nat.choose z.card a ≤ 2 ^ z.card := by
      rw [← Nat.sum_range_choose z.card]
      by_cases haz : a ≤ z.card
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    have hch_m : Nat.choose (m - z.card) (sL - a) ≤ Nat.choose (m - a) (sL - a) :=
      Nat.choose_le_choose _ (by omega)
    exact_mod_cast hcard_zc.trans (Nat.mul_le_mul hch2 hch_m)
  have hratio : ((Nat.choose (m - a) (sL - a) : ℝ) / (Nat.choose m sL : ℝ)) ≤
      ((sL : ℝ) / (m : ℝ)) ^ a := choose_sub_both_div_le a sL m ha_le hsL_le_m
  have hcS_pos : (0 : ℝ) < (S_zc.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨L₀, hs0_mem⟩)
  have hcM_pos : (0 : ℝ) < (Nat.choose m sL : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsL_le_m)
  have hsL_pos : (0 : ℝ) < (sL : ℝ) := by exact_mod_cast hsL_posN
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  calc entropy q - Real.log (Nat.choose m sL : ℝ)
      ≤ Real.log ((S_zc.card : ℝ) / (Nat.choose m sL : ℝ)) := by
        rw [Real.log_div hcS_pos.ne' hcM_pos.ne']; linarith
    _ ≤ Real.log ((2 : ℝ) ^ z.card * ((sL : ℝ) / (m : ℝ)) ^ a) :=
        Real.log_le_log (div_pos hcS_pos hcM_pos) (by
          rw [div_le_iff₀ hcM_pos]
          calc (S_zc.card : ℝ) ≤ (2 : ℝ) ^ z.card * (Nat.choose (m - a) (sL - a) : ℝ) := hcard_le2
            _ = (2 : ℝ) ^ z.card * ((Nat.choose (m - a) (sL - a) : ℝ) / (Nat.choose m sL : ℝ)) *
                  (Nat.choose m sL : ℝ) := by field_simp [hcM_pos.ne']
            _ ≤ (2 : ℝ) ^ z.card * ((sL : ℝ) / (m : ℝ)) ^ a * (Nat.choose m sL : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hcM_pos.le)
    _ = (z.card : ℝ) * Real.log 2 - (a : ℝ) * Real.log ((m : ℝ) / (sL : ℝ)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          show ((sL : ℝ) / (m : ℝ)) = ((m : ℝ) / (sL : ℝ))⁻¹ by field_simp [hsL_pos.ne', hm_posR.ne'],
          Real.log_inv]; ring

private theorem expect_unifProbDist_eq {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    expect (unifProbDist α) f = ∑ x : α, (unifDist : α → ℝ) x * f x := by
  unfold expect unifProbDist unifDist; exact Finset.sum_congr rfl fun x _ => by rw [one_div]

private theorem sum_pairMargA_pushMapDist {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    (μ : S → ℝ) (g : S → A) (h : S → B) (φ : A → ℝ) :
    (∑ a : A, pairMargA (pushMapDist μ (fun s => (g s, h s))) a * φ a) =
      ∑ s : S, μ s * φ (g s) := by
  classical
  have hpa : ∀ a, pairMargA (pushMapDist μ (fun s => (g s, h s))) a =
      ∑ s ∈ Finset.univ.filter (fun s : S => g s = a), μ s := fun a => by
    rw [pushMapDist_margA, pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl)]
  have hfib : ∀ a, pairMargA (pushMapDist μ (fun s => (g s, h s))) a * φ a =
      ∑ s ∈ Finset.univ.filter (fun s : S => g s = a), μ s * φ (g s) := fun a => by
    rw [hpa a, Finset.sum_mul]; exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
  simp_rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _) _

private theorem sum_pairMargA_pushMapDist_nz {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    (μ : S → ℝ) (g : S → A) (h : S → B) (φ : A → ℝ) :
    (∑ a : A, pairMargA (pushMapDist μ (fun s => (g s, h s))) a *
        (if pairMargA (pushMapDist μ (fun s => (g s, h s))) a = 0 then 0 else φ a)) =
      ∑ s : S, μ s * φ (g s) := by
  classical
  calc _ = ∑ a : A, pairMargA (pushMapDist μ (fun s => (g s, h s))) a * φ a :=
        Finset.sum_congr rfl fun a _ => by
          by_cases hz : pairMargA (pushMapDist μ (fun s => (g s, h s))) a = 0 <;> simp [hz]
    _ = ∑ s : S, μ s * φ (g s) := sum_pairMargA_pushMapDist μ g h φ

private theorem entropy_pushFinDist_le_two {Ω : Type} [Fintype Ω] (N : Nat)
    {p : Ω → ℝ} (hp : IsDist p) (C : Ω → Fin (N + 1))
    (hexp : (∑ ω : Ω, p ω * ((C ω).val : ℝ)) ≤ 1 / 20) :
    entropy (pushFinDist N p C) ≤ 2 := by
  have hcap := entropy_geom_cap N hp C
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hmul : (∑ ω : Ω, p ω * ((C ω).val : ℝ) + 1) * Real.log 2 ≤ (1 / 20 + 1) * 1 :=
    mul_le_mul (add_le_add_left hexp 1) hlog2 (Real.log_nonneg (by norm_num)) (by norm_num)
  linarith

private theorem condEntropyPair_push_proj_le {S A B C : Type} [Fintype S] [Fintype A] [Fintype B]
    [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {μ : S → ℝ} (hμ : IsDist μ) (fA : S → A) (fB : S → B) (proj : A → C) :
    condEntropyPair (pushMapDist μ (fun s => (fA s, fB s))) ≤
      condEntropyPair (pushMapDist μ (fun s => (proj (fA s), fB s))) := by
  have hp_eq : (fun cb : C × B =>
      ∑ a ∈ Finset.univ.filter (fun a => proj a = cb.1),
        pushMapDist μ (fun s => (fA s, fB s)) (a, cb.2)) =
      pushMapDist μ (fun s => (proj (fA s), fB s)) := by
    funext ⟨c, b⟩; simp_rw [pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl)]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun s : S => (proj (fA s), fB s) = (c, b))
      (t := Finset.univ.filter fun a : A => proj a = c) (g := fA) (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hs ⊢; exact hs.1)]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr ?_ fun _ _ => rfl
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at ha ⊢
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨ha, rfl⟩, rfl⟩
    · rintro ⟨⟨_, hb⟩, hfa⟩; exact ⟨hfa, hb⟩
  rw [← hp_eq]
  exact condEntropyPair_of_proj_le (isDist_pushMapDist hμ _) proj

private theorem entropy_pushMapDist_scale {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {p : S → ℝ} (hp : IsDist p) (φ : S → A) (mask : B → B)
    {D : ℝ} (hD : 0 < D) (f₁ f₂ : S → B)
    (hscale : ∀ a b, pushMapDist p (fun s => (φ s, f₁ s)) (a, b) =
      pushMapDist p (fun s => (φ s, f₂ s)) (a, mask b) / D)
    (hfib : ∀ b₀ : B, pushMapDist p f₂ b₀ ≠ 0 →
      ((Finset.univ.filter fun b : B => mask b = b₀).card : ℝ) = D) :
    entropy (pushMapDist p (fun s => (φ s, f₁ s))) =
      entropy (pushMapDist p (fun s => (φ s, f₂ s))) + Real.log D := by
  have hp2 := isDist_pushMapDist hp (fun s => (φ s, f₂ s))
  have hfib_a : ∀ a : A, ∀ w : B,
      (∑ b ∈ Finset.univ.filter (fun b : B => mask b = w),
        Real.negMulLog (pushMapDist p (fun s => (φ s, f₁ s)) (a, b))) =
      Real.negMulLog (pushMapDist p (fun s => (φ s, f₂ s)) (a, w)) +
        pushMapDist p (fun s => (φ s, f₂ s)) (a, w) * Real.log D := fun a w => by
    by_cases hw0 : pushMapDist p (fun s => (φ s, f₂ s)) (a, w) = 0
    · rw [hw0, Real.negMulLog_zero, zero_mul, add_zero]
      exact Finset.sum_eq_zero fun b hb => by
        rw [hscale a b, (Finset.mem_filter.mp hb).2, hw0, zero_div, Real.negMulLog_zero]
    · have hle : pushMapDist p (fun s => (φ s, f₂ s)) (a, w) ≤ pushMapDist p f₂ w := by
        rw [pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl), pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hs ⊢; exact hs.2)
          (fun _ _ _ => hp.nonneg _)
      have hf2_pos : pushMapDist p f₂ w ≠ 0 := fun hz => hw0 <| le_antisymm (hle.trans hz.le) (hp2.nonneg _)
      have hcard := hfib w hf2_pos
      have hterm : ∀ b ∈ Finset.univ.filter (fun b : B => mask b = w),
          Real.negMulLog (pushMapDist p (fun s => (φ s, f₁ s)) (a, b)) =
          Real.negMulLog (pushMapDist p (fun s => (φ s, f₂ s)) (a, w) / D) := fun b hb => by
        rw [hscale a b, (Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
      simp only [Real.negMulLog]; rw [Real.log_div hw0 hD.ne']; field_simp [hD.ne']; ring
  unfold entropy; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc ∑ a : A, ∑ b : B, Real.negMulLog (pushMapDist p (fun s => (φ s, f₁ s)) (a, b))
      = ∑ a : A, ∑ w : B, ∑ b ∈ Finset.univ.filter (fun b : B => mask b = w),
          Real.negMulLog (pushMapDist p (fun s => (φ s, f₁ s)) (a, b)) :=
        Finset.sum_congr rfl fun _ _ =>
          (Finset.sum_fiberwise_of_maps_to (g := mask) (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ a : A, ∑ w : B, (Real.negMulLog (pushMapDist p (fun s => (φ s, f₂ s)) (a, w)) +
          pushMapDist p (fun s => (φ s, f₂ s)) (a, w) * Real.log D) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => hfib_a a w
    _ = (∑ a : A, ∑ w : B, Real.negMulLog (pushMapDist p (fun s => (φ s, f₂ s)) (a, w))) +
          (∑ a : A, ∑ w : B, pushMapDist p (fun s => (φ s, f₂ s)) (a, w)) * Real.log D := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = _ := by
        rw [← Fintype.sum_prod_type (f := fun aw : A × B => pushMapDist p (fun s => (φ s, f₂ s)) aw),
          hp2.sum_eq_one, one_mul]

private theorem st13_lemma8_disjoint_case (ctx : EmbedCtx) (u v : GridVec ctx.t' ctx.n')
    (h0 : matchCountOn Finset.univ u v = 0) :
    condEntropyPair (pushMapDist (unifDist : EmbedRawSeed ctx → ℝ) fun s =>
      (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1)) =
      ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.t : ℝ) := by
  classical
  have ht_pos : 0 < ctx.t := NeZero.pos ctx.t
  have ht_posR : (0 : ℝ) < (ctx.t : ℝ) := by exact_mod_cast ht_pos
  have : Nonempty (Fin ctx.t) := ⟨⟨0, ht_pos⟩⟩
  have hpush_exp : ∀ {S A : Type} [Fintype S] [Nonempty S] (φ : S → A) (a : A),
      pushMapDist (unifDist : S → ℝ) φ a =
        expect (unifProbDist S) (fun s => if φ s = a then (1 : ℝ) else 0) := by
    intro S A _ _ φ a; unfold pushMapDist expect unifProbDist unifDist; dsimp only
    rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm, one_div]
  let rawLaw := pushMapDist (unifDist : EmbedRawSeed ctx → ℝ) fun s =>
    (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1)
  let pX' := pushMapDist (unifDist : GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) → ℝ)
    (fun xr => ctx.sampleNx xr.1 xr.2)
  have hlaw_prod : rawLaw = fun x'y => pX' x'y.1 * unifDist x'y.2 := by
    funext ⟨x', y'⟩
    have hexp := ctx.disj_expect_eq u v h0
      (fun x y rN => if ctx.sampleNx x rN = x' ∧ y = y' then (1 : ℝ) else 0)
    have hlhs : rawLaw (x', y') = expect (unifProbDist (EmbedRawSeed ctx)) (fun s =>
        if ctx.sampleNx (ctx.embedX u s.1 s.2.1 s.2.2.1) s.2.2.2.2 = x' ∧
          ctx.embedY v s.1 s.2.1 s.2.2.2.1 = y' then (1 : ℝ) else 0) := by
      dsimp only [rawLaw]; rw [hpush_exp]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [EmbedCtx.embedX']; simp only [Prod.ext_iff]
    have hrhs : expect (unifProbDist (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m))))
          (fun p => if ctx.sampleNx p.1 p.2.2 = x' ∧ p.2.1 = y' then (1 : ℝ) else 0) =
        pX' x' * unifDist y' := by
      unfold expect unifProbDist; dsimp only; rw [← Finset.mul_sum]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hsumy : ∀ x rN, (∑ y : GridVec ctx.t (5 * ctx.m),
          if ctx.sampleNx x rN = x' ∧ y = y' then (1 : ℝ) else 0) =
          if ctx.sampleNx x rN = x' then 1 else 0 := fun x rN => by
        rw [Finset.sum_eq_single y' (fun y _ hy => by simp [hy]) (fun hm => absurd (Finset.mem_univ _) hm)]
        simp
      have hswap_x : ∀ x : GridVec ctx.t (5 * ctx.m),
          (∑ y : GridVec ctx.t (5 * ctx.m), ∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
            if ctx.sampleNx x rN = x' ∧ y = y' then (1 : ℝ) else 0) =
          ∑ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)), if ctx.sampleNx x rN = x' then (1 : ℝ) else 0 :=
        fun x => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun rN _ => hsumy x rN
      simp_rw [hswap_x]
      rw [← Fintype.sum_prod_type (f := fun xr :
        GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
        if ctx.sampleNx xr.1 xr.2 = x' then (1 : ℝ) else 0)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [pX']; rw [pushMapDist_unif_card _ _ (fun _ => Iff.rfl)]; unfold unifDist
      simp only [Fintype.card_prod, Nat.cast_mul, one_div]
      have h1 : ((Finset.univ.filter fun xr :
            GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
            ctx.sampleNx xr.1 xr.2 = x').card : ℝ) =
          ((Finset.univ.filter fun x :
            GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
            ctx.sampleNx x.1 x.2 = x').card : ℝ) := rfl
      rw [h1]; ring
    rw [hlhs, hexp, hrhs]
  change condEntropyPair rawLaw = _
  rw [hlaw_prod, condEntropyPair_prod (isDist_pushMapDist isDist_unifDist _) isDist_unifDist]
  unfold entropy unifDist; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp only [Real.negMulLog, Nat.cast_pow, one_div, Real.log_inv]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Real.log_pow]
  push_cast; field_simp [ht_posR.ne']

private theorem st13_lemma8_decomp (ctx : EmbedCtx) (u v : GridVec ctx.t' ctx.n')
    (hR : matchCountOn Finset.univ u v = ctx.R) :
    let sL := ctx.m_rep * ctx.R; let μ : MatchSimSeed ctx ctx.R → ℝ := unifDist
    let fX' : MatchSimSeed ctx ctx.R → GridVec ctx.t (5 * ctx.m) := fun s => ctx.sampleNx s.2.1 s.2.2.1
    let fY : MatchSimSeed ctx ctx.R → GridVec ctx.t (5 * ctx.m) := fun s => ctx.matchSimY ctx.R s
    let fL : MatchSimSeed ctx ctx.R → LSubSet ctx.m sL := fun s => s.1
    condEntropyPair (pushMapDist (unifDist : EmbedRawSeed ctx → ℝ) fun s =>
        (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1)) =
      condEntropyPair (pushMapDist μ (fun s => ((fX' s, fL s), fY s))) +
      entropy (unifDist : LSubSet ctx.m sL → ℝ) -
      condEntropyPair (pushMapDist μ (fun s => ((fX' s, fY s), fL s))) := by
  classical
  intro sL μ fX' fY fL
  have hμ : IsDist μ := isDist_unifDist
  have hpush_exp : ∀ {S A : Type} [Fintype S] [Nonempty S] (φ : S → A) (a : A),
      pushMapDist (unifDist : S → ℝ) φ a =
        expect (unifProbDist S) (fun s => if φ s = a then (1 : ℝ) else 0) := by
    intro S A _ _ φ a; unfold pushMapDist expect unifProbDist unifDist; dsimp only
    rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm, one_div]
  have hlaw_sim : pushMapDist (unifDist : EmbedRawSeed ctx → ℝ) (fun s =>
        (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1)) =
      pushMapDist μ (fun s => (fX' s, fY s)) := by
    funext ⟨x', y'⟩
    have hexp := ctx.match_expect_eq u v hR
      (fun _ x rN y => if ctx.sampleNx x rN = x' ∧ y = y' then (1 : ℝ) else 0)
    have hlhs : pushMapDist (unifDist : EmbedRawSeed ctx → ℝ) (fun s =>
          (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1)) (x', y') =
        expect (unifProbDist (EmbedRawSeed ctx)) (fun s =>
          if ctx.sampleNx (ctx.embedX u s.1 s.2.1 s.2.2.1) s.2.2.2.2 = x' ∧
            ctx.embedY v s.1 s.2.1 s.2.2.2.1 = y' then (1 : ℝ) else 0) := by
      rw [hpush_exp]; refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [EmbedCtx.embedX']; simp only [Prod.ext_iff]
    have hrhs : expect (unifProbDist (MatchSimSeed ctx ctx.R)) (fun s =>
        if ctx.sampleNx s.2.1 s.2.2.1 = x' ∧ ctx.matchSimY ctx.R s = y' then (1 : ℝ) else 0) =
        pushMapDist μ (fun s => (fX' s, fY s)) (x', y') := by
      rw [hpush_exp]; refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [fX', fY]; simp only [Prod.ext_iff]
    rw [hlhs, hexp, hrhs]
  rw [hlaw_sim]
  have ht1 := condEntropyPair_triple hμ fX' fY fL
  have ht2 := condEntropyPair_triple hμ fX' fL fY
  have heq : condEntropyPair (pushMapDist μ (fun s => (fX' s, (fY s, fL s)))) =
      condEntropyPair (pushMapDist μ (fun s => (fX' s, (fL s, fY s)))) := by
    have hc1 := entropy_pair_eq_add_cond (isDist_pushMapDist hμ (fun s => (fX' s, (fY s, fL s))))
    have hc2 := entropy_pair_eq_add_cond (isDist_pushMapDist hμ (fun s => (fX' s, (fL s, fY s))))
    have hinj : entropy (pushMapDist μ (fun s => (fX' s, (fL s, fY s)))) =
        entropy (pushMapDist μ (fun s => (fX' s, (fY s, fL s)))) :=
      entropy_pushMapDist_inj μ (fun s => (fX' s, (fY s, fL s))) (fun x => (x.1, (x.2.2, x.2.1)))
        (fun ⟨_, _, _⟩ ⟨_, _, _⟩ he => by
          simp only [Prod.mk.injEq] at he; exact Prod.ext he.1 (Prod.ext he.2.2 he.2.1))
    rw [pushMapDist_margA] at hc1; rw [pushMapDist_margA] at hc2; linarith
  have hindep : condEntropyPair (pushMapDist μ (fun s => (fX' s, fL s))) =
      entropy (unifDist : LSubSet ctx.m sL → ℝ) := by
    let pX'_sim := pushMapDist μ fX'
    have hp_fac : pushMapDist μ (fun s => (fX' s, fL s)) = fun x'L => pX'_sim x'L.1 * unifDist x'L.2 := by
      funext ⟨x', L⟩; dsimp only [pX'_sim]
      rw [pushMapDist_unif_card _ _ (fun _ => Iff.rfl), pushMapDist_unif_card _ _ (fun _ => Iff.rfl)]
      unfold unifDist
      have hc1 : (Finset.univ.filter fun s : MatchSimSeed ctx ctx.R => (fX' s, fL s) = (x', L)).card *
          Fintype.card (LSubSet ctx.m sL) =
          (Finset.univ.filter fun s : MatchSimSeed ctx ctx.R => fX' s = x').card := by
        let C₀ := (Finset.univ.filter fun xr :
          GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) => ctx.sampleNx xr.1 xr.2 = x')
        have hl : (Finset.univ.filter fun s : MatchSimSeed ctx ctx.R => (fX' s, fL s) = (x', L)).card =
            C₀.card * Fintype.card (GridVec ctx.t (5 * ctx.m)) := by
          rw [← Finset.card_univ (α := GridVec ctx.t (5 * ctx.m)), ← Finset.card_product]
          refine Finset.card_bij (fun s _ => ((s.2.1, s.2.2.1), s.2.2.2)) ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff,
              fX', fL, C₀, Finset.mem_product] at hs ⊢; exact ⟨hs.1, trivial⟩
          · intro s₁ hs₁ s₂ hs₂ heq
            have h1 := (Prod.ext_iff.mp (Finset.mem_filter.mp hs₁).2).2
            have h2 := (Prod.ext_iff.mp (Finset.mem_filter.mp hs₂).2).2
            exact Prod.ext (h1.trans h2.symm)
              (Prod.ext (congrArg (·.1.1) heq) (Prod.ext (congrArg (·.1.2) heq) (congrArg (·.2) heq)))
          · intro ⟨⟨x, rN⟩, yAux⟩ hp
            have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            exact ⟨(L, x, rN, yAux), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hx rfl⟩, rfl⟩
        have hr : (Finset.univ.filter fun s : MatchSimSeed ctx ctx.R => fX' s = x').card =
            C₀.card * Fintype.card (LSubSet ctx.m sL) * Fintype.card (GridVec ctx.t (5 * ctx.m)) := by
          rw [← Finset.card_univ (α := LSubSet ctx.m sL),
            ← Finset.card_univ (α := GridVec ctx.t (5 * ctx.m)),
            ← Finset.card_product, ← Finset.card_product]
          refine Finset.card_bij (fun s _ => (((s.2.1, s.2.2.1), s.1), s.2.2.2)) ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fX', C₀,
              Finset.mem_product] at hs ⊢; exact ⟨⟨hs, trivial⟩, trivial⟩
          · intro _ _ _ _ heq
            exact Prod.ext (congrArg (·.1.2) heq)
              (Prod.ext (congrArg (·.1.1.1) heq) (Prod.ext (congrArg (·.1.1.2) heq) (congrArg (·.2) heq)))
          · intro ⟨⟨⟨x, rN⟩, L₀⟩, yAux⟩ hp
            have hx := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1).2
            exact ⟨(L₀, x, rN, yAux), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        rw [hl, hr]; ring
      have hcL_ne : (Fintype.card (LSubSet ctx.m sL) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcm_ne : (Fintype.card (MatchSimSeed ctx ctx.R) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hc1r : ((Finset.univ.filter fun s : MatchSimSeed ctx ctx.R =>
            (fX' s, fL s) = (x', L)).card : ℝ) * (Fintype.card (LSubSet ctx.m sL) : ℝ) =
          ((Finset.univ.filter fun s : MatchSimSeed ctx ctx.R => fX' s = x').card : ℝ) := by
        exact_mod_cast hc1
      simp only [one_div]; rw [div_eq_mul_inv, div_eq_mul_inv]; field_simp [hcL_ne, hcm_ne]; linarith
    rw [hp_fac]; exact condEntropyPair_prod (isDist_pushMapDist hμ fX') isDist_unifDist
  linarith

private noncomputable def maskInGrid (ctx : EmbedCtx) {sL : Nat} (ht_pos : 0 < ctx.t)
    (L : LSubSet ctx.m sL) (y : GridVec ctx.t (5 * ctx.m)) : GridVec ctx.t (5 * ctx.m) :=
  fun i => if i ∈ ctx.matchGridSet L.1 then y i else ⟨0, ht_pos⟩

private theorem st13_lemma8_perL (ctx : EmbedCtx) (L : LSubSet ctx.m (ctx.m_rep * ctx.R)) :
    let sL := ctx.m_rep * ctx.R
    let Z₀ := GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) × GridVec ctx.t (5 * ctx.m)
    let Xz : Z₀ → GridVec ctx.t (5 * ctx.m) := fun z => ctx.sampleNx z.1 z.2.1
    condEntropyPair (pushMapDist (unifDist : Z₀ → ℝ)
        (fun z => (Xz z, ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2)))) =
      (∑ x' : GridVec ctx.t (5 * ctx.m), pairMargA ctx.pairLawX'XI x' *
        gridSubEntropy (condPairB ctx.pairLawX'XI x') L.1) +
        ((5 * ctx.m - sL : Nat) : ℝ) * Real.log (ctx.t : ℝ) := by
  classical
  intro sL Z₀ Xz
  have ht_pos : 0 < ctx.t := NeZero.pos ctx.t
  have hsL_le_m : sL ≤ ctx.m := le_trans (Nat.mul_le_mul_left _ ctx.hRn') ctx.hrep_le
  have hsL_le : sL ≤ 5 * ctx.m := hsL_le_m.trans (by omega)
  have hpZ : IsDist (unifDist : Z₀ → ℝ) := isDist_unifDist
  let D : ℝ := (ctx.t : ℝ) ^ (5 * ctx.m - sL)
  have hD : 0 < D := by positivity
  have hsc : ∀ x' y, pushMapDist (unifDist : Z₀ → ℝ)
      (fun z => (Xz z, ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2))) (x', y) =
      pushMapDist (unifDist : Z₀ → ℝ) (fun z => (Xz z, maskInGrid ctx ht_pos L z.1))
        (x', maskInGrid ctx ht_pos L y) / D := by
    intro x' y
    rw [pushMapDist_unif_card _ _ (fun _ => Iff.rfl), pushMapDist_unif_card _ _ (fun _ => Iff.rfl)]
    let C_xr := (Finset.univ.filter fun xr :
      GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) =>
      ctx.sampleNx xr.1 xr.2 = x' ∧ maskInGrid ctx ht_pos L xr.1 = maskInGrid ctx ht_pos L y)
    have h1 : (Finset.univ.filter fun z : Z₀ =>
        (Xz z, ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2)) = (x', y)).card =
        C_xr.card * ctx.t ^ sL := by
      let Y_ok := Finset.univ.filter fun yAux : GridVec ctx.t (5 * ctx.m) =>
        ∀ i ∈ Finset.univ \ ctx.matchGridSet L.1, yAux i = y i
      have hYok_card : Y_ok.card = ctx.t ^ sL := by
        rw [card_grid_eqOn, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, ctx.matchGridSet_card, L.2]; congr 1; omega
      rw [← hYok_card, ← Finset.card_product]
      refine Finset.card_bij (fun z _ => ((z.1, z.2.1), z.2.2)) ?_ ?_ ?_
      · intro ⟨x, rN, yAux⟩ hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, C_xr, Y_ok,
          Finset.mem_product, Finset.mem_sdiff] at hz ⊢
        refine ⟨⟨hz.1, funext fun i => ?_⟩, fun i hi => ?_⟩
        · by_cases hi' : i ∈ ctx.matchGridSet L.1
          · have hmy := congrFun hz.2 i
            simp only [EmbedCtx.matchSimY, hi', ↓reduceIte] at hmy; simp [maskInGrid, hi', hmy]
          · simp [maskInGrid, hi']
        · have hmy := congrFun hz.2 i; simp only [EmbedCtx.matchSimY, hi, ↓reduceIte] at hmy; exact hmy
      · intro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h; exact Prod.ext (congrArg (·.1.1) h)
          (Prod.ext (congrArg (·.1.2) h) (congrArg (·.2) h))
      · intro ⟨⟨x, rN⟩, yAux⟩ hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, C_xr, Y_ok,
          Finset.mem_sdiff] at hp
        refine ⟨(x, rN, yAux), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hp.1.1 (funext fun i => ?_)⟩, rfl⟩
        by_cases hi : i ∈ ctx.matchGridSet L.1
        · have hmx := congrFun hp.1.2 i; simp only [maskInGrid, hi, ↓reduceIte] at hmx
          simp [EmbedCtx.matchSimY, hi, hmx]
        · simp [EmbedCtx.matchSimY, hi, hp.2 i hi]
    have h2 : (Finset.univ.filter fun z : Z₀ => (Xz z, maskInGrid ctx ht_pos L z.1) =
        (x', maskInGrid ctx ht_pos L y)).card = C_xr.card * ctx.t ^ (5 * ctx.m) := by
      have hc_grid : Fintype.card (GridVec ctx.t (5 * ctx.m)) = ctx.t ^ (5 * ctx.m) := by simp
      rw [← hc_grid, ← Finset.card_univ (α := GridVec ctx.t (5 * ctx.m)), ← Finset.card_product]
      refine Finset.card_bij (fun z _ => ((z.1, z.2.1), z.2.2)) ?_ ?_ ?_
      · intro ⟨x, rN, yAux⟩ hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff,
          C_xr, Finset.mem_product] at hz ⊢; exact ⟨hz, trivial⟩
      · intro _ _ _ _ h; exact Prod.ext (congrArg (·.1.1) h)
          (Prod.ext (congrArg (·.1.2) h) (congrArg (·.2) h))
      · intro ⟨⟨x, rN⟩, yAux⟩ hp
        have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        exact ⟨(x, rN, yAux), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hx.1 hx.2⟩, rfl⟩
    have h1r : ((Finset.univ.filter fun z : Z₀ =>
        (Xz z, ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2)) = (x', y)).card : ℝ) =
        (C_xr.card : ℝ) * (ctx.t : ℝ) ^ sL := by exact_mod_cast h1
    have h2r : ((Finset.univ.filter fun z : Z₀ => (Xz z, maskInGrid ctx ht_pos L z.1) =
        (x', maskInGrid ctx ht_pos L y)).card : ℝ) =
        (C_xr.card : ℝ) * (ctx.t : ℝ) ^ (5 * ctx.m) := by exact_mod_cast h2
    rw [h1r, h2r]
    have ht_pow : (ctx.t : ℝ) ^ (5 * ctx.m) = (ctx.t : ℝ) ^ sL * D := by
      dsimp only [D]; rw [← pow_add, Nat.add_sub_cancel' hsL_le]
    have hcZ_ne : (Fintype.card Z₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ht_pow]; field_simp [hcZ_ne, hD.ne']
  have hfib : ∀ w : GridVec ctx.t (5 * ctx.m),
      pushMapDist (unifDist : Z₀ → ℝ) (fun z : Z₀ => maskInGrid ctx ht_pos L z.1) w ≠ 0 →
      ((Finset.univ.filter fun y : GridVec ctx.t (5 * ctx.m) => maskInGrid ctx ht_pos L y = w).card : ℝ) = D := by
    intro w hw0
    have hne_f : (Finset.univ.filter fun z : Z₀ => maskInGrid ctx ht_pos L z.1 = w).Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      apply hw0; rw [pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl), he, Finset.sum_empty]
    obtain ⟨z₀, hz₀⟩ := hne_f
    have hmw : maskInGrid ctx ht_pos L z₀.1 = w := (Finset.mem_filter.mp hz₀).2
    have hf_eq : (Finset.univ.filter fun y : GridVec ctx.t (5 * ctx.m) => maskInGrid ctx ht_pos L y = w) =
        Finset.univ.filter fun y => ∀ i ∈ ctx.matchGridSet L.1, y i = w i := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · intro hy i hi; have hmy := congrFun hy i; simpa [maskInGrid, hi] using hmy
      · intro hy; funext i; by_cases hi : i ∈ ctx.matchGridSet L.1
        · simp [maskInGrid, hi, hy i hi]
        · rw [← hmw]; simp [maskInGrid, hi]
    rw [hf_eq, card_grid_eqOn, ctx.matchGridSet_card, L.2]; dsimp only [D]; push_cast; rfl
  have hent := entropy_pushMapDist_scale hpZ Xz (maskInGrid ctx ht_pos L) hD
    (fun z => ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2)) (fun z => maskInGrid ctx ht_pos L z.1) hsc hfib
  have hc1 := entropy_pair_eq_add_cond
    (isDist_pushMapDist hpZ (fun z => (Xz z, ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2))))
  have hc2 := entropy_pair_eq_add_cond (isDist_pushMapDist hpZ (fun z => (Xz z, maskInGrid ctx ht_pos L z.1)))
  rw [pushMapDist_margA] at hc1; rw [pushMapDist_margA] at hc2
  have hlogD : Real.log D = ((5 * ctx.m - sL : Nat) : ℝ) * Real.log (ctx.t : ℝ) := by
    dsimp only [D]; rw [Real.log_pow]
  have hper_eq : condEntropyPair (pushMapDist (unifDist : Z₀ → ℝ)
        (fun z => (Xz z, ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2)))) =
      condEntropyPair (pushMapDist (unifDist : Z₀ → ℝ) (fun z => (Xz z, maskInGrid ctx ht_pos L z.1))) +
        ((5 * ctx.m - sL : Nat) : ℝ) * Real.log (ctx.t : ℝ) := by linarith
  clear hent hc1 hc2 hlogD hfib hsc hpZ hD D
  let emb := ctx.I.orderEmbOfFin ctx.hI
  let proj : GridVec ctx.t (5 * ctx.m) → GridVec ctx.t ctx.m := fun x j => x (emb j)
  let Z_xr := GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))
  have hpXI_eq : ctx.pairLawX'XI = pushMapDist (unifDist : Z_xr → ℝ)
      (fun xr => (ctx.sampleNx xr.1 xr.2, proj xr.1)) := by
    funext ⟨x', xI⟩; symm; unfold EmbedCtx.pairLawX'XI
    rw [pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl)]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun xr : Z_xr =>
      (ctx.sampleNx xr.1 xr.2, proj xr.1) = (x', xI))
      (t := Finset.univ.filter fun x => proj x = xI) (g := (·.1)) (fun xr h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at h ⊢; exact h.2)]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_bij (fun xr _ => xr.2) ?_ ?_ ?_ ?_
    · intro ⟨x₁, rN⟩ hxr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hxr ⊢
      rcases hxr with ⟨⟨h1, _⟩, rfl⟩; exact h1
    · intro ⟨x₁, rN₁⟩ h₁ ⟨x₂, rN₂⟩ h₂ hr
      have hx1 := (Finset.mem_filter.mp h₁).2; have hx2 := (Finset.mem_filter.mp h₂).2
      exact Prod.ext (hx1.trans hx2.symm) hr
    · intro rN hrN; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hrN
      exact ⟨(x, rN), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hrN hx⟩, rfl⟩, rfl⟩
    · intro _ _; rfl
  let ι_L : (↥L.1 → Fin ctx.t) → GridVec ctx.t (5 * ctx.m) :=
    fun g i => if h : ∃ j : Fin ctx.m, emb j = i then
      let j := Classical.choose h
      if hj : j ∈ L.1 then g ⟨j, hj⟩ else ⟨0, ht_pos⟩ else ⟨0, ht_pos⟩
  have hι_inj : Function.Injective ι_L := fun g₁ g₂ heq => by
    funext ⟨j, hj⟩; have h1 := congrFun heq (emb j)
    have hex : ∃ j' : Fin ctx.m, emb j' = emb j := ⟨j, rfl⟩
    have hc : Classical.choose hex = j := emb.injective (Classical.choose_spec hex)
    simp only [ι_L, hex, ↓reduceDIte] at h1
    have hch : Classical.choose hex ∈ L.1 := hc.symm ▸ hj
    have h1' : (if h : Classical.choose hex ∈ L.1 then g₁ ⟨Classical.choose hex, h⟩ else ⟨0, ht_pos⟩) =
        (if h : Classical.choose hex ∈ L.1 then g₂ ⟨Classical.choose hex, h⟩ else ⟨0, ht_pos⟩) := h1
    simp only [hch, ↓reduceDIte] at h1'
    have hcast : ∀ g : ↥L.1 → Fin ctx.t, g ⟨Classical.choose hex, hch⟩ = g ⟨j, hj⟩ := fun g =>
      congrArg g (Subtype.ext hc)
    rwa [hcast g₁, hcast g₂] at h1'
  have hmask_ι : ∀ x, maskInGrid ctx ht_pos L x = ι_L (fun j : ↥L.1 => proj x j.1) := fun x => by
    funext i; dsimp only [maskInGrid, ι_L, proj]
    by_cases hi : i ∈ ctx.matchGridSet L.1
    · obtain ⟨j, hjL, hij⟩ := Finset.mem_image.mp hi
      simp only [hi, ↓reduceIte]; rw [← hij]
      have h_emb : (ctx.I.orderEmbOfFin ctx.hI) j = emb j := rfl
      rw [h_emb]
      have hex : ∃ j' : Fin ctx.m, emb j' = emb j := ⟨j, rfl⟩
      have hc : Classical.choose hex = j := emb.injective (Classical.choose_spec hex)
      simp only [hex, ↓reduceDIte, hc, hjL]
    · simp only [hi, ↓reduceIte]
      split_ifs with hex hc
      · exfalso; apply hi; rw [← Classical.choose_spec hex]; exact Finset.mem_image_of_mem _ hc
      · rfl
      · rfl
  have hq_xr : pushMapDist (unifDist : Z₀ → ℝ) (fun z => (Xz z, maskInGrid ctx ht_pos L z.1)) =
      pushMapDist (unifDist : Z_xr → ℝ) (fun xr => (ctx.sampleNx xr.1 xr.2, maskInGrid ctx ht_pos L xr.1)) := by
    funext ⟨x', y⟩
    rw [pushMapDist_unif_card _ _ (fun _ => Iff.rfl), pushMapDist_unif_card _ _ (fun _ => Iff.rfl)]
    have hc_eq : (Finset.univ.filter fun z : Z₀ => (Xz z, maskInGrid ctx ht_pos L z.1) = (x', y)).card =
        (Finset.univ.filter fun xr : Z_xr => (ctx.sampleNx xr.1 xr.2, maskInGrid ctx ht_pos L xr.1) = (x', y)).card *
          Fintype.card (GridVec ctx.t (5 * ctx.m)) := by
      rw [← Finset.card_univ (α := GridVec ctx.t (5 * ctx.m)), ← Finset.card_product]
      refine Finset.card_bij (fun z _ => ((z.1, z.2.1), z.2.2)) ?_ ?_ ?_
      · intro ⟨x, rN, yAux⟩ hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, Xz] at hz ⊢; exact ⟨hz, trivial⟩
      · intro _ _ _ _ h; exact Prod.ext (congrArg (·.1.1) h)
          (Prod.ext (congrArg (·.1.2) h) (congrArg (·.2) h))
      · intro ⟨⟨x, rN⟩, yAux⟩ hp
        have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        exact ⟨(x, rN, yAux), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hc_eq_r : ((Finset.univ.filter fun z : Z₀ =>
          (Xz z, maskInGrid ctx ht_pos L z.1) = (x', y)).card : ℝ) =
        ((Finset.univ.filter fun xr : Z_xr =>
          (ctx.sampleNx xr.1 xr.2, maskInGrid ctx ht_pos L xr.1) = (x', y)).card : ℝ) *
          (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) := by exact_mod_cast hc_eq
    have hcz0 : (Fintype.card Z₀ : ℝ) =
        (Fintype.card Z_xr : ℝ) * (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) := by
      simp only [Z₀, Z_xr, Fintype.card_prod]; push_cast; ring
    have h1 : (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h2 : (Fintype.card Z_xr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hc_eq_r, hcz0]; field_simp [h1, h2]
  have hsh_eq : condEntropyPair (pushMapDist (unifDist : Z₀ → ℝ) (fun z => (Xz z, maskInGrid ctx ht_pos L z.1))) =
      ∑ x' : GridVec ctx.t (5 * ctx.m), pairMargA ctx.pairLawX'XI x' *
        gridSubEntropy (condPairB ctx.pairLawX'XI x') L.1 := by
    rw [hq_xr]; unfold condEntropyPair
    have hma : pairMargA (pushMapDist (unifDist : Z_xr → ℝ)
        (fun xr => (ctx.sampleNx xr.1 xr.2, maskInGrid ctx ht_pos L xr.1))) = pairMargA ctx.pairLawX'XI := by
      rw [pushMapDist_margA, hpXI_eq, pushMapDist_margA]
    rw [hma]; refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases hx0 : pairMargA ctx.pairLawX'XI x' = 0
    · simp [hx0]
    · congr 1
      have hcb_push : condPairB (pushMapDist (unifDist : Z_xr → ℝ)
          (fun xr => (ctx.sampleNx xr.1 xr.2, maskInGrid ctx ht_pos L xr.1))) x' =
          pushMapDist (gridMarg (condPairB ctx.pairLawX'XI x') L.1) ι_L := by
        funext w
        have hcb_eq : condPairB (pushMapDist (unifDist : Z_xr → ℝ)
            (fun xr => (ctx.sampleNx xr.1 xr.2, maskInGrid ctx ht_pos L xr.1))) x' w =
            pushMapDist (condPairB ctx.pairLawX'XI x') (fun xI => ι_L (fun j => xI j.1)) w := by
          unfold condPairB; rw [hma]; simp only [hx0, ↓reduceIte]
          rw [hpXI_eq, pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl), pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl)]
          simp_rw [pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl)]
          rw [← Finset.sum_div]; congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun xr : Z_xr =>
              (ctx.sampleNx xr.1 xr.2, maskInGrid ctx ht_pos L xr.1) = (x', w))
            (t := Finset.univ.filter fun xI : GridVec ctx.t ctx.m => ι_L (fun j => xI j.1) = w)
            (g := fun xr => proj xr.1) (fun xr hxr => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hxr ⊢
              rw [← hmask_ι xr.1]; exact hxr.2)]
          refine Finset.sum_congr rfl fun xI hxI => Finset.sum_congr ?_ fun _ _ => rfl
          ext xr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hxI ⊢
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by rw [hmask_ι xr.1, h2]; exact hxI⟩, h2⟩⟩
        rw [hcb_eq, ← pushMapDist_comp]
        congr 1; funext g; unfold gridMarg ST13DiscreteGridIsoperimetricCore.restrictGrid pushMapDist
        exact Finset.sum_congr (by ext xI; simp [Finset.mem_filter, funext_iff]) fun _ _ => rfl
      rw [hcb_push, entropy_pushMapDist_inj _ _ ι_L hι_inj, pushMapDist_id]
      rfl
  dsimp only [sL] at hper_eq ⊢
  rw [hsh_eq] at hper_eq
  exact hper_eq

private theorem st13_lemma8_partA (ctx : EmbedCtx)
    (hiso2 : ((ctx.m : ℝ) - (ctx.M : ℝ)) * Real.logb 2 (ctx.k : ℝ) -
        ((5 * ctx.m : Nat) : ℝ) * Real.logb 2 (ctx.k : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) ≤
      expect (unifProbDist (GridVec ctx.t (5 * ctx.m))) (fun x => logZero (ctx.nx x).card)) :
    let sL := ctx.m_rep * ctx.R; let μ : MatchSimSeed ctx ctx.R → ℝ := unifDist
    let fX' : MatchSimSeed ctx ctx.R → GridVec ctx.t (5 * ctx.m) := fun s => ctx.sampleNx s.2.1 s.2.2.1
    let fY : MatchSimSeed ctx ctx.R → GridVec ctx.t (5 * ctx.m) := fun s => ctx.matchSimY ctx.R s
    let fL : MatchSimSeed ctx ctx.R → LSubSet ctx.m sL := fun s => s.1
    ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.t : ℝ) -
      ((sL * ctx.M : Nat) : ℝ) / (ctx.m : ℝ) * Real.log (ctx.k : ℝ) -
      5 * (sL : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) * Real.log (ctx.k : ℝ) - Real.log 2 ≤
      condEntropyPair (pushMapDist μ (fun s => ((fX' s, fL s), fY s))) := by
  classical
  intro sL μ fX' fY fL
  have hsL_le_m : sL ≤ ctx.m := le_trans (Nat.mul_le_mul_left _ ctx.hRn') ctx.hrep_le
  have hsL_le : sL ≤ 5 * ctx.m := hsL_le_m.trans (by omega)
  let Z₀ := GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m)) × GridVec ctx.t (5 * ctx.m)
  let Xz : Z₀ → GridVec ctx.t (5 * ctx.m) := fun z => ctx.sampleNx z.1 z.2.1
  have hfy_avg : condEntropyPair (pushMapDist μ (fun s => ((fX' s, fL s), fY s))) =
      ((Fintype.card (LSubSet ctx.m sL) : ℝ)⁻¹ * ∑ L : LSubSet ctx.m sL,
        ∑ x' : GridVec ctx.t (5 * ctx.m), pairMargA ctx.pairLawX'XI x' *
          gridSubEntropy (condPairB ctx.pairLawX'XI x') L.1) +
        ((5 * ctx.m - sL : Nat) : ℝ) * Real.log (ctx.t : ℝ) := by
    have h0 : condEntropyPair (pushMapDist μ (fun s => ((fX' s, fL s), fY s))) =
        (Fintype.card (LSubSet ctx.m sL) : ℝ)⁻¹ * ∑ L : LSubSet ctx.m sL,
          condEntropyPair (pushMapDist (unifDist : Z₀ → ℝ)
            (fun z => (Xz z, ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2)))) :=
      condEntropyPair_swap_avg_L (L := LSubSet ctx.m sL) (Z := Z₀) Xz
        (fun L z => ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2))
    rw [h0]
    have hsum : (∑ L : LSubSet ctx.m sL,
          condEntropyPair (pushMapDist (unifDist : Z₀ → ℝ)
            (fun z => (Xz z, ctx.matchSimY ctx.R (L, z.1, z.2.1, z.2.2))))) =
        (∑ L : LSubSet ctx.m sL,
          ∑ x' : GridVec ctx.t (5 * ctx.m), pairMargA ctx.pairLawX'XI x' *
            gridSubEntropy (condPairB ctx.pairLawX'XI x') L.1) +
        (Fintype.card (LSubSet ctx.m sL) : ℝ) *
          (((5 * ctx.m - sL : Nat) : ℝ) * Real.log (ctx.t : ℝ)) := by
      have heq := Finset.sum_congr rfl fun L (_ : L ∈ (Finset.univ : Finset (LSubSet ctx.m sL))) =>
        st13_lemma8_perL ctx L
      dsimp only [sL] at heq ⊢
      rw [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum, mul_add]
    have hcL : (Fintype.card (LSubSet ctx.m sL) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hcL, one_mul]
  have havg_shearer : ((sL : ℝ) / (ctx.m : ℝ)) * condEntropyPair ctx.pairLawX'XI ≤
      (Fintype.card (LSubSet ctx.m sL) : ℝ)⁻¹ * ∑ L : LSubSet ctx.m sL,
        ∑ x' : GridVec ctx.t (5 * ctx.m), pairMargA ctx.pairLawX'XI x' *
          gridSubEntropy (condPairB ctx.pairLawX'XI x') L.1 := by
    let r := (Finset.univ.filter fun L : LSubSet ctx.m sL => ⟨0, ctx.hm⟩ ∈ L.1).card
    have hcover : ∀ j : Fin ctx.m, r ≤ (Finset.univ.filter fun L : LSubSet ctx.m sL => j ∈ L.1).card := by
      intro j; have hm0 : (0 : Nat) < ctx.m := ctx.hm
      have e1 := card_lSubset_mem_const (sL := sL) ⟨0, ctx.hm⟩
      have e2 := card_lSubset_mem_const (sL := sL) j
      have heq : ctx.m * r = ctx.m * (Finset.univ.filter fun L : LSubSet ctx.m sL => j ∈ L.1).card := by
        convert (e1.trans e2.symm)
      exact le_of_eq (Nat.eq_of_mul_eq_mul_left hm0 heq)
    have hpt : ∀ x' : GridVec ctx.t (5 * ctx.m),
        (r : ℝ) * entropy (condPairB ctx.pairLawX'XI x') ≤
          ∑ L : LSubSet ctx.m sL, gridSubEntropy (condPairB ctx.pairLawX'XI x') L.1 := fun x' =>
      condPairB_shearer_lSubSet ctx.isDist_pairLawX'XI r (fun j => by convert hcover j) x'
    have hcL_pos : (0 : ℝ) < (Fintype.card (LSubSet ctx.m sL) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hm_posR : (0 : ℝ) < (ctx.m : ℝ) := by exact_mod_cast ctx.hm
    have hmul_eq : ((sL : ℝ) / (ctx.m : ℝ)) = (r : ℝ) / (Fintype.card (LSubSet ctx.m sL) : ℝ) := by
      have heq : (ctx.m : ℝ) * (r : ℝ) = (sL : ℝ) * (Fintype.card (LSubSet ctx.m sL) : ℝ) := by
        exact_mod_cast card_lSubset_mem_const (sL := sL) ⟨0, ctx.hm⟩
      rw [div_eq_div_iff hm_posR.ne' hcL_pos.ne']; linarith
    calc ((sL : ℝ) / (ctx.m : ℝ)) * condEntropyPair ctx.pairLawX'XI
        = (Fintype.card (LSubSet ctx.m sL) : ℝ)⁻¹ *
            ((r : ℝ) * ∑ x', pairMargA ctx.pairLawX'XI x' * entropy (condPairB ctx.pairLawX'XI x')) := by
          rw [hmul_eq, div_eq_inv_mul]; unfold condEntropyPair; ring
      _ = (Fintype.card (LSubSet ctx.m sL) : ℝ)⁻¹ *
            ∑ x', pairMargA ctx.pairLawX'XI x' * ((r : ℝ) * entropy (condPairB ctx.pairLawX'XI x')) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (Fintype.card (LSubSet ctx.m sL) : ℝ)⁻¹ *
            ∑ x', pairMargA ctx.pairLawX'XI x' *
              ∑ L : LSubSet ctx.m sL, gridSubEntropy (condPairB ctx.pairLawX'XI x') L.1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ =>
            mul_le_mul_of_nonneg_left (hpt x') ((isDist_pairMargA ctx.isDist_pairLawX'XI).nonneg _))
            (inv_nonneg.mpr hcL_pos.le)
      _ = (Fintype.card (LSubSet ctx.m sL) : ℝ)⁻¹ *
            ∑ L : LSubSet ctx.m sL, ∑ x',
              pairMargA ctx.pairLawX'XI x' * gridSubEntropy (condPairB ctx.pairLawX'XI x') L.1 := by
          congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hx_lb := st13_lemma9_x_uniform hiso2
  have hsm_nn : (0 : ℝ) ≤ (sL : ℝ) / (ctx.m : ℝ) := by positivity
  have hx_scaled := mul_le_mul_of_nonneg_left hx_lb hsm_nn
  have hm_neR : (ctx.m : ℝ) ≠ 0 := by exact_mod_cast (by have := ctx.hm; omega : ctx.m ≠ 0)
  have h_t_split : ((sL : ℝ) / (ctx.m : ℝ)) * ((ctx.m : ℝ) * Real.log (ctx.t : ℝ)) +
      ((5 * ctx.m - sL : Nat) : ℝ) * Real.log (ctx.t : ℝ) =
      ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.t : ℝ) := by
    rw [Nat.cast_sub hsL_le, Nat.cast_mul]; field_simp [hm_neR]; ring
  have h_k1 : ((sL : ℝ) / (ctx.m : ℝ)) * ((ctx.M : ℝ) * Real.log (ctx.k : ℝ)) =
      ((sL * ctx.M : Nat) : ℝ) / (ctx.m : ℝ) * Real.log (ctx.k : ℝ) := by push_cast; ring
  have h_k2 : ((sL : ℝ) / (ctx.m : ℝ)) * (((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.k : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ)) =
      5 * (sL : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) * Real.log (ctx.k : ℝ) := by push_cast; field_simp [hm_neR]
  have h_log2 : ((sL : ℝ) / (ctx.m : ℝ)) * Real.log 2 ≤ Real.log 2 :=
    mul_le_of_le_one_left (Real.log_nonneg (by norm_num))
      ((div_le_one (by exact_mod_cast ctx.hm)).mpr (by exact_mod_cast hsL_le_m))
  rw [hfy_avg]; nlinarith [havg_shearer, hx_scaled, h_t_split, h_k1, h_k2, h_log2]

private theorem matchSimY_matchFin_inter (ctx : EmbedCtx) (s : MatchSimSeed ctx ctx.R) :
    ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1 =
      ctx.matchFin s.2.1 (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1 := by
  ext j
  simp only [EmbedCtx.matchFin, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  have hL : j ∈ s.1.1 → ctx.matchSimY ctx.R s (ctx.I.orderEmbOfFin ctx.hI j) =
      s.2.1 (ctx.I.orderEmbOfFin ctx.hI j) := fun hjL => by
    have hm : ctx.I.orderEmbOfFin ctx.hI j ∈ ctx.matchGridSet s.1.1 :=
      Finset.mem_image_of_mem (ctx.I.orderEmbOfFin ctx.hI) hjL
    simp only [EmbedCtx.matchSimY, hm, ↓reduceIte]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans (hL h2), h2⟩, fun ⟨h1, h2⟩ => ⟨h1.trans (hL h2).symm, h2⟩⟩

private theorem st13_lemma8_partB (ctx : EmbedCtx)
    (hM1448 : 1448 ≤ ctx.M) (hk80 : 80 * ctx.M ≤ ctx.k) (hk81 : ctx.k ≤ 81 * ctx.M)
    (hL_ub : ctx.m_rep * ctx.R * ctx.M ≤ 10 * ctx.m) (hM_log : 100 * Real.log (5 * (ctx.m : ℝ)) ≤ (ctx.M : ℝ))
    (hiso1 : probEvent (unifProbDist (GridVec ctx.t (5 * ctx.m))) (fun x => (ctx.nx x).card = 0) ≤
      (5 : ℝ) ^ (-(ctx.M : ℝ)))
    (hiso2 : ((ctx.m : ℝ) - (ctx.M : ℝ)) * Real.logb 2 (ctx.k : ℝ) -
        ((5 * ctx.m : Nat) : ℝ) * Real.logb 2 (ctx.k : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) ≤
      expect (unifProbDist (GridVec ctx.t (5 * ctx.m))) (fun x => logZero (ctx.nx x).card)) :
    let sL := ctx.m_rep * ctx.R; let μ : MatchSimSeed ctx ctx.R → ℝ := unifDist
    let fX' : MatchSimSeed ctx ctx.R → GridVec ctx.t (5 * ctx.m) := fun s => ctx.sampleNx s.2.1 s.2.2.1
    let fY : MatchSimSeed ctx ctx.R → GridVec ctx.t (5 * ctx.m) := fun s => ctx.matchSimY ctx.R s
    let fL : MatchSimSeed ctx ctx.R → LSubSet ctx.m sL := fun s => s.1
    condEntropyPair (pushMapDist μ (fun s => ((fX' s, fY s), fL s))) - entropy (unifDist : LSubSet ctx.m sL → ℝ) ≤
      2 + 41 * Real.log 2 - ((sL : ℝ) / (ctx.m : ℝ)) * (1 - (5 : ℝ) ^ (-(ctx.M : ℝ))) * (ctx.M : ℝ) *
        Real.log ((ctx.m : ℝ) / (sL : ℝ)) := by
  classical
  intro sL μ fX' fY fL
  have hμ : IsDist μ := isDist_unifDist
  have hsL_le_m : sL ≤ ctx.m := le_trans (Nat.mul_le_mul_left _ ctx.hRn') ctx.hrep_le
  let fZ : MatchSimSeed ctx ctx.R → Finset (Fin ctx.m) := fun s => ctx.matchFin (fY s) (fX' s)
  let mkC : Finset (Fin ctx.m) → LSubSet ctx.m sL → Fin (ctx.m + 1) := fun z L =>
    ⟨(z \ L.1).card, Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))⟩
  let fC : MatchSimSeed ctx ctx.R → Fin (ctx.m + 1) := fun s => mkC (fZ s) (fL s)
  have hLZ_le : condEntropyPair (pushMapDist μ (fun s => ((fX' s, fY s), fL s))) ≤
      condEntropyPair (pushMapDist μ (fun s => (fZ s, fL s))) :=
    condEntropyPair_push_proj_le hμ (fun s => (fX' s, fY s)) fL (fun x'y => ctx.matchFin x'y.2 x'y.1)
  have hZL_ZLC : condEntropyPair (pushMapDist μ (fun s => (fZ s, fL s))) =
      condEntropyPair (pushMapDist μ (fun s => (fZ s, fC s))) +
      condEntropyPair (pushMapDist μ (fun s => ((fZ s, fC s), fL s))) := by
    have hc1 := entropy_pair_eq_add_cond (isDist_pushMapDist hμ (fun s => (fZ s, fL s)))
    have hc2 := entropy_pair_eq_add_cond (isDist_pushMapDist hμ (fun s => (fZ s, (fL s, fC s))))
    have hinj : entropy (pushMapDist μ (fun s => (fZ s, (fL s, fC s)))) =
        entropy (pushMapDist μ (fun s => (fZ s, fL s))) :=
      entropy_pushMapDist_inj μ (fun s => (fZ s, fL s))
        (fun zL => (zL.1, (zL.2, mkC zL.1 zL.2)))
        (fun ⟨_, _⟩ ⟨_, _⟩ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
    have heq_in : condEntropyPair (pushMapDist μ (fun s => (fZ s, (fL s, fC s)))) =
        condEntropyPair (pushMapDist μ (fun s => (fZ s, (fC s, fL s)))) := by
      have h1 := entropy_pair_eq_add_cond (isDist_pushMapDist hμ (fun s => (fZ s, (fL s, fC s))))
      have h2 := entropy_pair_eq_add_cond (isDist_pushMapDist hμ (fun s => (fZ s, (fC s, fL s))))
      have he := entropy_pushMapDist_inj μ (fun s => (fZ s, (fL s, fC s)))
        (fun x => (x.1, (x.2.2, x.2.1))) (fun ⟨_, _, _⟩ ⟨_, _, _⟩ he => by
          simp only [Prod.mk.injEq] at he; exact Prod.ext he.1 (Prod.ext he.2.2 he.2.1))
      rw [pushMapDist_margA] at h1; rw [pushMapDist_margA] at h2; linarith
    rw [pushMapDist_margA] at hc1; rw [pushMapDist_margA] at hc2
    have ht := condEntropyPair_triple hμ fZ fC fL
    linarith
  have hC_ub : condEntropyPair (pushMapDist μ (fun s => (fZ s, fC s))) ≤ 2 := by
    have hle1 := condEntropyPair_le_entropy_B (isDist_pushMapDist hμ (fun s => (fZ s, fC s)))
    rw [pushMapDist_margB] at hle1
    have hpush_eq : pushMapDist μ fC = pushFinDist ctx.m μ fC := by
      funext k; rw [pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl)]; unfold pushFinDist
      exact Finset.sum_congr (by ext s; simp) fun _ _ => rfl
    have hexp_C : (∑ s : MatchSimSeed ctx ctx.R, μ s * ((fC s).val : ℝ)) ≤ 1 / 20 := by
      have h_eq : (∑ s : MatchSimSeed ctx ctx.R, μ s * ((fC s).val : ℝ)) =
          expect (unifProbDist (MatchSimSeed ctx ctx.R)) (fun s =>
            ((ctx.matchFin (ctx.matchSimY ctx.R s) (ctx.sampleNx s.2.1 s.2.2.1) \ s.1.1).card : ℝ)) := by
        unfold expect unifProbDist
        exact Finset.sum_congr rfl fun s _ => by dsimp only [μ, fC, fZ, fY, fX', mkC, unifDist]; rw [one_div]
      exact h_eq ▸ ctx.exp_Z_diff_le
    exact hle1.trans (hpush_eq.symm ▸ entropy_pushFinDist_le_two ctx.m hμ fC hexp_C)
  let pZCL := pushMapDist μ (fun s => ((fZ s, fC s), fL s))
  have hpZCL : IsDist pZCL := isDist_pushMapDist hμ _
  have hL_ent : entropy (unifDist : LSubSet ctx.m sL → ℝ) = Real.log (Nat.choose ctx.m sL : ℝ) := by
    unfold entropy unifDist; simp only [Real.negMulLog, one_div, Real.log_inv]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_lSubset]
    have hpos : (Nat.choose ctx.m sL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsL_le_m).ne'
    field_simp [hpos]
  have hZCL_pt : ∀ zc : Finset (Fin ctx.m) × Fin (ctx.m + 1), pairMargA pZCL zc ≠ 0 →
      entropy (condPairB pZCL zc) - entropy (unifDist : LSubSet ctx.m sL → ℝ) ≤
        (zc.1.card : ℝ) * Real.log 2 -
          ((zc.1.card - zc.2.val : Nat) : ℝ) * Real.log ((ctx.m : ℝ) / (sL : ℝ)) := by
    intro ⟨z, c⟩ hne
    have hex_s : ∃ s₀ : MatchSimSeed ctx ctx.R, fZ s₀ = z ∧ fC s₀ = c := by
      by_contra hnone; apply hne; unfold pairMargA pZCL pushMapDist
      exact Finset.sum_eq_zero fun L _ => Finset.sum_eq_zero fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hs
        exact absurd ⟨s, hs.1.1, hs.1.2⟩ hnone
    obtain ⟨s₀, hs0Z, hs0C⟩ := hex_s
    have hcz_s0 : (z \ s₀.1.1).card = c.val := by rw [← hs0Z, ← hs0C]
    have hsupp : ∀ L : LSubSet ctx.m sL, (z \ L.1).card ≠ c.val → condPairB pZCL (z, c) L = 0 := fun L hL => by
      unfold condPairB; simp only [hne, ↓reduceIte]; rw [div_eq_zero_iff]; left
      dsimp only [pZCL]; rw [pushMapDist_eq_sum _ _ _ (fun _ => Iff.rfl)]
      refine Finset.sum_eq_zero fun s hs => ?_
      exfalso; apply hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hs
      rcases hs with ⟨⟨rfl, hc⟩, rfl⟩
      have hcf : (fZ s \ (fL s).1).card = (fC s).val := rfl
      rw [hcf, hc]
    rw [hL_ent]
    exact zcl_pt_bound ctx.m sL ctx.hm (Nat.mul_pos ctx.hm_rep1 ctx.hR1) hsL_le_m
      (condPairB pZCL (z, c)) (isDist_condPairB hpZCL (z, c)) z c s₀.1 hcz_s0 hsupp
  have hm_z : (∑ zc : Finset (Fin ctx.m) × Fin (ctx.m + 1), pairMargA pZCL zc * (zc.1.card : ℝ)) ≤ 41 := by
    have heq1 := sum_pairMargA_pushMapDist μ (fun s => (fZ s, fC s)) fL (fun zc => (zc.1.card : ℝ))
    have h41 := ctx.exp_Z_le_41 hM1448 hk80 hk81 hL_ub hM_log hiso1 hiso2
    rw [expect_unifProbDist_eq] at h41
    exact le_trans (le_of_eq heq1) h41
  have hm_a : ((sL : ℝ) / (ctx.m : ℝ)) * (1 - (5 : ℝ) ^ (-(ctx.M : ℝ))) * (ctx.M : ℝ) ≤
      ∑ zc : Finset (Fin ctx.m) × Fin (ctx.m + 1),
        pairMargA pZCL zc * (if pairMargA pZCL zc = 0 then 0 else ((zc.1.card - zc.2.val : Nat) : ℝ)) := by
    have heq_a : (∑ zc : Finset (Fin ctx.m) × Fin (ctx.m + 1),
          pairMargA pZCL zc * (if pairMargA pZCL zc = 0 then 0 else ((zc.1.card - zc.2.val : Nat) : ℝ))) =
        ∑ s : MatchSimSeed ctx ctx.R, μ s * ((ctx.matchFin s.2.1 (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1).card : ℝ) := by
      have heq1 := sum_pairMargA_pushMapDist_nz μ (fun s => (fZ s, fC s)) fL
        (fun zc => ((zc.1.card - zc.2.val : Nat) : ℝ))
      refine heq1.trans (Finset.sum_congr rfl fun s _ => ?_)
      have hcs : (fZ s).card - (fC s).val = (fZ s ∩ s.1.1).card := by
        have := Finset.card_sdiff_add_card_inter (fZ s) s.1.1; dsimp only [fC, mkC, fL]; omega
      rw [hcs, matchSimY_matchFin_inter ctx s]
    have hexp_ge : (1 - (5 : ℝ) ^ (-(ctx.M : ℝ))) * (ctx.M : ℝ) ≤
        expect (unifProbDist (GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))))
          fun xr => ((ctx.matchFin xr.1 (ctx.sampleNx xr.1 xr.2)).card : ℝ) := by
      let S_ne := Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) => (ctx.nx x).Nonempty
      have hne_pt : ∀ x ∈ S_ne, ∀ rN : Fin (Nat.factorial (ctx.k ^ ctx.m)),
          (ctx.M : ℝ) ≤ ((ctx.matchFin x (ctx.sampleNx x rN)).card : ℝ) := fun x hx rN => by
        have hne := (Finset.mem_filter.mp hx).2
        have hm := ((ctx.mem_nx_iff x _).mp ((ctx.sampleNx_mem x rN).2 hne)).2
        exact_mod_cast (ctx.matchCountOn_orderEmb x (ctx.sampleNx x rN) ▸ hm)
      have hprob_ge : 1 - (5 : ℝ) ^ (-(ctx.M : ℝ)) ≤
          ∑ x ∈ S_ne, (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ)⁻¹ := by
        have htot := probEvent_bool_add (unifProbDist (GridVec ctx.t (5 * ctx.m)))
          (fun x => decide ((ctx.nx x).card = 0))
        have hprob_ne : probEvent (unifProbDist (GridVec ctx.t (5 * ctx.m)))
            (fun x => decide ((ctx.nx x).card = 0) = false) =
            ∑ x ∈ S_ne, (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ)⁻¹ := by
          rw [probEvent_eq_expect_ite]; unfold expect unifProbDist; dsimp only
          rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_one, show (Finset.univ.filter fun x : GridVec ctx.t (5 * ctx.m) =>
              decide ((ctx.nx x).card = 0) = false) = S_ne from by
              ext x; simp [S_ne, Finset.nonempty_iff_ne_empty],
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hprob_e : probEvent (unifProbDist (GridVec ctx.t (5 * ctx.m)))
            (fun x => decide ((ctx.nx x).card = 0) = true) ≤ (5 : ℝ) ^ (-(ctx.M : ℝ)) := by
          simpa [decide_eq_true_eq] using hiso1
        linarith
      unfold expect unifProbDist; dsimp only
      rw [← Finset.mul_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv]
      calc (1 - (5 : ℝ) ^ (-(ctx.M : ℝ))) * (ctx.M : ℝ)
          ≤ (∑ x ∈ S_ne, (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ)⁻¹) * (ctx.M : ℝ) :=
            mul_le_mul_of_nonneg_right hprob_ge (Nat.cast_nonneg _)
        _ = (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ)⁻¹ *
              (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ)⁻¹ *
              ∑ _x ∈ S_ne, ∑ _rN : Fin (Nat.factorial (ctx.k ^ ctx.m)), (ctx.M : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hf_ne : (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            field_simp [hf_ne]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x hx =>
              Finset.sum_le_sum fun rN _ => hne_pt x hx rN).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
    have hinter := ctx.exp_Z_inter_eq
    rw [expect_unifProbDist_eq] at hinter
    have h_mu_eq : (∑ s : MatchSimSeed ctx ctx.R,
          μ s * ((ctx.matchFin s.2.1 (ctx.sampleNx s.2.1 s.2.2.1) ∩ s.1.1).card : ℝ)) =
        ∑ x : MatchSimSeed ctx ctx.R,
          (unifDist : MatchSimSeed ctx ctx.R → ℝ) x *
            ((ctx.matchFin x.2.1 (ctx.sampleNx x.2.1 x.2.2.1) ∩ x.1.1).card : ℝ) := rfl
    rw [heq_a, h_mu_eq, hinter, mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  have hsum_pt : condEntropyPair pZCL - entropy (unifDist : LSubSet ctx.m sL → ℝ) ≤
      ∑ zc : Finset (Fin ctx.m) × Fin (ctx.m + 1), pairMargA pZCL zc *
        ((zc.1.card : ℝ) * Real.log 2 -
          (if pairMargA pZCL zc = 0 then 0 else ((zc.1.card - zc.2.val : Nat) : ℝ)) *
            Real.log ((ctx.m : ℝ) / (sL : ℝ))) := by
    calc condEntropyPair pZCL - entropy (unifDist : LSubSet ctx.m sL → ℝ)
        = ∑ zc, pairMargA pZCL zc * (entropy (condPairB pZCL zc) - entropy (unifDist : LSubSet ctx.m sL → ℝ)) := by
          unfold condEntropyPair; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            (isDist_pairMargA hpZCL).sum_eq_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun zc _ => by
          by_cases hz : pairMargA pZCL zc = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (hZCL_pt zc hz) ((isDist_pairMargA hpZCL).nonneg zc)
  have hm_log_sL : 0 ≤ Real.log ((ctx.m : ℝ) / (sL : ℝ)) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast Nat.mul_pos ctx.hm_rep1 ctx.hR1)).mpr
      (by exact_mod_cast hsL_le_m))
  have h_split_s : (∑ zc : Finset (Fin ctx.m) × Fin (ctx.m + 1), pairMargA pZCL zc *
        ((zc.1.card : ℝ) * Real.log 2 -
          (if pairMargA pZCL zc = 0 then 0 else ((zc.1.card - zc.2.val : Nat) : ℝ)) *
            Real.log ((ctx.m : ℝ) / (sL : ℝ)))) =
      (∑ zc, pairMargA pZCL zc * (zc.1.card : ℝ)) * Real.log 2 -
      (∑ zc, pairMargA pZCL zc *
        (if pairMargA pZCL zc = 0 then 0 else ((zc.1.card - zc.2.val : Nat) : ℝ))) *
        Real.log ((ctx.m : ℝ) / (sL : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [h_split_s] at hsum_pt
  have h1 : (∑ zc, pairMargA pZCL zc * (zc.1.card : ℝ)) * Real.log 2 ≤ 41 * Real.log 2 :=
    mul_le_mul_of_nonneg_right hm_z (Real.log_nonneg (by norm_num))
  have h2 : ((sL : ℝ) / (ctx.m : ℝ)) * (1 - (5 : ℝ) ^ (-(ctx.M : ℝ))) * (ctx.M : ℝ) *
        Real.log ((ctx.m : ℝ) / (sL : ℝ)) ≤
      (∑ zc, pairMargA pZCL zc *
        (if pairMargA pZCL zc = 0 then 0 else ((zc.1.card - zc.2.val : Nat) : ℝ))) *
        Real.log ((ctx.m : ℝ) / (sL : ℝ)) :=
    mul_le_mul_of_nonneg_right hm_a hm_log_sL
  linarith

/-- **`ST13` Lemma 8 (`lem:y-uniform`, Conditional Entropy of `Y` Given `X'`):**
(i) When `Match(u, v) = 0`, `H(Y | X') = (5 * ctx.m) * Real.log ctx.t`.
(ii) Under `1448 ≤ M`, `80 M ≤ k ≤ 81 M`, `99 m ≤ 10 (m_rep R M) ≤ 100 m`, `M ≥ 100 log(5m)`,
and Theorem 3(i)–(ii), `H(Y | X') ≥ (5 * ctx.m) * Real.log ctx.t - 150`. -/
theorem st13_lemma8_y_uniform {ctx : EmbedCtx} (u v : GridVec ctx.t' ctx.n') :
    let rawLaw := pushMapDist (unifDist : EmbedRawSeed ctx → ℝ) fun s =>
      (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1)
    (matchCountOn Finset.univ u v = 0 →
      condEntropyPair rawLaw = ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.t : ℝ)) ∧
    (matchCountOn Finset.univ u v = ctx.R → 1448 ≤ ctx.M → 80 * ctx.M ≤ ctx.k →
      ctx.k ≤ 81 * ctx.M → 99 * ctx.m ≤ 10 * (ctx.m_rep * ctx.R * ctx.M) →
      ctx.m_rep * ctx.R * ctx.M ≤ 10 * ctx.m →
      100 * Real.log (5 * (ctx.m : ℝ)) ≤ (ctx.M : ℝ) →
      probEvent (unifProbDist (GridVec ctx.t (5 * ctx.m))) (fun x => (ctx.nx x).card = 0) ≤
        (5 : ℝ) ^ (-(ctx.M : ℝ)) →
      ((ctx.m : ℝ) - (ctx.M : ℝ)) * Real.logb 2 (ctx.k : ℝ) -
          ((5 * ctx.m : Nat) : ℝ) * Real.logb 2 (ctx.k : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) ≤
        expect (unifProbDist (GridVec ctx.t (5 * ctx.m))) (fun x => logZero (ctx.nx x).card) →
      ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.t : ℝ) - 150 ≤ condEntropyPair rawLaw) := by
  intro rawLaw
  refine ⟨st13_lemma8_disjoint_case ctx u v, ?_⟩
  intro hR hM1448 hk80 hk81 _hL_lb hL_ub hM_log hiso1 hiso2
  let sL := ctx.m_rep * ctx.R
  have hdecomp := st13_lemma8_decomp ctx u v hR
  have hHY_X'L := st13_lemma8_partA ctx hiso2
  have hZCL_sum := st13_lemma8_partB ctx hM1448 hk80 hk81 hL_ub hM_log hiso1 hiso2
  have hsL_posR : (0 : ℝ) < (sL : ℝ) := by exact_mod_cast Nat.mul_pos ctx.hm_rep1 ctx.hR1
  have hm_posR : (0 : ℝ) < (ctx.m : ℝ) := by exact_mod_cast ctx.hm
  have hk_posR : (0 : ℝ) < (ctx.k : ℝ) := by exact_mod_cast ctx.hk1
  let lam : ℝ := ((sL * ctx.M : Nat) : ℝ) / (ctx.m : ℝ)
  have hlam_nn : 0 ≤ lam := by positivity
  have hlam_le10 : lam ≤ 10 := by
    dsimp only [lam]; rw [div_le_iff₀ hm_posR]; push_cast; exact_mod_cast hL_ub
  have hlam_diff : -lam * Real.log (ctx.k : ℝ) + lam * Real.log ((ctx.m : ℝ) / (sL : ℝ)) ≥ -70 := by
    have hratio : (1 : ℝ) / 810 ≤ ((ctx.m : ℝ) / (sL : ℝ)) / (ctx.k : ℝ) := by
      have hk_le : (ctx.k : ℝ) ≤ 81 * (ctx.M : ℝ) := by exact_mod_cast hk81
      have hsL_M : (sL : ℝ) * (ctx.M : ℝ) ≤ 10 * (ctx.m : ℝ) := by exact_mod_cast hL_ub
      rw [div_div]
      have hsLk : (sL : ℝ) * (ctx.k : ℝ) ≤ 810 * (ctx.m : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hk_le hsL_posR.le]
      rw [div_le_div_iff₀ (by norm_num) (mul_pos hsL_posR hk_posR)]; linarith
    have hlog810 : Real.log 810 < 7 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      calc (810 : ℝ) < (2.71 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog_ge : -7 ≤ Real.log (((ctx.m : ℝ) / (sL : ℝ)) / (ctx.k : ℝ)) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 810) hratio
      rw [one_div, Real.log_inv] at this; linarith
    have hcomb : -lam * Real.log (ctx.k : ℝ) + lam * Real.log ((ctx.m : ℝ) / (sL : ℝ)) =
        lam * Real.log (((ctx.m : ℝ) / (sL : ℝ)) / (ctx.k : ℝ)) := by
      rw [Real.log_div (div_pos hm_posR hsL_posR).ne' hk_posR.ne']; ring
    rw [hcomb]; nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hm_5pow : (ctx.m : ℝ) * 15625 ≤ (5 : ℝ) ^ ctx.M := by
    have hlog_pow : Real.log ((5 * (ctx.m : ℝ)) ^ 100) ≤ (ctx.M : ℝ) := by rw [Real.log_pow]; push_cast; exact hM_log
    have hexp_5 : Real.exp (ctx.M : ℝ) ≤ (5 : ℝ) ^ ctx.M := by
      rw [show (ctx.M : ℝ) = (ctx.M : Nat) * (1 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) ctx.M
    have h1m : (1 : ℝ) ≤ (ctx.m : ℝ) := by exact_mod_cast ctx.hm
    have h5 : (5 : ℝ) ≤ 5 * (ctx.m : ℝ) := by linarith
    have h15625 : (ctx.m : ℝ) * 15625 ≤ (5 * (ctx.m : ℝ)) ^ 100 :=
      calc (ctx.m : ℝ) * 15625 = (ctx.m : ℝ) * (5 : ℝ) ^ 6 := by norm_num
        _ ≤ (5 * (ctx.m : ℝ)) * (5 * (ctx.m : ℝ)) ^ 6 :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) h5 6) (by positivity) (by positivity)
        _ = (5 * (ctx.m : ℝ)) ^ 7 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    exact h15625.trans (((Real.log_le_iff_le_exp (by positivity)).mp hlog_pow).trans hexp_5)
  have h_tiny1 : 5 * (sL : ℝ) / (5 : ℝ) ^ (ctx.M : ℝ) * Real.log (ctx.k : ℝ) ≤ 1 := by
    have hlogk_le : Real.log (ctx.k : ℝ) ≤ (ctx.k : ℝ) := Real.log_le_self hk_posR.le
    have hk_le_81M : (ctx.k : ℝ) ≤ 81 * (ctx.M : ℝ) := by exact_mod_cast hk81
    have hsL_le_10m : (sL : ℝ) * (ctx.M : ℝ) ≤ 10 * (ctx.m : ℝ) := by exact_mod_cast hL_ub
    have h5_rpow : (5 : ℝ) ^ (ctx.M : ℝ) = (5 : ℝ) ^ ctx.M := Real.rpow_natCast 5 ctx.M
    have hnum : 5 * (sL : ℝ) * Real.log (ctx.k : ℝ) ≤ 4050 * (ctx.m : ℝ) := by
      calc 5 * (sL : ℝ) * Real.log (ctx.k : ℝ) ≤ 5 * (sL : ℝ) * (81 * (ctx.M : ℝ)) :=
            mul_le_mul_of_nonneg_left (hlogk_le.trans hk_le_81M) (by positivity)
        _ = 405 * ((sL : ℝ) * (ctx.M : ℝ)) := by ring
        _ ≤ 405 * (10 * (ctx.m : ℝ)) := mul_le_mul_of_nonneg_left hsL_le_10m (by norm_num)
        _ = _ := by ring
    rw [div_mul_eq_mul_div, div_le_one (by positivity), h5_rpow]; linarith [hm_5pow]
  have h_tiny2 : ((sL : ℝ) / (ctx.m : ℝ)) * (5 : ℝ) ^ (-(ctx.M : ℝ)) * (ctx.M : ℝ) *
      Real.log ((ctx.m : ℝ) / (sL : ℝ)) ≤ 1 := by
    have hlogm_le : Real.log ((ctx.m : ℝ) / (sL : ℝ)) ≤ (ctx.m : ℝ) :=
      (Real.log_le_self (div_pos hm_posR hsL_posR).le).trans
        (div_le_self hm_posR.le (by exact_mod_cast (Nat.mul_pos ctx.hm_rep1 ctx.hR1 : 1 ≤ sL)))
    have h5neg : (5 : ℝ) ^ (-(ctx.M : ℝ)) = ((5 : ℝ) ^ ctx.M)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [h5neg]
    have hlam5 : lam * ((5 : ℝ) ^ ctx.M)⁻¹ * (ctx.m : ℝ) ≤ 1 := by
      rw [show lam * ((5 : ℝ) ^ ctx.M)⁻¹ * (ctx.m : ℝ) = lam * (ctx.m : ℝ) / (5 : ℝ) ^ ctx.M by ring,
        div_le_one (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hlam_le10 hm_posR.le, hm_5pow]
    have hprod : ((sL : ℝ) / (ctx.m : ℝ)) * ((5 : ℝ) ^ ctx.M)⁻¹ * (ctx.M : ℝ) *
        Real.log ((ctx.m : ℝ) / (sL : ℝ)) ≤ lam * ((5 : ℝ) ^ ctx.M)⁻¹ * (ctx.m : ℝ) := by
      have heq : ((sL : ℝ) / (ctx.m : ℝ)) * ((5 : ℝ) ^ ctx.M)⁻¹ * (ctx.M : ℝ) *
          Real.log ((ctx.m : ℝ) / (sL : ℝ)) =
          (lam * ((5 : ℝ) ^ ctx.M)⁻¹) * Real.log ((ctx.m : ℝ) / (sL : ℝ)) := by
        dsimp only [lam]; push_cast; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hlogm_le (by positivity)
    linarith
  have h_split_t2 : ((sL : ℝ) / (ctx.m : ℝ)) * (1 - (5 : ℝ) ^ (-(ctx.M : ℝ))) * (ctx.M : ℝ) *
      Real.log ((ctx.m : ℝ) / (sL : ℝ)) =
      lam * Real.log ((ctx.m : ℝ) / (sL : ℝ)) -
      ((sL : ℝ) / (ctx.m : ℝ)) * (5 : ℝ) ^ (-(ctx.M : ℝ)) * (ctx.M : ℝ) * Real.log ((ctx.m : ℝ) / (sL : ℝ)) := by
    dsimp only [lam]; push_cast; ring
  have hlam_def : ((sL * ctx.M : Nat) : ℝ) / (ctx.m : ℝ) * Real.log (ctx.k : ℝ) = lam * Real.log (ctx.k : ℝ) := rfl
  linarith [hdecomp, hHY_X'L, hZCL_sum, h_split_t2, hlam_def, hlam_diff, hlog2_le1, h_tiny1, h_tiny2]

end LevelSetAndElimination

/-! ## Section 4: Terminal `0`-Round LB (`Lemma 10`) & Round Elimination (`Lemma 11`) -/

section RoundEliminationLemma

/-- **`ST13` Lemma 10 (`lem:terminal`, Terminal `0`-Round `EE_n` LB):**
Every `0`-round deterministic protocol for `EE_n` (`t = 4 * n`, `n ≥ 1`) errs on at least `0.22`
of uniform pairs in `[4 * n]^n × [4 * n]^n`. -/
theorem st13_lemma10_terminal {n : Nat} (hn : 1 ≤ n) {p : Player}
    (Q : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool p 0) :
    (22 : ℝ) / 100 ≤ eeUnifErrAny Q :=
  zeroRound_elem_err_ge_022 hn Q

/-- Fixed non-circular error target `ε₀ = 2^{-30000}` for `[ST13-E3]` round elimination. -/
noncomputable def st13Eps0 : ℝ :=
  1 / (2 : ℝ) ^ 30000

/-- Fixed match-count union-bound threshold `R₀ = 3000` for `[ST13-E3]`. -/
def st13R0 : Nat :=
  3000

/-- Fixed majority-amplification block size `k₀ = 375200` (`2 * (1/2 - 3/10)^2 * k₀ = 30016`). -/
def st13K0 : Nat :=
  375200

/-- Strictly positive error target `0 < st13Eps0`. -/
theorem st13Eps0_pos : 0 < st13Eps0 := by
  unfold st13Eps0; positivity

/-- Upper bound `3 * st13Eps0 < 1 / 100`. -/
theorem three_st13Eps0_lt_inv100 : 3 * st13Eps0 < (1 : ℝ) / 100 := by
  unfold st13Eps0
  have hpow : (1000 : ℝ) ≤ (2 : ℝ) ^ 30000 :=
    le_trans (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ 10)
      (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 10 ≤ 30000))
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1000) hpow
  have h3 : 3 * ((2 : ℝ) ^ 30000)⁻¹ ≤ 3 * (1000 : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv (by norm_num)
  rw [one_div]; exact h3.trans_lt (by norm_num)

private theorem klDivBin_10_gt_150 : (150 : ℝ) < klDivBin ((1 : ℝ) / 10) (3 * st13Eps0) := by
  unfold klDivBin
  have hne : ((1 : ℝ) / 10) ≠ 1 := by norm_num
  simp only [hne, ↓reduceIte]
  have hδ_pos : 0 < 3 * st13Eps0 := by linarith [st13Eps0_pos]
  set P30 : ℝ := (2 : ℝ) ^ 30000
  set P29 : ℝ := (2 : ℝ) ^ 29998
  have hP29_pos : 0 < P29 := by dsimp only [P29]; positivity
  have hsplit : P30 = 4 * P29 := by
    dsimp only [P30, P29]; rw [show (30000 : Nat) = 2 + 29998 by decide, pow_add]; norm_num
  have hδ_lt : 3 * st13Eps0 < 1 / P29 := by
    unfold st13Eps0; change 3 * (1 / P30) < 1 / P29; rw [hsplit]
    rw [mul_one_div, div_lt_div_iff₀ (mul_pos (by norm_num) hP29_pos) hP29_pos]
    calc 3 * P29 < 4 * P29 := mul_lt_mul_of_pos_right (by norm_num : (3 : ℝ) < 4) hP29_pos
      _ = 1 * (4 * P29) := by rw [one_mul]
  have hP29_gt1 : 1 < P29 := by
    have h2 : (2 : ℝ) ^ 1 ≤ P29 := by
      dsimp only [P29]; exact pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 29998)
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 1) h2
  have hδ_lt1 : 3 * st13Eps0 < 1 :=
    lt_trans hδ_lt (by rw [one_div, inv_lt_one_iff₀]; right; exact hP29_gt1)
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have h8 : Real.exp 2 < (2 : ℝ) ^ 3 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      rw [hsq]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hle := Real.log_lt_log (Real.exp_pos 2) h8
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hle; linarith only [hle]
  have hlog10 : Real.log 10 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc (10 : ℝ) ≤ (2.71 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : P29 / 10 < ((1 : ℝ) / 10) / (3 * st13Eps0) := by
    rw [lt_div_iff₀ hδ_pos]
    have hm : P29 * (3 * st13Eps0) < 1 := by
      have h' := (lt_div_iff₀ hP29_pos).mp hδ_lt
      rwa [mul_comm] at h'
    calc P29 / 10 * (3 * st13Eps0)
        = (1 / 10 : ℝ) * (P29 * (3 * st13Eps0)) := by
          rw [div_eq_mul_inv, mul_comm P29, mul_assoc, one_div]
      _ < (1 / 10 : ℝ) * 1 := mul_lt_mul_of_pos_left hm (by norm_num)
      _ = 1 / 10 := by norm_num
  have hlog_num : (29998 : ℝ) * (2 / 3) - 3 ≤ Real.log (((1 : ℝ) / 10) / (3 * st13Eps0)) := by
    have hle := Real.log_le_log (div_pos hP29_pos (by norm_num)) h1.le
    rw [Real.log_div hP29_pos.ne' (by norm_num)] at hle
    have hlog_p29 : Real.log P29 = (29998 : ℝ) * Real.log 2 := by
      dsimp only [P29]; rw [Real.log_pow, Nat.cast_ofNat]
    rw [hlog_p29] at hle
    nlinarith
  have hlog_neg : -(1 : ℝ) / 9 ≤ Real.log ((1 - (1 : ℝ) / 10) / (1 - 3 * st13Eps0)) := by
    have hge : (9 : ℝ) / 10 ≤ (1 - (1 : ℝ) / 10) / (1 - 3 * st13Eps0) := by
      rw [show 1 - (1 : ℝ) / 10 = (9 : ℝ) / 10 by norm_num]
      exact le_div_self (by norm_num) (by linarith) (by linarith)
    have hlog9 : -(1 : ℝ) / 9 ≤ Real.log ((9 : ℝ) / 10) := by
      have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
      rw [show (10 : ℝ) / 9 = ((9 : ℝ) / 10)⁻¹ by norm_num, Real.log_inv] at hl
      linarith
    exact hlog9.trans (Real.log_le_log (by norm_num) hge)
  have h1_mul := mul_le_mul_of_nonneg_left hlog_num (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have h2_mul := mul_le_mul_of_nonneg_left hlog_neg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 10)
  exact lt_of_lt_of_le (by norm_num : (150 : ℝ) <
      (1 / 10) * ((29998 : ℝ) * (2 / 3) - 3) + (1 - 1 / 10) * (-(1 : ℝ) / 9))
    (add_le_add h1_mul h2_mul)

private theorem st13_match_tail_le {n' : Nat} (hn' : st13R0 ≤ n') :
    (Nat.choose n' st13R0 : ℝ) / ((4 * n' : Nat) : ℝ) ^ st13R0 ≤ st13Eps0 / 2 := by
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < st13R0) hn'
  have hch := choose_le_three_div_pow (m := n') (R := st13R0) (by decide)
  have hdiv : ((Nat.choose n' st13R0 : ℝ) / ((4 * n' : Nat) : ℝ) ^ st13R0) ≤
      (1 / (4000 : ℝ)) ^ st13R0 := by
    have hle := div_le_div_of_nonneg_right hch
      (pow_nonneg (Nat.cast_nonneg (4 * n')) st13R0)
    refine hle.trans_eq ?_
    rw [← div_pow]; congr 1
    simp only [st13R0]; push_cast; field_simp [hn'_pos.ne']; ring
  have hpow : (1 / (4000 : ℝ)) ^ st13R0 ≤ st13Eps0 / 2 := by
    have h2 : (2 : ℝ) ^ 11 ≤ (4000 : ℝ) := by norm_num
    have hinv : 1 / (4000 : ℝ) ≤ 1 / (2 : ℝ) ^ 11 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    set P30 : ℝ := (2 : ℝ) ^ 30000
    set P31 : ℝ := (2 : ℝ) ^ 30001
    set P33 : ℝ := (2 : ℝ) ^ 33000
    have hpow_le : P31 ≤ P33 := by
      dsimp only [P31, P33]; exact pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 30001 ≤ 33000)
    have hP31_pos : 0 < P31 := by dsimp only [P31]; positivity
    have hinv_le : 1 / P33 ≤ 1 / P31 :=
      div_le_div_of_nonneg_left (by norm_num) hP31_pos hpow_le
    have h30001 : 1 / P31 = st13Eps0 / 2 := by
      unfold st13Eps0
      have h31 : P31 = P30 * 2 := by
        dsimp only [P31, P30]; rw [show (30001 : Nat) = 30000 + 1 by decide, pow_add, pow_one]
      change 1 / P31 = (1 / P30) / 2
      rw [h31, ← div_div]
    calc (1 / (4000 : ℝ)) ^ st13R0 ≤ (1 / (2 : ℝ) ^ 11) ^ st13R0 :=
          pow_le_pow_left₀ (by positivity) hinv _
      _ = 1 / P33 := by
          dsimp only [P33, st13R0]; simp only [one_div, ← inv_pow, ← pow_mul]
      _ ≤ 1 / P31 := hinv_le
      _ = st13Eps0 / 2 := h30001
  exact hdiv.trans hpow

private theorem st13_hoeffding_k0 :
    ((st13R0 - 1 : Nat) : ℝ) * Real.exp (-2 * ((1 : ℝ) / 2 - 3 / 10) ^ 2 * (st13K0 : ℝ)) ≤
      st13Eps0 / 2 := by
  set P30 : ℝ := (2 : ℝ) ^ 30000
  set P31 : ℝ := (2 : ℝ) ^ 30001
  set P34 : ℝ := (2 : ℝ) ^ 30004
  set P36 : ℝ := (2 : ℝ) ^ 30016
  have hexp : Real.exp (-2 * ((1 : ℝ) / 2 - 3 / 10) ^ 2 * (st13K0 : ℝ)) ≤ 1 / P36 := by
    rw [show -2 * ((1 : ℝ) / 2 - 3 / 10) ^ 2 * (st13K0 : ℝ) = -((30016 : Nat) : ℝ) by
      unfold st13K0; norm_num]
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by dsimp only [P36]; positivity) ?_
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc P36 ≤ (Real.exp 1) ^ 30016 := pow_le_pow_left₀ (by norm_num) h2e 30016
      _ = Real.exp (((30016 : Nat) : ℝ) * 1) := (Real.exp_nat_mul 1 30016).symm
      _ = Real.exp ((30016 : Nat) : ℝ) := by simp
  have hmul : ((st13R0 - 1 : Nat) : ℝ) * (1 / P36) ≤ st13Eps0 / 2 := by
    have hr : ((st13R0 - 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ 12 := by simp [st13R0]; norm_num
    have hcancel : (2 : ℝ) ^ 12 * (1 / P36) = 1 / P34 := by
      have h36 : P36 = (2 : ℝ) ^ 12 * P34 := by
        dsimp only [P36, P34]; rw [show (30016 : Nat) = 12 + 30004 by decide, pow_add]
      have h34_pos : P34 ≠ 0 := by dsimp only [P34]; positivity
      rw [h36]; field_simp [h34_pos]
    have hpow_le : P31 ≤ P34 := by
      dsimp only [P31, P34]; exact pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 30001 ≤ 30004)
    have hP31_pos : 0 < P31 := by dsimp only [P31]; positivity
    have hinv_le : 1 / P34 ≤ 1 / P31 :=
      div_le_div_of_nonneg_left (by norm_num) hP31_pos hpow_le
    have h30001 : 1 / P31 = st13Eps0 / 2 := by
      unfold st13Eps0
      have h31 : P31 = P30 * 2 := by
        dsimp only [P31, P30]; rw [show (30001 : Nat) = 30000 + 1 by decide, pow_add, pow_one]
      change 1 / P31 = (1 / P30) / 2
      rw [h31, ← div_div]
    calc ((st13R0 - 1 : Nat) : ℝ) * (1 / P36)
        ≤ (2 : ℝ) ^ 12 * (1 / P36) := by
          exact mul_le_mul_of_nonneg_right hr (by dsimp only [P36]; positivity)
      _ = 1 / P34 := hcancel
      _ ≤ 1 / P31 := hinv_le
      _ = st13Eps0 / 2 := h30001
  exact (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)).trans hmul

private def vecJoin {t m5 rem n : Nat} (hnm : m5 + rem = n)
    (a : GridVec t m5) (b : GridVec t rem) : GridVec t n :=
  fun i => if h : i.val < m5 then a ⟨i.val, h⟩ else b ⟨i.val - m5, by omega⟩

private def vecHead {t m5 rem n : Nat} (hnm : m5 + rem = n) (x : GridVec t n) : GridVec t m5 :=
  fun i => x ⟨i.val, by omega⟩

private def vecTail {t m5 rem n : Nat} (hnm : m5 + rem = n) (x : GridVec t n) : GridVec t rem :=
  fun i => x ⟨m5 + i.val, by omega⟩

private theorem vecHead_join {t m5 rem n : Nat} (hnm : m5 + rem = n)
    (a : GridVec t m5) (b : GridVec t rem) :
    vecHead hnm (vecJoin hnm a b) = a := by
  funext i; unfold vecHead vecJoin; simp [i.isLt]

private theorem vecTail_join {t m5 rem n : Nat} (hnm : m5 + rem = n)
    (a : GridVec t m5) (b : GridVec t rem) :
    vecTail hnm (vecJoin hnm a b) = b := by
  funext i; unfold vecTail vecJoin
  have hnl : ¬ m5 + i.val < m5 := by omega
  simp only [hnl, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

private theorem vecJoin_head_tail {t m5 rem n : Nat} (hnm : m5 + rem = n) (x : GridVec t n) :
    vecJoin hnm (vecHead hnm x) (vecTail hnm x) = x := by
  funext i; unfold vecJoin vecHead vecTail
  by_cases h : i.val < m5
  · simp [h]
  · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp only; omega

private theorem eeFn_vecJoin_disj {t m5 rem n : Nat} (hnm : m5 + rem = n)
    (a y : GridVec t m5) (b y_rem : GridVec t rem) (hdisj : ∀ i : Fin rem, y_rem i ≠ b i) :
    eeFn t n (vecJoin hnm a b) (vecJoin hnm y y_rem) = eeFn t m5 a y := by
  unfold eeFn; simp only [decide_eq_decide]; constructor
  · rintro ⟨i, hi⟩; unfold vecJoin at hi
    by_cases hlt : i.val < m5
    · simp only [hlt, ↓reduceDIte] at hi; exact ⟨⟨i.val, hlt⟩, hi⟩
    · simp only [hlt, ↓reduceDIte] at hi
      exact absurd hi.symm (hdisj ⟨i.val - m5, by omega⟩)
  · rintro ⟨j, hj⟩
    refine ⟨⟨j.val, by omega⟩, ?_⟩
    unfold vecJoin; simp [j.isLt, hj]

private theorem klDiv_pair_unif_eq_sub_condEntropy {A B : Type} [Fintype A] [Fintype B]
    [Nonempty B] (law : A × B → ℝ) (hlaw : IsDist law) :
    let Ω := { a : A // 0 < pairMargA law a } × B
    let ν : Ω → ℝ := fun ω => law (ω.1.1, ω.2)
    let μ : Ω → ℝ := fun ω => pairMargA law ω.1.1 * (unifDist : B → ℝ) ω.2
    IsDist ν ∧ IsDist μ ∧ (∀ ω : Ω, 0 < μ ω) ∧
      klDiv ν μ = Real.log (Fintype.card B : ℝ) - condEntropyPair law := by
  classical
  intro Ω ν μ
  have hmarg : IsDist (pairMargA law) := isDist_pairMargA hlaw
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_pos : ∀ (f : A → ℝ), (∀ a, pairMargA law a = 0 → f a = 0) →
      (∑ a : { a : A // 0 < pairMargA law a }, f a.1) = ∑ a : A, f a := fun f hf => by
    have hfilt : (Finset.univ.filter fun a : A => 0 < pairMargA law a).sum f = ∑ a : A, f a := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => 0 < pairMargA law a)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : A => ¬ 0 < pairMargA law a), f a = 0 :=
        Finset.sum_eq_zero fun a ha => hf a (le_antisymm
          (not_lt.mp (Finset.mem_filter.mp ha).2) (hmarg.nonneg a))
      rw [h0, add_zero]
    rw [← hfilt]
    exact Finset.sum_bij (fun x _ => x.1)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hν : IsDist ν := by
    refine ⟨fun ω => hlaw.nonneg _, ?_⟩
    dsimp only [ν]; rw [Fintype.sum_prod_type]
    have h1 : ∑ a : { a : A // 0 < pairMargA law a }, ∑ b : B, law (a.1, b) =
        ∑ a : { a : A // 0 < pairMargA law a }, pairMargA law a.1 := rfl
    rw [h1, hsum_pos (pairMargA law) (fun _ h => h), hmarg.sum_eq_one]
  have hμ : IsDist μ := by
    refine ⟨fun ω => mul_nonneg (hmarg.nonneg _) (isDist_unifDist.nonneg _), ?_⟩
    dsimp only [μ]; rw [Fintype.sum_prod_type]
    have h1 : ∀ a : { a : A // 0 < pairMargA law a },
        (∑ b : B, pairMargA law a.1 * (unifDist : B → ℝ) b) = pairMargA law a.1 := fun a => by
      rw [← Finset.mul_sum, (isDist_unifDist (α := B)).sum_eq_one, mul_one]
    have h1' : (∑ a : { a : A // 0 < pairMargA law a },
          ∑ b : B, pairMargA law a.1 * (unifDist : B → ℝ) b) =
        ∑ a : { a : A // 0 < pairMargA law a }, pairMargA law a.1 :=
      Finset.sum_congr rfl fun a _ => h1 a
    rw [h1', hsum_pos (pairMargA law) (fun _ h => h), hmarg.sum_eq_one]
  have hμ_pos : ∀ ω : Ω, 0 < μ ω := fun ω =>
    mul_pos ω.1.2 (by dsimp only [unifDist]; positivity)
  have hkl : klDiv ν μ = Real.log (Fintype.card B : ℝ) - condEntropyPair law := by
    unfold klDiv; dsimp only [ν, μ]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ a : { a : A // 0 < pairMargA law a },
        (∑ b : B, law (a.1, b) *
          Real.log (law (a.1, b) / (pairMargA law a.1 * (unifDist : B → ℝ) b))) =
        pairMargA law a.1 * (Real.log (Fintype.card B : ℝ) - entropy (condPairB law a.1)) :=
      fun a => by
      have ha_ne : pairMargA law a.1 ≠ 0 := a.2.ne'
      have hcb_eq : ∀ b : B, law (a.1, b) = pairMargA law a.1 * condPairB law a.1 b := fun b => by
        unfold condPairB; simp only [ha_ne, ↓reduceIte]; field_simp [ha_ne]
      have hpt : ∀ b : B, law (a.1, b) *
            Real.log (law (a.1, b) / (pairMargA law a.1 * (unifDist : B → ℝ) b)) =
          pairMargA law a.1 * (-Real.negMulLog (condPairB law a.1 b) +
            condPairB law a.1 b * Real.log (Fintype.card B : ℝ)) := fun b => by
        have hc_nn := (isDist_condPairB hlaw a.1).nonneg b
        rcases hc_nn.eq_or_lt with h0 | hpos
        · rw [hcb_eq b, ← h0]; simp
        · rw [hcb_eq b, mul_div_mul_left _ _ ha_ne]
          have hu_eq : (unifDist : B → ℝ) b = (Fintype.card B : ℝ)⁻¹ := by unfold unifDist; simp
          rw [hu_eq, div_inv_eq_mul, Real.log_mul hpos.ne' hB_pos.ne', Real.negMulLog]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, (isDist_condPairB hlaw a.1).sum_eq_one, one_mul]
      unfold entropy; ring
    have hsum_eq : (∑ a : { a : A // 0 < pairMargA law a }, ∑ b : B, law (a.1, b) *
          Real.log (law (a.1, b) / (pairMargA law a.1 * (unifDist : B → ℝ) b))) =
        ∑ a : { a : A // 0 < pairMargA law a }, pairMargA law a.1 *
          (Real.log (Fintype.card B : ℝ) - entropy (condPairB law a.1)) :=
      Finset.sum_congr rfl fun a _ => hterm a
    rw [hsum_eq, hsum_pos (fun a => pairMargA law a *
        (Real.log (Fintype.card B : ℝ) - entropy (condPairB law a)))
      (fun a ha => by simp [ha])]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmarg.sum_eq_one, one_mul]
    rfl
  exact ⟨hν, hμ, hμ_pos, hkl⟩

private theorem klDiv_prod_unif_snd {Ω R : Type} [Fintype Ω] [Fintype R] [Nonempty R]
    (ν μ : Ω → ℝ) :
    klDiv (fun p : Ω × R => ν p.1 * (unifDist : R → ℝ) p.2)
        (fun p : Ω × R => μ p.1 * (unifDist : R → ℝ) p.2) =
      klDiv ν μ := by
  unfold klDiv
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hu_ne : ∀ r : R, (unifDist : R → ℝ) r ≠ 0 := fun r => by unfold unifDist; positivity
  have hpt : ∀ r : R,
      (ν ω * (unifDist : R → ℝ) r) *
        Real.log ((ν ω * (unifDist : R → ℝ) r) / (μ ω * (unifDist : R → ℝ) r)) =
      (unifDist : R → ℝ) r * (ν ω * Real.log (ν ω / μ ω)) := fun r => by
    rw [mul_div_mul_right _ _ (hu_ne r)]; ring
  simp_rw [hpt, ← Finset.sum_mul, (isDist_unifDist (α := R)).sum_eq_one, one_mul]

private theorem probEvent_pi_marginal {M : Nat} {A : Fin M → Type} [∀ R, Fintype (A R)]
    [∀ R, Nonempty (A R)] (R₀ : Fin M) (E : A R₀ → Prop) [DecidablePred E] :
    probEvent (unifProbDist ((R : Fin M) → A R)) (fun ω => E (ω R₀)) =
      probEvent (unifProbDist (A R₀)) E := by
  classical
  let Rest := (R : { R : Fin M // R ≠ R₀ }) → A R.1
  let e : ((R : Fin M) → A R) ≃ A R₀ × Rest :=
    { toFun := fun ω => (ω R₀, fun R => ω R.1)
      invFun := fun p R => if h : R = R₀ then h ▸ p.1 else p.2 ⟨R, h⟩
      left_inv := fun ω => funext fun R => by
        by_cases h : R = R₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun ⟨R, hR⟩ => by simp [hR]) }
  have hcard_tot : Fintype.card ((R : Fin M) → A R) = Fintype.card (A R₀) * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcard_flt : (Finset.univ.filter fun ω : (R : Fin M) → A R => E (ω R₀)).card =
      (Finset.univ.filter E).card * Fintype.card Rest := by
    rw [← Finset.card_univ (α := Rest), ← Finset.card_product]
    refine Finset.card_bij (fun ω _ => e ω) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hω ⊢
      exact ⟨hω, trivial⟩
    · intro ⟨a, r⟩ hp
      have ha : E a := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      refine ⟨e.symm (a, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply _⟩
      simpa [e] using ha
  rw [probEvent_eq_expect_ite, probEvent_eq_expect_ite]
  unfold expect unifProbDist; dsimp only
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show (Finset.univ.filter fun x : (R : Fin M) → A R => E (x R₀)) =
      Finset.univ.filter fun ω : (R : Fin M) → A R => E (ω R₀) from rfl, hcard_flt, hcard_tot]
  have h1 : (Fintype.card Rest : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (Fintype.card (A R₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast; field_simp [h1, h2]

private theorem match_count_ge_tail_prob (t' n' R₀ : Nat) [NeZero t'] (_hR1 : 1 ≤ R₀) :
    ((Finset.univ.filter fun uv : GridVec t' n' × GridVec t' n' =>
        R₀ ≤ matchCountOn Finset.univ uv.1 uv.2).card : ℝ) /
        ((t' : ℝ) ^ n' * (t' : ℝ) ^ n') ≤
      (Nat.choose n' R₀ : ℝ) / (t' : ℝ) ^ R₀ := by
  have ht'_pos : 0 < t' := NeZero.pos t'
  have hrow : ∀ u : GridVec t' n',
      ((Finset.univ.filter fun v : GridVec t' n' => R₀ ≤ matchCountOn Finset.univ u v).card : ℝ) ≤
        (Nat.choose n' R₀ : ℝ) * (t' : ℝ) ^ (n' - R₀) := fun u => by
    by_cases hRm : R₀ ≤ n'
    · let cover := ((Finset.univ : Finset (Fin n')).powersetCard R₀).biUnion fun J =>
          Finset.univ.filter fun v : GridVec t' n' => ∀ i ∈ J, v i = u i
      have hsub : (Finset.univ.filter fun v : GridVec t' n' =>
          R₀ ≤ matchCountOn Finset.univ u v) ⊆ cover := by
        intro v hv
        obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hv).2
        exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ((Finset.mem_filter.mp (hJsub hi)).2).symm⟩⟩
      have hcov : cover.card ≤ Nat.choose n' R₀ * t' ^ (n' - R₀) :=
        calc cover.card ≤ ∑ J ∈ (Finset.univ : Finset (Fin n')).powersetCard R₀,
              (Finset.univ.filter fun v : GridVec t' n' => ∀ i ∈ J, v i = u i).card :=
                Finset.card_biUnion_le
          _ = ∑ _J ∈ (Finset.univ : Finset (Fin n')).powersetCard R₀, t' ^ (n' - R₀) :=
              Finset.sum_congr rfl fun J hJ => by
                rw [card_grid_eqOn, (Finset.mem_powersetCard.mp hJ).2]
          _ = Nat.choose n' R₀ * t' ^ (n' - R₀) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
      exact_mod_cast (Finset.card_le_card hsub).trans hcov
    · have hemp : (Finset.univ.filter fun v : GridVec t' n' =>
          R₀ ≤ matchCountOn Finset.univ u v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v _ hle
        have : matchCountOn Finset.univ u v ≤ n' := le_trans (Finset.card_le_univ _) (by simp)
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hsum : ((Finset.univ.filter fun uv : GridVec t' n' × GridVec t' n' =>
        R₀ ≤ matchCountOn Finset.univ uv.1 uv.2).card : ℝ) ≤
      (t' : ℝ) ^ n' * ((Nat.choose n' R₀ : ℝ) * (t' : ℝ) ^ (n' - R₀)) := by
    have heq : ((Finset.univ.filter fun uv : GridVec t' n' × GridVec t' n' =>
          R₀ ≤ matchCountOn Finset.univ uv.1 uv.2).card : ℝ) =
        ∑ u : GridVec t' n', ((Finset.univ.filter fun v : GridVec t' n' =>
          R₀ ≤ matchCountOn Finset.univ u v).card : ℝ) := by
      exact_mod_cast (by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter])
    rw [heq]
    calc _ ≤ ∑ _u : GridVec t' n', (Nat.choose n' R₀ : ℝ) * (t' : ℝ) ^ (n' - R₀) :=
          Finset.sum_le_sum fun u _ => hrow u
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  by_cases hRm : R₀ ≤ n'
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ ((t' : ℝ) ^ n' * ((Nat.choose n' R₀ : ℝ) * (t' : ℝ) ^ (n' - R₀))) * (t' : ℝ) ^ R₀ :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = (Nat.choose n' R₀ : ℝ) * ((t' : ℝ) ^ n' * ((t' : ℝ) ^ (n' - R₀) * (t' : ℝ) ^ R₀)) := by
          ring
      _ = (Nat.choose n' R₀ : ℝ) * ((t' : ℝ) ^ n' * (t' : ℝ) ^ n') := by
          rw [← pow_add, Nat.sub_add_cancel hRm]
  · have hch0 : Nat.choose n' R₀ = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0, Nat.cast_zero, zero_div]
    have hemp : (Finset.univ.filter fun uv : GridVec t' n' × GridVec t' n' =>
        R₀ ≤ matchCountOn Finset.univ uv.1 uv.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro uv _ hle
      have : matchCountOn Finset.univ uv.1 uv.2 ≤ n' := le_trans (Finset.card_le_univ _) (by simp)
      omega
    rw [hemp, Finset.card_empty]; norm_num

private theorem st13_M_ge_100_log {n k M : Nat} (hn : 2 ^ 80 ≤ n)
    (hk_lb : (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤ (k : ℝ)) (hMk_lb : k ≤ 81 * M) :
    100 * Real.log (5 * ((n / 5 : Nat) : ℝ)) ≤ (M : ℝ) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_posR : (0 : ℝ) < ((n / 5 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n / 5)
  have h5m_le : 5 * (n / 5) ≤ n := Nat.mul_div_le n 5
  have hlog_n : Real.log (5 * ((n / 5 : Nat) : ℝ)) ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have h5m : 5 * ((n / 5 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5m_le
    have h1 : Real.log (5 * ((n / 5 : Nat) : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) h5m
    have hpow6 : (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : Nat) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_posR.le,
        show ((1 : ℝ) / 6) * (6 : Nat) = 1 by norm_num, Real.rpow_one]
    have h2 : Real.log (n : ℝ) = 6 * Real.log ((n : ℝ) ^ ((1 : ℝ) / 6)) := by
      conv_lhs => rw [hpow6, Real.log_pow, Nat.cast_ofNat]
    have h3 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 6)) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.log_le_self (by positivity)
    linarith
  have hn_12 : (82 : ℝ) * 600 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h240 : (2 : ℝ) ^ (40 : Nat) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h80 : (2 : ℝ) ^ (80 : Nat) ≤ (n : ℝ) := by exact_mod_cast hn
      have h40 : (2 : ℝ) ^ (40 : Nat) = ((2 : ℝ) ^ (80 : Nat)) ^ ((1 : ℝ) / 2) := by
        calc (2 : ℝ) ^ (40 : Nat) = (2 : ℝ) ^ ((40 : Nat) : ℝ) := (Real.rpow_natCast 2 40).symm
          _ = (2 : ℝ) ^ (((80 : Nat) : ℝ) * ((1 : ℝ) / 2)) := by norm_num
          _ = ((2 : ℝ) ^ (80 : Nat)) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      calc (2 : ℝ) ^ (40 : Nat) = ((2 : ℝ) ^ (80 : Nat)) ^ ((1 : ℝ) / 2) := h40
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h80 (by norm_num)
    linarith [show (82 : ℝ) * 600 ≤ (2 : ℝ) ^ 40 by norm_num]
  have hM_lbR : ((n : ℝ) ^ ((2 : ℝ) / 3) - 1) / 81 ≤ (M : ℝ) := by
    have : (k : ℝ) ≤ 81 * (M : ℝ) := by exact_mod_cast hMk_lb
    linarith
  have hprod23 : (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hn_posR]; congr 1; norm_num
  have hcomp : 100 * (6 * (n : ℝ) ^ ((1 : ℝ) / 6)) ≤ ((n : ℝ) ^ ((2 : ℝ) / 3) - 1) / 81 := by
    have h16_pos : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.one_le_rpow (by linarith [show (2 : ℝ) ^ 80 ≤ (n : ℝ) from by exact_mod_cast hn])
        (by norm_num)
    have hmul' : (n : ℝ) ^ ((1 : ℝ) / 6) * ((82 : ℝ) * 600) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h' := mul_le_mul_of_nonneg_left hn_12 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6))
      linarith [h', hprod23]
    linarith [hmul', h16_pos]
  linarith

private theorem st13_iso_param_bounds {n c k M n' : Nat} {q : ℝ} (hn : 2 ^ 80 ≤ n)
    (hc : (c : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 4) (hq_nn : 0 ≤ q)
    (hmu_lb : (2 : ℝ) ^ (-((max c (60 * (n / 5)) : Nat) : ℝ) - 1) ≤ q)
    (hmu_ub : q ≤ (2 : ℝ) ^ (-((max c (60 * (n / 5)) : Nat) : ℝ)))
    (hk_def : k = Nat.floor (((4 * n : Nat) / 2 : ℝ) * q ^ (5 / (4 * ((5 * (n / 5) : Nat) : ℝ)))))
    (hM_def : M = (5 * (n / 5) * k) / (20 * (4 * n))) (hn'_def : n' = M / 10) :
    1 ≤ k ∧ 2 ≤ k ∧ 1 ≤ M ∧ M ≤ n / 5 ∧ 1448 ≤ M ∧ 80 * M ≤ k ∧ k ≤ 81 * M ∧
      100 * Real.log (5 * ((n / 5 : Nat) : ℝ)) ≤ (M : ℝ) ∧ st13R0 ≤ n' ∧
      (∀ R : Nat, 1 ≤ R → R < st13R0 →
        let m_rep := (10 * (n / 5)) / (R * M)
        1 ≤ m_rep ∧ m_rep * n' ≤ n / 5 ∧
          99 * (n / 5) ≤ 10 * (m_rep * R * M) ∧ m_rep * R * M ≤ 10 * (n / 5)) ∧
      (n : ℝ) / 2 ^ 10 *
        (2 : ℝ) ^ (-(((max c (60 * (n / 5)) : Nat) : ℝ) / (4 * ((n / 5 : Nat) : ℝ)))) ≤ (n' : ℝ) := by
  let t := 4 * n; let m := n / 5; let c_eff := max c (60 * m)
  have hm_ge : 2 ^ 77 ≤ m := by dsimp only [m]; omega
  have hm1 : 1 ≤ m := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlog_ge80 : (80 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 80)
      (by exact_mod_cast hn : (2 : ℝ) ^ 80 ≤ (n : ℝ))
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
  have hc_eff_ub : (c_eff : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 4 := by
    have h60 : ((60 * m : Nat) : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 4 := by
      have hm5 : (60 * (m : ℝ)) ≤ 12 * (n : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : 60 * m ≤ 12 * n)
      have h12 : (12 : ℝ) ≤ Real.logb 2 (n : ℝ) / 4 := by linarith only [hlog_ge80]
      push_cast; nlinarith only [hm5, h12, hn_posR]
    dsimp only [c_eff]; rw [Nat.cast_max]; exact max_le hc h60
  have h_4m_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ 4 * (m : ℝ) := by
    have h1 : (3 * (n : ℝ)) ≤ 16 * (m : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : 3 * n ≤ 16 * m)
    linarith only [h1]
  have hexp_frac : (c_eff : ℝ) / (4 * (m : ℝ)) ≤ Real.logb 2 (n : ℝ) / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc (c_eff : ℝ) * 3 = 3 * (c_eff : ℝ) := by ring
      _ ≤ 3 * ((n : ℝ) * Real.logb 2 (n : ℝ) / 4) := by linarith only [hc_eff_ub]
      _ = Real.logb 2 (n : ℝ) * ((3 / 4 : ℝ) * (n : ℝ)) := by ring
      _ ≤ Real.logb 2 (n : ℝ) * (4 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h_4m_ge (by linarith only [hlog_ge80])
  have hpow_exp : (5 : ℝ) / (4 * ((5 * m : Nat) : ℝ)) = 1 / (4 * (m : ℝ)) := by
    push_cast; field_simp [hm_posR.ne']
  have hreal_k_lb : (n : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) ≤
      ((t : ℝ) / 2 : ℝ) * q ^ (5 / (4 * ((5 * m : Nat) : ℝ))) := by
    have hmu_lb' : (2 : ℝ) ^ (-((c_eff : ℝ) + 1)) ≤ q := by
      refine le_trans (le_of_eq ?_) hmu_lb; congr 1; dsimp only [c_eff, m]; rw [Nat.cast_max]; ring
    have hrpow_lb : (2 : ℝ) ^ (-((c_eff + 1 : ℝ)) / (4 * (m : ℝ))) ≤ q ^ (5 / (4 * ((5 * m : Nat) : ℝ))) := by
      rw [hpow_exp]
      have h1 := Real.rpow_le_rpow (by positivity) hmu_lb' (by positivity : (0 : ℝ) ≤ 1 / (4 * (m : ℝ)))
      refine h1.trans_eq' ?_; rw [← Real.rpow_mul (by norm_num), neg_div]; congr 1; ring
    have h12 : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-1 / (4 * (m : ℝ))) := by
      rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
      linarith only [show (1 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm1]
    have hsplit : (2 : ℝ) ^ (-((c_eff + 1 : ℝ)) / (4 * (m : ℝ))) =
        (2 : ℝ) ^ (-1 / (4 * (m : ℝ))) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have ht_eq : ((t : ℝ) / 2 : ℝ) = 2 * (n : ℝ) := by dsimp only [t]; push_cast; ring
    calc (n : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ))))
        ≤ (2 * (n : ℝ)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ))))) := by
          nlinarith only [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-((c_eff : ℝ) / (4 * (m : ℝ)))), hn_posR]
      _ ≤ ((t : ℝ) / 2 : ℝ) * (2 : ℝ) ^ (-((c_eff + 1 : ℝ)) / (4 * (m : ℝ))) := by
          rw [hsplit, ht_eq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h12 (Real.rpow_pos_of_pos (by norm_num) _).le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hrpow_lb (by positivity)
  have hreal_k_ub : ((t : ℝ) / 2 : ℝ) * q ^ (5 / (4 * ((5 * m : Nat) : ℝ))) ≤
      (2 * (n : ℝ)) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) := by
    have hrpow_ub : q ^ (5 / (4 * ((5 * m : Nat) : ℝ))) ≤ (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) := by
      rw [hpow_exp]
      have h1 := Real.rpow_le_rpow hq_nn hmu_ub (by positivity : (0 : ℝ) ≤ 1 / (4 * (m : ℝ)))
      refine h1.trans_eq ?_; rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    have ht_eq : ((t : ℝ) / 2 : ℝ) = 2 * (n : ℝ) := by dsimp only [t]; push_cast; ring
    rw [ht_eq]; exact mul_le_mul_of_nonneg_left hrpow_ub (by positivity)
  have hk_n23 : (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤ (k : ℝ) := by
    have hpow_ge : (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) := by
      have hlog2n : (2 : ℝ) ^ Real.logb 2 (n : ℝ) = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_posR
      have h2n : (n : ℝ) ^ (-(1 : ℝ) / 3) = (2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) / 3)) := by
        calc (n : ℝ) ^ (-(1 : ℝ) / 3) = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (-(1 : ℝ) / 3) := by rw [hlog2n]
          _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * (-(1 : ℝ) / 3)) := by rw [← Real.rpow_mul (by norm_num)]
          _ = (2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) / 3)) := by congr 1; ring
      rw [h2n]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hexp_frac])
    have hn_mul : (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      calc (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) := by norm_num
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_add hn_posR _ _
        _ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
    have hfl := Nat.sub_one_lt_floor (((t : ℝ) / 2 : ℝ) * q ^ (5 / (4 * ((5 * m : Nat) : ℝ))))
    have hmul : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) := by
      rw [hn_mul]; exact mul_le_mul_of_nonneg_left hpow_ge hn_posR.le
    rw [hk_def]; linarith only [hfl.le, hreal_k_lb, hmul]
  have hn_23_ge : (2 : ℝ) ^ 53 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h80 : (2 : ℝ) ^ (80 : Nat) ≤ (n : ℝ) := by exact_mod_cast hn
    have h53 : (2 : ℝ) ^ (53 : Nat) ≤ (2 : ℝ) ^ (((80 : Nat) : ℝ) * ((2 : ℝ) / 3)) := by
      calc (2 : ℝ) ^ (53 : Nat) = (2 : ℝ) ^ ((53 : Nat) : ℝ) := (Real.rpow_natCast 2 53).symm
        _ ≤ (2 : ℝ) ^ (((80 : Nat) : ℝ) * ((2 : ℝ) / 3)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (2 : ℝ) ^ (53 : Nat) ≤ (2 : ℝ) ^ (((80 : Nat) : ℝ) * ((2 : ℝ) / 3)) := h53
      _ = ((2 : ℝ) ^ (80 : Nat)) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h80 (by norm_num)
  have hk_ge_252 : 2 ^ 52 ≤ k := by
    have h252 : (2 : ℝ) ^ 52 ≤ (k : ℝ) := by
      have h253 : (2 : ℝ) ^ 53 - 1 ≥ (2 : ℝ) ^ 52 := by norm_num
      linarith only [hk_n23, hn_23_ge, h253]
    exact_mod_cast h252
  have hk_ub_c : (k : ℝ) ≤ (2 * (n : ℝ)) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) := by
    rw [hk_def]; exact (Nat.floor_le (mul_nonneg (by positivity) (Real.rpow_nonneg hq_nn _))).trans hreal_k_ub
  have hk_ub_div : k ≤ n / 16384 := by
    have h15 : (15 : ℝ) ≤ (c_eff : ℝ) / (4 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by dsimp only [c_eff]; omega : 15 * (4 * m) ≤ c_eff)
    have h215 : (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) ≤ 1 / 32768 := by
      calc (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) ≤ (2 : ℝ) ^ (-(15 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h15])
        _ = 1 / 32768 := by norm_num
    have hkr : (k : ℝ) ≤ (n : ℝ) / 16384 :=
      hk_ub_c.trans ((mul_le_mul_of_nonneg_left h215 (by positivity)).trans_eq (by ring))
    exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by exact_mod_cast (by linarith only [hkr] : (k : ℝ) * 16384 ≤ n))
  have h80M : 80 * M ≤ k := by
    have h1 : (5 * m * k) / (20 * t) * (20 * t) ≤ 5 * m * k := Nat.div_mul_le_self _ _
    rw [← hM_def] at h1
    have h2 : M * (400 * m) ≤ 5 * m * k :=
      (Nat.mul_le_mul_left M (by dsimp only [t]; omega : 400 * m ≤ 20 * t)).trans h1
    exact Nat.le_of_mul_le_mul_left (by linarith only [h2] : (5 * m) * (80 * M) ≤ (5 * m) * k)
      (Nat.mul_pos (by decide) hm1)
  have hMk_lb : k ≤ 81 * M := by
    have hlt : 5 * m * k < (M + 1) * (20 * t) := by
      have := Nat.lt_div_mul_add (a := 5 * m * k) (by dsimp only [t]; omega : 0 < 20 * t)
      rw [← hM_def] at this; linarith only [this]
    have h5m_k : 5 * m * k < (M + 1) * (400 * m + 320) :=
      lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ (by dsimp only [t, m]; omega))
    have hk_sub : 5 * m * k < 5 * m * (80 * (M + 1)) + 320 * (M + 1) := by linarith only [h5m_k]
    have hM_ge : 2 ^ 44 ≤ M := by
      have h320 : 320 * (M + 1) ≤ 5 * m * (M + 1) := by
        have : 64 ≤ m := by omega
        nlinarith only [this]
      have : 5 * m * k < 5 * m * (81 * (M + 1)) := by linarith only [hk_sub, h320]
      have := Nat.lt_of_mul_lt_mul_left this; omega
    have h320_small : 320 * (M + 1) + 5 * m * 80 < 5 * m * M := by
      have hm_big : 200 ≤ m := by omega
      have hM_big : 1000 ≤ M := by omega
      nlinarith
    have htot : 5 * m * k < 5 * m * (81 * M + 1) := by
      have hsum : 5 * m * (80 * (M + 1)) + 320 * (M + 1) <
          5 * m * (80 * (M + 1)) + (5 * m * M - 5 * m * 80) := by omega
      have heq : 5 * m * (80 * (M + 1)) + (5 * m * M - 5 * m * 80) = 5 * m * (81 * M) := by
        have hle80 : 5 * m * 80 ≤ 5 * m * M := Nat.mul_le_mul_left _ (by omega)
        zify [hle80]; ring
      calc 5 * m * k < 5 * m * (80 * (M + 1)) + 320 * (M + 1) := hk_sub
        _ < 5 * m * (80 * (M + 1)) + (5 * m * M - 5 * m * 80) := hsum
        _ = 5 * m * (81 * M) := heq
        _ ≤ 5 * m * (81 * M + 1) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left htot)
  have hM_ge_245 : 2 ^ 45 ≤ M := by omega
  have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2 ^ 45) hM_ge_245
  have hM_le_m : M ≤ m := by
    have : M ≤ k / 80 := by omega
    have : k ≤ n / 16384 := hk_ub_div
    omega
  have hrep : ∀ R : Nat, 1 ≤ R → R < st13R0 →
      let m_rep := (10 * m) / (R * M)
      1 ≤ m_rep ∧ m_rep * n' ≤ m ∧ 99 * m ≤ 10 * (m_rep * R * M) ∧ m_rep * R * M ≤ 10 * m := by
    intro R hR1 hRlt m_rep
    have hM_small : 10 * (3000 * M) ≤ m := by
      have : M ≤ k / 80 := by omega
      have := hk_ub_div
      omega
    have hRM_le : R * M ≤ 3000 * M := Nat.mul_le_mul_right M (by dsimp only [st13R0] at hRlt; omega)
    have hm_rep1 : 1 ≤ m_rep := Nat.div_pos (by omega) (Nat.mul_pos hR1 hM1)
    have hmul_ub : m_rep * R * M ≤ 10 * m := by rw [mul_assoc]; exact Nat.div_mul_le_self (10 * m) (R * M)
    have hmul_lb : 99 * m ≤ 10 * (m_rep * R * M) := by
      have hdiv : R * M * m_rep + (10 * m) % (R * M) = 10 * m := Nat.div_add_mod (10 * m) (R * M)
      have hmod : (10 * m) % (R * M) < R * M := Nat.mod_lt (10 * m) (Nat.mul_pos hR1 hM1)
      have h1 : 10 * m ≤ m_rep * (R * M) + R * M := by rw [Nat.mul_comm m_rep (R * M)]; omega
      have h2 : 10 * (R * M) ≤ m := le_trans (Nat.mul_le_mul_left 10 hRM_le) hM_small
      rw [mul_assoc]; omega
    have hrep_n' : m_rep * n' ≤ m := by
      have h1 : m_rep * (10 * n') ≤ m_rep * (R * M) :=
        Nat.mul_le_mul_left m_rep ((by rw [hn'_def]; exact Nat.mul_div_le M 10 : 10 * n' ≤ M).trans
          (Nat.le_mul_of_pos_left M hR1))
      have h2 : 10 * (m_rep * n') ≤ 10 * m := by
        rw [mul_left_comm] at h1; rw [mul_assoc] at hmul_ub; exact h1.trans hmul_ub
      omega
    exact ⟨hm_rep1, hrep_n', hmul_lb, hmul_ub⟩
  have hn'_pow : (n : ℝ) / 2 ^ 10 *
      (2 : ℝ) ^ (-(((max c (60 * (n / 5)) : Nat) : ℝ) / (4 * ((n / 5 : Nat) : ℝ)))) ≤ (n' : ℝ) := by
    have hk_floor : (n : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) - 1 ≤ (k : ℝ) := by
      rw [hk_def]
      linarith only [hreal_k_lb, (Nat.sub_one_lt_floor (((t : ℝ) / 2 : ℝ) * q ^ (5 / (4 * ((5 * m : Nat) : ℝ))))).le]
    have hMn : (k : ℝ) ≤ 81 * (M : ℝ) := by exact_mod_cast hMk_lb
    have hn'M : (M : ℝ) - 9 ≤ 10 * (n' : ℝ) := by
      have : (M : ℝ) ≤ 10 * (n' : ℝ) + 9 := by exact_mod_cast (by rw [hn'_def]; omega : M ≤ 10 * n' + 9)
      linarith only [this]
    have hk_big : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (by decide : 1000 ≤ 2 ^ 52) hk_ge_252
    have hM_big : (9000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (by decide : 9000 ≤ 2 ^ 45) hM_ge_245
    have hk999 : (999 / 1000 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ))))) ≤ (k : ℝ) := by
      linarith only [hk_floor, hk_big]
    have hM999 : (999 / 1000 : ℝ) * ((k : ℝ) / 81) ≤ (M : ℝ) := by linarith only [hMn, hk_big]
    have hn'999 : (999 / 1000 : ℝ) * ((M : ℝ) / 10) ≤ (n' : ℝ) := by linarith only [hn'M, hM_big]
    have hpow_nn : 0 ≤ (n : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))) :=
      mul_nonneg hn_posR.le (Real.rpow_nonneg (by norm_num) _)
    calc (n : ℝ) / 2 ^ 10 * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ))))
        = (1 / 2 ^ 10 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ))))) := by ring
      _ ≤ ((999 / 1000 : ℝ) ^ 3 / 810) * ((n : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ))))) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpow_nn
      _ = (999 / 1000 : ℝ) * ((999 / 1000 : ℝ) *
            (((999 / 1000 : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (-((c_eff : ℝ) / (4 * (m : ℝ)))))) / 81) / 10) := by ring
      _ ≤ (999 / 1000 : ℝ) * ((999 / 1000 : ℝ) * ((k : ℝ) / 81) / 10) := by gcongr
      _ ≤ (999 / 1000 : ℝ) * ((M : ℝ) / 10) := by gcongr
      _ ≤ (n' : ℝ) := hn'999
  exact ⟨le_trans (by decide : 1 ≤ 2 ^ 52) hk_ge_252, le_trans (by decide : 2 ≤ 2 ^ 52) hk_ge_252,
    hM1, hM_le_m, le_trans (by decide : 1448 ≤ 2 ^ 45) hM_ge_245, h80M, hMk_lb,
    st13_M_ge_100_log hn hk_n23 hMk_lb, (by have : 2 ^ 45 ≤ M := hM_ge_245; rw [hn'_def]; dsimp only [st13R0]; omega),
    hrep, hn'_pow⟩

private theorem st13_probEvent_le_one {α : Type} [Fintype α] (D : ProbDist α)
    (P : α → Prop) [DecidablePred P] : probEvent D P ≤ 1 := by
  unfold probEvent
  calc ∑ a : α, (if P a then D.p a else 0) ≤ ∑ a : α, D.p a :=
        Finset.sum_le_sum fun a _ => by split_ifs <;> [exact le_rfl; exact D.nonneg a]
    _ = 1 := D.sum_one

private theorem st13_probEvent_mono {α : Type} [Fintype α] (D : ProbDist α)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    probEvent D P ≤ probEvent D Q := by
  unfold probEvent
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : P a
  · simp [hp, h a hp]
  · simp [hp]; split_ifs <;> [exact D.nonneg a; exact le_rfl]

private theorem probEvent_union_le {α : Type} [Fintype α] (D : ProbDist α) (A B C : α → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] (hsub : ∀ a, A a → B a ∨ C a) :
    probEvent D A ≤ probEvent D B + probEvent D C := by
  unfold probEvent; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : A a
  · rcases hsub a ha with hb | hc <;> by_cases hb' : B a <;> by_cases hc' : C a <;>
      simp [ha, hb', hc', D.nonneg a] <;> contradiction
  · have := D.nonneg a; split_ifs <;> linarith

private theorem probEvent_exists_fin_le {α : Type} [Fintype α] (D : ProbDist α)
    {M : Nat} (P : Fin M → α → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred fun a => ∃ i, P i a] :
    probEvent D (fun a => ∃ i, P i a) ≤ ∑ i : Fin M, probEvent D (P i) := by
  unfold probEvent; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : ∃ i, P i a
  · obtain ⟨i₀, hi₀⟩ := ha
    have hlhs : (if ∃ i, P i a then D.p a else 0) = D.p a := by
      simp only [show ∃ i, P i a from ⟨i₀, hi₀⟩, ↓reduceIte]
    have hrhs : (if P i₀ a then D.p a else 0) = D.p a := by
      simp only [hi₀, ↓reduceIte]
    conv_lhs => rw [hlhs, ← hrhs]
    exact Finset.single_le_sum (f := fun i : Fin M => if P i a then D.p a else 0)
      (fun i _ => by split_ifs <;> [exact D.nonneg a; exact le_rfl]) (Finset.mem_univ i₀)
  · simp only [ha, ↓reduceIte]; exact Finset.sum_nonneg fun i _ => by
      split_ifs <;> [exact D.nonneg a; exact le_rfl]

private theorem seed_disj_row_err {ctx : EmbedCtx} {Y_rem : Type} [Fintype Y_rem] [Nonempty Y_rem]
    (u v : GridVec ctx.t' ctx.n') (h0 : matchCountOn Finset.univ u v = 0)
    (errFn : GridVec ctx.t (5 * ctx.m) → GridVec ctx.t (5 * ctx.m) → Y_rem → Prop)
    [∀ x' y yr, Decidable (errFn x' y yr)]
    (herr_row : ∀ x' rN,
      ((Finset.univ.filter fun yyr : GridVec ctx.t (5 * ctx.m) × Y_rem =>
          errFn (ctx.sampleNx x' rN) yyr.1 yyr.2).card : ℝ) /
        ((ctx.t : ℝ) ^ (5 * ctx.m) * (Fintype.card Y_rem : ℝ)) ≤ 3 * st13Eps0) :
    probEvent (unifProbDist (EmbedRawSeed ctx × Y_rem)) (fun sy =>
      errFn (ctx.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
        (ctx.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) sy.2) ≤ 3 * st13Eps0 := by
  classical
  have ht_pos : 0 < ctx.t := NeZero.pos ctx.t
  have : Nonempty (Fin ctx.t) := ⟨⟨0, ht_pos⟩⟩
  let Zr := GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))
  have hdisj : ∀ yr : Y_rem,
      expect (unifProbDist (EmbedRawSeed ctx)) (fun s =>
        if errFn (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2) (ctx.embedY v s.1 s.2.1 s.2.2.2.1) yr
        then (1 : ℝ) else 0) =
      expect (unifProbDist (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m)))) (fun p =>
        if errFn (ctx.sampleNx p.1 p.2.2) p.2.1 yr then (1 : ℝ) else 0) := fun yr => by
    exact ctx.disj_expect_eq u v h0 (fun x y rN => if errFn (ctx.sampleNx x rN) y yr then (1 : ℝ) else 0)
  rw [probEvent_eq_expect_ite]; unfold expect unifProbDist; dsimp only
  rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ yr : Y_rem, (∑ s : EmbedRawSeed ctx,
        if errFn (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2) (ctx.embedY v s.1 s.2.1 s.2.2.2.1) yr
        then (1 : ℝ) else 0) =
      (Fintype.card (EmbedRawSeed ctx) : ℝ) *
        expect (unifProbDist (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m))))
          (fun p => if errFn (ctx.sampleNx p.1 p.2.2) p.2.1 yr then (1 : ℝ) else 0) := fun yr => by
    rw [← hdisj yr]; unfold expect unifProbDist; dsimp only; rw [← Finset.mul_sum]
    have hc_ne : (Fintype.card (EmbedRawSeed ctx) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  simp_rw [h1, ← Finset.mul_sum]
  have hcard_tot : (Fintype.card (EmbedRawSeed ctx × Y_rem) : ℝ) =
      (Fintype.card (EmbedRawSeed ctx) : ℝ) * (Fintype.card Y_rem : ℝ) := by simp
  have hcancel : (Fintype.card (EmbedRawSeed ctx × Y_rem) : ℝ)⁻¹ *
      ((Fintype.card (EmbedRawSeed ctx) : ℝ) *
        ∑ yr : Y_rem, expect (unifProbDist (GridVec ctx.t (5 * ctx.m) ×
          GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))))
          (fun p => if errFn (ctx.sampleNx p.1 p.2.2) p.2.1 yr then (1 : ℝ) else 0)) =
      (Fintype.card Y_rem : ℝ)⁻¹ *
        ∑ yr : Y_rem, expect (unifProbDist (GridVec ctx.t (5 * ctx.m) ×
          GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))))
          (fun p => if errFn (ctx.sampleNx p.1 p.2.2) p.2.1 yr then (1 : ℝ) else 0) := by
    let S_yr : ℝ := ∑ yr : Y_rem, expect (unifProbDist (GridVec ctx.t (5 * ctx.m) ×
      GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))))
      (fun p => if errFn (ctx.sampleNx p.1 p.2.2) p.2.1 yr then (1 : ℝ) else 0)
    change (Fintype.card (EmbedRawSeed ctx × Y_rem) : ℝ)⁻¹ *
        ((Fintype.card (EmbedRawSeed ctx) : ℝ) * S_yr) =
      (Fintype.card Y_rem : ℝ)⁻¹ * S_yr
    have hc_ne : (Fintype.card (EmbedRawSeed ctx) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hYr_ne : (Fintype.card Y_rem : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hcard_tot]; field_simp [hc_ne, hYr_ne]
  rw [hcancel]
  have hsum_yr : (∑ yr : Y_rem, expect (unifProbDist (GridVec ctx.t (5 * ctx.m) ×
        GridVec ctx.t (5 * ctx.m) × Fin (Nat.factorial (ctx.k ^ ctx.m))))
        (fun p => if errFn (ctx.sampleNx p.1 p.2.2) p.2.1 yr then (1 : ℝ) else 0)) ≤
      3 * st13Eps0 * (Fintype.card Y_rem : ℝ) := by
    unfold expect unifProbDist; dsimp only; simp_rw [← Finset.mul_sum]
    have hswap : (∑ yr : Y_rem, ∑ p : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m)),
          if errFn (ctx.sampleNx p.1 p.2.2) p.2.1 yr then (1 : ℝ) else 0) =
        ∑ xr : Zr, ∑ yyr : GridVec ctx.t (5 * ctx.m) × Y_rem,
          if errFn (ctx.sampleNx xr.1 xr.2) yyr.1 yyr.2 then (1 : ℝ) else 0 := by
      let e : Y_rem × (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m))) ≃ Zr × (GridVec ctx.t (5 * ctx.m) × Y_rem) :=
        { toFun := fun ⟨yr, ⟨x, y, rN⟩⟩ => ⟨(x, rN), (y, yr)⟩
          invFun := fun ⟨⟨x, rN⟩, ⟨y, yr⟩⟩ => ⟨yr, (x, y, rN)⟩
          left_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      let f1 : Y_rem × (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
          Fin (Nat.factorial (ctx.k ^ ctx.m))) → ℝ :=
        fun a => if errFn (ctx.sampleNx a.2.1 a.2.2.2) a.2.2.1 a.1 then (1 : ℝ) else 0
      let f2 : Zr × (GridVec ctx.t (5 * ctx.m) × Y_rem) → ℝ :=
        fun b => if errFn (ctx.sampleNx b.1.1 b.1.2) b.2.1 b.2.2 then (1 : ℝ) else 0
      exact (Fintype.sum_prod_type f1).symm.trans
        ((Fintype.sum_equiv e f1 f2 (fun ⟨_, ⟨_, _, _⟩⟩ => rfl)).trans (Fintype.sum_prod_type f2))
    rw [hswap]
    have hpt : ∀ xr : Zr, (∑ yyr : GridVec ctx.t (5 * ctx.m) × Y_rem,
          if errFn (ctx.sampleNx xr.1 xr.2) yyr.1 yyr.2 then (1 : ℝ) else 0) ≤
        3 * st13Eps0 * ((ctx.t : ℝ) ^ (5 * ctx.m) * (Fintype.card Y_rem : ℝ)) := fun ⟨x, rN⟩ => by
      have hr := herr_row x rN
      have hdenom : 0 < (ctx.t : ℝ) ^ (5 * ctx.m) * (Fintype.card Y_rem : ℝ) :=
        mul_pos (pow_pos (Nat.cast_pos.mpr ht_pos) _) (Nat.cast_pos.mpr Fintype.card_pos)
      rw [div_le_iff₀ hdenom] at hr
      refine le_trans (le_of_eq ?_) hr
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    have hinv_nn : 0 ≤ (Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
        Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    calc (Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
            Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ)⁻¹ *
            ∑ xr : Zr, (∑ yyr : GridVec ctx.t (5 * ctx.m) × Y_rem,
              if errFn (ctx.sampleNx xr.1 xr.2) yyr.1 yyr.2 then (1 : ℝ) else 0)
        ≤ (Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
            Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ)⁻¹ *
            ∑ _xr : Zr, 3 * st13Eps0 * ((ctx.t : ℝ) ^ (5 * ctx.m) * (Fintype.card Y_rem : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xr _ => hpt xr) hinv_nn
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcZr : (Fintype.card Zr : ℝ) = (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) *
              (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) := by simp [Zr]
          have hcAll : (Fintype.card (GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m) ×
              Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) =
              (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) *
              ((ctx.t : ℝ) ^ (5 * ctx.m) * (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ)) := by
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; push_cast; ring
          rw [hcZr, hcAll]
          field_simp [(by positivity : (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) ≠ 0),
            (by positivity : (Fintype.card (Fin (Nat.factorial (ctx.k ^ ctx.m))) : ℝ) ≠ 0),
            (by positivity : (ctx.t : ℝ) ^ (5 * ctx.m) ≠ 0)]
  have hYr_pos : (0 : ℝ) < (Fintype.card Y_rem : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_mul_le_iff₀ hYr_pos]; linarith

private theorem seed_match_kl_err {ctx : EmbedCtx} {Y_rem : Type} [Fintype Y_rem] [Nonempty Y_rem]
    (u v : GridVec ctx.t' ctx.n')
    (hkl_ent : ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.t : ℝ) - 150 ≤
      condEntropyPair (pushMapDist (unifDist : EmbedRawSeed ctx → ℝ) fun s =>
        (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1)))
    (errFn : GridVec ctx.t (5 * ctx.m) → GridVec ctx.t (5 * ctx.m) → Y_rem → Prop)
    [∀ x' y yr, Decidable (errFn x' y yr)]
    (herr_x' : ∀ s : EmbedRawSeed ctx,
      ((Finset.univ.filter fun yyr : GridVec ctx.t (5 * ctx.m) × Y_rem =>
          errFn (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2) yyr.1 yyr.2).card : ℝ) /
        ((ctx.t : ℝ) ^ (5 * ctx.m) * (Fintype.card Y_rem : ℝ)) ≤ 3 * st13Eps0) :
    probEvent (unifProbDist (EmbedRawSeed ctx × Y_rem)) (fun sy =>
      errFn (ctx.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
        (ctx.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) sy.2) ≤ (1 : ℝ) / 10 := by
  classical
  have ht_pos : 0 < ctx.t := NeZero.pos ctx.t
  have : Nonempty (Fin ctx.t) := ⟨⟨0, ht_pos⟩⟩
  let law := pushMapDist (unifDist : EmbedRawSeed ctx → ℝ) fun s =>
    (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1)
  have hlaw : IsDist law := isDist_pushMapDist isDist_unifDist _
  let Ω := { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' } × GridVec ctx.t (5 * ctx.m)
  let ν : Ω → ℝ := fun ω => law (ω.1.1, ω.2)
  let μ : Ω → ℝ := fun ω => pairMargA law ω.1.1 * (unifDist : GridVec ctx.t (5 * ctx.m) → ℝ) ω.2
  obtain ⟨hν, hμ, hμ_pos, hkl_base⟩ := klDiv_pair_unif_eq_sub_condEntropy law hlaw
  let Ω_tot := Ω × Y_rem
  let ν_tot : Ω_tot → ℝ := fun p => ν p.1 * (unifDist : Y_rem → ℝ) p.2
  let μ_tot : Ω_tot → ℝ := fun p => μ p.1 * (unifDist : Y_rem → ℝ) p.2
  have hν_tot : IsDist ν_tot := PNP.MNSW98RoundEliminationCore.isDist_pairDist hν isDist_unifDist
  have hμ_tot : IsDist μ_tot := PNP.MNSW98RoundEliminationCore.isDist_pairDist hμ isDist_unifDist
  have hμ_tot_pos : ∀ p : Ω_tot, 0 < μ_tot p := fun p =>
    mul_pos (hμ_pos p.1) (by unfold unifDist; positivity)
  have hkl_tot : klDiv ν_tot μ_tot ≤ klDivBin ((1 : ℝ) / 10) (3 * st13Eps0) := by
    rw [klDiv_prod_unif_snd ν μ, hkl_base]
    have hlog_card : Real.log (Fintype.card (GridVec ctx.t (5 * ctx.m)) : ℝ) =
        ((5 * ctx.m : Nat) : ℝ) * Real.log (ctx.t : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      rw [Nat.cast_pow, Real.log_pow]
    rw [hlog_card]; linarith [klDivBin_10_gt_150]
  have hμ_err : (∑ p : Ω_tot, if errFn p.1.1.1 p.1.2 p.2 then μ_tot p else 0) ≤ 3 * st13Eps0 := by
    rw [Fintype.sum_prod_type]
    have hswap : (∑ ω : Ω, ∑ yr : Y_rem, if errFn ω.1.1 ω.2 yr then μ_tot (ω, yr) else 0) =
        ∑ x' : { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' },
          pairMargA law x'.1 * (((ctx.t : ℝ) ^ (5 * ctx.m) * (Fintype.card Y_rem : ℝ))⁻¹ *
            ∑ yyr : GridVec ctx.t (5 * ctx.m) × Y_rem, if errFn x'.1 yyr.1 yyr.2 then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
      have hterm : ∀ y yr, (if errFn x'.1 y yr then μ_tot ((x', y), yr) else 0) =
          pairMargA law x'.1 * (((ctx.t : ℝ) ^ (5 * ctx.m) * (Fintype.card Y_rem : ℝ))⁻¹ *
            if errFn x'.1 y yr then (1 : ℝ) else 0) := fun y yr => by
        dsimp only [μ_tot, μ]; unfold unifDist
        simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, one_div]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hswap]
    have hpt : ∀ x' : { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' },
        (((ctx.t : ℝ) ^ (5 * ctx.m) * (Fintype.card Y_rem : ℝ))⁻¹ *
          ∑ yyr : GridVec ctx.t (5 * ctx.m) × Y_rem, if errFn x'.1 yyr.1 yyr.2 then (1 : ℝ) else 0) ≤
        3 * st13Eps0 := fun x' => by
      have hex_s : ∃ s₀ : EmbedRawSeed ctx, ctx.embedX' u s₀.1 s₀.2.1 s₀.2.2.1 s₀.2.2.2.2 = x'.1 := by
        by_contra hnone; have := x'.2
        have hz : pairMargA law x'.1 = 0 := by
          unfold pairMargA law pushMapDist
          exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hs
            exact absurd ⟨s, hs.1⟩ hnone
        linarith
      obtain ⟨s₀, hs₀⟩ := hex_s
      have hr := herr_x' s₀
      rw [hs₀, div_eq_inv_mul, Finset.card_filter, Nat.cast_sum] at hr
      refine le_trans (le_of_eq ?_) hr
      congr 1; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    have hsub_le_all :
        (∑ x' : { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' }, pairMargA law x'.1) ≤
        ∑ x' : GridVec ctx.t (5 * ctx.m), pairMargA law x' := by
      have hbij : (∑ x' : { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' },
            pairMargA law x'.1) =
          (Finset.univ.filter fun x' : GridVec ctx.t (5 * ctx.m) => 0 < pairMargA law x').sum
            (pairMargA law) :=
        Finset.sum_bij (fun x _ => x.1)
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => (isDist_pairMargA hlaw).nonneg _
    calc ∑ x' : { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' }, _ ≤
          ∑ x' : { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' },
            pairMargA law x'.1 * (3 * st13Eps0) :=
          Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hpt x')
            ((isDist_pairMargA hlaw).nonneg _)
      _ = (∑ x' : { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' },
            pairMargA law x'.1) * (3 * st13Eps0) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ x' : GridVec ctx.t (5 * ctx.m), pairMargA law x') * (3 * st13Eps0) :=
          mul_le_mul_of_nonneg_right hsub_le_all (by linarith [st13Eps0_pos])
      _ = 3 * st13Eps0 := by rw [(isDist_pairMargA hlaw).sum_eq_one, one_mul]
  have h2e : 2 * ((3 / 2 : ℝ) * st13Eps0) = 3 * st13Eps0 := by ring
  have hkl_res := st13_lemma7_kl_err hν_tot hμ_tot hμ_tot_pos
    (fun p : Ω_tot => errFn p.1.1.1 p.1.2 p.2)
    (ε := (3 / 2 : ℝ) * st13Eps0) (γ := (1 : ℝ) / 10)
    (by rw [h2e]; linarith [st13Eps0_pos])
    (by rw [h2e]; exact (three_st13Eps0_lt_inv100.trans (by norm_num)).le)
    (by norm_num)
    (by rw [h2e]; exact hμ_err)
    (by rw [h2e]; exact hkl_tot)
  have heq_prob : probEvent (unifProbDist (EmbedRawSeed ctx × Y_rem)) (fun sy =>
        errFn (ctx.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
          (ctx.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) sy.2) =
      ∑ p : Ω_tot, if errFn p.1.1.1 p.1.2 p.2 then ν_tot p else 0 := by
    rw [probEvent_eq_expect_ite]; unfold expect unifProbDist; dsimp only
    have hrhs_eq : (∑ ω : Ω, ∑ yr : Y_rem, if errFn ω.1.1 ω.2 yr then ν_tot (ω, yr) else 0) =
        ∑ yr : Y_rem, (unifDist : Y_rem → ℝ) yr *
          ∑ x' : GridVec ctx.t (5 * ctx.m), ∑ y : GridVec ctx.t (5 * ctx.m),
            if errFn x' y yr then law (x', y) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yr _ => ?_
      dsimp only [ν_tot, ν]
      rw [Fintype.sum_prod_type]; dsimp only
      have hsub_sum : (∑ x' : { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' },
            ∑ y : GridVec ctx.t (5 * ctx.m),
              if errFn x'.1 y yr then law (x'.1, y) * (unifDist : Y_rem → ℝ) yr else 0) =
          (unifDist : Y_rem → ℝ) yr *
            ∑ x' : GridVec ctx.t (5 * ctx.m), ∑ y : GridVec ctx.t (5 * ctx.m),
              if errFn x' y yr then law (x', y) else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.filter fun x' : GridVec ctx.t (5 * ctx.m) => 0 < pairMargA law x'))
            (fun x' _ hx' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx'
          have hz : pairMargA law x' = 0 := le_antisymm hx' ((isDist_pairMargA hlaw).nonneg x')
          have h0 : ∀ y, law (x', y) = 0 := fun y => by
            have hle : law (x', y) ≤ ∑ y', law (x', y') :=
              Finset.single_le_sum (fun _ _ => hlaw.nonneg _) (Finset.mem_univ y)
            change law (x', y) ≤ pairMargA law x' at hle
            linarith [hlaw.nonneg (x', y)]
          rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun y _ => by split_ifs <;> simp [h0])]
        have hbij : (∑ x' : { x' : GridVec ctx.t (5 * ctx.m) // 0 < pairMargA law x' },
              ∑ y : GridVec ctx.t (5 * ctx.m),
                if errFn x'.1 y yr then law (x'.1, y) * (unifDist : Y_rem → ℝ) yr else 0) =
            ∑ x' ∈ Finset.univ.filter (fun x' : GridVec ctx.t (5 * ctx.m) => 0 < pairMargA law x'),
              ∑ y : GridVec ctx.t (5 * ctx.m),
                if errFn x' y yr then law (x', y) * (unifDist : Y_rem → ℝ) yr else 0 :=
          Finset.sum_bij (fun x _ => x.1)
            (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      exact hsub_sum
    have hlhs_eq : (∑ sy : EmbedRawSeed ctx × Y_rem,
          (Fintype.card (EmbedRawSeed ctx × Y_rem) : ℝ)⁻¹ *
            (if errFn (ctx.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
                (ctx.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) sy.2 then (1 : ℝ) else 0)) =
        ∑ yr : Y_rem, (unifDist : Y_rem → ℝ) yr *
          ∑ s : EmbedRawSeed ctx, (unifDist : EmbedRawSeed ctx → ℝ) s *
            if errFn (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
                (ctx.embedY v s.1 s.2.1 s.2.2.2.1) yr
            then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun yr _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold unifDist; simp only [Fintype.card_prod, Nat.cast_mul, one_div]; split_ifs <;> ring
    rw [hlhs_eq]
    conv_rhs => rw [Fintype.sum_prod_type, hrhs_eq]
    refine Finset.sum_congr rfl fun yr _ => ?_
    have hlaw_fib : (∑ x' : GridVec ctx.t (5 * ctx.m), ∑ y : GridVec ctx.t (5 * ctx.m),
          if errFn x' y yr then law (x', y) else 0) =
        ∑ s : EmbedRawSeed ctx, (unifDist : EmbedRawSeed ctx → ℝ) s *
          if errFn (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
              (ctx.embedY v s.1 s.2.1 s.2.2.2.1) yr
          then 1 else 0 := by
      rw [← Fintype.sum_prod_type (f := fun xy : GridVec ctx.t (5 * ctx.m) ×
        GridVec ctx.t (5 * ctx.m) => if errFn xy.1 xy.2 yr then law (xy.1, xy.2) else 0)]
      unfold law pushMapDist; dsimp only; simp only [Prod.mk.eta]
      have hswap_in : (∑ xy : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m),
            if errFn xy.1 xy.2 yr then ∑ s ∈ Finset.univ.filter (fun s : EmbedRawSeed ctx =>
              (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1) = xy),
              (unifDist : EmbedRawSeed ctx → ℝ) s else 0) =
          ∑ xy : GridVec ctx.t (5 * ctx.m) × GridVec ctx.t (5 * ctx.m),
            ∑ s ∈ Finset.univ.filter (fun s : EmbedRawSeed ctx =>
              (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2, ctx.embedY v s.1 s.2.1 s.2.2.2.1) = xy),
              ((unifDist : EmbedRawSeed ctx → ℝ) s *
                if errFn (ctx.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
                    (ctx.embedY v s.1 s.2.1 s.2.2.2.1) yr
                then 1 else 0) := Finset.sum_congr rfl fun xy _ => by
        by_cases he : errFn xy.1 xy.2 yr
        · simp only [he, ↓reduceIte]; exact Finset.sum_congr rfl fun s hs => by
            have hs' := Prod.ext_iff.mp (Finset.mem_filter.mp hs).2
            dsimp only at hs'
            rw [hs'.1, hs'.2]; simp [he]
        · simp only [he, ↓reduceIte]; symm; exact Finset.sum_eq_zero fun s hs => by
            have hs' := Prod.ext_iff.mp (Finset.mem_filter.mp hs).2
            dsimp only at hs'
            rw [hs'.1, hs'.2]; simp [he]
      rw [hswap_in, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    rw [hlaw_fib, Finset.mul_sum]
  exact heq_prob ▸ hkl_res

private theorem st13_yrem_good_card {t rem : Nat} (h100 : 100 * rem ≤ t) (ht2 : 2 ≤ t)
    (x_rem_star : GridVec t rem) :
    let Y_rem_good := { y_rem : GridVec t rem // ∀ i : Fin rem, y_rem i ≠ x_rem_star i }
    Nonempty Y_rem_good ∧ 99 * Fintype.card (GridVec t rem) ≤ 100 * Fintype.card Y_rem_good := by
  classical
  have ht_pos : 0 < t := by omega
  intro Y_rem_good
  have hYrem_ne : Nonempty Y_rem_good :=
    ⟨⟨fun i => ⟨((x_rem_star i).val + 1) % t, Nat.mod_lt _ ht_pos⟩, fun i heq => by
      have hv := congrArg Fin.val heq
      dsimp only at hv
      have hxlt : (x_rem_star i).val < t := (x_rem_star i).isLt
      have hmod : ((x_rem_star i).val + 1) % t =
          if (x_rem_star i).val + 1 = t then 0 else (x_rem_star i).val + 1 := by
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hv; split_ifs at hv <;> omega⟩⟩
  let bad : Finset (GridVec t rem) :=
    (Finset.univ : Finset (Fin rem)).biUnion fun i =>
      Finset.univ.filter fun y_rem : GridVec t rem => y_rem i = x_rem_star i
  have hbad_le : bad.card ≤ rem * t ^ (rem - 1) :=
    calc bad.card ≤ ∑ i : Fin rem,
          (Finset.univ.filter fun y_rem : GridVec t rem => y_rem i = x_rem_star i).card :=
          Finset.card_biUnion_le
      _ = ∑ _i : Fin rem, t ^ (rem - 1) := Finset.sum_congr rfl fun i _ => by
          rw [show (Finset.univ.filter fun y_rem : GridVec t rem => y_rem i = x_rem_star i) =
              Finset.univ.filter fun y_rem : GridVec t rem =>
                ∀ j ∈ ({i} : Finset _), y_rem j = x_rem_star j by
              ext y; simp, card_grid_eqOn, Finset.card_singleton]
      _ = rem * t ^ (rem - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdisj_sum : Fintype.card (GridVec t rem) ≤ Fintype.card Y_rem_good + bad.card := by
    have hc : (Finset.univ \ bad).card + bad.card = Fintype.card (GridVec t rem) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hle : bad.card ≤ (Finset.univ : Finset (GridVec t rem)).card := Finset.card_le_univ _
      rw [Finset.card_univ] at hle; omega
    have hsub_le : (Finset.univ \ bad).card ≤ Fintype.card Y_rem_good := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective
        (fun y : ↥(Finset.univ \ bad) => (⟨y.1, fun i heq =>
          (Finset.mem_sdiff.mp y.2).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩)⟩ : Y_rem_good))
        (fun _ _ h => Subtype.ext (congrArg (Subtype.val : Y_rem_good → GridVec t rem) h))
    omega
  refine ⟨hYrem_ne, ?_⟩
  by_cases hrem0 : rem = 0
  · have hc1 : Fintype.card (GridVec t rem) = Fintype.card Y_rem_good :=
      Fintype.card_congr
        { toFun := fun y => ⟨y, fun i => Fin.elim0 (hrem0 ▸ i)⟩
          invFun := (·.1), left_inv := fun _ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
    omega
  · have ht_pow : t ^ rem = t * t ^ (rem - 1) := by
      conv_lhs => rw [show rem = 1 + (rem - 1) by omega, pow_add, pow_one]
    have h100_bad : 100 * bad.card ≤ Fintype.card (GridVec t rem) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ht_pow]
      calc 100 * bad.card ≤ 100 * (rem * t ^ (rem - 1)) := Nat.mul_le_mul_left 100 hbad_le
        _ = (100 * rem) * t ^ (rem - 1) := by ring
        _ ≤ t * t ^ (rem - 1) := Nat.mul_le_mul_right _ h100
    omega

private theorem probEvent_rawSeed_fst_eq {ctxR : EmbedCtx} {Y_rem_good : Type}
    [Fintype Y_rem_good] [Nonempty Y_rem_good] (f : EmbedRawSeed ctxR → Bool) (b : Bool) :
    probEvent (unifProbDist (EmbedRawSeed ctxR × Y_rem_good)) (fun sy => f sy.1 = b) =
      probEvent (unifProbDist (EmbedRawSeed ctxR)) (fun s => f s = b) := by
  have : Nonempty (EmbedRawSeed ctxR) := EmbedCtx.instNonemptyRaw ctxR
  rw [probEvent_eq_expect_ite, probEvent_eq_expect_ite]; unfold expect unifProbDist; dsimp only
  rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hconst_y : ∀ s : EmbedRawSeed ctxR, (∑ _y : Y_rem_good, if f s = b then (1 : ℝ) else 0) =
      (Fintype.card Y_rem_good : ℝ) * (if f s = b then (1 : ℝ) else 0) :=
    fun _ => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hconst_y]; rw [← Finset.mul_sum, Fintype.card_prod]
  have h1 : (Fintype.card Y_rem_good : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (Fintype.card (EmbedRawSeed ctxR) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast; field_simp [h1, h2]

private theorem st13_branch_err_bound (ctxR : EmbedCtx) {r n rem : Nat}
    (hnm : 5 * ctxR.m + rem = n) (x_rem_star : GridVec ctxR.t rem)
    (Q_bob : RoundCommProtocol (GridVec ctxR.t n) (GridVec ctxR.t n) Bool .bob r)
    (Y_rem_good : Type) [Fintype Y_rem_good] [Nonempty Y_rem_good]
    (y_rem_val : Y_rem_good → GridVec ctxR.t rem)
    (errQ : GridVec ctxR.t (5 * ctxR.m) → GridVec ctxR.t (5 * ctxR.m) → Y_rem_good → Prop)
    [∀ x' y yr, Decidable (errQ x' y yr)]
    (herrQ_def : ∀ x' y yr, errQ x' y yr ↔
      Q_bob.eval (vecJoin hnm x' x_rem_star) (vecJoin hnm y (y_rem_val yr)) ≠ eeFn ctxR.t (5 * ctxR.m) x' y)
    (u v : GridVec ctxR.t' ctxR.n')
    (herr_x' : ∀ s : EmbedRawSeed ctxR,
      ((Finset.univ.filter fun yyr : GridVec ctxR.t (5 * ctxR.m) × Y_rem_good =>
          errQ (ctxR.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2) yyr.1 yyr.2).card : ℝ) /
        ((ctxR.t : ℝ) ^ (5 * ctxR.m) * (Fintype.card Y_rem_good : ℝ)) ≤ 3 * st13Eps0)
    (herr_sample : ∀ x' rN,
      ((Finset.univ.filter fun yyr : GridVec ctxR.t (5 * ctxR.m) × Y_rem_good =>
          errQ (ctxR.sampleNx x' rN) yyr.1 yyr.2).card : ℝ) /
        ((ctxR.t : ℝ) ^ (5 * ctxR.m) * (Fintype.card Y_rem_good : ℝ)) ≤ 3 * st13Eps0)
    (_hk2 : 2 ≤ ctxR.k) (hM1448 : 1448 ≤ ctxR.M) (h80M : 80 * ctxR.M ≤ ctxR.k)
    (hk81 : ctxR.k ≤ 81 * ctxR.M)
    (hm_rep_lb : 99 * ctxR.m ≤ 10 * (ctxR.m_rep * ctxR.R * ctxR.M))
    (hm_rep_ub : ctxR.m_rep * ctxR.R * ctxR.M ≤ 10 * ctxR.m)
    (hM_log : 100 * Real.log (5 * (ctxR.m : ℝ)) ≤ (ctxR.M : ℝ))
    (hiso1 : probEvent (unifProbDist (GridVec ctxR.t (5 * ctxR.m))) (fun x =>
        (ballI ctxR.I ctxR.M x ∩ ctxR.T).card = 0) ≤ (5 : ℝ) ^ (-(ctxR.M : ℝ)))
    (hiso2 : ((ctxR.m : ℝ) - (ctxR.M : ℝ)) * Real.logb 2 (ctxR.k : ℝ) -
        ((5 * ctxR.m : Nat) : ℝ) * Real.logb 2 (ctxR.k : ℝ) / (5 : ℝ) ^ (ctxR.M : ℝ) ≤
      expect (unifProbDist (GridVec ctxR.t (5 * ctxR.m)))
        (fun x => logZero (ballI ctxR.I ctxR.M x ∩ ctxR.T).card))
    (hmatch : matchCountOn Finset.univ u v = 0 ∨ matchCountOn Finset.univ u v = ctxR.R) :
    probEvent (unifProbDist (EmbedRawSeed ctxR × Y_rem_good)) (fun sy =>
      Q_bob.eval (vecJoin hnm (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2) x_rem_star)
        (vecJoin hnm (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) (y_rem_val sy.2)) ≠
      eeFn ctxR.t' ctxR.n' u v) ≤ 3 / 10 := by
  classical
  have : Nonempty (EmbedRawSeed ctxR) := EmbedCtx.instNonemptyRaw ctxR
  rcases hmatch with h0 | hR_eq
  · have hee_eq : eeFn ctxR.t' ctxR.n' u v = false := by
      unfold eeFn; rw [decide_eq_false_iff_not]; intro ⟨j, hj⟩
      unfold matchCountOn at h0; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_univ j) hj
    have hbad_ee : probEvent (unifProbDist (EmbedRawSeed ctxR × Y_rem_good)) (fun sy =>
        eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
          (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) = true) ≤ 23 / 100 := by
      have hsum_y : probEvent (unifProbDist (EmbedRawSeed ctxR × Y_rem_good)) (fun sy =>
            eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
              (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) = true) =
          probEvent (unifProbDist (EmbedRawSeed ctxR)) (fun s =>
            eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
              (ctxR.embedY v s.1 s.2.1 s.2.2.2.1) = true) :=
        probEvent_rawSeed_fst_eq (ctxR := ctxR) (Y_rem_good := Y_rem_good)
          (fun s => eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
            (ctxR.embedY v s.1 s.2.1 s.2.2.2.1)) true
      have hlt := (st13_lemma6_error u v).1 h0
      have hadd := probEvent_bool_add (unifProbDist (EmbedRawSeed ctxR)) (fun s =>
        eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
          (ctxR.embedY v s.1 s.2.1 s.2.2.2.1))
      linarith
    have hbad_q := seed_disj_row_err (ctx := ctxR) (Y_rem := Y_rem_good) u v h0 errQ herr_sample
    have hu := probEvent_union_le (unifProbDist (EmbedRawSeed ctxR × Y_rem_good))
      (fun sy => Q_bob.eval (vecJoin hnm (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2) x_rem_star)
        (vecJoin hnm (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) (y_rem_val sy.2)) ≠ eeFn ctxR.t' ctxR.n' u v)
      (fun sy => eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
        (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) = true)
      (fun sy => errQ (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
        (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) sy.2)
      (fun sy hne => by
        rw [hee_eq] at hne
        by_cases he : eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
            (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) = true
        · exact Or.inl he
        · right; rw [herrQ_def]; exact fun h => hne (h.trans (Bool.eq_false_iff.mpr he)))
    linarith [hu, hbad_ee, hbad_q, three_st13Eps0_lt_inv100]
  · have hee_eq : eeFn ctxR.t' ctxR.n' u v = true := by
      unfold eeFn; rw [decide_eq_true_eq]
      have hpos : 0 < matchCountOn Finset.univ u v := by
        rw [hR_eq]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one ctxR.hR1
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    have hbad_ee : probEvent (unifProbDist (EmbedRawSeed ctxR × Y_rem_good)) (fun sy =>
        eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
          (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) = false) ≤ 20 / 100 := by
      have hsum_y : probEvent (unifProbDist (EmbedRawSeed ctxR × Y_rem_good)) (fun sy =>
            eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
              (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) = false) =
          probEvent (unifProbDist (EmbedRawSeed ctxR)) (fun s =>
            eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
              (ctxR.embedY v s.1 s.2.1 s.2.2.2.1) = false) :=
        probEvent_rawSeed_fst_eq (ctxR := ctxR) (Y_rem_good := Y_rem_good)
          (fun s => eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
            (ctxR.embedY v s.1 s.2.1 s.2.2.2.1)) false
      have hM2 : 2 ≤ ctxR.M := le_trans (by decide : 2 ≤ 1448) hM1448
      have hge := (st13_lemma6_error u v).2 hR_eq hM2 hm_rep_lb hiso1
      have hadd := probEvent_bool_add (unifProbDist (EmbedRawSeed ctxR)) (fun s =>
        eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2)
          (ctxR.embedY v s.1 s.2.1 s.2.2.2.1))
      linarith
    have hkl_ent := (st13_lemma8_y_uniform u v).2 hR_eq hM1448 h80M hk81
      hm_rep_lb hm_rep_ub hM_log hiso1 hiso2
    have hbad_q := seed_match_kl_err (ctx := ctxR) (Y_rem := Y_rem_good) u v hkl_ent errQ herr_x'
    have hu := probEvent_union_le (unifProbDist (EmbedRawSeed ctxR × Y_rem_good))
      (fun sy => Q_bob.eval (vecJoin hnm (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2) x_rem_star)
        (vecJoin hnm (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) (y_rem_val sy.2)) ≠ eeFn ctxR.t' ctxR.n' u v)
      (fun sy => eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
        (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) = false)
      (fun sy => errQ (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
        (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) sy.2)
      (fun sy hne => by
        rw [hee_eq] at hne
        by_cases he : eeFn ctxR.t (5 * ctxR.m) (ctxR.embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2)
            (ctxR.embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) = false
        · exact Or.inl he
        · right; rw [herrQ_def]; exact fun h => hne (h.trans (Bool.eq_true_of_not_eq_false he)))
    linarith

private theorem st13_pick_level_set {n c : Nat} (hn : 2 ^ 80 ≤ n)
    (hc : (c : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 4)
    (S_full : Finset (GridVec (4 * n) n))
    (hSfull_card : (4 * n) ^ n ≤ 2 ^ (c + 1) * S_full.card) :
    let t := 4 * n; let m := n / 5; let rem := n % 5
    have hnm : 5 * m + rem = n := by dsimp only [m, rem]; omega
    ∃ (x_rem_star : GridVec t rem) (S : Finset (GridVec t (5 * m))),
      S ⊆ Finset.univ.filter (fun x : GridVec t (5 * m) => vecJoin hnm x x_rem_star ∈ S_full) ∧
      S.Nonempty ∧
      (2 : ℝ) ^ (-((max c (60 * (n / 5)) : Nat) : ℝ) - 1) ≤ muGrid S ∧
      muGrid S ≤ (2 : ℝ) ^ (-((max c (60 * (n / 5)) : Nat) : ℝ)) := by
  intro t m rem hnm
  let c_eff := max c (60 * m)
  have ht_pos : 0 < t := by dsimp only [t]; omega
  have : Nonempty (Fin t) := ⟨⟨0, ht_pos⟩⟩
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_rem_ex : ∃ x_rem : GridVec t rem,
      t ^ (5 * m) ≤ 2 ^ (c + 1) * (Finset.univ.filter fun x : GridVec t (5 * m) =>
        vecJoin hnm x x_rem ∈ S_full).card := by
    let fib := fun xr : GridVec t rem => Finset.univ.filter fun x : GridVec t (5 * m) =>
      vecJoin hnm x xr ∈ S_full
    have hsum_fib : ∑ xr : GridVec t rem, (fib xr).card = S_full.card := by
      have hcard_bij : S_full.card =
          ∑ xr : GridVec t rem, (S_full.filter fun x => vecTail hnm x = xr).card := by
        simp_rw [Finset.card_eq_sum_ones]
        exact (Finset.sum_fiberwise_of_maps_to (s := S_full) (t := Finset.univ)
          (g := vecTail hnm) (fun _ _ => Finset.mem_univ _) _).symm
      rw [hcard_bij]
      refine Finset.sum_congr rfl fun xr _ => Finset.card_bij (fun x _ => vecJoin hnm x xr)
        (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, vecTail_join hnm x xr⟩)
        (fun x₁ _ x₂ _ h => by have := congrArg (vecHead hnm) h; rwa [vecHead_join, vecHead_join] at this)
        (fun y hy => ⟨vecHead hnm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hy' := Finset.mem_filter.mp hy; rw [← hy'.2, vecJoin_head_tail]; exact hy'.1⟩, by
          have hy' := Finset.mem_filter.mp hy; rw [← hy'.2, vecJoin_head_tail]⟩)
    by_contra hnone; push Not at hnone
    have hlt_sum : 2 ^ (c + 1) * S_full.card < t ^ n := by
      rw [← hsum_fib, Finset.mul_sum]
      calc ∑ xr : GridVec t rem, 2 ^ (c + 1) * (fib xr).card
          < ∑ _xr : GridVec t rem, t ^ (5 * m) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun xr _ => hnone xr
        _ = t ^ rem * t ^ (5 * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul]
        _ = t ^ n := by rw [← pow_add, add_comm rem, hnm]
    dsimp only [t] at hlt_sum; omega
  obtain ⟨x_rem_star, hx_rem_card⟩ := hx_rem_ex
  let S_all := Finset.univ.filter fun x : GridVec t (5 * m) => vecJoin hnm x x_rem_star ∈ S_full
  have hSall_bound : t ^ (5 * m) ≤ 2 ^ (c_eff + 1) * S_all.card :=
    hx_rem_card.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (le_max_left _ _) 1)))
  let q := (t ^ (5 * m) - 1) / 2 ^ (c_eff + 1) + 1
  have hq1 : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
  have hq_le : q ≤ S_all.card := by
    have hdiv_lt : ((t ^ (5 * m) - 1) / 2 ^ (c_eff + 1)) * 2 ^ (c_eff + 1) <
        S_all.card * 2 ^ (c_eff + 1) := by
      have h1 : ((t ^ (5 * m) - 1) / 2 ^ (c_eff + 1)) * 2 ^ (c_eff + 1) ≤ t ^ (5 * m) - 1 :=
        Nat.div_mul_le_self _ _
      have ht_pos_pow : 1 ≤ t ^ (5 * m) := Nat.one_le_pow _ _ ht_pos
      have hSall' : t ^ (5 * m) ≤ S_all.card * 2 ^ (c_eff + 1) := by
        linarith [hSall_bound]
      omega
    have hmul_lt := Nat.lt_of_mul_lt_mul_right hdiv_lt
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hq_le
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; exact hq1)
  have hmu_lb : (2 : ℝ) ^ (-((c_eff : Nat) : ℝ) - 1) ≤ muGrid S := by
    have hnat : t ^ (5 * m) ≤ q * 2 ^ (c_eff + 1) := by
      have ht_pos_pow : 1 ≤ t ^ (5 * m) := Nat.one_le_pow _ _ ht_pos
      let a := t ^ (5 * m) - 1
      let b := 2 ^ (c_eff + 1)
      have hb : 0 < b := Nat.pow_pos (by decide : 0 < 2)
      have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have hmod : a % b < b := Nat.mod_lt a hb
      have hq_eq : q * b = b * (a / b) + b := by
        change (a / b + 1) * b = b * (a / b) + b
        rw [add_mul, one_mul, Nat.mul_comm]
      change t ^ (5 * m) ≤ q * b
      omega
    have hreal : (t : ℝ) ^ (5 * m) ≤ (S.card : ℝ) * (2 : ℝ) ^ (c_eff + 1) := by
      rw [hS_card]; exact_mod_cast hnat
    unfold muGrid
    have hneg : (2 : ℝ) ^ (-((c_eff : Nat) : ℝ) - 1) = 1 / (2 : ℝ) ^ (c_eff + 1) := by
      rw [show (-((c_eff : Nat) : ℝ) - 1) = -((c_eff + 1 : Nat) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [hneg, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hc_pow_le_t : 2 ^ (c_eff + 1) ≤ t ^ (5 * m) := by
    have hlog_ge80 : (80 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 80)
        (by exact_mod_cast hn : (2 : ℝ) ^ 80 ≤ (n : ℝ))
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
    have hc_eff_ub : (c_eff : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 4 := by
      have h60 : ((60 * m : Nat) : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 4 := by
        have hm5 : (60 * (m : ℝ)) ≤ 12 * (n : ℝ) := by
          exact_mod_cast (by dsimp only [m]; omega : 60 * m ≤ 12 * n)
        push_cast; nlinarith
      dsimp only [c_eff]; rw [Nat.cast_max]; exact max_le hc h60
    have hlog_t : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (t : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hn_posR
        (by dsimp only [t]; exact_mod_cast (by omega : n ≤ 4 * n))
    have hexp_cmp : ((c_eff + 1 : Nat) : ℝ) ≤ ((5 * m : Nat) : ℝ) * Real.logb 2 (t : ℝ) := by
      have h5m_n : (n : ℝ) - 4 ≤ (5 * m : Nat) := by
        have : (n : ℝ) ≤ ((5 * m : Nat) : ℝ) + 4 := by
          dsimp only [m]; exact_mod_cast (by omega : n ≤ 5 * (n / 5) + 4)
        linarith
      have hn_sub : (n : ℝ) / 4 + 1 ≤ (n : ℝ) - 4 := by
        have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 16 ≤ 2 ^ 80) hn)
        linarith
      have h1_log : 1 ≤ Real.logb 2 (n : ℝ) := by linarith
      calc ((c_eff + 1 : Nat) : ℝ) = (c_eff : ℝ) + 1 := by push_cast; ring
        _ ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 4 + 1 := by linarith
        _ ≤ ((n : ℝ) / 4 + 1) * Real.logb 2 (n : ℝ) := by linarith
        _ ≤ ((5 * m : Nat) : ℝ) * Real.logb 2 (n : ℝ) :=
            mul_le_mul_of_nonneg_right (hn_sub.trans h5m_n) (by linarith)
        _ ≤ ((5 * m : Nat) : ℝ) * Real.logb 2 (t : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_t (Nat.cast_nonneg _)
    have hreal : (2 : ℝ) ^ (c_eff + 1 : Nat) ≤ (t : ℝ) ^ (5 * m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      have ht_eq : (t : ℝ) ^ ((5 * m : Nat) : ℝ) =
          (2 : ℝ) ^ (((5 * m : Nat) : ℝ) * Real.logb 2 (t : ℝ)) := by
        have hlog2t : (2 : ℝ) ^ Real.logb 2 (t : ℝ) = (t : ℝ) :=
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
        calc (t : ℝ) ^ ((5 * m : Nat) : ℝ)
            = ((2 : ℝ) ^ Real.logb 2 (t : ℝ)) ^ ((5 * m : Nat) : ℝ) := by rw [hlog2t]
          _ = (2 : ℝ) ^ (Real.logb 2 (t : ℝ) * ((5 * m : Nat) : ℝ)) := by
              rw [← Real.rpow_mul (by norm_num)]
          _ = (2 : ℝ) ^ (((5 * m : Nat) : ℝ) * Real.logb 2 (t : ℝ)) := by ring_nf
      rw [ht_eq]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_cmp
    exact_mod_cast hreal
  have hmu_ub : muGrid S ≤ (2 : ℝ) ^ (-(c_eff : ℝ)) := by
    have hnat : q * 2 ^ c_eff ≤ t ^ (5 * m) := by
      have hdiv : (t ^ (5 * m) - 1) / 2 ^ (c_eff + 1) * 2 ^ (c_eff + 1) ≤ t ^ (5 * m) :=
        (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
      have h1 : q * 2 ^ (c_eff + 1) ≤ 2 * t ^ (5 * m) := by
        calc q * 2 ^ (c_eff + 1) = (t ^ (5 * m) - 1) / 2 ^ (c_eff + 1) * 2 ^ (c_eff + 1) + 2 ^ (c_eff + 1) := by
              dsimp only [q]; ring
          _ ≤ t ^ (5 * m) + t ^ (5 * m) := Nat.add_le_add hdiv hc_pow_le_t
          _ = 2 * t ^ (5 * m) := by ring
      rw [pow_succ'] at h1; nlinarith
    have hreal : (S.card : ℝ) * (2 : ℝ) ^ c_eff ≤ (t : ℝ) ^ (5 * m) := by
      rw [hS_card]; exact_mod_cast hnat
    unfold muGrid; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_le_iff₀ (by positivity)]
    calc (S.card : ℝ) ≤ (t : ℝ) ^ (5 * m) / (2 : ℝ) ^ c_eff :=
          (le_div_iff₀ (by positivity)).mpr hreal
      _ = ((2 : ℝ) ^ c_eff)⁻¹ * (t : ℝ) ^ (5 * m) := by ring
  exact ⟨x_rem_star, S, hS_sub, hS_ne, hmu_lb, hmu_ub⟩

private theorem bool_bne_false_eq_true (b : Bool) : ((b != false) = true) = (b = true) := by
  cases b <;> rfl

private theorem probEvent_pi_bne_false {K : Nat} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (P : (Fin K → Seed) → Bool) :
    probEvent (unifProbDist (Fin K → Seed)) (fun ω => P ω = true) =
      probEvent (unifProbDist (Fin K → Seed)) (fun ω => (P ω != false) = true) := by
  unfold probEvent
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp only; simp only [bool_bne_false_eq_true]

private theorem probEvent_pi_marginal_maj_eq {M K : Nat} {Seed : Fin M → Type}
    [∀ R, Fintype (Seed R)] [∀ R, Nonempty (Seed R)]
    (f : ∀ R : Fin M, Fin K → Seed R → Bool) (R₀ : Fin M) :
    probEvent (unifProbDist ((R : Fin M) → (Fin K → Seed R)))
        (fun ω => majBool K (fun i => f R₀ i (ω R₀ i)) = true) =
      probEvent (unifProbDist (Fin K → Seed R₀))
        (fun ωR => majBool K (fun i => f R₀ i (ωR i)) = true) := by
  convert @probEvent_pi_marginal M (fun R => Fin K → Seed R) _ _ R₀
    (fun ωR => majBool K (fun i => f R₀ i (ωR i)) = true) _

private theorem probEvent_pi_marginal_maj_bne {M K : Nat} {Seed : Fin M → Type}
    [∀ R, Fintype (Seed R)] [∀ R, Nonempty (Seed R)]
    (f : ∀ R : Fin M, Fin K → Seed R → Bool) (R₀ : Fin M) :
    probEvent (unifProbDist ((R : Fin M) → (Fin K → Seed R)))
        (fun ω => majBool K (fun i => f R₀ i (ω R₀ i)) != true) =
      probEvent (unifProbDist (Fin K → Seed R₀))
        (fun ωR => majBool K (fun i => f R₀ i (ωR i)) != true) := by
  convert @probEvent_pi_marginal M (fun R => Fin K → Seed R) _ _ R₀
    (fun ωR => majBool K (fun i => f R₀ i (ωR i)) != true) _

private theorem st13_amp_eval_finish {r n n' c : Nat} (hn'R : st13R0 ≤ n')
    (Q_bob : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .bob r) (hQ_max : Q_bob.maxMsgBits ≤ c)
    (Seed : Fin (st13R0 - 1) → Type) [∀ R, Fintype (Seed R)] [∀ R, Nonempty (Seed R)]
    (embedX embedY : ∀ R : Fin (st13R0 - 1), GridVec (4 * n') n' → Seed R → GridVec (4 * n) n)
    (hSeed_branch_err : ∀ (u v : GridVec (4 * n') n') (R : Fin (st13R0 - 1)),
      (matchCountOn Finset.univ u v = 0 ∨ matchCountOn Finset.univ u v = R.val + 1) →
      probEvent (unifProbDist (Seed R))
        (fun sy => Q_bob.eval (embedX R u sy) (embedY R v sy) ≠ eeFn (4 * n') n' u v) ≤ 3 / 10) :
    ∃ (Q : RoundCommProtocol (GridVec (4 * n') n') (GridVec (4 * n') n') Bool .alice r),
      Q.maxMsgBits ≤ st13R0 * st13K0 * c ∧ eeUnifErr Q ≤ st13Eps0 := by
  classical
  have hn'1 : 1 ≤ n' := le_trans (by decide) hn'R
  have : NeZero (4 * n') := ⟨by omega⟩
  let BranchSeed := fun R : Fin (st13R0 - 1) => Fin st13K0 → Seed R
  let AllSeed := (R : Fin (st13R0 - 1)) → BranchSeed R
  have : ∀ R : Fin (st13R0 - 1), Nonempty (BranchSeed R) := fun R => ⟨fun _ => Classical.arbitrary (Seed R)⟩
  let agg : (Fin ((st13R0 - 1) * st13K0) → Bool) → Bool := fun res =>
    decide (∃ R : Fin (st13R0 - 1), majBool st13K0 (fun i : Fin st13K0 => res (finProdFinEquiv (R, i))) = true)
  let Q_alice : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r := Q_bob.swapPlayers
  have hQa_max : Q_alice.maxMsgBits ≤ c := (RoundCommProtocol.swapPlayers_maxMsgBits Q_bob).le.trans hQ_max
  have hQa_eval : ∀ v u, Q_alice.eval v u = Q_bob.eval u v := fun _ u => RoundCommProtocol.swapPlayers_eval Q_bob u _
  let Qfn : AllSeed → RoundCommProtocol (GridVec (4 * n') n') (GridVec (4 * n') n') Bool .alice r := fun ω =>
    (parallelCompose c ((st13R0 - 1) * st13K0) (fun _ => Q_alice) (fun _ => hQa_max) agg).pullback
      (fun v idx => let p := finProdFinEquiv.symm idx; embedY p.1 v (ω p.1 p.2))
      (fun u idx => let p := finProdFinEquiv.symm idx; embedX p.1 u (ω p.1 p.2))
  have hQ_eval : ∀ ω (v u : GridVec (4 * n') n'), (Qfn ω).eval v u = decide (∃ R : Fin (st13R0 - 1),
      majBool st13K0 (fun i : Fin st13K0 => Q_bob.eval (embedX R u (ω R i)) (embedY R v (ω R i))) = true) :=
    fun ω v u => by
      dsimp only [Qfn]; rw [RoundCommProtocol.pullback_eval, parallelCompose_eval]
      have heval : (fun idx : Fin ((st13R0 - 1) * st13K0) =>
          Q_alice.eval (let p := finProdFinEquiv.symm idx; embedY p.1 v (ω p.1 p.2))
            (let p := finProdFinEquiv.symm idx; embedX p.1 u (ω p.1 p.2))) = (fun idx =>
          let p := finProdFinEquiv.symm idx; Q_bob.eval (embedX p.1 u (ω p.1 p.2)) (embedY p.1 v (ω p.1 p.2))) := by
        funext idx; exact hQa_eval _ _
      rw [heval]; dsimp only [agg]; refine decide_eq_decide.mpr (exists_congr fun R => ?_)
      have hfin : (fun i : Fin st13K0 => let p := finProdFinEquiv.symm (finProdFinEquiv (R, i))
          Q_bob.eval (embedX p.1 u (ω p.1 p.2)) (embedY p.1 v (ω p.1 p.2))) =
          (fun i => Q_bob.eval (embedX R u (ω R i)) (embedY R v (ω R i))) := by
        funext i; rw [finProdFinEquiv.symm_apply_apply]
      rw [hfin]
  have hE_of : ∀ (u v : GridVec (4 * n') n') (R : Fin (st13R0 - 1))
      (hb : matchCountOn Finset.univ u v = 0 ∨ matchCountOn Finset.univ u v = R.val + 1) (b : Bool)
      (hee : eeFn (4 * n') n' u v = b) (_i : Fin st13K0),
      ((Finset.univ.filter fun sy : Seed R => Q_bob.eval (embedX R u sy) (embedY R v sy) != b).card : ℝ) /
        (Fintype.card (Seed R) : ℝ) ≤ 3 / 10 := fun u v R hb b hee _ => by
    have hpb := hSeed_branch_err u v R hb
    rw [probEvent_eq_expect_ite] at hpb; unfold expect unifProbDist at hpb; dsimp only at hpb
    rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, inv_mul_eq_div] at hpb
    exact le_trans (le_of_eq (by congr 1; congr 1; congr 1; ext sy; simp [hee])) hpb
  have hamp_uv : ∀ u v : GridVec (4 * n') n',
      probEvent (unifProbDist AllSeed) (fun ω => (Qfn ω).eval v u ≠ eeFn (4 * n') n' u v) ≤
        if st13R0 ≤ matchCountOn Finset.univ u v then (1 : ℝ) else st13Eps0 / 2 := fun u v => by
    split_ifs with hmatch_big
    · exact st13_probEvent_le_one _ _
    · by_cases h0 : matchCountOn Finset.univ u v = 0
      · have hee_eq : eeFn (4 * n') n' u v = false := by
          unfold eeFn; rw [decide_eq_false_iff_not]; intro ⟨j, hj⟩
          unfold matchCountOn at h0; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
          exact h0 (Finset.mem_univ j) hj
        have hbranch : ∀ R : Fin (st13R0 - 1), probEvent (unifProbDist (BranchSeed R)) (fun ωR =>
            majBool st13K0 (fun i : Fin st13K0 => Q_bob.eval (embedX R u (ωR i)) (embedY R v (ωR i))) = true) ≤
            Real.exp (-2 * ((1 : ℝ) / 2 - 3 / 10) ^ 2 * (st13K0 : ℝ)) := fun R =>
          (probEvent_pi_bne_false (K := st13K0) fun ωR =>
            majBool st13K0 (fun i => Q_bob.eval (embedX R u (ωR i)) (embedY R v (ωR i)))).trans_le
            (coin_maj_hoeffding_le (K := st13K0) false (fun _i (sy : Seed R) =>
              Q_bob.eval (embedX R u sy) (embedY R v sy)) (by norm_num) (by norm_num)
              (hE_of u v R (Or.inl h0) false hee_eq))
        have hsub : probEvent (unifProbDist AllSeed) (fun ω => (Qfn ω).eval v u ≠ eeFn (4 * n') n' u v) ≤
            probEvent (unifProbDist AllSeed) (fun ω => ∃ R : Fin (st13R0 - 1),
              majBool st13K0 (fun i => Q_bob.eval (embedX R u (ω R i)) (embedY R v (ω R i))) = true) :=
          st13_probEvent_mono _ fun ω hω => by
            rw [hQ_eval, hee_eq] at hω; exact decide_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hω)
        calc probEvent (unifProbDist AllSeed) (fun ω => (Qfn ω).eval v u ≠ eeFn (4 * n') n' u v)
            ≤ ∑ R : Fin (st13R0 - 1), probEvent (unifProbDist AllSeed) (fun ω : AllSeed =>
                majBool st13K0 (fun i => Q_bob.eval (embedX R u (ω R i)) (embedY R v (ω R i))) = true) :=
                hsub.trans (probEvent_exists_fin_le (unifProbDist AllSeed) _)
          _ = ∑ R : Fin (st13R0 - 1), probEvent (unifProbDist (BranchSeed R)) (fun ωR : BranchSeed R =>
                majBool st13K0 (fun i => Q_bob.eval (embedX R u (ωR i)) (embedY R v (ωR i))) = true) :=
                Finset.sum_congr rfl fun R _ =>
                  probEvent_pi_marginal_maj_eq (fun R i sy => Q_bob.eval (embedX R u sy) (embedY R v sy)) R
          _ ≤ ∑ _R : Fin (st13R0 - 1), Real.exp (-2 * ((1 : ℝ) / 2 - 3 / 10) ^ 2 * (st13K0 : ℝ)) :=
                Finset.sum_le_sum fun R _ => hbranch R
          _ ≤ st13Eps0 / 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact st13_hoeffding_k0
      · have hpos : 1 ≤ matchCountOn Finset.univ u v := Nat.pos_of_ne_zero h0
        let R_star : Fin (st13R0 - 1) := ⟨matchCountOn Finset.univ u v - 1, by omega⟩
        have hR_val : R_star.val + 1 = matchCountOn Finset.univ u v := by dsimp only [R_star]; omega
        have hee_eq : eeFn (4 * n') n' u v = true := by
          unfold eeFn; rw [decide_eq_true_eq]; obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        have hcoin := coin_maj_hoeffding_le (K := st13K0) true
          (fun _i (sy : Seed R_star) => Q_bob.eval (embedX R_star u sy) (embedY R_star v sy))
          (by norm_num) (by norm_num) (hE_of u v R_star (Or.inr hR_val.symm) true hee_eq)
        have hsub : probEvent (unifProbDist AllSeed) (fun ω => (Qfn ω).eval v u ≠ eeFn (4 * n') n' u v) ≤
            probEvent (unifProbDist AllSeed) (fun ω : AllSeed =>
              majBool st13K0 (fun i => Q_bob.eval (embedX R_star u (ω R_star i)) (embedY R_star v (ω R_star i))) !=
                true) :=
          st13_probEvent_mono _ fun ω hω => by
            rw [hQ_eval, hee_eq] at hω
            have hfalse := Bool.eq_false_iff.mpr hω
            simpa using fun ht => (decide_eq_false_iff_not.mp hfalse) ⟨R_star, ht⟩
        have h1_le : (1 : ℝ) ≤ ((st13R0 - 1 : Nat) : ℝ) := by exact_mod_cast (by decide : 1 ≤ st13R0 - 1)
        have hle_exp : Real.exp (-2 * ((1 : ℝ) / 2 - 3 / 10) ^ 2 * (st13K0 : ℝ)) ≤ st13Eps0 / 2 := by
          calc Real.exp (-2 * ((1 : ℝ) / 2 - 3 / 10) ^ 2 * (st13K0 : ℝ))
              ≤ 1 * Real.exp (-2 * ((1 : ℝ) / 2 - 3 / 10) ^ 2 * (st13K0 : ℝ)) := by ring_nf; rfl
            _ ≤ ((st13R0 - 1 : Nat) : ℝ) * Real.exp (-2 * ((1 : ℝ) / 2 - 3 / 10) ^ 2 * (st13K0 : ℝ)) :=
                mul_le_mul_of_nonneg_right h1_le (Real.exp_pos _).le
            _ ≤ st13Eps0 / 2 := st13_hoeffding_k0
        exact ((hsub.trans (le_of_eq (probEvent_pi_marginal_maj_bne
          (fun R i sy => Q_bob.eval (embedX R u sy) (embedY R v sy)) R_star))).trans hcoin).trans hle_exp
  have hsum_avg : (∑ ω : AllSeed, (unifDist : AllSeed → ℝ) ω * eeUnifErr (Qfn ω)) ≤ st13Eps0 := by
    have htn_pos : (0 : ℝ) < (((4 * n' : Nat) : ℝ) ^ n' * ((4 * n' : Nat) : ℝ) ^ n') := by positivity
    have hswap : (∑ ω : AllSeed, (unifDist : AllSeed → ℝ) ω * eeUnifErr (Qfn ω)) =
        (∑ uv : GridVec (4 * n') n' × GridVec (4 * n') n',
          probEvent (unifProbDist AllSeed) (fun ω => (Qfn ω).eval uv.2 uv.1 ≠ eeFn (4 * n') n' uv.1 uv.2)) /
          (((4 * n' : Nat) : ℝ) ^ n' * ((4 * n' : Nat) : ℝ) ^ n') := by
      have hLHS : ∀ ω : AllSeed, (unifDist : AllSeed → ℝ) ω * eeUnifErr (Qfn ω) =
          ∑ uv : GridVec (4 * n') n' × GridVec (4 * n') n',
            if (Qfn ω).eval uv.2 uv.1 ≠ eeFn (4 * n') n' uv.1 uv.2 then
              (unifDist : AllSeed → ℝ) ω / (((4 * n' : Nat) : ℝ) ^ n' * ((4 * n' : Nat) : ℝ) ^ n') else 0 :=
        fun ω => by
          unfold eeUnifErr eeUnifErrAny
          have heq_swap : (Finset.univ.filter fun vu : GridVec (4 * n') n' × GridVec (4 * n') n' =>
              (Qfn ω).eval vu.1 vu.2 ≠ eeFn (4 * n') n' vu.1 vu.2).card =
              (Finset.univ.filter fun uv : GridVec (4 * n') n' × GridVec (4 * n') n' =>
                (Qfn ω).eval uv.2 uv.1 ≠ eeFn (4 * n') n' uv.1 uv.2).card :=
            Finset.card_bij (fun vu _ => (vu.2, vu.1))
              (fun vu h => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
                rwa [eeFn_symm (4 * n') n' vu.2 vu.1])
              (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
              (fun uv h => ⟨(uv.2, uv.1), by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
                rwa [eeFn_symm (4 * n') n' uv.2 uv.1], Prod.ext rfl rfl⟩)
          rw [heq_swap, Finset.card_filter, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun uv _ => ?_; split_ifs <;> [ring; simp]
      simp_rw [hLHS]; rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun uv _ => ?_
      unfold probEvent unifProbDist unifDist; dsimp only; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> [ring; simp]
    rw [hswap, div_le_iff₀ htn_pos]
    have hsum_bound : (∑ uv : GridVec (4 * n') n' × GridVec (4 * n') n',
          probEvent (unifProbDist AllSeed) (fun ω => (Qfn ω).eval uv.2 uv.1 ≠ eeFn (4 * n') n' uv.1 uv.2)) ≤
        ((Finset.univ.filter fun uv : GridVec (4 * n') n' × GridVec (4 * n') n' =>
          st13R0 ≤ matchCountOn Finset.univ uv.1 uv.2).card : ℝ) +
        (st13Eps0 / 2) * (((4 * n' : Nat) : ℝ) ^ n' * ((4 * n' : Nat) : ℝ) ^ n') := by
      have hpt : ∀ uv : GridVec (4 * n') n' × GridVec (4 * n') n',
          probEvent (unifProbDist AllSeed) (fun ω => (Qfn ω).eval uv.2 uv.1 ≠ eeFn (4 * n') n' uv.1 uv.2) ≤
          (if st13R0 ≤ matchCountOn Finset.univ uv.1 uv.2 then (1 : ℝ) else 0) + st13Eps0 / 2 := fun uv => by
        have ha := hamp_uv uv.1 uv.2; split_ifs at ha ⊢ <;> linarith only [ha, st13Eps0_pos]
      calc _ ≤ ∑ uv : GridVec (4 * n') n' × GridVec (4 * n') n',
            ((if st13R0 ≤ matchCountOn Finset.univ uv.1 uv.2 then (1 : ℝ) else 0) + st13Eps0 / 2) :=
            Finset.sum_le_sum fun uv _ => hpt uv
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
    have htail := (match_count_ge_tail_prob (4 * n') n' st13R0 (by decide)).trans (st13_match_tail_le hn'R)
    rw [div_le_iff₀ htn_pos] at htail; linarith only [hsum_bound, htail]
  obtain ⟨ω0, hω0⟩ := exists_le_of_weighted_sum_le isDist_unifDist hsum_avg
  have hmax0 : (Qfn ω0).maxMsgBits ≤ st13R0 * st13K0 * c :=
    ((RoundCommProtocol.pullback_bounds _ _ _).1.trans_le
      (parallelCompose_maxMsgBits c ((st13R0 - 1) * st13K0) _ _ _)).trans
      (Nat.mul_le_mul_right c (Nat.mul_le_mul_right st13K0 (by omega)))
  exact ⟨Qfn ω0, hmax0, hω0⟩

private theorem st13_elim_row_and_branch_err {r n n' k M c : Nat}
    (hm1 : 1 ≤ n / 5) (h20m : 20 * (n / 5) ≤ 4 * n)
    (hk1 : 1 ≤ k) (hk2 : 2 ≤ k) (hM1 : 1 ≤ M) (hMm : M ≤ n / 5)
    (hM1448 : 1448 ≤ M) (h80M : 80 * M ≤ k) (hk81 : k ≤ 81 * M) (hn'R : st13R0 ≤ n')
    (hM_log : 100 * Real.log (5 * ((n / 5 : Nat) : ℝ)) ≤ (M : ℝ))
    (hrep_fn : ∀ R : Nat, 1 ≤ R → R < st13R0 →
      let m_rep := (10 * (n / 5)) / (R * M)
      1 ≤ m_rep ∧ m_rep * n' ≤ n / 5 ∧
        99 * (n / 5) ≤ 10 * (m_rep * R * M) ∧ m_rep * R * M ≤ 10 * (n / 5))
    (P : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice (r + 1))
    (S_full : Finset (GridVec (4 * n) n))
    (Q_bob : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .bob r)
    (hQ_max : Q_bob.maxMsgBits ≤ c)
    (hSfull_prop : ∀ x ∈ S_full,
      (∀ y, P.eval x y = Q_bob.eval x y) ∧ eeRowErr P x ≤ 2 * st13Eps0)
    (x_rem_star : GridVec (4 * n) (n % 5))
    (S : Finset (GridVec (4 * n) (5 * (n / 5))))
    {hnm0 : 5 * (n / 5) + n % 5 = n}
    (hS_sub : ∀ x ∈ S, vecJoin hnm0 x x_rem_star ∈ S_full)
    (T : Finset (GridVec (4 * n) (5 * (n / 5)))) (x_e : GridVec (4 * n) (5 * (n / 5)))
    (I : Finset (Fin (5 * (n / 5))))
    (hT_sub : T ⊆ S) (hT_card : T.card = k ^ (n / 5)) (hx_e_mem : x_e ∈ S) (hx_e_not : x_e ∉ T)
    (hI_card : I.card = n / 5)
    [Nonempty (Fin (4 * n))]
    (hiso1 : probEvent (unifProbDist (GridVec (4 * n) (5 * (n / 5)))) (fun x =>
      (ballI I M x ∩ T).card = 0) ≤ (5 : ℝ) ^ (-(M : ℝ)))
    (hiso2 : (((n / 5 : Nat) : ℝ) - (M : ℝ)) * Real.logb 2 (k : ℝ) -
        ((5 * (n / 5) : Nat) : ℝ) * Real.logb 2 (k : ℝ) / (5 : ℝ) ^ (M : ℝ) ≤
      expect (unifProbDist (GridVec (4 * n) (5 * (n / 5))))
        (fun x => logZero (ballI I M x ∩ T).card)) :
    ∃ (Q : RoundCommProtocol (GridVec (4 * n') n') (GridVec (4 * n') n') Bool .alice r),
      Q.maxMsgBits ≤ st13R0 * st13K0 * c ∧ eeUnifErr Q ≤ st13Eps0 := by
  classical
  let t := 4 * n; let m := n / 5; let rem := n % 5
  have hnm : 5 * m + rem = n := hnm0
  have ht_pos : 0 < t := by dsimp only [t]; omega
  have : NeZero t := ⟨ht_pos.ne'⟩
  have : NeZero (4 * n) := ⟨ht_pos.ne'⟩
  have : Nonempty (Fin t) := ⟨⟨0, ht_pos⟩⟩
  let t' := 4 * n'
  have ht'1 : 1 ≤ t' := by dsimp only [t']; have : 1 ≤ n' := le_trans (by decide) hn'R; omega
  have : NeZero t' := ⟨by omega⟩
  let S_all := Finset.univ.filter fun x : GridVec t (5 * m) => vecJoin hnm x x_rem_star ∈ S_full
  have hS_sub' : S ⊆ S_all := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_sub x hx⟩
  let ctxFn : Fin (st13R0 - 1) → EmbedCtx := fun R =>
    let Rval := R.val + 1
    let m_rep := (10 * m) / (Rval * M)
    have hrepR := hrep_fn Rval (by omega) (by omega)
    { t := t, m := m, k := k, M := M, R := Rval, m_rep := m_rep, n' := n', t' := t',
      hm := hm1, ht := h20m, ht' := ht'1, hk1 := hk1, hM1 := hM1, hMm := hMm,
      hR1 := by omega, hn'1 := by omega, hRn' := le_trans (by dsimp only [Rval]; omega) hn'R,
      hm_rep1 := hrepR.1, hrep_le := hrepR.2.1,
      T := T, x_e := x_e, I := I, hI := hI_card, hT_card := hT_card, hx_e := hx_e_not }
  have (R : Fin (st13R0 - 1)) : Nonempty (EmbedRawSeed (ctxFn R)) :=
    EmbedCtx.instNonemptyRaw (ctxFn R)
  let Y_rem_good := { y_rem : GridVec t rem // ∀ i : Fin rem, y_rem i ≠ x_rem_star i }
  have hYrem_all := st13_yrem_good_card (by dsimp only [t]; omega : 100 * rem ≤ t)
    (by dsimp only [t]; omega) x_rem_star
  have : Nonempty Y_rem_good := hYrem_all.1
  have hYrem_card : 99 * Fintype.card (GridVec t rem) ≤ 100 * Fintype.card Y_rem_good :=
    hYrem_all.2
  have hx'_row : ∀ x' ∈ S_all,
      ((Finset.univ.filter fun p : GridVec t (5 * m) × Y_rem_good =>
          Q_bob.eval (vecJoin hnm x' x_rem_star) (vecJoin hnm p.1 p.2.1) ≠ eeFn t (5 * m) x' p.1).card : ℝ) /
        ((t : ℝ) ^ (5 * m) * (Fintype.card Y_rem_good : ℝ)) ≤ 3 * st13Eps0 := by
    intro x' hx'
    have hx_full : vecJoin hnm x' x_rem_star ∈ S_full := (Finset.mem_filter.mp hx').2
    have hP_eval := (hSfull_prop _ hx_full).1
    have hP_row := (hSfull_prop _ hx_full).2
    have hcard_inj : (Finset.univ.filter fun p : GridVec t (5 * m) × Y_rem_good =>
          Q_bob.eval (vecJoin hnm x' x_rem_star) (vecJoin hnm p.1 p.2.1) ≠ eeFn t (5 * m) x' p.1).card ≤
        (Finset.univ.filter fun y_full : GridVec t n =>
          P.eval (vecJoin hnm x' x_rem_star) y_full ≠ eeFn t n (vecJoin hnm x' x_rem_star) y_full).card := by
      refine Finset.card_le_card_of_injOn (fun p => vecJoin hnm p.1 p.2.1)
        (fun p hp => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [hP_eval, eeFn_vecJoin_disj hnm x' p.1 x_rem_star p.2.1 p.2.2]; exact hp)
        (fun p₁ _ p₂ _ heq => Prod.ext (by
          have := congrArg (vecHead hnm) heq; rwa [vecHead_join, vecHead_join] at this)
          (Subtype.ext (by
            have := congrArg (vecTail hnm) heq; rwa [vecTail_join, vecTail_join] at this)))
    have hrow_card : ((Finset.univ.filter fun y_full : GridVec t n =>
          P.eval (vecJoin hnm x' x_rem_star) y_full ≠
            eeFn t n (vecJoin hnm x' x_rem_star) y_full).card : ℝ) ≤ 2 * st13Eps0 * (t : ℝ) ^ n := by
      unfold eeRowErr at hP_row; rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ n)] at hP_row
    have h99_real : (99 : ℝ) * (t : ℝ) ^ n ≤ 100 * ((t : ℝ) ^ (5 * m) * (Fintype.card Y_rem_good : ℝ)) := by
      have hcard_yrem : (99 * (t ^ rem) : Nat) ≤ 100 * Fintype.card Y_rem_good := by
        simpa only [Fintype.card_fun, Fintype.card_fin] using hYrem_card
      have ht_split : (t : ℝ) ^ n = (t : ℝ) ^ (5 * m) * (t : ℝ) ^ rem := by rw [← pow_add, hnm]
      rw [ht_split]
      have h99r : (99 : ℝ) * ((t : ℝ) ^ rem) ≤ 100 * (Fintype.card Y_rem_good : ℝ) := by
        exact_mod_cast hcard_yrem
      have htm_nn : (0 : ℝ) ≤ (t : ℝ) ^ (5 * m) := by positivity
      nlinarith only [h99r, htm_nn]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ (5 * m) * (Fintype.card Y_rem_good : ℝ))]
    have hc_le : ((Finset.univ.filter fun p : GridVec t (5 * m) × Y_rem_good =>
          Q_bob.eval (vecJoin hnm x' x_rem_star) (vecJoin hnm p.1 p.2.1) ≠ eeFn t (5 * m) x' p.1).card : ℝ) ≤
        2 * st13Eps0 * (t : ℝ) ^ n := le_trans (by exact_mod_cast hcard_inj) hrow_card
    nlinarith only [hc_le, h99_real, st13Eps0_pos]
  let errQ : GridVec t (5 * m) → GridVec t (5 * m) → Y_rem_good → Prop := fun x' y yr =>
    Q_bob.eval (vecJoin hnm x' x_rem_star) (vecJoin hnm y yr.1) ≠ eeFn t (5 * m) x' y
  have hSeed_branch_err : ∀ (u v : GridVec t' n') (R : Fin (st13R0 - 1)),
      (matchCountOn Finset.univ u v = 0 ∨ matchCountOn Finset.univ u v = R.val + 1) →
      probEvent (unifProbDist (EmbedRawSeed (ctxFn R) × Y_rem_good)) (fun sy =>
        Q_bob.eval (vecJoin hnm ((ctxFn R).embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2) x_rem_star)
          (vecJoin hnm ((ctxFn R).embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) sy.2.1) ≠ eeFn t' n' u v) ≤
        3 / 10 := fun u v R hmatch => by
    have hrepR := hrep_fn (R.val + 1) (by omega) (by omega)
    exact st13_branch_err_bound (ctxFn R) hnm x_rem_star Q_bob Y_rem_good (·.1) errQ
      (fun _ _ _ => Iff.rfl) u v
      (fun s => by
        have hm_tx := ((ctxFn R).sampleNx_mem ((ctxFn R).embedX u s.1 s.2.1 s.2.2.1) s.2.2.2.2).1
        have hSall : (ctxFn R).embedX' u s.1 s.2.1 s.2.2.1 s.2.2.2.2 ∈ S_all := by
          rcases Finset.mem_insert.mp hm_tx with hxe | hT
          · rw [EmbedCtx.embedX', hxe]; exact hS_sub' hx_e_mem
          · exact hS_sub' (hT_sub hT)
        exact hx'_row _ hSall)
      (fun x' rN => by
        have hmem := ((ctxFn R).sampleNx_mem x' rN).1
        have hSall : (ctxFn R).sampleNx x' rN ∈ S_all := by
          rcases Finset.mem_insert.mp hmem with hxe | hT
          · rw [hxe]; exact hS_sub' hx_e_mem
          · exact hS_sub' (hT_sub hT)
        exact hx'_row _ hSall)
      hk2 hM1448 h80M hk81 hrepR.2.2.1 hrepR.2.2.2 hM_log hiso1 hiso2 hmatch
  have : ∀ R : Fin (st13R0 - 1), Nonempty (EmbedRawSeed (ctxFn R)) :=
    fun R => EmbedCtx.instNonemptyRaw (ctxFn R)
  exact st13_amp_eval_finish hn'R Q_bob hQ_max
    (fun R => EmbedRawSeed (ctxFn R) × Y_rem_good)
    (fun R u sy => vecJoin hnm ((ctxFn R).embedX' u sy.1.1 sy.1.2.1 sy.1.2.2.1 sy.1.2.2.2.2) x_rem_star)
    (fun R v sy => vecJoin hnm ((ctxFn R).embedY v sy.1.1 sy.1.2.1 sy.1.2.2.2.1) sy.2.1)
    hSeed_branch_err

private theorem finset_inter_dec_irrel {α : Type*} (d₁ d₂ : DecidableEq α) (A B : Finset α) :
    @Inter.inter (Finset α) (@Finset.instInter α d₁) A B =
      @Inter.inter (Finset α) (@Finset.instInter α d₂) A B := by
  ext x; simp only [Finset.mem_inter]

private theorem st13_theorem3_with_params {t m k M : Nat} [NeZero t] (hm : 1 ≤ m) (hk2 : 2 ≤ k)
    (S : Finset (GridVec t (5 * m))) (hS : S.Nonempty) (hk1 : 1 ≤ k)
    (hk_def : k = Nat.floor ((t / 2 : ℝ) * (muGrid S) ^ (5 / (4 * ((5 * m : Nat) : ℝ)))))
    (hM_def : M = (5 * m * k) / (20 * t)) :
    ∃ (T : Finset (GridVec t (5 * m))) (x_e : GridVec t (5 * m)) (I : Finset (Fin (5 * m))),
      T ⊆ S ∧ T.card = k ^ m ∧ x_e ∈ S ∧ x_e ∉ T ∧ I.card = m ∧
      probEvent (unifProbDist (GridVec t (5 * m))) (fun x => (ballI I M x ∩ T).card = 0) ≤
        (5 : ℝ) ^ (-(M : ℝ)) ∧
      (((m : ℝ) - (M : ℝ)) * Real.logb 2 (k : ℝ) -
          ((5 * m : Nat) : ℝ) * Real.logb 2 (k : ℝ) / (5 : ℝ) ^ (M : ℝ) ≤
        expect (unifProbDist (GridVec t (5 * m))) (fun x => logZero (ballI I M x ∩ T).card)) := by
  have hk1' : 1 ≤ Nat.floor ((t / 2 : ℝ) * (muGrid S) ^ (5 / (4 * ((5 * m : Nat) : ℝ)))) :=
    hk_def ▸ hk1
  obtain ⟨T, x_e, I, h1, h2, h3, h4, h5, h6, h7⟩ := st13_theorem3_isoperimetry hm S hS hk1'
  rw [← hk_def] at h2 h6 h7
  rw [← hM_def] at h6 h7
  have h6' : probEvent (unifProbDist (GridVec t (5 * m))) (fun x => (ballI I M x ∩ T).card = 0) ≤
      (5 : ℝ) ^ (-(M : ℝ)) := by
    refine le_trans (le_of_eq ?_) h6
    unfold probEvent; refine Finset.sum_congr rfl fun x _ => ?_
    exact congrArg (fun c : Nat => if c = 0 then (unifProbDist (GridVec t (5 * m))).p x else 0)
      (congrArg Finset.card (finset_inter_dec_irrel inferInstance _ (ballI I M x) T))
  have h7' : ((m : ℝ) - (M : ℝ)) * Real.logb 2 (k : ℝ) -
      ((5 * m : Nat) : ℝ) * Real.logb 2 (k : ℝ) / (5 : ℝ) ^ (M : ℝ) ≤
      expect (unifProbDist (GridVec t (5 * m))) (fun x => logZero (ballI I M x ∩ T).card) := by
    refine le_trans (h7 hk2) (le_of_eq ?_)
    unfold expect; refine Finset.sum_congr rfl fun x _ => ?_
    exact congrArg (fun c : Nat => (unifProbDist (GridVec t (5 * m))).p x * logZero c)
      (congrArg Finset.card (finset_inter_dec_irrel _ inferInstance (ballI I M x) T))
  exact ⟨T, x_e, I, h1, h2, h3, h4, h5, h6', h7'⟩

/-- **`ST13` Lemma 11 (`lem:round-elim`, Exists-Equal Round Elimination):**
Any deterministic `(r + 1)`-round (`1 ≤ r`) Alice-first protocol `P` for `EE_n` (`n ≥ 2^80`, `t = 4n`)
with `P.maxMsgBits ≤ c ≤ (n * log₂ n) / 4` and `eeUnifErr P ≤ st13Eps0` yields `n' ≥ st13R0`
(`n' ≥ (n / 2^10) * 2^{-c_eff / (4 * (n / 5))}`, `c_eff = max c (60 * (n / 5))`) and an `r`-round
Alice-first deterministic protocol `Q` for `EE_{n'}` with `Q.maxMsgBits ≤ (st13R0 * st13K0) * c`
and `eeUnifErr Q ≤ st13Eps0`. -/
theorem st13_lemma11_round_elim {r n c : Nat} (_hr : 1 ≤ r) (hn : 2 ^ 80 ≤ n)
    (hc : (c : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 4)
    (P : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice (r + 1))
    (hmax : P.maxMsgBits ≤ c) (herr : eeUnifErr P ≤ st13Eps0) :
    ∃ (n' : Nat) (Q : RoundCommProtocol (GridVec (4 * n') n') (GridVec (4 * n') n') Bool .alice r),
      st13R0 ≤ n' ∧
      (n : ℝ) / 2 ^ 10 *
        (2 : ℝ) ^ (-(((max c (60 * (n / 5)) : Nat) : ℝ) / (4 * ((n / 5 : Nat) : ℝ)))) ≤ (n' : ℝ) ∧
      Q.maxMsgBits ≤ st13R0 * st13K0 * c ∧
      eeUnifErr Q ≤ st13Eps0 := by
  have ht_pos : 0 < 4 * n := by omega
  have : NeZero (4 * n) := ⟨ht_pos.ne'⟩
  have : Nonempty (Fin (4 * n)) := ⟨⟨0, ht_pos⟩⟩
  have hm1 : 1 ≤ n / 5 := by omega
  have h20m : 20 * (n / 5) ≤ 4 * n := by omega
  obtain ⟨S_full, Q_bob, _, hQ_max, hSfull_card, hSfull_prop⟩ :=
    st13_lemma2_determine_s (t := 4 * n) (n := n) (r := r + 1) (by omega) P c hmax st13Eps0_pos.le herr
  obtain ⟨x_rem_star, S, hS_sub, hS_ne, hmu_lb, hmu_ub⟩ :=
    st13_pick_level_set hn hc S_full hSfull_card
  obtain ⟨k, hk_def⟩ :
      ∃ k, k = Nat.floor (((4 * n : Nat) / 2 : ℝ) * (muGrid S) ^ (5 / (4 * ((5 * (n / 5) : Nat) : ℝ)))) :=
    ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = (5 * (n / 5) * k) / (20 * (4 * n)) := ⟨_, rfl⟩
  obtain ⟨n', hn'_def⟩ : ∃ n', n' = M / 10 := ⟨_, rfl⟩
  have hq_nn : 0 ≤ muGrid S := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hpb := st13_iso_param_bounds hn hc hq_nn hmu_lb hmu_ub hk_def hM_def hn'_def
  rcases hpb with ⟨hk1, hk2, hM1, hMm, hM1448, h80M, hk81, hM_log, hn'R, hrep_fn, hn'_pow⟩
  obtain ⟨T, x_e, I, hT_sub, hT_card_raw, hx_e_mem, hx_e_not, hI_card, hiso1_raw, hiso2⟩ :=
    st13_theorem3_with_params hm1 hk2 S hS_ne hk1 hk_def hM_def
  obtain ⟨Q, hQmax0, hQerr0⟩ := st13_elim_row_and_branch_err (r := r) (n := n) (n' := n')
    (k := k) (M := M) (c := c) hm1 h20m hk1 hk2 hM1 hMm hM1448 h80M hk81
    hn'R hM_log hrep_fn P S_full Q_bob hQ_max hSfull_prop x_rem_star S
    (hnm0 := by omega) (fun x hx => (Finset.mem_filter.mp (hS_sub hx)).2)
    T x_e I hT_sub hT_card_raw hx_e_mem hx_e_not hI_card hiso1_raw hiso2
  exact ⟨n', Q, hn'R, hn'_pow, hQmax0, hQerr0⟩

end RoundEliminationLemma

/-! ## Section 5: Main `Ω(n log^(r) n)` Lower Bounds (`Theorems 5 & 4`, `Corollary 1`) -/

section RoundEliminationMainTheorems

private theorem st13_logb2_le_self {y : ℝ} (hy : 0 < y) : Real.logb 2 y ≤ y := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have h8 : Real.exp 2 < (2 : ℝ) ^ 3 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hle := Real.log_lt_log (Real.exp_pos 2) h8
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hle; linarith only [hle]
  have hexp_inv : (Real.exp 1)⁻¹ ≤ Real.log 2 :=
    ((inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith only [Real.exp_one_gt_d9])).trans
      (by norm_num : (2 : ℝ)⁻¹ ≤ 2 / 3)).trans hlog2_ge
  have hlog_log2 : -(1 : ℝ) ≤ Real.log (Real.log 2) := by
    calc -(1 : ℝ) = Real.log ((Real.exp 1)⁻¹) := by rw [Real.log_inv, Real.log_exp]
      _ ≤ Real.log (Real.log 2) := Real.log_le_log (inv_pos.mpr (Real.exp_pos 1)) hexp_inv
  have hsub := Real.log_le_sub_one_of_pos (mul_pos hy hlog2_pos)
  rw [Real.log_mul hy.ne' hlog2_pos.ne'] at hsub
  unfold Real.logb; exact (div_le_iff₀ hlog2_pos).mpr (by linarith only [hlog_log2, hsub])

private theorem st13_self_le_two_rpow {y : ℝ} (hy : 0 < y) : y ≤ (2 : ℝ) ^ y := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := (div_le_iff₀ hlog2_pos).mp (by simpa [Real.logb] using st13_logb2_le_self hy)
  rw [mul_comm y (Real.log 2)] at hlog
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log hy, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp

private theorem st13_logIter_le_logb2 : ∀ {k : Nat}, 1 ≤ k → ∀ {x : ℝ},
    (∀ j < k, 0 < logIter j x) → logIter k x ≤ Real.logb 2 x
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, _, _ => le_rfl
  | k + 2, _, x, hpos =>
      (st13_logb2_le_self (hpos (k + 1) (Nat.lt_succ_self (k + 1)))).trans
        (st13_logIter_le_logb2 (k := k + 1) (by omega) fun j hj => hpos j (Nat.lt_succ_of_lt hj))

private theorem st13_expIterR_add (r k : Nat) (a : ℝ) : expIterR (r + k) a = expIterR r (expIterR k a) := by
  induction r with
  | zero => simp [expIterR]
  | succ r ih =>
      rw [Nat.succ_add]; change (2 : ℝ) ^ expIterR (r + k) a = (2 : ℝ) ^ expIterR r (expIterR k a); rw [ih]

private theorem st13_expIterR_succ_arg (k : Nat) (x : ℝ) : expIterR (k + 1) x = expIterR k ((2 : ℝ) ^ x) :=
  st13_expIterR_add k 1 x

private theorem st13_expIterN_two_mono_left {a b : Nat} (hab : a ≤ b) : expIterN a 2 ≤ expIterN b 2 := by
  induction hab with | refl => exact le_rfl | step _ ih => exact ih.trans (expIterN_two_ge _).2.le

private theorem st13_expIterN_succ_two (r : Nat) : expIterN (r + 1) 2 = 2 ^ expIterN r 2 := rfl

private theorem st13_expIterN4_ge_65537 : (65537 : ℝ) ≤ (expIterN 4 2 : ℝ) := by
  have h3 : expIterN 3 2 = 65536 := by decide
  have h17 : 17 ≤ expIterN 3 2 := by rw [h3]; decide
  have hpow : 2 ^ 17 ≤ expIterN 4 2 := by
    rw [st13_expIterN_succ_two 3]; exact Nat.pow_le_pow_right (by decide) h17
  have h217 : 65537 ≤ 2 ^ 17 := by decide
  exact_mod_cast h217.trans hpow

private theorem st13_expIterN4_le_two_rpow {y : ℝ} (hy : 65536 ≤ y) :
    (expIterN 4 2 : ℝ) ≤ (2 : ℝ) ^ y := by
  have h3 : expIterN 3 2 = 65536 := by decide
  have hpow : (expIterN 4 2 : ℝ) = (2 : ℝ) ^ ((65536 : Nat) : ℝ) := by
    rw [st13_expIterN_succ_two 3, h3, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  rw [hpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using hy)

private theorem st13_expIterR_ge_arg (k : Nat) {a : ℝ} (ha : 0 < a) : a ≤ expIterR k a := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (st13_self_le_two_rpow (expIterR_pos (Or.inr ha)))

private theorem st13_expIterR_sq_le : ∀ (k : Nat), 1 ≤ k → ∀ {a : ℝ}, 2 ≤ a →
    (expIterR k a) ^ 2 ≤ expIterR k (2 * a)
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, a, _ => by
      change ((2 : ℝ) ^ a) ^ 2 ≤ (2 : ℝ) ^ (2 * a)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; simp [mul_comm]
  | k + 2, _, a, ha => by
      have h2_le : (2 : ℝ) ≤ expIterR (k + 1) a := by
        have h2a := st13_expIterR_ge_arg (k + 1) (by linarith only [ha] : 0 < a); linarith only [ha, h2a]
      change ((2 : ℝ) ^ expIterR (k + 1) a) ^ 2 ≤ (2 : ℝ) ^ expIterR (k + 1) (2 * a)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm _ (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((by nlinarith only [h2_le] : 2 * expIterR (k + 1) a ≤ (expIterR (k + 1) a) ^ 2).trans
          (st13_expIterR_sq_le (k + 1) (by omega) ha))

private theorem st13_u_le_pow_u_div_8 {u : ℝ} (hu : 16 ≤ u) : u ≤ (2 : ℝ) ^ (4 + u / 8) := by
  let z : Nat := Nat.floor (u / 8)
  have hz2 : 2 ≤ z := Nat.le_floor (by norm_num; linarith only [hu])
  have hz_lt : u / 8 < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hz_le : (z : ℝ) ≤ u / 8 := Nat.floor_le (by linarith only [hu])
  have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
  have h2 : (16 : ℝ) * (z : ℝ) < (2 : ℝ) ^ (4 + z) := by
    rw [pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast (Nat.lt_two_pow_self : z < 2 ^ z)) (by norm_num)
  have h3 : (2 : ℝ) ^ (4 + z) ≤ (2 : ℝ) ^ (4 + u / 8) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hz_le])
  linarith only [(by linarith only [hz_lt, hzR] : u < 16 * (z : ℝ)), h2, h3]

/-- **`ST13` Theorem 5 (Deterministic `r`-Round `EE_n` Lower Bound `Ω(n log^(r) n)`):**
For every `1 ≤ r` with `r + 5 ≤ logStarN n` (`t = 4 * n`), any `r`-round Alice-first
deterministic protocol `P` for `EE_n` with `P.maxMsgBits ≤ c` and `eeUnifErr P ≤ st13Eps0`
satisfies `(n / 100) * log^(r) n ≤ c`. -/
theorem st13_theorem5_det_lb : ∀ (r n c : Nat), 1 ≤ r → r + 5 ≤ logStarN n →
    ∀ (P : RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r),
      P.maxMsgBits ≤ c → eeUnifErr P ≤ st13Eps0 →
      (n : ℝ) / 100 * logIter r (n : ℝ) ≤ (c : ℝ)
  | 0, _, _, hr, _, _, _, _ => absurd hr (by omega)
  | 1, n, c, _, hls, P, hmax, herr => by
      have hexp5 : expIterN 5 2 ≤ n := expIterN_le_of_le_logStarN (n := n) (r := 6) (by decide) (by omega)
      have h3 : expIterN 3 2 = 65536 := by decide
      have h80_3 : 80 ≤ expIterN 3 2 := by rw [h3]; decide
      have hn80_4 : 2 ^ 80 ≤ expIterN 4 2 := by
        rw [st13_expIterN_succ_two 3]; exact Nat.pow_le_pow_right (by decide) h80_3
      have hn80 : 2 ^ 80 ≤ n := le_trans hn80_4 (le_trans (st13_expIterN_two_mono_left (by decide)) hexp5)
      have herr56 : eeUnifErr P ≤ (1 : ℝ) / 56 :=
        herr.trans (lt_trans (by linarith only [three_st13Eps0_lt_inv100, st13Eps0_pos])
          (by norm_num : (1 : ℝ) / 100 < 1 / 56)).le
      have hdet := st13_theorem2_elem_det (by omega : 1 ≤ n) P hmax herr56
      have hlog80 : (80 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 80)
          (by exact_mod_cast hn80 : (2 : ℝ) ^ 80 ≤ (n : ℝ))
        simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 16 ≤ 2 ^ 80) hn80
      change (n : ℝ) / 100 * Real.logb 2 (n : ℝ) ≤ (c : ℝ)
      nlinarith only [hdet, hlog80, hn16]
  | k + 2, n, c, _, hls, P, hmax, herr => by
      by_contra hlt; push Not at hlt
      have hexp_n : expIterN (k + 6) 2 ≤ n := expIterN_le_of_le_logStarN (n := n) (r := k + 7) (by omega) (by omega)
      have h3 : expIterN 3 2 = 65536 := by decide
      have h80_3 : 80 ≤ expIterN 3 2 := by rw [h3]; decide
      have hn80_4 : 2 ^ 80 ≤ expIterN 4 2 := by
        rw [st13_expIterN_succ_two 3]; exact Nat.pow_le_pow_right (by decide) h80_3
      have hn80 : 2 ^ 80 ≤ n := le_trans hn80_4 (le_trans (st13_expIterN_two_mono_left (by omega : 4 ≤ k + 6)) hexp_n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hge2 : ∀ j ≤ k + 2, (2 : ℝ) ≤ logIter j (n : ℝ) := fun j hj => by
        have hexp : (expIterN j 2 : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr ((st13_expIterN_two_mono_left (by omega : j ≤ k + 6)).trans hexp_n)
        rw [expIterN_cast] at hexp; exact logIter_ge_two_of_expIterR_le hexp
      have hlog_le : logIter (k + 2) (n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        st13_logIter_le_logb2 (by omega) fun j hj => by linarith only [hge2 j hj.le]
      have hc_ub : (c : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 4 := by
        have hpos_l : 0 ≤ Real.logb 2 (n : ℝ) := le_trans (by norm_num) (hge2 1 (by omega))
        nlinarith only [hlt, hlog_le, hpos_l, hn_pos]
      obtain ⟨n', Q, hn'R, hn'_pow, hQ_max, hQ_err⟩ :=
        st13_lemma11_round_elim (by omega : 1 ≤ k + 1) hn80 hc_ub P hmax herr
      let u := logIter (k + 2) (n : ℝ)
      have hu_ge4 : (expIterN 4 2 : ℝ) ≤ u := by
        have hexp : (expIterN (k + 6) 2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hexp_n
        rw [expIterN_cast, show k + 6 = (k + 2) + 4 by omega, st13_expIterR_add] at hexp
        have hmono : expIterR (k + 2) 1 ≤ expIterR (k + 2) (expIterR 4 ((2 : Nat) : ℝ)) := by
          rw [← expIterN_cast 4 2]
          exact expIterR_mono (k + 2) (by
            exact_mod_cast (expIterN_pos (r := 4) (Or.inr (by decide)) : 1 ≤ expIterN 4 2))
        have hl := logIter_mono (k + 2) hmono hexp
        rw [logIter_expIterR, ← expIterN_cast 4 2] at hl; exact hl
      have h65537 : (65537 : ℝ) ≤ u := st13_expIterN4_ge_65537.trans hu_ge4
      have hu_ge : (65536 : ℝ) ≤ u := by linarith only [h65537]
      let a : ℝ := (2 : ℝ) ^ (u - 1)
      have ha_ge : (65536 : ℝ) ≤ a := by
        calc (65536 : ℝ) = (2 : ℝ) ^ (16 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (u - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu_ge])
      have h2a_eq : 2 * a = (2 : ℝ) ^ u := by
        calc 2 * a = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (u - 1) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 + (u - 1)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (u - 1)).symm
          _ = (2 : ℝ) ^ u := by congr 1; ring
      have hsq_n : (expIterR (k + 1) a) ^ 2 ≤ (n : ℝ) := by
        have hsq := st13_expIterR_sq_le (k + 1) (by omega) (by linarith only [ha_ge])
        rw [h2a_eq, ← st13_expIterR_succ_arg (k + 1) u] at hsq
        exact hsq.trans_eq (expIterR_logIter_eq (k + 2) (n : ℝ) fun j hj => by linarith only [hge2 j hj.le])
      have hpow50 : (n : ℝ) / 2 ^ 10 * (2 : ℝ) ^ (-(u / 50)) ≤ (n' : ℝ) := by
        have hc_eff : ((max c (60 * (n / 5)) : Nat) : ℝ) ≤ (n : ℝ) / 100 * u := by
          have h60 : ((60 * (n / 5) : Nat) : ℝ) ≤ (n : ℝ) / 100 * u := by
            have h12 : ((60 * (n / 5) : Nat) : ℝ) ≤ 12 * (n : ℝ) := by exact_mod_cast (by omega : 60 * (n / 5) ≤ 12 * n)
            nlinarith only [h12, hu_ge, hn_pos]
          rw [Nat.cast_max]; exact max_le hlt.le h60
        have h4m : (3 / 4 : ℝ) * (n : ℝ) ≤ 4 * ((n / 5 : Nat) : ℝ) := by
          have h1 : 3 * (n : ℝ) ≤ 16 * ((n / 5 : Nat) : ℝ) := by exact_mod_cast (by omega : 3 * n ≤ 16 * (n / 5))
          linarith only [h1]
        have hfrac : ((max c (60 * (n / 5)) : Nat) : ℝ) / (4 * ((n / 5 : Nat) : ℝ)) ≤ u / 50 := by
          have hnu_nn : 0 ≤ (n : ℝ) * u := mul_nonneg hn_pos.le (by linarith only [hu_ge])
          rw [div_le_div_iff₀ (by linarith only [h4m, hn_pos]) (by norm_num)]
          have h50 : ((max c (60 * (n / 5)) : Nat) : ℝ) * 50 ≤ ((n : ℝ) / 100 * u) * 50 := by linarith only [hc_eff]
          have h75 : ((n : ℝ) / 100 * u) * 50 ≤ u * ((3 / 4 : ℝ) * (n : ℝ)) := by linarith only [hnu_nn]
          have h3 := mul_le_mul_of_nonneg_left h4m (by linarith only [hu_ge])
          linarith only [h50, h75, h3]
        have hrp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hfrac] :
          -(u / 50) ≤ -(((max c (60 * (n / 5)) : Nat) : ℝ) / (4 * ((n / 5 : Nat) : ℝ))))
        exact (mul_le_mul_of_nonneg_left hrp (div_nonneg hn_pos.le (by norm_num))).trans hn'_pow
      have hexp_n' : expIterR (k + 1) a ≤ (n' : ℝ) := by
        have hbig : (2 : ℝ) ^ (10 + u / 50) ≤ expIterR (k + 1) a :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu_ge])).trans
            (st13_expIterR_ge_arg (k + 1) (by linarith only [ha_ge]))
        have hm1 : (2 : ℝ) ^ (10 + u / 50) * expIterR (k + 1) a ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_right hbig (expIterR_pos (Or.inl (Nat.succ_pos k))).le).trans
            (by nlinarith only [hsq_n])
        have hinv : expIterR (k + 1) a ≤ (n : ℝ) / (2 : ℝ) ^ (10 + u / 50) :=
          (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr (by rw [mul_comm]; exact hm1)
        refine hinv.trans (le_trans (le_of_eq ?_) hpow50)
        rw [Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
          show (2 : ℝ) ^ (10 : ℝ) = (2 : ℝ) ^ 10 by norm_num, mul_comm]
        field_simp
      have hn'4 : expIterN (k + 5) 2 ≤ n' := by
        have h4r : (expIterN 4 2 : ℝ) ≤ a := st13_expIterN4_le_two_rpow (by linarith only [h65537])
        have hr : (expIterN (k + 5) 2 : ℝ) ≤ (n' : ℝ) := by
          rw [expIterN_cast, show k + 5 = (k + 1) + 4 by omega, st13_expIterR_add, ← expIterN_cast]
          exact (expIterR_mono (k + 1) h4r).trans hexp_n'
        exact_mod_cast hr
      have hls' : (k + 1) + 5 ≤ logStarN n' := by
        by_contra hlt'; push Not at hlt'
        have hbad := (logStarN_le_iff n' (k + 5)).mp (by omega); omega
      have ha_log : a ≤ logIter (k + 1) (n' : ℝ) := by
        have hl := logIter_mono (k + 1) (expIterR_mono (k + 1) (by linarith only [ha_ge])) hexp_n'
        rwa [logIter_expIterR] at hl
      have hih := st13_theorem5_det_lb (k + 1) n' (st13R0 * st13K0 * c) (by omega) hls' Q hQ_max hQ_err
      have hbig_n' : ((st13R0 * st13K0 : Nat) : ℝ) * ((n : ℝ) / 100 * u) ≤ (n' : ℝ) / 100 * a := by
        have hk31 : ((st13R0 * st13K0 : Nat) : ℝ) ≤ (2 : ℝ) ^ 31 := by unfold st13R0 st13K0; norm_num
        have hcomb : ((st13R0 * st13K0 : Nat) : ℝ) * u ≤ (2 : ℝ) ^ (35 + u / 8) := by
          calc ((st13R0 * st13K0 : Nat) : ℝ) * u
              ≤ (2 : ℝ) ^ 31 * (2 : ℝ) ^ (4 + u / 8) :=
                mul_le_mul hk31 (st13_u_le_pow_u_div_8 (by linarith only [hu_ge]))
                  (by linarith only [hu_ge]) (by norm_num)
            _ = (2 : ℝ) ^ (35 + u / 8) := by rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; ring
        have hexp_gap : (2 : ℝ) ^ (35 + u / 8) ≤ ((2 : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (-(u / 50))) * a := by
          have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by linarith only [hu_ge] : 35 + u / 8 ≤ -(10 : ℝ) + -(u / 50) + (u - 1))
          refine h1.trans_eq ?_; rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
        have hleft := mul_le_mul_of_nonneg_left (hcomb.trans hexp_gap)
          (div_nonneg hn_pos.le (by norm_num : (0 : ℝ) ≤ 100))
        calc ((st13R0 * st13K0 : Nat) : ℝ) * ((n : ℝ) / 100 * u)
            = (n : ℝ) / 100 * (((st13R0 * st13K0 : Nat) : ℝ) * u) := by ring
          _ ≤ (n : ℝ) / 100 * (((2 : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (-(u / 50))) * a) := hleft
          _ = ((n : ℝ) / 2 ^ 10 * (2 : ℝ) ^ (-(u / 50))) / 100 * a := by
              rw [Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (10 : ℝ) = (2 : ℝ) ^ 10 by norm_num]; ring
          _ ≤ (n' : ℝ) / 100 * a :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow50 (by norm_num)) (by linarith only [ha_ge])
      have hih' : (n' : ℝ) / 100 * a ≤ ((st13R0 * st13K0 : Nat) : ℝ) * (c : ℝ) :=
        (mul_le_mul_of_nonneg_left ha_log (div_nonneg (Nat.cast_nonneg n') (by norm_num))).trans
          (by simpa [Nat.cast_mul] using hih)
      have hmul_c : ((st13R0 * st13K0 : Nat) : ℝ) * (c : ℝ) <
          ((st13R0 * st13K0 : Nat) : ℝ) * ((n : ℝ) / 100 * u) :=
        mul_lt_mul_of_pos_left hlt (by unfold st13R0 st13K0; norm_num)
      linarith only [hbig_n', hih', hmul_c]

/-- **`ST13` Theorem 4 (`1/3`-Error Public-Coin Randomized `Ω(n log^(r) n)` LB):**
For every `1 ≤ r` with `r + 5 ≤ logStarN n` (`t = 4 * n`), any `r`-round public-coin
protocol `P` for `EE_n` with error `≤ 1/3` on every input and `P.maxMsgBound ≤ c` satisfies
`(n / 54000000) * log^(r) n ≤ c`. -/
theorem st13_theorem4_bpp_lb {r n c : Nat} (hr : 1 ≤ r) (hr_ls : r + 5 ≤ logStarN n)
    (P : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r) (hc : P.maxMsgBound ≤ c)
    (herr : ∀ x y : GridVec (4 * n) n,
      3 * countFin (fun s : Fin P.R => (P.prot s).eval x y != eeFn (4 * n) n x y) ≤ P.R) :
    (n : ℝ) / 54000000 * logIter r (n : ℝ) ≤ (c : ℝ) := by
  have : Nonempty (Fin P.R) := ⟨⟨0, P.hR⟩⟩
  have hn1 : 1 ≤ n :=
    (expIterN_pos (r := r + 5 - 1) (Or.inr (by decide))).trans
      (expIterN_le_of_le_logStarN (n := n) (r := r + 5) (by omega) hr_ls)
  have heps : Real.exp (-2 * ((1 : ℝ) / 2 - 1 / 3) ^ 2 * ((540000 : Nat) : ℝ)) ≤ st13Eps0 := by
    rw [show -2 * ((1 : ℝ) / 2 - 1 / 3) ^ 2 * ((540000 : Nat) : ℝ) = -((30000 : Nat) : ℝ) by norm_num]
    unfold st13Eps0; rw [Real.exp_neg, one_div]; refine inv_anti₀ (pow_pos (by norm_num) 30000) ?_
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    calc (2 : ℝ) ^ 30000 ≤ (Real.exp 1) ^ 30000 := pow_le_pow_left₀ (by norm_num) h2e 30000
      _ = Real.exp (((30000 : Nat) : ℝ) * 1) := (Real.exp_nat_mul 1 30000).symm
      _ = Real.exp ((30000 : Nat) : ℝ) := by simp
  let ampProt : (Fin 540000 → Fin P.R) →
      RoundCommProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r := fun ω =>
    (parallelCompose c 540000 (fun i => P.prot (ω i)) (fun i => le_trans (P.maxMsg_le (ω i)) hc)
      (majBool 540000)).pullback (fun x _ => x) (fun y _ => y)
  have hamp_eval : ∀ ω x y, (ampProt ω).eval x y = majBool 540000 (fun i => (P.prot (ω i)).eval x y) :=
    fun ω x y => by dsimp only [ampProt]; rw [RoundCommProtocol.pullback_eval, parallelCompose_eval]
  have herr_pt : ∀ x y : GridVec (4 * n) n, probEvent (unifProbDist (Fin 540000 → Fin P.R))
      (fun ω => (ampProt ω).eval x y != eeFn (4 * n) n x y) ≤ st13Eps0 := fun x y => by
    have hE : ∀ _i : Fin 540000, ((Finset.univ.filter fun s : Fin P.R =>
        (P.prot s).eval x y != eeFn (4 * n) n x y).card : ℝ) / (Fintype.card (Fin P.R) : ℝ) ≤ 1 / 3 := fun _ => by
      rw [Fintype.card_fin, div_le_iff₀ (by exact_mod_cast P.hR)]
      have h3 : (3 * countFin (fun s : Fin P.R => (P.prot s).eval x y != eeFn (4 * n) n x y) : ℝ) ≤ (P.R : ℝ) := by
        exact_mod_cast herr x y
      unfold countFin at h3; push_cast at h3; linarith only [h3]
    have hcoin := coin_maj_hoeffding_le (K := 540000) (eeFn (4 * n) n x y)
      (fun _ s => (P.prot s).eval x y) (by norm_num) (by norm_num) hE
    exact (st13_probEvent_mono _ fun ω hω => by rw [hamp_eval] at hω; exact hω).trans (hcoin.trans heps)
  have hsum_avg : (∑ ω : Fin 540000 → Fin P.R, unifDist ω * eeUnifErr (ampProt ω)) ≤ st13Eps0 := by
    have htn_pos : (0 : ℝ) < ((4 * n : Nat) : ℝ) ^ n * ((4 * n : Nat) : ℝ) ^ n := by positivity
    have hswap : (∑ ω : Fin 540000 → Fin P.R, unifDist ω * eeUnifErr (ampProt ω)) =
        (∑ xy : GridVec (4 * n) n × GridVec (4 * n) n, probEvent (unifProbDist (Fin 540000 → Fin P.R))
          (fun ω => (ampProt ω).eval xy.1 xy.2 != eeFn (4 * n) n xy.1 xy.2)) /
          (((4 * n : Nat) : ℝ) ^ n * ((4 * n : Nat) : ℝ) ^ n) := by
      have hLHS : ∀ ω, unifDist ω * eeUnifErr (ampProt ω) =
          ∑ xy : GridVec (4 * n) n × GridVec (4 * n) n,
            if ((ampProt ω).eval xy.1 xy.2 != eeFn (4 * n) n xy.1 xy.2) = true then
              unifDist ω / (((4 * n : Nat) : ℝ) ^ n * ((4 * n : Nat) : ℝ) ^ n) else 0 := fun ω => by
        unfold eeUnifErr eeUnifErrAny; rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hb : (ampProt ω).eval xy.1 xy.2 = eeFn (4 * n) n xy.1 xy.2
        · simp [hb]
        · simp [hb, div_eq_mul_inv]
      simp_rw [hLHS]; rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun xy _ => ?_
      unfold probEvent unifProbDist unifDist; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp [div_eq_mul_inv, mul_comm]
    rw [hswap, div_le_iff₀ htn_pos]
    calc _ ≤ ∑ _xy : GridVec (4 * n) n × GridVec (4 * n) n, st13Eps0 :=
          Finset.sum_le_sum fun xy _ => herr_pt xy.1 xy.2
      _ = st13Eps0 * (((4 * n : Nat) : ℝ) ^ n * ((4 * n : Nat) : ℝ) ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, mul_comm]
  obtain ⟨ω0, hω0⟩ := exists_le_of_weighted_sum_le isDist_unifDist hsum_avg
  have hmax0 : (ampProt ω0).maxMsgBits ≤ 540000 * c :=
    (RoundCommProtocol.pullback_bounds _ _ _).1.trans_le (parallelCompose_maxMsgBits c 540000 _ _ _)
  have hdet := st13_theorem5_det_lb r n (540000 * c) hr hr_ls (ampProt ω0) hmax0 hω0
  have h54 : ((540000 * c : Nat) : ℝ) = (540000 : ℝ) * (c : ℝ) := by push_cast; rfl
  rw [h54] at hdet; linarith only [hdet]

/-- **`ST13` Corollary 1 (`O(n)`-Bit Messages Require `log* n - O(1)` Rounds):**
If `1 ≤ C` and `1 ≤ r` and an `r`-round `1/3`-error public-coin protocol `P` for `EE_n` has
`P.maxMsgBound ≤ c ≤ C * n`, then `logStarN n ≤ r + logStarN (54000000 * C) + 4`. -/
theorem st13_corollary1_const_msg_rounds {r n c C : Nat} (_hC : 1 ≤ C) (hr : 1 ≤ r)
    (P : PubRandRoundProtocol (GridVec (4 * n) n) (GridVec (4 * n) n) Bool .alice r)
    (hc : P.maxMsgBound ≤ c) (hlin : c ≤ C * n)
    (herr : ∀ x y : GridVec (4 * n) n,
      3 * countFin (fun s : Fin P.R => (P.prot s).eval x y != eeFn (4 * n) n x y) ≤ P.R) :
    logStarN n ≤ r + logStarN (54000000 * C) + 4 := by
  by_contra hlt; push Not at hlt
  let d := logStarN (54000000 * C)
  have hr_ls : r + 5 ≤ logStarN n := by omega
  have hn1 : 1 ≤ n :=
    (expIterN_pos (r := r + 5 - 1) (Or.inr (by decide))).trans
      (expIterN_le_of_le_logStarN (n := n) (r := r + 5) (by omega) hr_ls)
  have hlog_ub : logIter r (n : ℝ) ≤ 54000000 * (C : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hmul : (n : ℝ) * logIter r (n : ℝ) ≤ (n : ℝ) * (54000000 * (C : ℝ)) := by
      linarith only [st13_theorem4_bpp_lb hr hr_ls P hc herr, (by exact_mod_cast hlin : (c : ℝ) ≤ (C : ℝ) * n)]
    exact le_of_mul_le_mul_left hmul hn_pos
  have hexp_n : (expIterN (r + d) 2 : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (expIterN_le_of_lt_logStarN (by dsimp only [d]; omega))
  rw [expIterN_cast, st13_expIterR_add, ← expIterN_cast] at hexp_n
  have hexp_log := logIter_mono r
    (expIterR_mono r (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (expIterN_two_ge d).1)) hexp_n
  rw [logIter_expIterR] at hexp_log
  have hbad : expIterN d 2 ≤ 54000000 * C := by exact_mod_cast hexp_log.trans hlog_ub
  have hlt_d := (logStarN_le_iff (54000000 * C) d).mp le_rfl
  omega

end RoundEliminationMainTheorems

end PNP.ST13ExistsEqualRoundElimLBTheorem
