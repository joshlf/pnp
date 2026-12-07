/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Fortnow87PZKSimulatorCore

/-!
# Fortnow (1987) Entropy and Collision Bound Core

This module formalizes the mathematical heart of Lance Fortnow, *"The complexity of perfect
zero-knowledge"* (*STOC '87*, pp. 204–209, `doi:10.1145/28395.28418`): the simulator-derived
prover, its exact consistency on YES-instances, the soundness-forced divergence on NO-instances,
and the resulting collision-count and (Aiello–Håstad style) entropy-difference gaps used by
`PNP.Fortnow87PZKInCoAMAndCollapseTheorem`.

## Contents

1. **Simulator-Derived Prover `simProver` (`P_S`) and Exact Prefix Weights (`Section 1`):**
   - Given any `k`-round verifier `V` and simulator `S`, defines the consistent simulator output
     `simConsistent S x ρ`, prefix-count sets (`prefixSet`, `prefixASet`, `prefixABSet`,
     `exactViewSet`, `accSet`, `badSet`), and the conditional simulator-derived prover
     `simProver S : RoundProver V`.
   - Defines Fortnow's exact pointwise ratio `fortnowRatio S x ρ : ℚ`.
2. **Yes-Instance Exact Consistency and No-Instance Soundness Divergence (`Section 2`):**
   - **Yes-Instance Consistency:** When `S` matches `(P, V)(x)`, `simConsistent = simOutput`,
     `proverPathProb (simProver S) = proverPathProb P` on `S`'s support,
     `acceptProb (simProver S) x = acceptProb P x`, and
     `fortnowRatio S x ρ = |consistentSet| / 2^q` identically for every non-aborting coin `ρ`.
   - **No-Instance Soundness Identity:** For every input `x`,
     `∑ ρ ∈ accSet, 1 / fortnowRatio S x ρ ≤ 2^q * acceptProb (simProver S) x` and
     `∑ ρ ∈ badSet, 1 / fortnowRatio S x ρ ≤ 2^q`.
   - **Pure `ℚ` 1-Round Public-Coin Collision-Count Gap (`publicCoin_collision_gap`):** direct
     Cauchy–Schwarz lower bound on simulator verifier-coin collisions (`|Coll(x)| ≤ |Ω|^2 / |R|` on
     YES versus `|Coll(x)| ≥ |Ω|^2 / (64 * s * |R|)` on NO, with no logarithms).
3. **Finite Shannon Entropy and Simulator-Derived Samplers (`Section 3`):**
   - Exact finite-domain Shannon entropy `shannonEntropy f : ℝ` over uniform coins `Fin M`, with
     product additivity (`shannonEntropy_prod`, `shannonEntropy_pi`), injective-encoding invariance,
     option-abort grouping, Jensen's inequality (`real_log_jensen`), and `binaryEntropy_le_one`.
   - Finite samplers `samplerX S x` and `samplerY S x` assembled from independent simulator runs,
     whose abort terms cancel identically (`fortnow87_entropy_diff_identity`):
     - On YES (`x ∈ L`): `shannonEntropy (samplerX S x) = shannonEntropy (samplerY S x)`
       (`fortnow87_entropy_eq_on_yes`).
     - On NO (`x ∉ L`, soundness `≤ 2^(-36)`, `consistentFrac ≥ 1/4`, `badConsistentFrac ≤ 1/8`):
       `shannonEntropy (samplerX S x) - shannonEntropy (samplerY S x) ≥ 4`
       (`fortnow87_entropy_gap_on_no`).
4. **Chebyshev AEP Flattening (`Section 4`):**
   - `t`-fold product samplers `prodSampler`, the typicality bound `aep_typicality_bound`, and the
     two-sided preimage-size sandwich `aep_preimage_sandwich`.
5. **Rational Martingale Tail Bound and Sequential Repetition Verifier (`Section 5`):**
   - `rational_martingale_tail`: a purely rational `(8 / 9) ^ n` tail bound for `2 * n` adaptively
     chosen trials of conditional success probability `≤ 1/3`, and `eight_ninths_pow_216_le`.
   - Certified word-list helpers and the `t`-fold sequential repetition verifier
     `seqRepeatVerifier`. The matching repeated prover and retrying simulator (a full sequential
     soundness-amplification theorem for `PZK`) are not part of this development.
-/

set_option autoImplicit false

namespace PNP.Fortnow87EntropyCollisionBoundCore

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord pairWord_length
  fstWord_pairWord sndWord_pairWord isPairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_consBit_of core_tailW_of
  core_isNil core_isNil_of core_fst core_snd core_fst_of core_snd_of core_comp core_pair
  core_append core_eq core_iteBool corePolyTimeFn_iff_bmPolyTimeFn bmPolyTimeFn_isPairWord)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length)
open PNP.Fortnow87PZKSimulatorCore

/-- `isPairWord` is certified in `CorePolyTimeFn`. -/
theorem core_isPairWord : CorePolyTimeFn (fun u => [isPairWord u]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord

/-! ## Section 1: Consistent Simulator Outputs, Prefix Counts, and Fortnow's `simProver` -/

/-- Filters `simOutput S x ρ` to keep only verifier-consistent views `(r, aVec, bVec)`.
On any YES-instance where `S` matches `(P, V)(x)`, every non-aborting output is already
consistent, so `simConsistent = simOutput`. -/
def simConsistent {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (ρ : Fin (2 ^ S.simCoinLen.eval x.length)) :
    Option (Fin (2 ^ V.coinLen.eval x.length) × (Fin k → Word) ×
      (Fin k → Fin (2 ^ V.msgLen.eval x.length))) :=
  match simOutput S x ρ with
  | some (r, aVec, bVec) =>
      if verifierConsistent V x r aVec bVec then some (r, aVec, bVec) else none
  | none => none

/-- Exact characterization of `simConsistent S x ρ = some (r, aVec, bVec)`. -/
theorem simConsistent_eq_some_iff {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (ρ : Fin (2 ^ S.simCoinLen.eval x.length))
    (r : Fin (2 ^ V.coinLen.eval x.length)) (aVec : Fin k → Word)
    (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) :
    simConsistent S x ρ = some (r, aVec, bVec) ↔
      simOutput S x ρ = some (r, aVec, bVec) ∧ realTranscript V x r bVec = aVec := by
  unfold simConsistent
  cases ho : simOutput S x ρ with
  | none => simp
  | some v =>
      rcases v with ⟨r', aVec', bVec'⟩
      by_cases hvc : verifierConsistent V x r' aVec' bVec'
      · simp only [hvc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl, rfl⟩, hvc⟩
        · rintro ⟨⟨rfl, rfl, rfl⟩, _⟩; exact ⟨rfl, rfl, rfl⟩
      · simp only [hvc, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        rintro ⟨rfl, rfl, rfl⟩; exact hvc

/-- Set of simulator coins yielding a verifier-consistent non-abort view. -/
def consistentSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) :
    Finset (Fin (2 ^ S.simCoinLen.eval x.length)) :=
  Finset.univ.filter (fun ρ => (simConsistent S x ρ).isSome)

/-- Fraction of simulator coins yielding a verifier-consistent non-abort view. -/
def consistentFrac {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) : ℚ :=
  ((consistentSet S x).card : ℚ) / (2 ^ S.simCoinLen.eval x.length : ℚ)

/-- Set of simulator coins yielding a verifier-consistent *accepting* view. -/
def accSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) :
    Finset (Fin (2 ^ S.simCoinLen.eval x.length)) :=
  Finset.univ.filter (fun ρ =>
    (match simConsistent S x ρ with
    | some (r, _, bVec) => verifierAccepts V x r bVec
    | none => false) = true)

/-- Set of simulator coins yielding a verifier-consistent *rejecting* view. -/
def badSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) :
    Finset (Fin (2 ^ S.simCoinLen.eval x.length)) :=
  Finset.univ.filter (fun ρ =>
    (match simConsistent S x ρ with
    | some (r, _, bVec) => !verifierAccepts V x r bVec
    | none => false) = true)

/-- Fraction of simulator coins yielding a verifier-consistent rejecting view. -/
def badConsistentFrac {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) : ℚ :=
  ((badSet S x).card : ℚ) / (2 ^ S.simCoinLen.eval x.length : ℚ)

/-- Exact partition: `|accSet| + |badSet| = |consistentSet|`. -/
theorem card_accSet_add_badSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) :
    (accSet S x).card + (badSet S x).card = (consistentSet S x).card := by
  have hdisj : Disjoint (accSet S x) (badSet S x) := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    simp only [accSet, badSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases h : simConsistent S x ρ with
    | none => simp [h] at h1
    | some v =>
        rcases v with ⟨r, aVec, bVec⟩
        simp only [h] at h1 h2
        rw [h1] at h2; cases h2
  have hunion : accSet S x ∪ badSet S x = consistentSet S x := by
    ext ρ
    simp only [Finset.mem_union, accSet, badSet, consistentSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases h : simConsistent S x ρ with
    | none => simp
    | some v =>
        rcases v with ⟨r, aVec, bVec⟩
        cases verifierAccepts V x r bVec <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Set of consistent simulator coins matching prefix `hist` before round `i`. -/
def prefixSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (i : Fin k) (hist : List (Word × Word)) :
    Finset (Fin (2 ^ S.simCoinLen.eval x.length)) :=
  Finset.univ.filter (fun ρ =>
    (match simConsistent S x ρ with
    | some (_, aVec, bVec) => decide (transcriptPrefix aVec bVec i = hist)
    | none => false) = true)

/-- Set of consistent simulator coins matching prefix `hist` and verifier message `a` at round `i`. -/
def prefixASet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (i : Fin k) (hist : List (Word × Word)) (a : Word) :
    Finset (Fin (2 ^ S.simCoinLen.eval x.length)) :=
  Finset.univ.filter (fun ρ =>
    (match simConsistent S x ρ with
    | some (_, aVec, bVec) => decide (transcriptPrefix aVec bVec i = hist ∧ aVec i = a)
    | none => false) = true)

/-- Set of consistent simulator coins matching prefix `hist`, verifier message `a`, and prover reply
`b` at round `i`. -/
def prefixABSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (i : Fin k) (hist : List (Word × Word)) (a : Word)
    (b : Fin (2 ^ V.msgLen.eval x.length)) :
    Finset (Fin (2 ^ S.simCoinLen.eval x.length)) :=
  Finset.univ.filter (fun ρ =>
    (match simConsistent S x ρ with
    | some (_, aVec, bVec) =>
        decide (transcriptPrefix aVec bVec i = hist ∧ aVec i = a ∧ bVec i = b)
    | none => false) = true)

/-- Set of consistent simulator coins outputting the exact view `(r, aVec, bVec)`. -/
def exactViewSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (r : Fin (2 ^ V.coinLen.eval x.length))
    (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) :
    Finset (Fin (2 ^ S.simCoinLen.eval x.length)) :=
  Finset.univ.filter (fun ρ => simConsistent S x ρ = some (r, aVec, bVec))

/-- Partition identity: summing `|prefixABSet ... b|` over `b` gives `|prefixASet ...|`. -/
theorem sum_card_prefixABSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (i : Fin k) (hist : List (Word × Word)) (a : Word) :
    ∑ b : Fin (2 ^ V.msgLen.eval x.length), (prefixABSet S x i hist a b).card =
      (prefixASet S x i hist a).card := by
  have hunion : Finset.univ.biUnion (fun b : Fin (2 ^ V.msgLen.eval x.length) =>
      prefixABSet S x i hist a b) = prefixASet S x i hist a := by
    ext ρ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, prefixABSet, prefixASet,
      Finset.mem_filter]
    cases h : simConsistent S x ρ with
    | none => simp
    | some v =>
        rcases v with ⟨r, aVec, bVec⟩
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨b, h1, h2, _⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨bVec i, h1, h2, rfl⟩
  rw [← hunion, Finset.card_biUnion]
  intro b₁ _ b₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro ρ h1 h2
  simp only [prefixABSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  cases h : simConsistent S x ρ with
  | none => simp [h] at h1
  | some v =>
      rcases v with ⟨r, aVec, bVec⟩
      simp only [h, decide_eq_true_eq] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)

/-- **Fortnow's Simulator-Derived Prover (`P_S`):**
At round `i`, given conversation prefix `hist` and verifier message `a`, outputs `b` with exact
conditional rational probability `|prefixABSet S x i hist a b| / |prefixASet S x i hist a|`
whenever `|prefixASet| > 0`, and deterministically outputs `0` otherwise. -/
def simProver {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) : RoundProver V where
  prob x i hist a b :=
    if (prefixASet S x i hist a).card = 0 then
      if b = ⟨0, by positivity⟩ then 1 else 0
    else
      ((prefixABSet S x i hist a b).card : ℚ) / ((prefixASet S x i hist a).card : ℚ)
  prob_nonneg x i hist a b := by
    split_ifs <;> positivity
  prob_sum_one x i hist a := by
    split_ifs with h0
    · rw [Finset.sum_ite_eq' Finset.univ (⟨0, by positivity⟩ : Fin (2 ^ V.msgLen.eval x.length))]
      simp
    · rw [← Finset.sum_div]
      have hsum : ∑ b : Fin (2 ^ V.msgLen.eval x.length),
          ((prefixABSet S x i hist a b).card : ℚ) = ((prefixASet S x i hist a).card : ℚ) := by
        exact_mod_cast sum_card_prefixABSet S x i hist a
      rw [hsum, div_self (by exact_mod_cast h0)]

/-- Exact rational Fortnow ratio `Λ(ρ) = |exactViewSet(r, τ)| / proverPathProb(P_S, τ)` on a
consistent simulator coin `ρ` (and `1` on aborting/inconsistent coins). -/
def fortnowRatio {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (ρ : Fin (2 ^ S.simCoinLen.eval x.length)) : ℚ :=
  match simConsistent S x ρ with
  | some (r, aVec, bVec) =>
      ((exactViewSet S x r aVec bVec).card : ℚ) / proverPathProb (simProver S) x aVec bVec
  | none => 1

/-- On any consistent simulator coin `ρ`, `proverPathProb (simProver S)` is strictly positive. -/
theorem proverPathProb_simProver_pos {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V)
    (x : Word) {ρ : Fin (2 ^ S.simCoinLen.eval x.length)}
    {r : Fin (2 ^ V.coinLen.eval x.length)} {aVec : Fin k → Word}
    {bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)}
    (hρ : simConsistent S x ρ = some (r, aVec, bVec)) :
    0 < proverPathProb (simProver S) x aVec bVec := by
  unfold proverPathProb
  refine Finset.prod_pos fun i _ => ?_
  have hmemA : ρ ∈ prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i) := by
    simp [prefixASet, hρ]
  have hmemAB : ρ ∈ prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i) := by
    simp [prefixABSet, hρ]
  have hApos : 0 < (prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card :=
    Finset.card_pos.mpr ⟨ρ, hmemA⟩
  have hABpos : 0 < (prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)).card :=
    Finset.card_pos.mpr ⟨ρ, hmemAB⟩
  simp only [simProver, Nat.ne_of_gt hApos, ↓reduceIte]
  exact div_pos (by exact_mod_cast hABpos) (by exact_mod_cast hApos)

/-- On any consistent simulator coin `ρ`, `fortnowRatio S x ρ` is strictly positive. -/
theorem fortnowRatio_pos {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (ρ : Fin (2 ^ S.simCoinLen.eval x.length)) :
    0 < fortnowRatio S x ρ := by
  unfold fortnowRatio
  cases hρ : simConsistent S x ρ with
  | none => norm_num
  | some v =>
      rcases v with ⟨r, aVec, bVec⟩
      have hcard : 0 < (exactViewSet S x r aVec bVec).card :=
        Finset.card_pos.mpr ⟨ρ, by simp [exactViewSet, hρ]⟩
      exact div_pos (by exact_mod_cast hcard) (proverPathProb_simProver_pos S x hρ)

/-! ## Section 2: Yes-Instance Consistency, No-Instance Soundness, and Public-Coin Collision Gap -/

/-- When `S` matches `(P, V)(x)` with non-abort fraction `≥ 1/2`, every non-aborting output is
verifier-consistent, so `simConsistent = simOutput` and `consistentSet = nonAbortSet`. -/
theorem simConsistent_eq_simOutput_on_yes {k : Nat} {V : RoundVerifier k}
    {P : RoundProver V} {S : PZKSimulator V} {x : Word}
    (hNA : (1 : ℚ) / 2 ≤ nonAbortFrac S x)
    (hMatch : ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) :
    ∀ ρ, simConsistent S x ρ = simOutput S x ρ := by
  have hNpos : 0 < (nonAbortSet S x).card := by
    by_contra h0
    have hcard0 : (nonAbortSet S x).card = 0 := Nat.eq_zero_of_not_pos h0
    simp only [nonAbortFrac, hcard0, Nat.cast_zero, zero_div] at hNA
    linarith
  intro ρ
  unfold simConsistent
  cases h : simOutput S x ρ with
  | none => rfl
  | some v =>
      rcases v with ⟨r, aVec, bVec⟩
      have hpos : 0 < simCondProb S x r aVec bVec := by
        unfold simCondProb
        have hc : 0 < (Finset.univ.filter (fun ρ' => simOutput S x ρ' = some (r, aVec, bVec))).card :=
          Finset.card_pos.mpr ⟨ρ, by simp [h]⟩
        exact div_pos (by exact_mod_cast hc) (by exact_mod_cast hNpos)
      rw [hMatch r aVec bVec] at hpos
      have hcons : verifierConsistent V x r aVec bVec := by
        by_contra hnc
        simp [realProb, hnc] at hpos
      simp [hcons]

/-- Helper: when `S` matches `(P, V)(x)`, the total real probability of all views matching a prefix
`(hist, a)` equals `|prefixASet| / |nonAbortSet|`, and similarly for `(hist, a, b)`. -/
private theorem prefixSet_prob_on_yes {k : Nat} {V : RoundVerifier k}
    {P : RoundProver V} {S : PZKSimulator V} {x : Word}
    (hNA : (1 : ℚ) / 2 ≤ nonAbortFrac S x)
    (hMatch : ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec)
    (i : Fin k) (hist : List (Word × Word)) (a : Word) :
    ((prefixASet S x i hist a).card : ℚ) / ((nonAbortSet S x).card : ℚ) =
      ∑ r : Fin (2 ^ V.coinLen.eval x.length),
        ∑ bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length),
          if transcriptPrefix (realTranscript V x r bVec) bVec i = hist ∧
              realTranscript V x r bVec i = a then
            realProb P x r (realTranscript V x r bVec) bVec
          else 0 := by
  have hcons := simConsistent_eq_simOutput_on_yes hNA hMatch
  let q := V.coinLen.eval x.length
  let m := V.msgLen.eval x.length
  have hpart : prefixASet S x i hist a =
      (Finset.univ : Finset (Fin (2 ^ q) × (Fin k → Fin (2 ^ m)))).biUnion (fun p =>
        if transcriptPrefix (realTranscript V x p.1 p.2) p.2 i = hist ∧
            realTranscript V x p.1 p.2 i = a then
          Finset.univ.filter (fun ρ =>
            simOutput S x ρ = some (p.1, realTranscript V x p.1 p.2, p.2))
        else ∅) := by
    ext ρ
    simp only [prefixASet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hcons]
    constructor
    · intro h
      cases ho : simOutput S x ρ with
      | none => simp [ho] at h
      | some v =>
          rcases v with ⟨r, aVec, bVec⟩
          simp only [ho, decide_eq_true_eq] at h
          have hsc : simConsistent S x ρ = some (r, aVec, bVec) := by rw [hcons ρ, ho]
          have hc : realTranscript V x r bVec = aVec :=
            ((simConsistent_eq_some_iff S x ρ r aVec bVec).mp hsc).2
          refine ⟨(r, bVec), ?_⟩
          rw [hc]
          simp only [h, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, ho]
    · rintro ⟨⟨r, bVec⟩, hp⟩
      by_cases hcond : transcriptPrefix (realTranscript V x r bVec) bVec i = hist ∧
          realTranscript V x r bVec i = a
      · simp only [hcond, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp, hcond]
      · simp only [hcond, ↓reduceIte, Finset.notMem_empty] at hp
  rw [hpart, Finset.card_biUnion]
  · rw [Nat.cast_sum, Finset.sum_div, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun bVec _ => ?_
    split_ifs with hcond
    · exact hMatch r (realTranscript V x r bVec) bVec
    · simp
  · intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    dsimp only at h1 h2
    by_cases hc1 : transcriptPrefix (realTranscript V x p₁.1 p₁.2) p₁.2 i = hist ∧
        realTranscript V x p₁.1 p₁.2 i = a
    · simp only [hc1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      by_cases hc2 : transcriptPrefix (realTranscript V x p₂.1 p₂.2) p₂.2 i = hist ∧
          realTranscript V x p₂.1 p₂.2 i = a
      · simp only [hc2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        have heq := h1.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact hne (Prod.ext heq.1 heq.2.2)
      · simp only [hc2, ↓reduceIte, Finset.notMem_empty] at h2
    · simp only [hc1, ↓reduceIte, Finset.notMem_empty] at h1

/-- Same identity for `prefixABSet`: `|prefixABSet| / |nonAbortSet|` equals the real probability
of views matching `(hist, a, b)`. -/
private theorem prefixABSet_prob_on_yes {k : Nat} {V : RoundVerifier k}
    {P : RoundProver V} {S : PZKSimulator V} {x : Word}
    (hNA : (1 : ℚ) / 2 ≤ nonAbortFrac S x)
    (hMatch : ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec)
    (i : Fin k) (hist : List (Word × Word)) (a : Word)
    (b : Fin (2 ^ V.msgLen.eval x.length)) :
    ((prefixABSet S x i hist a b).card : ℚ) / ((nonAbortSet S x).card : ℚ) =
      ∑ r : Fin (2 ^ V.coinLen.eval x.length),
        ∑ bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length),
          if transcriptPrefix (realTranscript V x r bVec) bVec i = hist ∧
              realTranscript V x r bVec i = a ∧ bVec i = b then
            realProb P x r (realTranscript V x r bVec) bVec
          else 0 := by
  have hcons := simConsistent_eq_simOutput_on_yes hNA hMatch
  let q := V.coinLen.eval x.length
  let m := V.msgLen.eval x.length
  have hpart : prefixABSet S x i hist a b =
      (Finset.univ : Finset (Fin (2 ^ q) × (Fin k → Fin (2 ^ m)))).biUnion (fun p =>
        if transcriptPrefix (realTranscript V x p.1 p.2) p.2 i = hist ∧
            realTranscript V x p.1 p.2 i = a ∧ p.2 i = b then
          Finset.univ.filter (fun ρ =>
            simOutput S x ρ = some (p.1, realTranscript V x p.1 p.2, p.2))
        else ∅) := by
    ext ρ
    simp only [prefixABSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hcons]
    constructor
    · intro h
      cases ho : simOutput S x ρ with
      | none => simp [ho] at h
      | some v =>
          rcases v with ⟨r, aVec, bVec⟩
          simp only [ho, decide_eq_true_eq] at h
          have hsc : simConsistent S x ρ = some (r, aVec, bVec) := by rw [hcons ρ, ho]
          have hc : realTranscript V x r bVec = aVec :=
            ((simConsistent_eq_some_iff S x ρ r aVec bVec).mp hsc).2
          refine ⟨(r, bVec), ?_⟩
          rw [hc]
          simp only [h, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, ho]
    · rintro ⟨⟨r, bVec⟩, hp⟩
      by_cases hcond : transcriptPrefix (realTranscript V x r bVec) bVec i = hist ∧
          realTranscript V x r bVec i = a ∧ bVec i = b
      · simp only [hcond, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp, hcond]
      · simp only [hcond, ↓reduceIte, Finset.notMem_empty] at hp
  rw [hpart, Finset.card_biUnion]
  · rw [Nat.cast_sum, Finset.sum_div, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun bVec _ => ?_
    split_ifs with hcond
    · exact hMatch r (realTranscript V x r bVec) bVec
    · simp
  · intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    dsimp only at h1 h2
    by_cases hc1 : transcriptPrefix (realTranscript V x p₁.1 p₁.2) p₁.2 i = hist ∧
        realTranscript V x p₁.1 p₁.2 i = a ∧ p₁.2 i = b
    · simp only [hc1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      by_cases hc2 : transcriptPrefix (realTranscript V x p₂.1 p₂.2) p₂.2 i = hist ∧
          realTranscript V x p₂.1 p₂.2 i = a ∧ p₂.2 i = b
      · simp only [hc2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        have heq := h1.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact hne (Prod.ext heq.1 heq.2.2)
      · simp only [hc2, ↓reduceIte, Finset.notMem_empty] at h2
    · simp only [hc1, ↓reduceIte, Finset.notMem_empty] at h1

/-- Helper: in any real interaction `(P, V)(x)`, summing `realProb` over suffixes after round `i`
factors out `P.prob x i hist a b` cleanly! -/
private theorem sum_realProb_prefixAB_eq_mul_prefixA {k : Nat} {V : RoundVerifier k}
    (P : RoundProver V) (x : Word) (i : Fin k) (hist : List (Word × Word)) (a : Word)
    (b : Fin (2 ^ V.msgLen.eval x.length)) :
    (∑ r : Fin (2 ^ V.coinLen.eval x.length),
      ∑ bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length),
        if transcriptPrefix (realTranscript V x r bVec) bVec i = hist ∧
            realTranscript V x r bVec i = a ∧ bVec i = b then
          realProb P x r (realTranscript V x r bVec) bVec
        else 0) =
    P.prob x i hist a b *
      (∑ r : Fin (2 ^ V.coinLen.eval x.length),
        ∑ bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length),
          if transcriptPrefix (realTranscript V x r bVec) bVec i = hist ∧
              realTranscript V x r bVec i = a then
            realProb P x r (realTranscript V x r bVec) bVec
          else 0) := by
  let m := V.msgLen.eval x.length
  let q := V.coinLen.eval x.length
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  -- For a fixed `r`, split `bVec` into prefix `< i`, coordinate `i`, and suffix `> i`.
  let d := k - (i.val + 1)
  have hd : i.val + 1 + d = k := by omega
  let eqv : ((Fin i.val → Fin (2 ^ m)) × Fin (2 ^ m) × (Fin d → Fin (2 ^ m))) ≃
      (Fin k → Fin (2 ^ m)) :=
    { toFun := fun ⟨pref, bi, suf⟩ j =>
        if h1 : j.val < i.val then pref ⟨j.val, h1⟩
        else if h2 : j.val = i.val then bi
        else suf ⟨j.val - (i.val + 1), by have hj := j.isLt; omega⟩
      invFun := fun bVec =>
        (fun j => bVec ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩,
         bVec i,
         fun j => bVec ⟨i.val + 1 + j.val, by have hj := j.isLt; omega⟩)
      left_inv := fun ⟨pref, bi, suf⟩ => by
        refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ (funext fun j => ?_))
        · simp [j.isLt]
        · simp
        · have h1 : ¬(i.val + 1 + j.val < i.val) := by omega
          have h2 : ¬(i.val + 1 + j.val = i.val) := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; simp
      right_inv := fun bVec => by
        funext j
        by_cases h1 : j.val < i.val
        · simp [h1]
        · by_cases h2 : j.val = i.val
          · have hji : j = i := Fin.ext h2
            subst hji; simp
          · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; simp; omega }
  rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl),
    ← Fintype.sum_equiv eqv _ _ (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pref _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- Notice: for fixed `r` and `pref`, the prefix condition `(transcriptPrefix = hist ∧ a_i = a)`
  -- and the prefix product `∏_{j < i} P.prob ...` depend ONLY on `pref`!
  let refB (bi : Fin (2 ^ m)) (suf : Fin d → Fin (2 ^ m)) : Fin k → Fin (2 ^ m) :=
    eqv (pref, bi, suf)
  let baseB : Fin k → Fin (2 ^ m) := refB b (fun _ => ⟨0, Nat.two_pow_pos m⟩)
  have hpref_eq : ∀ bi suf (j : Fin k), j.val < i.val → refB bi suf j = baseB j := by
    intro bi suf j hj; simp only [refB, baseB, eqv, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hrt_eq : ∀ bi suf (j : Fin k), j.val ≤ i.val →
      realTranscript V x r (refB bi suf) j = realTranscript V x r baseB j := by
    intro bi suf j hj
    simp only [realTranscript, proverPrefixWords]
    congr 2
    exact congrArg List.ofFn (funext fun u =>
      congrArg (wordOfFin m) (hpref_eq bi suf _ (Nat.lt_of_lt_of_le u.isLt hj)))
  have htp_eq : ∀ bi suf (j : Fin k), j.val ≤ i.val →
      transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) j =
      transcriptPrefix (realTranscript V x r baseB) baseB j := by
    intro bi suf j hj
    simp only [transcriptPrefix]
    exact congrArg List.ofFn (funext fun u => by
      have hlt : u.val < i.val := Nat.lt_of_lt_of_le u.isLt hj
      exact Prod.ext (hrt_eq bi suf _ (Nat.le_of_lt hlt))
        (congrArg (wordOfFin m) (hpref_eq bi suf _ hlt)))
  -- Suffix sum equals `1` for EVERY `bi` (same inductive fact as `sum_proverPathProb_realTranscript`)!
  have hsuf_sum : ∀ bi : Fin (2 ^ m),
      ∑ suf : Fin d → Fin (2 ^ m),
        (∏ j : Fin d,
          let idx : Fin k := ⟨i.val + 1 + j.val, by have hj := j.isLt; omega⟩
          P.prob x idx (transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) idx)
            (realTranscript V x r (refB bi suf) idx) (refB bi suf idx)) = 1 := by
    intro bi
    suffices hs : ∀ (n : Nat) (hn : n ≤ d) (pSuf : Fin (d - n) → Fin (2 ^ m)),
        (∑ sSuf : Fin n → Fin (2 ^ m),
          let suf : Fin d → Fin (2 ^ m) := fun t =>
            if ht : t.val < d - n then pSuf ⟨t.val, ht⟩
            else sSuf ⟨t.val - (d - n), by have ht' := t.isLt; omega⟩
          ∏ j : Fin n,
            let idx : Fin k := ⟨i.val + 1 + (d - n) + j.val, by have hj := j.isLt; omega⟩
            P.prob x idx (transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) idx)
              (realTranscript V x r (refB bi suf) idx) (refB bi suf idx)) = 1 by
      have hd' := hs d le_rfl (fun t => Fin.elim0 ⟨t.val, by have ht := t.isLt; omega⟩)
      refine Eq.trans ?_ hd'
      refine Finset.sum_congr rfl fun suf _ => Finset.prod_congr rfl fun j _ => ?_
      simp only [Nat.sub_self, Nat.add_zero, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ihn =>
        intro hn pSuf
        let piEqv : (Fin (2 ^ m) × (Fin n → Fin (2 ^ m))) ≃ (Fin (n + 1) → Fin (2 ^ m)) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun f => (f 0, fun j => f j.succ)
            left_inv := fun ⟨u, f⟩ => by ext <;> simp
            right_inv := fun f => by
              funext t; cases t using Fin.cases with | zero => simp | succ j => simp }
        rw [← Fintype.sum_equiv piEqv _ _ (fun _ => rfl), Fintype.sum_prod_type]
        let idx0 : Fin k := ⟨i.val + 1 + (d - (n + 1)), by omega⟩
        let sufOf (c0 : Fin (2 ^ m)) (rest : Fin n → Fin (2 ^ m)) : Fin d → Fin (2 ^ m) :=
          fun t =>
            if ht : t.val < d - (n + 1) then pSuf ⟨t.val, ht⟩
            else piEqv (c0, rest) ⟨t.val - (d - (n + 1)), by have ht' := t.isLt; omega⟩
        let pSuf' (c0 : Fin (2 ^ m)) : Fin (d - n) → Fin (2 ^ m) :=
          fun t => if ht : t.val < d - (n + 1) then pSuf ⟨t.val, ht⟩ else c0
        have hsufOf_eq : ∀ c0 rest t,
            sufOf c0 rest t =
              if ht : t.val < d - n then pSuf' c0 ⟨t.val, ht⟩
              else rest ⟨t.val - (d - n), by have ht' := t.isLt; omega⟩ := by
          intro c0 rest t
          by_cases h1 : t.val < d - (n + 1)
          · have h2 : t.val < d - n := by omega
            simp [sufOf, pSuf', h1, h2]
          · by_cases h2 : t.val < d - n
            · have h0 : (⟨t.val - (d - (n + 1)), by have ht' := t.isLt; omega⟩ : Fin (n + 1)) = 0 :=
                Fin.ext (by simp; omega)
              simp only [sufOf, pSuf', h1, h2, ↓reduceDIte, h0, piEqv, Equiv.coe_fn_mk,
                Fin.cons_zero]
            · have hne : (⟨t.val - (d - (n + 1)), by have ht' := t.isLt; omega⟩ : Fin (n + 1)) =
                  Fin.succ ⟨t.val - (d - n), by have ht' := t.isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              simp only [sufOf, h1, h2, ↓reduceDIte, hne, piEqv, Equiv.coe_fn_mk, Fin.cons_succ]
        let refSuf : Fin d → Fin (2 ^ m) := fun t =>
          if ht : t.val < d - (n + 1) then pSuf ⟨t.val, ht⟩ else ⟨0, Nat.two_pow_pos m⟩
        have hagree : ∀ c0 rest (j : Fin k), j.val < idx0.val →
            refB bi (sufOf c0 rest) j = refB bi refSuf j := by
          intro c0 rest j hj
          simp only [refB, eqv, Equiv.coe_fn_mk]
          split_ifs with h1 h2
          · rfl
          · rfl
          · have ht : j.val - (i.val + 1) < d - (n + 1) := by simp only [idx0] at hj; omega
            simp [sufOf, refSuf, ht]
        have hrtA : ∀ c0 rest (j : Fin k), j.val ≤ idx0.val →
            realTranscript V x r (refB bi (sufOf c0 rest)) j =
            realTranscript V x r (refB bi refSuf) j := by
          intro c0 rest j hj
          simp only [realTranscript, proverPrefixWords]
          congr 2
          exact congrArg List.ofFn (funext fun u =>
            congrArg (wordOfFin m) (hagree c0 rest _ (Nat.lt_of_lt_of_le u.isLt hj)))
        have htpA : ∀ c0 rest,
            transcriptPrefix (realTranscript V x r (refB bi (sufOf c0 rest)))
              (refB bi (sufOf c0 rest)) idx0 =
            transcriptPrefix (realTranscript V x r (refB bi refSuf))
              (refB bi refSuf) idx0 := by
          intro c0 rest
          simp only [transcriptPrefix]
          exact congrArg List.ofFn (funext fun u =>
            Prod.ext (hrtA c0 rest _ (Nat.le_of_lt u.isLt))
              (congrArg (wordOfFin m) (hagree c0 rest _ u.isLt)))
        have hval0 : ∀ c0 rest, refB bi (sufOf c0 rest) idx0 = c0 := by
          intro c0 rest
          simp only [refB, eqv, Equiv.coe_fn_mk, idx0]
          have h1 : ¬(i.val + 1 + (d - (n + 1)) < i.val) := by omega
          have h2 : ¬(i.val + 1 + (d - (n + 1)) = i.val) := by omega
          simp only [h1, h2, ↓reduceDIte]
          rw [hsufOf_eq]
          have hsub : i.val + 1 + (d - (n + 1)) - (i.val + 1) = d - (n + 1) := by omega
          have ht2 : d - (n + 1) < d - n := by omega
          have ht1 : ¬(d - (n + 1) < d - (n + 1)) := lt_irrefl _
          simp only [hsub, ht2, ↓reduceDIte, pSuf', ht1]
        have hfactor : ∀ c0 rest,
            (∏ j : Fin (n + 1),
              let idx : Fin k := ⟨i.val + 1 + (d - (n + 1)) + j.val, by have hj := j.isLt; omega⟩
              P.prob x idx (transcriptPrefix (realTranscript V x r (refB bi (sufOf c0 rest)))
                (refB bi (sufOf c0 rest)) idx)
                (realTranscript V x r (refB bi (sufOf c0 rest)) idx)
                (refB bi (sufOf c0 rest) idx)) =
            P.prob x idx0 (transcriptPrefix (realTranscript V x r (refB bi refSuf))
              (refB bi refSuf) idx0)
              (realTranscript V x r (refB bi refSuf) idx0) c0 *
            (∏ j : Fin n,
              let suf' : Fin d → Fin (2 ^ m) := fun t =>
                if ht : t.val < d - n then pSuf' c0 ⟨t.val, ht⟩
                else rest ⟨t.val - (d - n), by have ht' := t.isLt; omega⟩
              let idx : Fin k := ⟨i.val + 1 + (d - n) + j.val, by have hj := j.isLt; omega⟩
              P.prob x idx (transcriptPrefix (realTranscript V x r (refB bi suf')) (refB bi suf') idx)
                (realTranscript V x r (refB bi suf') idx) (refB bi suf' idx)) := by
          intro c0 rest
          rw [Fin.prod_univ_succ]
          congr 1
          · have hidx0' : (⟨i.val + 1 + (d - (n + 1)) + (0 : Fin (n + 1)).val,
                by omega⟩ : Fin k) = idx0 := Fin.ext (by simp [idx0])
            simp only [hidx0', htpA, hrtA c0 rest idx0 le_rfl, hval0]
          · refine Finset.prod_congr rfl fun j _ => ?_
            have hsEq : sufOf c0 rest = fun t : Fin d =>
                if ht : t.val < d - n then pSuf' c0 ⟨t.val, ht⟩
                else rest ⟨t.val - (d - n), by have ht' := t.isLt; omega⟩ := funext (hsufOf_eq c0 rest)
            have hidxS : (⟨i.val + 1 + (d - (n + 1)) + j.succ.val, by have hj := j.isLt; omega⟩ : Fin k) =
                ⟨i.val + 1 + (d - n) + j.val, by have hj := j.isLt; omega⟩ :=
              Fin.ext (by simp; omega)
            simp only [hsEq, hidxS]
        calc
          ∑ c0 : Fin (2 ^ m), ∑ rest : Fin n → Fin (2 ^ m),
              (∏ j : Fin (n + 1),
                let idx : Fin k := ⟨i.val + 1 + (d - (n + 1)) + j.val, by have hj := j.isLt; omega⟩
                P.prob x idx (transcriptPrefix (realTranscript V x r (refB bi (sufOf c0 rest)))
                  (refB bi (sufOf c0 rest)) idx)
                  (realTranscript V x r (refB bi (sufOf c0 rest)) idx)
                  (refB bi (sufOf c0 rest) idx))
              = ∑ c0 : Fin (2 ^ m),
                  P.prob x idx0 (transcriptPrefix (realTranscript V x r (refB bi refSuf))
                    (refB bi refSuf) idx0)
                    (realTranscript V x r (refB bi refSuf) idx0) c0 * 1 := by
                refine Finset.sum_congr rfl fun c0 _ => ?_
                simp_rw [hfactor c0]
                rw [← Finset.mul_sum, ihn (by omega) (pSuf' c0)]
          _ = 1 := by simp only [mul_one]; exact P.prob_sum_one x idx0 _ _
  -- Split `proverPathProb` into prefix (`< i`), round `i`, and suffix (`> i`).
  let prefProd : ℚ :=
    (∏ j : Fin i.val,
      let idx : Fin k := ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
      P.prob x idx (transcriptPrefix (realTranscript V x r baseB) baseB idx)
        (realTranscript V x r baseB idx) (baseB idx)) / (2 ^ q : ℚ)
  have hreal_split : ∀ bi suf,
      realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf) =
      prefProd * P.prob x i (transcriptPrefix (realTranscript V x r baseB) baseB i)
        (realTranscript V x r baseB i) bi *
      (∏ j : Fin d,
        let idx : Fin k := ⟨i.val + 1 + j.val, by have hj := j.isLt; omega⟩
        P.prob x idx (transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) idx)
          (realTranscript V x r (refB bi suf) idx) (refB bi suf idx)) := by
    intro bi suf
    simp only [realProb, verifierConsistent, ↓reduceIte, proverPathProb, prefProd]
    let idxEqv : (Fin i.val ⊕ (Unit ⊕ Fin d)) ≃ Fin k :=
      { toFun := fun
          | Sum.inl j => ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
          | Sum.inr (Sum.inl ()) => i
          | Sum.inr (Sum.inr j) => ⟨i.val + 1 + j.val, by have hj := j.isLt; omega⟩
        invFun := fun j =>
          if h1 : j.val < i.val then Sum.inl ⟨j.val, h1⟩
          else if h2 : j.val = i.val then Sum.inr (Sum.inl ())
          else Sum.inr (Sum.inr ⟨j.val - (i.val + 1), by have hj := j.isLt; omega⟩)
        left_inv := fun
          | Sum.inl j => by simp [j.isLt]
          | Sum.inr (Sum.inl ()) => by simp
          | Sum.inr (Sum.inr j) => by
              have h1 : ¬(i.val + 1 + j.val < i.val) := by omega
              have h2 : ¬(i.val + 1 + j.val = i.val) := by omega
              simp only [h1, h2, ↓reduceDIte]
              congr 2; apply Fin.ext; simp
        right_inv := fun j => by
          by_cases h1 : j.val < i.val
          · simp [h1]
          · by_cases h2 : j.val = i.val
            · have hji : j = i := Fin.ext h2
              subst hji; simp
            · simp only [h1, h2, ↓reduceDIte]; apply Fin.ext; simp; omega }
    rw [← Fintype.prod_equiv idxEqv _ _ (fun _ => rfl), Fintype.prod_sum_type,
      Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    have hpre : (∏ j : Fin i.val,
        P.prob x (idxEqv (Sum.inl j))
          (transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) (idxEqv (Sum.inl j)))
          (realTranscript V x r (refB bi suf) (idxEqv (Sum.inl j)))
          (refB bi suf (idxEqv (Sum.inl j)))) =
        ∏ j : Fin i.val,
          let idx : Fin k := ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
          P.prob x idx (transcriptPrefix (realTranscript V x r baseB) baseB idx)
            (realTranscript V x r baseB idx) (baseB idx) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hlt : j.val < i.val := j.isLt
      change P.prob x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
          (transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf)
            ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
          (realTranscript V x r (refB bi suf) ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
          (refB bi suf ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) = _
      rw [htp_eq bi suf _ (Nat.le_of_lt hlt), hrt_eq bi suf _ (Nat.le_of_lt hlt),
        hpref_eq bi suf _ hlt]
    have hmid : P.prob x (idxEqv (Sum.inr (Sum.inl ())))
          (transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf)
            (idxEqv (Sum.inr (Sum.inl ()))))
          (realTranscript V x r (refB bi suf) (idxEqv (Sum.inr (Sum.inl ()))))
          (refB bi suf (idxEqv (Sum.inr (Sum.inl ())))) =
        P.prob x i (transcriptPrefix (realTranscript V x r baseB) baseB i)
          (realTranscript V x r baseB i) bi := by
      have hbi : refB bi suf i = bi := by simp [refB, eqv]
      change P.prob x i (transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i)
        (realTranscript V x r (refB bi suf) i) (refB bi suf i) = _
      rw [htp_eq bi suf i le_rfl, hrt_eq bi suf i le_rfl, hbi]
    rw [hpre, hmid]
    dsimp only [idxEqv, Equiv.coe_fn_mk, q]
    ring
  by_cases hcond : transcriptPrefix (realTranscript V x r baseB) baseB i = hist ∧
      realTranscript V x r baseB i = a
  · have hcond_all : ∀ bi suf,
        transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i = hist ∧
        realTranscript V x r (refB bi suf) i = a := fun bi suf => by
      rw [htp_eq bi suf i le_rfl, hrt_eq bi suf i le_rfl]; exact hcond
    have hLHS : (∑ bi : Fin (2 ^ m), ∑ suf : Fin d → Fin (2 ^ m),
        if transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i = hist ∧
            realTranscript V x r (refB bi suf) i = a ∧ refB bi suf i = b then
          realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf)
        else 0) = prefProd * P.prob x i hist a b := by
      have hbi_eq : ∀ bi suf, refB bi suf i = bi := fun bi suf => by simp [refB, eqv]
      calc
        _ = ∑ bi : Fin (2 ^ m),
              if bi = b then
                ∑ suf : Fin d → Fin (2 ^ m),
                  realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf)
              else 0 := by
              refine Finset.sum_congr rfl fun bi _ => ?_
              by_cases hb : bi = b
              · simp only [hb, ↓reduceIte]
                refine Finset.sum_congr rfl fun suf _ => ?_
                have hc := hcond_all b suf
                simp [hc.1, hc.2, hbi_eq]
              · simp only [hb, ↓reduceIte]
                refine Finset.sum_eq_zero fun suf _ => ?_
                simp [hbi_eq, hb]
        _ = ∑ suf : Fin d → Fin (2 ^ m),
              realProb P x r (realTranscript V x r (refB b suf)) (refB b suf) := by simp
        _ = prefProd * P.prob x i hist a b := by
              simp_rw [hreal_split b, hcond.1, hcond.2, ← Finset.mul_sum, hsuf_sum b, mul_one]
    have hRHS : (∑ bi : Fin (2 ^ m), ∑ suf : Fin d → Fin (2 ^ m),
        if transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i = hist ∧
            realTranscript V x r (refB bi suf) i = a then
          realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf)
        else 0) = prefProd := by
      calc
        _ = ∑ bi : Fin (2 ^ m), ∑ suf : Fin d → Fin (2 ^ m),
              realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf) := by
              refine Finset.sum_congr rfl fun bi _ => Finset.sum_congr rfl fun suf _ => ?_
              have hc := hcond_all bi suf
              simp [hc.1, hc.2]
        _ = ∑ bi : Fin (2 ^ m), prefProd * P.prob x i hist a bi := by
              refine Finset.sum_congr rfl fun bi _ => ?_
              simp_rw [hreal_split bi, hcond.1, hcond.2, ← Finset.mul_sum, hsuf_sum bi, mul_one]
        _ = prefProd := by
              rw [← Finset.mul_sum, P.prob_sum_one, mul_one]
    change (∑ bi : Fin (2 ^ m), ∑ suf : Fin d → Fin (2 ^ m),
        if transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i = hist ∧
            realTranscript V x r (refB bi suf) i = a ∧ refB bi suf i = b then
          realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf)
        else 0) =
      P.prob x i hist a b *
        (∑ bi : Fin (2 ^ m), ∑ suf : Fin d → Fin (2 ^ m),
          if transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i = hist ∧
              realTranscript V x r (refB bi suf) i = a then
            realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf)
          else 0)
    rw [hLHS, hRHS, mul_comm]
  · have hzero1 : (∑ bi : Fin (2 ^ m), ∑ suf : Fin d → Fin (2 ^ m),
        if transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i = hist ∧
            realTranscript V x r (refB bi suf) i = a ∧ refB bi suf i = b then
          realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun bi _ => Finset.sum_eq_zero fun suf _ => ?_
      rw [htp_eq bi suf i le_rfl, hrt_eq bi suf i le_rfl]
      have hnc : ¬(transcriptPrefix (realTranscript V x r baseB) baseB i = hist ∧
          realTranscript V x r baseB i = a ∧ refB bi suf i = b) := fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩
      simp [hnc]
    have hzero2 : (∑ bi : Fin (2 ^ m), ∑ suf : Fin d → Fin (2 ^ m),
        if transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i = hist ∧
            realTranscript V x r (refB bi suf) i = a then
          realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun bi _ => Finset.sum_eq_zero fun suf _ => ?_
      rw [htp_eq bi suf i le_rfl, hrt_eq bi suf i le_rfl]
      simp [hcond]
    change (∑ bi : Fin (2 ^ m), ∑ suf : Fin d → Fin (2 ^ m),
        if transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i = hist ∧
            realTranscript V x r (refB bi suf) i = a ∧ refB bi suf i = b then
          realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf)
        else 0) =
      P.prob x i hist a b *
        (∑ bi : Fin (2 ^ m), ∑ suf : Fin d → Fin (2 ^ m),
          if transcriptPrefix (realTranscript V x r (refB bi suf)) (refB bi suf) i = hist ∧
              realTranscript V x r (refB bi suf) i = a then
            realProb P x r (realTranscript V x r (refB bi suf)) (refB bi suf)
          else 0)
    rw [hzero1, hzero2, mul_zero]

/-- **Yes-Instance Transition Agreement:**
When `S` matches `(P, V)(x)`, at every round `i` and every reachable `(hist, a)` (i.e.
`|prefixASet| > 0`), `(simProver S).prob x i hist a b = P.prob x i hist a b`. -/
theorem simProver_prob_eq_on_yes {k : Nat} {V : RoundVerifier k}
    {P : RoundProver V} {S : PZKSimulator V} {x : Word}
    (hNA : (1 : ℚ) / 2 ≤ nonAbortFrac S x)
    (hMatch : ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec)
    {i : Fin k} {hist : List (Word × Word)} {a : Word}
    (hpos : 0 < (prefixASet S x i hist a).card)
    (b : Fin (2 ^ V.msgLen.eval x.length)) :
    (simProver S).prob x i hist a b = P.prob x i hist a b := by
  have hNpos : (0 : ℚ) < ((nonAbortSet S x).card : ℚ) := by
    by_contra h0; push Not at h0
    have hc : (nonAbortSet S x).card = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    simp only [nonAbortFrac, hc, Nat.cast_zero, zero_div] at hNA
    linarith
  have hA := prefixSet_prob_on_yes hNA hMatch i hist a
  have hAB := prefixABSet_prob_on_yes hNA hMatch i hist a b
  have hfac := sum_realProb_prefixAB_eq_mul_prefixA P x i hist a b
  rw [← hA, ← hAB] at hfac
  simp only [simProver, Nat.ne_of_gt hpos, ↓reduceIte]
  have hApos : (0 : ℚ) < ((prefixASet S x i hist a).card : ℚ) := by exact_mod_cast hpos
  field_simp [ne_of_gt hNpos, ne_of_gt hApos] at hfac ⊢
  linarith

/-- **Yes-Instance Path-Probability Equality:**
When `S` matches `(P, V)(x)`, for every coin `ρ` with `simConsistent S x ρ = some (r, aVec, bVec)`,
`proverPathProb (simProver S) x aVec bVec = proverPathProb P x aVec bVec`. -/
theorem simProver_pathProb_eq_on_yes {k : Nat} {V : RoundVerifier k}
    {P : RoundProver V} {S : PZKSimulator V} {x : Word}
    (hNA : (1 : ℚ) / 2 ≤ nonAbortFrac S x)
    (hMatch : ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec)
    {ρ : Fin (2 ^ S.simCoinLen.eval x.length)}
    {r : Fin (2 ^ V.coinLen.eval x.length)} {aVec : Fin k → Word}
    {bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)}
    (hρ : simConsistent S x ρ = some (r, aVec, bVec)) :
    proverPathProb (simProver S) x aVec bVec = proverPathProb P x aVec bVec := by
  unfold proverPathProb
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < (prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card :=
    Finset.card_pos.mpr ⟨ρ, by simp [prefixASet, hρ]⟩
  exact simProver_prob_eq_on_yes hNA hMatch hpos (bVec i)

/-- **Yes-Instance Exact Acceptance-Probability Theorem:**
When `S` matches `(P, V)(x)`, Fortnow's simulator-derived prover `simProver S` achieves the exact
same acceptance probability as the honest prover `P`. -/
theorem simProver_acceptProb_eq_on_yes {k : Nat} {V : RoundVerifier k}
    {P : RoundProver V} {S : PZKSimulator V} {x : Word}
    (hNA : (1 : ℚ) / 2 ≤ nonAbortFrac S x)
    (hMatch : ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) :
    acceptProb (simProver S) x = acceptProb P x := by
  have hcons := simConsistent_eq_simOutput_on_yes hNA hMatch
  have hNpos : (0 : ℚ) < ((nonAbortSet S x).card : ℚ) := by
    by_contra h0; push Not at h0
    have hc : (nonAbortSet S x).card = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    simp only [nonAbortFrac, hc, Nat.cast_zero, zero_div] at hNA
    linarith
  have hreal_eq_pos : ∀ (r : Fin (2 ^ V.coinLen.eval x.length))
      (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)),
      0 < realProb P x r (realTranscript V x r bVec) bVec →
      realProb (simProver S) x r (realTranscript V x r bVec) bVec =
      realProb P x r (realTranscript V x r bVec) bVec := by
    intro r bVec hpos
    rw [← hMatch r (realTranscript V x r bVec) bVec] at hpos
    unfold simCondProb at hpos
    have hcard_pos : 0 < (Finset.univ.filter (fun ρ =>
        simOutput S x ρ = some (r, realTranscript V x r bVec, bVec))).card := by
      by_contra h0
      have hc : (Finset.univ.filter (fun ρ =>
          simOutput S x ρ = some (r, realTranscript V x r bVec, bVec))).card = 0 :=
        Nat.eq_zero_of_not_pos h0
      simp [hc] at hpos
    rcases Finset.card_pos.mp hcard_pos with ⟨ρ, hρ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    have hρc : simConsistent S x ρ = some (r, realTranscript V x r bVec, bVec) := by
      rw [hcons ρ, hρ]
    simp only [realProb, verifierConsistent, ↓reduceIte]
    rw [simProver_pathProb_eq_on_yes hNA hMatch hρc]
  have hreal_ge : ∀ (r : Fin (2 ^ V.coinLen.eval x.length))
      (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)),
      realProb P x r (realTranscript V x r bVec) bVec ≤
      realProb (simProver S) x r (realTranscript V x r bVec) bVec := by
    intro r bVec
    by_cases hp0 : realProb P x r (realTranscript V x r bVec) bVec = 0
    · rw [hp0]; exact realProb_nonneg (simProver S) x r _ bVec
    · exact le_of_eq (hreal_eq_pos r bVec
        (lt_of_le_of_ne (realProb_nonneg P x r _ bVec) (Ne.symm hp0))).symm
  have hreal_eq : ∀ (r : Fin (2 ^ V.coinLen.eval x.length))
      (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)),
      realProb (simProver S) x r (realTranscript V x r bVec) bVec =
      realProb P x r (realTranscript V x r bVec) bVec := by
    have hsum_diff : ∑ p : Fin (2 ^ V.coinLen.eval x.length) ×
        (Fin k → Fin (2 ^ V.msgLen.eval x.length)),
        (realProb (simProver S) x p.1 (realTranscript V x p.1 p.2) p.2 -
         realProb P x p.1 (realTranscript V x p.1 p.2) p.2) = 0 := by
      rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
        sum_realProb_eq_one (simProver S) x, sum_realProb_eq_one P x, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sub_nonneg.mpr (hreal_ge p.1 p.2))).mp
      hsum_diff
    intro r bVec
    exact sub_eq_zero.mp (hzero (r, bVec) (Finset.mem_univ _))
  unfold acceptProb
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun bVec _ => ?_
  split_ifs <;> simp [hreal_eq]

/-- **Yes-Instance Exact Pointwise Invariant (`fortnowRatio = N / 2^q`):**
When `S` matches `(P, V)(x)`, for EVERY non-aborting simulator coin `ρ ∈ consistentSet S x`,
`fortnowRatio S x ρ = |consistentSet S x| / 2^q` identically! -/
theorem fortnowRatio_eq_on_yes {k : Nat} {V : RoundVerifier k}
    {P : RoundProver V} {S : PZKSimulator V} {x : Word}
    (hNA : (1 : ℚ) / 2 ≤ nonAbortFrac S x)
    (hMatch : ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec)
    {ρ : Fin (2 ^ S.simCoinLen.eval x.length)} (hρ : ρ ∈ consistentSet S x) :
    fortnowRatio S x ρ = ((consistentSet S x).card : ℚ) / (2 ^ V.coinLen.eval x.length : ℚ) := by
  have hcons := simConsistent_eq_simOutput_on_yes hNA hMatch
  have hset_eq : consistentSet S x = nonAbortSet S x := by
    ext ρ'; simp [consistentSet, nonAbortSet, hcons]
  have hNpos : (0 : ℚ) < ((nonAbortSet S x).card : ℚ) := by
    by_contra h0; push Not at h0
    have hc : (nonAbortSet S x).card = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    simp only [nonAbortFrac, hc, Nat.cast_zero, zero_div] at hNA
    linarith
  simp only [consistentSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
  cases h : simConsistent S x ρ with
  | none => simp [h] at hρ
  | some v =>
      rcases v with ⟨r, aVec, bVec⟩
      have hvc : verifierConsistent V x r aVec bVec :=
        ((simConsistent_eq_some_iff S x ρ r aVec bVec).mp h).2
      have hpath := simProver_pathProb_eq_on_yes hNA hMatch h
      have hpath_pos : 0 < proverPathProb P x aVec bVec := by
        rw [← hpath]; exact proverPathProb_simProver_pos S x h
      have hcond := hMatch r aVec bVec
      simp only [simCondProb, realProb, hvc, ↓reduceIte] at hcond
      have hexact : exactViewSet S x r aVec bVec =
          Finset.univ.filter (fun ρ' => simOutput S x ρ' = some (r, aVec, bVec)) := by
        ext ρ'; simp [exactViewSet, hcons]
      simp only [fortnowRatio, h, hpath, hexact, hset_eq]
      have hqpos : (2 ^ V.coinLen.eval x.length : ℚ) ≠ 0 := by positivity
      field_simp [ne_of_gt hNpos, ne_of_gt hpath_pos, hqpos] at hcond ⊢
      linarith

/-- **No-Instance Exact Soundness Divergence Bound (Accepting Coins):**
Unconditionally for ANY `k`-round verifier `V`, ANY simulator `S`, and ANY input `x`:
`∑ ρ ∈ accSet S x, 1 / fortnowRatio S x ρ ≤ 2^q * acceptProb (simProver S) x`. -/
theorem sum_inv_fortnowRatio_acc_le {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) :
    ∑ ρ ∈ accSet S x, (1 : ℚ) / fortnowRatio S x ρ ≤
      (2 ^ V.coinLen.eval x.length : ℚ) * acceptProb (simProver S) x := by
  let q := V.coinLen.eval x.length
  let m := V.msgLen.eval x.length
  have hpart : accSet S x =
      (Finset.univ : Finset (Fin (2 ^ q) × (Fin k → Fin (2 ^ m)))).biUnion (fun p =>
        if verifierAccepts V x p.1 p.2 = true then
          exactViewSet S x p.1 (realTranscript V x p.1 p.2) p.2
        else ∅) := by
    ext ρ
    simp only [accSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      exactViewSet]
    constructor
    · intro h
      cases hc : simConsistent S x ρ with
      | none => simp [hc] at h
      | some v =>
          rcases v with ⟨r, aVec, bVec⟩
          simp only [hc] at h
          have hvc : realTranscript V x r bVec = aVec :=
            ((simConsistent_eq_some_iff S x ρ r aVec bVec).mp hc).2
          refine ⟨(r, bVec), ?_⟩
          simp [h, hvc, hc]
    · rintro ⟨⟨r, bVec⟩, hp⟩
      by_cases hacc : verifierAccepts V x r bVec = true
      · simp only [hacc, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp, hacc]
      · simp [hacc] at hp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 ^ q) × (Fin k → Fin (2 ^ m)))))
      (fun p : Fin (2 ^ q) × (Fin k → Fin (2 ^ m)) =>
        if verifierAccepts V x p.1 p.2 = true then
          exactViewSet S x p.1 (realTranscript V x p.1 p.2) p.2 else ∅) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    dsimp only at h1 h2
    by_cases ha1 : verifierAccepts V x p₁.1 p₁.2 = true
    · simp only [ha1, ↓reduceIte, exactViewSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      by_cases ha2 : verifierAccepts V x p₂.1 p₂.2 = true
      · simp only [ha2, ↓reduceIte, exactViewSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        have heq := h1.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact hne (Prod.ext heq.1 heq.2.2)
      · simp [ha2] at h2
    · simp [ha1] at h1
  rw [hpart, Finset.sum_biUnion hdisj, Fintype.sum_prod_type]
  unfold acceptProb
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun bVec _ => ?_
  split_ifs with hacc
  · simp only [realProb, verifierConsistent, ↓reduceIte]
    have hqpos : (2 ^ q : ℚ) ≠ 0 := by positivity
    have hmul : (2 ^ q : ℚ) * (proverPathProb (simProver S) x (realTranscript V x r bVec) bVec /
        (2 ^ q : ℚ)) = proverPathProb (simProver S) x (realTranscript V x r bVec) bVec := by
      field_simp [hqpos]
    rw [hmul]
    by_cases hemp : (exactViewSet S x r (realTranscript V x r bVec) bVec).card = 0
    · rw [Finset.card_eq_zero.mp hemp, Finset.sum_empty]
      exact proverPathProb_nonneg (simProver S) x _ bVec
    · have hcard_pos : ((exactViewSet S x r (realTranscript V x r bVec) bVec).card : ℚ) ≠ 0 := by
        exact_mod_cast hemp
      have hterm : ∀ ρ ∈ exactViewSet S x r (realTranscript V x r bVec) bVec,
          (1 : ℚ) / fortnowRatio S x ρ =
          proverPathProb (simProver S) x (realTranscript V x r bVec) bVec /
            ((exactViewSet S x r (realTranscript V x r bVec) bVec).card : ℚ) := by
        intro ρ hρ
        simp only [exactViewSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        unfold fortnowRatio
        rw [hρ]
        have hp_pos := proverPathProb_simProver_pos S x hρ
        field_simp [hcard_pos, ne_of_gt hp_pos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_pos]
      exact le_rfl
  · simp

/-- **No-Instance Exact Soundness Bound (Rejecting Coins):**
Unconditionally for ANY `k`-round verifier `V`, ANY simulator `S`, and ANY input `x`:
`∑ ρ ∈ badSet S x, 1 / fortnowRatio S x ρ ≤ 2^q`. -/
theorem sum_inv_fortnowRatio_bad_le {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) :
    ∑ ρ ∈ badSet S x, (1 : ℚ) / fortnowRatio S x ρ ≤ (2 ^ V.coinLen.eval x.length : ℚ) := by
  let q := V.coinLen.eval x.length
  let m := V.msgLen.eval x.length
  have hpart : badSet S x =
      (Finset.univ : Finset (Fin (2 ^ q) × (Fin k → Fin (2 ^ m)))).biUnion (fun p =>
        if verifierAccepts V x p.1 p.2 = false then
          exactViewSet S x p.1 (realTranscript V x p.1 p.2) p.2
        else ∅) := by
    ext ρ
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      exactViewSet]
    constructor
    · intro h
      cases hc : simConsistent S x ρ with
      | none => simp [hc] at h
      | some v =>
          rcases v with ⟨r, aVec, bVec⟩
          simp only [hc, Bool.not_eq_true'] at h
          have hvc : realTranscript V x r bVec = aVec :=
            ((simConsistent_eq_some_iff S x ρ r aVec bVec).mp hc).2
          refine ⟨(r, bVec), ?_⟩
          simp [h, hvc, hc]
    · rintro ⟨⟨r, bVec⟩, hp⟩
      by_cases hrej : verifierAccepts V x r bVec = false
      · simp only [hrej, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp, hrej]
      · simp [hrej] at hp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 ^ q) × (Fin k → Fin (2 ^ m)))))
      (fun p : Fin (2 ^ q) × (Fin k → Fin (2 ^ m)) =>
        if verifierAccepts V x p.1 p.2 = false then
          exactViewSet S x p.1 (realTranscript V x p.1 p.2) p.2 else ∅) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    dsimp only at h1 h2
    by_cases hr1 : verifierAccepts V x p₁.1 p₁.2 = false
    · simp only [hr1, ↓reduceIte, exactViewSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      by_cases hr2 : verifierAccepts V x p₂.1 p₂.2 = false
      · simp only [hr2, ↓reduceIte, exactViewSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        have heq := h1.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact hne (Prod.ext heq.1 heq.2.2)
      · simp [hr2] at h2
    · simp [hr1] at h1
  rw [hpart, Finset.sum_biUnion hdisj, Fintype.sum_prod_type]
  have htot : (2 ^ q : ℚ) =
      ∑ r : Fin (2 ^ q), ∑ bVec : Fin k → Fin (2 ^ m),
        proverPathProb (simProver S) x (realTranscript V x r bVec) bVec := by
    calc
      (2 ^ q : ℚ) = ∑ _r : Fin (2 ^ q), (1 : ℚ) := by simp
      _ = ∑ r : Fin (2 ^ q), ∑ bVec : Fin k → Fin (2 ^ m),
            proverPathProb (simProver S) x (realTranscript V x r bVec) bVec :=
          Finset.sum_congr rfl fun r _ => (sum_proverPathProb_realTranscript (simProver S) x r).symm
  rw [htot]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun bVec _ => ?_
  split_ifs with hrej
  · by_cases hemp : (exactViewSet S x r (realTranscript V x r bVec) bVec).card = 0
    · rw [Finset.card_eq_zero.mp hemp, Finset.sum_empty]
      exact proverPathProb_nonneg (simProver S) x _ bVec
    · have hcard_pos : ((exactViewSet S x r (realTranscript V x r bVec) bVec).card : ℚ) ≠ 0 := by
        exact_mod_cast hemp
      have hterm : ∀ ρ ∈ exactViewSet S x r (realTranscript V x r bVec) bVec,
          (1 : ℚ) / fortnowRatio S x ρ =
          proverPathProb (simProver S) x (realTranscript V x r bVec) bVec /
            ((exactViewSet S x r (realTranscript V x r bVec) bVec).card : ℚ) := by
        intro ρ hρ
        simp only [exactViewSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        unfold fortnowRatio
        rw [hρ]
        have hp_pos := proverPathProb_simProver_pos S x hρ
        field_simp [hcard_pos, ne_of_gt hp_pos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_pos]
      exact le_rfl
  · simp only [Finset.sum_empty]
    exact proverPathProb_nonneg (simProver S) x _ bVec

/-- Set of simulator coin pairs colliding on their simulated verifier random tape `r`. -/
def simCollisionSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) :
    Finset (Fin (2 ^ S.simCoinLen.eval x.length) × Fin (2 ^ S.simCoinLen.eval x.length)) :=
  Finset.univ.filter (fun p =>
    (match simConsistent S x p.1, simConsistent S x p.2 with
    | some (r₁, _, _), some (r₂, _, _) => decide (r₁ = r₂)
    | _, _ => false) = true)

/-- **Pure `ℚ` 1-Round Public-Coin Collision-Count Gap Theorem (Logarithm-Free):**
For any 1-round public-coin verifier (`V.vMsg x rW _ = rW`) and simulator `S`:
1. On any YES-instance matching `(P, V)(x)`, `|simCollisionSet S x| ≤ (2^s)^2 / 2^q`.
2. On any NO-instance with `acceptProb (simProver S) x ≤ eps` (`eps > 0`) and
   `|accSet S x| ≥ 2^s / 8`, `|simCollisionSet S x| ≥ (2^s)^2 / (64 * eps * 2^q)`. -/
theorem publicCoin_collision_gap {V : RoundVerifier 1}
    (hpub : ∀ x rW prevW, V.vMsg x rW prevW = rW)
    (S : PZKSimulator V) (x : Word) :
    (∀ (P : RoundProver V),
      (1 : ℚ) / 2 ≤ nonAbortFrac S x →
      (∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) →
      ((simCollisionSet S x).card : ℚ) ≤
        ((2 ^ S.simCoinLen.eval x.length : ℚ) ^ 2) / (2 ^ V.coinLen.eval x.length : ℚ)) ∧
    (∀ eps : ℚ, 0 < eps →
      acceptProb (simProver S) x ≤ eps →
      (2 ^ S.simCoinLen.eval x.length : ℚ) / 8 ≤ ((accSet S x).card : ℚ) →
      ((2 ^ S.simCoinLen.eval x.length : ℚ) ^ 2) /
          (64 * eps * (2 ^ V.coinLen.eval x.length : ℚ)) ≤
        ((simCollisionSet S x).card : ℚ)) := by
  let q := V.coinLen.eval x.length
  let s := S.simCoinLen.eval x.length
  let rBucket (r : Fin (2 ^ q)) : Finset (Fin (2 ^ s)) :=
    Finset.univ.filter (fun ρ =>
      (match simConsistent S x ρ with
      | some (r', _, _) => decide (r' = r)
      | none => false) = true)
  have hcoll_eq : ((simCollisionSet S x).card : ℚ) =
      ∑ r : Fin (2 ^ q), ((rBucket r).card : ℚ) ^ 2 := by
    have hpart : simCollisionSet S x =
        Finset.univ.biUnion (fun r : Fin (2 ^ q) => rBucket r ×ˢ rBucket r) := by
      ext ⟨ρ₁, ρ₂⟩
      simp only [simCollisionSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, rBucket]
      cases h1 : simConsistent S x ρ₁ <;> cases h2 : simConsistent S x ρ₂ <;> simp
      rename_i v₁ v₂
      rcases v₁ with ⟨r₁, a₁, b₁⟩
      rcases v₂ with ⟨r₂, a₂, b₂⟩
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 ^ q))))
        (fun r => rBucket r ×ˢ rBucket r) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_product, rBucket, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hc : simConsistent S x p.1 with
      | none => simp [hc] at h1
      | some v =>
          rcases v with ⟨r, _, _⟩
          simp only [hc, decide_eq_true_eq] at h1 h2
          exact hne (h1.1.symm.trans h2.1)
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finset.card_product, sq]
  constructor
  · intro P hNA hMatch
    have hcons := simConsistent_eq_simOutput_on_yes hNA hMatch
    have hNle : ((nonAbortSet S x).card : ℚ) ≤ (2 ^ s : ℚ) := by
      have hc : (nonAbortSet S x).card ≤ 2 ^ s :=
        le_trans (Finset.card_filter_le _ _) (by simp [s])
      exact_mod_cast hc
    have hNpos : (0 : ℚ) < ((nonAbortSet S x).card : ℚ) := by
      by_contra h0; push Not at h0
      have hc : (nonAbortSet S x).card = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
      simp only [nonAbortFrac, hc, Nat.cast_zero, zero_div] at hNA
      linarith
    have hrb : ∀ r : Fin (2 ^ q),
        ((rBucket r).card : ℚ) = ((nonAbortSet S x).card : ℚ) / (2 ^ q : ℚ) := by
      intro r
      let m := V.msgLen.eval x.length
      have hrb_part : rBucket r =
          Finset.univ.biUnion (fun bVec : Fin 1 → Fin (2 ^ m) =>
            Finset.univ.filter (fun ρ =>
              simOutput S x ρ = some (r, realTranscript V x r bVec, bVec))) := by
        ext ρ
        simp only [rBucket, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hcons]
        constructor
        · intro h
          cases ho : simOutput S x ρ with
          | none => simp [ho] at h
          | some v =>
              rcases v with ⟨r', aVec, bVec⟩
              simp only [ho, decide_eq_true_eq] at h
              subst h
              have hsc : simConsistent S x ρ = some (r', aVec, bVec) := by rw [hcons ρ, ho]
              have hvc : realTranscript V x r' bVec = aVec :=
                ((simConsistent_eq_some_iff S x ρ r' aVec bVec).mp hsc).2
              exact ⟨bVec, by simp [hvc]⟩
        · rintro ⟨bVec, hp⟩
          simp [hp]
      have hrb_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 1 → Fin (2 ^ m))))
          (fun bVec => Finset.univ.filter (fun ρ =>
            simOutput S x ρ = some (r, realTranscript V x r bVec, bVec))) := by
        intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ρ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have heq := h1.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact hne heq.2.2
      have hdiv : ((rBucket r).card : ℚ) / ((nonAbortSet S x).card : ℚ) = (1 : ℚ) / (2 ^ q : ℚ) := by
        rw [hrb_part, Finset.card_biUnion hrb_disj, Nat.cast_sum, Finset.sum_div]
        calc
          ∑ bVec : Fin 1 → Fin (2 ^ m), simCondProb S x r (realTranscript V x r bVec) bVec
              = ∑ bVec : Fin 1 → Fin (2 ^ m),
                  realProb P x r (realTranscript V x r bVec) bVec :=
                Finset.sum_congr rfl fun bVec _ => hMatch r _ bVec
          _ = (∑ bVec : Fin 1 → Fin (2 ^ m),
                proverPathProb P x (realTranscript V x r bVec) bVec) / (2 ^ q : ℚ) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun bVec _ => by simp [realProb, verifierConsistent, q]
          _ = (1 : ℚ) / (2 ^ q : ℚ) := by rw [sum_proverPathProb_realTranscript]
      field_simp [ne_of_gt hNpos, (by positivity : (2 ^ q : ℚ) ≠ 0)] at hdiv ⊢
      linarith
    rw [hcoll_eq]
    calc
      ∑ r : Fin (2 ^ q), ((rBucket r).card : ℚ) ^ 2
          = ∑ _r : Fin (2 ^ q), (((nonAbortSet S x).card : ℚ) / (2 ^ q : ℚ)) ^ 2 :=
            Finset.sum_congr rfl fun r _ => by rw [hrb r]
      _ = ((nonAbortSet S x).card : ℚ) ^ 2 / (2 ^ q : ℚ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hqpos : (2 ^ q : ℚ) ≠ 0 := by positivity
            push_cast
            field_simp [hqpos]
      _ ≤ (2 ^ s : ℚ) ^ 2 / (2 ^ q : ℚ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith [Nat.cast_nonneg (α := ℚ) (nonAbortSet S x).card]
  · intro eps heps hsnd hacc_ge
    have hratio_eq : ∀ ρ ∈ accSet S x,
        match simConsistent S x ρ with
        | some (r, _, _) => fortnowRatio S x ρ = ((rBucket r).card : ℚ)
        | none => False := by
      intro ρ hρ
      simp only [accSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      cases hc : simConsistent S x ρ with
      | none => simp [hc] at hρ
      | some v =>
          rcases v with ⟨r, aVec, bVec⟩
          have hvc : realTranscript V x r bVec = aVec :=
            ((simConsistent_eq_some_iff S x ρ r aVec bVec).mp hc).2
          have ha0 : aVec 0 = wordOfFin q r := by
            rw [← hvc]; simp [realTranscript, hpub, q]
          have hAeq : prefixASet S x 0 (transcriptPrefix aVec bVec 0) (aVec 0) = rBucket r := by
            ext ρ'
            simp only [prefixASet, rBucket, Finset.mem_filter, Finset.mem_univ, true_and]
            cases hc' : simConsistent S x ρ' with
            | none => simp
            | some v' =>
                rcases v' with ⟨r', aVec', bVec'⟩
                have hvc' : realTranscript V x r' bVec' = aVec' :=
                  ((simConsistent_eq_some_iff S x ρ' r' aVec' bVec').mp hc').2
                have ha0' : aVec' 0 = wordOfFin q r' := by
                  rw [← hvc']; simp [realTranscript, hpub, q]
                have htp0 : transcriptPrefix aVec' bVec' 0 = transcriptPrefix aVec bVec 0 := by
                  simp [transcriptPrefix]
                simp only [decide_eq_true_eq, htp0, true_and, ha0, ha0']
                exact ⟨fun heq => wordOfFin_injective q heq, fun heq => by rw [heq]⟩
          have hABeq : prefixABSet S x 0 (transcriptPrefix aVec bVec 0) (aVec 0) (bVec 0) =
              exactViewSet S x r aVec bVec := by
            ext ρ'
            simp only [prefixABSet, exactViewSet, Finset.mem_filter, Finset.mem_univ, true_and]
            cases hc' : simConsistent S x ρ' with
            | none => simp
            | some v' =>
                rcases v' with ⟨r', aVec', bVec'⟩
                have hvc' : realTranscript V x r' bVec' = aVec' :=
                  ((simConsistent_eq_some_iff S x ρ' r' aVec' bVec').mp hc').2
                have ha0' : aVec' 0 = wordOfFin q r' := by
                  rw [← hvc']; simp [realTranscript, hpub, q]
                have htp0 : transcriptPrefix aVec' bVec' 0 = transcriptPrefix aVec bVec 0 := by
                  simp [transcriptPrefix]
                simp only [decide_eq_true_eq, htp0, true_and, Option.some.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨ha, hb⟩
                  have hr : r' = r := wordOfFin_injective q (by rw [← ha0', ha, ha0])
                  have haV : aVec' = aVec := funext fun j => by
                    have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact ha
                  have hbV : bVec' = bVec := funext fun j => by
                    have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hb
                  exact ⟨hr, haV, hbV⟩
                · rintro ⟨rfl, rfl, rfl⟩
                  exact ⟨rfl, rfl⟩
          unfold fortnowRatio
          rw [hc]
          have hApos : 0 < (rBucket r).card := Finset.card_pos.mpr ⟨ρ, by simp [rBucket, hc]⟩
          have hABpos : 0 < (exactViewSet S x r aVec bVec).card :=
            Finset.card_pos.mpr ⟨ρ, by simp [exactViewSet, hc]⟩
          simp only [proverPathProb, Fin.prod_univ_one, simProver, hAeq, hABeq,
            Nat.ne_of_gt hApos, ↓reduceIte]
          have hABne : ((exactViewSet S x r aVec bVec).card : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hABpos
          field_simp [hABne]
    have hsum_le_coll : ∑ ρ ∈ accSet S x, fortnowRatio S x ρ ≤ ((simCollisionSet S x).card : ℚ) := by
      rw [hcoll_eq]
      have hsub : accSet S x ⊆ Finset.univ.biUnion rBucket := by
        intro ρ hρ
        simp only [accSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        cases hc : simConsistent S x ρ with
        | none => simp [hc] at hρ
        | some v =>
            rcases v with ⟨r, _, _⟩
            exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by simp [rBucket, hc]⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 ^ q)))) rBucket := by
        intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ρ h1 h2
        simp only [rBucket, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        cases hc : simConsistent S x ρ with
        | none => simp [hc] at h1
        | some v =>
            rcases v with ⟨r, _, _⟩
            simp only [hc, decide_eq_true_eq] at h1 h2
            exact hne (h1.symm.trans h2)
      let fR : Fin (2 ^ s) → ℚ := fun ρ =>
        match simConsistent S x ρ with
        | some (r, _, _) => ((rBucket r).card : ℚ)
        | none => 0
      calc
        ∑ ρ ∈ accSet S x, fortnowRatio S x ρ
            = ∑ ρ ∈ accSet S x, fR ρ := by
              refine Finset.sum_congr rfl fun ρ hρ => ?_
              have hr := hratio_eq ρ hρ
              cases hc : simConsistent S x ρ with
              | none => simp [hc] at hr
              | some v => rcases v with ⟨r, _, _⟩; simp [fR, hc]; simpa [hc] using hr
        _ ≤ ∑ ρ ∈ Finset.univ.biUnion rBucket, fR ρ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ => by
                dsimp only [fR]; cases simConsistent S x ρ <;> positivity
        _ = ∑ r : Fin (2 ^ q), ∑ ρ ∈ rBucket r, fR ρ := Finset.sum_biUnion hdisj
        _ = ∑ r : Fin (2 ^ q), ((rBucket r).card : ℚ) ^ 2 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hcongr : ∀ ρ ∈ rBucket r, fR ρ = ((rBucket r).card : ℚ) := by
                intro ρ hρ
                simp only [rBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
                cases hc : simConsistent S x ρ with
                | none => simp [hc] at hρ
                | some v =>
                    rcases v with ⟨r', _, _⟩
                    simp only [hc, decide_eq_true_eq] at hρ
                    subst hρ
                    simp [fR, hc]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, sq]
    -- Cauchy–Schwarz on `accSet`: `|accSet|^2 ≤ (∑ fortnowRatio) * (∑ 1 / fortnowRatio)`.
    have hinv_le : ∑ ρ ∈ accSet S x, (1 : ℚ) / fortnowRatio S x ρ ≤ (2 ^ q : ℚ) * eps :=
      le_trans (sum_inv_fortnowRatio_acc_le S x)
        (mul_le_mul_of_nonneg_left hsnd (by positivity))
    have hcs : ((accSet S x).card : ℚ) ^ 2 ≤
        (∑ ρ ∈ accSet S x, fortnowRatio S x ρ) *
        (∑ ρ ∈ accSet S x, (1 : ℚ) / fortnowRatio S x ρ) := by
      -- Prove via `∑_{a, b} (√(f a / f b) - √(f b / f a))^2 ≥ 0` algebraically in `ℚ`!
      have hdiff : 0 ≤ ∑ ρ₁ ∈ accSet S x, ∑ ρ₂ ∈ accSet S x,
          (fortnowRatio S x ρ₁ - fortnowRatio S x ρ₂) ^ 2 /
            (fortnowRatio S x ρ₁ * fortnowRatio S x ρ₂) := by
        refine Finset.sum_nonneg fun ρ₁ _ => Finset.sum_nonneg fun ρ₂ _ => ?_
        exact div_nonneg (sq_nonneg _)
          (mul_nonneg (le_of_lt (fortnowRatio_pos S x ρ₁)) (le_of_lt (fortnowRatio_pos S x ρ₂)))
      have hexp : ∑ ρ₁ ∈ accSet S x, ∑ ρ₂ ∈ accSet S x,
          (fortnowRatio S x ρ₁ - fortnowRatio S x ρ₂) ^ 2 /
            (fortnowRatio S x ρ₁ * fortnowRatio S x ρ₂) =
          2 * ((∑ ρ ∈ accSet S x, fortnowRatio S x ρ) *
              (∑ ρ ∈ accSet S x, (1 : ℚ) / fortnowRatio S x ρ) -
            ((accSet S x).card : ℚ) ^ 2) := by
        have hterm : ∀ ρ₁ ρ₂ : Fin (2 ^ s),
            (fortnowRatio S x ρ₁ - fortnowRatio S x ρ₂) ^ 2 /
              (fortnowRatio S x ρ₁ * fortnowRatio S x ρ₂) =
            fortnowRatio S x ρ₁ * ((1 : ℚ) / fortnowRatio S x ρ₂) +
            ((1 : ℚ) / fortnowRatio S x ρ₁) * fortnowRatio S x ρ₂ - 2 := by
          intro ρ₁ ρ₂
          have h1 := ne_of_gt (fortnowRatio_pos S x ρ₁)
          have h2 := ne_of_gt (fortnowRatio_pos S x ρ₂)
          field_simp [h1, h2]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        ring
      linarith
    have hsum_nonneg : 0 ≤ ∑ ρ ∈ accSet S x, fortnowRatio S x ρ :=
      Finset.sum_nonneg fun ρ _ => le_of_lt (fortnowRatio_pos S x ρ)
    have hprod : ((accSet S x).card : ℚ) ^ 2 ≤ ((simCollisionSet S x).card : ℚ) * ((2 ^ q : ℚ) * eps) := by
      calc
        ((accSet S x).card : ℚ) ^ 2
            ≤ (∑ ρ ∈ accSet S x, fortnowRatio S x ρ) *
                (∑ ρ ∈ accSet S x, (1 : ℚ) / fortnowRatio S x ρ) := hcs
        _ ≤ (∑ ρ ∈ accSet S x, fortnowRatio S x ρ) * ((2 ^ q : ℚ) * eps) :=
              mul_le_mul_of_nonneg_left hinv_le hsum_nonneg
        _ ≤ ((simCollisionSet S x).card : ℚ) * ((2 ^ q : ℚ) * eps) :=
              mul_le_mul_of_nonneg_right hsum_le_coll (by positivity)
    have hacc2 : (2 ^ s : ℚ) ^ 2 / 64 ≤ ((accSet S x).card : ℚ) ^ 2 := by
      have hpos : (0 : ℚ) ≤ (2 ^ s : ℚ) / 8 := by positivity
      have hsq := mul_self_le_mul_self hpos hacc_ge
      linarith
    have hden : (0 : ℚ) < 64 * eps * (2 ^ q : ℚ) := by positivity
    rw [div_le_iff₀ hden]
    nlinarith

/-! ## Section 3: Finite Shannon Entropy, Jensen's Inequality, and Unconditional Samplers -/

/-- Exact finite-domain Shannon entropy (in bits, base `2`) of a sampler `f : Fin M → α` over
uniform coins `u : Fin M`: `H(f) = (1 / M) * ∑ u, log_2 (M / |f⁻¹(f u)|)`.
Every preimage contains `u` itself (`card ≥ 1`), avoiding `0 * log 0` edge cases completely. -/
noncomputable def shannonEntropy {M : Nat} {α : Type*} (f : Fin M → α) : ℝ :=
  open Classical in
  if M = 0 then 0
  else (1 / (M : ℝ)) * ∑ u : Fin M,
    Real.logb 2 ((M : ℝ) / ((Finset.univ.filter (fun u' : Fin M => f u' = f u)).card : ℝ))

/-- Binary Shannon entropy `h_2(p) = -p log_2 p - (1 - p) log_2 (1 - p)` (with `0` at endpoints). -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  (if 0 < p then -p * Real.logb 2 p else 0) +
  (if 0 < 1 - p then -(1 - p) * Real.logb 2 (1 - p) else 0)

/-- 4-line Jensen's inequality for `Real.log` via `Real.log_le_sub_one_of_pos`. -/
theorem real_log_jensen {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, 0 < z i) :
    ∑ i ∈ s, w i * Real.log (z i) ≤ Real.log (∑ i ∈ s, w i * z i) := by
  have hMpos : 0 < ∑ i ∈ s, w i * z i := by
    have hex : ∃ i ∈ s, 0 < w i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw i hi)
      linarith
    rcases hex with ⟨i₀, hi₀, hw₀⟩
    have hterm : w i₀ * z i₀ ≤ ∑ i ∈ s, w i * z i :=
      Finset.single_le_sum (fun i hi => mul_nonneg (hw i hi) (le_of_lt (hz i hi))) hi₀
    exact lt_of_lt_of_le (mul_pos hw₀ (hz i₀ hi₀)) hterm
  set M := ∑ i ∈ s, w i * z i
  have hle : ∑ i ∈ s, w i * Real.log (z i / M) ≤ 0 := by
    calc
      ∑ i ∈ s, w i * Real.log (z i / M)
          ≤ ∑ i ∈ s, w i * (z i / M - 1) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
            exact Real.log_le_sub_one_of_pos (div_pos (hz i hi) hMpos)
      _ = (∑ i ∈ s, w i * z i) / M - ∑ i ∈ s, w i := by
            have hterm : ∀ i ∈ s, w i * (z i / M - 1) = (w i * z i) / M - w i := fun i _ => by ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
      _ = 0 := by rw [div_self (ne_of_gt hMpos), hsum, sub_self]
  have hexp : ∑ i ∈ s, w i * Real.log (z i / M) =
      (∑ i ∈ s, w i * Real.log (z i)) - Real.log M := by
    have hterm : ∀ i ∈ s, w i * Real.log (z i / M) = w i * Real.log (z i) - w i * Real.log M := by
      intro i hi
      rw [Real.log_div (ne_of_gt (hz i hi)) (ne_of_gt hMpos), mul_sub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  linarith

/-- Jensen's inequality for `Real.logb 2`. -/
theorem real_logb2_jensen {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, 0 < z i) :
    ∑ i ∈ s, w i * Real.logb 2 (z i) ≤ Real.logb 2 (∑ i ∈ s, w i * z i) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (real_log_jensen s w z hw hsum hz) (le_of_lt hln2)

/-- Binary Shannon entropy is bounded above by `1` bit for every `p ∈ [0, 1]`. -/
theorem binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 1 := by
  unfold binaryEntropy
  by_cases h1 : 0 < p
  · by_cases h2 : 0 < 1 - p
    · simp only [h1, h2, ↓reduceIte]
      have hj := real_logb2_jensen (Finset.univ : Finset Bool)
        (fun b => if b then p else 1 - p) (fun b => if b then 1 / p else 1 / (1 - p))
        (fun b _ => by cases b <;> simp <;> linarith)
        (by simp)
        (fun b _ => by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact div_pos one_pos h2
          · simp only [↓reduceIte]; exact div_pos one_pos h1)
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hj
      have h1' : p * (1 / p) = 1 := by field_simp [ne_of_gt h1]
      have h2' : (1 - p) * (1 / (1 - p)) = 1 := by field_simp [ne_of_gt h2]
      rw [h1', h2', show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one (by norm_num)] at hj
      have hl1 : Real.logb 2 (1 / p) = -Real.logb 2 p := by
        rw [one_div, Real.logb_inv]
      have hl2 : Real.logb 2 (1 / (1 - p)) = -Real.logb 2 (1 - p) := by
        rw [one_div, Real.logb_inv]
      rw [hl1, hl2] at hj
      linarith
    · have hp_eq : p = 1 := by linarith
      subst hp_eq
      simp [Real.logb_one]
  · have hp_eq : p = 0 := by linarith
    subst hp_eq
    simp [Real.logb_one]

/-- Injective post-composition preserves `shannonEntropy` identically. -/
theorem shannonEntropy_comp_injective {M : Nat} {α β : Type*}
    (f : Fin M → α) {g : α → β} (hg : Function.Injective g) :
    shannonEntropy (fun u => g (f u)) = shannonEntropy f := by
  classical
  unfold shannonEntropy
  split_ifs with hM
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have heq : Finset.univ.filter (fun u' : Fin M => g (f u') = g (f u)) =
        Finset.univ.filter (fun u' : Fin M => f u' = f u) := by
      ext u'; simp [hg.eq_iff]
    rw [heq]

/-- Equivalence re-indexing of the coin domain preserves `shannonEntropy` identically. -/
theorem shannonEntropy_equiv {M₁ M₂ : Nat} {α : Type*}
    (e : Fin M₁ ≃ Fin M₂) (f : Fin M₂ → α) :
    shannonEntropy (fun u => f (e u)) = shannonEntropy f := by
  classical
  have hM : M₁ = M₂ := by simpa using Fintype.card_congr e
  subst hM
  unfold shannonEntropy
  split_ifs with h1
  · rfl
  · congr 1
    rw [← Fintype.sum_equiv e (fun u => Real.logb 2 ((M₁ : ℝ) /
        ((Finset.univ.filter (fun u' : Fin M₁ => f (e u') = f (e u))).card : ℝ)))
      (fun v => Real.logb 2 ((M₁ : ℝ) /
        ((Finset.univ.filter (fun v' : Fin M₁ => f v' = f v)).card : ℝ)))]
    intro u
    have hcard : (Finset.univ.filter (fun u' : Fin M₁ => f (e u') = f (e u))).card =
        (Finset.univ.filter (fun v' : Fin M₁ => f v' = f (e u))).card := by
      have himg : Finset.univ.filter (fun v' : Fin M₁ => f v' = f (e u)) =
          (Finset.univ.filter (fun u' : Fin M₁ => f (e u') = f (e u))).image e := by
        ext v'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨e.symm v', by simpa using h, e.apply_symm_apply v'⟩,
          fun ⟨u', hu', heq⟩ => by rw [← heq]; exact hu'⟩
      rw [himg, Finset.card_image_of_injective _ e.injective]
    rw [hcard]

/-- Exact product additivity of Shannon entropy for independent samplers over `Fin (M₁ * M₂)`. -/
theorem shannonEntropy_prod {M₁ M₂ : Nat} {α β : Type*}
    (h1 : 0 < M₁) (h2 : 0 < M₂) (f : Fin M₁ → α) (g : Fin M₂ → β)
    (e : Fin (M₁ * M₂) ≃ Fin M₁ × Fin M₂) :
    shannonEntropy (fun u => (f (e u).1, g (e u).2)) =
      shannonEntropy f + shannonEntropy g := by
  classical
  have h12 : M₁ * M₂ ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt h1) (Nat.ne_of_gt h2)
  unfold shannonEntropy
  simp only [h12, Nat.ne_of_gt h1, Nat.ne_of_gt h2, ↓reduceIte]
  have hsum : ∑ u : Fin (M₁ * M₂),
      Real.logb 2 (((M₁ * M₂ : Nat) : ℝ) /
        ((Finset.univ.filter (fun u' : Fin (M₁ * M₂) =>
          (f (e u').1, g (e u').2) = (f (e u).1, g (e u).2))).card : ℝ)) =
      ∑ p : Fin M₁ × Fin M₂,
        (Real.logb 2 ((M₁ : ℝ) / ((Finset.univ.filter (fun x' : Fin M₁ => f x' = f p.1)).card : ℝ)) +
         Real.logb 2 ((M₂ : ℝ) / ((Finset.univ.filter (fun y' : Fin M₂ => g y' = g p.2)).card : ℝ))) := by
    rw [Fintype.sum_equiv e _ (fun p =>
      Real.logb 2 ((M₁ : ℝ) / ((Finset.univ.filter (fun x' : Fin M₁ => f x' = f p.1)).card : ℝ)) +
      Real.logb 2 ((M₂ : ℝ) / ((Finset.univ.filter (fun y' : Fin M₂ => g y' = g p.2)).card : ℝ)))]
    intro u
    have hcard : (Finset.univ.filter (fun u' : Fin (M₁ * M₂) =>
        (f (e u').1, g (e u').2) = (f (e u).1, g (e u).2))).card =
        (Finset.univ.filter (fun x' : Fin M₁ => f x' = f (e u).1)).card *
        (Finset.univ.filter (fun y' : Fin M₂ => g y' = g (e u).2)).card := by
      have himg : (Finset.univ.filter (fun u' : Fin (M₁ * M₂) =>
          (f (e u').1, g (e u').2) = (f (e u).1, g (e u).2))).image e =
          (Finset.univ.filter (fun x' : Fin M₁ => f x' = f (e u).1)) ×ˢ
          (Finset.univ.filter (fun y' : Fin M₂ => g y' = g (e u).2)) := by
        ext ⟨x', y'⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨u', ⟨hf, hg⟩, he⟩
          have hx : (e u').1 = x' := congrArg Prod.fst he
          have hy : (e u').2 = y' := congrArg Prod.snd he
          exact ⟨hx ▸ hf, hy ▸ hg⟩
        · rintro ⟨hf, hg⟩
          exact ⟨e.symm (x', y'), by simpa using ⟨hf, hg⟩, e.apply_symm_apply _⟩
      rw [← Finset.card_image_of_injective _ e.injective, himg, Finset.card_product]
    rw [hcard]
    have hc1 : (0 : ℝ) < ((Finset.univ.filter (fun x' : Fin M₁ => f x' = f (e u).1)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨(e u).1, by simp⟩
    have hc2 : (0 : ℝ) < ((Finset.univ.filter (fun y' : Fin M₂ => g y' = g (e u).2)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨(e u).2, by simp⟩
    have hM1 : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast h1
    have hM2 : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast h2
    push_cast
    rw [show (M₁ : ℝ) * (M₂ : ℝ) /
        (((Finset.univ.filter (fun x' : Fin M₁ => f x' = f (e u).1)).card : ℝ) *
         ((Finset.univ.filter (fun y' : Fin M₂ => g y' = g (e u).2)).card : ℝ)) =
        ((M₁ : ℝ) / ((Finset.univ.filter (fun x' : Fin M₁ => f x' = f (e u).1)).card : ℝ)) *
        ((M₂ : ℝ) / ((Finset.univ.filter (fun y' : Fin M₂ => g y' = g (e u).2)).card : ℝ)) by ring]
    exact Real.logb_mul (ne_of_gt (div_pos hM1 hc1)) (ne_of_gt (div_pos hM2 hc2))
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hM1 : (M₁ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h1
  have hM2 : (M₂ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h2
  push_cast
  field_simp [hM1, hM2]

/-- Option-abort grouping law for `shannonEntropy`:
For any `P : Finset (Fin M)` and `f : Fin M → α`,
`H(fun u => if u ∈ P then some (f u) else none) = h_2(|P|/M) + (|P|/M) * H_cond(P, f)`. -/
theorem shannonEntropy_option_group {M : Nat} {α : Type*}
    (hM : 0 < M) (P : Finset (Fin M)) (f : Fin M → α) :
    open Classical in
    shannonEntropy (fun u : Fin M => if u ∈ P then some (f u) else none) =
      binaryEntropy ((P.card : ℝ) / (M : ℝ)) +
      (if P.card = 0 then 0 else
        ((P.card : ℝ) / (M : ℝ)) *
          ((1 / (P.card : ℝ)) * ∑ u ∈ P,
            Real.logb 2 ((P.card : ℝ) / ((P.filter (fun u' => f u' = f u)).card : ℝ)))) := by
  classical
  have hMne : M ≠ 0 := Nat.ne_of_gt hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  unfold shannonEntropy
  simp only [hMne, ↓reduceIte]
  let g : Fin M → Option α := fun u => if u ∈ P then some (f u) else none
  have hsplit : ∑ u : Fin M, Real.logb 2 ((M : ℝ) / ((Finset.univ.filter (fun u' => g u' = g u)).card : ℝ)) =
      (∑ u ∈ P, Real.logb 2 ((M : ℝ) / ((P.filter (fun u' => f u' = f u)).card : ℝ))) +
      (∑ u ∈ Pᶜ, Real.logb 2 ((M : ℝ) / ((Pᶜ.card : ℝ)))) := by
    rw [← Finset.sum_add_sum_compl P]
    congr 1
    · refine Finset.sum_congr rfl fun u hu => ?_
      have heq : Finset.univ.filter (fun u' : Fin M => g u' = g u) = P.filter (fun u' => f u' = f u) := by
        ext u'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, hu, ↓reduceIte]
        by_cases hu' : u' ∈ P <;> simp [hu']
      rw [heq]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hnu : u ∉ P := Finset.mem_compl.mp hu
      have heq : Finset.univ.filter (fun u' : Fin M => g u' = g u) = Pᶜ := by
        ext u'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, g, hnu,
          ↓reduceIte]
        by_cases hu' : u' ∈ P <;> simp [hu']
      rw [heq]
  rw [hsplit]
  have hcompl_card : (Pᶜ.card : ℝ) = (M : ℝ) - (P.card : ℝ) := by
    have hc : P.card + Pᶜ.card = M := by
      have h1 := Finset.card_add_card_compl P
      simp only [Fintype.card_fin] at h1
      exact h1
    have hcR : (P.card : ℝ) + (Pᶜ.card : ℝ) = (M : ℝ) := by exact_mod_cast hc
    linarith
  have h1mp : 1 - (P.card : ℝ) / (M : ℝ) = (Pᶜ.card : ℝ) / (M : ℝ) := by
    rw [hcompl_card]; field_simp [ne_of_gt hMpos]
  unfold binaryEntropy
  rw [h1mp]
  by_cases hP0 : P.card = 0
  · have hPe : P = ∅ := Finset.card_eq_zero.mp hP0
    simp [hPe, hMne, Real.logb_one]
  · have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP0
    have hp_pos : 0 < (P.card : ℝ) / (M : ℝ) := div_pos hPpos hMpos
    simp only [hP0, ↓reduceIte, hp_pos]
    have hsumP : ∑ u ∈ P, Real.logb 2 ((M : ℝ) / ((P.filter (fun u' => f u' = f u)).card : ℝ)) =
        (P.card : ℝ) * (-Real.logb 2 ((P.card : ℝ) / (M : ℝ))) +
        ∑ u ∈ P, Real.logb 2 ((P.card : ℝ) / ((P.filter (fun u' => f u' = f u)).card : ℝ)) := by
      have hterm : ∀ u ∈ P,
          Real.logb 2 ((M : ℝ) / ((P.filter (fun u' => f u' = f u)).card : ℝ)) =
          -Real.logb 2 ((P.card : ℝ) / (M : ℝ)) +
          Real.logb 2 ((P.card : ℝ) / ((P.filter (fun u' => f u' = f u)).card : ℝ)) := by
        intro u hu
        have hcposN : 0 < (P.filter (fun u' => f u' = f u)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
        have hcpos : (0 : ℝ) < ((P.filter (fun u' => f u' = f u)).card : ℝ) := by
          exact_mod_cast hcposN
        rw [show -Real.logb 2 ((P.card : ℝ) / (M : ℝ)) = Real.logb 2 ((M : ℝ) / (P.card : ℝ)) by
          rw [Real.logb_div (ne_of_gt hPpos) (ne_of_gt hMpos),
            Real.logb_div (ne_of_gt hMpos) (ne_of_gt hPpos)]; ring]
        rw [← Real.logb_mul (ne_of_gt (div_pos hMpos hPpos)) (ne_of_gt (div_pos hPpos hcpos))]
        congr 1; field_simp [ne_of_gt hPpos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsumP]
    by_cases hPc0 : Pᶜ.card = 0
    · have hPce : Pᶜ = ∅ := Finset.card_eq_zero.mp hPc0
      rw [hPce]
      simp only [Finset.sum_empty, add_zero, Finset.card_empty, Nat.cast_zero, zero_div, lt_irrefl,
        ↓reduceIte]
      field_simp [ne_of_gt hMpos, ne_of_gt hPpos]
    · have hPcpos : (0 : ℝ) < (Pᶜ.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hPc0
      have h1mp_pos : 0 < (Pᶜ.card : ℝ) / (M : ℝ) := div_pos hPcpos hMpos
      simp only [h1mp_pos, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      have hlogc : Real.logb 2 ((M : ℝ) / (Pᶜ.card : ℝ)) =
          -Real.logb 2 ((Pᶜ.card : ℝ) / (M : ℝ)) := by
        rw [Real.logb_div (ne_of_gt hMpos) (ne_of_gt hPcpos),
          Real.logb_div (ne_of_gt hPcpos) (ne_of_gt hMpos)]; ring
      rw [hlogc]
      field_simp [ne_of_gt hMpos, ne_of_gt hPpos]
      ring

/-- Prefix-`i` transcript projection of `simConsistent` (`1 ≤ i ≤ k`), taking `none` on abort. -/
def projPrefix {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (i : Fin k) (ρ : Fin (2 ^ S.simCoinLen.eval x.length)) :
    Option (List (Word × Word) × Word × Fin (2 ^ V.msgLen.eval x.length)) :=
  match simConsistent S x ρ with
  | some (_, aVec, bVec) => some (transcriptPrefix aVec bVec i, aVec i, bVec i)
  | none => none

/-- Prefix-`(i, a_i)` verifier-message projection of `simConsistent`, taking `none` on abort. -/
def projPrefixA {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (i : Fin k) (ρ : Fin (2 ^ S.simCoinLen.eval x.length)) :
    Option (List (Word × Word) × Word) :=
  match simConsistent S x ρ with
  | some (_, aVec, bVec) => some (transcriptPrefix aVec bVec i, aVec i)
  | none => none

/-- Conditional uniform verifier-coin sampler coupled with `S`'s abort event:
takes `(ρ, r')` and outputs `some r'` if `ρ ∈ consistentSet S x`, else `none`. -/
def projUniformR {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (p : Fin (2 ^ S.simCoinLen.eval x.length) × Fin (2 ^ V.coinLen.eval x.length)) :
    Option (Fin (2 ^ V.coinLen.eval x.length)) :=
  if (simConsistent S x p.1).isSome then some p.2 else none

/-- First unconditional Fortnow–Aiello–Håstad sampler `samplerX`:
domain `Fin (2 ^ ((k + 1) * s + q))`, outputting `(projUniformR (ρ₀, r'), (projPrefix i ρ_{i+1})_i)`. -/
def samplerX {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (u : Fin (2 ^ ((k + 1) * S.simCoinLen.eval x.length + V.coinLen.eval x.length))) :
    Option (Fin (2 ^ V.coinLen.eval x.length)) ×
      (Fin k → Option (List (Word × Word) × Word × Fin (2 ^ V.msgLen.eval x.length))) :=
  let s := S.simCoinLen.eval x.length
  let q := V.coinLen.eval x.length
  let p := splitFin ((k + 1) * s) q u
  let ρs := tupleCoinEquiv (k + 1) s p.1
  (projUniformR S x (ρs 0, p.2), fun i : Fin k => projPrefix S x i (ρs i.succ))

/-- Second unconditional Fortnow–Aiello–Håstad sampler `samplerY`:
domain `Fin (2 ^ ((k + 1) * s))`, outputting `((projPrefixA i ρ_i)_i, simConsistent ρ_k)`. -/
def samplerY {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (v : Fin (2 ^ ((k + 1) * S.simCoinLen.eval x.length))) :
    (Fin k → Option (List (Word × Word) × Word)) ×
      Option (Fin (2 ^ V.coinLen.eval x.length) × (Fin k → Word) ×
        (Fin k → Fin (2 ^ V.msgLen.eval x.length))) :=
  let s := S.simCoinLen.eval x.length
  let ρs := tupleCoinEquiv (k + 1) s v
  (fun i : Fin k => projPrefixA S x i (ρs i.castSucc),
   simConsistent S x (ρs (Fin.last k)))

/-- Product entropy of `k` independent samplers `f i : Fin (2 ^ s) → α` equals `∑ i, H(f i)`. -/
theorem shannonEntropy_pi {k s : Nat} {α : Type*}
    (f : Fin k → Fin (2 ^ s) → α) :
    shannonEntropy (fun u : Fin (2 ^ (k * s)) => fun i : Fin k => f i (tupleCoinEquiv k s u i)) =
      ∑ i : Fin k, shannonEntropy (f i) := by
  induction k with
  | zero =>
      classical
      unfold shannonEntropy
      have hcard : ∀ u : Fin (2 ^ (0 * s)),
          (Finset.univ.filter (fun u' : Fin (2 ^ (0 * s)) =>
            (fun i : Fin 0 => f i (tupleCoinEquiv 0 s u' i)) =
            (fun i : Fin 0 => f i (tupleCoinEquiv 0 s u i)))).card = 1 := by
        intro u
        have hf : Finset.univ.filter (fun u' : Fin (2 ^ (0 * s)) =>
            (fun i : Fin 0 => f i (tupleCoinEquiv 0 s u' i)) =
            (fun i : Fin 0 => f i (tupleCoinEquiv 0 s u i))) = Finset.univ := by
          ext u'; simp [funext_iff]
        rw [hf]; simp
      simp [hcard, Real.logb_one]
  | succ k ih =>
      let eqv : Fin (2 ^ ((k + 1) * s)) ≃ Fin (2 ^ s) × Fin (2 ^ (k * s)) :=
        (finCongr (by rw [show (k + 1) * s = s + k * s by ring])).trans (joinEquiv s (k * s)).symm
      let toPi : α × (Fin k → α) → (Fin (k + 1) → α) := fun p => Fin.cons p.1 p.2
      have htoPi_inj : Function.Injective toPi := by
        rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ h
        refine Prod.ext ?_ (funext fun j => ?_)
        · simpa [toPi] using congrFun h 0
        · simpa [toPi] using congrFun h j.succ
      have hcomp : (fun u : Fin (2 ^ ((k + 1) * s)) =>
          fun i : Fin (k + 1) => f i (tupleCoinEquiv (k + 1) s u i)) =
          fun u => toPi (f 0 (eqv u).1, fun j : Fin k => f j.succ (tupleCoinEquiv k s (eqv u).2 j)) := by
        funext u i
        cases i using Fin.cases with
        | zero => simp [toPi, tupleCoinEquiv, eqv]
        | succ j => simp [toPi, tupleCoinEquiv, eqv]
      rw [hcomp, shannonEntropy_comp_injective _ htoPi_inj]
      have hmul : 2 ^ ((k + 1) * s) = 2 ^ s * 2 ^ (k * s) := by
        rw [show (k + 1) * s = s + k * s by ring, Nat.pow_add]
      let eqv' : Fin (2 ^ s * 2 ^ (k * s)) ≃ Fin (2 ^ s) × Fin (2 ^ (k * s)) :=
        (finCongr hmul.symm).trans eqv
      have hreidx := shannonEntropy_equiv (finCongr hmul)
        (fun u : Fin (2 ^ s * 2 ^ (k * s)) =>
          (f 0 (eqv' u).1, fun j : Fin k => f j.succ (tupleCoinEquiv k s (eqv' u).2 j)))
      have heq_fn : (fun u : Fin (2 ^ ((k + 1) * s)) =>
          (f 0 (eqv u).1, fun j : Fin k => f j.succ (tupleCoinEquiv k s (eqv u).2 j))) =
          fun u => (f 0 (eqv' (finCongr hmul u)).1,
            fun j : Fin k => f j.succ (tupleCoinEquiv k s (eqv' (finCongr hmul u)).2 j)) := by
        funext u; simp [eqv']
      rw [heq_fn, hreidx, shannonEntropy_prod (by positivity) (by positivity) (f 0)
        (fun v => fun j : Fin k => f j.succ (tupleCoinEquiv k s v j)) eqv',
        ih (fun j => f j.succ), Fin.sum_univ_succ]

/-- **Master Entropy-Difference Identity for `samplerX` vs `samplerY`:**
Unconditionally for ANY `k`-round verifier `V`, ANY simulator `S`, and ANY input `x` with
`consistentSet S x ≠ ∅`:
`H(samplerX) - H(samplerY) = (1 / 2^s) * ∑ ρ ∈ consistentSet S x, log_2 (fortnowRatio S x ρ / (|consistentSet| / 2^q))`!
Notice how ALL `(k + 1)` abort terms `h_2(p_⊥)` cancel identically! -/
theorem fortnow87_entropy_diff_identity {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V)
    (x : Word) (hCpos : 0 < (consistentSet S x).card) :
    shannonEntropy (samplerX S x) - shannonEntropy (samplerY S x) =
      (1 / (2 ^ S.simCoinLen.eval x.length : ℝ)) *
        ∑ ρ ∈ consistentSet S x,
          Real.logb 2 ((fortnowRatio S x ρ : ℝ) /
            (((consistentSet S x).card : ℝ) / (2 ^ V.coinLen.eval x.length : ℝ))) := by
  let s := S.simCoinLen.eval x.length
  let q := V.coinLen.eval x.length
  let C := consistentSet S x
  have hSpos : 0 < 2 ^ s := by positivity
  have hQpos : 0 < 2 ^ q := by positivity
  have hCne : C.card ≠ 0 := Nat.ne_of_gt hCpos
  have hCRpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCpos
  have hQRpos : (0 : ℝ) < (2 ^ q : ℝ) := by exact_mod_cast hQpos
  have hSRpos : (0 : ℝ) < (2 ^ s : ℝ) := by exact_mod_cast hSpos
  -- Step 1: Decompose `shannonEntropy (samplerX S x)` into `H(projUniformR) + ∑ i, H(projPrefix i)`.
  have hX : shannonEntropy (samplerX S x) =
      shannonEntropy (fun u : Fin (2 ^ (s + q)) => projUniformR S x (splitFin s q u)) +
      ∑ i : Fin k, shannonEntropy (projPrefix S x i) := by
    have hpow : 2 ^ ((k + 1) * s + q) = 2 ^ (s + q) * 2 ^ (k * s) := by
      rw [show (k + 1) * s + q = (s + q) + k * s by ring, Nat.pow_add]
    let eX : Fin (2 ^ ((k + 1) * s + q)) ≃ Fin (2 ^ (s + q)) × Fin (2 ^ (k * s)) :=
      { toFun := fun u =>
          let p := splitFin ((k + 1) * s) q u
          let ρs := tupleCoinEquiv (k + 1) s p.1
          (joinFin s q (ρs 0, p.2), (tupleCoinEquiv k s).symm (fun i => ρs i.succ))
        invFun := fun ⟨u₁, u₂⟩ =>
          let p₁ := splitFin s q u₁
          let ρrest := tupleCoinEquiv k s u₂
          joinFin ((k + 1) * s) q ((tupleCoinEquiv (k + 1) s).symm (Fin.cons p₁.1 ρrest), p₁.2)
        left_inv := fun u => by
          simp only [splitFin_joinFin, Equiv.apply_symm_apply]
          have hcons : Fin.cons (tupleCoinEquiv (k + 1) s (splitFin ((k + 1) * s) q u).1 0)
              (fun i : Fin k => tupleCoinEquiv (k + 1) s (splitFin ((k + 1) * s) q u).1 i.succ) =
              tupleCoinEquiv (k + 1) s (splitFin ((k + 1) * s) q u).1 := by
            funext j; cases j using Fin.cases with | zero => simp | succ j' => simp
          rw [hcons, Equiv.symm_apply_apply, Prod.mk.eta, joinFin_splitFin]
        right_inv := fun ⟨u₁, u₂⟩ => by
          ext
          · simp only [splitFin_joinFin, Equiv.apply_symm_apply, Fin.cons_zero, Prod.mk.eta,
              joinFin_splitFin]
          · simp only [splitFin_joinFin, Equiv.apply_symm_apply, Fin.cons_succ]
            exact congrArg Fin.val (Equiv.symm_apply_apply (tupleCoinEquiv k s) u₂) }
    let eX' : Fin (2 ^ (s + q) * 2 ^ (k * s)) ≃ Fin (2 ^ (s + q)) × Fin (2 ^ (k * s)) :=
      (finCongr hpow.symm).trans eX
    let gX : Fin (2 ^ (s + q) * 2 ^ (k * s)) → _ := fun z =>
      (projUniformR S x (splitFin s q (eX' z).1),
       fun i : Fin k => projPrefix S x i (tupleCoinEquiv k s (eX' z).2 i))
    have heqX : samplerX S x = fun u => gX (finCongr hpow u) := by
      funext u
      dsimp only [samplerX, gX, eX', eX, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr]
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq, splitFin_joinFin, Equiv.apply_symm_apply]
      rfl
    rw [heqX, shannonEntropy_equiv (finCongr hpow) gX,
      shannonEntropy_prod (by positivity) (by positivity)
        (fun u₁ => projUniformR S x (splitFin s q u₁))
        (fun u₂ => fun i : Fin k => projPrefix S x i (tupleCoinEquiv k s u₂ i)) eX',
      shannonEntropy_pi (fun i => projPrefix S x i)]
  -- Step 2: Decompose `shannonEntropy (samplerY S x)` into `(∑ i, H(projPrefixA i)) + H(simConsistent)`.
  have hY : shannonEntropy (samplerY S x) =
      (∑ i : Fin k, shannonEntropy (projPrefixA S x i)) +
      shannonEntropy (simConsistent S x) := by
    have hpow : 2 ^ ((k + 1) * s) = 2 ^ (k * s) * 2 ^ s := by
      rw [show (k + 1) * s = k * s + s by ring, Nat.pow_add]
    let eY : Fin (2 ^ ((k + 1) * s)) ≃ Fin (2 ^ (k * s)) × Fin (2 ^ s) :=
      { toFun := fun v =>
          let ρs := tupleCoinEquiv (k + 1) s v
          ((tupleCoinEquiv k s).symm (fun i => ρs i.castSucc), ρs (Fin.last k))
        invFun := fun ⟨v₁, v₂⟩ =>
          let ρpre := tupleCoinEquiv k s v₁
          (tupleCoinEquiv (k + 1) s).symm (Fin.snoc ρpre v₂)
        left_inv := fun v => by
          simp only [Equiv.apply_symm_apply]
          have hsnoc : Fin.snoc (fun i : Fin k => tupleCoinEquiv (k + 1) s v i.castSucc)
              (tupleCoinEquiv (k + 1) s v (Fin.last k)) = tupleCoinEquiv (k + 1) s v := by
            funext j; cases j using Fin.lastCases with | last => simp | cast j' => simp
          rw [hsnoc, Equiv.symm_apply_apply]
        right_inv := fun ⟨v₁, v₂⟩ => by
          ext
          · simp only [Equiv.apply_symm_apply, Fin.snoc_castSucc]
            exact congrArg Fin.val (Equiv.symm_apply_apply (tupleCoinEquiv k s) v₁)
          · simp [Equiv.apply_symm_apply] }
    let eY' : Fin (2 ^ (k * s) * 2 ^ s) ≃ Fin (2 ^ (k * s)) × Fin (2 ^ s) :=
      (finCongr hpow.symm).trans eY
    let gY : Fin (2 ^ (k * s) * 2 ^ s) → _ := fun z =>
      (fun i : Fin k => projPrefixA S x i (tupleCoinEquiv k s (eY' z).1 i),
       simConsistent S x (eY' z).2)
    have heqY : samplerY S x = fun v => gY (finCongr hpow v) := by
      funext v
      dsimp only [samplerY, gY, eY', eY, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr]
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rfl
    rw [heqY, shannonEntropy_equiv (finCongr hpow) gY,
      shannonEntropy_prod (by positivity) (by positivity)
        (fun v₁ => fun i : Fin k => projPrefixA S x i (tupleCoinEquiv k s v₁ i))
        (simConsistent S x) eY',
      shannonEntropy_pi (fun i => projPrefixA S x i)]
  -- Step 3: Evaluate `H(projUniformR) = h_2(|C|/2^s) + (|C|/2^s) * q`.
  have hU : shannonEntropy (fun u : Fin (2 ^ (s + q)) => projUniformR S x (splitFin s q u)) =
      binaryEntropy ((C.card : ℝ) / (2 ^ s : ℝ)) +
      ((C.card : ℝ) / (2 ^ s : ℝ)) * Real.logb 2 (2 ^ q : ℝ) := by
    let P_u : Finset (Fin (2 ^ (s + q))) :=
      Finset.univ.filter (fun u => (splitFin s q u).1 ∈ C)
    have hPcard : P_u.card = C.card * 2 ^ q := by
      have himg : P_u = (C ×ˢ (Finset.univ : Finset (Fin (2 ^ q)))).image (joinFin s q) := by
        ext u
        simp only [P_u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_product]
        constructor
        · intro h; exact ⟨splitFin s q u, ⟨h, trivial⟩, joinFin_splitFin s q u⟩
        · rintro ⟨p, ⟨hp, _⟩, rfl⟩; simpa [splitFin_joinFin] using hp
      have hinj : Function.Injective (joinFin s q) := (joinEquiv s q).injective
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_product]
      simp
    have hgrp := shannonEntropy_option_group (by positivity : 0 < 2 ^ (s + q)) P_u
      (fun u => (splitFin s q u).2)
    have hfn : (fun u : Fin (2 ^ (s + q)) => projUniformR S x (splitFin s q u)) =
        (fun u : Fin (2 ^ (s + q)) => if u ∈ P_u then some (splitFin s q u).2 else none) := by
      funext u; simp [projUniformR, P_u, C, consistentSet]
    rw [hfn, hgrp]
    have hPu_ne : P_u.card ≠ 0 := by rw [hPcard]; exact Nat.mul_ne_zero hCne (by positivity)
    have hfrac : (P_u.card : ℝ) / (2 ^ (s + q) : ℝ) = (C.card : ℝ) / (2 ^ s : ℝ) := by
      rw [hPcard, pow_add]; push_cast; field_simp [ne_of_gt hSRpos, ne_of_gt hQRpos]
    have hPu_pos : (0 : ℝ) < (P_u.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hPu_ne
    have hfib : ∀ u ∈ P_u, (P_u.filter (fun u' => (splitFin s q u').2 = (splitFin s q u).2)).card =
        C.card := by
      intro u _
      have himg : P_u.filter (fun u' => (splitFin s q u').2 = (splitFin s q u).2) =
          C.image (fun ρ => joinFin s q (ρ, (splitFin s q u).2)) := by
        ext u'
        simp only [P_u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(splitFin s q u').1, h1, by rw [← h2, Prod.mk.eta, joinFin_splitFin]⟩
        · rintro ⟨ρ, hρ, rfl⟩
          simp [splitFin_joinFin, hρ]
      rw [himg, Finset.card_image_of_injective _ (fun ρ₁ ρ₂ h => by
        have := (joinEquiv s q).injective h; exact congrArg Prod.fst this)]
    simp only [hPu_ne, ↓reduceIte]
    rw [show ((2 ^ (s + q) : Nat) : ℝ) = (2 ^ (s + q) : ℝ) by push_cast; rfl, hfrac]
    congr 1
    have hsum_eq : (∑ u ∈ P_u, Real.logb 2 ((P_u.card : ℝ) /
        ((@Finset.filter _ (fun u' => (splitFin s q u').2 = (splitFin s q u).2)
          (Classical.decPred _) P_u).card : ℝ))) =
        (P_u.card : ℝ) * Real.logb 2 (2 ^ q : ℝ) := by
      have hterm : ∀ u ∈ P_u, Real.logb 2 ((P_u.card : ℝ) /
          ((@Finset.filter _ (fun u' => (splitFin s q u').2 = (splitFin s q u).2)
            (Classical.decPred _) P_u).card : ℝ)) =
          Real.logb 2 (2 ^ q : ℝ) := by
        intro u hu
        have hcd : (@Finset.filter _ (fun u' => (splitFin s q u').2 = (splitFin s q u).2)
            (Classical.decPred _) P_u).card = C.card := by
          rw [Finset.filter_congr_decidable]; exact hfib u hu
        rw [hcd, hPcard]; push_cast; congr 1; field_simp [ne_of_gt hCRpos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    field_simp [ne_of_gt hPu_pos]
  -- Step 4: Apply `shannonEntropy_option_group` to `projPrefix i`, `projPrefixA i`, and `simConsistent`.
  have hPref : ∀ i : Fin k,
      shannonEntropy (projPrefix S x i) =
        binaryEntropy ((C.card : ℝ) / (2 ^ s : ℝ)) +
        ((1 : ℝ) / (2 ^ s : ℝ)) * ∑ ρ ∈ C,
          Real.logb 2 ((C.card : ℝ) /
            ((match simConsistent S x ρ with
              | some (_, aVec, bVec) =>
                  (prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)).card
              | none => 1) : ℝ)) := by
    intro i
    let f_i : Fin (2 ^ s) → List (Word × Word) × Word × Fin (2 ^ V.msgLen.eval x.length) :=
      fun ρ => match simConsistent S x ρ with
        | some (_, aVec, bVec) => (transcriptPrefix aVec bVec i, aVec i, bVec i)
        | none => ([], [], ⟨0, by positivity⟩)
    have hfn : projPrefix S x i = fun ρ => if ρ ∈ C then some (f_i ρ) else none := by
      funext ρ
      simp only [projPrefix, C, consistentSet, Finset.mem_filter, Finset.mem_univ, true_and, f_i]
      cases simConsistent S x ρ <;> simp
    rw [hfn, shannonEntropy_option_group hSpos C f_i]
    simp only [hCne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    rw [← mul_assoc, mul_one_div, div_right_comm, div_self (ne_of_gt hCRpos)]
    refine congrArg (((1 : ℝ) / (2 ^ s : ℝ)) * ·) (Finset.sum_congr rfl fun ρ hρ => ?_)
    simp only [C, consistentSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    cases hc : simConsistent S x ρ with
    | none => simp [hc] at hρ
    | some v =>
        rcases v with ⟨r, aVec, bVec⟩
        have hfilt : (@Finset.filter _ (fun ρ' => f_i ρ' = f_i ρ) (Classical.decPred _) C).card =
            (prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)).card := by
          congr 1
          ext ρ'
          simp only [C, consistentSet, prefixABSet, Finset.mem_filter, Finset.mem_univ, true_and,
            f_i, hc]
          cases hc' : simConsistent S x ρ' <;> simp
        rw [hfilt]
  have hPrefA : ∀ i : Fin k,
      shannonEntropy (projPrefixA S x i) =
        binaryEntropy ((C.card : ℝ) / (2 ^ s : ℝ)) +
        ((1 : ℝ) / (2 ^ s : ℝ)) * ∑ ρ ∈ C,
          Real.logb 2 ((C.card : ℝ) /
            ((match simConsistent S x ρ with
              | some (_, aVec, bVec) =>
                  (prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card
              | none => 1) : ℝ)) := by
    intro i
    let f_i : Fin (2 ^ s) → List (Word × Word) × Word :=
      fun ρ => match simConsistent S x ρ with
        | some (_, aVec, bVec) => (transcriptPrefix aVec bVec i, aVec i)
        | none => ([], [])
    have hfn : projPrefixA S x i = fun ρ => if ρ ∈ C then some (f_i ρ) else none := by
      funext ρ
      simp only [projPrefixA, C, consistentSet, Finset.mem_filter, Finset.mem_univ, true_and, f_i]
      cases simConsistent S x ρ <;> simp
    rw [hfn, shannonEntropy_option_group hSpos C f_i]
    simp only [hCne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    rw [← mul_assoc, mul_one_div, div_right_comm, div_self (ne_of_gt hCRpos)]
    refine congrArg (((1 : ℝ) / (2 ^ s : ℝ)) * ·) (Finset.sum_congr rfl fun ρ hρ => ?_)
    simp only [C, consistentSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    cases hc : simConsistent S x ρ with
    | none => simp [hc] at hρ
    | some v =>
        rcases v with ⟨r, aVec, bVec⟩
        have hfilt : (@Finset.filter _ (fun ρ' => f_i ρ' = f_i ρ) (Classical.decPred _) C).card =
            (prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card := by
          congr 1
          ext ρ'
          simp only [C, consistentSet, prefixASet, Finset.mem_filter, Finset.mem_univ, true_and,
            f_i, hc]
          cases hc' : simConsistent S x ρ' <;> simp
        rw [hfilt]
  have hSim :
      shannonEntropy (simConsistent S x) =
        binaryEntropy ((C.card : ℝ) / (2 ^ s : ℝ)) +
        ((1 : ℝ) / (2 ^ s : ℝ)) * ∑ ρ ∈ C,
          Real.logb 2 ((C.card : ℝ) /
            ((match simConsistent S x ρ with
              | some (r, aVec, bVec) => (exactViewSet S x r aVec bVec).card
              | none => 1) : ℝ)) := by
    let f_s : Fin (2 ^ s) →
        Fin (2 ^ q) × (Fin k → Word) × (Fin k → Fin (2 ^ V.msgLen.eval x.length)) :=
      fun ρ => match simConsistent S x ρ with
        | some v => v
        | none => (⟨0, hQpos⟩, fun _ => [], fun _ => ⟨0, by positivity⟩)
    have hfn : simConsistent S x = fun ρ => if ρ ∈ C then some (f_s ρ) else none := by
      funext ρ
      simp only [C, consistentSet, Finset.mem_filter, Finset.mem_univ, true_and, f_s]
      cases simConsistent S x ρ <;> simp
    conv_lhs => rw [hfn]
    rw [shannonEntropy_option_group hSpos C f_s]
    simp only [hCne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    rw [← mul_assoc, mul_one_div, div_right_comm, div_self (ne_of_gt hCRpos)]
    refine congrArg (((1 : ℝ) / (2 ^ s : ℝ)) * ·) (Finset.sum_congr rfl fun ρ hρ => ?_)
    simp only [C, consistentSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    cases hc : simConsistent S x ρ with
    | none => simp [hc] at hρ
    | some v =>
        rcases v with ⟨r, aVec, bVec⟩
        have hfilt : (@Finset.filter _ (fun ρ' => f_s ρ' = f_s ρ) (Classical.decPred _) C).card =
            (exactViewSet S x r aVec bVec).card := by
          congr 1
          ext ρ'
          simp only [C, consistentSet, exactViewSet, Finset.mem_filter, Finset.mem_univ, true_and,
            f_s, hc]
          cases hc' : simConsistent S x ρ' <;> simp
        rw [hfilt]
  -- Step 5: Subtract `hY` from `hX`; all `(k + 1) * h_2(|C|/2^s)` cancel identically!
  rw [hX, hY, hU, hSim]
  simp_rw [hPref, hPrefA, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hQ_sum : ((C.card : ℝ) / (2 ^ s : ℝ)) * Real.logb 2 (2 ^ q : ℝ) =
      (1 / (2 ^ s : ℝ)) * ∑ _ρ ∈ C, Real.logb 2 (2 ^ q : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hQ_sum]
  -- Combine all sums over `ρ ∈ C` pointwise!
  have hpoint : ∀ ρ ∈ C,
      Real.logb 2 (2 ^ q : ℝ) +
      (∑ i : Fin k, Real.logb 2 ((C.card : ℝ) /
        ((match simConsistent S x ρ with
          | some (_, aVec, bVec) =>
              (prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)).card
          | none => 1) : ℝ))) -
      (∑ i : Fin k, Real.logb 2 ((C.card : ℝ) /
        ((match simConsistent S x ρ with
          | some (_, aVec, bVec) =>
              (prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card
          | none => 1) : ℝ))) -
      Real.logb 2 ((C.card : ℝ) /
        ((match simConsistent S x ρ with
          | some (r, aVec, bVec) => (exactViewSet S x r aVec bVec).card
          | none => 1) : ℝ)) =
      Real.logb 2 ((fortnowRatio S x ρ : ℝ) / ((C.card : ℝ) / (2 ^ q : ℝ))) := by
    intro ρ hρ
    simp only [C, consistentSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    cases hc : simConsistent S x ρ with
    | none => simp [hc] at hρ
    | some v =>
        rcases v with ⟨r, aVec, bVec⟩
        have hEpos : (0 : ℝ) < ((exactViewSet S x r aVec bVec).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨ρ, by simp [exactViewSet, hc]⟩
        have hApos : ∀ i : Fin k,
            (0 : ℝ) < ((prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card : ℝ) := fun i => by
          exact_mod_cast Finset.card_pos.mpr ⟨ρ, by simp [prefixASet, hc]⟩
        have hABpos : ∀ i : Fin k,
            (0 : ℝ) < ((prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)).card : ℝ) := fun i => by
          exact_mod_cast Finset.card_pos.mpr ⟨ρ, by simp [prefixABSet, hc]⟩
        have hpath_cast : (proverPathProb (simProver S) x aVec bVec : ℝ) =
            ∏ i : Fin k,
              (((prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)).card : ℝ) /
               ((prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card : ℝ)) := by
          simp only [proverPathProb, Rat.cast_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hAne : (prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card ≠ 0 := by
            have := hApos i; exact_mod_cast ne_of_gt this
          simp only [simProver, hAne, ↓reduceIte, Rat.cast_div, Rat.cast_natCast]
        have hpath_pos : (0 : ℝ) < (proverPathProb (simProver S) x aVec bVec : ℝ) := by
          exact_mod_cast proverPathProb_simProver_pos S x hc
        have hlog_prod : Real.logb 2 (proverPathProb (simProver S) x aVec bVec : ℝ) =
            ∑ i : Fin k,
              (Real.logb 2 ((prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)).card : ℝ) -
               Real.logb 2 ((prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card : ℝ)) := by
          rw [hpath_cast]
          simp only [Real.logb, Real.log_prod (fun i _ => ne_of_gt (div_pos (hABpos i) (hApos i))),
            Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.log_div (ne_of_gt (hABpos i)) (ne_of_gt (hApos i)), sub_div]
        have hfr : (fortnowRatio S x ρ : ℝ) =
            ((exactViewSet S x r aVec bVec).card : ℝ) /
              (proverPathProb (simProver S) x aVec bVec : ℝ) := by
          unfold fortnowRatio; rw [hc]; push_cast; rfl
        rw [hfr,
          Real.logb_div (ne_of_gt (div_pos hEpos hpath_pos)) (ne_of_gt (div_pos hCRpos hQRpos)),
          Real.logb_div (ne_of_gt hEpos) (ne_of_gt hpath_pos),
          Real.logb_div (ne_of_gt hCRpos) (ne_of_gt hQRpos),
          hlog_prod,
          Real.logb_div (ne_of_gt hCRpos) (ne_of_gt hEpos)]
        have hs1 : ∑ i : Fin k, Real.logb 2 ((C.card : ℝ) /
            ((prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)).card : ℝ)) =
            ∑ i : Fin k, (Real.logb 2 (C.card : ℝ) -
              Real.logb 2 ((prefixABSet S x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)).card : ℝ)) :=
          Finset.sum_congr rfl fun i _ => Real.logb_div (ne_of_gt hCRpos) (ne_of_gt (hABpos i))
        have hs2 : ∑ i : Fin k, Real.logb 2 ((C.card : ℝ) /
            ((prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card : ℝ)) =
            ∑ i : Fin k, (Real.logb 2 (C.card : ℝ) -
              Real.logb 2 ((prefixASet S x i (transcriptPrefix aVec bVec i) (aVec i)).card : ℝ)) :=
          Finset.sum_congr rfl fun i _ => Real.logb_div (ne_of_gt hCRpos) (ne_of_gt (hApos i))
        rw [hs1, hs2]
        simp only [Finset.sum_sub_distrib]
        ring
  rw [Finset.sum_comm (s := Finset.univ) (t := C), Finset.sum_comm (s := Finset.univ) (t := C)]
  have hcomb : ∀ (hb : ℝ) (f1 f2 f3 f4 : Fin (2 ^ s) → ℝ),
      (hb + (1 / (2 ^ s : ℝ)) * ∑ ρ ∈ C, f1 ρ +
        ((k : ℝ) * hb + (1 / (2 ^ s : ℝ)) * ∑ ρ ∈ C, f2 ρ)) -
      ((k : ℝ) * hb + (1 / (2 ^ s : ℝ)) * ∑ ρ ∈ C, f3 ρ +
        (hb + (1 / (2 ^ s : ℝ)) * ∑ ρ ∈ C, f4 ρ)) =
      (1 / (2 ^ s : ℝ)) * ∑ ρ ∈ C, (f1 ρ + f2 ρ - f3 ρ - f4 ρ) := by
    intro hb f1 f2 f3 f4
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hcomb]
  congr 1
  exact Finset.sum_congr rfl hpoint

/-- **Yes-Instance Zero Entropy Gap (`H(samplerX) = H(samplerY)`):**
When `S` matches `(P, V)(x)` with `nonAbortFrac ≥ 1/2`, the two unconditional samplers have
identically equal Shannon entropy (`H(samplerX) = H(samplerY)`). -/
theorem fortnow87_entropy_eq_on_yes {k : Nat} {V : RoundVerifier k}
    {P : RoundProver V} {S : PZKSimulator V} {x : Word}
    (hNA : (1 : ℚ) / 2 ≤ nonAbortFrac S x)
    (hMatch : ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) :
    shannonEntropy (samplerX S x) = shannonEntropy (samplerY S x) := by
  have hcons := simConsistent_eq_simOutput_on_yes hNA hMatch
  have hset_eq : consistentSet S x = nonAbortSet S x := by
    ext ρ; simp [consistentSet, nonAbortSet, hcons]
  have hCpos : 0 < (consistentSet S x).card := by
    rw [hset_eq]
    by_contra h0
    have hc : (nonAbortSet S x).card = 0 := Nat.eq_zero_of_not_pos h0
    simp only [nonAbortFrac, hc, Nat.cast_zero, zero_div] at hNA
    linarith
  have hid := fortnow87_entropy_diff_identity S x hCpos
  have hzero : ∑ ρ ∈ consistentSet S x,
      Real.logb 2 ((fortnowRatio S x ρ : ℝ) /
        (((consistentSet S x).card : ℝ) / (2 ^ V.coinLen.eval x.length : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    have hfr := fortnowRatio_eq_on_yes hNA hMatch hρ
    have hfrR : (fortnowRatio S x ρ : ℝ) =
        ((consistentSet S x).card : ℝ) / (2 ^ V.coinLen.eval x.length : ℝ) := by
      have h' := congrArg (Rat.cast (K := ℝ)) hfr
      push_cast at h'; exact h'
    have hpos : (0 : ℝ) < ((consistentSet S x).card : ℝ) / (2 ^ V.coinLen.eval x.length : ℝ) := by
      exact div_pos (by exact_mod_cast hCpos) (by positivity)
    rw [hfrR, div_self (ne_of_gt hpos), Real.logb_one]
  rw [hzero, mul_zero] at hid
  linarith

/-- **No-Instance Quantitative Entropy-Gap Theorem (`H(samplerX) - H(samplerY) ≥ 4`):**
If soundness holds at `2 ^ (-36)` (`acceptProb (simProver S) x ≤ 1 / 2^36`), `consistentFrac ≥ 1/4`,
and `badConsistentFrac ≤ 1/8`, then `shannonEntropy (samplerX S x) - shannonEntropy (samplerY S x) ≥ 4`! -/
theorem fortnow87_entropy_gap_on_no {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (hsnd : acceptProb (simProver S) x ≤ (1 : ℚ) / (2 ^ 36 : ℚ))
    (hC_ge : (1 : ℚ) / 4 ≤ consistentFrac S x)
    (hB_le : badConsistentFrac S x ≤ (1 : ℚ) / 8) :
    (4 : ℝ) ≤ shannonEntropy (samplerX S x) - shannonEntropy (samplerY S x) := by
  let s := S.simCoinLen.eval x.length
  let q := V.coinLen.eval x.length
  let C := consistentSet S x
  let A := accSet S x
  let B := badSet S x
  have hSRpos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
  have hQRpos : (0 : ℝ) < (2 ^ q : ℝ) := by positivity
  have hCpos : 0 < C.card := by
    by_contra h0
    have hc : C.card = 0 := Nat.eq_zero_of_not_pos h0
    simp only [consistentFrac] at hC_ge
    change (1 : ℚ) / 4 ≤ (C.card : ℚ) / (2 ^ s : ℚ) at hC_ge
    rw [hc] at hC_ge; norm_num at hC_ge
  have hCRpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCpos
  have hCR_ge : (2 ^ s : ℝ) / 4 ≤ (C.card : ℝ) := by
    have h1q : (1 : ℚ) / 4 ≤ (C.card : ℚ) / (2 ^ s : ℚ) := hC_ge
    have h1 : (1 : ℝ) / 4 ≤ (C.card : ℝ) / (2 ^ s : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr h1q
      push_cast at h'; exact h'
    rw [le_div_iff₀ hSRpos] at h1; linarith
  have hBR_le : (B.card : ℝ) ≤ (2 ^ s : ℝ) / 8 := by
    have h1q : (B.card : ℚ) / (2 ^ s : ℚ) ≤ (1 : ℚ) / 8 := hB_le
    have h1 : (B.card : ℝ) / (2 ^ s : ℝ) ≤ (1 : ℝ) / 8 := by
      have h' := (Rat.cast_le (K := ℝ)).mpr h1q
      push_cast at h'; exact h'
    rw [div_le_iff₀ hSRpos] at h1; linarith
  have hpart_card : (A.card : ℝ) + (B.card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast card_accSet_add_badSet S x
  have hA_ge_halfC : (C.card : ℝ) / 2 ≤ (A.card : ℝ) := by linarith
  have hApos : 0 < A.card := by
    by_contra h0
    have hc : A.card = 0 := Nat.eq_zero_of_not_pos h0
    have : (A.card : ℝ) = 0 := by exact_mod_cast hc
    linarith
  have hARpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  -- Split the master identity over `C = A ∪ B` (disjoint).
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    simp only [A, B, accSet, badSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases hc : simConsistent S x ρ with
    | none => simp [hc] at h1
    | some v => rcases v with ⟨r, aVec, bVec⟩; simp only [hc] at h1 h2; rw [h1] at h2; cases h2
  have hunion : A ∪ B = C := by
    ext ρ
    simp only [Finset.mem_union, A, B, C, accSet, badSet, consistentSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases hc : simConsistent S x ρ with
    | none => simp
    | some v => rcases v with ⟨r, aVec, bVec⟩; cases verifierAccepts V x r bVec <;> simp
  rw [fortnow87_entropy_diff_identity S x hCpos]
  let cR : ℝ := (C.card : ℝ) / (2 ^ q : ℝ)
  have hcRpos : 0 < cR := div_pos hCRpos hQRpos
  have hsplit_sum : ∑ ρ ∈ C, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR) =
      (∑ ρ ∈ A, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR)) +
      (∑ ρ ∈ B, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR)) := by
    rw [← hunion, Finset.sum_union hdisj]
  change (4 : ℝ) ≤ (1 / (2 ^ s : ℝ)) * ∑ ρ ∈ C, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR)
  rw [hsplit_sum]
  -- Bound the `A`-sum using Jensen on `z(ρ) = cR / fortnowRatio S x ρ`.
  have hA_sum : (A.card : ℝ) * (36 + Real.logb 2 ((A.card : ℝ) / (C.card : ℝ))) ≤
      ∑ ρ ∈ A, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR) := by
    have hj := real_logb2_jensen A (fun _ => 1 / (A.card : ℝ))
      (fun ρ => cR / (fortnowRatio S x ρ : ℝ))
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hARpos])
      (fun ρ _ => div_pos hcRpos (by exact_mod_cast fortnowRatio_pos S x ρ))
    have hsum_z : ∑ ρ ∈ A, (1 / (A.card : ℝ)) * (cR / (fortnowRatio S x ρ : ℝ)) ≤
        ((C.card : ℝ) / (A.card : ℝ)) * ((1 : ℝ) / (2 ^ 36 : ℝ)) := by
      have haccQ : ∑ ρ ∈ A, (1 : ℚ) / fortnowRatio S x ρ ≤ (2 ^ q : ℚ) * ((1 : ℚ) / (2 ^ 36 : ℚ)) :=
        le_trans (sum_inv_fortnowRatio_acc_le S x) (mul_le_mul_of_nonneg_left hsnd (by positivity))
      have haccR : ∑ ρ ∈ A, (1 : ℝ) / (fortnowRatio S x ρ : ℝ) ≤
          (2 ^ q : ℝ) * ((1 : ℝ) / (2 ^ 36 : ℝ)) := by
        have h' := (Rat.cast_le (K := ℝ)).mpr haccQ
        push_cast at h'; exact h'
      calc
        ∑ ρ ∈ A, (1 / (A.card : ℝ)) * (cR / (fortnowRatio S x ρ : ℝ))
            = (cR / (A.card : ℝ)) * ∑ ρ ∈ A, (1 : ℝ) / (fortnowRatio S x ρ : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
        _ ≤ (cR / (A.card : ℝ)) * ((2 ^ q : ℝ) * ((1 : ℝ) / (2 ^ 36 : ℝ))) :=
              mul_le_mul_of_nonneg_left haccR (by positivity)
        _ = ((C.card : ℝ) / (A.card : ℝ)) * ((1 : ℝ) / (2 ^ 36 : ℝ)) := by
              simp only [cR]; field_simp [ne_of_gt hQRpos, ne_of_gt hARpos]
    have hlog_le : Real.logb 2 (∑ ρ ∈ A, (1 / (A.card : ℝ)) * (cR / (fortnowRatio S x ρ : ℝ))) ≤
        Real.logb 2 (((C.card : ℝ) / (A.card : ℝ)) * ((1 : ℝ) / (2 ^ 36 : ℝ))) := by
      apply Real.logb_le_logb_of_le (by norm_num)
      · exact Finset.sum_pos (fun ρ _ => mul_pos (by positivity)
          (div_pos hcRpos (by exact_mod_cast fortnowRatio_pos S x ρ))) ⟨Classical.choose (Finset.card_pos.mp hApos),
            Classical.choose_spec (Finset.card_pos.mp hApos)⟩
      · exact hsum_z
    have hlog_rhs : Real.logb 2 (((C.card : ℝ) / (A.card : ℝ)) * ((1 : ℝ) / (2 ^ 36 : ℝ))) =
        -Real.logb 2 ((A.card : ℝ) / (C.card : ℝ)) - 36 := by
      rw [Real.logb_mul (ne_of_gt (div_pos hCRpos hARpos)) (by positivity),
        Real.logb_div (ne_of_gt hCRpos) (ne_of_gt hARpos),
        Real.logb_div (ne_of_gt hARpos) (ne_of_gt hCRpos),
        one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    have hj' : -(1 / (A.card : ℝ)) * ∑ ρ ∈ A, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR) ≤
        -Real.logb 2 ((A.card : ℝ) / (C.card : ℝ)) - 36 := by
      have hneg : ∑ ρ ∈ A, (1 / (A.card : ℝ)) * Real.logb 2 (cR / (fortnowRatio S x ρ : ℝ)) =
          -(1 / (A.card : ℝ)) * ∑ ρ ∈ A, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR) := by
        rw [← Finset.mul_sum, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
        have hfp : (0 : ℝ) < (fortnowRatio S x ρ : ℝ) := by exact_mod_cast fortnowRatio_pos S x ρ
        rw [Real.logb_div (ne_of_gt hcRpos) (ne_of_gt hfp),
          Real.logb_div (ne_of_gt hfp) (ne_of_gt hcRpos)]
        ring
      linarith [hneg ▸ le_trans hj hlog_le, hlog_rhs]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      36 + Real.logb 2 ((A.card : ℝ) / (C.card : ℝ)) ≤
        (1 / (A.card : ℝ)) * ∑ ρ ∈ A, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR))
      (le_of_lt hARpos)
    have hcancel : (A.card : ℝ) * ((1 / (A.card : ℝ)) *
        ∑ ρ ∈ A, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR)) =
        ∑ ρ ∈ A, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR) := by
      field_simp [ne_of_gt hARpos]
    linarith
  -- Bound the `B`-sum using Jensen on `z(ρ) = cR / fortnowRatio S x ρ` (`∑_B 1/Λ ≤ 2^q`).
  have hB_sum : (if 0 < (B.card : ℝ) / (C.card : ℝ) then
      (B.card : ℝ) * Real.logb 2 ((B.card : ℝ) / (C.card : ℝ)) else 0) ≤
      ∑ ρ ∈ B, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR) := by
    by_cases hB0 : B.card = 0
    · have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
      simp [hBe]
    · have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB0
      have hb_pos : 0 < (B.card : ℝ) / (C.card : ℝ) := div_pos hBpos hCRpos
      simp only [hb_pos, ↓reduceIte]
      have hj := real_logb2_jensen B (fun _ => 1 / (B.card : ℝ))
        (fun ρ => cR / (fortnowRatio S x ρ : ℝ))
        (fun _ _ => by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hBpos])
        (fun ρ _ => div_pos hcRpos (by exact_mod_cast fortnowRatio_pos S x ρ))
      have hsum_z : ∑ ρ ∈ B, (1 / (B.card : ℝ)) * (cR / (fortnowRatio S x ρ : ℝ)) ≤
          (C.card : ℝ) / (B.card : ℝ) := by
        have hbadR : ∑ ρ ∈ B, (1 : ℝ) / (fortnowRatio S x ρ : ℝ) ≤ (2 ^ q : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr (sum_inv_fortnowRatio_bad_le S x)
          push_cast at h'; exact h'
        calc
          ∑ ρ ∈ B, (1 / (B.card : ℝ)) * (cR / (fortnowRatio S x ρ : ℝ))
              = (cR / (B.card : ℝ)) * ∑ ρ ∈ B, (1 : ℝ) / (fortnowRatio S x ρ : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
          _ ≤ (cR / (B.card : ℝ)) * (2 ^ q : ℝ) :=
                mul_le_mul_of_nonneg_left hbadR (by positivity)
          _ = (C.card : ℝ) / (B.card : ℝ) := by
                simp only [cR]; field_simp [ne_of_gt hQRpos, ne_of_gt hBpos]
      have hlog_le : Real.logb 2 (∑ ρ ∈ B, (1 / (B.card : ℝ)) * (cR / (fortnowRatio S x ρ : ℝ))) ≤
          -Real.logb 2 ((B.card : ℝ) / (C.card : ℝ)) := by
        have h1 : Real.logb 2 (∑ ρ ∈ B, (1 / (B.card : ℝ)) * (cR / (fortnowRatio S x ρ : ℝ))) ≤
            Real.logb 2 ((C.card : ℝ) / (B.card : ℝ)) := by
          apply Real.logb_le_logb_of_le (by norm_num)
          · exact Finset.sum_pos (fun ρ _ => mul_pos (by positivity)
              (div_pos hcRpos (by exact_mod_cast fortnowRatio_pos S x ρ)))
              ⟨Classical.choose (Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)),
               Classical.choose_spec (Finset.card_pos.mp (Nat.pos_of_ne_zero hB0))⟩
          · exact hsum_z
        rw [Real.logb_div (ne_of_gt hCRpos) (ne_of_gt hBpos)] at h1
        rw [Real.logb_div (ne_of_gt hBpos) (ne_of_gt hCRpos)]
        linarith
      have hneg : ∑ ρ ∈ B, (1 / (B.card : ℝ)) * Real.logb 2 (cR / (fortnowRatio S x ρ : ℝ)) =
          -(1 / (B.card : ℝ)) * ∑ ρ ∈ B, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR) := by
        rw [← Finset.mul_sum, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
        have hfp : (0 : ℝ) < (fortnowRatio S x ρ : ℝ) := by exact_mod_cast fortnowRatio_pos S x ρ
        rw [Real.logb_div (ne_of_gt hcRpos) (ne_of_gt hfp),
          Real.logb_div (ne_of_gt hfp) (ne_of_gt hcRpos)]
        ring
      have hmul := mul_le_mul_of_nonneg_left (by linarith [hneg ▸ le_trans hj hlog_le] :
        Real.logb 2 ((B.card : ℝ) / (C.card : ℝ)) ≤
          (1 / (B.card : ℝ)) * ∑ ρ ∈ B, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR))
        (le_of_lt hBpos)
      have hcancel : (B.card : ℝ) * ((1 / (B.card : ℝ)) *
          ∑ ρ ∈ B, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR)) =
          ∑ ρ ∈ B, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR) := by
        field_simp [ne_of_gt hBpos]
      linarith
  -- Combine `A` and `B`: `h_2(|B|/|C|) ≤ 1`, `|A|/|C| ≥ 1/2`, `|C|/2^s ≥ 1/4`, so
  -- `(1/2^s) * (36 * |A| - |C| * h_2(|B|/|C|)) ≥ (1/4) * (18 - 1) = 17/4 > 4`!
  let δ : ℝ := (B.card : ℝ) / (C.card : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    simp only [δ]; rw [div_le_one hCRpos]; linarith [Nat.cast_nonneg (α := ℝ) A.card]
  have h1mδ : 1 - δ = (A.card : ℝ) / (C.card : ℝ) := by
    simp only [δ]; field_simp [ne_of_gt hCRpos]; linarith
  have hbin := binaryEntropy_le_one hδ0 hδ1
  have hbin_eq : (C.card : ℝ) * binaryEntropy δ =
      -(if 0 < (B.card : ℝ) / (C.card : ℝ) then
        (B.card : ℝ) * Real.logb 2 ((B.card : ℝ) / (C.card : ℝ)) else 0) -
      (A.card : ℝ) * Real.logb 2 ((A.card : ℝ) / (C.card : ℝ)) := by
    unfold binaryEntropy
    rw [h1mδ]
    have ha_pos : 0 < (A.card : ℝ) / (C.card : ℝ) := div_pos hARpos hCRpos
    simp only [ha_pos, ↓reduceIte, δ]
    split_ifs with hb
    · field_simp [ne_of_gt hCRpos]; ring
    · field_simp [ne_of_gt hCRpos]; ring
  have htot : 17 * (C.card : ℝ) ≤
      (∑ ρ ∈ A, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR)) +
      (∑ ρ ∈ B, Real.logb 2 ((fortnowRatio S x ρ : ℝ) / cR)) := by
    have hbinC : (C.card : ℝ) * binaryEntropy δ ≤ (C.card : ℝ) := by nlinarith
    linarith
  have hdiv : (4 : ℝ) ≤ (1 / (2 ^ s : ℝ)) * (17 * (C.card : ℝ)) := by
    rw [show (1 / (2 ^ s : ℝ)) * (17 * (C.card : ℝ)) = 17 * (C.card : ℝ) / (2 ^ s : ℝ) by ring,
      le_div_iff₀ hSRpos]
    linarith
  exact le_trans hdiv (mul_le_mul_of_nonneg_left htot (by positivity))

/-! ## Section 4: Chebyshev AEP Flattening -/

/-- `t`-fold independent product sampler `prodSampler f t : Fin (2 ^ (t * m)) → (Fin t → α)`. -/
def prodSampler {m : Nat} {α : Type*} (f : Fin (2 ^ m) → α) (t : Nat) :
    Fin (2 ^ (t * m)) → (Fin t → α) :=
  fun u j => f (tupleCoinEquiv t m u j)

/-- Preimage cardinality of `prodSampler f t` factors as the product of coordinate preimage sizes. -/
theorem card_preimage_prodSampler {m t : Nat} {α : Type*} [DecidableEq α]
    (f : Fin (2 ^ m) → α) (u : Fin (2 ^ (t * m))) :
    (Finset.univ.filter (fun u' : Fin (2 ^ (t * m)) =>
        prodSampler f t u' = prodSampler f t u)).card =
      ∏ j : Fin t,
        (Finset.univ.filter (fun x' : Fin (2 ^ m) =>
          f x' = f (tupleCoinEquiv t m u j))).card := by
  let S (j : Fin t) : Finset (Fin (2 ^ m)) :=
    Finset.univ.filter (fun x' : Fin (2 ^ m) => f x' = f (tupleCoinEquiv t m u j))
  have himg : (Finset.univ.filter (fun u' : Fin (2 ^ (t * m)) =>
      prodSampler f t u' = prodSampler f t u)).image (tupleCoinEquiv t m) =
      Fintype.piFinset S := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, S]
    constructor
    · rintro ⟨u', heq, rfl⟩ j
      exact congrFun heq j
    · intro hv
      refine ⟨(tupleCoinEquiv t m).symm v, ?_, (tupleCoinEquiv t m).apply_symm_apply v⟩
      funext j
      simp only [prodSampler, Equiv.apply_symm_apply]
      exact hv j
  rw [← Finset.card_image_of_injective _ (tupleCoinEquiv t m).injective, himg, Fintype.card_piFinset]

/-- **Chebyshev AEP / Flattening Lemma (`aep_typicality_bound`):**
For ANY finite-coin sampler `f : Fin (2 ^ m) → α` (`m ≥ 0`) and ANY `t ≥ 64 * (m + 1) ^ 2`
(`t ≥ 1`), at least `15 / 16` of the `t`-tuples `u : Fin (2 ^ (t * m))` are `1/2`-typical:
`2 ^ (t * (m - H(f) - 1/2)) ≤ |(prodSampler f t)⁻¹(prodSampler f t u)| ≤ 2 ^ (t * (m - H(f) + 1/2))`! -/
theorem aep_typicality_bound {m t : Nat} {α : Type*} [DecidableEq α]
    (f : Fin (2 ^ m) → α) (ht : 64 * (m + 1) ^ 2 ≤ t) :
    let H := shannonEntropy f
    let typSet := Finset.univ.filter (fun u : Fin (2 ^ (t * m)) =>
      |(t : ℝ) * H - ∑ j : Fin t,
        Real.logb 2 ((2 ^ m : ℝ) /
          ((Finset.univ.filter (fun x' : Fin (2 ^ m) =>
            f x' = f (tupleCoinEquiv t m u j))).card : ℝ))| ≤ (t : ℝ) / 2)
    ((15 : ℝ) / 16) ≤ (typSet.card : ℝ) / (2 ^ (t * m) : ℝ) := by
  intro H typSet
  have htpos : 0 < t := by have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m); omega
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  have hMpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hTMpos : (0 : ℝ) < (2 ^ (t * m) : ℝ) := by positivity
  -- Define centered single-coordinate surprisal `Z x = log_2(2^m / |f⁻¹(f x)|) - H`.
  let z0 : Fin (2 ^ m) → ℝ := fun x =>
    Real.logb 2 ((2 ^ m : ℝ) / ((Finset.univ.filter (fun x' : Fin (2 ^ m) => f x' = f x)).card : ℝ))
  let Z : Fin (2 ^ m) → ℝ := fun x => z0 x - H
  have hH_eq : H = (1 / (2 ^ m : ℝ)) * ∑ x : Fin (2 ^ m), z0 x := by
    have hne : 2 ^ m ≠ 0 := by positivity
    simp only [H, shannonEntropy, hne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, z0]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2; exact_mod_cast congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hmean : ∑ x : Fin (2 ^ m), Z x = 0 := by
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hH_eq]
    push_cast
    field_simp [ne_of_gt hMpos]
    ring
  have hz0_bounds : ∀ x : Fin (2 ^ m), 0 ≤ z0 x ∧ z0 x ≤ (m : ℝ) := by
    intro x
    have hcpos : 0 < (Finset.univ.filter (fun x' : Fin (2 ^ m) => f x' = f x)).card :=
      Finset.card_pos.mpr ⟨x, by simp⟩
    have hcle : (Finset.univ.filter (fun x' : Fin (2 ^ m) => f x' = f x)).card ≤ 2 ^ m :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    have hc1 : (1 : ℝ) ≤ ((Finset.univ.filter (fun x' : Fin (2 ^ m) => f x' = f x)).card : ℝ) := by
      exact_mod_cast hcpos
    have hcleR : ((Finset.univ.filter (fun x' : Fin (2 ^ m) => f x' = f x)).card : ℝ) ≤ (2 ^ m : ℝ) := by
      exact_mod_cast hcle
    constructor
    · exact Real.logb_nonneg (by norm_num) (by rw [one_le_div (by linarith)]; exact hcleR)
    · have hle : (2 ^ m : ℝ) / ((Finset.univ.filter (fun x' : Fin (2 ^ m) => f x' = f x)).card : ℝ) ≤
          (2 ^ m : ℝ) := div_le_self (le_of_lt hMpos) hc1
      calc
        z0 x ≤ Real.logb 2 (2 ^ m : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (div_pos hMpos (by linarith)) hle
        _ = (m : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hH_bounds : 0 ≤ H ∧ H ≤ (m : ℝ) := by
    rw [hH_eq]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => (hz0_bounds x).1)
    · have hsum : ∑ x : Fin (2 ^ m), z0 x ≤ (2 ^ m : ℝ) * (m : ℝ) := by
        calc
          ∑ x : Fin (2 ^ m), z0 x ≤ ∑ _x : Fin (2 ^ m), (m : ℝ) :=
            Finset.sum_le_sum fun x _ => (hz0_bounds x).2
          _ = (2 ^ m : ℝ) * (m : ℝ) := by simp
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ))
      have hc : (1 / (2 ^ m : ℝ)) * ((2 ^ m : ℝ) * (m : ℝ)) = (m : ℝ) := by
        field_simp [ne_of_gt hMpos]
      linarith
  have hZsq_le : ∀ x : Fin (2 ^ m), (Z x) ^ 2 ≤ ((m + 1 : Nat) : ℝ) ^ 2 := by
    intro x
    have h1 := hz0_bounds x
    have habs : |Z x| ≤ ((m + 1 : Nat) : ℝ) := by
      rw [abs_le]; push_cast; constructor <;> linarith
    nlinarith [sq_abs (Z x), abs_nonneg (Z x)]
  -- Second moment of `S(u) = ∑ j, Z (tupleCoinEquiv t m u j)`: cross terms vanish by independence!
  let Ssum : Fin (2 ^ (t * m)) → ℝ := fun u => ∑ j : Fin t, Z (tupleCoinEquiv t m u j)
  have hvar : ∑ u : Fin (2 ^ (t * m)), (Ssum u) ^ 2 ≤
      (2 ^ (t * m) : ℝ) * (t : ℝ) * ((m + 1 : Nat) : ℝ) ^ 2 := by
    have hreidx : ∑ u : Fin (2 ^ (t * m)), (Ssum u) ^ 2 =
        ∑ v : Fin t → Fin (2 ^ m), (∑ j : Fin t, Z (v j)) ^ 2 :=
      Fintype.sum_equiv (tupleCoinEquiv t m) (fun u => (Ssum u) ^ 2)
        (fun v => (∑ j : Fin t, Z (v j)) ^ 2) (fun _ => rfl)
    rw [hreidx]
    have hexp : ∑ v : Fin t → Fin (2 ^ m), (∑ j : Fin t, Z (v j)) ^ 2 =
        ∑ j₁ : Fin t, ∑ j₂ : Fin t, ∑ v : Fin t → Fin (2 ^ m), Z (v j₁) * Z (v j₂) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hexp]
    have hcross : ∀ j₁ j₂ : Fin t, j₁ ≠ j₂ →
        ∑ v : Fin t → Fin (2 ^ m), Z (v j₁) * Z (v j₂) = 0 := by
      intro j₁ j₂ hne
      -- Factor out coordinate `j₁` using `Function.update`.
      let eJ : (Fin (2 ^ m) × ({k : Fin t // k ≠ j₁} → Fin (2 ^ m))) ≃ (Fin t → Fin (2 ^ m)) :=
        { toFun := fun ⟨x, rest⟩ k => if hk : k = j₁ then x else rest ⟨k, hk⟩
          invFun := fun v => (v j₁, fun k => v k.1)
          left_inv := fun ⟨x, rest⟩ => by
            refine Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk])
          right_inv := fun v => by
            funext k; by_cases hk : k = j₁ <;> simp [hk] }
      rw [← Fintype.sum_equiv eJ _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hterm : ∀ x rest, Z (eJ (x, rest) j₁) * Z (eJ (x, rest) j₂) =
          Z x * Z (rest ⟨j₂, hne.symm⟩) := by
        intro x rest; simp [eJ, hne.symm]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hmean, zero_mul]
    have hdiag : ∀ j : Fin t,
        ∑ v : Fin t → Fin (2 ^ m), Z (v j) * Z (v j) ≤
          (2 ^ (t * m) : ℝ) * ((m + 1 : Nat) : ℝ) ^ 2 := by
      intro j
      calc
        ∑ v : Fin t → Fin (2 ^ m), Z (v j) * Z (v j)
            ≤ ∑ _v : Fin t → Fin (2 ^ m), ((m + 1 : Nat) : ℝ) ^ 2 :=
              Finset.sum_le_sum fun v _ => by rw [← sq]; exact hZsq_le (v j)
        _ = (2 ^ (t * m) : ℝ) * ((m + 1 : Nat) : ℝ) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
                Finset.prod_const, nsmul_eq_mul, ← Nat.pow_mul, Nat.mul_comm t m]
              push_cast; rfl
    calc
      ∑ j₁ : Fin t, ∑ j₂ : Fin t, ∑ v : Fin t → Fin (2 ^ m), Z (v j₁) * Z (v j₂)
          = ∑ j₁ : Fin t, ∑ v : Fin t → Fin (2 ^ m), Z (v j₁) * Z (v j₁) := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_eq_single j₁ (fun j₂ _ hne => hcross j₁ j₂ hne.symm) (by simp)]
      _ ≤ ∑ _j₁ : Fin t, (2 ^ (t * m) : ℝ) * ((m + 1 : Nat) : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j₁ _ => hdiag j₁
      _ = (2 ^ (t * m) : ℝ) * (t : ℝ) * ((m + 1 : Nat) : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Chebyshev bound on the atypical complement `typSetᶜ`.
  have hbad_le : ((typSetᶜ).card : ℝ) * ((t : ℝ) / 2) ^ 2 ≤
      ∑ u : Fin (2 ^ (t * m)), (Ssum u) ^ 2 := by
    calc
      ((typSetᶜ).card : ℝ) * ((t : ℝ) / 2) ^ 2
          = ∑ _u ∈ typSetᶜ, ((t : ℝ) / 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ typSetᶜ, (Ssum u) ^ 2 := by
            refine Finset.sum_le_sum fun u hu => ?_
            simp only [typSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hu
            have hS : Ssum u = (∑ j : Fin t, z0 (tupleCoinEquiv t m u j)) - (t : ℝ) * H := by
              simp [Ssum, Z, Finset.sum_sub_distrib]
            have habs : (t : ℝ) / 2 < |Ssum u| := by
              rw [hS, abs_sub_comm]; exact hu
            nlinarith [sq_abs (Ssum u), abs_nonneg (Ssum u)]
      _ ≤ ∑ u : Fin (2 ^ (t * m)), (Ssum u) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have ht_ge : (64 : ℝ) * ((m + 1 : Nat) : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast ht
  have hbad_frac : ((typSetᶜ).card : ℝ) / (2 ^ (t * m) : ℝ) ≤ (1 : ℝ) / 16 := by
    have hsq : ((typSetᶜ).card : ℝ) * ((t : ℝ) ^ 2 / 4) ≤
        (2 ^ (t * m) : ℝ) * (t : ℝ) * ((m + 1 : Nat) : ℝ) ^ 2 := by
      have h1 := le_trans hbad_le hvar
      linarith [show ((t : ℝ) / 2) ^ 2 = (t : ℝ) ^ 2 / 4 by ring]
    rw [div_le_iff₀ hTMpos]
    have hstep1 : ((typSetᶜ).card : ℝ) * ((t : ℝ) / 4) ≤
        (2 ^ (t * m) : ℝ) * ((m + 1 : Nat) : ℝ) ^ 2 := by
      have hmul : ((typSetᶜ).card : ℝ) * ((t : ℝ) / 4) * (t : ℝ) ≤
          (2 ^ (t * m) : ℝ) * ((m + 1 : Nat) : ℝ) ^ 2 * (t : ℝ) := by linarith
      exact le_of_mul_le_mul_right hmul htR
    nlinarith
  have hpart : (typSet.card : ℝ) + ((typSetᶜ).card : ℝ) = (2 ^ (t * m) : ℝ) := by
    have hc : typSet.card + (typSetᶜ).card = 2 ^ (t * m) := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    exact_mod_cast hc
  rw [le_div_iff₀ hTMpos]
  rw [div_le_iff₀ hTMpos] at hbad_frac
  linarith

/-- Consequence of `aep_typicality_bound`: on any typical `t`-tuple `u`, the `t`-fold preimage
cardinality satisfies the exact two-sided exponential sandwich
`2^(t * (m - H - 1/2)) ≤ |(prodSampler f t)⁻¹(prodSampler f t u)| ≤ 2^(t * (m - H + 1/2))`. -/
theorem aep_preimage_sandwich {m t : Nat} {α : Type*} [DecidableEq α]
    (f : Fin (2 ^ m) → α) (u : Fin (2 ^ (t * m)))
    (htyp : |(t : ℝ) * shannonEntropy f - ∑ j : Fin t,
        Real.logb 2 ((2 ^ m : ℝ) /
          ((Finset.univ.filter (fun x' : Fin (2 ^ m) =>
            f x' = f (tupleCoinEquiv t m u j))).card : ℝ))| ≤ (t : ℝ) / 2) :
    Real.rpow 2 ((t : ℝ) * ((m : ℝ) - shannonEntropy f - 1 / 2)) ≤
      ((Finset.univ.filter (fun u' : Fin (2 ^ (t * m)) =>
        prodSampler f t u' = prodSampler f t u)).card : ℝ) ∧
    ((Finset.univ.filter (fun u' : Fin (2 ^ (t * m)) =>
        prodSampler f t u' = prodSampler f t u)).card : ℝ) ≤
      Real.rpow 2 ((t : ℝ) * ((m : ℝ) - shannonEntropy f + 1 / 2)) := by
  let Pcard : ℝ := ((Finset.univ.filter (fun u' : Fin (2 ^ (t * m)) =>
    prodSampler f t u' = prodSampler f t u)).card : ℝ)
  have hPpos : 0 < Pcard := by
    change (0 : ℝ) < ((Finset.univ.filter (fun u' : Fin (2 ^ (t * m)) =>
      prodSampler f t u' = prodSampler f t u)).card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨u, by simp⟩
  have hMpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hlog_eq : Real.logb 2 Pcard =
      (t : ℝ) * (m : ℝ) - ∑ j : Fin t,
        Real.logb 2 ((2 ^ m : ℝ) /
          ((Finset.univ.filter (fun x' : Fin (2 ^ m) =>
            f x' = f (tupleCoinEquiv t m u j))).card : ℝ)) := by
    have hprod : Pcard = ∏ j : Fin t,
        ((Finset.univ.filter (fun x' : Fin (2 ^ m) =>
          f x' = f (tupleCoinEquiv t m u j))).card : ℝ) := by
      simp only [Pcard, card_preimage_prodSampler, Nat.cast_prod]
    rw [hprod]
    have hne_fib : ∀ j ∈ (Finset.univ : Finset (Fin t)),
        ((Finset.univ.filter (fun x' : Fin (2 ^ m) =>
          f x' = f (tupleCoinEquiv t m u j))).card : ℝ) ≠ 0 := fun j _ =>
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr ⟨tupleCoinEquiv t m u j, by simp⟩))
    simp only [Real.logb]
    rw [Real.log_prod hne_fib, Finset.sum_div]
    have hterm : ∀ j : Fin t,
        Real.log ((2 ^ m : ℝ) /
          ((Finset.univ.filter (fun x' : Fin (2 ^ m) =>
            f x' = f (tupleCoinEquiv t m u j))).card : ℝ)) / Real.log 2 =
        (m : ℝ) - Real.log ((Finset.univ.filter (fun x' : Fin (2 ^ m) =>
            f x' = f (tupleCoinEquiv t m u j))).card : ℝ) / Real.log 2 := by
      intro j
      have hc : (0 : ℝ) < ((Finset.univ.filter (fun x' : Fin (2 ^ m) =>
          f x' = f (tupleCoinEquiv t m u j))).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨tupleCoinEquiv t m u j, by simp⟩
      have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      rw [Real.log_div (ne_of_gt hMpos) (ne_of_gt hc), sub_div, Real.log_pow]
      field_simp [hln2]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have habs := abs_le.mp htyp
  have hlow : (t : ℝ) * ((m : ℝ) - shannonEntropy f - 1 / 2) ≤ Real.logb 2 Pcard := by
    rw [hlog_eq]; linarith
  have hup : Real.logb 2 Pcard ≤ (t : ℝ) * ((m : ℝ) - shannonEntropy f + 1 / 2) := by
    rw [hlog_eq]; linarith
  have h2pow : Real.rpow 2 (Real.logb 2 Pcard) = Pcard :=
    Real.rpow_logb (by norm_num) (by norm_num) hPpos
  constructor
  · change _ ≤ Pcard
    rw [← h2pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlow
  · change Pcard ≤ _
    rw [← h2pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hup

/-! ## Section 5: Rational Martingale Tail Bound and Sequential Repetition Verifier -/

/-- **Pure-Rational Martingale Tail Bound (`(8 / 9) ^ (t / 2)`):**
For any `n : Nat` and any probability distribution `w : (Fin (2 * n) → Bool) → ℚ` (`w ≥ 0`,
`∑ w = 1`) whose conditional probability of `b_j = true` given any prefix `(b_0, ..., b_{j-1})` is
at most `1 / 3`, the total probability of `n` or more `true` outcomes is at most `(8 / 9) ^ n`.
Proved completely rationally using the exponential potential `2 ^ (count true)` (`E[2^{X_j}] ≤ 4/3`). -/
theorem rational_martingale_tail (n : Nat) (w : (Fin (2 * n) → Bool) → ℚ)
    (hw_nonneg : ∀ v, 0 ≤ w v)
    (hw_sum : ∑ v : Fin (2 * n) → Bool, w v = 1)
    (hcond : ∀ (j : Fin (2 * n)) (pref : Fin j.val → Bool),
      (∑ v : Fin (2 * n) → Bool,
        if (∀ i : Fin j.val, v ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ = pref i) ∧ v j = true
        then w v else 0) ≤
      ((1 : ℚ) / 3) * (∑ v : Fin (2 * n) → Bool,
        if (∀ i : Fin j.val, v ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ = pref i)
        then w v else 0)) :
    (∑ v : Fin (2 * n) → Bool,
      if n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => v j = true)).card
      then w v else 0) ≤ ((8 : ℚ) / 9) ^ n := by
  -- Prove by induction on `d ≤ 2 * n` that `E[2^(count in first d bits)] ≤ (4/3)^d`.
  have hmgf : ∀ (d : Nat) (hd : d ≤ 2 * n),
      ∑ v : Fin (2 * n) → Bool,
        w v * (2 : ℚ) ^ ((Finset.univ.filter (fun j : Fin d => v ⟨j.val, by omega⟩ = true)).card) ≤
      ((4 : ℚ) / 3) ^ d := by
    intro d
    induction d with
    | zero =>
        intro _
        simp [hw_sum]
    | succ d ih =>
        intro hd
        let jd : Fin (2 * n) := ⟨d, hd⟩
        -- Group by prefix `pref : Fin d → Bool`.
        let pSum (pref : Fin d → Bool) (b : Bool) : ℚ :=
          ∑ v : Fin (2 * n) → Bool,
            if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) ∧ v jd = b then w v else 0
        have hpart : ∀ (f : (Fin (2 * n) → Bool) → ℚ),
            ∑ v : Fin (2 * n) → Bool, f v =
            ∑ pref : Fin d → Bool, ∑ v : Fin (2 * n) → Bool,
              if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then f v else 0 := by
          intro f
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single (fun i : Fin d => v ⟨i.val, by omega⟩)]
          · simp
          · intro pref _ hne
            have hnot : ¬(∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) := fun h => hne (funext fun i => (h i).symm)
            simp [hnot]
          · simp
        have hstep_pref : ∀ pref : Fin d → Bool,
            (∑ v : Fin (2 * n) → Bool,
              if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then
                w v * (2 : ℚ) ^ ((Finset.univ.filter
                  (fun j : Fin (d + 1) => v ⟨j.val, by omega⟩ = true)).card)
              else 0) ≤
            ((4 : ℚ) / 3) * (∑ v : Fin (2 * n) → Bool,
              if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then
                w v * (2 : ℚ) ^ ((Finset.univ.filter
                  (fun j : Fin d => v ⟨j.val, by omega⟩ = true)).card)
              else 0) := by
          intro pref
          let cPref : Nat := (Finset.univ.filter (fun i : Fin d => pref i = true)).card
          have hcard_eq : ∀ v : Fin (2 * n) → Bool,
              (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) →
              (Finset.univ.filter (fun j : Fin d => v ⟨j.val, by omega⟩ = true)).card = cPref := by
            intro v hv; simp only [cPref]; congr 1; ext i; simp [hv i]
          have hcard_succ : ∀ v : Fin (2 * n) → Bool,
              (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) →
              (Finset.univ.filter (fun j : Fin (d + 1) => v ⟨j.val, by omega⟩ = true)).card =
                cPref + (if v jd = true then 1 else 0) := by
            intro v hv
            have hsp : Finset.univ.filter (fun j : Fin (d + 1) => v ⟨j.val, by omega⟩ = true) =
                (Finset.univ.filter (fun i : Fin d => pref i = true)).image Fin.castSucc ∪
                (if v jd = true then {Fin.last d} else ∅) := by
              ext j
              cases j using Fin.lastCases with
              | last =>
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                    Finset.mem_image]
                  have hnot : ¬∃ a : Fin d, pref a = true ∧ a.castSucc = Fin.last d := by
                    rintro ⟨a, _, ha⟩; exact absurd (congrArg Fin.val ha) (by simp; omega)
                  simp only [hnot, false_or, Fin.val_last]
                  cases hvj : v jd <;> simp [jd] at hvj ⊢
              | cast i =>
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                    Finset.mem_image, Fin.val_castSucc, hv i]
                  have hne : i.castSucc ≠ Fin.last d := by
                    intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
                  cases v jd <;> simp [hne, Fin.castSucc_inj]
            have hdisj_sp : Disjoint
                ((Finset.univ.filter (fun i : Fin d => pref i = true)).image Fin.castSucc)
                (if v jd = true then {Fin.last d} else ∅) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              simp only [Finset.mem_image] at h1
              rcases h1 with ⟨i, _, rfl⟩
              split_ifs at h2 with hvj
              · simp only [Finset.mem_singleton] at h2
                exact absurd (congrArg Fin.val h2) (by simp; omega)
              · simp at h2
            rw [hsp, Finset.card_union_of_disjoint hdisj_sp,
              Finset.card_image_of_injective _ (Fin.castSucc_injective d)]
            cases v jd <;> simp [cPref]
          have hLHS : (∑ v : Fin (2 * n) → Bool,
              if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then
                w v * (2 : ℚ) ^ ((Finset.univ.filter
                  (fun j : Fin (d + 1) => v ⟨j.val, by omega⟩ = true)).card)
              else 0) =
              ((2 : ℚ) ^ cPref) * (pSum pref false + 2 * pSum pref true) := by
            have hterm : ∀ v : Fin (2 * n) → Bool,
                (if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then
                  w v * (2 : ℚ) ^ ((Finset.univ.filter
                    (fun j : Fin (d + 1) => v ⟨j.val, by omega⟩ = true)).card)
                else 0) =
                ((2 : ℚ) ^ cPref) *
                  ((if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) ∧ v jd = false then w v else 0) +
                   2 * (if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) ∧ v jd = true then w v else 0)) := by
              intro v
              let Pv : Prop := ∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i
              change (if Pv then
                w v * (2 : ℚ) ^ ((Finset.univ.filter
                  (fun j : Fin (d + 1) => v ⟨j.val, by omega⟩ = true)).card) else 0) =
                ((2 : ℚ) ^ cPref) *
                  ((if Pv ∧ v jd = false then w v else 0) +
                   2 * (if Pv ∧ v jd = true then w v else 0))
              by_cases hv : Pv
              · rw [hcard_succ v hv]
                cases hvj : v jd <;> simp only [hv, true_and, Bool.false_eq_true,
                  Bool.true_eq_false, ↓reduceIte, pow_succ] <;> ring
              · simp [hv]
            simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
            rfl
          have hRHS : (∑ v : Fin (2 * n) → Bool,
              if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then
                w v * (2 : ℚ) ^ ((Finset.univ.filter
                  (fun j : Fin d => v ⟨j.val, by omega⟩ = true)).card)
              else 0) = ((2 : ℚ) ^ cPref) * (pSum pref false + pSum pref true) := by
            have hterm : ∀ v : Fin (2 * n) → Bool,
                (if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then
                  w v * (2 : ℚ) ^ ((Finset.univ.filter
                    (fun j : Fin d => v ⟨j.val, by omega⟩ = true)).card)
                else 0) =
                ((2 : ℚ) ^ cPref) *
                  ((if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) ∧ v jd = false then w v else 0) +
                   (if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) ∧ v jd = true then w v else 0)) := by
              intro v
              let Pv : Prop := ∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i
              change (if Pv then
                w v * (2 : ℚ) ^ ((Finset.univ.filter
                  (fun j : Fin d => v ⟨j.val, by omega⟩ = true)).card) else 0) =
                ((2 : ℚ) ^ cPref) *
                  ((if Pv ∧ v jd = false then w v else 0) +
                   (if Pv ∧ v jd = true then w v else 0))
              by_cases hv : Pv
              · rw [hcard_eq v hv]
                cases hvj : v jd <;> simp only [hv, true_and, Bool.false_eq_true,
                  Bool.true_eq_false, ↓reduceIte] <;> ring
              · simp [hv]
            simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
            rfl
          have hcd := hcond jd pref
          have htot : (∑ v : Fin (2 * n) → Bool,
              if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then w v else 0) =
              pSum pref false + pSum pref true := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            let Pv : Prop := ∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i
            change (if Pv then w v else 0) =
              (if Pv ∧ v jd = false then w v else 0) + (if Pv ∧ v jd = true then w v else 0)
            by_cases hv : Pv
            · cases hvj : v jd <;> simp only [hv, true_and, Bool.false_eq_true,
                Bool.true_eq_false, ↓reduceIte] <;> ring
            · simp [hv]
          have hcd' : pSum pref true ≤ ((1 : ℚ) / 3) * (pSum pref false + pSum pref true) := by
            rw [← htot]; exact hcd
          rw [hLHS, hRHS]
          have h2pos : (0 : ℚ) ≤ (2 : ℚ) ^ cPref := by positivity
          nlinarith
        rw [hpart, pow_succ']
        calc
          (∑ pref : Fin d → Bool, ∑ v : Fin (2 * n) → Bool,
              if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then
                w v * (2 : ℚ) ^ ((Finset.univ.filter
                  (fun j : Fin (d + 1) => v ⟨j.val, by omega⟩ = true)).card)
              else 0)
              ≤ ∑ pref : Fin d → Bool, ((4 : ℚ) / 3) * (∑ v : Fin (2 * n) → Bool,
                  if (∀ i : Fin d, v ⟨i.val, by omega⟩ = pref i) then
                    w v * (2 : ℚ) ^ ((Finset.univ.filter
                      (fun j : Fin d => v ⟨j.val, by omega⟩ = true)).card)
                  else 0) := Finset.sum_le_sum fun pref _ => hstep_pref pref
          _ = ((4 : ℚ) / 3) * ∑ v : Fin (2 * n) → Bool,
                w v * (2 : ℚ) ^ ((Finset.univ.filter
                  (fun j : Fin d => v ⟨j.val, by omega⟩ = true)).card) := by
                rw [← Finset.mul_sum, ← hpart]
          _ ≤ ((4 : ℚ) / 3) * ((4 : ℚ) / 3) ^ d :=
                mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hd)) (by norm_num)
  have h2n := hmgf (2 * n) le_rfl
  have hmarkov : (2 : ℚ) ^ n * (∑ v : Fin (2 * n) → Bool,
      if n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => v j = true)).card
      then w v else 0) ≤ ((4 : ℚ) / 3) ^ (2 * n) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) h2n
    split_ifs with hge
    · have hpow : (2 : ℚ) ^ n ≤
          (2 : ℚ) ^ ((Finset.univ.filter (fun j : Fin (2 * n) => v j = true)).card) :=
        pow_le_pow_right₀ (by norm_num) hge
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hpow (hw_nonneg v)
    · rw [mul_zero]; exact mul_nonneg (hw_nonneg v) (by positivity)
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have halg : ((4 : ℚ) / 3) ^ (2 * n) / (2 : ℚ) ^ n = ((8 : ℚ) / 9) ^ n := by
    rw [pow_mul, ← div_pow]
    congr 1; norm_num
  rw [← halg, le_div_iff₀ h2pos, mul_comm]
  exact hmarkov

/-- Concrete arithmetic bound: `(8 / 9) ^ 216 ≤ 1 / 2 ^ 36` (and `≤ 1 / 32`). -/
theorem eight_ninths_pow_216_le : ((8 : ℚ) / 9) ^ 216 ≤ (1 : ℚ) / (2 ^ 36 : ℚ) := by
  have h6 : ((8 : ℚ) / 9) ^ 6 ≤ (1 : ℚ) / 2 := by norm_num
  calc
    ((8 : ℚ) / 9) ^ 216 = (((8 : ℚ) / 9) ^ 6) ^ 36 := by rw [← pow_mul]
    _ ≤ ((1 : ℚ) / 2) ^ 36 := pow_le_pow_left₀ (by positivity) h6 36
    _ = (1 : ℚ) / (2 ^ 36 : ℚ) := by rw [one_div_pow]

/-- Checks whether an `encodeWordList`-encoded word contains at least `k` words. -/
def hasAtLeastWords : Nat → Word → Bool
  | 0, _ => true
  | k + 1, w => w.headD false && isPairWord w.tail && hasAtLeastWords k (sndWord w.tail)

/-- Drops the first `k` words from an `encodeWordList`-encoded word. -/
def dropWords : Nat → Word → Word
  | 0, w => w
  | k + 1, w => dropWords k (sndWord w.tail)

/-- Takes the first `k` words from an `encodeWordList`-encoded word (re-encoded via `encodeWordList`). -/
def takeWords : Nat → Word → Word
  | 0, _ => []
  | k + 1, w =>
      if w.headD false && isPairWord w.tail then
        true :: pairWord (fstWord w.tail) (takeWords k (sndWord w.tail))
      else []

/-- Exact behavior of `hasAtLeastWords` on `encodeWordList`. -/
theorem hasAtLeastWords_encode : ∀ (k : Nat) (ws : List Word),
    hasAtLeastWords k (encodeWordList ws) = decide (k ≤ ws.length)
  | 0, _ => by simp [hasAtLeastWords]
  | k + 1, [] => by simp [hasAtLeastWords, encodeWordList]
  | k + 1, w :: ws => by
      simp [hasAtLeastWords, encodeWordList, isPairWord_pairWord, sndWord_pairWord,
        hasAtLeastWords_encode k ws]

/-- Exact behavior of `dropWords` on `encodeWordList`. -/
theorem dropWords_encode : ∀ (k : Nat) (ws : List Word),
    dropWords k (encodeWordList ws) = encodeWordList (ws.drop k)
  | 0, _ => rfl
  | k + 1, [] => by
      simp only [encodeWordList, dropWords, List.tail_nil, List.drop_nil]
      have h0 : ∀ n, dropWords n [] = [] := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
            have hsnd : sndWord [] = [] := rfl
            simp [dropWords, hsnd, ih]
      exact h0 k
  | k + 1, w :: ws => by
      simp [encodeWordList, dropWords, sndWord_pairWord, dropWords_encode k ws]

/-- Exact behavior of `takeWords` on `encodeWordList`. -/
theorem takeWords_encode : ∀ (k : Nat) (ws : List Word),
    takeWords k (encodeWordList ws) = encodeWordList (ws.take k)
  | 0, _ => rfl
  | k + 1, [] => by simp [takeWords, encodeWordList]
  | k + 1, w :: ws => by
      simp [takeWords, encodeWordList, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        takeWords_encode k ws]

/-- `hasAtLeastWords k` is certified in `CorePolyTimeFn` for every constant `k`. -/
theorem core_hasAtLeastWords (k : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [hasAtLeastWords k (f u)]) := by
  induction k generalizing f with
  | zero => exact core_const [true]
  | succ k ih =>
      have hpair : CorePolyTimeFn (fun u => [isPairWord (f u).tail]) :=
        core_comp core_isPairWord (core_tailW_of hf)
      have h1 := core_andBool (core_headDefFalse hf) hpair
      have h2 := ih (core_snd_of (core_tailW_of hf))
      exact (core_andBool h1 h2).of_eq fun u => rfl

/-- `dropWords k` is certified in `CorePolyTimeFn` for every constant `k`. -/
theorem core_dropWords (k : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => dropWords k (f u)) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (core_snd_of (core_tailW_of hf))

/-- `takeWords k` is certified in `CorePolyTimeFn` for every constant `k`. -/
theorem core_takeWords (k : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => takeWords k (f u)) := by
  induction k generalizing f with
  | zero => exact core_const []
  | succ k ih =>
      have hpair : CorePolyTimeFn (fun u => [isPairWord (f u).tail]) :=
        core_comp core_isPairWord (core_tailW_of hf)
      have hcond := core_andBool (core_headDefFalse hf) hpair
      have hthen := core_consBit_of
        (core_pair (core_fst_of (core_tailW_of hf)) (ih (core_snd_of (core_tailW_of hf)))) true
      exact (core_iteBool hcond hthen (core_const [])).of_eq fun u => rfl

/-- Sequential repetition verifier message dispatcher for `t` macro-rounds starting at offset `j`. -/
def seqVMsgAux {k : Nat} (V : RoundVerifier k) : Nat → Nat → Word → Word → Word → Word
  | 0, _, _, _, _ => []
  | t + 1, j, x, rW, curB =>
      let q := V.coinLen.eval x.length
      if hasAtLeastWords k curB then
        seqVMsgAux V t (j + 1) x rW (dropWords k curB)
      else
        V.vMsg x (sliceChunk rW (j * q) q) curB

/-- `seqVMsgAux V t j` is certified in `CorePolyTimeFn` for every constant `t, j`. -/
theorem core_seqVMsgAux {k : Nat} (V : RoundVerifier k) : ∀ (t j : Nat),
    CorePolyTimeFn (fun u =>
      seqVMsgAux V t j (fstWord (fstWord u)) (sndWord (fstWord u)) (sndWord u))
  | 0, _ => core_const []
  | t + 1, j => by
      have hx := core_fst_of core_fst
      have hr := core_snd_of core_fst
      have hb := core_snd
      have hcond := core_hasAtLeastWords k hb
      have hrec : CorePolyTimeFn (fun u =>
          seqVMsgAux V t (j + 1) (fstWord (fstWord u)) (sndWord (fstWord u))
            (dropWords k (sndWord u))) :=
        (core_comp (core_seqVMsgAux V t (j + 1))
          (core_pair (core_pair hx hr) (core_dropWords k hb))).of_eq fun u => by
            simp [fstWord_pairWord, sndWord_pairWord]
      have hq := core_comp (core_polyExpr_unary V.coinLen) hx
      have hoff := core_comp (core_polyExpr_unary (.mul (.const j) V.coinLen)) hx
      have hslice : CorePolyTimeFn (fun u =>
          sliceChunk (sndWord (fstWord u)) (j * V.coinLen.eval (fstWord (fstWord u)).length)
            (V.coinLen.eval (fstWord (fstWord u)).length)) :=
        (core_sliceChunk hr hoff hq).of_eq fun u => by
          simp [PolyExpr.eval, unaryWord_length]
      have hbase : CorePolyTimeFn (fun u =>
          V.vMsg (fstWord (fstWord u))
            (sliceChunk (sndWord (fstWord u)) (j * V.coinLen.eval (fstWord (fstWord u)).length)
              (V.coinLen.eval (fstWord (fstWord u)).length))
            (sndWord u)) :=
        (core_comp V.vMsg_poly (core_pair (core_pair hx hslice) hb)).of_eq fun u => by
          simp [fstWord_pairWord, sndWord_pairWord]
      exact (core_iteBool hcond hrec hbase).of_eq fun u => rfl

/-- Counts in unary how many of `t` macro-rounds (starting at index `j`) accept. -/
def seqAccCountUnary {k : Nat} (V : RoundVerifier k) : Nat → Nat → Word → Word → Word → Word
  | 0, _, _, _, _ => []
  | t + 1, j, x, rW, curB =>
      let q := V.coinLen.eval x.length
      let ok := V.vAccept x (sliceChunk rW (j * q) q) (takeWords k curB)
      let rest := seqAccCountUnary V t (j + 1) x rW (dropWords k curB)
      if ok then true :: rest else rest

/-- `seqAccCountUnary V t j` is certified in `CorePolyTimeFn` for every constant `t, j`. -/
theorem core_seqAccCountUnary {k : Nat} (V : RoundVerifier k) : ∀ (t j : Nat),
    CorePolyTimeFn (fun u =>
      seqAccCountUnary V t j (fstWord (fstWord u)) (sndWord (fstWord u)) (sndWord u))
  | 0, _ => core_const []
  | t + 1, j => by
      have hx := core_fst_of core_fst
      have hr := core_snd_of core_fst
      have hb := core_snd
      have hq := core_comp (core_polyExpr_unary V.coinLen) hx
      have hoff := core_comp (core_polyExpr_unary (.mul (.const j) V.coinLen)) hx
      have hslice : CorePolyTimeFn (fun u =>
          sliceChunk (sndWord (fstWord u)) (j * V.coinLen.eval (fstWord (fstWord u)).length)
            (V.coinLen.eval (fstWord (fstWord u)).length)) :=
        (core_sliceChunk hr hoff hq).of_eq fun u => by
          simp [PolyExpr.eval, unaryWord_length]
      have hok : CorePolyTimeFn (fun u =>
          [V.vAccept (fstWord (fstWord u))
            (sliceChunk (sndWord (fstWord u)) (j * V.coinLen.eval (fstWord (fstWord u)).length)
              (V.coinLen.eval (fstWord (fstWord u)).length))
            (takeWords k (sndWord u))]) :=
        (core_comp V.vAccept_poly (core_pair (core_pair hx hslice) (core_takeWords k hb))).of_eq
          fun u => by simp [fstWord_pairWord, sndWord_pairWord]
      have hrest : CorePolyTimeFn (fun u =>
          seqAccCountUnary V t (j + 1) (fstWord (fstWord u)) (sndWord (fstWord u))
            (dropWords k (sndWord u))) :=
        (core_comp (core_seqAccCountUnary V t (j + 1))
          (core_pair (core_pair hx hr) (core_dropWords k hb))).of_eq fun u => by
            simp [fstWord_pairWord, sndWord_pairWord]
      exact (core_iteBool hok (core_consBit_of hrest true) hrest).of_eq fun u => rfl

/-- Exact `t`-fold sequential repetition of a `k`-round verifier `V` with threshold `t / 2`
acceptance (`(t * k)` rounds total), 100% certified in `CorePolyTimeFn`. -/
def seqRepeatVerifier {k : Nat} (V : RoundVerifier k) (t : Nat) : RoundVerifier (t * k) where
  coinLen := .mul (.const t) V.coinLen
  msgLen := V.msgLen
  vMsg := seqVMsgAux V t 0
  vMsg_poly := core_seqVMsgAux V t 0
  vAccept := fun x rW allBEnc =>
    decide (t / 2 ≤ (seqAccCountUnary V t 0 x rW allBEnc).length)
  vAccept_poly := by
    have hcnt := core_seqAccCountUnary V t 0
    have hle := PNP.OgiwaraWatanabePeqNPTheorem.core_unaryLeW (core_const (unaryWord (t / 2))) hcnt
    exact hle.of_eq fun u => by
      rw [PNP.OgiwaraWatanabePeqNPTheorem.unaryLeW_eq, unaryWord_length]

end PNP.Fortnow87EntropyCollisionBoundCore
