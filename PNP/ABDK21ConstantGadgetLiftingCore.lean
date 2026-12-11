/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PNP.ABDK21VersatileGadgetCore
import PNP.CommunicationComplexityClassesCore
import PNP.CriticalBlockSensitivityCore

/-!
# ABDK21 Classical Constant-Gadget Lifting (`Theorem 1` / `Theorem 13`)

This module formalizes Section 3.2 (`Theorem 1` / `Theorem 13`, together with the error-threshold
and conditioning fixes) of Anurag Anshu, Shalev Ben-David, and Srijita Kundu,
*"On Query-To-Communication Lifting for Adversary Bounds"*, 36th Computational Complexity
Conference (*CCC 2021*), LIPIcs Vol. 200, Art. 30, pp. 30:1–30:39,
`https://doi.org/10.4230/LIPIcs.CCC.2021.30` (preprint `https://arxiv.org/abs/2012.03415`):

1. **Relations, Partial Boolean Functions, & `CAdv` (`Section 1`):**
   - Defines `PartialBoolFn n`, relational encoding `partialToRel`, `CAdvFeasibleRel`, and
     `CAdvRel` / `CAdvPartial`, together with gadget-lifted relations `liftedRel R ver4` and
     the zero-communication trivial-separation lemma `hasRandRelCCCost_zero_implies_cadv_zero`.
2. **`[ABDK21-E1]` Error Thresholds & Majority Amplification (`Section 2`):**
   - Records why raw `ε = 1/3` fails a naive `(1 - 2/3) k` Hoeffding threshold
     (`(1 - 2/3) ≤ 1/2`), proves `65`-fold majority amplification (`1/3 → ≤ 1/32` via
     `CommunicationComplexityClassesCore.majorityProtocol`), and proves `Real.exp (-8) ≤ 1 / 16`
     via `Real.add_one_le_exp`.
3. **Correlation-Breaking `(D, U)` & `Theorem 1 / Theorem 13` (`Sections 3–4`):**
   - Constructs dependency-breaking `(D, U)` variables over `μ_z = unifProdFiber ver4 z`, defines
     the weight scheme `q'`, establishes the `(1/2)` conditioning and coordinate-dropping chain
     inequality (`abdk21_block_sum_ge`), compiles deterministic/randomized protocols into public-coin
     protocols via `ABDK21VersatileGadgetCore.{detToPrivCoin,repeatPubCoin}`, proves the single-run
     `Lemma 10` simulation bound, and applies `abdk21_lemma11_ver4_at_sixteenth` to prove
     **`Theorem 13`** (`abdk21_theorem13_ver4_rel`, `CAdvRel R ≤ 73728 * C`) and **`Theorem 1`**
     for both relations and partial/total Boolean functions.
-/

namespace PNP.ABDK21ConstantGadgetLiftingCore

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.IK10MomentMethodChernoffCore (ProbDist probEvent probEvent_nonneg probEvent_mono
  probEvent_le_one expect unifProbDist diracProbDist mapProbDist hitCount
  ik10_hoeffding_upper ik10_hoeffding_lower)
open PNP.KLNRSLDPtoSQEquivalenceCore (bindProbDist prodProbDist iidProbDist
  iid_hasAllSubsetProdBound)
open PNP.BassilySmithShuffleSeparationCore (prodSeqProbDist)
open PNP.Dinur23HellingerAndMissingElementCore (fstMarginal sndMarginal jointProbDist
  piProbDist PrivCoinProtocol PrivProtocolWithOut PubCoinProtocol mapProbDist_equiv_p
  mapProbDist_unif_equiv fstMarginal_jointProbDist probEvent_add_compl probEvent_mapProbDist
  prodSeqProbDist_p_eq prodSeqProbDist_const_eq_iid privCoinProtocol_rect le_sndMarginal
  le_fstMarginal)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.RandomizedQueryAndCommCore (FinDist RandCommProtocol HasRandCCCost HasRandRelCCCost)
open PNP.CommunicationComplexityClassesCore (runProtocolList runProtocolList_eval
  runProtocolList_ccCost_le majorityProtocol majorityProtocol_eval majorityProtocol_ccCost_le)
open PNP.ABDK21VersatileGadgetCore (ver4 ver4_fiber_card ver4_fiber_nonempty ver4Gadget flipA4
  rsrA4 rsrB4 lemma10A lemma10B map_flipA_unifFiber abdk21_lemma10_zero_comm_sampler unifFiber
  unifFiber_p unifProdFiber unifProdFiber_p privInfoXGivenY privInfoYGivenX privInfoCost2
  pubInfoCost2 pubComputesVer4 abdk21_lemma11_ver4_at_sixteenth
  condMI condMI_nonneg condMI_bits_le condMI_eq_fiberSum condMI_swap condMI_congr_iff
  condMI_mapProbDist condMI_chainRule condMI_eq_zero_of_prod condMI_prodProbDist_eq_zero
  condMI_jointProbDist_eq_zero condMI_add_cond condMI_drop_cond condMI_dpi_left
  detDecode detToPrivCoin detToPrivCoin_eval_eq detToPrivCoin_transcriptDist
  repeatPubCoin repeatPubCoin_evalOut_prob repeatPubCoin_pubInfoCost2_le)

/-! ## Section 1: Partial Functions, Search Relations, & `CAdv` -/

section RelationsAndCAdv

/-- A partial Boolean function on `n` input bits, specified by `Dom ⊆ Assignment n` and `val`. -/
structure PartialBoolFn (n : Nat) where
  -- Promise domain inside `{0, 1}^n`.
  Dom : Assignment n → Prop
  -- Output value on inputs (relevant on `Dom`).
  val : Assignment n → Bool

/-- Relational encoding of a partial Boolean function `f : PartialBoolFn n`: every symbol in
`Bool` is valid outside `f.Dom`, while inputs in `f.Dom` require `b = f.val x`. -/
def partialToRel {n : Nat} (f : PartialBoolFn n) (x : Assignment n) (b : Bool) : Prop :=
  f.Dom x → f.val x = b

/-- Two inputs `z, w` have disjoint feasible output sets under relation `R`. -/
def DisjointOut {n : Nat} {O : Type} (R : Assignment n → O → Prop)
    (z w : Assignment n) : Prop :=
  ∀ σ : O, ¬ (R z σ ∧ R w σ)

/-- Both `z` and `w` are feasible (`R z` and `R w` nonempty) and disjoint (`DisjointOut R z w`). -/
def DisjointSatPair {n : Nat} {O : Type} (R : Assignment n → O → Prop)
    (z w : Assignment n) : Prop :=
  (∃ σ, R z σ) ∧ (∃ σ, R w σ) ∧ DisjointOut R z w

/-- `partialToRel f` matches domain membership & inequality on `DisjointSatPair`. -/
theorem disjointSatPair_partialToRel_iff {n : Nat} (f : PartialBoolFn n)
    (z w : Assignment n) :
    DisjointSatPair (partialToRel f) z w ↔ f.Dom z ∧ f.Dom w ∧ f.val z ≠ f.val w := by
  constructor
  · rintro ⟨_, _, hdisj⟩
    have hDz : f.Dom z := by
      by_contra hnz
      by_cases hDw : f.Dom w
      · exact hdisj (f.val w) ⟨fun h => absurd h hnz, fun _ => rfl⟩
      · exact hdisj false ⟨fun h => absurd h hnz, fun h => absurd h hDw⟩
    have hDw : f.Dom w := by
      by_contra hnw
      exact hdisj (f.val z) ⟨fun _ => rfl, fun h => absurd h hnw⟩
    have hne : f.val z ≠ f.val w := fun heq =>
      hdisj (f.val z) ⟨fun _ => rfl, fun _ => heq.symm⟩
    exact ⟨hDz, hDw, hne⟩
  · rintro ⟨hDz, hDw, hne⟩
    refine ⟨⟨f.val z, fun _ => rfl⟩, ⟨f.val w, fun _ => rfl⟩, fun b ⟨hz, hw⟩ => ?_⟩
    exact hne ((hz hDz).trans (hw hDw).symm)

/-- A nonnegative weight scheme `q : Assignment n → Fin n → ℝ` is feasible for `CAdvRel R` if
for every satisfiable disjoint pair `(z, w)`, `∑_{i : z i ≠ w i} min (q z i) (q w i) ≥ 1`. -/
def CAdvFeasibleRel {n : Nat} {O : Type} (R : Assignment n → O → Prop)
    (q : Assignment n → Fin n → ℝ) : Prop :=
  (∀ z i, 0 ≤ q z i) ∧
  (∀ z w, DisjointSatPair R z w →
    1 ≤ ∑ i : Fin n, if z i ≠ w i then min (q z i) (q w i) else 0)

/-- The classical adversary bound `CAdv(R)` for relation `R : Assignment n → O → Prop`. -/
noncomputable def CAdvRel {n : Nat} {O : Type} (R : Assignment n → O → Prop) : ℝ :=
  sInf { M : ℝ | ∃ q : Assignment n → Fin n → ℝ,
    CAdvFeasibleRel R q ∧ ∀ z : Assignment n, ∑ i : Fin n, q z i ≤ M }

/-- Classical adversary bound `CAdv(f)` of a partial Boolean function `f : PartialBoolFn n`. -/
noncomputable def CAdvPartial {n : Nat} (f : PartialBoolFn n) : ℝ :=
  CAdvRel (partialToRel f)

/-- Every `CAdvFeasibleRel R q` weight scheme bounded by `M` certifies `CAdvRel R ≤ M`. -/
theorem cadvRel_le_of_scheme {n : Nat} {O : Type} (R : Assignment n → O → Prop)
    (q : Assignment n → Fin n → ℝ) (hq : CAdvFeasibleRel R q)
    {M : ℝ} (hM : ∀ z : Assignment n, ∑ i : Fin n, q z i ≤ M) :
    CAdvRel R ≤ M := by
  have hbdd : BddBelow { M' : ℝ | ∃ q' : Assignment n → Fin n → ℝ,
      CAdvFeasibleRel R q' ∧ ∀ z : Assignment n, ∑ i : Fin n, q' z i ≤ M' } := by
    refine ⟨0, ?_⟩
    rintro M' ⟨q', hq', hM'⟩
    exact le_trans (Finset.sum_nonneg fun i _ => hq'.1 (fun _ => false) i) (hM' _)
  exact csInf_le hbdd ⟨q, hq, hM⟩

/-- Nonnegativity of `CAdvRel R`. -/
theorem cadvRel_nonneg {n : Nat} {O : Type} (R : Assignment n → O → Prop) :
    0 ≤ CAdvRel R := by
  unfold CAdvRel
  by_cases hne : ({ M' : ℝ | ∃ q' : Assignment n → Fin n → ℝ,
      CAdvFeasibleRel R q' ∧ ∀ z : Assignment n, ∑ i : Fin n, q' z i ≤ M' }).Nonempty
  · refine le_csInf hne ?_
    rintro M' ⟨q', hq', hM'⟩
    exact le_trans (Finset.sum_nonneg fun i _ => hq'.1 (fun _ => false) i) (hM' _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sInf_empty]

/-- Gadget composition of relation `R : Assignment n → O → Prop` with two-party gadget
`G : X → Y → Bool`: `(R ∘ G)(x, y, σ) ↔ R (fun i => G (x i) (y i)) σ`. -/
def liftedRel {n : Nat} {X Y O : Type} (R : Assignment n → O → Prop) (G : X → Y → Bool) :
    (Fin n → X) → (Fin n → Y) → O → Prop :=
  fun x y σ => R (fun i => G (x i) (y i)) σ

/-- Gadget composition of a partial Boolean function `f : PartialBoolFn n` with `G`. -/
def liftedPartial {n : Nat} {X Y : Type} (f : PartialBoolFn n) (G : X → Y → Bool) :
    (Fin n → X) → (Fin n → Y) → Bool → Prop :=
  liftedRel (partialToRel f) G

/-- Convert a worst-case `ε`-error randomized protocol for partial Boolean function `f ∘ G` into
`HasRandRelCCCost (liftedPartial f G) ε c`. -/
theorem hasRandCCCost_to_partialRel {n : Nat} {X Y : Type} {G : X → Y → Bool}
    (f : PartialBoolFn n) {ε : ℝ} (hε : 0 ≤ ε) {c : Nat}
    (h : ∃ P : RandCommProtocol (Fin n → X) (Fin n → Y) Bool,
      P.cost ≤ c ∧ ∀ x y, f.Dom (fun i => G (x i) (y i)) →
        P.fnErrProb (fun x y => f.val (fun i => G (x i) (y i))) x y ≤ ε) :
    HasRandRelCCCost (liftedPartial f G) ε c := by
  classical
  obtain ⟨P, hc, herr⟩ := h
  refine ⟨P, hc, fun x y => ?_⟩
  by_cases hdom : f.Dom (fun i => G (x i) (y i))
  · have he := herr x y hdom
    have heq : P.relErrProb (liftedPartial f G) x y =
        P.fnErrProb (fun x y => f.val (fun i => G (x i) (y i))) x y := by
      unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb
        PNP.RandomizedQueryAndCommCore.RandCommProtocol.fnErrProb
        PNP.RandomizedQueryAndCommCore.FinDist.expect
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp [liftedPartial, liftedRel, partialToRel, hdom, eq_comm]
    simpa [heq] using he
  · have hz : P.relErrProb (liftedPartial f G) x y = 0 := by
      unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb
        PNP.RandomizedQueryAndCommCore.FinDist.expect
      have h0 : P.entries.map (fun e => e.1 * if liftedPartial f G x y (e.2.eval x y) then 0 else 1) =
          P.entries.map (fun _ => (0 : ℝ)) :=
        List.map_congr_left fun e _ => by
          have ht : liftedPartial f G x y (e.2.eval x y) := fun hd => absurd hd hdom
          simp [ht]
      rw [h0]
      induction P.entries with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, add_zero]
    linarith

/-- Any `HasRandRelCCCost (liftedRel R ver4) (1/3) 0` protocol implies `R` allows no satisfiable
disjoint pairs, hence `CAdvRel R = 0`. -/
theorem hasRandRelCCCost_zero_implies_cadv_zero {n : Nat} {O : Type}
    (R : Assignment n → O → Prop)
    (h0 : HasRandRelCCCost (liftedRel R ver4) (1 / 3) 0) :
    CAdvRel R = 0 := by
  classical
  obtain ⟨P, hcost0, herr⟩ := h0
  have hleaf : ∀ e ∈ P.entries, ∀ x y, e.2.eval x y = e.2.eval (fun _ => 0) (fun _ => 0) := by
    intro e he x y
    have hce : e.2.ccCost = 0 := Nat.eq_zero_of_le_zero (le_trans (P.ccCost_le_cost e he) hcost0)
    cases htr : e.2 with
    | leaf out => rfl
    | alice f l r =>
        rw [htr] at hce
        simp [DetCommProtocol.ccCost] at hce
    | bob g l r =>
        rw [htr] at hce
        simp [DetCommProtocol.ccCost] at hce
  have hno : ∀ z w : Assignment n, ¬ DisjointSatPair R z w := by
    intro z w ⟨_, _, hdisj⟩
    let mkPair : Assignment n → (Fin n → Fin 4) × (Fin n → Fin 4) := fun u =>
      (fun i => (Classical.choose (ver4_fiber_nonempty (u i))).1,
       fun i => (Classical.choose (ver4_fiber_nonempty (u i))).2)
    have hmk : ∀ u i, ver4 ((mkPair u).1 i) ((mkPair u).2 i) = u i := fun u i =>
      (Finset.mem_filter.mp (Classical.choose_spec (ver4_fiber_nonempty (u i)))).2
    let p_z := mkPair z
    let p_w := mkPair w
    have hz_err := herr p_z.1 p_z.2
    have hw_err := herr p_w.1 p_w.2
    have hsum_le : (1 : ℝ) ≤ P.relErrProb (liftedRel R ver4) p_z.1 p_z.2 +
        P.relErrProb (liftedRel R ver4) p_w.1 p_w.2 := by
      unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb
        PNP.RandomizedQueryAndCommCore.FinDist.expect
      have hcomb : ∀ (L : List (ℝ × DetCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) O)),
          (∀ e ∈ L, 0 ≤ e.1) →
          (∀ e ∈ L, ∀ x y, e.2.eval x y = e.2.eval (fun _ => 0) (fun _ => 0)) →
          (L.map Prod.fst).sum ≤
            (L.map fun e => e.1 * if liftedRel R ver4 p_z.1 p_z.2 (e.2.eval p_z.1 p_z.2) then 0 else 1).sum +
            (L.map fun e => e.1 * if liftedRel R ver4 p_w.1 p_w.2 (e.2.eval p_w.1 p_w.2) then 0 else 1).sum := by
        intro L hnn hlf
        induction L with
        | nil => simp
        | cons e rest ih =>
            have he_nn := hnn e List.mem_cons_self
            have hrest_nn : ∀ e' ∈ rest, 0 ≤ e'.1 := fun e' he' => hnn e' (List.mem_cons_of_mem e he')
            have hrest_lf : ∀ e' ∈ rest, ∀ x y, e'.2.eval x y = e'.2.eval (fun _ => 0) (fun _ => 0) :=
              fun e' he' => hlf e' (List.mem_cons_of_mem e he')
            have ih' := ih hrest_nn hrest_lf
            have hval : e.2.eval p_z.1 p_z.2 = e.2.eval p_w.1 p_w.2 := by
              rw [hlf e List.mem_cons_self p_z.1 p_z.2, hlf e List.mem_cons_self p_w.1 p_w.2]
            have hge1 : e.1 ≤
                e.1 * (if liftedRel R ver4 p_z.1 p_z.2 (e.2.eval p_z.1 p_z.2) then 0 else 1) +
                e.1 * (if liftedRel R ver4 p_w.1 p_w.2 (e.2.eval p_w.1 p_w.2) then 0 else 1) := by
              let σ := e.2.eval p_z.1 p_z.2
              have hrz : liftedRel R ver4 p_z.1 p_z.2 σ ↔ R z σ := by
                simp [liftedRel, show (fun i => ver4 (p_z.1 i) (p_z.2 i)) = z from funext (hmk z)]
              have hrw : liftedRel R ver4 p_w.1 p_w.2 (e.2.eval p_w.1 p_w.2) ↔ R w σ := by
                change R (fun i => ver4 (p_w.1 i) (p_w.2 i)) (e.2.eval p_w.1 p_w.2) ↔ R w σ
                rw [← hval]
                simp [show (fun i => ver4 (p_w.1 i) (p_w.2 i)) = w from funext (hmk w), σ]
              by_cases h1 : liftedRel R ver4 p_z.1 p_z.2 σ
              · have h2 : ¬ liftedRel R ver4 p_w.1 p_w.2 (e.2.eval p_w.1 p_w.2) := fun hw =>
                  hdisj σ ⟨hrz.mp h1, hrw.mp hw⟩
                simp [σ, h1, h2]
              · simp only [σ, h1, ↓reduceIte, mul_one]
                split_ifs <;> linarith
            simp only [List.map_cons, List.sum_cons]
            linarith
      have hres := hcomb P.entries P.nonneg hleaf
      rw [P.sum_one] at hres
      exact hres
    linarith
  have hfeas : CAdvFeasibleRel R (fun _ _ => 0) :=
    ⟨fun _ _ => le_rfl, fun z w hw => absurd hw (hno z w)⟩
  have hle0 := cadvRel_le_of_scheme R (fun _ _ => 0) hfeas (M := 0) (fun _ => by simp)
  exact le_antisymm hle0 (cadvRel_nonneg R)

end RelationsAndCAdv

/-! ## Section 2: `[ABDK21-E1]` Error Thresholds & Majority Amplification -/

section ErrorAmplification

/-- **`[ABDK21-E1]` Negative Witness (`abdk21_e1_raw_third_fails_naive_threshold`):**
a raw error bound of `1 / 3` (`ε = 2 / 3` in the paper's `1 - ε / 2` parameterization) gives
threshold ratio `1 - 2 / 3 = 1 / 3 ≤ 1 / 2`, failing the Hoeffding separation between `1 / 2`
and `1 - ε`. Fix: either amplify Boolean error to `≤ 1 / 32` BEFORE `Theorem 13`, OR use the
exact midpoint threshold `γ = 7 / 12` (`k = 576`) directly on arbitrary relations at error `1 / 3`. -/
theorem abdk21_e1_raw_third_fails_naive_threshold : ¬ ((1 : ℝ) / 2 < 1 - 2 / 3) := by
  norm_num

/-- Sharp elementary bound `exp (-8) ≤ 1 / 16` via `Real.add_one_le_exp` (`2 ≤ e`, `2^8 = 256 ≥ 16`). -/
theorem real_exp_neg_eight_le_one_sixteenth : Real.exp (-8 : ℝ) ≤ 1 / 16 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp8 : (16 : ℝ) ≤ Real.exp 8 := by
    have hpow : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) hexp1 8
    have he8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [show (8 : ℝ) = (8 : Nat) * 1 by norm_num, Real.exp_nat_mul]
    rw [he8]
    linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ 8 by norm_num]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) hexp8

-- Exponential moment identity for independent `FinDist` trials (`CommunicationComplexityClassesCore` helper).
private theorem finDist_iidList_exp_moment {α : Type} (D : FinDist α) (fail : α → Bool) (r : ℝ) :
    ∀ m : Nat,
      (FinDist.iidList m D).expect (fun ls => r ^ (ls.filter fail).length) =
        (1 - D.prob fail + D.prob fail * r) ^ m
  | 0 => by simp [FinDist.iidList]
  | m + 1 => by
      dsimp only [FinDist.iidList]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hstep : ∀ a : α,
          (FinDist.iidList m D).expect (fun ls => r ^ ((a :: ls).filter fail).length) =
            (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m := fun a => by
        cases hfa : fail a with
        | false =>
            simp only [List.filter_cons, hfa, Bool.false_eq_true, ↓reduceIte, one_mul]
            exact finDist_iidList_exp_moment D fail r m
        | true =>
            simp only [List.filter_cons, hfa, ↓reduceIte, List.length_cons, pow_succ']
            rw [FinDist.expect_const_mul, finDist_iidList_exp_moment D fail r m]
      have hrew : (D.expect fun a =>
          (FinDist.iidList m D).expect fun b => r ^ ((a :: b).filter fail).length) =
          D.expect fun a => (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m :=
        D.expect_congr fun e _ => hstep e.2
      dsimp only
      rw [hrew]
      have hpull : D.expect (fun a => (if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m) =
          D.expect (fun a => if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m := by
        rw [mul_comm (D.expect _), ← D.expect_const_mul]
        exact D.expect_congr fun _ _ => mul_comm _ _
      rw [hpull, pow_succ']
      congr 1
      have hlin : D.expect (fun a => if fail a then r else 1) =
          D.expect (fun a => 1 + (r - 1) * (if fail a then 1 else 0)) :=
        D.expect_congr fun e _ => by cases fail e.2 <;> (simp; try ring)
      rw [hlin]
      have hadd : ∀ (g₁ g₂ : α → ℝ), D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction D.entries with
        | nil => simp
        | cons e rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      rw [hadd, D.expect_const, D.expect_const_mul]
      dsimp only [FinDist.prob]
      ring

-- Independent majority Chernoff bound on `FinDist`: `(2 * k + 1)` trials give error `≤ (4 * ε * (1 - ε))^k`.
private theorem finDist_chernoff_majority {α : Type} (D : FinDist α) (fail : α → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hprob : D.prob fail ≤ ε) (k : Nat) :
    (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
      (4 * ε * (1 - ε)) ^ k := by
  have hp0 : 0 ≤ D.prob fail := (D.prob_bounds fail).1
  by_cases hε_zero : ε = 0
  · subst hε_zero
    have hp_zero : D.prob fail = 0 := le_antisymm hprob hp0
    have hmom := finDist_iidList_exp_moment D fail 2 (2 * k + 1)
    rw [hp_zero] at hmom
    simp only [sub_zero, zero_mul, add_zero, one_pow] at hmom
    have hle : (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (FinDist.iidList (2 * k + 1) D).expect (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) := by
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (e.2.filter fail).length :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h2
        linarith
      · simp only [hc, ↓reduceIte]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (e.2.filter fail).length := one_le_pow₀ (by norm_num)
        linarith
    have hsub : (FinDist.iidList (2 * k + 1) D).expect
          (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) =
        (FinDist.iidList (2 * k + 1) D).expect (fun ls => (2 : ℝ) ^ (ls.filter fail).length) - 1 := by
      have hadd : ∀ (g₁ g₂ : List α → ℝ),
          (FinDist.iidList (2 * k + 1) D).expect (fun ls => g₁ ls + g₂ ls) =
          (FinDist.iidList (2 * k + 1) D).expect g₁ +
            (FinDist.iidList (2 * k + 1) D).expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction (FinDist.iidList (2 * k + 1) D).entries with
        | nil => simp
        | cons e rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      have hrew := hadd (fun ls => (2 : ℝ) ^ (ls.filter fail).length) (fun _ => (-1 : ℝ))
      rw [FinDist.expect_const] at hrew
      simpa [sub_eq_add_neg] using hrew
    rw [hsub, hmom, sub_self] at hle
    exact le_trans hle (by positivity)
  · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
    have h1mε : 0 < 1 - ε := by linarith
    let r : ℝ := (1 - ε) / ε
    have hr_ge1 : 1 ≤ r := by dsimp only [r]; rw [one_le_div hεpos]; linarith
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
    have h1 : (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (r ^ (k + 1))⁻¹ *
          (FinDist.iidList (2 * k + 1) D).expect (fun ls => r ^ (ls.filter fail).length) := by
      rw [← FinDist.expect_const_mul]
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        rw [inv_mul_eq_div, one_le_div (pow_pos hr_pos _)]
        exact pow_le_pow_right₀ hr_ge1 hc
      · simp only [hc, ↓reduceIte]
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hr_pos.le _)) (pow_nonneg hr_pos.le _)
    rw [finDist_iidList_exp_moment] at h1
    have hbase_le : 1 - D.prob fail + D.prob fail * r ≤ 1 - ε + ε * r := by
      have hdiff : (1 - ε + ε * r) - (1 - D.prob fail + D.prob fail * r) =
          (ε - D.prob fail) * (r - 1) := by ring
      have hnn : 0 ≤ (ε - D.prob fail) * (r - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hbase_nn : 0 ≤ 1 - D.prob fail + D.prob fail * r := by
      have hp1 : D.prob fail ≤ 1 := (D.prob_bounds fail).2
      nlinarith
    have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le (2 * k + 1)
    have hcalc : (r ^ (k + 1))⁻¹ * (1 - ε + ε * r) ^ (2 * k + 1) ≤ (4 * ε * (1 - ε)) ^ k := by
      have hmgf : 1 - ε + ε * r = 2 * (1 - ε) := by
        dsimp only [r]; field_simp [ne_of_gt hεpos]; ring
      rw [hmgf, ← inv_pow]
      have hinv : r⁻¹ = ε / (1 - ε) := by dsimp only [r]; rw [inv_div]
      rw [hinv, pow_succ, pow_succ, pow_mul, mul_pow]
      have hsq : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hsq]
      have hstep : (ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k = (4 * ε * (1 - ε)) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [ne_of_gt h1mε]
      have hhead : (ε / (1 - ε)) * (2 * (1 - ε)) = 2 * ε := by field_simp [ne_of_gt h1mε]
      have hprod : ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) *
          ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε))) = (2 * ε) * (4 * ε * (1 - ε)) ^ k := by
        calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
            = ((ε / (1 - ε)) * (2 * (1 - ε))) *
                ((ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k) := by ring
          _ = (2 * ε) * (4 * ε * (1 - ε)) ^ k := by rw [hhead, hstep]
      have hpow_nn : 0 ≤ (4 * ε * (1 - ε)) ^ k := by positivity
      have h2ε : 2 * ε ≤ 1 := by linarith
      calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
          = (2 * ε) * (4 * ε * (1 - ε)) ^ k := hprod
        _ ≤ 1 * (4 * ε * (1 - ε)) ^ k := mul_le_mul_of_nonneg_right h2ε hpow_nn
        _ = (4 * ε * (1 - ε)) ^ k := one_mul _
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hpow_le
      (inv_nonneg.mpr (pow_nonneg hr_pos.le _))) hcalc)

-- Pointwise implication increases `List.filter` length.
private theorem list_filter_length_le_of_imp {α : Type} (p q : α → Bool)
    (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => by simp
  | a :: l => by
      have ih := list_filter_length_le_of_imp p q h l
      cases hp : p a <;> cases hq : q a
      · simp [hp, hq, ih]
      · simp [hp, hq]; omega
      · exact absurd (h a hp) (by simp [hq])
      · simp [hp, hq, ih]

-- Complement split identity for `List.filter` lengths.
private theorem list_filter_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun a => !p a).length = l.length
  | [] => rfl
  | a :: l => by
      have ih := list_filter_add_not p l
      cases hp : p a <;> simp [hp] <;> omega

-- Length of `(ls.map g).filter id` equals `(ls.filter g).length`.
private theorem list_filter_id_map {α : Type} (g : α → Bool) :
    ∀ l : List α, ((l.map g).filter id).length = (l.filter g).length
  | [] => rfl
  | a :: l => by
      have ih := list_filter_id_map g l
      cases hg : g a <;> simp [hg, ih]

/-- **`[ABDK21-E1]` Boolean Majority Amplification (`randComm_majority_amplify_partial`):**
repeating any `1 / 3`-error protocol for `liftedPartial f ver4` independently `65` times using
`CommunicationComplexityClassesCore.runProtocolList` (`thresh = 33`) amplifies the error to at
most `(8 / 9) ^ 32 ≤ 1 / 32` in communication cost `65 * C`, enabling `Theorem 13` at `ε = 1 / 16`. -/
theorem randComm_majority_amplify_partial {n C : Nat} (f : PartialBoolFn n)
    (h : HasRandRelCCCost (liftedPartial f ver4) (1 / 3) C) :
    HasRandRelCCCost (liftedPartial f ver4) (1 / 32) (65 * C) := by
  classical
  obtain ⟨P, hcost, herr⟩ := h
  let majList : List (DetCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) Bool) →
      DetCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) Bool :=
    fun ls => runProtocolList ls fun bs => decide (33 ≤ (bs.filter id).length)
  let Pamp : RandCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) Bool :=
    (FinDist.iidList 65 P).map majList
  have hlen_iid : ∀ (m : Nat) (e : ℝ × List (DetCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) Bool)),
      e ∈ (FinDist.iidList m P).entries → e.2.length = m := by
    intro m
    induction m with
    | zero =>
        intro e he1
        simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he1
        rw [he1]; rfl
    | succ m ihm =>
        intro e he1
        dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he1
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he1
        obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp he₁
        obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm1
        simp only [List.length_cons, ihm e₂ he₂]
  refine ⟨Pamp, ?_, ?_⟩
  · refine PNP.RandomizedQueryAndCommCore.RandCommProtocol.cost_le_of_all Pamp (65 * C) fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hlen : e₀.2.length = 65 := hlen_iid 65 e₀ he₀
    have hmem : ∀ p ∈ e₀.2, p.ccCost ≤ C := by
      have haux : ∀ (m : Nat) (e : ℝ × List _), e ∈ (FinDist.iidList m P).entries →
          ∀ p ∈ e.2, ∃ w, (w, p) ∈ P.entries := by
        intro m
        induction m with
        | zero =>
            intro e he1 p hp
            simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he1
            rw [he1] at hp; cases hp
        | succ m ihm =>
            intro e he1 p hp
            dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he1
            obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he1
            obtain ⟨e_head, he_head, hm1⟩ := List.mem_flatMap.mp he₁
            obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm1
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact ⟨e_head.1, he_head⟩
            · exact ihm e₂ he₂ p hrest
      intro p hp
      obtain ⟨w, hw⟩ := haux 65 e₀ he₀ p hp
      exact le_trans (P.ccCost_le_cost (w, p) hw) hcost
    simpa [majList, hlen] using runProtocolList_ccCost_le C e₀.2
      (fun bs => decide (33 ≤ (bs.filter id).length)) hmem
  · intro x y
    by_cases hdom : f.Dom (fun i => ver4 (x i) (y i))
    · let target : Bool := f.val (fun i => ver4 (x i) (y i))
      let fail : DetCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) Bool → Bool :=
        fun π => decide (π.eval x y ≠ target)
      have hprob_fail : P.prob fail ≤ 1 / 3 := by
        have hp_eq : P.prob fail = P.relErrProb (liftedPartial f ver4) x y := by
          unfold PNP.RandomizedQueryAndCommCore.FinDist.prob
            PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb
            PNP.RandomizedQueryAndCommCore.FinDist.expect
          congr 1
          refine List.map_congr_left fun e _ => ?_
          have hrel : liftedPartial f ver4 x y (e.2.eval x y) ↔ e.2.eval x y = target := by
            simp [liftedPartial, liftedRel, partialToRel, hdom, target, eq_comm]
          by_cases hok : e.2.eval x y = target
          · have hl : liftedPartial f ver4 x y target := by rw [← hok]; exact hrel.mpr hok
            simp [fail, hok, hl]
          · have hl : ¬ liftedPartial f ver4 x y (e.2.eval x y) := fun h => hok (hrel.mp h)
            simp [fail, hok, hl]
        rw [hp_eq]; exact herr x y
      have hch := finDist_chernoff_majority P fail (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 : ℝ) / 3 < 1 / 2) hprob_fail 32
      have hnum : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 32 ≤ 1 / 32 := by norm_num
      refine le_trans ?_ (le_trans hch hnum)
      unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb Pamp
      rw [FinDist.expect_map]
      refine FinDist.expect_le_expect _ fun ⟨w, ls⟩ hmem => ?_
      have hlen : ls.length = 65 := hlen_iid 65 (w, ls) hmem
      have hm_eval : (majList ls).eval x y =
          decide (33 ≤ ((ls.map fun p => p.eval x y).filter id).length) :=
        runProtocolList_eval ls (fun bs => decide (33 ≤ (bs.filter id).length)) x y
      by_cases hc : 33 ≤ (ls.filter fail).length
      · simp only [hc, ↓reduceIte]
        split_ifs <;> norm_num
      · have hok : liftedPartial f ver4 x y ((majList ls).eval x y) := by
          intro hd
          by_contra hne_eq
          have hne : (majList ls).eval x y ≠ target := Ne.symm hne_eq
          rw [list_filter_id_map] at hm_eval
          have hsplit := list_filter_add_not fail ls
          cases ht : target
          · have hev : (majList ls).eval x y = true := by
              cases hv : (majList ls).eval x y <;> simp [hv, ht] at hne ⊢
            rw [hm_eval] at hev
            have h33 : 33 ≤ (ls.filter fun p => p.eval x y).length := decide_eq_true_eq.mp hev
            have hsub := list_filter_length_le_of_imp (fun p => p.eval x y) fail
              (fun p hp => by simp [fail, hp, ht]) ls
            omega
          · have hev : (majList ls).eval x y = false := by
              cases hv : (majList ls).eval x y <;> simp [hv, ht] at hne ⊢
            rw [hm_eval] at hev
            have hlt : (ls.filter fun p => p.eval x y).length < 33 := by
              have hnot := decide_eq_false_iff_not.mp hev; omega
            have hsub := list_filter_length_le_of_imp (fun p => !fail p) (fun p => p.eval x y)
              (fun p hnf => by simp [fail, ht] at hnf; exact hnf) ls
            omega
        simp [hc, hok]
    · unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb
        PNP.RandomizedQueryAndCommCore.FinDist.expect
      have hz : (Pamp.entries.map fun e =>
          e.1 * if liftedPartial f ver4 x y (e.2.eval x y) then 0 else 1).sum = 0 := by
        have h0 : Pamp.entries.map (fun e =>
            e.1 * if liftedPartial f ver4 x y (e.2.eval x y) then 0 else 1) =
            Pamp.entries.map (fun _ => (0 : ℝ)) :=
          List.map_congr_left fun e _ => by
            have ht : liftedPartial f ver4 x y (e.2.eval x y) := fun hd => absurd hd hdom
            simp [ht]
        rw [h0]
        induction Pamp.entries with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, add_zero]
      rw [hz]; norm_num

end ErrorAmplification

/-! ## Section 3: Correlation-Breaking `(D, U)`, Weight Scheme `q'`, & Block Chain Lower Bound -/

section CorrelationBreakingAndBlockSum

/-- Private-coin partner sampler for `ver4`: given target gadget value `z : Bool`, shared
input `u : Fin 4`, and private coin `c : Bool`, outputs `((z?2:0) + (4 - u) + (c?1:0)) mod 4`. -/
def cond4 (z : Bool) (u : Fin 4) (c : Bool) : Fin 4 :=
  ⟨((if z then 2 else 0) + (4 - u.val) + if c then 1 else 0) % 4, Nat.mod_lt _ (by decide)⟩

/-- `ver4 (cond4 z u c) u = z` for all `z, u, c`. -/
theorem ver4_cond4_left (z : Bool) (u : Fin 4) (c : Bool) : ver4 (cond4 z u c) u = z := by
  cases z <;> cases c <;> fin_cases u <;> decide

/-- `ver4 u (cond4 z u c) = z` for all `z, u, c`. -/
theorem ver4_cond4_right (z : Bool) (u : Fin 4) (c : Bool) : ver4 u (cond4 z u c) = z := by
  cases z <;> cases c <;> fin_cases u <;> decide

/-- Pushforward of uniform `(u, c) : Fin 4 × Bool` under `(cond4 z u c, u)` is the uniform
distribution on the `z`-fiber `ver4⁻¹(z)`. -/
theorem unif_cond4_pair_left (z : Bool) :
    mapProbDist (fun uc : Fin 4 × Bool => (cond4 z uc.1 uc.2, uc.1))
      (prodProbDist (unifProbDist (Fin 4)) (unifProbDist Bool)) =
      unifFiber ver4 z (ver4_fiber_nonempty z) := by
  classical
  have hall : ∀ (z₀ : Bool) (u : Fin 4) (c : Bool) (x y : Fin 4),
      ((cond4 z₀ u c, u) = (x, y)) ↔
        (ver4 x y = z₀ ∧ (u, c) = (y, decide ((x.val + y.val) % 2 = 1))) := by decide
  ext ⟨x, y⟩
  rw [unifFiber_p, ver4_fiber_card]
  unfold mapProbDist prodProbDist unifProbDist
  dsimp only
  simp only [Fintype.card_fin, Fintype.card_bool, Nat.cast_ofNat]
  by_cases hxy : ver4 x y = z
  · simp only [hxy, ↓reduceIte]
    let c0 : Bool := decide ((x.val + y.val) % 2 = 1)
    have hrew : ∑ uc : Fin 4 × Bool,
        (if (cond4 z uc.1 uc.2, uc.1) = (x, y) then (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ else 0) =
        ∑ uc : Fin 4 × Bool, (if uc = (y, c0) then (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ else 0) :=
      Finset.sum_congr rfl fun uc _ => by simp [hall z uc.1 uc.2 x y, hxy, c0]
    rw [hrew, Finset.sum_eq_single (y, c0)]
    · simp only [↓reduceIte]; norm_num
    · intro uc _ hne; simp only [hne, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun uc _ => ?_
    have hne : (cond4 z uc.1 uc.2, uc.1) ≠ (x, y) := fun h =>
      hxy ((hall z uc.1 uc.2 x y).mp h).1
    simp [hne]

/-- Pushforward of uniform `(u, c) : Fin 4 × Bool` under `(u, cond4 z u c)` is the uniform
distribution on the `z`-fiber `ver4⁻¹(z)`. -/
theorem unif_cond4_pair_right (z : Bool) :
    mapProbDist (fun uc : Fin 4 × Bool => (uc.1, cond4 z uc.1 uc.2))
      (prodProbDist (unifProbDist (Fin 4)) (unifProbDist Bool)) =
      unifFiber ver4 z (ver4_fiber_nonempty z) := by
  classical
  have hall : ∀ (z₀ : Bool) (u : Fin 4) (c : Bool) (x y : Fin 4),
      ((u, cond4 z₀ u c) = (x, y)) ↔
        (ver4 x y = z₀ ∧ (u, c) = (x, decide ((x.val + y.val) % 2 = 1))) := by decide
  ext ⟨x, y⟩
  rw [unifFiber_p, ver4_fiber_card]
  unfold mapProbDist prodProbDist unifProbDist
  dsimp only
  simp only [Fintype.card_fin, Fintype.card_bool, Nat.cast_ofNat]
  by_cases hxy : ver4 x y = z
  · simp only [hxy, ↓reduceIte]
    let c0 : Bool := decide ((x.val + y.val) % 2 = 1)
    have hrew : ∑ uc : Fin 4 × Bool,
        (if (uc.1, cond4 z uc.1 uc.2) = (x, y) then (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ else 0) =
        ∑ uc : Fin 4 × Bool, (if uc = (x, c0) then (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ else 0) :=
      Finset.sum_congr rfl fun uc _ => by simp [hall z uc.1 uc.2 x y, hxy, c0]
    rw [hrew, Finset.sum_eq_single (x, c0)]
    · simp only [↓reduceIte]; norm_num
    · intro uc _ hne; simp only [hne, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun uc _ => ?_
    have hne : (uc.1, cond4 z uc.1 uc.2) ≠ (x, y) := fun h =>
      hxy ((hall z uc.1 uc.2 x y).mp h).1
    simp [hne]

-- Fixed-seed transcript distribution typed explicitly on `Fin P.C → Bool`.
private noncomputable def fixedTranscriptDist {α : Type*} (P : PubCoinProtocol 2 α)
    (r : P.PubCoin) (x : Fin 2 → α) : ProbDist (Fin P.C → Bool) :=
  (P.fixPub r).prot.transcriptDist x

/-- Correlation-breaking joint sample type `(X, Y, D, τ)` for `P : PubCoinProtocol 2 (Fin n → Fin 4)`. -/
abbrev CorrSample (n : Nat) (P : PubCoinProtocol 2 (Fin n → Fin 4)) : Type :=
  (((Fin n → Fin 4) × (Fin n → Fin 4)) × Assignment n) × (Fin P.C → Bool)

/-- Correlation-breaking variable `U_i = Y_i` if `D_i = true` else `X_i`. -/
def corrU {n : Nat} {P : PubCoinProtocol 2 (Fin n → Fin 4)} (ω : CorrSample n P) :
    Fin n → Fin 4 :=
  fun i => if ω.1.2 i then ω.1.1.2 i else ω.1.1.1 i

/-- Optional masked coordinate projection preserving coordinates in `keep`. -/
def maskVec {n : Nat} {α : Type} (keep : Fin n → Prop) [DecidablePred keep]
    (v : Fin n → α) : Fin n → Option α :=
  fun j => if keep j then some (v j) else none

/-- Optional masked `(D, U)` projection preserving coordinates in `keep`. -/
def maskDU {n : Nat} {P : PubCoinProtocol 2 (Fin n → Fin 4)}
    (keep : Fin n → Prop) [DecidablePred keep] (ω : CorrSample n P) :
    Fin n → Option (Bool × Fin 4) :=
  fun j => if keep j then some (ω.1.2 j, corrU ω j) else none

/-- Joint distribution over `(X, Y, D, τ)` for fixed public seed `r` and target `z : Assignment n`,
where `(X, Y) ∼ μ_z`, `D ∼ Unif({0,1}^n)` independently, and `τ ∼ (P.fixPub r).prot(X, Y)`. -/
noncomputable def corrDist {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (r : P.PubCoin) (z : Assignment n) : ProbDist (CorrSample n P) :=
  jointProbDist
    (prodProbDist (unifProdFiber ver4 ver4_fiber_nonempty z) (unifProbDist (Assignment n)))
    (fun xyd => fixedTranscriptDist P r ![xyd.1.1, xyd.1.2])

/-- Per-seed, per-coordinate ABDK21 weight `q'(P, r, z, i)`:
`I(X_i : τ | X_{<i}, Y, D, U) + I(Y_i : τ | Y_{<i}, X, D, U)`. -/
noncomputable def qPrimeCoord {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (r : P.PubCoin) (z : Assignment n) (i : Fin n) : ℝ :=
  condMI (corrDist P r z) (fun ω => ω.1.1.1 i) (fun ω => ω.2)
    (fun ω => (maskVec (fun j => j.1 < i.1) ω.1.1.1, ω.1.1.2, ω.1.2, corrU ω)) +
  condMI (corrDist P r z) (fun ω => ω.1.1.2 i) (fun ω => ω.2)
    (fun ω => (maskVec (fun j => j.1 < i.1) ω.1.1.2, ω.1.1.1, ω.1.2, corrU ω))

/-- Averaged ABDK21 weight scheme `q'(P, z, i) = E_r[qPrimeCoord P r z i]`. -/
noncomputable def qPrime {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (z : Assignment n) (i : Fin n) : ℝ :=
  ∑ r : P.PubCoin, P.pubDist.p r * qPrimeCoord P r z i

/-- Nonnegativity of `qPrime P z i`. -/
theorem qPrime_nonneg {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (z : Assignment n) (i : Fin n) : 0 ≤ qPrime P z i :=
  Finset.sum_nonneg fun r _ => mul_nonneg (P.pubDist.nonneg r)
    (add_nonneg (condMI_nonneg _ _ _ _) (condMI_nonneg _ _ _ _))

-- Chain rule telescope on `maskVec (fun j => j.1 < m)` over `Fin n`.
private theorem corrDist_prefix_chain_sum {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (r : P.PubCoin) (z : Assignment n) (fSide : CorrSample n P → Fin n → Fin 4)
    (fRest : CorrSample n P → (Fin n → Fin 4) × Assignment n × (Fin n → Fin 4)) :
    ∀ (m : Nat) (hm : m ≤ n),
      ∑ g : Fin m, condMI (corrDist P r z)
          (fun ω => fSide ω ⟨g.1, lt_of_lt_of_le g.2 hm⟩) (fun ω => ω.2)
          (fun ω => (maskVec (fun j => j.1 < g.1) (fSide ω), fRest ω)) =
        condMI (corrDist P r z)
          (fun ω => maskVec (fun j => j.1 < m) (fSide ω)) (fun ω => ω.2) fRest
  | 0, _ => by
      classical
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      symm
      refine condMI_eq_zero_of_prod _ _ _ _ fun ω₀ _ => ?_
      have hconst : ∀ ω : CorrSample n P,
          maskVec (fun j : Fin n => j.1 < 0) (fSide ω) = fun _ => none := fun _ =>
        funext fun _ => by simp [maskVec]
      simp_rw [hconst]
      have e1 : probEvent (corrDist P r z) (fun ω => True ∧ ω.2 = ω₀.2 ∧ fRest ω = fRest ω₀) =
          probEvent (corrDist P r z) (fun ω => ω.2 = ω₀.2 ∧ fRest ω = fRest ω₀) := by
        unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
      have e2 : probEvent (corrDist P r z) (fun ω => True ∧ fRest ω = fRest ω₀) =
          probEvent (corrDist P r z) (fun ω => fRest ω = fRest ω₀) := by
        unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
      rw [e1, e2, mul_comm]
  | m + 1, hm => by
      classical
      let gLast : Fin n := ⟨m, hm⟩
      let prefM : CorrSample n P → Fin n → Option (Fin 4) :=
        fun ω => maskVec (fun j => j.1 < m) (fSide ω)
      let prefS : CorrSample n P → Fin n → Option (Fin 4) :=
        fun ω => maskVec (fun j => j.1 < m + 1) (fSide ω)
      have hcongr : condMI (corrDist P r z) prefS (fun ω => ω.2) fRest =
          condMI (corrDist P r z) (fun ω => (prefM ω, fSide ω gLast))
            (fun ω => ω.2) fRest := by
        refine condMI_congr_iff (corrDist P r z) prefS _ _ _ fRest fRest
          (fun ω₁ ω₂ _ _ => ?_) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
        constructor
        · intro h
          refine Prod.ext (funext fun j => ?_) ?_
          · by_cases hj : j.1 < m
            · have hj1 : j.1 < m + 1 := Nat.lt_succ_of_lt hj
              have hc := congrFun h j
              simp only [prefS, prefM, maskVec, hj1, ↓reduceIte, hj] at hc ⊢
              exact hc
            · simp [prefM, maskVec, hj]
          · have hc := congrFun h gLast
            simp only [prefS, gLast, maskVec, Nat.lt_succ_self, ↓reduceIte] at hc
            exact Option.some.inj hc
        · intro h
          have hM : prefM ω₁ = prefM ω₂ := congrArg Prod.fst h
          have hg : fSide ω₁ gLast = fSide ω₂ gLast := congrArg Prod.snd h
          funext j
          by_cases hj : j.1 < m + 1
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
            · have hc := congrFun hM j
              simp only [prefS, prefM, maskVec, hj, ↓reduceIte, hj_lt] at hc ⊢
              exact hc
            · have hjg : j = gLast := Fin.ext hj_eq
              subst hjg
              simp [prefS, maskVec, gLast, hg]
          · simp [prefS, maskVec, hj]
      have hchain := condMI_chainRule (corrDist P r z) prefM
        (fun ω => fSide ω gLast) (fun ω => ω.2) fRest
      have hm0 : m ≤ n := Nat.le_of_succ_le hm
      have hih := corrDist_prefix_chain_sum P r z fSide fRest m hm0
      have hsum_succ : ∑ g : Fin (m + 1), condMI (corrDist P r z)
          (fun ω => fSide ω ⟨g.1, lt_of_lt_of_le g.2 hm⟩) (fun ω => ω.2)
          (fun ω => (maskVec (fun j => j.1 < g.1) (fSide ω), fRest ω)) =
          (∑ g : Fin m, condMI (corrDist P r z)
            (fun ω => fSide ω ⟨g.1, lt_of_lt_of_le g.2 hm0⟩) (fun ω => ω.2)
            (fun ω => (maskVec (fun j => j.1 < g.1) (fSide ω), fRest ω))) +
          condMI (corrDist P r z) (fun ω => fSide ω gLast) (fun ω => ω.2)
            (fun ω => (prefM ω, fRest ω)) := by
        rw [Fin.sum_univ_castSucc]
        rfl
      linarith [hcongr, hchain, hih, hsum_succ]

/-- **Weight Scheme Communication Upper Bound (`qPrime_sum_le`):**
for every `z : Assignment n`, `∑ i : Fin n, qPrime P z i ≤ 2 * P.C`. -/
theorem qPrime_sum_le {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4)) (z : Assignment n) :
    ∑ i : Fin n, qPrime P z i ≤ 2 * (P.C : ℝ) := by
  classical
  have hcoord : ∀ r : P.PubCoin, ∑ i : Fin n, qPrimeCoord P r z i ≤ 2 * (P.C : ℝ) := fun r => by
    unfold qPrimeCoord
    rw [Finset.sum_add_distrib]
    have hX := corrDist_prefix_chain_sum P r z (fun ω => ω.1.1.1)
      (fun ω => (ω.1.1.2, ω.1.2, corrU ω)) n le_rfl
    have hY := corrDist_prefix_chain_sum P r z (fun ω => ω.1.1.2)
      (fun ω => (ω.1.1.1, ω.1.2, corrU ω)) n le_rfl
    have hX_congr : (∑ i : Fin n, condMI (corrDist P r z) (fun ω => ω.1.1.1 i) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j.1 < i.1) ω.1.1.1, ω.1.1.2, ω.1.2, corrU ω))) ≤ (P.C : ℝ) := by
      have heq : (∑ g : Fin n, condMI (corrDist P r z)
            (fun ω => ω.1.1.1 ⟨g.1, lt_of_lt_of_le g.2 le_rfl⟩) (fun ω => ω.2)
            (fun ω => (maskVec (fun j => j.1 < g.1) ω.1.1.1, ω.1.1.2, ω.1.2, corrU ω))) =
          ∑ i : Fin n, condMI (corrDist P r z) (fun ω => ω.1.1.1 i) (fun ω => ω.2)
            (fun ω => (maskVec (fun j => j.1 < i.1) ω.1.1.1, ω.1.1.2, ω.1.2, corrU ω)) := rfl
      rw [← heq, hX]
      exact condMI_bits_le _ _ _ _
    have hY_congr : (∑ i : Fin n, condMI (corrDist P r z) (fun ω => ω.1.1.2 i) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j.1 < i.1) ω.1.1.2, ω.1.1.1, ω.1.2, corrU ω))) ≤ (P.C : ℝ) := by
      have heq : (∑ g : Fin n, condMI (corrDist P r z)
            (fun ω => ω.1.1.2 ⟨g.1, lt_of_lt_of_le g.2 le_rfl⟩) (fun ω => ω.2)
            (fun ω => (maskVec (fun j => j.1 < g.1) ω.1.1.2, ω.1.1.1, ω.1.2, corrU ω))) =
          ∑ i : Fin n, condMI (corrDist P r z) (fun ω => ω.1.1.2 i) (fun ω => ω.2)
            (fun ω => (maskVec (fun j => j.1 < i.1) ω.1.1.2, ω.1.1.1, ω.1.2, corrU ω)) := rfl
      rw [← heq, hY]
      exact condMI_bits_le _ _ _ _
    linarith [hX_congr, hY_congr]
  unfold qPrime
  rw [Finset.sum_comm]
  calc ∑ r : P.PubCoin, ∑ i : Fin n, P.pubDist.p r * qPrimeCoord P r z i
      = ∑ r : P.PubCoin, P.pubDist.p r * ∑ i : Fin n, qPrimeCoord P r z i :=
        Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ r : P.PubCoin, P.pubDist.p r * (2 * (P.C : ℝ)) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hcoord r) (P.pubDist.nonneg r)
    _ = 2 * (P.C : ℝ) := by rw [← Finset.sum_mul, P.pubDist.sum_one, one_mul]

-- Flipping `D i` on `CorrSample n P` is a measure-preserving involution on `corrDist P r z`.
private noncomputable def flipDiEquiv {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (i : Fin n) : CorrSample n P ≃ CorrSample n P where
  toFun ω := ((ω.1.1, Function.update ω.1.2 i (!ω.1.2 i)), ω.2)
  invFun ω := ((ω.1.1, Function.update ω.1.2 i (!ω.1.2 i)), ω.2)
  left_inv ω := by
    refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  right_inv ω := by
    refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

private theorem corrDist_flipDi_p {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (r : P.PubCoin) (z : Assignment n) (i : Fin n) (ω : CorrSample n P) :
    (corrDist P r z).p (flipDiEquiv P i ω) = (corrDist P r z).p ω := by
  unfold corrDist jointProbDist prodProbDist unifProbDist flipDiEquiv
  rfl

-- Events depending on `(X, Y, D_{-i}, U_{-i}, τ)` have exact `1 / 2` probability when `D i = activeBit`.
private theorem probEvent_corrDist_bit {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (r : P.PubCoin) (z : Assignment n) (i : Fin n) (activeBit : Bool)
    (E : CorrSample n P → Prop) [DecidablePred E]
    (hinv : ∀ ω, E (flipDiEquiv P i ω) ↔ E ω) :
    probEvent (corrDist P r z) (fun ω => E ω ∧ ω.1.2 i = activeBit) =
      (1 / 2 : ℝ) * probEvent (corrDist P r z) E := by
  classical
  have hsplit : probEvent (corrDist P r z) E =
      probEvent (corrDist P r z) (fun ω => E ω ∧ ω.1.2 i = activeBit) +
      probEvent (corrDist P r z) (fun ω => E ω ∧ ω.1.2 i = !activeBit) := by
    unfold probEvent
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases hdi : ω.1.2 i <;> cases activeBit <;> by_cases hE : E ω <;> simp [hdi, hE]
  have heq : probEvent (corrDist P r z) (fun ω => E ω ∧ ω.1.2 i = !activeBit) =
      probEvent (corrDist P r z) (fun ω => E ω ∧ ω.1.2 i = activeBit) := by
    unfold probEvent
    rw [← Fintype.sum_equiv (flipDiEquiv P i) (fun ω =>
      if E (flipDiEquiv P i ω) ∧ (flipDiEquiv P i ω).1.2 i = !activeBit then
        (corrDist P r z).p (flipDiEquiv P i ω) else 0) _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hfl : ((flipDiEquiv P i ω).1.2 i = !activeBit) ↔ (ω.1.2 i = activeBit) := by
      cases activeBit <;> cases hdi : ω.1.2 i <;> simp [flipDiEquiv, hdi]
    by_cases hE : E ω
    · have hE' := (hinv ω).mpr hE
      by_cases hA : ω.1.2 i = activeBit
      · have hA' := hfl.mpr hA
        simp [hE, hE', hA, hA', corrDist_flipDi_p]
      · have hA' : (flipDiEquiv P i ω).1.2 i ≠ !activeBit := fun h => hA (hfl.mp h)
        simp [hE, hE', hA, hA']
    · have hE' : ¬ E (flipDiEquiv P i ω) := fun h => hE ((hinv ω).mp h)
      simp [hE, hE']
  linarith

-- Side-indexed input vector (`true` selects Alice's `X`, `false` selects Bob's `Y`).
private def sideVec {n : Nat} {P : PubCoinProtocol 2 (Fin n → Fin 4)}
    (side : Bool) (ω : CorrSample n P) : Fin n → Fin 4 :=
  if side then ω.1.1.1 else ω.1.1.2

-- Opposite-party input vector (`true` selects Bob's `Y`, `false` selects Alice's `X`).
private def otherVec {n : Nat} {P : PubCoinProtocol 2 (Fin n → Fin 4)}
    (side : Bool) (ω : CorrSample n P) : Fin n → Fin 4 :=
  if side then ω.1.1.2 else ω.1.1.1

-- `(1 / 2)` conditioning identity for both `side = true` (`X`) and `side = false` (`Y`).
private theorem corrDist_half_side {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (r : P.PubCoin) (z : Assignment n) (i : Fin n) (side : Bool) :
    condMI (corrDist P r z) (fun ω => sideVec side ω i) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j.1 < i.1) (sideVec side ω), otherVec side ω, ω.1.2, corrU ω)) =
      (1 / 2 : ℝ) * condMI (corrDist P r z) (fun ω => sideVec side ω i) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j.1 < i.1) (sideVec side ω), otherVec side ω,
          maskDU (fun j => j ≠ i) ω)) := by
  let D := corrDist P r z
  let fA : CorrSample n P → Fin 4 := fun ω => sideVec side ω i
  let Bfine : CorrSample n P → (Fin n → Option (Fin 4)) × (Fin n → Fin 4) × Assignment n ×
      (Fin n → Fin 4) :=
    fun ω => (maskVec (fun j => j.1 < i.1) (sideVec side ω), otherVec side ω, ω.1.2, corrU ω)
  let Bminus : CorrSample n P → (Fin n → Option (Fin 4)) × (Fin n → Fin 4) ×
      (Fin n → Option (Bool × Fin 4)) :=
    fun ω => (maskVec (fun j => j.1 < i.1) (sideVec side ω), otherVec side ω,
      maskDU (fun j => j ≠ i) ω)
  have hBm_inv : ∀ ω, Bminus (flipDiEquiv P i ω) = Bminus ω := fun ω => by
    dsimp only [Bminus]
    refine Prod.ext (by by_cases hs : side <;> simp [sideVec, hs, flipDiEquiv])
      (Prod.ext (by by_cases hs : side <;> simp [otherVec, hs, flipDiEquiv]) (funext fun j => ?_))
    dsimp only [maskDU]
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, flipDiEquiv, corrU]
  have hkill : ∀ ω : CorrSample n P, ω.1.2 i = !side → corrU ω i = fA ω := fun ω hdi => by
    cases side <;> simp [corrU, fA, sideVec, hdi]
  have hkeep : ∀ ω : CorrSample n P, ω.1.2 i = side → corrU ω i = otherVec side ω i := fun ω hdi => by
    cases side <;> simp [corrU, otherVec, hdi]
  have hB_fib : ∀ ω₀ : CorrSample n P, ω₀.1.2 i = side → ∀ ω : CorrSample n P,
      Bfine ω = Bfine ω₀ ↔ (Bminus ω = Bminus ω₀ ∧ ω.1.2 i = side) := fun ω₀ hω₀ ω => by
    constructor
    · intro h
      have h1 : maskVec (fun j => j.1 < i.1) (sideVec side ω) =
          maskVec (fun j => j.1 < i.1) (sideVec side ω₀) := congrArg Prod.fst h
      have h2 : otherVec side ω = otherVec side ω₀ := congrArg (fun p => p.2.1) h
      have h3 : ω.1.2 = ω₀.1.2 := congrArg (fun p => p.2.2.1) h
      have h4 : corrU ω = corrU ω₀ := congrArg (fun p => p.2.2.2) h
      refine ⟨Prod.ext h1 (Prod.ext h2 (funext fun j => ?_)), ?_⟩
      · change maskDU (fun j => j ≠ i) ω j = maskDU (fun j => j ≠ i) ω₀ j
        by_cases hj : j = i
        · simp [maskDU, hj]
        · simp [maskDU, hj, h3, h4]
      · rw [h3, hω₀]
    · rintro ⟨hBm, hω⟩
      have h1 : maskVec (fun j => j.1 < i.1) (sideVec side ω) =
          maskVec (fun j => j.1 < i.1) (sideVec side ω₀) := congrArg Prod.fst hBm
      have h2 : otherVec side ω = otherVec side ω₀ := congrArg (fun p => p.2.1) hBm
      have hm : maskDU (fun j => j ≠ i) ω = maskDU (fun j => j ≠ i) ω₀ := congrArg (fun p => p.2.2) hBm
      dsimp only [Bfine]
      refine Prod.ext h1 (Prod.ext h2 (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
      · by_cases hj : j = i
        · subst hj; exact hω.trans hω₀.symm
        · have hc := congrFun hm j
          simp only [maskDU, hj, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.ext_iff] at hc
          exact hc.1
      · by_cases hj : j = i
        · subst hj; dsimp only; rw [hkeep ω hω, hkeep ω₀ hω₀, h2]
        · have hc := congrFun hm j
          simp only [maskDU, hj, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.ext_iff] at hc
          exact hc.2
  have hfA_inv : ∀ ω : CorrSample n P, fA (flipDiEquiv P i ω) = fA ω := fun ω => by
    by_cases hs : side <;> simp [fA, sideVec, hs, flipDiEquiv]
  let termM : CorrSample n P → ℝ := fun ω₀ =>
    Real.logb 2
      (probEvent D (fun ω => fA ω = fA ω₀ ∧ ω.2 = ω₀.2 ∧ Bminus ω = Bminus ω₀) *
        probEvent D (fun ω => Bminus ω = Bminus ω₀) /
        (probEvent D (fun ω => fA ω = fA ω₀ ∧ Bminus ω = Bminus ω₀) *
         probEvent D (fun ω => ω.2 = ω₀.2 ∧ Bminus ω = Bminus ω₀)))
  have hterm_inv : ∀ ω : CorrSample n P, termM (flipDiEquiv P i ω) = termM ω := fun ω => by
    have hτ : (flipDiEquiv P i ω).2 = ω.2 := rfl
    dsimp only [termM]
    rw [hfA_inv ω, hτ, hBm_inv ω]
  have hpoint : ∀ ω₀ : CorrSample n P,
      D.p ω₀ * Real.logb 2
        (probEvent D (fun ω => fA ω = fA ω₀ ∧ ω.2 = ω₀.2 ∧ Bfine ω = Bfine ω₀) *
          probEvent D (fun ω => Bfine ω = Bfine ω₀) /
          (probEvent D (fun ω => fA ω = fA ω₀ ∧ Bfine ω = Bfine ω₀) *
           probEvent D (fun ω => ω.2 = ω₀.2 ∧ Bfine ω = Bfine ω₀))) =
        if ω₀.1.2 i = side then D.p ω₀ * termM ω₀ else 0 := fun ω₀ => by
    by_cases hdi : ω₀.1.2 i = side
    · simp only [hdi, ↓reduceIte]
      have hev : ∀ (Q : CorrSample n P → Prop) [DecidablePred Q]
          (hQ_inv : ∀ ω, Q (flipDiEquiv P i ω) ↔ Q ω),
          probEvent D (fun ω => Q ω ∧ Bfine ω = Bfine ω₀) =
            (1 / 2 : ℝ) * probEvent D (fun ω => Q ω ∧ Bminus ω = Bminus ω₀) := by
        intro Q _ hQ_inv
        have hc : probEvent D (fun ω => Q ω ∧ Bfine ω = Bfine ω₀) =
            probEvent D (fun ω => (Q ω ∧ Bminus ω = Bminus ω₀) ∧ ω.1.2 i = side) := by
          unfold probEvent; refine Finset.sum_congr rfl fun ω _ => by simp [hB_fib ω₀ hdi ω, and_assoc]
        rw [hc]
        exact probEvent_corrDist_bit P r z i side (fun ω => Q ω ∧ Bminus ω = Bminus ω₀)
          (fun ω => by rw [hQ_inv ω, hBm_inv ω])
      have e1 := hev (fun ω => fA ω = fA ω₀ ∧ ω.2 = ω₀.2) (fun ω => by
        rw [hfA_inv ω]; rfl)
      have e2 : probEvent D (fun ω => Bfine ω = Bfine ω₀) =
          (1 / 2 : ℝ) * probEvent D (fun ω => Bminus ω = Bminus ω₀) := by
        have h := hev (fun _ => True) (fun _ => Iff.rfl)
        simpa [probEvent] using h
      have e3 := hev (fun ω => fA ω = fA ω₀) (fun ω => by rw [hfA_inv ω])
      have e4 := hev (fun ω => ω.2 = ω₀.2) (fun _ => Iff.rfl)
      have hc1 : probEvent D (fun ω => fA ω = fA ω₀ ∧ ω.2 = ω₀.2 ∧ Bfine ω = Bfine ω₀) =
          (1 / 2 : ℝ) * probEvent D (fun ω => fA ω = fA ω₀ ∧ ω.2 = ω₀.2 ∧
            Bminus ω = Bminus ω₀) := by
        simpa [and_assoc] using e1
      rw [hc1, e2, e3, e4]
      dsimp only [termM]
      congr 2
      field_simp
    · have hdi' : ω₀.1.2 i = !side := by cases side <;> cases h : ω₀.1.2 i <;> simp_all
      simp only [hdi, ↓reduceIte]
      have hfixA : ∀ ω, Bfine ω = Bfine ω₀ → fA ω = fA ω₀ := fun ω h => by
        have h3 : ω.1.2 = ω₀.1.2 := congrArg (fun p => p.2.2.1) h
        have h4 : corrU ω = corrU ω₀ := congrArg (fun p => p.2.2.2) h
        have hwi : ω.1.2 i = !side := by rw [h3, hdi']
        rw [← hkill ω hwi, ← hkill ω₀ hdi', h4]
      have e1 : probEvent D (fun ω => fA ω = fA ω₀ ∧ ω.2 = ω₀.2 ∧ Bfine ω = Bfine ω₀) =
          probEvent D (fun ω => ω.2 = ω₀.2 ∧ Bfine ω = Bfine ω₀) := by
        unfold probEvent; refine Finset.sum_congr rfl fun ω _ => by
          by_cases hB : Bfine ω = Bfine ω₀
          · simp [hB, hfixA ω hB]
          · simp [hB]
      have e3 : probEvent D (fun ω => fA ω = fA ω₀ ∧ Bfine ω = Bfine ω₀) =
          probEvent D (fun ω => Bfine ω = Bfine ω₀) := by
        unfold probEvent; refine Finset.sum_congr rfl fun ω _ => by
          by_cases hB : Bfine ω = Bfine ω₀
          · simp [hB, hfixA ω hB]
          · simp [hB]
      rw [e1, e3]
      by_cases hB0 : probEvent D (fun ω => Bfine ω = Bfine ω₀) = 0
      · simp [hB0]
      · by_cases hCB0 : probEvent D (fun ω => ω.2 = ω₀.2 ∧ Bfine ω = Bfine ω₀) = 0
        · simp [hCB0]
        · have hr : (probEvent D (fun ω => ω.2 = ω₀.2 ∧ Bfine ω = Bfine ω₀) *
              probEvent D (fun ω => Bfine ω = Bfine ω₀)) /
              (probEvent D (fun ω => Bfine ω = Bfine ω₀) *
               probEvent D (fun ω => ω.2 = ω₀.2 ∧ Bfine ω = Bfine ω₀)) = 1 := by
            field_simp [hB0, hCB0]
          rw [hr, Real.logb_one, mul_zero]
  change condMI D fA (fun ω => ω.2) Bfine = (1 / 2 : ℝ) * condMI D fA (fun ω => ω.2) Bminus
  rw [condMI_eq_fiberSum, condMI_eq_fiberSum]
  simp_rw [hpoint]
  have hsum_all : (∑ ω : CorrSample n P, D.p ω * termM ω) =
      (∑ ω : CorrSample n P, if ω.1.2 i = side then D.p ω * termM ω else 0) +
      (∑ ω : CorrSample n P, if ω.1.2 i = !side then D.p ω * termM ω else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω.1.2 i <;> cases side <;> simp
  have hflip_eq : (∑ ω : CorrSample n P, if ω.1.2 i = !side then D.p ω * termM ω else 0) =
      ∑ ω : CorrSample n P, if ω.1.2 i = side then D.p ω * termM ω else 0 := by
    rw [← Fintype.sum_equiv (flipDiEquiv P i) (fun ω =>
      if (flipDiEquiv P i ω).1.2 i = !side then
        D.p (flipDiEquiv P i ω) * termM (flipDiEquiv P i ω) else 0) _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hfl : ((flipDiEquiv P i ω).1.2 i = !side) ↔ (ω.1.2 i = side) := by
      cases side <;> cases hdi : ω.1.2 i <;> simp [flipDiEquiv, hdi]
    dsimp only [D]
    simp only [hfl, corrDist_flipDi_p, hterm_inv]
  linarith

-- Coordinate-splitting equivalence isolating `sideVec side ω i` from all other components.
private noncomputable def splitSideCoordEquiv {n : Nat}
    (P : PubCoinProtocol 2 (Fin n → Fin 4)) (side : Bool) (i : Fin n) :
    CorrSample n P ≃
      Fin 4 × ((({j : Fin n // j ≠ i} → Fin 4) × (Fin n → Fin 4) × Assignment n) ×
        (Fin P.C → Bool)) where
  toFun ω := (sideVec side ω i, ((fun j => sideVec side ω j.1, otherVec side ω, ω.1.2), ω.2))
  invFun p :=
    let s : Fin n → Fin 4 := fun j => if h : j = i then p.1 else p.2.1.1 ⟨j, h⟩
    if side then (((s, p.2.1.2.1), p.2.1.2.2), p.2.2) else (((p.2.1.2.1, s), p.2.1.2.2), p.2.2)
  left_inv ω := by
    by_cases hs : side
    · simp only [hs, ↓reduceIte]
      refine Prod.ext (Prod.ext (Prod.ext (funext fun j => ?_) rfl) rfl) rfl
      by_cases hj : j = i <;> simp [sideVec, hj]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      refine Prod.ext (Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl) rfl
      by_cases hj : j = i <;> simp [sideVec, hj]
  right_inv p := by
    by_cases hs : side
    · simp only [hs, ↓reduceIte]
      refine Prod.ext (by simp [sideVec]) (Prod.ext (Prod.ext (funext fun j =>
        by simp [sideVec, j.2]) (Prod.ext (by simp [otherVec]) rfl)) rfl)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      refine Prod.ext (by simp [sideVec]) (Prod.ext (Prod.ext (funext fun j =>
        by simp [sideVec, j.2]) (Prod.ext (by simp [otherVec]) rfl)) rfl)

-- Coordinate dropping inequality: conditioning on `(S ∩ <i, S, S^c)` is ≤ full `(<i, univ, -i)`.
private theorem corrDist_drop_side {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (r : P.PubCoin) (z : Assignment n) (side : Bool) (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ S) :
    condMI (corrDist P r z) (fun ω => sideVec side ω i) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j ∈ S ∧ j.1 < i.1) (sideVec side ω),
          maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω)) ≤
      condMI (corrDist P r z) (fun ω => sideVec side ω i) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j.1 < i.1) (sideVec side ω), otherVec side ω,
          maskDU (fun j => j ≠ i) ω)) := by
  let D := corrDist P r z
  let fA : CorrSample n P → Fin 4 := fun ω => sideVec side ω i
  let Bcoarse : CorrSample n P → (Fin n → Option (Fin 4)) × (Fin n → Option (Fin 4)) ×
      (Fin n → Option (Bool × Fin 4)) :=
    fun ω => (maskVec (fun j => j ∈ S ∧ j.1 < i.1) (sideVec side ω),
      maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω)
  let Wfine : CorrSample n P → (Fin n → Option (Fin 4)) × (Fin n → Fin 4) ×
      (Fin n → Option (Bool × Fin 4)) :=
    fun ω => (maskVec (fun j => j.1 < i.1) (sideVec side ω), otherVec side ω,
      maskDU (fun j => j ≠ i) ω)
  let instBgoal : DecidableEq ((Fin n → Option (Fin 4)) × (Fin n → Option (Fin 4)) ×
      (Fin n → Option (Bool × Fin 4))) := inferInstance
  let instWgoal : DecidableEq ((Fin n → Option (Fin 4)) × (Fin n → Fin 4) ×
      (Fin n → Option (Bool × Fin 4))) := inferInstance
  let _instBW : DecidableEq (((Fin n → Option (Fin 4)) × (Fin n → Option (Fin 4)) ×
      (Fin n → Option (Bool × Fin 4))) ×
      ((Fin n → Option (Fin 4)) × (Fin n → Fin 4) ×
      (Fin n → Option (Bool × Fin 4)))) := @instDecidableEqProd _ _ instBgoal instWgoal
  have hcoarse_of_fine : ∀ ω₁ ω₂, Wfine ω₁ = Wfine ω₂ → Bcoarse ω₁ = Bcoarse ω₂ := by
    classical
    intro ω₁ ω₂ hW
    have h1 := congrArg Prod.fst hW
    have h2 := congrArg (fun p => p.2.1) hW
    have h3 := congrArg (fun p => p.2.2) hW
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · by_cases hj : j ∈ S ∧ j.1 < i.1
      · have hc := congrFun h1 j
        simp only [Wfine, maskVec, hj.2, ↓reduceIte, Bcoarse, hj, and_self] at hc ⊢
        exact hc
      · simp only [Bcoarse, maskVec, hj, ↓reduceIte]
    · by_cases hj : j ∈ S
      · dsimp only [Wfine] at h2
        simp only [Bcoarse, maskVec, hj, ↓reduceIte, h2]
      · simp only [Bcoarse, maskVec, hj, ↓reduceIte]
    · by_cases hj : j ∉ S
      · have hne : j ≠ i := fun heq => hj (heq ▸ hi)
        have hc := congrFun h3 j
        have hc' : some (ω₁.1.2 j, corrU ω₁ j) = some (ω₂.1.2 j, corrU ω₂ j) := by
          simpa [Wfine, maskDU, hne] using hc
        simpa [Bcoarse, maskDU, hj] using hc'
      · dsimp only [Bcoarse, maskDU]
        by_cases h' : j ∉ S
        · exact absurd h' hj
        · simp only [h', ↓reduceIte]
  have hadd_eq : condMI D fA (fun ω => ω.2) Wfine =
      condMI D fA (fun ω => ω.2) (fun ω => (Bcoarse ω, Wfine ω)) :=
    condMI_congr_iff D fA fA (fun ω => ω.2) (fun ω => ω.2) _ _
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (fun ω₁ ω₂ _ _ => ⟨fun h => Prod.ext (hcoarse_of_fine ω₁ ω₂ h) h, fun h => congrArg Prod.snd h⟩)
  let Rest := ({j : Fin n // j ≠ i} → Fin 4) × (Fin n → Fin 4) × Assignment n
  let projR : CorrSample n P → Rest := fun ω => (fun j => sideVec side ω j.1, otherVec side ω, ω.1.2)
  have hind : condMI D fA Wfine Bcoarse = 0 := by
    classical
    refine condMI_eq_zero_of_prod D fA Wfine Bcoarse fun ω₀ _ => ?_
    let e := splitSideCoordEquiv P side i
    let fibP (xᵢ yᵢ : Fin 4) : ℝ :=
      (unifFiber ver4 (z i) (ver4_fiber_nonempty (z i))).p (if side then (xᵢ, yᵢ) else (yᵢ, xᵢ))
    let restP (r₀ : Rest) : ℝ :=
      (∏ j : {j : Fin n // j ≠ i},
        (unifFiber ver4 (z j.1) (ver4_fiber_nonempty (z j.1))).p
          (if side then (r₀.1 j, r₀.2.1 j.1) else (r₀.2.1 j.1, r₀.1 j))) *
      (unifProbDist (Assignment n)).p r₀.2.2
    have hD_fact : ∀ (P_i : Fin 4 → Prop) (P_r : Rest → Prop) [DecidablePred P_i] [DecidablePred P_r],
        (∀ r₀, P_r r₀ → r₀.2.1 i = otherVec side ω₀ i) →
        probEvent D (fun ω => P_i (sideVec side ω i) ∧ P_r (projR ω)) =
          (∑ xᵢ : Fin 4, if P_i xᵢ then fibP xᵢ (otherVec side ω₀ i) else 0) *
          (∑ r₀ : Rest, if P_r r₀ then restP r₀ else 0) := by
      intro P_i P_r _ _ hYr
      unfold probEvent
      rw [← Fintype.sum_equiv e.symm (fun p =>
        if P_i (sideVec side (e.symm p) i) ∧ P_r (projR (e.symm p)) then
          D.p (e.symm p) else 0) _ (fun _ => rfl), Fintype.sum_prod_type]
      trans ∑ xᵢ : Fin 4, ∑ r₀ : Rest, ∑ τ : Fin P.C → Bool,
          if P_i (sideVec side (e.symm (xᵢ, (r₀, τ))) i) ∧
             P_r (projR (e.symm (xᵢ, (r₀, τ)))) then
            D.p (e.symm (xᵢ, (r₀, τ))) else 0
      · exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      have hcoord_sum : ∀ (xᵢ : Fin 4) (r₀ : Rest),
          (∑ τ : Fin P.C → Bool,
            if P_i (sideVec side (e.symm (xᵢ, (r₀, τ))) i) ∧
               P_r (projR (e.symm (xᵢ, (r₀, τ)))) then
              D.p (e.symm (xᵢ, (r₀, τ))) else 0) =
            (if P_i xᵢ then fibP xᵢ (r₀.2.1 i) else 0) *
              (if P_r r₀ then restP r₀ else 0) := by
        intro xᵢ r₀
        have hs_all : ∀ τ, sideVec side (e.symm (xᵢ, (r₀, τ))) i = xᵢ := fun τ => by
          by_cases hs : side <;> simp [e, splitSideCoordEquiv, sideVec, hs]
        have hr_all : ∀ τ, projR (e.symm (xᵢ, (r₀, τ))) = r₀ := fun τ => by
          by_cases hs : side <;> refine Prod.ext (funext fun j => by
            simp [e, splitSideCoordEquiv, sideVec, projR, hs, j.2]) (Prod.ext
            (by simp [e, splitSideCoordEquiv, otherVec, projR, hs])
            (by simp [e, splitSideCoordEquiv, projR, hs]))
        simp_rw [hs_all, hr_all]
        by_cases hc : P_i xᵢ ∧ P_r r₀
        · simp only [hc, ↓reduceIte]
          let s₀ : Fin n → Fin 4 := fun j => if h : j = i then xᵢ else r₀.1 ⟨j, h⟩
          let xy_pair : (Fin n → Fin 4) × (Fin n → Fin 4) :=
            if side then (s₀, r₀.2.1) else (r₀.2.1, s₀)
          have hp_eq : ∀ τ, D.p (e.symm (xᵢ, (r₀, τ))) =
              (fibP xᵢ (r₀.2.1 i) * restP r₀) * (fixedTranscriptDist P r ![xy_pair.1, xy_pair.2]).p τ := by
            intro τ
            have he_xy : (e.symm (xᵢ, (r₀, τ))).1 = (xy_pair, r₀.2.2) := by
              by_cases hs : side <;> simp only [e, splitSideCoordEquiv, Equiv.coe_fn_symm_mk,
                xy_pair, s₀, hs, ↓reduceIte, Bool.false_eq_true]
            have he_snd : (e.symm (xᵢ, (r₀, τ))).2 = τ := by
              by_cases hs : side <;> simp only [e, splitSideCoordEquiv, Equiv.coe_fn_symm_mk,
                hs, ↓reduceIte, Bool.false_eq_true]
            change (unifProdFiber ver4 ver4_fiber_nonempty z).p (e.symm (xᵢ, (r₀, τ))).1.1 *
                (unifProbDist (Assignment n)).p (e.symm (xᵢ, (r₀, τ))).1.2 *
                (fixedTranscriptDist P r ![(e.symm (xᵢ, (r₀, τ))).1.1.1,
                  (e.symm (xᵢ, (r₀, τ))).1.1.2]).p (e.symm (xᵢ, (r₀, τ))).2 = _
            rw [he_xy, he_snd, unifProdFiber_p,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have h1 : (unifFiber ver4 (z i) (ver4_fiber_nonempty (z i))).p (xy_pair.1 i, xy_pair.2 i) =
                fibP xᵢ (r₀.2.1 i) := by
              by_cases hs : side <;> simp [xy_pair, s₀, fibP, hs]
            have h2 : (∏ j ∈ Finset.univ.erase i,
                (unifFiber ver4 (z j) (ver4_fiber_nonempty (z j))).p (xy_pair.1 j, xy_pair.2 j)) =
                ∏ j : {j : Fin n // j ≠ i},
                  (unifFiber ver4 (z j.1) (ver4_fiber_nonempty (z j.1))).p
                    (if side then (r₀.1 j, r₀.2.1 j.1) else (r₀.2.1 j.1, r₀.1 j)) := by
              rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
              refine Fintype.prod_equiv
                { toFun := fun j : {j : Fin n // j ∈ Finset.univ.erase i} =>
                    ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
                  invFun := fun j : {j : Fin n // j ≠ i} =>
                    ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
                _ _ fun j => by
                have hne : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
                by_cases hs : side <;> simp [xy_pair, s₀, hs, hne]
            rw [h1, h2]
            dsimp only [restP]; ring
          simp_rw [hp_eq]
          simp only [true_and, ↓reduceIte]
          rw [← Finset.mul_sum, (fixedTranscriptDist P r ![xy_pair.1, xy_pair.2]).sum_one,
            mul_one]
        · have hn : ¬ P_i xᵢ ∨ ¬ P_r r₀ := not_and_or.mp hc
          rcases hn with hn | hn <;> simp [hn]
      simp_rw [hcoord_sum]
      calc ∑ xᵢ : Fin 4, ∑ r₀ : Rest,
            (if P_i xᵢ then fibP xᵢ (r₀.2.1 i) else 0) * (if P_r r₀ then restP r₀ else 0)
          = ∑ xᵢ : Fin 4, ∑ r₀ : Rest,
              (if P_i xᵢ then fibP xᵢ (otherVec side ω₀ i) else 0) *
                (if P_r r₀ then restP r₀ else 0) := by
            refine Finset.sum_congr rfl fun xᵢ _ => Finset.sum_congr rfl fun r₀ _ => ?_
            by_cases hPr : P_r r₀
            · simp [hPr, hYr r₀ hPr]
            · simp [hPr]
        _ = (∑ xᵢ : Fin 4, if P_i xᵢ then fibP xᵢ (otherVec side ω₀ i) else 0) *
            (∑ r₀ : Rest, if P_r r₀ then restP r₀ else 0) := (Finset.sum_mul_sum _ _ _ _).symm
    let projW : Rest → (Fin n → Option (Fin 4)) × (Fin n → Fin 4) × (Fin n → Option (Bool × Fin 4)) :=
      fun r₀ =>
        (fun j => if h : j.1 < i.1 then
            some (r₀.1 ⟨j, fun heq => by rw [heq] at h; exact Nat.lt_irrefl _ h⟩)
          else none,
         r₀.2.1,
         fun j => if h : j ≠ i then
           some (r₀.2.2 j, if r₀.2.2 j = side then r₀.2.1 j else r₀.1 ⟨j, h⟩) else none)
    let projB : Rest → (Fin n → Option (Fin 4)) × (Fin n → Option (Fin 4)) ×
        (Fin n → Option (Bool × Fin 4)) :=
      fun r₀ =>
        (fun j => if h : j ∈ S ∧ j.1 < i.1 then
            some (r₀.1 ⟨j, fun heq => by rw [heq] at h; exact Nat.lt_irrefl _ h.2⟩) else none,
         maskVec (fun j => j ∈ S) r₀.2.1,
         fun j => if h : j ∉ S then
           have hne : j ≠ i := fun heq => h (heq ▸ hi)
           some (r₀.2.2 j, if r₀.2.2 j = side then r₀.2.1 j else r₀.1 ⟨j, hne⟩) else none)
    have hW_eq : ∀ ω, Wfine ω = projW (projR ω) := fun ω => by
      refine Prod.ext (funext fun j => ?_) (Prod.ext rfl (funext fun j => ?_))
      · dsimp only [Wfine, maskVec, projW, projR]
        by_cases hj : j.1 < i.1 <;> simp [hj]
      · dsimp only [Wfine, maskDU, projW, projR, corrU]
        by_cases hj : j ≠ i
        · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte, ↓reduceDIte]
          by_cases hs : side
          · simp only [hs, ↓reduceIte, sideVec, otherVec]
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, sideVec, otherVec]
            cases ω.1.2 j <;> rfl
        · simp [hj]
    have hB_eq : ∀ ω, Bcoarse ω = projB (projR ω) := fun ω => by
      refine Prod.ext (funext fun j => ?_) (Prod.ext rfl (funext fun j => ?_))
      · dsimp only [Bcoarse, maskVec, projB, projR]
        by_cases hj : j ∈ S ∧ j.1 < i.1 <;> simp [hj]
      · dsimp only [Bcoarse, maskDU, projB, projR, corrU]
        by_cases hj : j ∉ S
        · simp only [hj, not_false_eq_true, ↓reduceIte, ↓reduceDIte]
          by_cases hs : side
          · simp only [hs, ↓reduceIte, sideVec, otherVec]
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, sideVec, otherVec]
            cases ω.1.2 j <;> rfl
        · simp [hj]
    have hB_Y : ∀ r₀, projB r₀ = projB (projR ω₀) → r₀.2.1 i = otherVec side ω₀ i := fun r₀ hB => by
      have h2 := congrFun (congrArg (fun p => p.2.1) hB) i
      simp only [projB, maskVec, hi, ↓reduceIte, Option.some.injEq, projR] at h2
      exact h2
    have e1 : probEvent D (fun ω => fA ω = fA ω₀ ∧ Wfine ω = Wfine ω₀ ∧ Bcoarse ω = Bcoarse ω₀) =
        (∑ xᵢ : Fin 4, if xᵢ = fA ω₀ then fibP xᵢ (otherVec side ω₀ i) else 0) *
        (∑ r₀ : Rest, if projW r₀ = projW (projR ω₀) ∧ projB r₀ = projB (projR ω₀) then
          restP r₀ else 0) := by
      have hc : probEvent D (fun ω => fA ω = fA ω₀ ∧ Wfine ω = Wfine ω₀ ∧ Bcoarse ω = Bcoarse ω₀) =
          probEvent D (fun ω => (sideVec side ω i = fA ω₀) ∧
            (projW (projR ω) = projW (projR ω₀) ∧ projB (projR ω) = projB (projR ω₀))) := by
        unfold probEvent; refine Finset.sum_congr rfl fun ω _ => by simp [fA, hW_eq, hB_eq]
      rw [hc]
      convert hD_fact (fun xᵢ => xᵢ = fA ω₀)
        (fun r₀ => projW r₀ = projW (projR ω₀) ∧ projB r₀ = projB (projR ω₀)) (fun r₀ h => hB_Y r₀ h.2)
    have e2 : probEvent D (fun ω => Bcoarse ω = Bcoarse ω₀) =
        (∑ xᵢ : Fin 4, if True then fibP xᵢ (otherVec side ω₀ i) else 0) *
        (∑ r₀ : Rest, if projB r₀ = projB (projR ω₀) then restP r₀ else 0) := by
      have hc : probEvent D (fun ω => Bcoarse ω = Bcoarse ω₀) =
          probEvent D (fun ω => True ∧ projB (projR ω) = projB (projR ω₀)) := by
        unfold probEvent; refine Finset.sum_congr rfl fun ω _ => by simp [hB_eq]
      rw [hc]
      exact hD_fact (fun _ => True) (fun r₀ => projB r₀ = projB (projR ω₀)) hB_Y
    have e3 : probEvent D (fun ω => fA ω = fA ω₀ ∧ Bcoarse ω = Bcoarse ω₀) =
        (∑ xᵢ : Fin 4, if xᵢ = fA ω₀ then fibP xᵢ (otherVec side ω₀ i) else 0) *
        (∑ r₀ : Rest, if projB r₀ = projB (projR ω₀) then restP r₀ else 0) := by
      have hc : probEvent D (fun ω => fA ω = fA ω₀ ∧ Bcoarse ω = Bcoarse ω₀) =
          probEvent D (fun ω => (sideVec side ω i = fA ω₀) ∧ projB (projR ω) = projB (projR ω₀)) := by
        unfold probEvent; refine Finset.sum_congr rfl fun ω _ => by simp [fA, hB_eq]
      rw [hc]
      exact hD_fact (fun xᵢ => xᵢ = fA ω₀) (fun r₀ => projB r₀ = projB (projR ω₀)) hB_Y
    have e4 : probEvent D (fun ω => Wfine ω = Wfine ω₀ ∧ Bcoarse ω = Bcoarse ω₀) =
        (∑ xᵢ : Fin 4, if True then fibP xᵢ (otherVec side ω₀ i) else 0) *
        (∑ r₀ : Rest, if projW r₀ = projW (projR ω₀) ∧ projB r₀ = projB (projR ω₀) then
          restP r₀ else 0) := by
      have hc : probEvent D (fun ω => Wfine ω = Wfine ω₀ ∧ Bcoarse ω = Bcoarse ω₀) =
          probEvent D (fun ω => True ∧
            (projW (projR ω) = projW (projR ω₀) ∧ projB (projR ω) = projB (projR ω₀))) := by
        unfold probEvent; refine Finset.sum_congr rfl fun ω _ => by simp [hW_eq, hB_eq]
      rw [hc]
      convert hD_fact (fun _ => True)
        (fun r₀ => projW r₀ = projW (projR ω₀) ∧ projB r₀ = projB (projR ω₀)) (fun r₀ h => hB_Y r₀ h.2)
    have hmul := congrArg₂ (· * ·) e1 e2
    have hmul2 := congrArg₂ (· * ·) e3 e4
    have hring : ∀ s1 s2 s3 s4 : ℝ, (s1 * s2) * (s3 * s4) = (s1 * s4) * (s3 * s2) := fun _ _ _ _ => by
      ring
    convert (hmul.trans ((hring _ _ _ _).trans hmul2.symm))
  have hadd := condMI_add_cond D fA (fun ω => ω.2) Bcoarse Wfine hind
  exact le_trans hadd (le_of_eq hadd_eq.symm)

-- Prefix telescope summing `I(sideVec i : τ | sideVec_{S ∩ <i}, otherVec_S, (DU)_{S^c})` over `S ∩ <m`.
private theorem corrDist_block_chain_sum {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (r : P.PubCoin) (z : Assignment n) (side : Bool) (S : Finset (Fin n)) :
    ∀ (m : Nat) (_hm : m ≤ n),
      (∑ i ∈ Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < m,
        condMI (corrDist P r z) (fun ω => sideVec side ω i) (fun ω => ω.2)
          (fun ω => (maskVec (fun j => j ∈ S ∧ j.1 < i.1) (sideVec side ω),
            maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω))) =
      condMI (corrDist P r z)
        (fun ω => maskVec (fun j => j ∈ S ∧ j.1 < m) (sideVec side ω)) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω))
  | 0, _ => by
      classical
      have hemp : (Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < 0) = ∅ := by
        ext i; simp
      rw [hemp, Finset.sum_empty]
      symm
      refine condMI_eq_zero_of_prod _ _ _ _ fun ω₀ _ => ?_
      have hc : ∀ ω : CorrSample n P,
          maskVec (fun j : Fin n => j ∈ S ∧ j.1 < 0) (sideVec side ω) = fun _ => none := fun _ =>
        funext fun _ => by simp [maskVec]
      simp_rw [hc]
      have e1 : probEvent (corrDist P r z)
          (fun ω => True ∧ ω.2 = ω₀.2 ∧
            (maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω) =
            (maskVec (fun j => j ∈ S) (otherVec side ω₀), maskDU (fun j => j ∉ S) ω₀)) =
          probEvent (corrDist P r z)
          (fun ω => ω.2 = ω₀.2 ∧
            (maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω) =
            (maskVec (fun j => j ∈ S) (otherVec side ω₀), maskDU (fun j => j ∉ S) ω₀)) := by
        unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
      have e2 : probEvent (corrDist P r z)
          (fun ω => True ∧
            (maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω) =
            (maskVec (fun j => j ∈ S) (otherVec side ω₀), maskDU (fun j => j ∉ S) ω₀)) =
          probEvent (corrDist P r z)
          (fun ω =>
            (maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω) =
            (maskVec (fun j => j ∈ S) (otherVec side ω₀), maskDU (fun j => j ∉ S) ω₀)) := by
        unfold probEvent; refine Finset.sum_congr rfl fun _ _ => by simp
      rw [e1, e2, mul_comm]
  | m + 1, hm => by
      classical
      let hm0 : m ≤ n := Nat.le_of_succ_le hm
      let gm : Fin n := ⟨m, hm⟩
      let fBase : CorrSample n P →
          (Fin n → Option (Fin 4)) × (Fin n → Option (Bool × Fin 4)) :=
        fun ω => (maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω)
      by_cases hgm : gm ∈ S
      · have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < m + 1) =
            insert gm (Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hiS, hilt⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hilt) with hlt | heq
            · right; exact ⟨hiS, hlt⟩
            · left; exact Fin.ext heq
          · rintro (rfl | ⟨hiS, hlt⟩)
            · exact ⟨hgm, Nat.lt_succ_self _⟩
            · exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
        have hnotmem : gm ∉ Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < m := by
          simp [gm]
        have hsum_split : (∑ i ∈ Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < m + 1,
              condMI (corrDist P r z) (fun ω => sideVec side ω i) (fun ω => ω.2)
                (fun ω => (maskVec (fun j => j ∈ S ∧ j.1 < i.1) (sideVec side ω), fBase ω))) =
            (∑ i ∈ Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < m,
              condMI (corrDist P r z) (fun ω => sideVec side ω i) (fun ω => ω.2)
                (fun ω => (maskVec (fun j => j ∈ S ∧ j.1 < i.1) (sideVec side ω), fBase ω))) +
            condMI (corrDist P r z) (fun ω => sideVec side ω gm) (fun ω => ω.2)
              (fun ω => (maskVec (fun j => j ∈ S ∧ j.1 < gm.1) (sideVec side ω), fBase ω)) := by
          rw [hfilt, Finset.sum_insert hnotmem, add_comm]
        have hih := corrDist_block_chain_sum P r z side S m hm0
        let prefM : CorrSample n P → Fin n → Option (Fin 4) :=
          fun ω => maskVec (fun j => j ∈ S ∧ j.1 < m) (sideVec side ω)
        let prefS : CorrSample n P → Fin n → Option (Fin 4) :=
          fun ω => maskVec (fun j => j ∈ S ∧ j.1 < m + 1) (sideVec side ω)
        have hcongr : condMI (corrDist P r z) prefS (fun ω => ω.2) fBase =
            condMI (corrDist P r z) (fun ω => (prefM ω, sideVec side ω gm))
              (fun ω => ω.2) fBase := by
          refine condMI_congr_iff (corrDist P r z) prefS _ _ _ fBase fBase
            (fun ω₁ ω₂ _ _ => ?_) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
          constructor
          · intro h
            refine Prod.ext (funext fun j => ?_) ?_
            · by_cases hj : j ∈ S ∧ j.1 < m
              · have hc := congrFun h j
                simp only [prefS, prefM, maskVec, hj, Nat.lt_succ_of_lt hj.2, ↓reduceIte,
                  true_and] at hc ⊢
                exact hc
              · simp [prefM, maskVec, hj]
            · have hc := congrFun h gm
              simp only [prefS, gm, maskVec, hgm, Nat.lt_succ_self, and_self, ↓reduceIte] at hc
              exact Option.some.inj hc
          · intro h
            have hM := congrArg Prod.fst h
            have hg := congrArg Prod.snd h
            funext j
            by_cases hj : j ∈ S ∧ j.1 < m + 1
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj.2) with hlt | heq
              · have hc := congrFun hM j
                simp only [prefS, prefM, maskVec, hj.1, hlt, Nat.lt_succ_of_lt hlt, and_self,
                  ↓reduceIte] at hc ⊢
                exact hc
              · have hjg : j = gm := Fin.ext heq
                subst hjg
                simp only [prefS, maskVec, hgm, gm, Nat.lt_succ_self, and_self, ↓reduceIte]
                exact congrArg some hg
            · simp only [prefS, maskVec, hj, ↓reduceIte]
        have hchain := condMI_chainRule (corrDist P r z) prefM (fun ω => sideVec side ω gm)
          (fun ω => ω.2) fBase
        linarith [hsum_split, hih, hcongr, hchain]
      · have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < m + 1) =
            Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < m := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hiS, hlt⟩ => ⟨hiS, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) ?_⟩,
            fun ⟨hiS, hlt⟩ => ⟨hiS, Nat.lt_succ_of_lt hlt⟩⟩
          intro heq
          exact hgm ((show gm = i from Fin.ext heq.symm) ▸ hiS)
        have hcongr_mask : ∀ ω : CorrSample n P,
            maskVec (fun j => j ∈ S ∧ j.1 < m + 1) (sideVec side ω) =
              maskVec (fun j => j ∈ S ∧ j.1 < m) (sideVec side ω) := fun ω => funext fun j => by
          by_cases hjS : j ∈ S
          · have hjne : j.1 ≠ m := fun heq => hgm ((show gm = j from Fin.ext heq.symm) ▸ hjS)
            have hcond : (j ∈ S ∧ j.1 < m + 1) ↔ (j ∈ S ∧ j.1 < m) := ⟨fun h => ⟨h.1, by omega⟩,
              fun h => ⟨h.1, by omega⟩⟩
            simp only [maskVec, hcond]
          · simp [maskVec, hjS]
        have hcongr : condMI (corrDist P r z)
            (fun ω => maskVec (fun j => j ∈ S ∧ j.1 < m + 1) (sideVec side ω))
            (fun ω => ω.2) fBase =
            condMI (corrDist P r z)
            (fun ω => maskVec (fun j => j ∈ S ∧ j.1 < m) (sideVec side ω))
            (fun ω => ω.2) fBase :=
          condMI_congr_iff _ _ _ _ _ _ _
            (fun ω₁ ω₂ _ _ => by simp [hcongr_mask])
            (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
        rw [hfilt, hcongr]
        exact corrDist_block_chain_sum P r z side S m hm0

/-- **ABDK21 Block Information Inequality (`abdk21_block_sum_ge`):**
for any subset `S : Finset (Fin n)` and seed `r`,
`(1 / 2) * (I(X_S : τ | Y_S, (DU)_{S^c}) + I(Y_S : τ | X_S, (DU)_{S^c})) ≤ ∑ i ∈ S, qPrimeCoord P r z i`. -/
theorem abdk21_block_sum_ge {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (r : P.PubCoin) (z : Assignment n) (S : Finset (Fin n)) :
    (1 / 2 : ℝ) *
      (condMI (corrDist P r z) (fun ω => maskVec (fun j => j ∈ S) ω.1.1.1) (fun ω => ω.2)
          (fun ω => (maskVec (fun j => j ∈ S) ω.1.1.2, maskDU (fun j => j ∉ S) ω)) +
       condMI (corrDist P r z) (fun ω => maskVec (fun j => j ∈ S) ω.1.1.2) (fun ω => ω.2)
          (fun ω => (maskVec (fun j => j ∈ S) ω.1.1.1, maskDU (fun j => j ∉ S) ω))) ≤
      ∑ i ∈ S, qPrimeCoord P r z i := by
  classical
  have hside : ∀ side : Bool,
      (1 / 2 : ℝ) *
        condMI (corrDist P r z) (fun ω => maskVec (fun j => j ∈ S) (sideVec side ω))
          (fun ω => ω.2)
          (fun ω => (maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω)) ≤
      ∑ i ∈ S, condMI (corrDist P r z) (fun ω => sideVec side ω i) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j.1 < i.1) (sideVec side ω), otherVec side ω, ω.1.2, corrU ω)) := by
    intro side
    have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ S ∧ i.1 < n) = S := by
      ext i; simp
    have hmask : ∀ ω : CorrSample n P,
        maskVec (fun j => j ∈ S ∧ j.1 < n) (sideVec side ω) =
          maskVec (fun j => j ∈ S) (sideVec side ω) := fun ω => funext fun j => by
      simp [maskVec, j.isLt]
    have hch := corrDist_block_chain_sum P r z side S n le_rfl
    have hcongr : condMI (corrDist P r z)
        (fun ω => maskVec (fun j => j ∈ S ∧ j.1 < n) (sideVec side ω))
        (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω)) =
        condMI (corrDist P r z)
        (fun ω => maskVec (fun j => j ∈ S) (sideVec side ω))
        (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j ∈ S) (otherVec side ω), maskDU (fun j => j ∉ S) ω)) :=
      condMI_congr_iff _ _ _ _ _ _ _
        (fun _ _ _ _ => by simp [hmask]) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    rw [hfilt] at hch
    rw [← hcongr, ← hch, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hdrop := corrDist_drop_side P r z side S i hi
    have hhalf := corrDist_half_side P r z i side
    linarith
  have hX : (1 / 2 : ℝ) *
      condMI (corrDist P r z) (fun ω => maskVec (fun j => j ∈ S) ω.1.1.1) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j ∈ S) ω.1.1.2, maskDU (fun j => j ∉ S) ω)) ≤
      ∑ i ∈ S, condMI (corrDist P r z) (fun ω => ω.1.1.1 i) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j.1 < i.1) ω.1.1.1, ω.1.1.2, ω.1.2, corrU ω)) := hside true
  have hY : (1 / 2 : ℝ) *
      condMI (corrDist P r z) (fun ω => maskVec (fun j => j ∈ S) ω.1.1.2) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j ∈ S) ω.1.1.1, maskDU (fun j => j ∉ S) ω)) ≤
      ∑ i ∈ S, condMI (corrDist P r z) (fun ω => ω.1.1.2 i) (fun ω => ω.2)
        (fun ω => (maskVec (fun j => j.1 < i.1) ω.1.1.2, ω.1.1.1, ω.1.2, corrU ω)) := hside false
  unfold qPrimeCoord
  rw [Finset.sum_add_distrib]
  linarith [hX, hY]

end CorrelationBreakingAndBlockSum

/-! ## Section 4: `Lemma 10` Simulation, Hoeffding `576`-Fold Tail, & `Theorem 13` / `Theorem 1` -/

section Theorem13AndTheorem1

-- Every valid `RandCommProtocol` has at least one weighted deterministic branch.
private theorem randComm_entries_nonempty {X Y O : Type} (P : RandCommProtocol X Y O) :
    0 < P.entries.length := by
  by_contra h0
  have hnil : P.entries = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hs := P.sum_one
  rw [hnil] at hs
  norm_num at hs

-- Partition of probability mass 1 across a Boolean predicate on deterministic branches.
private theorem randComm_expect_split {X Y O : Type} (P : RandCommProtocol X Y O)
    (Q : DetCommProtocol X Y O → Prop) [DecidablePred Q] :
    (P.expect fun π => if Q π then (1 : ℝ) else 0) +
      (P.expect fun π => if Q π then (0 : ℝ) else 1) = 1 := by
  unfold PNP.RandomizedQueryAndCommCore.FinDist.expect
  have hadd : ∀ L : List (ℝ × DetCommProtocol X Y O),
      (L.map fun e => e.1 * if Q e.2 then (1 : ℝ) else 0).sum +
      (L.map fun e => e.1 * if Q e.2 then (0 : ℝ) else 1).sum =
      (L.map Prod.fst).sum := by
    intro L
    induction L with
    | nil => simp
    | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases hq : Q e.2 <;> simp only [hq, ↓reduceIte, mul_one, mul_zero, zero_add] <;>
          linarith
  rw [hadd P.entries, P.sum_one]

/-- Public-coin probability distribution over `Fin P.entries.length` matching `P.entries`. -/
noncomputable def randCommEntriesDist {X Y O : Type} (P : RandCommProtocol X Y O) :
    ProbDist (Fin P.entries.length) where
  p r := P.entries[r].1
  nonneg r := P.nonneg P.entries[r] (List.getElem_mem r.isLt)
  sum_one := by
    rw [← List.sum_ofFn]
    have hmap : List.ofFn (fun r : Fin P.entries.length => P.entries[r].1) =
        P.entries.map Prod.fst := by
      apply List.ext_getElem <;> simp
    rw [hmap, P.sum_one]

/-- Compile a `RandCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) O` (cost `≤ C`) and output
predicate `outPred : O → Bool` into a `2 * C`-bit `PubCoinProtocol 2 (Fin n → Fin 4)`. -/
noncomputable def randCommToBoolPubCoin {n : Nat} {O : Type}
    (P : RandCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) O)
    (C : Nat) (outPred : O → Bool) : PubCoinProtocol 2 (Fin n → Fin 4) where
  C := 2 * C
  PubCoin := Fin P.entries.length
  pubCoinNonempty := ⟨⟨0, randComm_entries_nonempty P⟩⟩
  pubDist := randCommEntriesDist P
  PrivCoin _ := Unit
  coinDist _ := diracProbDist ()
  owner idx := if idx.1 % 2 = 0 then 0 else 1
  step r idx x_in priv prev := (detToPrivCoin P.entries[r].2 C).step idx x_in priv prev
  out r τ := diracProbDist (outPred (detDecode P.entries[r].2 C τ))

/-- Exact expectation match for `randCommToBoolPubCoin` when `P.cost ≤ C`. -/
theorem randCommToBoolPubCoin_evalOut_prob {n : Nat} {O : Type}
    (P : RandCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) O)
    (C : Nat) (hcost : P.cost ≤ C) (outPred : O → Bool)
    (x y : Fin n → Fin 4) (b : Bool) :
    ∑ r : Fin P.entries.length, (randCommEntriesDist P).p r *
      (((randCommToBoolPubCoin P C outPred).fixPub r).evalOutDist ![x, y]).p b =
      P.expect fun π => if outPred (π.eval x y) = b then 1 else 0 := by
  classical
  have hsingle : ∀ r : Fin P.entries.length,
      (((randCommToBoolPubCoin P C outPred).fixPub r).evalOutDist ![x, y]).p b =
        if outPred (P.entries[r].2.eval x y) = b then 1 else 0 := fun r => by
    let Qr := (randCommToBoolPubCoin P C outPred).fixPub r
    change (Qr.evalOutDist ![x, y]).p b = _
    unfold PrivProtocolWithOut.evalOutDist bindProbDist
    have htr : Qr.prot.transcriptDist ![x, y] = (detToPrivCoin P.entries[r].2 C).transcriptDist ![x, y] := rfl
    rw [htr, detToPrivCoin_transcriptDist]
    let τ₀ := (detToPrivCoin P.entries[r].2 C).evalRun ![x, y] (fun _ => ())
    have hτ : detDecode P.entries[r].2 C τ₀ = P.entries[r].2.eval x y :=
      detToPrivCoin_eval_eq P.entries[r].2 C
        (le_trans (P.ccCost_le_cost P.entries[r] (List.getElem_mem r.isLt)) hcost) x y
    change (∑ τ, (diracProbDist τ₀).p τ *
      (diracProbDist (outPred (detDecode P.entries[r].2 C τ))).p b) = _
    rw [Finset.sum_eq_single τ₀]
    · simp only [diracProbDist, ↓reduceIte, one_mul, hτ]
      cases b <;> cases outPred (P.entries[r].2.eval x y) <;> simp
    · intro τ _ hne
      simp [diracProbDist, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hsingle]
  unfold randCommEntriesDist PNP.RandomizedQueryAndCommCore.FinDist.expect
  dsimp only
  rw [← List.sum_ofFn]
  have hmap : List.ofFn (fun r : Fin P.entries.length =>
      P.entries[r].1 * if outPred (P.entries[r].2.eval x y) = b then (1 : ℝ) else 0) =
      P.entries.map fun e => e.1 * if outPred (e.2.eval x y) = b then (1 : ℝ) else 0 := by
    apply List.ext_getElem <;> simp
  rw [hmap]

-- Uniform product-of-`n`-copies equals `unifProbDist (Fin n → α)`.
private theorem iidProbDist_unifProbDist {α : Type*} [Fintype α] [Nonempty α] (n : Nat) :
    iidProbDist α n (unifProbDist α) = unifProbDist (Fin n → α) := by
  ext f
  rw [← prodSeqProbDist_const_eq_iid, prodSeqProbDist_p_eq]
  simp only [unifProbDist, Fintype.card_fun, Nat.cast_pow, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

-- Product of two uniform distributions equals uniform distribution on the product.
private theorem prodProbDist_unifProbDist {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    prodProbDist (unifProbDist α) (unifProbDist β) = unifProbDist (α × β) := by
  ext ⟨a, b⟩
  simp only [prodProbDist, unifProbDist, Fintype.card_prod, Nat.cast_mul, mul_inv]

-- Functoriality of pushforward `mapProbDist` under composition.
private theorem mapProbDist_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (g : β → γ) (f : α → β) (D : ProbDist α) :
    mapProbDist (g ∘ f) D = mapProbDist g (mapProbDist f D) := by
  ext c
  unfold mapProbDist
  dsimp only [Function.comp_apply]
  calc ∑ a : α, (if g (f a) = c then D.p a else 0)
      = ∑ a : α, ∑ b : β, (if f a = b then (if g b = c then D.p a else 0) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (f a)]
        · simp only [↓reduceIte]
        · intro b _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    _ = ∑ b : β, if g b = c then ∑ a : α, (if f a = b then D.p a else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hgb : g b = c <;> simp [hgb]

/-- Public simulation tail randomness `(rRsr, dDU, uDU)` for `singleRunSim`. -/
abbrev SimPubTail (n : Nat) : Type := (Fin n → Bool × Fin 4) × Assignment n × (Fin n → Fin 4)

/-- Uniform product distribution on `SimPubTail n`. -/
noncomputable def simPubTailDist (n : Nat) : ProbDist (SimPubTail n) :=
  prodProbDist (iidProbDist (Bool × Fin 4) n (unifProbDist (Bool × Fin 4)))
    (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Fin n → Fin 4)))

private theorem simPubTailDist_eq_unif (n : Nat) :
    simPubTailDist n = unifProbDist (SimPubTail n) := by
  unfold simPubTailDist
  rw [iidProbDist_unifProbDist, prodProbDist_unifProbDist, prodProbDist_unifProbDist]

/-- Simulated Alice vector `X ∈ Fin n → Fin 4` in `singleRunSim`. -/
noncomputable def simX {n : Nat} (S : Finset (Fin n)) (sBase zTarget : Assignment n)
    (a : Fin 4) (rTail : SimPubTail n) (cA : Assignment n) : Fin n → Fin 4 :=
  fun i => if i ∈ S then lemma10A ver4Gadget sBase a rTail.1 i
    else if rTail.2.1 i then cond4 (zTarget i) (rTail.2.2 i) (cA i) else rTail.2.2 i

/-- Simulated Bob vector `Y ∈ Fin n → Fin 4` in `singleRunSim`. -/
noncomputable def simY {n : Nat} (S : Finset (Fin n)) (zTarget : Assignment n)
    (b : Fin 4) (rTail : SimPubTail n) (cB : Assignment n) : Fin n → Fin 4 :=
  fun i => if i ∈ S then lemma10B ver4Gadget n b rTail.1 i
    else if rTail.2.1 i then rTail.2.2 i else cond4 (zTarget i) (rTail.2.2 i) (cB i)

/-- **ABDK21 Zero-Communication `Lemma 10` + `(D, U)` Simulator (`singleRunSim`):**
simulates `P : PubCoinProtocol 2 (Fin n → Fin 4)` on gadget inputs `(a, b) : Fin 4 × Fin 4`
at communication cost `P.C`. -/
noncomputable def singleRunSim {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (S : Finset (Fin n)) (sBase zTarget : Assignment n) : PubCoinProtocol 2 (Fin 4) where
  C := P.C
  PubCoin := P.PubCoin × SimPubTail n
  pubDist := prodProbDist P.pubDist (simPubTailDist n)
  PrivCoin i := P.PrivCoin i × Assignment n
  coinDist i := prodProbDist (P.coinDist i) (unifProbDist (Assignment n))
  owner := P.owner
  step rPub idx x_in priv pre :=
    if P.owner idx = 0 then
      P.step rPub.1 idx (simX S sBase zTarget x_in rPub.2 priv.2) priv.1 pre
    else
      P.step rPub.1 idx (simY S zTarget x_in rPub.2 priv.2) priv.1 pre
  out rPub τ := P.out rPub.1 τ

-- Dependent private-coin reindexing equivalence `(∀ i : Fin 2, P.PrivCoin i × Assignment n) ≃ ...`.
private def simPrivCoinEquiv {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4)) :
    (∀ i : Fin 2, P.PrivCoin i × Assignment n) ≃
      (∀ i : Fin 2, P.PrivCoin i) × (Assignment n × Assignment n) where
  toFun r := (fun i => (r i).1, ((r 0).2, (r 1).2))
  invFun p i := (p.1 i, if i = 0 then p.2.1 else p.2.2)
  left_inv r := funext fun i => by fin_cases i <;> rfl
  right_inv p := Prod.ext rfl rfl

private theorem simPrivCoinEquiv_p {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (rPriv : ∀ i : Fin 2, P.PrivCoin i) (cA cB : Assignment n) :
    (piProbDist (fun i : Fin 2 => P.PrivCoin i × Assignment n)
      (fun i => prodProbDist (P.coinDist i) (unifProbDist (Assignment n)))).p
        ((simPrivCoinEquiv P).symm (rPriv, (cA, cB))) =
      (piProbDist P.PrivCoin P.coinDist).p rPriv *
        ((unifProbDist (Assignment n)).p cA * (unifProbDist (Assignment n)).p cB) := by
  unfold piProbDist prodProbDist simPrivCoinEquiv
  simp only [Equiv.coe_fn_symm_mk, Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_ne_self]
  ring

-- Exact transcript identity between `singleRunSim` and `P` on simulated vectors.
private theorem singleRunSim_evalRun_eq {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (S : Finset (Fin n)) (sBase zTarget : Assignment n)
    (rP : P.PubCoin) (rTail : SimPubTail n) (a b : Fin 4)
    (rPriv : ∀ i : Fin 2, P.PrivCoin i) (cA cB : Assignment n) :
    ((singleRunSim P S sBase zTarget).fixPub (rP, rTail)).prot.evalRun ![a, b]
        ((simPrivCoinEquiv P).symm (rPriv, (cA, cB))) =
      (P.fixPub rP).prot.evalRun
        ![simX S sBase zTarget a rTail cA, simY S zTarget b rTail cB] rPriv := by
  let Sprot := ((singleRunSim P S sBase zTarget).fixPub (rP, rTail)).prot
  let Pprot := (P.fixPub rP).prot
  let rSim := (simPrivCoinEquiv P).symm (rPriv, (cA, cB))
  let xSim := simX S sBase zTarget a rTail cA
  let ySim := simY S zTarget b rTail cB
  have hpre : ∀ (m : Nat) (hm : m ≤ P.C),
      Sprot.evalPrefix ![a, b] rSim m hm = Pprot.evalPrefix ![xSim, ySim] rPriv m hm := by
    intro m
    induction m with
    | zero => intro _; funext j; exact Fin.elim0 j
    | succ m ih =>
        intro hm
        have hm0 : m ≤ P.C := Nat.le_of_succ_le hm
        have hprev := ih hm0
        dsimp only [PrivCoinProtocol.evalPrefix]
        rw [hprev]
        congr 1
        generalize Pprot.evalPrefix ![xSim, ySim] rPriv m hm0 = pref
        dsimp only [Sprot, Pprot, PubCoinProtocol.fixPub, singleRunSim, rSim]
        have hsym : ∀ i : Fin 2,
            (simPrivCoinEquiv P).symm (rPriv, cA, cB) i = (rPriv i, if i = 0 then cA else cB) :=
          fun _ => rfl
        rw [hsym (P.owner ⟨m, hm⟩)]
        by_cases hif : P.owner ⟨m, hm⟩ = 0
        · simp only [hif, ↓reduceIte]
          rfl
        · have hne0 : (P.owner ⟨m, hm⟩).1 ≠ 0 := fun hz => hif (Fin.ext hz)
          have h1 : P.owner ⟨m, hm⟩ = 1 := Fin.ext (by omega)
          have hb : ![a, b] (P.owner ⟨m, hm⟩) = b := by rw [h1]; rfl
          have hy : ![xSim, ySim] (P.owner ⟨m, hm⟩) = ySim := by rw [h1]; rfl
          simp only [hif, ↓reduceIte]
          rw [hb, hy]
  exact hpre P.C le_rfl

-- Single-coordinate simulation randomness and sampler `(X_i, Y_i, D_i)`.
private abbrev SimCoordRand : Type := (Bool × Fin 4) × Bool × Fin 4 × Bool × Bool

private def simCoordMap {n : Nat} (S : Finset (Fin n)) (sBase zTarget : Assignment n)
    (a b : Fin 4) (i : Fin n) (c : SimCoordRand) : (Fin 4 × Fin 4) × Bool :=
  let s := c.1
  let d := c.2.1
  let u := c.2.2.1
  let c0 := c.2.2.2.1
  let c1 := c.2.2.2.2
  let x := if i ∈ S then (if sBase i then flipA4 (rsrA4 s a) else rsrA4 s a)
    else if d then cond4 (zTarget i) u c0 else u
  let y := if i ∈ S then rsrB4 s b
    else if d then u else cond4 (zTarget i) u c1
  ((x, y), d)

-- Coordinatewise pushforward of `unifProbDist SimCoordRand` under `simCoordMap`.
private theorem mapProbDist_simCoordMap {n : Nat} (S : Finset (Fin n)) (sBase zTarget : Assignment n)
    (a b : Fin 4) (i : Fin n) :
    mapProbDist (simCoordMap S sBase zTarget a b i) (unifProbDist SimCoordRand) =
      prodProbDist
        (unifFiber ver4 (if i ∈ S then (if ver4 a b then !sBase i else sBase i) else zTarget i)
          (ver4_fiber_nonempty _))
        (unifProbDist Bool) := by
  classical
  have hpr : unifProbDist SimCoordRand =
      prodProbDist (unifProbDist (Bool × Fin 4))
        (prodProbDist (unifProbDist Bool)
          (prodProbDist (unifProbDist (Fin 4))
            (prodProbDist (unifProbDist Bool) (unifProbDist Bool)))) := by
    simp only [prodProbDist_unifProbDist]
  have hpeel : ∀ (f : SimCoordRand → ℝ),
      (∑ c : SimCoordRand, f c) =
        ∑ s : Bool × Fin 4, ∑ d : Bool, ∑ u : Fin 4, ∑ c0 : Bool, ∑ c1 : Bool,
          f (s, d, u, c0, c1) := fun f => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_prod_type]
  ext ⟨⟨x₀, y₀⟩, d₀⟩
  rw [hpr]
  unfold mapProbDist prodProbDist
  dsimp only
  rw [hpeel]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, simCoordMap]
    have hsum : ∀ s : Bool × Fin 4, ∀ d : Bool,
        ∑ u : Fin 4, ∑ c0 : Bool, ∑ c1 : Bool,
          (if ((if sBase i then flipA4 (rsrA4 s a) else rsrA4 s a, rsrB4 s b), d) =
              ((x₀, y₀), d₀) then
            (unifProbDist (Bool × Fin 4)).p s * ((unifProbDist Bool).p d *
              ((unifProbDist (Fin 4)).p u * ((unifProbDist Bool).p c0 * (unifProbDist Bool).p c1)))
          else 0) =
        (if (if sBase i then flipA4 (rsrA4 s a) else rsrA4 s a, rsrB4 s b) = (x₀, y₀) then
          (unifProbDist (Bool × Fin 4)).p s else 0) *
          (if d = d₀ then (unifProbDist Bool).p d else 0) := by
      intro s d
      by_cases hp : (if sBase i then flipA4 (rsrA4 s a) else rsrA4 s a, rsrB4 s b) = (x₀, y₀) ∧
          d = d₀
      · simp only [hp.1, hp.2, ↓reduceIte]
        simp only [← Finset.mul_sum, (unifProbDist Bool).sum_one, (unifProbDist (Fin 4)).sum_one,
          mul_one]
      · have hne : ((if sBase i then flipA4 (rsrA4 s a) else rsrA4 s a, rsrB4 s b), d) ≠
            ((x₀, y₀), d₀) := fun h => hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        simp only [hne, ↓reduceIte, Finset.sum_const_zero]
        rcases not_and_or.mp hp with h | h <;> simp [h]
    simp_rw [hsum]
    rw [← (Finset.sum_mul_sum _ _ _ _)]
    have hD : (∑ d : Bool, if d = d₀ then (unifProbDist Bool).p d else 0) =
        (unifProbDist Bool).p d₀ := by
      rw [Finset.sum_eq_single d₀]
      · simp only [↓reduceIte]
      · intro d _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hD]
    congr 1
    have hrsr : mapProbDist (fun s : Bool × Fin 4 => (rsrA4 s a, rsrB4 s b))
        (unifProbDist (Bool × Fin 4)) = unifFiber ver4 (ver4 a b) (ver4_fiber_nonempty _) :=
      ver4Gadget.rsr_uniform a b
    by_cases hsi : sBase i
    · simp only [hsi, ↓reduceIte]
      have hfl : mapProbDist (fun p : Fin 4 × Fin 4 => (flipA4 p.1, p.2))
          (unifFiber ver4 (ver4 a b) (ver4_fiber_nonempty _)) =
          unifFiber ver4 (!ver4 a b) (ver4_fiber_nonempty _) :=
        map_flipA_unifFiber ver4Gadget (ver4 a b)
      rw [← hrsr, ← mapProbDist_comp] at hfl
      have hcast : (!ver4 a b) = (if ver4 a b then false else true) := by cases ver4 a b <;> rfl
      rw [hcast] at hfl
      exact congrFun (congrArg ProbDist.p hfl) (x₀, y₀)
    · simp only [hsi, Bool.false_eq_true, ↓reduceIte]
      have huf : unifFiber ver4 (ver4 a b) (ver4_fiber_nonempty _) =
          unifFiber ver4 (if ver4 a b then !false else false) (ver4_fiber_nonempty _) := by
        cases ver4 a b <;> rfl
      rw [← huf]
      exact congrFun (congrArg ProbDist.p hrsr) (x₀, y₀)
  · simp only [hi, ↓reduceIte, simCoordMap]
    have hfactor : ∀ s : Bool × Fin 4,
        (∑ d : Bool, ∑ u : Fin 4, ∑ c0 : Bool, ∑ c1 : Bool,
          if ((if d then cond4 (zTarget i) u c0 else u,
               if d then u else cond4 (zTarget i) u c1), d) = ((x₀, y₀), d₀) then
            (unifProbDist (Bool × Fin 4)).p s * ((unifProbDist Bool).p d *
              ((unifProbDist (Fin 4)).p u * ((unifProbDist Bool).p c0 * (unifProbDist Bool).p c1)))
          else 0) =
        (unifProbDist (Bool × Fin 4)).p s *
          ∑ d : Bool, ∑ u : Fin 4, ∑ c0 : Bool, ∑ c1 : Bool,
            if ((if d then cond4 (zTarget i) u c0 else u,
                 if d then u else cond4 (zTarget i) u c1), d) = ((x₀, y₀), d₀) then
              (unifProbDist Bool).p d *
                ((unifProbDist (Fin 4)).p u * ((unifProbDist Bool).p c0 * (unifProbDist Bool).p c1))
            else 0 := fun s => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c1 _ => by
        by_cases hq : ((if d then cond4 (zTarget i) u c0 else u,
            if d then u else cond4 (zTarget i) u c1), d) = ((x₀, y₀), d₀)
        · simp only [hq, ↓reduceIte]
        · simp only [hq, ↓reduceIte, mul_zero]
    simp_rw [hfactor]
    rw [← Finset.sum_mul, (unifProbDist (Bool × Fin 4)).sum_one, one_mul]
    rw [Finset.sum_eq_single d₀]
    · cases d₀
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have huc1 : ∑ u : Fin 4, ∑ c0 : Bool, ∑ c1 : Bool,
            (if ((u, cond4 (zTarget i) u c1), false) = ((x₀, y₀), false) then
              (unifProbDist Bool).p false *
                ((unifProbDist (Fin 4)).p u * ((unifProbDist Bool).p c0 * (unifProbDist Bool).p c1))
            else 0) =
            (unifProbDist Bool).p false *
              (mapProbDist (fun uc : Fin 4 × Bool => (uc.1, cond4 (zTarget i) uc.1 uc.2))
                (prodProbDist (unifProbDist (Fin 4)) (unifProbDist Bool))).p (x₀, y₀) := by
          unfold mapProbDist prodProbDist
          dsimp only
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hc0 : (∑ c0 : Bool, ∑ c1 : Bool,
              if ((u, cond4 (zTarget i) u c1), false) = ((x₀, y₀), false) then
                (unifProbDist Bool).p false *
                  ((unifProbDist (Fin 4)).p u * ((unifProbDist Bool).p c0 * (unifProbDist Bool).p c1))
              else 0) =
              (∑ c0 : Bool, (unifProbDist Bool).p c0) *
                ∑ c1 : Bool, (if (u, cond4 (zTarget i) u c1) = (x₀, y₀) then
                  (unifProbDist Bool).p false * ((unifProbDist (Fin 4)).p u * (unifProbDist Bool).p c1)
                else 0) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c0 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c1 _ => by
              by_cases hc : (u, cond4 (zTarget i) u c1) = (x₀, y₀)
              · simp only [hc, ↓reduceIte]; ring
              · have hcp : ((u, cond4 (zTarget i) u c1), false) ≠ ((x₀, y₀), false) :=
                  fun h => hc (congrArg Prod.fst h)
                simp only [hc, hcp, ↓reduceIte, mul_zero]
          rw [hc0, (unifProbDist Bool).sum_one, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c1 _ => by
            by_cases hc : (u, cond4 (zTarget i) u c1) = (x₀, y₀) <;>
              simp only [hc, ↓reduceIte, mul_zero]
        rw [huc1, unif_cond4_pair_right (zTarget i)]
        ring
      · simp only [↓reduceIte]
        have huc0 : ∑ u : Fin 4, ∑ c0 : Bool, ∑ c1 : Bool,
            (if ((cond4 (zTarget i) u c0, u), true) = ((x₀, y₀), true) then
              (unifProbDist Bool).p true *
                ((unifProbDist (Fin 4)).p u * ((unifProbDist Bool).p c0 * (unifProbDist Bool).p c1))
            else 0) =
            (unifProbDist Bool).p true *
              (mapProbDist (fun uc : Fin 4 × Bool => (cond4 (zTarget i) uc.1 uc.2, uc.1))
                (prodProbDist (unifProbDist (Fin 4)) (unifProbDist Bool))).p (x₀, y₀) := by
          unfold mapProbDist prodProbDist
          dsimp only
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hc0 : (∑ c0 : Bool, ∑ c1 : Bool,
              if ((cond4 (zTarget i) u c0, u), true) = ((x₀, y₀), true) then
                (unifProbDist Bool).p true *
                  ((unifProbDist (Fin 4)).p u * ((unifProbDist Bool).p c0 * (unifProbDist Bool).p c1))
              else 0) =
              ∑ c0 : Bool, (∑ c1 : Bool, (unifProbDist Bool).p c1) *
                (if (cond4 (zTarget i) u c0, u) = (x₀, y₀) then
                  (unifProbDist Bool).p true * ((unifProbDist (Fin 4)).p u * (unifProbDist Bool).p c0)
                else 0) := by
            refine Finset.sum_congr rfl fun c0 _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c1 _ => by
              by_cases hc : (cond4 (zTarget i) u c0, u) = (x₀, y₀)
              · simp only [hc, ↓reduceIte]; ring
              · have hcp : ((cond4 (zTarget i) u c0, u), true) ≠ ((x₀, y₀), true) :=
                  fun h => hc (congrArg Prod.fst h)
                simp only [hc, hcp, ↓reduceIte, mul_zero]
          rw [hc0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c0 _ => ?_
          rw [(unifProbDist Bool).sum_one, one_mul]
          by_cases hc : (cond4 (zTarget i) u c0, u) = (x₀, y₀) <;>
            simp only [hc, ↓reduceIte, mul_zero]
        rw [huc0, unif_cond4_pair_left (zTarget i)]
        ring
    · intro d _ hne
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      have hnp : ∀ p : Fin 4 × Fin 4, (p, d) ≠ ((x₀, y₀), d₀) := fun p h =>
        hne (congrArg Prod.snd h)
      simp [hnp]
    · intro hm; exact absurd (Finset.mem_univ _) hm

-- Pushforward of `simPubTailDist × Unif × Unif` to `((X, Y), D)` equals `unifProdFiber × Unif`.
private theorem simTail_pushforward_xyd {n : Nat} (S : Finset (Fin n)) (sBase zTarget : Assignment n)
    (a b : Fin 4) :
    mapProbDist (fun ρ : SimPubTail n × Assignment n × Assignment n =>
        ((simX S sBase zTarget a ρ.1 ρ.2.1, simY S zTarget b ρ.1 ρ.2.2), ρ.1.2.1))
        (prodProbDist (simPubTailDist n)
          (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))) =
      prodProbDist
        (unifProdFiber ver4 ver4_fiber_nonempty
          (fun i => if i ∈ S then (if ver4 a b then !sBase i else sBase i) else zTarget i))
        (unifProbDist (Assignment n)) := by
  classical
  let eTail : (SimPubTail n × Assignment n × Assignment n) ≃ (Fin n → SimCoordRand) :=
    { toFun := fun ρ i => (ρ.1.1 i, ρ.1.2.1 i, ρ.1.2.2 i, ρ.2.1 i, ρ.2.2 i)
      invFun := fun f =>
        ((fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2.1),
         (fun i => (f i).2.2.2.1, fun i => (f i).2.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hdist : prodProbDist (simPubTailDist n)
      (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n))) =
      unifProbDist (SimPubTail n × Assignment n × Assignment n) := by
    rw [simPubTailDist_eq_unif, prodProbDist_unifProbDist, prodProbDist_unifProbDist]
  let zOut : Assignment n :=
    fun i => if i ∈ S then (if ver4 a b then !sBase i else sBase i) else zTarget i
  ext ⟨⟨x₀, y₀⟩, d₀⟩
  have hmap_lhs : (mapProbDist (fun ρ : SimPubTail n × Assignment n × Assignment n =>
        ((simX S sBase zTarget a ρ.1 ρ.2.1, simY S zTarget b ρ.1 ρ.2.2), ρ.1.2.1))
        (unifProbDist (SimPubTail n × Assignment n × Assignment n))).p ((x₀, y₀), d₀) =
      ∑ f : Fin n → SimCoordRand,
        (if (fun i => simCoordMap S sBase zTarget a b i (f i)) =
            (fun i => ((x₀ i, y₀ i), d₀ i)) then
          ∏ i : Fin n, (unifProbDist SimCoordRand).p (f i) else 0) := by
    have hun : mapProbDist (⇑eTail.symm) (unifProbDist (Fin n → SimCoordRand)) =
        unifProbDist (SimPubTail n × Assignment n × Assignment n) := mapProbDist_unif_equiv eTail.symm
    rw [← hun, ← mapProbDist_comp]
    unfold mapProbDist
    dsimp only [Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hp : (unifProbDist (Fin n → SimCoordRand)).p f =
        ∏ i : Fin n, (unifProbDist SimCoordRand).p (f i) := by
      rw [← iidProbDist_unifProbDist (α := SimCoordRand) n, ← prodSeqProbDist_const_eq_iid,
        prodSeqProbDist_p_eq]
    have hcond : (((simX S sBase zTarget a (eTail.symm f).1 (eTail.symm f).2.1,
          simY S zTarget b (eTail.symm f).1 (eTail.symm f).2.2),
          (eTail.symm f).1.2.1) = ((x₀, y₀), d₀)) ↔
        (fun i => simCoordMap S sBase zTarget a b i (f i)) = (fun i => ((x₀ i, y₀ i), d₀ i)) := by
      constructor
      · intro h
        funext i
        exact Prod.ext (Prod.ext (congrFun (congrArg (fun p => p.1.1) h) i)
          (congrFun (congrArg (fun p => p.1.2) h) i)) (congrFun (congrArg Prod.snd h) i)
      · intro h
        refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun i => ?_)
        · exact congrArg (fun p => p.1.1) (congrFun h i)
        · exact congrArg (fun p => p.1.2) (congrFun h i)
        · exact congrArg Prod.snd (congrFun h i)
    rw [hp]
    by_cases hc : ((simX S sBase zTarget a (eTail.symm f).1 (eTail.symm f).2.1,
        simY S zTarget b (eTail.symm f).1 (eTail.symm f).2.2),
        (eTail.symm f).1.2.1) = ((x₀, y₀), d₀)
    · have hc' := hcond.mp hc
      simp only [hc, hc', ↓reduceIte]
    · have hc' : (fun i => simCoordMap S sBase zTarget a b i (f i)) ≠
          (fun i => ((x₀ i, y₀ i), d₀ i)) := fun h => hc (hcond.mpr h)
      simp only [hc, hc', ↓reduceIte]
  rw [hdist, hmap_lhs]
  have hprod_sum : (∑ f : Fin n → SimCoordRand,
      if (fun i => simCoordMap S sBase zTarget a b i (f i)) = (fun i => ((x₀ i, y₀ i), d₀ i)) then
        ∏ i : Fin n, (unifProbDist SimCoordRand).p (f i) else 0) =
      ∏ i : Fin n, ∑ c : SimCoordRand,
        if simCoordMap S sBase zTarget a b i c = ((x₀ i, y₀ i), d₀ i) then
          (unifProbDist SimCoordRand).p c else 0 := by
    have hite : ∀ f : Fin n → SimCoordRand,
        (if (fun i => simCoordMap S sBase zTarget a b i (f i)) = (fun i => ((x₀ i, y₀ i), d₀ i)) then
          ∏ i : Fin n, (unifProbDist SimCoordRand).p (f i) else 0) =
        ∏ i : Fin n, if simCoordMap S sBase zTarget a b i (f i) = ((x₀ i, y₀ i), d₀ i) then
          (unifProbDist SimCoordRand).p (f i) else 0 := by
      intro f
      by_cases h : (fun i => simCoordMap S sBase zTarget a b i (f i)) = (fun i => ((x₀ i, y₀ i), d₀ i))
      · simp only [h, ↓reduceIte]
        refine Finset.prod_congr rfl fun i _ => by simp only [congrFun h i, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        have hex : ∃ i, simCoordMap S sBase zTarget a b i (f i) ≠ ((x₀ i, y₀ i), d₀ i) := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp_rw [hite]
    exact (Fintype.prod_sum fun i c =>
      if simCoordMap S sBase zTarget a b i c = ((x₀ i, y₀ i), d₀ i) then
        (unifProbDist SimCoordRand).p c else 0).symm
  rw [hprod_sum]
  have hcoord : ∀ i : Fin n,
      (∑ c : SimCoordRand,
        if simCoordMap S sBase zTarget a b i c = ((x₀ i, y₀ i), d₀ i) then
          (unifProbDist SimCoordRand).p c else 0) =
        (unifFiber ver4 (zOut i) (ver4_fiber_nonempty _)).p (x₀ i, y₀ i) *
          (unifProbDist Bool).p (d₀ i) := fun i =>
    congrFun (congrArg ProbDist.p (mapProbDist_simCoordMap S sBase zTarget a b i)) ((x₀ i, y₀ i), d₀ i)
  simp_rw [hcoord, Finset.prod_mul_distrib]
  unfold prodProbDist
  dsimp only [zOut]
  congr 1
  · rw [unifProdFiber_p]
  · rw [← iidProbDist_unifProbDist (α := Bool) n, ← prodSeqProbDist_const_eq_iid,
      prodSeqProbDist_p_eq]

-- Flatten public-coin sum over `singleRunSim`.
private theorem singleRunSim_pubSum {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (S : Finset (Fin n)) (sBase zTarget : Assignment n)
    (f : P.PubCoin × SimPubTail n → ℝ) :
    (∑ rPub : (singleRunSim P S sBase zTarget).PubCoin,
        (singleRunSim P S sBase zTarget).pubDist.p rPub * f rPub) =
      ∑ rP : P.PubCoin, P.pubDist.p rP *
        ∑ rTail : SimPubTail n, (simPubTailDist n).p rTail * f (rP, rTail) := by
  let sim := singleRunSim P S sBase zTarget
  rw [← Fintype.sum_equiv (ι := P.PubCoin × SimPubTail n) (κ := sim.PubCoin) (Equiv.refl _)
    (fun p => (prodProbDist P.pubDist (simPubTailDist n)).p p * f p)
    (fun rPub => sim.pubDist.p rPub * f rPub) (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rP _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun rTail _ => by simp [prodProbDist, mul_assoc]

/-- **Exact Expected Output Distribution of `singleRunSim` (`singleRunSim_evalOut_prob`):**
for `(a, b) : Fin 4 × Fin 4`, `singleRunSim` outputs `true` with exact probability
`E_{r ∼ P.pubDist, (x, y) ∼ μ_{uTarget}}[Pr[P_r(x, y) = true]]`. -/
theorem singleRunSim_evalOut_prob {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (S : Finset (Fin n)) (sBase zTarget vTarget : Assignment n) (target : Bool)
    (hsTarget : ∀ i ∈ S, (if target then !sBase i else sBase i) = zTarget i)
    (hsOpp : ∀ i ∈ S, (if !target then !sBase i else sBase i) = vTarget i)
    (hrest : ∀ i ∉ S, vTarget i = zTarget i) (a b : Fin 4) :
    ∑ rPub : (singleRunSim P S sBase zTarget).PubCoin,
        (singleRunSim P S sBase zTarget).pubDist.p rPub *
          (((singleRunSim P S sBase zTarget).fixPub rPub).evalOutDist ![a, b]).p true =
      ∑ r : P.PubCoin, P.pubDist.p r *
        ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4),
          (unifProdFiber ver4 ver4_fiber_nonempty
              (if ver4 a b = target then zTarget else vTarget)).p xy *
            ((P.fixPub r).evalOutDist ![xy.1, xy.2]).p true := by
  classical
  let sim := singleRunSim P S sBase zTarget
  let zOut : Assignment n :=
    fun i => if i ∈ S then (if ver4 a b = true then !sBase i else sBase i) else zTarget i
  have hzOut_eq : zOut = if ver4 a b = target then zTarget else vTarget := funext fun i => by
    by_cases hi : i ∈ S
    · by_cases hv : ver4 a b = target
      · simp only [zOut, hi, ↓reduceIte, hv]
        exact hsTarget i hi
      · simp only [zOut, hi, ↓reduceIte, hv]
        have hOpp := hsOpp i hi
        cases hvb : ver4 a b <;> cases ht : target <;> simp_all
    · simp only [zOut, hi, ↓reduceIte]
      split_ifs <;> [rfl; exact (hrest i hi).symm]
  have hsingle_r : ∀ r : P.PubCoin,
      (∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
        ((sim.fixPub (r, rTail)).evalOutDist ![a, b]).p true) =
      ∑ ρ : SimPubTail n × Assignment n × Assignment n,
        (prodProbDist (simPubTailDist n)
          (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))).p ρ *
        ((P.fixPub r).evalOutDist ![simX S sBase zTarget a ρ.1 ρ.2.1,
          simY S zTarget b ρ.1 ρ.2.2]).p true := fun r => by
    have hfix : ∀ rTail : SimPubTail n,
        ((sim.fixPub (r, rTail)).evalOutDist ![a, b]).p true =
          ∑ cA : Assignment n, ∑ cB : Assignment n,
            ((unifProbDist (Assignment n)).p cA * (unifProbDist (Assignment n)).p cB) *
              ((P.fixPub r).evalOutDist ![simX S sBase zTarget a rTail cA,
                simY S zTarget b rTail cB]).p true := fun rTail => by
      have hterm : ∀ τ : Fin P.C → Bool,
          (∑ s : ∀ i : Fin 2, P.PrivCoin i × Assignment n,
            if ((singleRunSim P S sBase zTarget).fixPub (r, rTail)).prot.evalRun ![a, b] s = τ then
              (piProbDist (fun i : Fin 2 => P.PrivCoin i × Assignment n)
                (fun i => prodProbDist (P.coinDist i) (unifProbDist (Assignment n)))).p s
            else 0) * (P.out r τ).p true =
          ∑ cA : Assignment n, ∑ cB : Assignment n,
            ((unifProbDist (Assignment n)).p cA * (unifProbDist (Assignment n)).p cB) *
              ((∑ rP : ∀ i : Fin 2, P.PrivCoin i,
                if (P.fixPub r).prot.evalRun ![simX S sBase zTarget a rTail cA,
                    simY S zTarget b rTail cB] rP = τ then
                  (piProbDist P.PrivCoin P.coinDist).p rP else 0) * (P.out r τ).p true) := fun τ => by
        let g : (∀ i : Fin 2, P.PrivCoin i) × (Assignment n × Assignment n) → ℝ := fun p =>
          if ((singleRunSim P S sBase zTarget).fixPub (r, rTail)).prot.evalRun ![a, b]
              ((simPrivCoinEquiv P).symm p) = τ then
            (piProbDist (fun i : Fin 2 => P.PrivCoin i × Assignment n)
              (fun i => prodProbDist (P.coinDist i) (unifProbDist (Assignment n)))).p
                ((simPrivCoinEquiv P).symm p)
          else 0
        rw [← Fintype.sum_equiv (simPrivCoinEquiv P).symm g
          (fun s => if ((singleRunSim P S sBase zTarget).fixPub (r, rTail)).prot.evalRun ![a, b] s = τ
            then (piProbDist (fun i : Fin 2 => P.PrivCoin i × Assignment n)
              (fun i => prodProbDist (P.coinDist i) (unifProbDist (Assignment n)))).p s else 0)
          (fun _ => rfl), Fintype.sum_prod_type]
        dsimp only [g]
        simp_rw [Fintype.sum_prod_type, simPrivCoinEquiv_p, singleRunSim_evalRun_eq]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cA _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cB _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rP _ => ?_
        split_ifs <;> first | contradiction | ring
      calc ((sim.fixPub (r, rTail)).evalOutDist ![a, b]).p true
          = ∑ τ : Fin P.C → Bool,
              (∑ s : ∀ i : Fin 2, P.PrivCoin i × Assignment n,
                if ((singleRunSim P S sBase zTarget).fixPub (r, rTail)).prot.evalRun ![a, b] s = τ then
                  (piProbDist (fun i : Fin 2 => P.PrivCoin i × Assignment n)
                    (fun i => prodProbDist (P.coinDist i) (unifProbDist (Assignment n)))).p s
                else 0) * (P.out r τ).p true := by
            unfold PrivProtocolWithOut.evalOutDist bindProbDist PrivCoinProtocol.transcriptDist mapProbDist
            dsimp only [sim]
            refine Finset.sum_congr rfl fun τ _ => congrArg (fun x => x * (P.out r τ).p true) ?_
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
        _ = ∑ τ : Fin P.C → Bool, ∑ cA : Assignment n, ∑ cB : Assignment n,
              ((unifProbDist (Assignment n)).p cA * (unifProbDist (Assignment n)).p cB) *
                ((∑ rP : ∀ i : Fin 2, P.PrivCoin i,
                  if (P.fixPub r).prot.evalRun ![simX S sBase zTarget a rTail cA,
                      simY S zTarget b rTail cB] rP = τ then
                    (piProbDist P.PrivCoin P.coinDist).p rP else 0) * (P.out r τ).p true) :=
            Finset.sum_congr rfl fun τ _ => hterm τ
        _ = ∑ cA : Assignment n, ∑ cB : Assignment n,
              ((unifProbDist (Assignment n)).p cA * (unifProbDist (Assignment n)).p cB) *
                ∑ τ : Fin P.C → Bool,
                  (∑ rP : ∀ i : Fin 2, P.PrivCoin i,
                    if (P.fixPub r).prot.evalRun ![simX S sBase zTarget a rTail cA,
                        simY S zTarget b rTail cB] rP = τ then
                      (piProbDist P.PrivCoin P.coinDist).p rP else 0) * (P.out r τ).p true := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun cA _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun cB _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ cA : Assignment n, ∑ cB : Assignment n,
              ((unifProbDist (Assignment n)).p cA * (unifProbDist (Assignment n)).p cB) *
                ((P.fixPub r).evalOutDist ![simX S sBase zTarget a rTail cA,
                  simY S zTarget b rTail cB]).p true := by
            unfold PrivProtocolWithOut.evalOutDist bindProbDist PrivCoinProtocol.transcriptDist mapProbDist
            refine Finset.sum_congr rfl fun cA _ => Finset.sum_congr rfl fun cB _ =>
              congrArg _ (Finset.sum_congr rfl fun τ _ => congrArg (fun x => x * (P.out r τ).p true) ?_)
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    refine Eq.trans (Finset.sum_congr rfl fun rTail _ => congrArg _ (hfix rTail)) ?_
    rw [Fintype.sum_prod_type (α₁ := SimPubTail n)]
    refine Finset.sum_congr rfl fun rTail _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cA _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun cB _ => by simp only [prodProbDist]; ring
  rw [singleRunSim_pubSum P S sBase zTarget
    (fun rPub => (((singleRunSim P S sBase zTarget).fixPub rPub).evalOutDist ![a, b]).p true)]
  calc ∑ r : P.PubCoin, P.pubDist.p r *
        ∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
          ((sim.fixPub (r, rTail)).evalOutDist ![a, b]).p true
      = ∑ r : P.PubCoin, P.pubDist.p r *
          ∑ ρ : SimPubTail n × Assignment n × Assignment n,
            (prodProbDist (simPubTailDist n)
              (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))).p ρ *
              ((P.fixPub r).evalOutDist ![simX S sBase zTarget a ρ.1 ρ.2.1,
                simY S zTarget b ρ.1 ρ.2.2]).p true := by
        refine Finset.sum_congr rfl fun r _ => by rw [hsingle_r r]
    _ = ∑ r : P.PubCoin, P.pubDist.p r *
          ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4),
            (unifProdFiber ver4 ver4_fiber_nonempty zOut).p xy *
              ((P.fixPub r).evalOutDist ![xy.1, xy.2]).p true := by
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        have hpush := simTail_pushforward_xyd S sBase zTarget a b
        have hmarg : ∀ xy : (Fin n → Fin 4) × (Fin n → Fin 4),
            ∑ d : Assignment n,
              (prodProbDist (unifProdFiber ver4 ver4_fiber_nonempty zOut) (unifProbDist (Assignment n))).p
                (xy, d) =
              (unifProdFiber ver4 ver4_fiber_nonempty zOut).p xy := fun xy => by
          simp only [prodProbDist, ← Finset.mul_sum, (unifProbDist (Assignment n)).sum_one, mul_one]
        have hsum_push : ∀ g : (Fin n → Fin 4) × (Fin n → Fin 4) → ℝ,
            ∑ ρ : SimPubTail n × Assignment n × Assignment n,
              (prodProbDist (simPubTailDist n)
                (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))).p ρ *
                g (simX S sBase zTarget a ρ.1 ρ.2.1, simY S zTarget b ρ.1 ρ.2.2) =
            ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4),
              (unifProdFiber ver4 ver4_fiber_nonempty zOut).p xy * g xy := fun g => by
          have h1 : ∀ p : ((Fin n → Fin 4) × (Fin n → Fin 4)) × Assignment n,
              (mapProbDist (fun ρ : SimPubTail n × Assignment n × Assignment n =>
                  ((simX S sBase zTarget a ρ.1 ρ.2.1, simY S zTarget b ρ.1 ρ.2.2), ρ.1.2.1))
                (prodProbDist (simPubTailDist n)
                  (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n))))).p p =
              (prodProbDist (unifProdFiber ver4 ver4_fiber_nonempty zOut)
                (unifProbDist (Assignment n))).p p :=
            fun p => congrFun (congrArg ProbDist.p hpush) p
          have hsm : ∑ ρ : SimPubTail n × Assignment n × Assignment n,
              (prodProbDist (simPubTailDist n)
                (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))).p ρ *
                g (simX S sBase zTarget a ρ.1 ρ.2.1, simY S zTarget b ρ.1 ρ.2.2) =
              ∑ p : ((Fin n → Fin 4) × (Fin n → Fin 4)) × Assignment n,
                (mapProbDist (fun ρ : SimPubTail n × Assignment n × Assignment n =>
                    ((simX S sBase zTarget a ρ.1 ρ.2.1, simY S zTarget b ρ.1 ρ.2.2), ρ.1.2.1))
                  (prodProbDist (simPubTailDist n)
                    (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n))))).p p *
                  g p.1 := by
            unfold mapProbDist
            dsimp only
            simp_rw [Finset.sum_mul, ite_mul, zero_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => by simp
          rw [hsm]
          calc ∑ p : ((Fin n → Fin 4) × (Fin n → Fin 4)) × Assignment n,
                (mapProbDist _ _).p p * g p.1
              = ∑ p : ((Fin n → Fin 4) × (Fin n → Fin 4)) × Assignment n,
                  (prodProbDist (unifProdFiber ver4 ver4_fiber_nonempty zOut)
                    (unifProbDist (Assignment n))).p p * g p.1 :=
                Finset.sum_congr rfl fun p _ => by rw [h1 p]
            _ = ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4),
                  (unifProdFiber ver4 ver4_fiber_nonempty zOut).p xy * g xy := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun xy _ => by
                  dsimp only
                  rw [← Finset.sum_mul, hmarg xy]
        exact hsum_push fun xy => ((P.fixPub r).evalOutDist ![xy.1, xy.2]).p true
    _ = _ := by rw [← hzOut_eq]

-- Conditioning mixture identity for product public randomness `prodProbDist μ ν`.
private theorem condMI_prod_right {Ω₀ R C A B : Type*}
    [Fintype Ω₀] [Fintype R] [Fintype C] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty C] [Nonempty B] [Nonempty R]
    [DecidableEq A] [DecidableEq C] [DecidableEq B] [DecidableEq R]
    (μ : ProbDist Ω₀) (ν : ProbDist R) (K : R → Ω₀ → ProbDist C)
    (fA : Ω₀ → A) (fB : Ω₀ → B) :
    ∑ r : R, ν.p r * condMI (jointProbDist μ (K r)) (fun p => fA p.1) (fun p => p.2)
        (fun p => fB p.1) =
      condMI (jointProbDist (prodProbDist μ ν) (fun xy => K xy.2 xy.1))
        (fun p => fA p.1.1) (fun p => p.2) (fun p => (fB p.1.1, p.1.2)) := by
  classical
  let J := jointProbDist (prodProbDist μ ν) (fun xy => K xy.2 xy.1)
  rw [condMI_eq_fiberSum]
  have hL : ∀ r : R,
      condMI (jointProbDist μ (K r)) (fun p => fA p.1) (fun p => p.2) (fun p => fB p.1) =
        ∑ ω : Ω₀ × C, (jointProbDist μ (K r)).p ω * Real.logb 2
          (probEvent (jointProbDist μ (K r)) (fun ω' => fA ω'.1 = fA ω.1 ∧ ω'.2 = ω.2 ∧
              fB ω'.1 = fB ω.1) *
            probEvent (jointProbDist μ (K r)) (fun ω' => fB ω'.1 = fB ω.1) /
            (probEvent (jointProbDist μ (K r)) (fun ω' => fA ω'.1 = fA ω.1 ∧ fB ω'.1 = fB ω.1) *
             probEvent (jointProbDist μ (K r)) (fun ω' => ω'.2 = ω.2 ∧ fB ω'.1 = fB ω.1))) :=
    fun r => condMI_eq_fiberSum _ _ _ _
  simp_rw [hL, Finset.mul_sum]
  have hev : ∀ (r : R) (Q : Ω₀ × C → Prop) [DecidablePred Q],
      probEvent J (fun p => Q (p.1.1, p.2) ∧ p.1.2 = r) =
        ν.p r * probEvent (jointProbDist μ (K r)) Q := fun r Q _ => by
    unfold probEvent J jointProbDist prodProbDist
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, Fintype.sum_prod_type]
    have hsplit : (∑ x : Ω₀, ∑ y : R, ∑ c : C,
        if Q (x, c) ∧ y = r then (μ.p x * ν.p y) * (K y x).p c else 0) =
        ∑ x : Ω₀, ∑ c : C, (if Q (x, c) then ν.p r * (μ.p x * (K r x).p c) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single r]
      · by_cases hQ : Q (x, c)
        · simp [hQ]; ring
        · simp [hQ]
      · intro y _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsplit]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun c _ => by
      dsimp only
      by_cases hQ : Q (x, c) <;> simp [hQ]
  have hsumJ : (∑ p : (Ω₀ × R) × C, J.p p * Real.logb 2
        (probEvent J (fun p' => fA p'.1.1 = fA p.1.1 ∧ p'.2 = p.2 ∧
            (fB p'.1.1, p'.1.2) = (fB p.1.1, p.1.2)) *
          probEvent J (fun p' => (fB p'.1.1, p'.1.2) = (fB p.1.1, p.1.2)) /
          (probEvent J (fun p' => fA p'.1.1 = fA p.1.1 ∧ (fB p'.1.1, p'.1.2) = (fB p.1.1, p.1.2)) *
           probEvent J (fun p' => p'.2 = p.2 ∧ (fB p'.1.1, p'.1.2) = (fB p.1.1, p.1.2))))) =
      ∑ r : R, ∑ ω : Ω₀ × C, J.p ((ω.1, r), ω.2) * Real.logb 2
        (probEvent J (fun p' => (fA p'.1.1 = fA ω.1 ∧ p'.2 = ω.2 ∧ fB p'.1.1 = fB ω.1) ∧ p'.1.2 = r) *
          probEvent J (fun p' => fB p'.1.1 = fB ω.1 ∧ p'.1.2 = r) /
          (probEvent J (fun p' => (fA p'.1.1 = fA ω.1 ∧ fB p'.1.1 = fB ω.1) ∧ p'.1.2 = r) *
           probEvent J (fun p' => (p'.2 = ω.2 ∧ fB p'.1.1 = fB ω.1) ∧ p'.1.2 = r))) := by
    let e : (R × (Ω₀ × C)) ≃ ((Ω₀ × R) × C) :=
      { toFun := fun q => ((q.2.1, q.1), q.2.2)
        invFun := fun p => (p.1.2, (p.1.1, p.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_equiv e (fun q => _) _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    have hc : ∀ (P₁ P₂ : ((Ω₀ × R) × C) → Prop) [DecidablePred P₁] [DecidablePred P₂],
        (∀ p', P₁ p' ↔ P₂ p') → probEvent J P₁ = probEvent J P₂ := fun P₁ P₂ _ _ hP => by
      unfold probEvent; refine Finset.sum_congr rfl fun p' _ => by simp [hP p']
    rw [hc (fun p' => fA p'.1.1 = fA ω.1 ∧ p'.2 = ω.2 ∧ (fB p'.1.1, p'.1.2) = (fB ω.1, r))
        (fun p' => (fA p'.1.1 = fA ω.1 ∧ p'.2 = ω.2 ∧ fB p'.1.1 = fB ω.1) ∧ p'.1.2 = r)
        (fun _ => by simp [Prod.ext_iff, and_assoc]),
      hc (fun p' => (fB p'.1.1, p'.1.2) = (fB ω.1, r))
        (fun p' => fB p'.1.1 = fB ω.1 ∧ p'.1.2 = r) (fun _ => by simp [Prod.ext_iff]),
      hc (fun p' => fA p'.1.1 = fA ω.1 ∧ (fB p'.1.1, p'.1.2) = (fB ω.1, r))
        (fun p' => (fA p'.1.1 = fA ω.1 ∧ fB p'.1.1 = fB ω.1) ∧ p'.1.2 = r)
        (fun _ => by simp [Prod.ext_iff, and_assoc]),
      hc (fun p' => p'.2 = ω.2 ∧ (fB p'.1.1, p'.1.2) = (fB ω.1, r))
        (fun p' => (p'.2 = ω.2 ∧ fB p'.1.1 = fB ω.1) ∧ p'.1.2 = r)
        (fun _ => by simp [Prod.ext_iff, and_assoc])]
  rw [hsumJ]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ω _ => ?_
  rcases (ν.nonneg r).eq_or_lt with h0 | hpos
  · have hj0 : J.p ((ω.1, r), ω.2) = 0 := by simp [J, jointProbDist, prodProbDist, ← h0]
    simp [← h0, hj0]
  · rw [hev r (fun p => fA p.1 = fA ω.1 ∧ p.2 = ω.2 ∧ fB p.1 = fB ω.1),
      hev r (fun p => fB p.1 = fB ω.1),
      hev r (fun p => fA p.1 = fA ω.1 ∧ fB p.1 = fB ω.1),
      hev r (fun p => p.2 = ω.2 ∧ fB p.1 = fB ω.1)]
    have hJp : J.p ((ω.1, r), ω.2) = ν.p r * (jointProbDist μ (K r)).p ω := by
      simp [J, jointProbDist, prodProbDist]; ring
    rw [hJp, mul_assoc]
    congr 2
    field_simp [hpos.ne']

-- Opaque mask lemmas keeping `ver4Gadget` / `simX` / `simY` out of `condMI_congr_iff` simps.
private theorem maskVec_simX_indep {n : Nat} (S : Finset (Fin n)) (sBase zTarget : Assignment n)
    (a : Fin 4) (rTail : SimPubTail n) (cA : Assignment n) :
    maskVec (fun j => j ∈ S) (simX S sBase zTarget a rTail cA) =
      maskVec (fun j => j ∈ S) (simX S sBase zTarget a rTail (fun _ => false)) := by
  funext j; by_cases hj : j ∈ S <;> simp [maskVec, simX, hj]

private theorem maskVec_simY_indep {n : Nat} (S : Finset (Fin n)) (zTarget : Assignment n)
    (b : Fin 4) (rTail : SimPubTail n) (cB : Assignment n) :
    maskVec (fun j => j ∈ S) (simY S zTarget b rTail cB) =
      maskVec (fun j => j ∈ S) (simY S zTarget b rTail (fun _ => false)) := by
  funext j; by_cases hj : j ∈ S <;> simp [maskVec, simY, hj]

private theorem corrU_simXY_not_mem {n : Nat} (S : Finset (Fin n)) (sBase zTarget : Assignment n)
    (a b : Fin 4) (rTail : SimPubTail n) (cA cB : Assignment n) {j : Fin n} (hj : j ∉ S) :
    (if rTail.2.1 j then simY S zTarget b rTail cB j else simX S sBase zTarget a rTail cA j) =
      rTail.2.2 j := by
  by_cases hd : rTail.2.1 j <;> simp [simX, simY, hj, hd]

-- Unified Markov DPI + drop helper for `jointProbDist`.
private theorem condMI_joint_dpi_drop {Ω₁ Ω₂ A C K1 K2 R : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype A] [Fintype C] [Fintype K1] [Fintype K2] [Fintype R]
    [Nonempty A] [Nonempty C] [Nonempty K1] [Nonempty K2] [Nonempty R]
    [DecidableEq A] [DecidableEq C] [DecidableEq K1] [DecidableEq K2] [DecidableEq R]
    (D₁ : ProbDist Ω₁) (fK1 : Ω₁ → K1) (fK2 : Ω₁ → K2) (kern : K1 × K2 → ProbDist Ω₂)
    (fA : Ω₁ → A) (fR : Ω₁ → R) (g : K1 × K2 → Ω₂ → C)
    (hdet : ∀ x₁ x₂, fR x₁ = fR x₂ → fK2 x₁ = fK2 x₂) :
    condMI (jointProbDist D₁ (fun x => kern (fK1 x, fK2 x)))
        (fun p => fA p.1) (fun p => g (fK1 p.1, fK2 p.1) p.2) (fun p => fR p.1) ≤
      condMI (jointProbDist D₁ (fun x => kern (fK1 x, fK2 x)))
        (fun p => fK1 p.1) (fun p => g (fK1 p.1, fK2 p.1) p.2) (fun p => fK2 p.1) := by
  classical
  let D := jointProbDist D₁ (fun x => kern (fK1 x, fK2 x))
  have h1 : condMI D (fun p => fA p.1) (fun p => g (fK1 p.1, fK2 p.1) p.2) (fun p => fR p.1) =
      condMI D (fun p => fA p.1) (fun p => g (fK1 p.1, fK2 p.1) p.2)
        (fun p => (fK2 p.1, fR p.1)) :=
    condMI_congr_iff D _ _ _ _ _ _ (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (fun ω₁ ω₂ _ _ => ⟨fun h => Prod.ext (hdet ω₁.1 ω₂.1 h) h, fun h => congrArg Prod.snd h⟩)
  have h2 : condMI D (fun p => fA p.1) (fun p => g (fK1 p.1, fK2 p.1) p.2)
        (fun p => (fK2 p.1, fR p.1)) ≤
      condMI D (fun p => fK1 p.1) (fun p => g (fK1 p.1, fK2 p.1) p.2)
        (fun p => (fK2 p.1, fR p.1)) := by
    refine condMI_dpi_left D _ _ _ _ ?_
    have hj := condMI_jointProbDist_eq_zero D₁
      (fun x => (fK1 x, (fK2 x, fR x))) (fun kk => kern (kk.1, kk.2.1))
      fA (fun kk y => g (kk.1, kk.2.1) y)
    refine Eq.trans ?_ hj
    exact condMI_congr_iff D _ _ _ _ _ _
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ => by simp only [Prod.ext_iff])
  have h3 : condMI D (fun p => fK1 p.1) (fun p => g (fK1 p.1, fK2 p.1) p.2)
        (fun p => (fK2 p.1, fR p.1)) ≤
      condMI D (fun p => fK1 p.1) (fun p => g (fK1 p.1, fK2 p.1) p.2)
        (fun p => fK2 p.1) := by
    refine condMI_drop_cond D _ _ _ _ ?_
    have hj := condMI_jointProbDist_eq_zero D₁
      (fun x => (fK1 x, fK2 x)) kern fR g
    rw [condMI_swap]
    exact hj
  exact le_trans (le_of_eq h1) (le_trans h2 h3)

/-- **Information Cost Simulation Bound (`singleRunSim_pubInfoCost2_le`):**
if `target = true` flips `sBase` on `S` to `zTarget`, or `target = false` preserves `sBase = zTarget`
on `S`, then `(1 / 2) * IC(singleRunSim P S sBase zTarget, μ_target) ≤ ∑ i ∈ S, qPrime P zTarget i`. -/
theorem singleRunSim_pubInfoCost2_le {n : Nat} (P : PubCoinProtocol 2 (Fin n → Fin 4))
    (S : Finset (Fin n)) (sBase zTarget : Assignment n) (target : Bool)
    (hsTarget : ∀ i ∈ S, (if target then !sBase i else sBase i) = zTarget i) :
    (1 / 2 : ℝ) * pubInfoCost2 (singleRunSim P S sBase zTarget)
        (unifFiber ver4 target (ver4_fiber_nonempty target)) ≤
      ∑ i ∈ S, qPrime P zTarget i := by
  classical
  let μ₀ := unifFiber ver4 target (ver4_fiber_nonempty target)
  let sim := singleRunSim P S sBase zTarget
  let KVec := Fin n → Option (Fin 4)
  let KDU := Fin n → Option (Bool × Fin 4)
  let KType := KVec × KVec × KDU
  let TailType := (Assignment n × Assignment n) × (Fin P.C → Bool)
  let BaseOuter := (Fin 4 × Fin 4) × SimPubTail n
  let kMap : BaseOuter → KType := fun bo =>
    (maskVec (fun j => j ∈ S) (simX S sBase zTarget bo.1.1 bo.2 (fun _ => false)),
     maskVec (fun j => j ∈ S) (simY S zTarget bo.1.2 bo.2 (fun _ => false)),
     fun j => if j ∉ S then some (bo.2.2.1 j, bo.2.2.2 j) else none)
  let kernOfK (rP : P.PubCoin) (k : KType) : ProbDist TailType :=
    jointProbDist (unifProbDist (Assignment n × Assignment n)) fun c =>
      fixedTranscriptDist P rP
        ![fun j => if j ∈ S then (k.1 j).getD 0
            else let du := (k.2.2 j).getD (false, 0); if du.1 then cond4 (zTarget j) du.2 (c.1 j) else du.2,
          fun j => if j ∈ S then (k.2.1 j).getD 0
            else let du := (k.2.2 j).getD (false, 0); if du.1 then du.2 else cond4 (zTarget j) du.2 (c.2 j)]
  have hsingle_rP : ∀ rP : P.PubCoin,
      (1 / 2 : ℝ) * ∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
        privInfoCost2 (sim.fixPub (rP, rTail)).prot μ₀ ≤ ∑ i ∈ S, qPrimeCoord P rP zTarget i := by
    intro rP
    let Dfull : ProbDist (BaseOuter × TailType) :=
      jointProbDist (prodProbDist μ₀ (simPubTailDist n)) fun bo => kernOfK rP (kMap bo)
    have hK_eq_sim : ∀ (bo : BaseOuter) (c : Assignment n × Assignment n),
        ![fun j => if j ∈ S then ((kMap bo).1 j).getD 0
            else let du := ((kMap bo).2.2 j).getD (false, 0); if du.1 then cond4 (zTarget j) du.2 (c.1 j) else du.2,
          fun j => if j ∈ S then ((kMap bo).2.1 j).getD 0
            else let du := ((kMap bo).2.2 j).getD (false, 0); if du.1 then du.2 else cond4 (zTarget j) du.2 (c.2 j)] =
        ![simX S sBase zTarget bo.1.1 bo.2 c.1, simY S zTarget bo.1.2 bo.2 c.2] := by
      intro bo c
      ext idx i
      fin_cases idx <;> by_cases hi : i ∈ S <;> simp [kMap, maskVec, simX, simY, hi]
    have hD_trans : ∀ (rTail : SimPubTail n) (ab : Fin 4 × Fin 4),
        fstMarginal (mapProbDist (fun t : TailType => (t.2, t.1)) (kernOfK rP (kMap (ab, rTail)))) =
          (sim.fixPub (rP, rTail)).prot.transcriptDist ![ab.1, ab.2] := by
      intro rTail ab
      ext τ
      change (∑ c : Assignment n × Assignment n,
          (mapProbDist (fun t : TailType => (t.2, t.1)) (kernOfK rP (kMap (ab, rTail)))).p (τ, c)) = _
      unfold mapProbDist
      dsimp only
      have hl : (∑ c : Assignment n × Assignment n, ∑ t : TailType,
          if (t.2, t.1) = (τ, c) then (kernOfK rP (kMap (ab, rTail))).p t else 0) =
          ∑ cA : Assignment n, ∑ cB : Assignment n,
            ((unifProbDist (Assignment n)).p cA * (unifProbDist (Assignment n)).p cB) *
              (fixedTranscriptDist P rP ![simX S sBase zTarget ab.1 rTail cA,
                simY S zTarget ab.2 rTail cB]).p τ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun cA _ => Finset.sum_congr rfl fun cB _ => ?_
        rw [Finset.sum_eq_single ((cA, cB), τ)]
        · unfold kernOfK jointProbDist
          dsimp only
          simp only [↓reduceIte, ← prodProbDist_unifProbDist, prodProbDist]
          rw [hK_eq_sim (ab, rTail) (cA, cB)]
        · intro t _ hne
          have hnt : (t.2, t.1) ≠ (τ, (cA, cB)) := by
            intro h; apply hne; cases t; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          simp [hnt]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hl]
      unfold PrivCoinProtocol.transcriptDist mapProbDist
      dsimp only [sim]
      symm
      refine Eq.trans (Fintype.sum_equiv (simPrivCoinEquiv P) _
        (fun p => if ((singleRunSim P S sBase zTarget).fixPub (rP, rTail)).prot.evalRun ![ab.1, ab.2]
            ((simPrivCoinEquiv P).symm p) = τ then
          (piProbDist (fun i : Fin 2 => P.PrivCoin i × Assignment n)
            (fun i => prodProbDist (P.coinDist i) (unifProbDist (Assignment n)))).p
              ((simPrivCoinEquiv P).symm p)
          else 0)
        fun s => ?_) ?_
      · simp only [Equiv.symm_apply_apply]
        split_ifs <;> first | contradiction | rfl
      · rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, simPrivCoinEquiv_p, singleRunSim_evalRun_eq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cA _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cB _ => ?_
        unfold fixedTranscriptDist PrivCoinProtocol.transcriptDist mapProbDist piProbDist
          PubCoinProtocol.fixPub
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rPriv _ => ?_
        split_ifs <;> first | contradiction | ring
    let K_tr : SimPubTail n → (Fin 4 × Fin 4) → ProbDist (Fin P.C → Bool) := fun rTail ab =>
      (sim.fixPub (rP, rTail)).prot.transcriptDist ![ab.1, ab.2]
    have hD_tr_eq : ∀ (rTail : SimPubTail n) (ab : Fin 4 × Fin 4) (τ : Fin P.C → Bool),
        ∑ c : Assignment n × Assignment n, (kernOfK rP (kMap (ab, rTail))).p (c, τ) =
          (K_tr rTail ab).p τ := fun rTail ab τ => by
      have hm := congrFun (congrArg ProbDist.p (hD_trans rTail ab)) τ
      unfold fstMarginal mapProbDist at hm
      dsimp only at hm
      have heq : (∑ c : Assignment n × Assignment n,
          ∑ t : TailType, if (t.2, t.1) = (τ, c) then (kernOfK rP (kMap (ab, rTail))).p t else 0) =
          ∑ c : Assignment n × Assignment n, (kernOfK rP (kMap (ab, rTail))).p (c, τ) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single (c, τ)]
        · simp only [↓reduceIte]
        · intro t _ hne
          have hnt : (t.2, t.1) ≠ (τ, c) := by
            intro h; apply hne; cases t; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          simp [hnt]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      rw [heq] at hm
      exact hm
    have hmap_full_eq : mapProbDist (fun ω : BaseOuter × TailType => (ω.1, ω.2.2)) Dfull =
        jointProbDist (prodProbDist μ₀ (simPubTailDist n)) (fun xy => K_tr xy.2 xy.1) := by
      ext ⟨bo, τ⟩
      unfold mapProbDist Dfull jointProbDist
      dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_eq_single bo]
      · rw [Fintype.sum_prod_type, ← hD_tr_eq bo.2 bo.1 τ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single τ]
        · simp only [↓reduceIte]; rfl
        · intro b _ hne
          have hnp : (bo, b) ≠ (bo, τ) := fun h => hne (congrArg Prod.snd h)
          simp [hnp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro bo' _ hne
        refine Finset.sum_eq_zero fun t _ => ?_
        have hnp : (bo', t.2) ≠ (bo, τ) := fun h => hne (congrArg Prod.fst h)
        simp [hnp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hX_sum : (∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
          privInfoXGivenY (sim.fixPub (rP, rTail)).prot μ₀) =
        condMI Dfull (fun ω => ω.1.1.1) (fun ω => ω.2.2) (fun ω => (ω.1.1.2, ω.1.2)) := by
      have hm := condMI_prod_right μ₀ (simPubTailDist n) K_tr Prod.fst Prod.snd
      have hcongr : ∀ rTail : SimPubTail n,
          privInfoXGivenY (sim.fixPub (rP, rTail)).prot μ₀ =
            condMI (jointProbDist μ₀ (K_tr rTail)) (fun p => p.1.1) (fun p => p.2)
              (fun p => p.1.2) := fun rTail => by
        unfold privInfoXGivenY ABDK21VersatileGadgetCore.twoPartyJoint condMI K_tr; rfl
      simp_rw [hcongr]
      rw [hm, ← hmap_full_eq, condMI_mapProbDist]
      rfl
    have hY_sum : (∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
          privInfoYGivenX (sim.fixPub (rP, rTail)).prot μ₀) =
        condMI Dfull (fun ω => ω.1.1.2) (fun ω => ω.2.2) (fun ω => (ω.1.1.1, ω.1.2)) := by
      have hm := condMI_prod_right μ₀ (simPubTailDist n) K_tr Prod.snd Prod.fst
      have hcongr : ∀ rTail : SimPubTail n,
          privInfoYGivenX (sim.fixPub (rP, rTail)).prot μ₀ =
            condMI (jointProbDist μ₀ (K_tr rTail)) (fun p => p.1.2) (fun p => p.2)
              (fun p => p.1.1) := fun rTail => by
        unfold privInfoYGivenX ABDK21VersatileGadgetCore.twoPartyJoint condMI K_tr; rfl
      simp_rw [hcongr]
      rw [hm, ← hmap_full_eq, condMI_mapProbDist]
      rfl
    let toCorr : BaseOuter × TailType → CorrSample n P := fun ω =>
      (((simX S sBase zTarget ω.1.1.1 ω.1.2 ω.2.1.1,
         simY S zTarget ω.1.1.2 ω.1.2 ω.2.1.2), ω.1.2.2.1), ω.2.2)
    have hD_corr : mapProbDist toCorr Dfull = corrDist P rP zTarget := by
      ext ⟨⟨⟨x₀, y₀⟩, d₀⟩, τ₀⟩
      unfold mapProbDist Dfull corrDist jointProbDist
      dsimp only
      rw [Fintype.sum_prod_type]
      have hsplit_t : ∀ bo : BaseOuter,
          (∑ t : TailType,
            if toCorr (bo, t) = (((x₀, y₀), d₀), τ₀) then
              (prodProbDist μ₀ (simPubTailDist n)).p bo * (kernOfK rP (kMap bo)).p t
            else 0) =
          (prodProbDist μ₀ (simPubTailDist n)).p bo *
            ∑ c : Assignment n × Assignment n,
              (unifProbDist (Assignment n × Assignment n)).p c *
                (if ((simX S sBase zTarget bo.1.1 bo.2 c.1,
                      simY S zTarget bo.1.2 bo.2 c.2), bo.2.2.1) = ((x₀, y₀), d₀) then
                  (fixedTranscriptDist P rP ![x₀, y₀]).p τ₀ else 0) := by
        intro bo
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single τ₀]
        · unfold kernOfK jointProbDist
          dsimp only [toCorr]
          by_cases hc : ((simX S sBase zTarget bo.1.1 bo.2 c.1,
              simY S zTarget bo.1.2 bo.2 c.2), bo.2.2.1) = ((x₀, y₀), d₀)
          · have hxy : (simX S sBase zTarget bo.1.1 bo.2 c.1,
                simY S zTarget bo.1.2 bo.2 c.2) = (x₀, y₀) := congrArg Prod.fst hc
            have hx : simX S sBase zTarget bo.1.1 bo.2 c.1 = x₀ := congrArg Prod.fst hxy
            have hy : simY S zTarget bo.1.2 bo.2 c.2 = y₀ := congrArg Prod.snd hxy
            have hd : bo.2.2.1 = d₀ := congrArg Prod.snd hc
            simp only [hK_eq_sim bo c, hx, hy, hd, ↓reduceIte]
          · have hto : (((simX S sBase zTarget bo.1.1 bo.2 c.1,
                simY S zTarget bo.1.2 bo.2 c.2), bo.2.2.1), τ₀) ≠ (((x₀, y₀), d₀), τ₀) := fun h =>
              hc (congrArg Prod.fst h)
            simp only [hc, hto, ↓reduceIte, mul_zero]
        · intro τ _ hne
          have hto : toCorr (bo, (c, τ)) ≠ (((x₀, y₀), d₀), τ₀) := fun h =>
            hne (congrArg Prod.snd h)
          simp [hto]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hsplit_t]
      have hfactor_ab : (∑ bo : BaseOuter,
          (prodProbDist μ₀ (simPubTailDist n)).p bo *
            ∑ c : Assignment n × Assignment n,
              (unifProbDist (Assignment n × Assignment n)).p c *
                (if ((simX S sBase zTarget bo.1.1 bo.2 c.1,
                      simY S zTarget bo.1.2 bo.2 c.2), bo.2.2.1) = ((x₀, y₀), d₀) then
                  (fixedTranscriptDist P rP ![x₀, y₀]).p τ₀ else 0)) =
          ∑ ab : Fin 4 × Fin 4, μ₀.p ab *
            ((∑ ρ : SimPubTail n × Assignment n × Assignment n,
              (prodProbDist (simPubTailDist n)
                (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))).p ρ *
                if ((simX S sBase zTarget ab.1 ρ.1 ρ.2.1,
                     simY S zTarget ab.2 ρ.1 ρ.2.2), ρ.1.2.1) = ((x₀, y₀), d₀) then 1 else 0) *
              (fixedTranscriptDist P rP ![x₀, y₀]).p τ₀) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ab _ => ?_
        calc ∑ rTail : SimPubTail n,
              (prodProbDist μ₀ (simPubTailDist n)).p (ab, rTail) *
                ∑ c : Assignment n × Assignment n,
                  (unifProbDist (Assignment n × Assignment n)).p c *
                    (if ((simX S sBase zTarget ab.1 rTail c.1,
                          simY S zTarget ab.2 rTail c.2), rTail.2.1) = ((x₀, y₀), d₀) then
                      (fixedTranscriptDist P rP ![x₀, y₀]).p τ₀ else 0)
            = ∑ rTail : SimPubTail n, μ₀.p ab * ((simPubTailDist n).p rTail *
                ∑ cA : Assignment n, ∑ cB : Assignment n,
                  ((unifProbDist (Assignment n)).p cA * (unifProbDist (Assignment n)).p cB) *
                    (if ((simX S sBase zTarget ab.1 rTail cA,
                          simY S zTarget ab.2 rTail cB), rTail.2.1) = ((x₀, y₀), d₀) then
                      (fixedTranscriptDist P rP ![x₀, y₀]).p τ₀ else 0)) := by
              refine Finset.sum_congr rfl fun rTail _ => ?_
              rw [Fintype.sum_prod_type]
              simp only [prodProbDist, ← prodProbDist_unifProbDist]
              rw [mul_assoc]
          _ = μ₀.p ab * ((∑ ρ : SimPubTail n × Assignment n × Assignment n,
                (prodProbDist (simPubTailDist n)
                  (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))).p ρ *
                  if ((simX S sBase zTarget ab.1 ρ.1 ρ.2.1,
                       simY S zTarget ab.2 ρ.1 ρ.2.2), ρ.1.2.1) = ((x₀, y₀), d₀) then 1 else 0) *
                (fixedTranscriptDist P rP ![x₀, y₀]).p τ₀) := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Fintype.sum_prod_type (f := fun ρ : SimPubTail n × Assignment n × Assignment n =>
                (prodProbDist (simPubTailDist n)
                  (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))).p ρ *
                  if ((simX S sBase zTarget ab.1 ρ.1 ρ.2.1,
                       simY S zTarget ab.2 ρ.1 ρ.2.2), ρ.1.2.1) = ((x₀, y₀), d₀) then 1 else 0),
                Finset.sum_mul]
              refine Finset.sum_congr rfl fun rTail _ => ?_
              rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun cA _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun cB _ => ?_
              by_cases hxy : ((simX S sBase zTarget ab.1 rTail cA,
                  simY S zTarget ab.2 rTail cB), rTail.2.1) = ((x₀, y₀), d₀)
              · simp only [hxy, ↓reduceIte, prodProbDist]; ring
              · simp only [hxy, ↓reduceIte, mul_zero, zero_mul]
      rw [hfactor_ab]
      have hAb : ∀ ab : Fin 4 × Fin 4, μ₀.p ab *
          ((∑ ρ : SimPubTail n × Assignment n × Assignment n,
            (prodProbDist (simPubTailDist n)
              (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))).p ρ *
              if ((simX S sBase zTarget ab.1 ρ.1 ρ.2.1,
                   simY S zTarget ab.2 ρ.1 ρ.2.2), ρ.1.2.1) = ((x₀, y₀), d₀) then 1 else 0) *
            (fixedTranscriptDist P rP ![x₀, y₀]).p τ₀) =
          μ₀.p ab * ((prodProbDist (unifProdFiber ver4 ver4_fiber_nonempty zTarget)
            (unifProbDist (Assignment n))).p ((x₀, y₀), d₀) * (fixedTranscriptDist P rP ![x₀, y₀]).p τ₀) := by
        intro ab
        rcases (μ₀.nonneg ab).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hab_fib : ver4 ab.1 ab.2 = target := by
            by_contra hne
            have hz : μ₀.p ab = 0 := by simp [μ₀, unifFiber_p, hne]
            linarith
          have hpush := congrFun (congrArg ProbDist.p (simTail_pushforward_xyd S sBase zTarget ab.1 ab.2))
            ((x₀, y₀), d₀)
          have hzEq : (fun i => if i ∈ S then (if ver4 ab.1 ab.2 then !sBase i else sBase i)
              else zTarget i) = zTarget := funext fun i => by
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte, hab_fib]; exact hsTarget i hi
            · simp [hi]
          rw [hzEq] at hpush
          unfold mapProbDist at hpush
          dsimp only at hpush
          have hsum_eq : (∑ ρ : SimPubTail n × Assignment n × Assignment n,
              (prodProbDist (simPubTailDist n)
                (prodProbDist (unifProbDist (Assignment n)) (unifProbDist (Assignment n)))).p ρ *
                if ((simX S sBase zTarget ab.1 ρ.1 ρ.2.1,
                     simY S zTarget ab.2 ρ.1 ρ.2.2), ρ.1.2.1) = ((x₀, y₀), d₀) then 1 else 0) =
              (prodProbDist (unifProdFiber ver4 ver4_fiber_nonempty zTarget)
                (unifProbDist (Assignment n))).p ((x₀, y₀), d₀) := by
            rw [← hpush]
            refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> simp
          rw [hsum_eq]
      simp_rw [hAb]
      rw [← Finset.sum_mul, μ₀.sum_one, one_mul]
    have hside_le : ∀ side : Bool,
        condMI Dfull (fun ω => if side then ω.1.1.1 else ω.1.1.2) (fun ω => ω.2.2)
            (fun ω => ((if side then ω.1.1.2 else ω.1.1.1), ω.1.2)) ≤
          condMI (corrDist P rP zTarget)
            (fun ω => maskVec (fun j => j ∈ S) (if side then ω.1.1.1 else ω.1.1.2))
            (fun ω => ω.2)
            (fun ω => (maskVec (fun j => j ∈ S) (if side then ω.1.1.2 else ω.1.1.1),
              maskDU (fun j => j ∉ S) ω)) := fun side => by
      let fK1 : BaseOuter → KVec := fun bo => if side then (kMap bo).1 else (kMap bo).2.1
      let fK2 : BaseOuter → KVec × KDU := fun bo =>
        ((if side then (kMap bo).2.1 else (kMap bo).1), (kMap bo).2.2)
      let fA : BaseOuter → Fin 4 := fun bo => if side then bo.1.1 else bo.1.2
      let fR : BaseOuter → Fin 4 × SimPubTail n := fun bo => ((if side then bo.1.2 else bo.1.1), bo.2)
      let kernS : KVec × (KVec × KDU) → ProbDist TailType := fun k =>
        if side then kernOfK rP (k.1, k.2.1, k.2.2) else kernOfK rP (k.2.1, k.1, k.2.2)
      have hdet : ∀ bo₁ bo₂ : BaseOuter, fR bo₁ = fR bo₂ → fK2 bo₁ = fK2 bo₂ := fun bo₁ bo₂ h => by
        dsimp only [fR] at h
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
          rcases h with ⟨h1, h2⟩
          simp only [fK2, Bool.false_eq_true, ↓reduceIte, kMap, h1, h2]
        · simp only [↓reduceIte, Prod.mk.injEq] at h
          rcases h with ⟨h1, h2⟩
          simp only [fK2, ↓reduceIte, kMap, h1, h2]
      have hD_eq : jointProbDist (prodProbDist μ₀ (simPubTailDist n))
          (fun bo => kernS (fK1 bo, fK2 bo)) = Dfull := by
        cases side <;> rfl
      have hdpi_drop := condMI_joint_dpi_drop (prodProbDist μ₀ (simPubTailDist n))
        fK1 fK2 kernS fA fR (fun _ t => t.2) hdet
      rw [hD_eq] at hdpi_drop
      have hpush_mi : condMI Dfull (fun ω => fK1 ω.1) (fun ω => ω.2.2) (fun ω => fK2 ω.1) =
          condMI (corrDist P rP zTarget)
            (fun ω => maskVec (fun j => j ∈ S) (if side then ω.1.1.1 else ω.1.1.2))
            (fun ω => ω.2)
            (fun ω => (maskVec (fun j => j ∈ S) (if side then ω.1.1.2 else ω.1.1.1),
              maskDU (fun j => j ∉ S) ω)) := by
        rw [← hD_corr, condMI_mapProbDist]
        refine condMI_congr_iff Dfull _ _ _ _ _ _
          (fun ω₁ ω₂ _ _ => by
            cases side
            · simp only [Bool.false_eq_true, ↓reduceIte, fK1, kMap, Function.comp_apply, toCorr]
              rw [maskVec_simY_indep S zTarget ω₁.1.1.2 ω₁.1.2 ω₁.2.1.2,
                maskVec_simY_indep S zTarget ω₂.1.1.2 ω₂.1.2 ω₂.2.1.2]
            · simp only [↓reduceIte, fK1, kMap, Function.comp_apply, toCorr]
              rw [maskVec_simX_indep S sBase zTarget ω₁.1.1.1 ω₁.1.2 ω₁.2.1.1,
                maskVec_simX_indep S sBase zTarget ω₂.1.1.1 ω₂.1.2 ω₂.2.1.1])
          (fun _ _ _ _ => Iff.rfl)
          (fun ω₁ ω₂ _ _ => by
            have hdu : ∀ ω : BaseOuter × TailType,
                maskDU (fun j => j ∉ S) (toCorr ω) = (kMap ω.1).2.2 := fun ω => by
              funext j
              by_cases hj : j ∉ S
              · simp only [maskDU, toCorr, corrU, hj, kMap]
                exact congrArg (fun u => some (ω.1.2.2.1 j, u))
                  (corrU_simXY_not_mem S sBase zTarget ω.1.1.1 ω.1.1.2 ω.1.2 ω.2.1.1 ω.2.1.2 hj)
              · simp [maskDU, hj, kMap]
            cases side
            · simp only [Bool.false_eq_true, ↓reduceIte, fK2, kMap, Function.comp_apply,
                hdu ω₁, hdu ω₂, toCorr]
              rw [maskVec_simX_indep S sBase zTarget ω₁.1.1.1 ω₁.1.2 ω₁.2.1.1,
                maskVec_simX_indep S sBase zTarget ω₂.1.1.1 ω₂.1.2 ω₂.2.1.1]
            · simp only [↓reduceIte, fK2, kMap, Function.comp_apply, hdu ω₁, hdu ω₂, toCorr]
              rw [maskVec_simY_indep S zTarget ω₁.1.1.2 ω₁.1.2 ω₁.2.1.2,
                maskVec_simY_indep S zTarget ω₂.1.1.2 ω₂.1.2 ω₂.2.1.2])
      exact le_trans hdpi_drop (le_of_eq hpush_mi)
    have hX_le := hside_le true
    have hY_le := hside_le false
    simp only [↓reduceIte, Bool.false_eq_true] at hX_le hY_le
    have hsum_split : (∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
          privInfoCost2 (sim.fixPub (rP, rTail)).prot μ₀) =
        (∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
          privInfoXGivenY (sim.fixPub (rP, rTail)).prot μ₀) +
        (∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
          privInfoYGivenX (sim.fixPub (rP, rTail)).prot μ₀) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun rTail _ => ?_
      unfold privInfoCost2; ring
    have hblk := abdk21_block_sum_ge P rP zTarget S
    linarith [hsum_split, hX_sum, hY_sum, hX_le, hY_le, hblk]
  unfold pubInfoCost2
  rw [singleRunSim_pubSum P S sBase zTarget (fun rPub => privInfoCost2 (sim.fixPub rPub).prot μ₀)]
  calc (1 / 2 : ℝ) * ∑ rP : P.PubCoin, P.pubDist.p rP *
        ∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
          privInfoCost2 (sim.fixPub (rP, rTail)).prot μ₀
      = ∑ rP : P.PubCoin, P.pubDist.p rP *
          ((1 / 2 : ℝ) * ∑ rTail : SimPubTail n, (simPubTailDist n).p rTail *
            privInfoCost2 (sim.fixPub (rP, rTail)).prot μ₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rP _ => by ring
    _ ≤ ∑ rP : P.PubCoin, P.pubDist.p rP * ∑ i ∈ S, qPrimeCoord P rP zTarget i :=
        Finset.sum_le_sum fun rP _ => mul_le_mul_of_nonneg_left (hsingle_rP rP) (P.pubDist.nonneg rP)
    _ = ∑ i ∈ S, qPrime P zTarget i := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl

-- Generic `k`-fold Hoeffding threshold separation without unfolding `iidProbDist` on large `k`.
private theorem abdk21_repeatK_hoeffding (Q : PubCoinProtocol 2 (Fin 4)) (hC : 0 < Q.C)
    (k thresh : Nat) (p0 γ p1 : ℝ)
    (hp0 : 0 ≤ p0) (hp0γ : p0 ≤ γ) (hγ_le_1 : γ ≤ 1)
    (hγ_nneg : 0 ≤ γ) (hγp1 : γ ≤ p1) (hp1 : p1 ≤ 1)
    (hγ_eq : (thresh : ℝ) = γ * (k : ℝ))
    (h0 : ∀ x y : Fin 4, ver4 x y = false →
      (∑ r : Q.PubCoin, Q.pubDist.p r * ((Q.fixPub r).evalOutDist ![x, y]).p true) ≤ p0)
    (h1 : ∀ x y : Fin 4, ver4 x y = true →
      p1 ≤ ∑ r : Q.PubCoin, Q.pubDist.p r * ((Q.fixPub r).evalOutDist ![x, y]).p true)
    (hexp0 : Real.exp (-2 * (γ - p0) ^ 2 * (k : ℝ)) ≤ 1 / 16)
    (hexp1 : Real.exp (-2 * (p1 - γ) ^ 2 * (k : ℝ)) ≤ 1 / 16) :
    pubComputesVer4 (repeatPubCoin Q hC k thresh) (1 / 16) := by
  classical
  intro x y
  have hrep : ∑ r_vec : Fin k → Q.PubCoin, (repeatPubCoin Q hC k thresh).pubDist.p r_vec *
      probEvent (((repeatPubCoin Q hC k thresh).fixPub r_vec).evalOutDist ![x, y])
        (fun b => b ≠ ver4 x y) =
      ∑ r_vec : Fin k → Q.PubCoin, (repeatPubCoin Q hC k thresh).pubDist.p r_vec *
        (((repeatPubCoin Q hC k thresh).fixPub r_vec).evalOutDist ![x, y]).p (!ver4 x y) := by
    refine Finset.sum_congr rfl fun r_vec _ => congrArg _ ?_
    unfold probEvent
    rw [Finset.sum_eq_single (!ver4 x y)]
    · cases ver4 x y <;> simp
    · intro b _ hne
      have hb : b = ver4 x y := by revert hne; cases b <;> cases ver4 x y <;> simp
      simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hrep, repeatPubCoin_evalOut_prob hC k thresh x y (!ver4 x y)]
  let pTrue : ℝ := ∑ r : Q.PubCoin, Q.pubDist.p r * ((Q.fixPub r).evalOutDist ![x, y]).p true
  let avgOut : ProbDist Bool :=
    { p := fun v => ∑ r : Q.PubCoin, Q.pubDist.p r * ((Q.fixPub r).evalOutDist ![x, y]).p v
      nonneg := fun v => Finset.sum_nonneg fun r _ => mul_nonneg (Q.pubDist.nonneg r)
        (((Q.fixPub r).evalOutDist ![x, y]).nonneg v)
      sum_one := by
        rw [Finset.sum_comm]
        calc ∑ r : Q.PubCoin, ∑ v : Bool, Q.pubDist.p r * ((Q.fixPub r).evalOutDist ![x, y]).p v
            = ∑ r : Q.PubCoin, Q.pubDist.p r * ∑ v : Bool, ((Q.fixPub r).evalOutDist ![x, y]).p v :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ r : Q.PubCoin, Q.pubDist.p r :=
              Finset.sum_congr rfl fun r _ => by rw [((Q.fixPub r).evalOutDist ![x, y]).sum_one, mul_one]
          _ = 1 := Q.pubDist.sum_one }
  have hp_true : avgOut.p true = pTrue := rfl
  have hp_false : avgOut.p false = 1 - pTrue := by
    have hsum := avgOut.sum_one
    rw [Fintype.sum_bool] at hsum
    linarith
  have hpe_true : probEvent avgOut (fun b => b = true) = pTrue := by
    unfold probEvent; rw [Fintype.sum_bool]; simp [hp_true]
  have hpe_false : probEvent avgOut (fun b => !b = true) = 1 - pTrue := by
    unfold probEvent; rw [Fintype.sum_bool]; simp [hp_false]
  let Dk := iidProbDist Bool k avgOut
  let Xk : Fin k → (Fin k → Bool) → Bool := fun g bs => bs g
  have hhc : ∀ bs : Fin k → Bool,
      (Finset.univ.filter fun g : Fin k => bs g = true).card = hitCount Xk bs := fun bs => rfl
  have hup_event :
      (mapProbDist (fun bs : Fin k → Bool => decide (thresh ≤ hitCount Xk bs)) Dk).p true ≤
        probEvent Dk (fun bs => γ * (k : ℝ) ≤ (hitCount Xk bs : ℝ)) := by
    unfold mapProbDist probEvent
    refine Finset.sum_le_sum fun bs _ => ?_
    by_cases hc : thresh ≤ hitCount Xk bs
    · have hcr : γ * (k : ℝ) ≤ (hitCount Xk bs : ℝ) := by rw [← hγ_eq]; exact_mod_cast hc
      simp [hc, hcr]
    · simp only [hc, ↓reduceIte, decide_false, Bool.false_eq_true]
      split_ifs <;> [exact Dk.nonneg bs; exact le_rfl]
  have hlo_event :
      (mapProbDist (fun bs : Fin k → Bool => decide (thresh ≤ hitCount Xk bs)) Dk).p false ≤
        probEvent Dk (fun bs => (hitCount Xk bs : ℝ) ≤ γ * (k : ℝ)) := by
    unfold mapProbDist probEvent
    refine Finset.sum_le_sum fun bs _ => ?_
    by_cases hc : thresh ≤ hitCount Xk bs
    · simp only [hc, ↓reduceIte, decide_true, Bool.true_eq_false]
      split_ifs <;> [exact Dk.nonneg bs; exact le_rfl]
    · have hle : hitCount Xk bs ≤ thresh := Nat.le_of_lt (Nat.lt_of_not_le hc)
      have hcr : (hitCount Xk bs : ℝ) ≤ γ * (k : ℝ) := by rw [← hγ_eq]; exact_mod_cast hle
      simp [hc, hcr]
  cases hv : ver4 x y
  · have hle : pTrue ≤ p0 := h0 x y hv
    have hAll := iid_hasAllSubsetProdBound avgOut (fun (_ : Fin k) b => b = true)
      hp0 (fun _ => hpe_true.le.trans hle)
    have hAll' : IK10MomentMethodChernoffCore.HasAllSubsetProdBound Dk Xk p0 := by
      have hEq : (fun (i : Fin k) (f : Fin k → Bool) => decide (f i = true)) = Xk :=
        funext fun i => funext fun f => by cases h : f i <;> simp [Xk, h]
      exact hEq ▸ hAll
    have hhoeff := ik10_hoeffding_upper Dk Xk hp0 hp0γ hγ_le_1 hAll'
    change (mapProbDist (fun bs : Fin k → Bool =>
      decide (thresh ≤ (Finset.univ.filter fun g : Fin k => bs g = true).card)) Dk).p true ≤ 1 / 16
    simp_rw [hhc]
    exact le_trans hup_event (le_trans hhoeff hexp0)
  · have hge : p1 ≤ pTrue := h1 x y hv
    have hComp := iid_hasAllSubsetProdBound avgOut (fun (_ : Fin k) b => !b = true)
      (sub_nonneg.mpr hp1) (fun _ => by linarith [hpe_false])
    have hComp' :
        IK10MomentMethodChernoffCore.HasAllSubsetProdBound Dk (fun i ω => !Xk i ω) (1 - p1) := by
      have hEq : (fun (i : Fin k) (f : Fin k → Bool) => decide ((!decide (f i = true)) = true)) =
          (fun i ω => !Xk i ω) :=
        funext fun i => funext fun f => by cases h : f i <;> simp [Xk, h]
      exact hEq ▸ hComp
    have hhoeff := ik10_hoeffding_lower Dk Xk hγ_nneg hγp1 hp1 hComp'
    change (mapProbDist (fun bs : Fin k → Bool =>
      decide (thresh ≤ (Finset.univ.filter fun g : Fin k => bs g = true).card)) Dk).p false ≤ 1 / 16
    simp_rw [hhc]
    exact le_trans hlo_event (le_trans hhoeff hexp1)

-- `576`-fold Hoeffding threshold separation for both `Case 1` (`target = false`, `thresh = 240`)
-- and `Case 2` (`target = true`, `thresh = 336`).
private theorem abdk21_repeat576_hoeffding (Q : PubCoinProtocol 2 (Fin 4)) (hC : 0 < Q.C)
    (target : Bool) (thresh : Nat)
    (hCase : (target = false ∧ thresh = 240 ∧
        (∀ x y : Fin 4, ver4 x y = false →
          (∑ r : Q.PubCoin, Q.pubDist.p r * ((Q.fixPub r).evalOutDist ![x, y]).p true) ≤ 1 / 3) ∧
        (∀ x y : Fin 4, ver4 x y = true →
          1 / 2 ≤ ∑ r : Q.PubCoin, Q.pubDist.p r * ((Q.fixPub r).evalOutDist ![x, y]).p true)) ∨
      (target = true ∧ thresh = 336 ∧
        (∀ x y : Fin 4, ver4 x y = false →
          (∑ r : Q.PubCoin, Q.pubDist.p r * ((Q.fixPub r).evalOutDist ![x, y]).p true) ≤ 1 / 2) ∧
        (∀ x y : Fin 4, ver4 x y = true →
          2 / 3 ≤ ∑ r : Q.PubCoin, Q.pubDist.p r * ((Q.fixPub r).evalOutDist ![x, y]).p true))) :
    pubComputesVer4 (repeatPubCoin Q hC 576 thresh) (1 / 16) := by
  rcases hCase with ⟨_, rfl, h0, h1⟩ | ⟨_, rfl, h0, h1⟩
  · refine abdk21_repeatK_hoeffding Q hC 576 240 (1 / 3) (5 / 12) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h0 h1 ?_ ?_
    · exact le_trans (le_of_eq (by congr 1; norm_num)) real_exp_neg_eight_le_one_sixteenth
    · exact le_trans (le_of_eq (by congr 1; norm_num)) real_exp_neg_eight_le_one_sixteenth
  · refine abdk21_repeatK_hoeffding Q hC 576 336 (1 / 2) (7 / 12) (2 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h0 h1 ?_ ?_
    · exact le_trans (le_of_eq (by congr 1; norm_num)) real_exp_neg_eight_le_one_sixteenth
    · exact le_trans (le_of_eq (by congr 1; norm_num)) real_exp_neg_eight_le_one_sixteenth

-- Factored `Case 1` simulation bound for `abdk21_theorem13_ver4_rel`.
private theorem abdk21_thm13_case1 {n C : Nat} {O : Type}
    (R : Assignment n → O → Prop) [DecidableRel R]
    (P_raw : RandCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) O)
    (hC_pos : 0 < C) (hcost : P_raw.cost ≤ C)
    (herr_prob : ∀ (q : Assignment n) (x : (Fin n → Fin 4) × (Fin n → Fin 4)),
      (∀ i, ver4 (x.1 i) (x.2 i) = q i) →
      2 / 3 ≤ P_raw.expect fun π => if R q (π.eval x.1 x.2) then (1 : ℝ) else 0)
    (z v : Assignment n) (B1 : Finset (Fin n))
    (hsO : ∀ i ∈ B1, (!z i) = v i) (hr1 : ∀ i ∉ B1, v i = z i)
    (hC1 : (∑ x, (unifProdFiber ver4 ver4_fiber_nonempty v).p x *
      (P_raw.expect fun π => if R z (π.eval x.1 x.2) then (1 : ℝ) else 0)) ≤ 1 / 2) :
    (1 / 18432 : ℝ) ≤ ∑ i ∈ B1, qPrime (randCommToBoolPubCoin P_raw C (fun _ => false)) z i := by
  let P1 := randCommToBoolPubCoin P_raw C (fun o => !decide (R z o))
  have hC1_pos : 0 < P1.C := by dsimp [P1, randCommToBoolPubCoin]; omega
  let Q1 := singleRunSim P1 B1 z z
  have hQC1 : 0 < Q1.C := hC1_pos
  have hq1_eq : qPrime P1 z = qPrime (randCommToBoolPubCoin P_raw C (fun _ => false)) z := rfl
  have hsT : ∀ i ∈ B1, (if false then !z i else z i) = z i := fun _ _ => rfl
  have hsOpp : ∀ i ∈ B1, (if !false then !z i else z i) = v i := fun i hi => by
    simpa only [Bool.not_false, ↓reduceIte] using hsO i hi
  have hP1 : ∀ x : (Fin n → Fin 4) × (Fin n → Fin 4),
      (∑ r : P1.PubCoin, P1.pubDist.p r * ((P1.fixPub r).evalOutDist ![x.1, x.2]).p true) =
      1 - (P_raw.expect fun π => if R z (π.eval x.1 x.2) then (1 : ℝ) else 0) := fun x => by
    have he := randCommToBoolPubCoin_evalOut_prob P_raw C hcost (fun o => !decide (R z o)) x.1 x.2 true
    have he' : (∑ r : P1.PubCoin, P1.pubDist.p r * ((P1.fixPub r).evalOutDist ![x.1, x.2]).p true) =
        P_raw.expect fun π => if (!decide (R z (π.eval x.1 x.2))) = true then (1 : ℝ) else 0 := he
    have hnot_eq : (P_raw.expect fun π =>
        if (!decide (R z (π.eval x.1 x.2))) = true then (1 : ℝ) else 0) =
        P_raw.expect fun π => if R z (π.eval x.1 x.2) then (0 : ℝ) else 1 := by
      unfold PNP.RandomizedQueryAndCommCore.FinDist.expect
      congr 1
      refine List.map_congr_left fun e _ => by by_cases hrz : R z (e.2.eval x.1 x.2) <;> simp [hrz]
    have hs := randComm_expect_split P_raw (fun π => R z (π.eval x.1 x.2))
    linarith
  have heval1 : ∀ a b : Fin 4,
      ∑ rPub : Q1.PubCoin, Q1.pubDist.p rPub * ((Q1.fixPub rPub).evalOutDist ![a, b]).p true =
        1 - ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4),
          (unifProdFiber ver4 ver4_fiber_nonempty (if ver4 a b = false then z else v)).p xy *
          (P_raw.expect fun π => if R z (π.eval xy.1 xy.2) then (1 : ℝ) else 0) := by
    intro a b
    rw [singleRunSim_evalOut_prob P1 B1 z z v false hsT hsOpp hr1 a b]
    let μt := unifProdFiber ver4 ver4_fiber_nonempty (if ver4 a b = false then z else v)
    calc ∑ r : P1.PubCoin, P1.pubDist.p r *
          ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4),
            μt.p xy * ((P1.fixPub r).evalOutDist ![xy.1, xy.2]).p true
        = ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4), μt.p xy *
            ∑ r : P1.PubCoin, P1.pubDist.p r * ((P1.fixPub r).evalOutDist ![xy.1, xy.2]).p true := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xy _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4), μt.p xy *
            (1 - P_raw.expect fun π => if R z (π.eval xy.1 xy.2) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun xy _ => by rw [hP1 xy]
      _ = 1 - ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4), μt.p xy *
            (P_raw.expect fun π => if R z (π.eval xy.1 xy.2) then (1 : ℝ) else 0) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, μt.sum_one]
  have hQ1_ver : pubComputesVer4 (repeatPubCoin Q1 hQC1 576 240) (1 / 16) := by
    refine abdk21_repeat576_hoeffding Q1 hQC1 false 240 (Or.inl ⟨rfl, rfl, ?_, ?_⟩)
    · intro a b hab
      rw [heval1 a b]
      simp only [hab, ↓reduceIte]
      have hex : ∀ x : (Fin n → Fin 4) × (Fin n → Fin 4),
          (unifProdFiber ver4 ver4_fiber_nonempty z).p x *
            (P_raw.expect fun π => if R z (π.eval x.1 x.2) then (1 : ℝ) else 0) ≥
          (unifProdFiber ver4 ver4_fiber_nonempty z).p x * (2 / 3 : ℝ) := fun x => by
        rcases ((unifProdFiber ver4 ver4_fiber_nonempty z).nonneg x).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hx : ∀ i, ver4 (x.1 i) (x.2 i) = z i := fun i => by
            by_contra hne
            have hp0 : (unifProdFiber ver4 ver4_fiber_nonempty z).p x = 0 := by
              rw [show (unifProdFiber ver4 ver4_fiber_nonempty z).p x =
                  (unifProdFiber ver4 ver4_fiber_nonempty z).p (x.1, x.2) from rfl, unifProdFiber_p]
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [unifFiber_p, hne])
            linarith
          exact mul_le_mul_of_nonneg_left (herr_prob z x hx)
            ((unifProdFiber ver4 ver4_fiber_nonempty z).nonneg x)
      have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => hex x
      rw [← Finset.sum_mul, (unifProdFiber ver4 ver4_fiber_nonempty z).sum_one, one_mul] at hs
      linarith
    · intro a b hab
      rw [heval1 a b]
      simp only [hab, Bool.true_eq_false, ↓reduceIte]
      linarith [hC1]
  have hL11 := abdk21_lemma11_ver4_at_sixteenth (repeatPubCoin Q1 hQC1 576 240) hQ1_ver
  have hrep_ic := repeatPubCoin_pubInfoCost2_le hQC1 576 240
    (unifFiber ver4 false (ver4_fiber_nonempty false))
  have hrep_ic' : pubInfoCost2 (repeatPubCoin Q1 hQC1 576 240)
      (unifFiber ver4 false (ver4_fiber_nonempty false)) ≤
      (576 : ℝ) * pubInfoCost2 Q1 (unifFiber ver4 false (ver4_fiber_nonempty false)) := by
    simpa using hrep_ic
  have hsim_ic := singleRunSim_pubInfoCost2_le P1 B1 z z false hsT
  rw [← hq1_eq]
  linarith [hL11.1, hrep_ic', hsim_ic]

-- Factored `Case 2` simulation bound for `abdk21_theorem13_ver4_rel`.
private theorem abdk21_thm13_case2 {n C : Nat} {O : Type}
    (R : Assignment n → O → Prop) [DecidableRel R]
    (P_raw : RandCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) O)
    (hC_pos : 0 < C) (hcost : P_raw.cost ≤ C)
    (herr_prob : ∀ (q : Assignment n) (x : (Fin n → Fin 4) × (Fin n → Fin 4)),
      (∀ i, ver4 (x.1 i) (x.2 i) = q i) →
      2 / 3 ≤ P_raw.expect fun π => if R q (π.eval x.1 x.2) then (1 : ℝ) else 0)
    (w v : Assignment n) (B2 : Finset (Fin n))
    (hsO : ∀ i ∈ B2, (!w i) = v i) (hr2 : ∀ i ∉ B2, v i = w i)
    (hC2 : (∑ x, (unifProdFiber ver4 ver4_fiber_nonempty v).p x *
      (P_raw.expect fun π => if R w (π.eval x.1 x.2) then (1 : ℝ) else 0)) ≤ 1 / 2) :
    (1 / 18432 : ℝ) ≤ ∑ i ∈ B2, qPrime (randCommToBoolPubCoin P_raw C (fun _ => false)) w i := by
  let P2 := randCommToBoolPubCoin P_raw C (fun o => decide (R w o))
  have hC2_pos : 0 < P2.C := by dsimp [P2, randCommToBoolPubCoin]; omega
  let sB2 : Assignment n := fun i => !w i
  let Q2 := singleRunSim P2 B2 sB2 w
  have hQC2 : 0 < Q2.C := hC2_pos
  have hq2_eq : qPrime P2 w = qPrime (randCommToBoolPubCoin P_raw C (fun _ => false)) w := rfl
  have hsT : ∀ i ∈ B2, (if true then !sB2 i else sB2 i) = w i := fun i _ => by simp [sB2]
  have hsOpp : ∀ i ∈ B2, (if !true then !sB2 i else sB2 i) = v i := fun i hi => by
    simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sB2] using hsO i hi
  have hP2 : ∀ x : (Fin n → Fin 4) × (Fin n → Fin 4),
      (∑ r : P2.PubCoin, P2.pubDist.p r * ((P2.fixPub r).evalOutDist ![x.1, x.2]).p true) =
      P_raw.expect fun π => if R w (π.eval x.1 x.2) then (1 : ℝ) else 0 := fun x => by
    have he := randCommToBoolPubCoin_evalOut_prob P_raw C hcost (fun o => decide (R w o)) x.1 x.2 true
    have he' : (∑ r : P2.PubCoin, P2.pubDist.p r * ((P2.fixPub r).evalOutDist ![x.1, x.2]).p true) =
        P_raw.expect fun π => if decide (R w (π.eval x.1 x.2)) = true then (1 : ℝ) else 0 := he
    simpa [decide_eq_true_eq] using he'
  have heval2 : ∀ a b : Fin 4,
      ∑ rPub : Q2.PubCoin, Q2.pubDist.p rPub * ((Q2.fixPub rPub).evalOutDist ![a, b]).p true =
        ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4),
          (unifProdFiber ver4 ver4_fiber_nonempty (if ver4 a b = true then w else v)).p xy *
          (P_raw.expect fun π => if R w (π.eval xy.1 xy.2) then (1 : ℝ) else 0) := by
    intro a b
    rw [singleRunSim_evalOut_prob P2 B2 sB2 w v true hsT hsOpp hr2 a b]
    let μt := unifProdFiber ver4 ver4_fiber_nonempty (if ver4 a b = true then w else v)
    calc ∑ r : P2.PubCoin, P2.pubDist.p r *
          ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4),
            μt.p xy * ((P2.fixPub r).evalOutDist ![xy.1, xy.2]).p true
        = ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4), μt.p xy *
            ∑ r : P2.PubCoin, P2.pubDist.p r * ((P2.fixPub r).evalOutDist ![xy.1, xy.2]).p true := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xy _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ xy : (Fin n → Fin 4) × (Fin n → Fin 4), μt.p xy *
            (P_raw.expect fun π => if R w (π.eval xy.1 xy.2) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun xy _ => by rw [hP2 xy]
  have hQ2_ver : pubComputesVer4 (repeatPubCoin Q2 hQC2 576 336) (1 / 16) := by
    refine abdk21_repeat576_hoeffding Q2 hQC2 true 336 (Or.inr ⟨rfl, rfl, ?_, ?_⟩)
    · intro a b hab
      rw [heval2 a b]
      simp only [hab, Bool.false_eq_true, ↓reduceIte]
      exact hC2
    · intro a b hab
      rw [heval2 a b]
      simp only [hab, ↓reduceIte]
      have hex : ∀ x : (Fin n → Fin 4) × (Fin n → Fin 4),
          (unifProdFiber ver4 ver4_fiber_nonempty w).p x * (2 / 3 : ℝ) ≤
          (unifProdFiber ver4 ver4_fiber_nonempty w).p x *
            (P_raw.expect fun π => if R w (π.eval x.1 x.2) then (1 : ℝ) else 0) := fun x => by
        rcases ((unifProdFiber ver4 ver4_fiber_nonempty w).nonneg x).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hx : ∀ i, ver4 (x.1 i) (x.2 i) = w i := fun i => by
            by_contra hne
            have hp0 : (unifProdFiber ver4 ver4_fiber_nonempty w).p x = 0 := by
              rw [show (unifProdFiber ver4 ver4_fiber_nonempty w).p x =
                  (unifProdFiber ver4 ver4_fiber_nonempty w).p (x.1, x.2) from rfl, unifProdFiber_p]
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [unifFiber_p, hne])
            linarith
          exact mul_le_mul_of_nonneg_left (herr_prob w x hx)
            ((unifProdFiber ver4 ver4_fiber_nonempty w).nonneg x)
      have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => hex x
      rw [← Finset.sum_mul, (unifProdFiber ver4 ver4_fiber_nonempty w).sum_one, one_mul] at hs
      linarith
  have hL11 := abdk21_lemma11_ver4_at_sixteenth (repeatPubCoin Q2 hQC2 576 336) hQ2_ver
  have hrep_ic := repeatPubCoin_pubInfoCost2_le hQC2 576 336
    (unifFiber ver4 true (ver4_fiber_nonempty true))
  have hrep_ic' : pubInfoCost2 (repeatPubCoin Q2 hQC2 576 336)
      (unifFiber ver4 true (ver4_fiber_nonempty true)) ≤
      (576 : ℝ) * pubInfoCost2 Q2 (unifFiber ver4 true (ver4_fiber_nonempty true)) := by
    simpa using hrep_ic
  have hsim_ic := singleRunSim_pubInfoCost2_le P2 B2 sB2 w true hsT
  rw [← hq2_eq]
  linarith [hL11.2, hrep_ic', hsim_ic]

/-- **ABDK21 `Theorem 13` (`abdk21_theorem13_ver4_rel`):**
For every search relation `R : Assignment n → O → Prop`,
if `R_{1/3}^{cc}(R ∘ ver4^n) ≤ C`, then `CAdv(R) ≤ 73728 * C`. -/
theorem abdk21_theorem13_ver4_rel {n C : Nat} {O : Type}
    (R : Assignment n → O → Prop)
    (h : HasRandRelCCCost (liftedRel R ver4) (1 / 3) C) :
    CAdvRel R ≤ 73728 * (C : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos C with rfl | hC_pos
  · rw [hasRandRelCCCost_zero_implies_cadv_zero R h]
    norm_num
  · obtain ⟨P_raw, hcost, herr⟩ := h
    let Pbase := randCommToBoolPubCoin P_raw C (fun _ => false)
    let qStar : Assignment n → Fin n → ℝ := fun z i => 18432 * qPrime Pbase z i
    have hfeas : CAdvFeasibleRel R qStar := by
      refine ⟨fun z i => mul_nonneg (by norm_num) (qPrime_nonneg Pbase z i), ?_⟩
      intro z w hdisj
      let B : Finset (Fin n) := Finset.univ.filter fun i => z i ≠ w i
      let B1 : Finset (Fin n) := B.filter fun i => qPrime Pbase z i ≤ qPrime Pbase w i
      let B2 : Finset (Fin n) := B.filter fun i => ¬ (qPrime Pbase z i ≤ qPrime Pbase w i)
      let v : Assignment n := fun i => if i ∈ B1 then w i else z i
      have hv_split : ∀ i ∉ B1, v i = z i := fun i hi => ite_eq_right_iff.mpr fun hm => absurd hm hi
      have hdisj_v : (∑ x : (Fin n → Fin 4) × (Fin n → Fin 4),
          (unifProdFiber ver4 ver4_fiber_nonempty v).p x *
            (P_raw.expect fun π => if R z (π.eval x.1 x.2) then 0 else 1)) +
          (∑ x : (Fin n → Fin 4) × (Fin n → Fin 4),
          (unifProdFiber ver4 ver4_fiber_nonempty v).p x *
            (P_raw.expect fun π => if R w (π.eval x.1 x.2) then 0 else 1)) ≥ 1 := by
        rw [← Finset.sum_add_distrib]
        simp_rw [← mul_add]
        calc ∑ x, (unifProdFiber ver4 ver4_fiber_nonempty v).p x *
              ((P_raw.expect fun π => if R z (π.eval x.1 x.2) then 0 else 1) +
               (P_raw.expect fun π => if R w (π.eval x.1 x.2) then 0 else 1))
            ≥ ∑ x, (unifProdFiber ver4 ver4_fiber_nonempty v).p x * 1 := by
              refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
                ((unifProdFiber ver4 ver4_fiber_nonempty v).nonneg x)
              unfold PNP.RandomizedQueryAndCommCore.FinDist.expect
              have hcomb : ∀ L : List (ℝ × DetCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) O),
                  (∀ e ∈ L, 0 ≤ e.1) →
                  (L.map Prod.fst).sum ≤
                    (L.map fun e => e.1 * if R z (e.2.eval x.1 x.2) then 0 else 1).sum +
                    (L.map fun e => e.1 * if R w (e.2.eval x.1 x.2) then 0 else 1).sum := by
                intro L hnn
                induction L with
                | nil => simp
                | cons e rest ih =>
                    have h1 := ih fun e' he' => hnn e' (List.mem_cons_of_mem _ he')
                    have he := hnn e List.mem_cons_self
                    have hle : e.1 ≤ e.1 * (if R z (e.2.eval x.1 x.2) then 0 else 1) +
                        e.1 * (if R w (e.2.eval x.1 x.2) then 0 else 1) := by
                      by_cases hrz : R z (e.2.eval x.1 x.2)
                      · have hnw : ¬ R w (e.2.eval x.1 x.2) := fun hw =>
                          hdisj.2.2 (e.2.eval x.1 x.2) ⟨hrz, hw⟩
                        simp [hrz, hnw]
                      · simp only [hrz, ↓reduceIte, mul_one]; split_ifs <;> linarith
                    simp only [List.map_cons, List.sum_cons]; linarith
              have hres := hcomb P_raw.entries P_raw.nonneg
              rw [P_raw.sum_one] at hres
              exact hres
          _ = 1 := by simp [(unifProdFiber ver4 ver4_fiber_nonempty v).sum_one]
      have hCase1_or_2 :
          (∑ x, (unifProdFiber ver4 ver4_fiber_nonempty v).p x *
            (P_raw.expect fun π => if R z (π.eval x.1 x.2) then (1 : ℝ) else 0) ≤ 1 / 2) ∨
          (∑ x, (unifProdFiber ver4 ver4_fiber_nonempty v).p x *
            (P_raw.expect fun π => if R w (π.eval x.1 x.2) then (1 : ℝ) else 0) ≤ 1 / 2) := by
        have hcomp : ∀ (u : Assignment n) (q : Assignment n),
            (∑ x, (unifProdFiber ver4 ver4_fiber_nonempty u).p x *
              (P_raw.expect fun π => if R q (π.eval x.1 x.2) then (1 : ℝ) else 0)) +
            (∑ x, (unifProdFiber ver4 ver4_fiber_nonempty u).p x *
              (P_raw.expect fun π => if R q (π.eval x.1 x.2) then (0 : ℝ) else 1)) = 1 := by
          intro u q
          rw [← Finset.sum_add_distrib]
          have hs : ∀ x : (Fin n → Fin 4) × (Fin n → Fin 4),
              (P_raw.expect fun π => if R q (π.eval x.1 x.2) then (1 : ℝ) else 0) +
              (P_raw.expect fun π => if R q (π.eval x.1 x.2) then (0 : ℝ) else 1) = 1 := fun x =>
            randComm_expect_split P_raw (fun π => R q (π.eval x.1 x.2))
          simp_rw [← mul_add, hs, mul_one, (unifProdFiber ver4 ver4_fiber_nonempty u).sum_one]
        by_contra hboth
        push Not at hboth
        linarith [hcomp v z, hcomp v w, hdisj_v]
      have hB_bound : (1 / 18432 : ℝ) ≤ ∑ i ∈ B, min (qPrime Pbase z i) (qPrime Pbase w i) := by
        have hB_split : (∑ i ∈ B, min (qPrime Pbase z i) (qPrime Pbase w i)) =
            (∑ i ∈ B1, qPrime Pbase z i) + ∑ i ∈ B2, qPrime Pbase w i := by
          have hdisjB : Disjoint B1 B2 := Finset.disjoint_filter.mpr fun i _ h1 h2 => h2 h1
          have hunion : B1 ∪ B2 = B := by
            ext i; simp only [Finset.mem_union, B1, B2, Finset.mem_filter]; tauto
          rw [← hunion, Finset.sum_union hdisjB]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => min_eq_left (Finset.mem_filter.mp hi).2
          · refine Finset.sum_congr rfl fun i hi =>
              min_eq_right (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
        have hnn1 : 0 ≤ ∑ i ∈ B1, qPrime Pbase z i :=
          Finset.sum_nonneg fun i _ => qPrime_nonneg Pbase z i
        have hnn2 : 0 ≤ ∑ i ∈ B2, qPrime Pbase w i :=
          Finset.sum_nonneg fun i _ => qPrime_nonneg Pbase w i
        have herr_prob : ∀ (q : Assignment n) (x : (Fin n → Fin 4) × (Fin n → Fin 4)),
            (∀ i, ver4 (x.1 i) (x.2 i) = q i) →
            2 / 3 ≤ P_raw.expect fun π => if R q (π.eval x.1 x.2) then (1 : ℝ) else 0 := by
          intro q x hx
          have her := herr x.1 x.2
          have hrel_eq : P_raw.relErrProb (liftedRel R ver4) x.1 x.2 =
              P_raw.expect fun π => if R q (π.eval x.1 x.2) then (0 : ℝ) else 1 := by
            unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb
              PNP.RandomizedQueryAndCommCore.FinDist.expect
            congr 1
            refine List.map_congr_left fun e _ => ?_
            have hfun : (fun i => ver4 (x.1 i) (x.2 i)) = q := funext hx
            simp [liftedRel, hfun]
          have hsum1 := randComm_expect_split P_raw (fun π => R q (π.eval x.1 x.2))
          linarith
        rcases hCase1_or_2 with hC1 | hC2
        · have hsO : ∀ i ∈ B1, (!z i) = v i := fun i hi => by
            simp only [v, hi, ↓reduceIte]
            have hne : z i ≠ w i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            cases hzi : z i <;> cases hwi : w i <;> simp_all
          have hB1 := abdk21_thm13_case1 R P_raw hC_pos hcost herr_prob z v B1 hsO hv_split hC1
          linarith
        · have hsO : ∀ i ∈ B2, (!w i) = v i := fun i hi => by
            have hnB1 : i ∉ B1 := fun h1 => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp h1).2
            have hne : z i ≠ w i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            simp only [v, hnB1, ↓reduceIte]
            cases hzi : z i <;> cases hwi : w i <;> simp_all
          have hr2 : ∀ i ∉ B2, v i = w i := fun i hi => by
            by_cases h1 : i ∈ B1
            · simp [v, h1]
            · have hnB : i ∉ B := fun hB => by
                by_cases hq : qPrime Pbase z i ≤ qPrime Pbase w i
                · exact h1 (Finset.mem_filter.mpr ⟨hB, hq⟩)
                · exact hi (Finset.mem_filter.mpr ⟨hB, hq⟩)
              have hzw : z i = w i := by
                by_contra hne; exact hnB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              simp [v, h1, hzw]
          have hB2 := abdk21_thm13_case2 R P_raw hC_pos hcost herr_prob w v B2 hsO hr2 hC2
          linarith
      have hmin : (∑ i : Fin n, if z i ≠ w i then min (qStar z i) (qStar w i) else 0) =
          18432 * ∑ i ∈ B, min (qPrime Pbase z i) (qPrime Pbase w i) := by
        calc (∑ i : Fin n, if z i ≠ w i then min (qStar z i) (qStar w i) else 0)
            = ∑ i ∈ B, min (qStar z i) (qStar w i) := by
              rw [← Finset.sum_filter]
          _ = ∑ i ∈ B, 18432 * min (qPrime Pbase z i) (qPrime Pbase w i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [qStar]
              rw [← mul_min_of_nonneg _ _ (by norm_num)]
          _ = _ := (Finset.mul_sum _ _ _).symm
      rw [hmin]
      linarith
    refine cadvRel_le_of_scheme R qStar hfeas fun z => ?_
    calc ∑ i : Fin n, qStar z i
        = 18432 * ∑ i : Fin n, qPrime Pbase z i := (Finset.mul_sum _ _ _).symm
      _ ≤ 18432 * (2 * (Pbase.C : ℝ)) := mul_le_mul_of_nonneg_left (qPrime_sum_le Pbase z) (by norm_num)
      _ = 73728 * (C : ℝ) := by
          have hCeq : (Pbase.C : ℝ) = 2 * (C : ℝ) := by
            dsimp [Pbase, randCommToBoolPubCoin]; push_cast; ring
          rw [hCeq]; ring

/-- **ABDK21 `Theorem 13` via `[ABDK21-E1]` Amplification (`abdk21_theorem13_ver4_partial_via_amp`):**
if `R_{1/3}^{cc}(f ∘ ver4^n) ≤ C`, then `randComm_majority_amplify_partial` amplifies error to
`≤ 1 / 32` (`≤ 1 / 3`) in communication `65 * C`, yielding `CAdv(f) ≤ 4792320 * C`, while direct
midpoint-threshold `Theorem 13` simultaneously gives `CAdv(f) ≤ 73728 * C`. -/
theorem abdk21_theorem13_ver4_partial_via_amp {n C : Nat} (f : PartialBoolFn n)
    (h : HasRandRelCCCost (liftedPartial f ver4) (1 / 3) C) :
    CAdvPartial f ≤ 4792320 * (C : ℝ) ∧ CAdvPartial f ≤ 73728 * (C : ℝ) := by
  have hamp := randComm_majority_amplify_partial f h
  obtain ⟨P, hcost, herr⟩ := hamp
  have hthird : HasRandRelCCCost (liftedPartial f ver4) (1 / 3) (65 * C) :=
    ⟨P, hcost, fun x y => le_trans (herr x y) (by norm_num)⟩
  have h1 := abdk21_theorem13_ver4_rel (partialToRel f) hthird
  have h2 := abdk21_theorem13_ver4_rel (partialToRel f) h
  refine ⟨?_, h2⟩
  calc CAdvPartial f ≤ 73728 * ((65 * C : Nat) : ℝ) := h1
    _ = 4792320 * (C : ℝ) := by push_cast; ring

/-- **ABDK21 Main Classical Lifting Theorem (`Theorem 1`):**
For both search relations `R : Assignment n → O → Prop` and partial Boolean functions
`f : PartialBoolFn n`, bounded-error randomized communication complexity of `· ∘ ver4^n` satisfies
`R_{1/3}^{cc}(R ∘ ver4^n) ≥ CAdv(R) / 73728` (equivalently `CAdv(R) ≤ 73728 * C`), and likewise
`CAdv(f) ≤ 73728 * C` whenever `f ∘ ver4^n` has an `ε ≤ 1/3` randomized protocol of cost `C`. -/
theorem abdk21_theorem1_ver4 {n C : Nat} {O : Type}
    (R : Assignment n → O → Prop) (f : PartialBoolFn n)
    (hR : HasRandRelCCCost (liftedRel R ver4) (1 / 3) C)
    (hf : ∃ P : RandCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) Bool,
      P.cost ≤ C ∧ ∀ x y, f.Dom (fun i => ver4 (x i) (y i)) →
        P.fnErrProb (fun x y => f.val (fun i => ver4 (x i) (y i))) x y ≤ 1 / 3) :
    CAdvRel R ≤ 73728 * (C : ℝ) ∧ CAdvPartial f ≤ 73728 * (C : ℝ) := by
  exact ⟨abdk21_theorem13_ver4_rel R hR,
    abdk21_theorem13_ver4_rel (partialToRel f) (hasRandCCCost_to_partialRel f (by norm_num) hf)⟩

end Theorem13AndTheorem1

end PNP.ABDK21ConstantGadgetLiftingCore
