/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import PNP.BGKW20NoisyQueryCore
import PNP.ConicalJuntaAndNonnegRankCore

/-!
# `WAPP` `Maj ◦ GapOr^n` Separation and Conical-Junta Non-Robustness

This module formalizes Section 1.2 and Section 3 of Ben-David, Göös, Kothari, and Watson
(*"When Is Amplification Necessary for Composition in Randomized Query Complexity?"*,
*APPROX/RANDOM 2020*, LIPIcs Vol. 176, pp. 28:1–28:16,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.28`):

1. **`Fact 8` (`[BGKW20-E3]`) — Both General (`0 < ε ≤ 1 / 10`) & Rational Witness:**
   - Proves `fact8_e3_two_sqrt_ineq` (`δ = 2√ε`) and `fact8_e3_sqrt_two_eps_ineq` (`√(2ε)`) for
     all `0 < ε ≤ 1/10`, refutes `ε = 3/10` (`441/500 < 1` and `63/80 < 1`), verifies the exact
     root-free rational witness `(p = 1/6, ε = 1/36, δ = 1/3)` (`fact8_e3_concrete_witness`), and
     proves the finite-list `Fact 8` splitting lemma `fact8_prob_list_splitting`.
2. **`Fact 7` (`WAPP` Conjunction Extraction) & `ConicalJunta` Bridge:**
   - Proves `fact7_wapp_conjunction_extraction_rat`, its `0 < ε ≤ 1 / 10` (`2√ε`) specialization,
     and its `ε = 1/36, δ = 1/3` rational specialization, plus `hasWAPPDepth_implies_hasApproxConicalDeg`
     and `hasZeroOnZerosApproxConicalDeg_implies_approx` into `PNP.ConicalJuntaAndNonnegRankCore`.
3. **`Fact 9` (`GapOr_m` Distribution) & `WAPP_{1/n}(GapOr_m) = Ω(log n)`:**
   - Defines `gapOrDist`, proves `C(G_0) ∈ {0, 1}` and `C(G_1) ≥ 3^{-w}` for `2 ∣ m`, `w ≤ m / 4`
     (`fact9_gapOr_conjunction`), and derives `WAPP_{1/n}(GapOr_m) = Ω(log n)`.
4. **`Claim 10`, `Claim 11`, & `[BGKW20-E4]` Pure-`ℚ` Bounds (`n ≥ 1024`, `3^5 < 2^8`):**
   - Proves `claim11_cauchy_schwarz` (`(∑ α_k)(∑ α_k β_k^2) ≥ (∑ α_k β_k)^2`), the mixture
     factorization `subcubeProb (majGapOrDist ...) c = p_ζ * c_B * q_ζ`, `Claim 10(i)`, root-free
     `Claim 10(ii)` (`q_1^2 ≤ n * q_2^2` from `3^5 = 243 < 256 = 2^8` and `1024 ≤ n`), and
     `q_2 ≥ (9 / 10) * q*_2` (`1024 ≤ n`, `324 ≤ n`).
5. **`Theorem 4` (`WAPP_{1/36}(Maj ◦ GapOr^n) > (1/16) n log_2 n`) & `PostBPP` Contrast:**
   - Proves `theorem4_wapp_maj_gapOr_gt_logb`, its `Nat.log 2 n` corollary, and the `Observation 1`
     noise corollary `WAPP†_{1/36}(Maj_n) > (1/16) n log_2 n` (contrasted with
     `PostBPP_{1/3}(Maj_n ◦ GapMaj_m^n) ≤ n`).
-/

set_option autoImplicit false

namespace PNP.BGKW20WAPPOrGapOrSep

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth Subcube)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT HasRandRelDTDepth)
open PNP.ConicalJuntaAndNonnegRankCore (Cube ConicalTerm ConicalJunta boolInd
  HasApproxConicalDeg HasZeroOnZerosApproxConicalDeg listSum listSum_nonneg)
open PNP.BGKW20NoisyQueryCore

/-! ## Helpers: Finite Sums, Subcubes, Block Projections, & Weight Counting -/

/-- Probability that subcube `c : Subcube k α` evaluates to `true` under finite distribution
`D : FinDist (Assignment k)`. -/
def subcubeProb {k : Nat} {α : Type} (D : FinDist (Assignment k)) (c : Subcube k α) : ℝ :=
  D.expect fun x => if c.mem x then 1 else 0

/-- Support predicate stating every entry in `D` with positive weight satisfies `h.dom e.2` and
`h.val e.2 = z`. -/
def FinDistSupportedOnVal {k : Nat} (D : FinDist (Assignment k)) (h : PromiseBool k)
    (z : Bool) : Prop :=
  ∀ e ∈ D.entries, e.1 = 0 ∨ (h.dom e.2 ∧ h.val e.2 = z)

/-- Support predicate stating every entry in `D` with positive weight satisfies `h.dom e.2`. -/
def FinDistSupportedOnDom {k : Nat} (D : FinDist (Assignment k)) (h : PromiseBool k) : Prop :=
  ∀ e ∈ D.entries, e.1 = 0 ∨ h.dom e.2

private theorem list_sum_nonneg_of_all {l : List ℝ} (hl : ∀ r ∈ l, 0 ≤ r) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.sum_cons]
      exact add_nonneg (hl a List.mem_cons_self) (ih fun r hr => hl r (List.mem_cons_of_mem a hr))

private theorem subcubeProb_nonneg {k : Nat} {α : Type} (D : FinDist (Assignment k))
    (c : Subcube k α) : 0 ≤ subcubeProb D c := by
  dsimp only [subcubeProb, FinDist.expect]
  refine list_sum_nonneg_of_all fun r hr => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  exact mul_nonneg (D.nonneg e he) (by by_cases hm : c.mem e.2 = true <;> simp [hm])

private theorem list_sum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]

private theorem randDT_bool_id_expect_eq_subcubes {k : Nat} (T : RandDT k Bool)
    (D : FinDist (Assignment k)) :
    D.expect (fun x => T.eventProb id x) =
      ((T.entries.flatMap fun e =>
          (dtLeafSubcubes e.2).map fun c => (e.1, c)).map fun pc =>
          if pc.2.val = true then pc.1 * subcubeProb D pc.2 else 0).sum := by
  have hsingle : ∀ (x : Assignment k) (e : ℝ × QueryDT k Bool),
      (if e.2.eval x = true then e.1 else 0) =
      ((dtLeafSubcubes e.2).map fun c =>
        if c.val = true then if c.mem x then e.1 else 0 else 0).sum := by
    intro x e
    let g : Bool → ℝ := fun o => if o = true then e.1 else 0
    have hsum := dtLeafSubcubes_sum_eval e.2 x g
    have hcongr : (dtLeafSubcubes e.2).map (fun c => if c.mem x then g c.val else 0) =
        (dtLeafSubcubes e.2).map fun c =>
          if c.val = true then if c.mem x then e.1 else 0 else 0 := by
      refine List.map_congr_left fun c _ => ?_
      dsimp only [g]
      by_cases hcv : c.val = true <;> by_cases hcm : c.mem x = true <;> simp [hcv, hcm]
    rw [← hcongr, hsum]
  have hswap : ∀ (L : List (ℝ × QueryDT k Bool)),
      D.expect (fun x => (L.map fun e => if e.2.eval x = true then e.1 else 0).sum) =
      (L.map fun e => D.expect fun x => if e.2.eval x = true then e.1 else 0).sum := by
    intro L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil]; exact D.expect_const 0
    | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : D.expect (fun x =>
            (if e.2.eval x = true then e.1 else 0) +
            (rest.map fun e' => if e'.2.eval x = true then e'.1 else 0).sum) =
            D.expect (fun x => if e.2.eval x = true then e.1 else 0) +
            D.expect (fun x =>
              (rest.map fun e' => if e'.2.eval x = true then e'.1 else 0).sum) := by
          dsimp only [FinDist.expect]; clear * -
          induction D.entries with
          | nil => simp
          | cons d ds ihd => simp only [List.map_cons, List.sum_cons, ihd]; ring
        rw [hadd, ih]
  have hswap_sub : ∀ (p : ℝ) (L : List (Subcube k Bool)),
      D.expect (fun x => (L.map fun c => if c.val = true then if c.mem x then p else 0 else 0).sum) =
      (L.map fun c => if c.val = true then p * subcubeProb D c else 0).sum := by
    intro p L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil]; exact D.expect_const 0
    | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : D.expect (fun x =>
            (if c.val = true then if c.mem x then p else 0 else 0) +
            (cs.map fun c' => if c'.val = true then if c'.mem x then p else 0 else 0).sum) =
            D.expect (fun x => if c.val = true then if c.mem x then p else 0 else 0) +
            D.expect (fun x =>
              (cs.map fun c' => if c'.val = true then if c'.mem x then p else 0 else 0).sum) := by
          dsimp only [FinDist.expect]; clear * -
          induction D.entries with
          | nil => simp
          | cons d ds ihd => simp only [List.map_cons, List.sum_cons, ihd]; ring
        rw [hadd, ih]
        congr 1
        by_cases hcv : c.val = true
        · simp only [hcv, ↓reduceIte, subcubeProb]
          rw [← D.expect_const_mul]
          refine D.expect_congr fun ed _ => ?_
          by_cases hmem : c.mem ed.2 = true <;> simp [hmem]
        · simp only [hcv]; exact D.expect_const 0
  have hLHS : D.expect (fun x => T.eventProb id x) =
      (T.entries.map fun e => D.expect fun x => if e.2.eval x = true then e.1 else 0).sum := by
    rw [← hswap]
    refine D.expect_congr fun ed _ => ?_
    dsimp only [RandDT.eventProb, FinDist.prob, FinDist.expect]
    refine congrArg List.sum (List.map_congr_left fun et _ => ?_)
    by_cases he : et.2.eval ed.2 = true <;> simp [he]
  rw [hLHS, list_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [List.map_map]
  have hrew : D.expect (fun x => if e.2.eval x = true then e.1 else 0) =
      D.expect (fun x => ((dtLeafSubcubes e.2).map fun c =>
        if c.val = true then if c.mem x then e.1 else 0 else 0).sum) :=
    D.expect_congr fun ed _ => hsingle ed.2 e
  rw [hrew, hswap_sub]
  rfl

/-- Number of positive (`true`) literals fixed by `c : Subcube m α`. -/
def subcubePosCount {m : Nat} {α : Type} (c : Subcube m α) : Nat :=
  (c.fixed.toFinset.filter fun i => c.assign i = true).card

/-- Exact binomial count of assignments of Hamming weight `k` satisfying `c`:
`{ x : Assignment m | |x| = k ∧ c.mem x }.card = (m - w).choose (k - u)` whenever `u ≤ k`. -/
theorem subcubeHammingCard {m : Nat} {α : Type} (c : Subcube m α) (k : Nat)
    (hle : subcubePosCount c ≤ k) :
    (Finset.univ.filter fun x : Assignment m => hammingWt x = k ∧ c.mem x = true).card =
      (m - c.fixed.length).choose (k - subcubePosCount c) := by
  classical
  let K := c.fixed.toFinset
  let posK := K.filter fun i => c.assign i = true
  have hKcard : K.card = c.fixed.length := List.toFinset_card_of_nodup c.fixed_nodup
  have hmem_iff : ∀ x : Assignment m, c.mem x = true ↔ ∀ i ∈ K, x i = c.assign i := fun x => by
    dsimp only [Subcube.mem, K]
    rw [List.all_eq_true]
    constructor
    · intro h i hi; exact beq_iff_eq.mp (h i (List.mem_toFinset.mp hi))
    · intro h i hi; exact beq_iff_eq.mpr (h i (List.mem_toFinset.mpr hi))
  let A := Finset.univ.filter fun x : Assignment m => hammingWt x = k ∧ c.mem x = true
  let B := (Finset.univ \ K).powersetCard (k - posK.card)
  have hbij : A.card = B.card := by
    refine Finset.card_bij
      (fun x _ => (Finset.univ.filter fun i : Fin m => x i = true) \ K) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hwt, hcm⟩ := (Finset.mem_filter.mp hx).2
      let S := Finset.univ.filter fun i : Fin m => x i = true
      have hsub : S \ K ⊆ Finset.univ \ K := fun i hi =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
      have hinter : S ∩ K = posK := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, S, posK]
        constructor
        · rintro ⟨hxi, hiK⟩; exact ⟨hiK, ((hmem_iff x).mp hcm i hiK).symm.trans hxi⟩
        · rintro ⟨hiK, hai⟩; exact ⟨((hmem_iff x).mp hcm i hiK).trans hai, hiK⟩
      have hcard_sdiff : (S \ K).card = k - posK.card := by
        have := Finset.card_sdiff_add_card_inter S K
        rw [hinter] at this
        have hScard : S.card = k := hwt
        omega
      exact Finset.mem_powersetCard.mpr ⟨hsub, hcard_sdiff⟩
    · intro x hx y hy heq
      obtain ⟨_, hcx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨_, hcy⟩ := (Finset.mem_filter.mp hy).2
      funext i
      by_cases hiK : i ∈ K
      · rw [(hmem_iff x).mp hcx i hiK, (hmem_iff y).mp hcy i hiK]
      · have hxiff : x i = true ↔ i ∈ (Finset.univ.filter fun j => x j = true) \ K := by simp [hiK]
        have hyiff : y i = true ↔ i ∈ (Finset.univ.filter fun j => y j = true) \ K := by simp [hiK]
        rw [heq] at hxiff
        cases hxi : x i <;> cases hyi : y i <;> simp_all
    · intro T hT
      obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      let x : Assignment m := fun i => if i ∈ K then c.assign i else decide (i ∈ T)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_, ?_⟩, ?_⟩
      · have hS : Finset.univ.filter (fun i : Fin m => x i = true) = posK ∪ T := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, x, posK]
          by_cases hiK : i ∈ K
          · have hiT : i ∉ T := fun ht => (Finset.mem_sdiff.mp (hTsub ht)).2 hiK
            simp [hiK, hiT]
          · simp [hiK]
        have hdisj : Disjoint posK T := Finset.disjoint_left.mpr fun i hp ht =>
          (Finset.mem_sdiff.mp (hTsub ht)).2 (Finset.mem_filter.mp hp).1
        dsimp only [hammingWt]
        rw [hS, Finset.card_union_of_disjoint hdisj, hTcard]
        exact Nat.add_sub_of_le hle
      · exact (hmem_iff x).mpr fun i hiK => by simp [x, hiK]
      · ext i
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, x]
        by_cases hiK : i ∈ K
        · have hiT : i ∉ T := fun ht => (Finset.mem_sdiff.mp (hTsub ht)).2 hiK
          simp [hiK, hiT]
        · simp [hiK]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
  have hKsub : K ∩ Finset.univ = K := Finset.inter_univ K
  rw [hKsub, hKcard]
  rfl

private theorem succ_mul_choose_succ :
    ∀ M k : Nat, (k + 1) * (M + 1).choose (k + 1) = (M + 1) * M.choose k
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt]
  | M + 1, 0 => by simp [Nat.choose_one_right]
  | M + 1, k + 1 => by
      have ih1 := succ_mul_choose_succ M k
      have ih2 := succ_mul_choose_succ M (k + 1)
      rw [Nat.choose_succ_succ (M + 1) (k + 1)]
      have hstep : (k + 1 + 1) * ((M + 1).choose (k + 1) + (M + 1).choose (k + 1 + 1)) =
          ((k + 1) * (M + 1).choose (k + 1) + (k + 1 + 1) * (M + 1).choose (k + 1 + 1)) +
            (M + 1).choose (k + 1) := by ring
      rw [hstep, ih1, ih2, ← Nat.mul_add (M + 1), ← Nat.choose_succ_succ M k]
      ring

private theorem mul_choose_pred {M r : Nat} (hr : r ≤ M) :
    (M + 1) * M.choose r = (M + 1 - r) * (M + 1).choose r := by
  rw [← Nat.choose_symm hr, ← Nat.choose_symm (by omega : r ≤ M + 1),
    show M + 1 - r = (M - r) + 1 by omega]
  exact (succ_mul_choose_succ M (M - r)).symm

private theorem succ_mul_choose_eq_self (N k : Nat) :
    (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
  by_cases hkn : k < N
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hkn
    rw [succ_mul_choose_succ (k + M) k, mul_choose_pred (by omega : k ≤ k + M)]
  · have hz : N.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hsub : N - k = 0 := by omega
    simp [hz, hsub]

/-- Project a global subcube `c : Subcube (n * m) α` onto block `i : Fin n`. -/
def blockSubcube {n m : Nat} {α : Type} (c : Subcube (n * m) α) (i : Fin n) : Subcube m Unit where
  fixed := (List.finRange m).filter fun j => decide (blockIdx i j ∈ c.fixed)
  fixed_nodup := (List.nodup_finRange m).filter _
  assign := fun j => c.assign (blockIdx i j)
  val := ()

/-- Joined block assignment membership equivalence across all blocks. -/
theorem blockSubcube_mem_iff {n m : Nat} (hm : 0 < m) {α : Type} (c : Subcube (n * m) α)
    (xs : Fin n → Assignment m) :
    c.mem (joinBlocks hm xs) = true ↔ ∀ i : Fin n, (blockSubcube c i).mem (xs i) = true := by
  dsimp only [Subcube.mem, blockSubcube]
  simp only [List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · intro h i j hj
    have := h (blockIdx i j) hj
    simpa [joinBlocks, unblockFst_blockIdx hm i j, unblockSnd_blockIdx hm i j] using this
  · intro h k hk
    have hblk := h (unblockFst hm k) (unblockSnd hm k) (by simpa [blockIdx_unblock hm k] using hk)
    simpa [joinBlocks, blockIdx_unblock hm k] using hblk

/-- The sum of block-projected conjunction widths is at most the global width. -/
theorem blockSubcube_sum_width_le {n m : Nat} {α : Type} (c : Subcube (n * m) α) :
    (∑ i : Fin n, (blockSubcube c i).fixed.length) ≤ c.fixed.length := by
  classical
  have hm_eq : ∀ i : Fin n, (blockSubcube c i).fixed.length =
      (Finset.univ.filter fun j : Fin m => blockIdx i j ∈ c.fixed).card := fun i => by
    have hnd : ((List.finRange m).filter fun j => decide (blockIdx i j ∈ c.fixed)).Nodup :=
      (List.nodup_finRange m).filter _
    have hto : ((List.finRange m).filter fun j => decide (blockIdx i j ∈ c.fixed)).toFinset =
        Finset.univ.filter fun j : Fin m => blockIdx i j ∈ c.fixed := by ext j; simp
    rw [← hto, List.toFinset_card_of_nodup hnd]
    rfl
  simp_rw [hm_eq]
  have hm0 : ∀ i : Fin n, (Finset.univ.filter fun j : Fin m => blockIdx i j ∈ c.fixed).card =
      (Finset.univ.filter fun p : Fin n × Fin m => p.1 = i ∧ blockIdx p.1 p.2 ∈ c.fixed).card := by
    intro i
    refine Finset.card_bij (fun j _ => (i, j))
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ heq => (Prod.ext_iff.mp heq).2)
      (fun p hp => by
        obtain ⟨_, rfl, hp2⟩ := Finset.mem_filter.mp hp
        exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩, rfl⟩)
  simp_rw [hm0]
  rw [← Finset.card_biUnion]
  · have hbij : (Finset.univ.biUnion fun i : Fin n =>
        Finset.univ.filter fun p : Fin n × Fin m => p.1 = i ∧ blockIdx p.1 p.2 ∈ c.fixed).card ≤
        c.fixed.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p => blockIdx p.1 p.2) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
        obtain ⟨_, hp'⟩ := hp
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (Finset.mem_filter.mp hp').2.2)
      · intro p _ q _ heq
        have hval := congrArg Fin.val heq
        dsimp only [blockIdx] at hval
        have hmpos : 0 < m := Fin.pos p.2
        have hq1 : p.1.val = q.1.val := by
          have := congrArg (· / m) hval
          rw [Nat.mul_comm p.1.val m, Nat.mul_comm q.1.val m,
            Nat.mul_add_div hmpos, Nat.mul_add_div hmpos,
            Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt q.2.isLt] at this
          omega
        have hq2 : p.2.val = q.2.val := by
          have := congrArg (· % m) hval
          rw [Nat.mul_comm p.1.val m, Nat.mul_comm q.1.val m,
            Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt q.2.isLt] at this
          exact this
        exact Prod.ext (Fin.ext hq1) (Fin.ext hq2)
    exact le_trans hbij (List.toFinset_card_le _)
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    exact hij ((Finset.mem_filter.mp hpi).2.1.symm.trans (Finset.mem_filter.mp hpj).2.1)

/-- Product of `n` independent finite distributions over `Fin n → α`. -/
def finVecDist {α : Type} : (n : Nat) → (Fin n → FinDist α) → FinDist (Fin n → α)
  | 0, _ => FinDist.pure Fin.elim0
  | n + 1, F =>
      distBind (F 0) fun x₀ =>
        (finVecDist n fun i => F i.succ).map fun xs => Fin.cons x₀ xs

/-- Product expectation identity for `finVecDist`:
`(finVecDist n F).expect (fun v => ∏ i, g i (v i)) = ∏ i, (F i).expect (g i)`. -/
theorem finVecDist_expect_prod {α : Type} :
    ∀ (n : Nat) (F : Fin n → FinDist α) (g : Fin n → α → ℝ),
      (finVecDist n F).expect (fun v => ∏ i : Fin n, g i (v i)) =
        ∏ i : Fin n, (F i).expect (g i)
  | 0, _, _ => by simp [finVecDist]
  | n + 1, F, g => by
      dsimp only [finVecDist]
      rw [distExpect_bind]
      have hinner : ∀ x₀ : α,
          ((finVecDist n fun i => F i.succ).map fun xs => Fin.cons x₀ xs).expect
            (fun v => ∏ i : Fin (n + 1), g i (v i)) =
          g 0 x₀ * ∏ i : Fin n, (F i.succ).expect (g i.succ) := by
        intro x₀
        rw [FinDist.expect_map]
        have hrew : (finVecDist n fun i => F i.succ).expect
            (fun xs => ∏ i : Fin (n + 1), g i ((Fin.cons x₀ xs : Fin (n + 1) → α) i)) =
            (finVecDist n fun i => F i.succ).expect
              (fun xs => g 0 x₀ * ∏ i : Fin n, g i.succ (xs i)) := by
          refine (finVecDist n fun i => F i.succ).expect_congr fun e _ => ?_
          rw [Fin.prod_univ_succ (fun i : Fin (n + 1) =>
            g i ((Fin.cons x₀ e.2 : Fin (n + 1) → α) i))]
          simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hrew, FinDist.expect_const_mul,
          finVecDist_expect_prod n (fun i => F i.succ) (fun i => g i.succ)]
      have houter : (F 0).expect (fun x₀ =>
          ((finVecDist n fun i => F i.succ).map fun xs => Fin.cons x₀ xs).expect
            (fun v => ∏ i : Fin (n + 1), g i (v i))) =
          (F 0).expect (fun x₀ => g 0 x₀ * ∏ i : Fin n, (F i.succ).expect (g i.succ)) :=
        (F 0).expect_congr fun e _ => hinner e.2
      rw [houter]
      have hmulR : (F 0).expect (fun x₀ => g 0 x₀ * ∏ i : Fin n, (F i.succ).expect (g i.succ)) =
          (F 0).expect (g 0) * ∏ i : Fin n, (F i.succ).expect (g i.succ) := by
        rw [mul_comm, ← (F 0).expect_const_mul]
        exact (F 0).expect_congr fun _ _ => mul_comm _ _
      rw [hmulR, ← Fin.prod_univ_succ (fun i => (F i).expect (g i))]

/-! ## Section 1: `Fact 8` (`[BGKW20-E3]`) — General (`0 < ε ≤ 1 / 10`) & Rational Witness -/

/-- General `[BGKW20-E3]` `2√ε` inequality: for all `0 < ε ≤ 1 / 10` with `p := Real.sqrt ε` and
`δ := 2 * Real.sqrt ε`, both `ε < δ * p * (1 - ε)` and `1 < (1 + δ) * (1 - p) * (1 - ε)` hold
purely algebraically with zero calculus. -/
theorem fact8_e3_two_sqrt_ineq {ε : ℝ} (hε0 : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    let p := Real.sqrt ε
    let δ := 2 * Real.sqrt ε
    0 < δ ∧ 0 < p ∧ p < 1 ∧ ε < δ * p * (1 - ε) ∧ 1 < (1 + δ) * (1 - p) * (1 - ε) := by
  dsimp only
  have hp_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hp_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε0)
  have hp_lt1 : Real.sqrt ε < 1 := by nlinarith
  have hdp : ε < (2 * Real.sqrt ε) * Real.sqrt ε * (1 - ε) := by
    have hmul : (2 * Real.sqrt ε) * Real.sqrt ε = 2 * ε := by
      calc (2 * Real.sqrt ε) * Real.sqrt ε = 2 * Real.sqrt ε ^ 2 := by ring
        _ = 2 * ε := by rw [hp_sq]
    rw [hmul]
    nlinarith
  have hpoly : 0 < (1 - ε) ^ 2 - ε * (3 - 2 * ε) ^ 2 := by
    have hid : (1 - ε) ^ 2 - ε * (3 - 2 * ε) ^ 2 =
        (1 - 10 * ε) * (1 - ε) + ε ^ 2 * (3 - 4 * ε) := by ring
    rw [hid]
    have h1 : 0 ≤ (1 - 10 * ε) * (1 - ε) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < ε ^ 2 * (3 - 4 * ε) := mul_pos (sq_pos_of_pos hε0) (by linarith)
    linarith
  have hsq_lt : (ε * (3 - 2 * ε)) ^ 2 < (Real.sqrt ε * (1 - ε)) ^ 2 := by
    have hid : (Real.sqrt ε * (1 - ε)) ^ 2 - (ε * (3 - 2 * ε)) ^ 2 =
        ε * ((1 - ε) ^ 2 - ε * (3 - 2 * ε) ^ 2) := by
      calc (Real.sqrt ε * (1 - ε)) ^ 2 - (ε * (3 - 2 * ε)) ^ 2
          = Real.sqrt ε ^ 2 * (1 - ε) ^ 2 - ε ^ 2 * (3 - 2 * ε) ^ 2 := by ring
        _ = ε * (1 - ε) ^ 2 - ε ^ 2 * (3 - 2 * ε) ^ 2 := by rw [hp_sq]
        _ = ε * ((1 - ε) ^ 2 - ε * (3 - 2 * ε) ^ 2) := by ring
    linarith [mul_pos hε0 hpoly]
  have hp_gt : ε * (3 - 2 * ε) < Real.sqrt ε * (1 - ε) := by
    have ha : 0 < Real.sqrt ε * (1 - ε) := mul_pos hp_pos (by linarith)
    have hb : 0 < ε * (3 - 2 * ε) := mul_pos hε0 (by linarith)
    nlinarith
  have hmain : 1 < (1 + 2 * Real.sqrt ε) * (1 - Real.sqrt ε) * (1 - ε) := by
    have hid : (1 + 2 * Real.sqrt ε) * (1 - Real.sqrt ε) * (1 - ε) - 1 =
        (Real.sqrt ε * (1 - ε) - ε * (3 - 2 * ε)) +
          2 * (1 - ε) * (ε - Real.sqrt ε ^ 2) := by ring
    rw [hp_sq] at hid
    linarith
  exact ⟨by linarith, hp_pos, hp_lt1, hdp, hmain⟩

/-- General `[BGKW20-E3]` `√(2ε)` inequality: `(1 + Real.sqrt (2 * ε)) * (1 - ε) ^ 2 > 1` for
all `0 < ε ≤ 1 / 10`. -/
theorem fact8_e3_sqrt_two_eps_ineq {ε : ℝ} (hε0 : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    1 < (1 + Real.sqrt (2 * ε)) * (1 - ε) ^ 2 := by
  have hsq : Real.sqrt (2 * ε) ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
  have hspos : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by linarith)
  have hpow4 : (9 / 10 : ℝ) ^ 4 ≤ (1 - ε) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have h2m : (2 - ε) ^ 2 ≤ (2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hdiff : 0 < 2 * (1 - ε) ^ 4 - ε * (2 - ε) ^ 2 := by nlinarith
  have hsq_cmp : (ε * (2 - ε)) ^ 2 < (Real.sqrt (2 * ε) * (1 - ε) ^ 2) ^ 2 := by
    have hid : (Real.sqrt (2 * ε) * (1 - ε) ^ 2) ^ 2 - (ε * (2 - ε)) ^ 2 =
        ε * (2 * (1 - ε) ^ 4 - ε * (2 - ε) ^ 2) := by
      calc (Real.sqrt (2 * ε) * (1 - ε) ^ 2) ^ 2 - (ε * (2 - ε)) ^ 2
          = Real.sqrt (2 * ε) ^ 2 * (1 - ε) ^ 4 - ε ^ 2 * (2 - ε) ^ 2 := by ring
        _ = 2 * ε * (1 - ε) ^ 4 - ε ^ 2 * (2 - ε) ^ 2 := by rw [hsq]
        _ = ε * (2 * (1 - ε) ^ 4 - ε * (2 - ε) ^ 2) := by ring
    linarith [mul_pos hε0 hdiff]
  have ha : 0 < Real.sqrt (2 * ε) * (1 - ε) ^ 2 :=
    mul_pos hspos (sq_pos_of_pos (by linarith))
  have hb : 0 < ε * (2 - ε) := mul_pos hε0 (by linarith)
  have hgt : ε * (2 - ε) < Real.sqrt (2 * ε) * (1 - ε) ^ 2 := by nlinarith
  have hid : (1 + Real.sqrt (2 * ε)) * (1 - ε) ^ 2 - 1 =
      Real.sqrt (2 * ε) * (1 - ε) ^ 2 - ε * (2 - ε) := by ring
  linarith

/-- Explicit `[BGKW20-E3]` refutation at `ε = 3 / 10`: both `(1 + √(2ε))(1 - ε)^2 < 441 / 500 < 1`
and `(1 + 2√ε)(1 - √ε)(1 - ε) ≤ 63 / 80 < 1`. -/
theorem fact8_e3_eps_three_tenths_refuted :
    ((1 + Real.sqrt (2 * (3 / 10 : ℝ))) * (1 - 3 / 10 : ℝ) ^ 2 < 441 / 500 ∧
      (441 / 500 : ℝ) < 1) ∧
    ((1 + 2 * Real.sqrt (3 / 10 : ℝ)) * (1 - Real.sqrt (3 / 10 : ℝ)) * (1 - 3 / 10 : ℝ) ≤
      63 / 80 ∧ (63 / 80 : ℝ) < 1) := by
  constructor
  · have hsq : Real.sqrt (2 * (3 / 10 : ℝ)) ^ 2 = 6 / 10 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hlt : Real.sqrt (2 * (3 / 10 : ℝ)) < 4 / 5 := by nlinarith
    exact ⟨by nlinarith, by norm_num⟩
  · have hsq_le : (1 + 2 * Real.sqrt (3 / 10 : ℝ)) * (1 - Real.sqrt (3 / 10 : ℝ)) ≤ 9 / 8 := by
      nlinarith [sq_nonneg (Real.sqrt (3 / 10 : ℝ) - 1 / 4)]
    exact ⟨by linarith, by norm_num⟩

/-- Exact root-free rational `[BGKW20-E3]` witness used in `Theorem 4`:
`p = 1/6, ε = 1/36, δ = 1/3` satisfy `ε < δ * p * (1 - ε)` (`35/648 > 1/36`),
`1 < (1 + δ) * (1 - p) * (1 - ε)` (`175/162 > 1`), and `1 < (1 + δ) * (1 - ε)^2` (`1225/972 > 1`). -/
theorem fact8_e3_concrete_witness :
    ((1 / 36 : ℚ) < (1 / 3) * (1 / 6) * (1 - 1 / 36)) ∧
    ((1 : ℚ) < (1 + 1 / 3) * (1 - 1 / 6) * (1 - 1 / 36)) ∧
    ((1 : ℚ) < (1 + 1 / 3) * (1 - 1 / 36) ^ 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

private theorem list_sum_lt_sum_of_ne_nil {α : Type} (l : List α) (f g : α → ℝ)
    (hne : l ≠ []) (hlt : ∀ a ∈ l, f a < g a) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hlt a List.mem_cons_self
      cases as with
      | nil => simp; exact ha
      | cons b bs =>
          have ih' := ih (List.cons_ne_nil b bs) fun x hx => hlt x (List.mem_cons_of_mem a hx)
          linarith

private theorem list_sum_filter_le {α : Type} (l : List α) (P : α → Bool) (f : α → ℝ)
    (hnn : ∀ a ∈ l, 0 ≤ f a) : ((l.filter P).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ihas := ih fun x hx => hnn x (List.mem_cons_of_mem a hx)
      have ha := hnn a List.mem_cons_self
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;>
        linarith

/-- General finite-list splitting version of `Fact 8`: for nonnegative observables `P0, P1, P2`
on list `L` with `∑ P0 ≤ ε`, `1 - ε ≤ ∑ P1`, `∑ P2 ≤ 1`, and `ε < δ * p * (1 - ε)`,
`1 < (1 + δ) * (1 - p) * (1 - ε)`, there exists `a ∈ L` with `0 < P1 a`, `P0 a ≤ δ * P1 a`, and
`P2 a ≤ (1 + δ) * P1 a`. -/
theorem fact8_prob_list_splitting {α : Type} (L : List α) (P0 P1 P2 : α → ℝ)
    (hnn : ∀ a ∈ L, 0 ≤ P0 a ∧ 0 ≤ P1 a ∧ 0 ≤ P2 a)
    {p ε δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (_hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hsum0 : (L.map P0).sum ≤ ε) (hsum1 : 1 - ε ≤ (L.map P1).sum) (hsum2 : (L.map P2).sum ≤ 1)
    (hc1 : ε < δ * p * (1 - ε)) (hc2 : 1 < (1 + δ) * (1 - p) * (1 - ε)) :
    ∃ a ∈ L, 0 < P1 a ∧ P0 a ≤ δ * P1 a ∧ P2 a ≤ (1 + δ) * P1 a := by
  classical
  by_contra hnone
  push Not at hnone
  let U := L.filter fun a => decide (0 < P1 a ∧ δ * P1 a < P0 a)
  let V := L.filter fun a => decide (0 < P1 a ∧ ¬ (δ * P1 a < P0 a))
  have hUV : (L.map P1).sum ≤ (U.map P1).sum + (V.map P1).sum := by
    have hgen : ∀ l : List α, (∀ a ∈ l, 0 ≤ P1 a) →
        (l.map P1).sum ≤
          ((l.filter fun a => decide (0 < P1 a ∧ δ * P1 a < P0 a)).map P1).sum +
          ((l.filter fun a => decide (0 < P1 a ∧ ¬ (δ * P1 a < P0 a))).map P1).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
          have ihas := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
          have ha1 := hl a List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hp : 0 < P1 a
          · by_cases hlt : δ * P1 a < P0 a
            · have h1 : decide (0 < P1 a ∧ δ * P1 a < P0 a) = true := decide_eq_true ⟨hp, hlt⟩
              have h2 : decide (0 < P1 a ∧ ¬ (δ * P1 a < P0 a)) = false := by
                simp only [decide_eq_false_iff_not]; tauto
              rw [h1, h2]
              simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
              linarith
            · have h1 : decide (0 < P1 a ∧ δ * P1 a < P0 a) = false := by
                simp only [decide_eq_false_iff_not]; tauto
              have h2 : decide (0 < P1 a ∧ ¬ (δ * P1 a < P0 a)) = true := decide_eq_true ⟨hp, hlt⟩
              rw [h1, h2]
              simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
              linarith
          · have ha0 : P1 a = 0 := le_antisymm (le_of_not_gt hp) ha1
            have h1 : decide (0 < P1 a ∧ δ * P1 a < P0 a) = false := by
              simp only [decide_eq_false_iff_not]; tauto
            have h2 : decide (0 < P1 a ∧ ¬ (δ * P1 a < P0 a)) = false := by
              simp only [decide_eq_false_iff_not]; tauto
            rw [h1, h2]
            simp only [↓reduceIte, Bool.false_eq_true, ha0, zero_add]
            exact ihas
    exact hgen L fun a ha => (hnn a ha).2.1
  have hU_le : (U.map P0).sum ≤ ε :=
    le_trans (list_sum_filter_le L _ P0 fun a ha => (hnn a ha).1) hsum0
  have hV_le : (V.map P2).sum ≤ 1 :=
    le_trans (list_sum_filter_le L _ P2 fun a ha => (hnn a ha).2.2) hsum2
  by_cases hUbig : p * (1 - ε) ≤ (U.map P1).sum
  · have hU_pos : 0 < (U.map P1).sum := lt_of_lt_of_le (mul_pos hp0 (by linarith)) hUbig
    have hU_ne : U ≠ [] := by
      intro hnil; rw [hnil] at hU_pos; simp at hU_pos
    have hstrict := list_sum_lt_sum_of_ne_nil U (fun a => δ * P1 a) P0 hU_ne fun a ha =>
      (of_decide_eq_true (List.mem_filter.mp ha).2).2
    have hmul : (U.map fun a => δ * P1 a).sum = δ * (U.map P1).sum := by
      clear * -
      induction U with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
    rw [hmul] at hstrict
    have hlow : δ * (p * (1 - ε)) ≤ δ * (U.map P1).sum := mul_le_mul_of_nonneg_left hUbig hδ
    linarith
  · have hVbig : (1 - p) * (1 - ε) ≤ (V.map P1).sum := by linarith
    have hV_pos : 0 < (V.map P1).sum :=
      lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hVbig
    have hV_ne : V ≠ [] := by
      intro hnil; rw [hnil] at hV_pos; simp at hV_pos
    have hstrict := list_sum_lt_sum_of_ne_nil V (fun a => (1 + δ) * P1 a) P2 hV_ne fun a ha => by
      obtain ⟨haL, hcond⟩ := List.mem_filter.mp ha
      obtain ⟨hpos1, hnot0⟩ := of_decide_eq_true hcond
      exact (hnone a haL hpos1) (le_of_not_gt hnot0)
    have hmul : (V.map fun a => (1 + δ) * P1 a).sum = (1 + δ) * (V.map P1).sum := by
      clear * -
      induction V with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
    rw [hmul] at hstrict
    have hlow : (1 + δ) * ((1 - p) * (1 - ε)) ≤ (1 + δ) * (V.map P1).sum :=
      mul_le_mul_of_nonneg_left hVbig (by linarith)
    linarith

/-! ## Section 2: `Fact 7` (`WAPP` Conjunction Extraction) & `ConicalJunta` Bridge -/

/-- **`Fact 7` (Rational / Parametric Form):**
Given `HasWAPPDepth h ε d` and distributions `D0, D1, D2` supported on `h⁻¹(false)`, `h⁻¹(true)`,
and `h.dom` respectively, any parameters `(p, ε, δ)` satisfying `fact8_prob_list_splitting`
yield a width-`≤ d` conjunction `c : Subcube k Bool` with `0 < subcubeProb D1 c`,
`subcubeProb D0 c ≤ δ * subcubeProb D1 c`, and `subcubeProb D2 c ≤ (1 + δ) * subcubeProb D1 c`. -/
theorem fact7_wapp_conjunction_extraction_rat {k : Nat} {h : PromiseBool k} {p ε δ : ℝ} {d : Nat}
    (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hc1 : ε < δ * p * (1 - ε)) (hc2 : 1 < (1 + δ) * (1 - p) * (1 - ε))
    {D0 D1 D2 : FinDist (Assignment k)}
    (hD0 : FinDistSupportedOnVal D0 h false) (hD1 : FinDistSupportedOnVal D1 h true)
    (hD2 : FinDistSupportedOnDom D2 h)
    (hwapp : HasWAPPDepth h ε d) :
    ∃ c : Subcube k Bool, c.fixed.length ≤ d ∧ 0 < subcubeProb D1 c ∧
      subcubeProb D0 c ≤ δ * subcubeProb D1 c ∧
      subcubeProb D2 c ≤ (1 + δ) * subcubeProb D1 c := by
  obtain ⟨T, t, hTdep, ht_pos, hTerr⟩ := hwapp
  have hsum_mono : ∀ (L : List (ℝ × Assignment k)) (f g : ℝ × Assignment k → ℝ),
      (∀ e ∈ L, f e ≤ g e) → (L.map f).sum ≤ (L.map g).sum := by
    intro L f g hfg
    induction L with
    | nil => simp
    | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hfg e List.mem_cons_self)
          (ih fun e' he' => hfg e' (List.mem_cons_of_mem e he'))
  have hsum0 : t⁻¹ * D0.expect (fun x => T.eventProb id x) ≤ ε := by
    have hle_t : D0.expect (fun x => T.eventProb id x) ≤ ε * t := by
      have hconst := D0.expect_const (ε * t)
      have hterm : ∀ e ∈ D0.entries, e.1 * T.eventProb id e.2 ≤ e.1 * (ε * t) := fun e he => by
        rcases hD0 e he with h0 | ⟨hdom, hval⟩
        · rw [h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left ((hTerr e.2 hdom).2 hval) (D0.nonneg e he)
      exact le_trans (hsum_mono D0.entries _ _ hterm) (le_of_eq hconst)
    have hmul := mul_le_mul_of_nonneg_left hle_t (inv_nonneg.mpr (le_of_lt ht_pos))
    have hid : t⁻¹ * (ε * t) = ε := by field_simp
    linarith
  have hsum1 : 1 - ε ≤ t⁻¹ * D1.expect (fun x => T.eventProb id x) := by
    have hconst := D1.expect_const ((1 - ε) * t)
    have hterm : ∀ e ∈ D1.entries, e.1 * ((1 - ε) * t) ≤ e.1 * T.eventProb id e.2 := fun e he => by
      rcases hD1 e he with h0 | ⟨hdom, hval⟩
      · rw [h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left ((hTerr e.2 hdom).1 hval).1 (D1.nonneg e he)
    have hle_t : (1 - ε) * t ≤ D1.expect (fun x => T.eventProb id x) :=
      le_trans (le_of_eq hconst.symm) (hsum_mono D1.entries _ _ hterm)
    have hmul := mul_le_mul_of_nonneg_left hle_t (inv_nonneg.mpr (le_of_lt ht_pos))
    have hid : t⁻¹ * ((1 - ε) * t) = 1 - ε := by field_simp
    linarith
  have hsum2 : t⁻¹ * D2.expect (fun x => T.eventProb id x) ≤ 1 := by
    have hconst := D2.expect_const t
    have hterm : ∀ e ∈ D2.entries, e.1 * T.eventProb id e.2 ≤ e.1 * t := fun e he => by
      rcases hD2 e he with h0 | hdom
      · rw [h0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (D2.nonneg e he)
        cases hv : h.val e.2
        · exact le_trans ((hTerr e.2 hdom).2 hv) (mul_le_of_le_one_left (le_of_lt ht_pos) (le_of_lt hε1))
        · exact ((hTerr e.2 hdom).1 hv).2
    have hle_t : D2.expect (fun x => T.eventProb id x) ≤ t :=
      le_trans (hsum_mono D2.entries _ _ hterm) (le_of_eq hconst)
    have hmul := mul_le_mul_of_nonneg_left hle_t (inv_nonneg.mpr (le_of_lt ht_pos))
    rwa [inv_mul_cancel₀ (ne_of_gt ht_pos)] at hmul
  rw [randDT_bool_id_expect_eq_subcubes T D0] at hsum0
  rw [randDT_bool_id_expect_eq_subcubes T D1] at hsum1
  rw [randDT_bool_id_expect_eq_subcubes T D2] at hsum2
  let pairs := T.entries.flatMap fun e => (dtLeafSubcubes e.2).map fun c => (e.1, c)
  let truePairs := pairs.filter fun pc => pc.2.val
  have hpairs_info : ∀ pc ∈ pairs, pc.2.fixed.length ≤ d ∧ 0 ≤ pc.1 := by
    intro pc hpc
    obtain ⟨e, he, hcm⟩ := List.mem_flatMap.mp hpc
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcm
    exact ⟨le_trans (dtLeafSubcubes_width_le e.2 hc) (le_trans (T.dtDepth_le_depth e he) hTdep),
      T.nonneg e he⟩
  have hscale_eq : ∀ D : FinDist (Assignment k),
      t⁻¹ * (pairs.map fun pc => if pc.2.val = true then pc.1 * subcubeProb D pc.2 else 0).sum =
      (truePairs.map fun pc => (t⁻¹ * pc.1) * subcubeProb D pc.2).sum := by
    intro D
    have hgen : ∀ L : List (ℝ × Subcube k Bool),
        t⁻¹ * (L.map fun pc => if pc.2.val = true then pc.1 * subcubeProb D pc.2 else 0).sum =
        ((L.filter fun pc => pc.2.val).map fun pc => (t⁻¹ * pc.1) * subcubeProb D pc.2).sum := by
      intro L
      induction L with
      | nil => simp
      | cons pc ps ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, mul_add, ih]
          cases hcv : pc.2.val <;> (simp; try ring)
    exact hgen pairs
  rw [hscale_eq D0] at hsum0
  rw [hscale_eq D1] at hsum1
  rw [hscale_eq D2] at hsum2
  obtain ⟨pc, hpc_mem, hP1pos, hP0le, hP2le⟩ := fact8_prob_list_splitting truePairs
    (fun pc => (t⁻¹ * pc.1) * subcubeProb D0 pc.2)
    (fun pc => (t⁻¹ * pc.1) * subcubeProb D1 pc.2)
    (fun pc => (t⁻¹ * pc.1) * subcubeProb D2 pc.2)
    (fun pc hpc => by
      have hp_nn : 0 ≤ t⁻¹ * pc.1 :=
        mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))
          (hpairs_info pc (List.mem_filter.mp hpc).1).2
      exact ⟨mul_nonneg hp_nn (subcubeProb_nonneg D0 pc.2),
        mul_nonneg hp_nn (subcubeProb_nonneg D1 pc.2),
        mul_nonneg hp_nn (subcubeProb_nonneg D2 pc.2)⟩)
    hp0 hp1 hε0 hε1 hδ hsum0 hsum1 hsum2 hc1 hc2
  have hpairs_m : pc ∈ pairs := (List.mem_filter.mp hpc_mem).1
  have hwid := (hpairs_info pc hpairs_m).1
  have hp_pos : 0 < t⁻¹ * pc.1 := by
    by_contra hle
    have hp_nn : 0 ≤ t⁻¹ * pc.1 :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) (hpairs_info pc hpairs_m).2
    have heq0 : t⁻¹ * pc.1 = 0 := le_antisymm (le_of_not_gt hle) hp_nn
    rw [heq0, zero_mul] at hP1pos
    exact lt_irrefl 0 hP1pos
  have hprob1_pos : 0 < subcubeProb D1 pc.2 := pos_of_mul_pos_right hP1pos (le_of_lt hp_pos)
  refine ⟨pc.2, hwid, hprob1_pos, ?_, ?_⟩
  · exact le_of_mul_le_mul_left (by simpa [mul_left_comm, mul_assoc] using hP0le) hp_pos
  · exact le_of_mul_le_mul_left (by simpa [mul_left_comm, mul_assoc] using hP2le) hp_pos

/-- **`Fact 7` (General `0 < ε ≤ 1 / 10`, `δ = 2√ε` Form):**
Every `WAPP_ε` tree of depth `d` yields a width-`≤ d` conjunction `c` with `0 < c(D_1)`,
`c(D_0) ≤ 2√ε · c(D_1)`, and `c(D_2) ≤ (1 + 2√ε) · c(D_1)`. -/
theorem fact7_wapp_conjunction_extraction {k : Nat} {h : PromiseBool k} {ε : ℝ} {d : Nat}
    (hε0 : 0 < ε) (hε10 : ε ≤ 1 / 10)
    {D0 D1 D2 : FinDist (Assignment k)}
    (hD0 : FinDistSupportedOnVal D0 h false) (hD1 : FinDistSupportedOnVal D1 h true)
    (hD2 : FinDistSupportedOnDom D2 h) (hwapp : HasWAPPDepth h ε d) :
    ∃ c : Subcube k Bool, c.fixed.length ≤ d ∧ 0 < subcubeProb D1 c ∧
      subcubeProb D0 c ≤ (2 * Real.sqrt ε) * subcubeProb D1 c ∧
      subcubeProb D2 c ≤ (1 + 2 * Real.sqrt ε) * subcubeProb D1 c := by
  obtain ⟨hδ0, hp0, hp1, hc1, hc2⟩ := fact8_e3_two_sqrt_ineq hε0 hε10
  exact fact7_wapp_conjunction_extraction_rat hp0 hp1 (le_of_lt hε0) (by linarith)
    (le_of_lt hδ0) hc1 hc2 hD0 hD1 hD2 hwapp

/-- **`Fact 7` (`ε = 1 / 36`, `δ = 1 / 3` Rational Specialization for `Theorem 4`):** -/
theorem fact7_wapp_conjunction_extraction_third {k : Nat} {h : PromiseBool k} {d : Nat}
    {D0 D1 D2 : FinDist (Assignment k)}
    (hD0 : FinDistSupportedOnVal D0 h false) (hD1 : FinDistSupportedOnVal D1 h true)
    (hD2 : FinDistSupportedOnDom D2 h) (hwapp : HasWAPPDepth h (1 / 36) d) :
    ∃ c : Subcube k Bool, c.fixed.length ≤ d ∧ 0 < subcubeProb D1 c ∧
      subcubeProb D0 c ≤ (1 / 3) * subcubeProb D1 c ∧
      subcubeProb D2 c ≤ (4 / 3) * subcubeProb D1 c := by
  have h1 : (1 / 36 : ℝ) < (1 / 3) * (1 / 6) * (1 - 1 / 36) := by norm_num
  have h2 : (1 : ℝ) < (1 + 1 / 3) * (1 - 1 / 6) * (1 - 1 / 36) := by norm_num
  obtain ⟨c, hwid, hp, h0, h2r⟩ :=
    fact7_wapp_conjunction_extraction_rat (by norm_num : (0 : ℝ) < 1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 hD0 hD1 hD2 hwapp
  exact ⟨c, hwid, hp, h0, le_trans h2r (by linarith)⟩

private theorem listSum_eq_list_map_sum {α : Type} (l : List α) (f : α → ℝ) :
    listSum l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [PNP.ConicalJuntaAndNonnegRankCore.listSum_cons,
      List.map_cons, List.sum_cons, ih]

/-- **`WAPP` to `ConicalJunta` (`HasApproxConicalDeg`) Bridge:**
Every `HasWAPPDepth (PromiseBool.ofTotal f) ε d` (`0 ≤ ε`) compiles directly to a width-`≤ d`
nonnegative conical junta `J : ConicalJunta n ℝ` certifying `HasApproxConicalDeg f ε d`. -/
theorem hasWAPPDepth_implies_hasApproxConicalDeg {n d : Nat} {f : Assignment n → Bool} {ε : ℝ}
    (hε : 0 ≤ ε) (hwapp : HasWAPPDepth (PromiseBool.ofTotal f) ε d) :
    HasApproxConicalDeg f ε d := by
  obtain ⟨T, t, hTdep, ht_pos, hTerr⟩ := hwapp
  let pairs := T.entries.flatMap fun e => (dtLeafSubcubes e.2).map fun c => (e.1, c)
  let terms : List (ConicalTerm n ℝ) :=
    (pairs.filter fun pc => pc.2.val).map fun pc => ⟨t⁻¹ * pc.1, Cube.ofSubcube pc.2⟩
  let J : ConicalJunta n ℝ :=
    ⟨terms, fun tm htm => by
      obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp htm
      have hpairs := (List.mem_filter.mp hpc).1
      obtain ⟨e, he, hcm⟩ := List.mem_flatMap.mp hpairs
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcm
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) (T.nonneg e he)⟩
  refine ⟨J, ?_, fun z => ?_⟩
  · refine J.width_le_of_all d fun tm htm => ?_
    obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp htm
    have hpairs := (List.mem_filter.mp hpc).1
    obtain ⟨e, he, hcm⟩ := List.mem_flatMap.mp hpairs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcm
    exact le_trans (dtLeafSubcubes_width_le e.2 hc) (le_trans (T.dtDepth_le_depth e he) hTdep)
  · have heval_eq : J.eval z = t⁻¹ * T.eventProb id z := by
      dsimp only [ConicalJunta.eval, J, terms]
      rw [listSum_eq_list_map_sum, List.map_map]
      have hpure : (FinDist.pure z).expect (fun x => T.eventProb id x) = T.eventProb id z :=
        FinDist.expect_pure z _
      rw [randDT_bool_id_expect_eq_subcubes T (FinDist.pure z)] at hpure
      have hsub_pure : ∀ c : Subcube n Bool,
          subcubeProb (FinDist.pure z) c = if c.mem z then 1 else 0 := fun c => by
        simp [subcubeProb, FinDist.expect_pure]
      have hgen : ∀ L : List (ℝ × Subcube n Bool),
          ((L.filter fun pc => pc.2.val).map
            ((fun tm : ConicalTerm n ℝ => tm.weight * tm.cube.ind ℝ z) ∘
              fun pc => ⟨t⁻¹ * pc.1, Cube.ofSubcube pc.2⟩)).sum =
          t⁻¹ * (L.map fun pc =>
            if pc.2.val = true then pc.1 * subcubeProb (FinDist.pure z) pc.2 else 0).sum := by
        intro L
        induction L with
        | nil => simp
        | cons pc ps ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            cases hcv : pc.2.val
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              exact ih
            · simp only [↓reduceIte, List.map_cons, List.sum_cons, Function.comp_apply]
              rw [ih, hsub_pure pc.2]
              dsimp only [Cube.ind]
              rw [Cube.ofSubcube_mem]
              by_cases hmem : pc.2.mem z = true
              · simp only [hmem, ↓reduceIte]; ring
              · simp only [hmem, Bool.false_eq_true, ↓reduceIte]; ring
      rw [hgen pairs, hpure]
    rw [heval_eq]
    have hdom : (PromiseBool.ofTotal f).dom z := trivial
    cases hf : f z with
    | false =>
        have hle := (hTerr z hdom).2 hf
        have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt ht_pos))
        have hid : t⁻¹ * (ε * t) = ε := by field_simp
        have hnn : 0 ≤ t⁻¹ * T.eventProb id z :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) (T.prob_bounds _).1
        rw [hid] at hm
        simp only [boolInd, hf, Bool.false_eq_true, ↓reduceIte, sub_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    | true =>
        obtain ⟨hlo, hhi⟩ := (hTerr z hdom).1 hf
        have hmlo := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (le_of_lt ht_pos))
        have hmhi := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr (le_of_lt ht_pos))
        have hid1 : t⁻¹ * ((1 - ε) * t) = 1 - ε := by field_simp
        have hid2 : t⁻¹ * t = 1 := inv_mul_cancel₀ (ne_of_gt ht_pos)
        rw [hid1] at hmlo
        rw [hid2] at hmhi
        simp only [boolInd, hf, ↓reduceIte]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Zero-on-zeros `ε`-approximate conical junta degree immediately implies `HasApproxConicalDeg`. -/
theorem hasZeroOnZerosApproxConicalDeg_implies_approx {n d : Nat} {f : Assignment n → Bool}
    {ε : ℝ} (hε : 0 ≤ ε) (hzz : HasZeroOnZerosApproxConicalDeg f ε d) :
    HasApproxConicalDeg f ε d := by
  obtain ⟨J, hw, hz⟩ := hzz
  exact ⟨J, hw, hz.toApprox hε⟩

/-! ## Section 3: `Fact 9` (`GapOr_m` Conjunction Ratio) & `WAPP_{1/n}(GapOr_m)` -/

/-- Uniform distribution over `(gapOr m)⁻¹(z)` (`G_0` is point mass on `0^m`, `G_1` is uniform
over weight-`m/2` assignments) when `0 < m` and `2 ∣ m`. -/
noncomputable def gapOrDist (m : Nat) (hm : 0 < m) (hdiv : 2 ∣ m) (z : Bool) :
    FinDist (Assignment m) :=
  match z with
  | false => FinDist.pure (fun _ => false)
  | true =>
      let support := (Finset.univ.filter fun x : Assignment m => hammingWt x = m / 2).toList
      { entries := support.map fun x => ((support.length : ℝ)⁻¹, x)
        nonneg := fun e he => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
          exact inv_nonneg.mpr (Nat.cast_nonneg _)
        sum_one := by
          have hne_list : support ≠ [] := by
            obtain ⟨r, rfl⟩ := hdiv
            have hw_le : (2 * r) / 2 ≤ 2 * r := by omega
            let witness : Assignment (2 * r) := fun i => decide (i.val < (2 * r) / 2)
            have hwt_wit : hammingWt witness = (2 * r) / 2 := by
              dsimp only [hammingWt, witness]
              have hfin : (Finset.univ.filter fun i : Fin (2 * r) =>
                    decide (i.val < (2 * r) / 2) = true) =
                  Finset.univ.filter fun i : Fin (2 * r) => i.val < (2 * r) / 2 := by ext i; simp
              have hcard : (Finset.univ.filter fun i : Fin (2 * r) =>
                  i.val < (2 * r) / 2).card = (2 * r) / 2 := by
                conv_rhs =>
                  rw [← Fintype.card_fin ((2 * r) / 2),
                    ← Finset.card_univ (α := Fin ((2 * r) / 2))]
                refine Finset.card_bij (fun (i : Fin (2 * r)) hi =>
                    (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin ((2 * r) / 2)))
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
                  (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hw_le⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              simpa [hfin] using hcard
            exact List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hwt_wit⟩))
          have hlen_pos : 0 < support.length := List.length_pos_iff.mpr hne_list
          rw [List.map_map]
          have hfl : ∀ (L : List (Assignment m)) (w : ℝ),
              (L.map (Prod.fst ∘ fun x => (w, x))).sum = (L.length : ℝ) * w := by
            intro L w
            induction L with
            | nil => simp
            | cons _ xs ih =>
                simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons, ih]
                push_cast; ring
          rw [hfl support (support.length : ℝ)⁻¹]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlen_pos)) }

/-- `gapOrDist m hm hdiv z` is supported strictly on `(gapOr m)⁻¹(z)`. -/
theorem gapOrDist_supported (m : Nat) (hm : 0 < m) (hdiv : 2 ∣ m) (z : Bool) :
    FinDistSupportedOnVal (gapOrDist m hm hdiv z) (gapOr m) z := by
  intro e he
  right
  cases z with
  | false =>
      dsimp only [gapOrDist, FinDist.pure] at he
      simp only [List.mem_singleton] at he
      rw [he]
      have hwt0 : hammingWt (fun _ : Fin m => false) = 0 := by dsimp only [hammingWt]; simp
      have hdom : (gapOr m).dom (fun _ : Fin m => false) := ⟨hm, hdiv, Or.inl hwt0⟩
      exact ⟨hdom, (gapOr_val_iff hdom).1.mpr hwt0⟩
  | true =>
      dsimp only [gapOrDist] at he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      have hwt : hammingWt x = m / 2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      have hdom : (gapOr m).dom x := ⟨hm, hdiv, Or.inr hwt⟩
      exact ⟨hdom, (gapOr_val_iff hdom).2.mpr hwt⟩

private theorem choose_two_mul_drop_lb (r : Nat) :
    ∀ t : Nat, 2 * t ≤ r → (2 * r).choose r ≤ 3 ^ t * ((2 * r - t).choose r)
  | 0, _ => by simp
  | t + 1, ht => by
      have ih := choose_two_mul_drop_lb r t (by omega)
      let M := 2 * r - (t + 1)
      have hr_le : r ≤ M := by omega
      have hpred := mul_choose_pred hr_le
      have hMeq : M + 1 = 2 * r - t := by omega
      have hineq : M + 1 ≤ 3 * (M + 1 - r) := by omega
      have hmul : (M + 1) * ((2 * r).choose r) ≤ (M + 1) * (3 ^ (t + 1) * (M.choose r)) := by
        calc (M + 1) * ((2 * r).choose r)
            ≤ (3 * (M + 1 - r)) * ((2 * r).choose r) := Nat.mul_le_mul_right _ hineq
          _ ≤ (3 * (M + 1 - r)) * (3 ^ t * ((2 * r - t).choose r)) := Nat.mul_le_mul_left _ ih
          _ = 3 ^ (t + 1) * ((M + 1 - r) * (M + 1).choose r) := by
              rw [hMeq, pow_succ']; ring
          _ = 3 ^ (t + 1) * ((M + 1) * M.choose r) := by rw [hpred]
          _ = (M + 1) * (3 ^ (t + 1) * (M.choose r)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos M)

/-- **`Fact 9` (`GapOr_m` Conjunction Property):**
For `0 < m` with `2 ∣ m` and any conjunction `c : Subcube m α`:
(i) `C(G_0) ∈ {0, 1}` with `C(G_0) = 1 ↔ subcubePosCount c = 0`;
(ii) if `C(G_0) = 1` and `c.fixed.length ≤ m / 4`, then `(3 : ℝ)⁻¹ ^ c.fixed.length ≤ C(G_1)`. -/
theorem fact9_gapOr_conjunction {m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m)
    {α : Type} (c : Subcube m α) :
    ((subcubeProb (gapOrDist m hm hdiv false) c = 0 ∨
      subcubeProb (gapOrDist m hm hdiv false) c = 1) ∧
     (subcubeProb (gapOrDist m hm hdiv false) c = 1 ↔ subcubePosCount c = 0)) ∧
    (subcubeProb (gapOrDist m hm hdiv false) c = 1 → c.fixed.length ≤ m / 4 →
      (3 : ℝ)⁻¹ ^ c.fixed.length ≤ subcubeProb (gapOrDist m hm hdiv true) c) := by
  have hG0_eq : subcubeProb (gapOrDist m hm hdiv false) c =
      if c.mem (fun _ => false) then 1 else 0 := by
    simp [subcubeProb, gapOrDist, FinDist.expect_pure]
  have hmem0_iff : c.mem (fun _ => false) = true ↔ subcubePosCount c = 0 := by
    dsimp only [Subcube.mem, subcubePosCount]
    rw [List.all_eq_true, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h i hi
      obtain ⟨hif, hia⟩ := Finset.mem_filter.mp hi
      have heq := beq_iff_eq.mp (h i (List.mem_toFinset.mp hif))
      rw [← heq] at hia; cases hia
    · intro h i hi
      apply beq_iff_eq.mpr
      by_cases hai : c.assign i = true
      · exact False.elim (h i (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hai⟩))
      · exact (Bool.eq_false_iff.mpr hai).symm
  have hpart1 : (subcubeProb (gapOrDist m hm hdiv false) c = 0 ∨
      subcubeProb (gapOrDist m hm hdiv false) c = 1) ∧
      (subcubeProb (gapOrDist m hm hdiv false) c = 1 ↔ subcubePosCount c = 0) := by
    constructor
    · rw [hG0_eq]; cases c.mem (fun _ => false) <;> simp
    · rw [hG0_eq, ← hmem0_iff]; cases c.mem (fun _ => false) <;> simp
  refine ⟨hpart1, fun h1 hw4 => ?_⟩
  have hpos0 : subcubePosCount c = 0 := hpart1.2.mp h1
  obtain ⟨r, rfl⟩ := hdiv
  have hrpos : 0 < r := by omega
  let sup := (Finset.univ.filter fun x : Assignment (2 * r) => hammingWt x = (2 * r) / 2).toList
  have hsup_len : sup.length = (2 * r).choose r := by
    have h0 : subcubePosCount (⟨[], List.nodup_nil, fun _ => false, ()⟩ :
        Subcube (2 * r) Unit) = 0 := by simp [subcubePosCount]
    have htri := subcubeHammingCard
      (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube (2 * r) Unit) r (by omega)
    have hmem_all : ∀ y : Assignment (2 * r),
        (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube (2 * r) Unit).mem y = true :=
      fun _ => rfl
    have hcard : (Finset.univ.filter fun y : Assignment (2 * r) => hammingWt y = r).card =
        (2 * r).choose r := by simpa [h0, hmem_all] using htri
    rw [Finset.length_toList, show (2 * r) / 2 = r by omega]
    exact hcard
  have hsub_eq : subcubeProb (gapOrDist (2 * r) hm ⟨r, rfl⟩ true) c =
      (((2 * r - c.fixed.length).choose r : Nat) : ℝ) / (((2 * r).choose r : Nat) : ℝ) := by
    dsimp only [subcubeProb, gapOrDist, FinDist.expect]
    rw [List.map_map]
    have hfl : ∀ (l : List (Assignment (2 * r))) (w : ℝ),
        (l.map ((fun e : ℝ × Assignment (2 * r) =>
            e.1 * if c.mem e.2 then 1 else 0) ∘ fun x => (w, x))).sum =
          ((l.filter fun x => c.mem x).length : ℝ) * w := by
      intro l w
      induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.filter_cons, ih]
          cases c.mem a <;> (simp; try ring)
    rw [show (Finset.univ.filter fun x : Assignment (2 * r) => hammingWt x = (2 * r) / 2).toList =
        sup from rfl, hfl sup (sup.length : ℝ)⁻¹, hsup_len, div_eq_mul_inv]
    congr 1
    have hto : (sup.filter fun x => c.mem x).toFinset =
        Finset.univ.filter fun x : Assignment (2 * r) => hammingWt x = r ∧ c.mem x = true := by
      ext x
      simp [sup, show (2 * r) / 2 = r by omega]
    rw [← List.toFinset_card_of_nodup (Finset.nodup_toList _ |>.filter _), hto,
      subcubeHammingCard c r (by omega), hpos0, Nat.sub_zero]
  rw [hsub_eq]
  have hdrop := choose_two_mul_drop_lb r c.fixed.length (by omega)
  have hden_pos : (0 : ℝ) < ((2 * r).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ c.fixed.length := by positivity
  rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ h3pos hden_pos, one_mul]
  rw [Nat.mul_comm (3 ^ c.fixed.length)] at hdrop
  exact_mod_cast hdrop

private noncomputable def uniformFinDist (m : Nat) (hm : 0 < m) : FinDist (Fin m) where
  entries := (List.finRange m).map fun i => ((m : ℝ)⁻¹, i)
  nonneg := fun e he => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [List.map_map]
    have hsum : ((List.finRange m).map (Prod.fst ∘ fun i : Fin m => ((m : ℝ)⁻¹, i))).sum =
        (List.finRange m).length * (m : ℝ)⁻¹ := by
      clear * -
      induction List.finRange m with
      | nil => simp
      | cons _ xs ih =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons, ih]
          push_cast; ring
    rw [hsum, List.length_finRange]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))

private theorem uniformFinDist_expect {m : Nat} (hm : 0 < m) (g : Fin m → ℝ) :
    (uniformFinDist m hm).expect g = (m : ℝ)⁻¹ * ((List.finRange m).map g).sum := by
  dsimp only [FinDist.expect, uniformFinDist]
  rw [List.map_map]
  have hfl : ∀ l : List (Fin m),
      (l.map ((fun e : ℝ × Fin m => e.1 * g e.2) ∘ fun i : Fin m => ((m : ℝ)⁻¹, i))).sum =
        (m : ℝ)⁻¹ * (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih]
        ring
  exact hfl (List.finRange m)

/-- Boolean negation of a partial function `f : PromiseBool k`. -/
def negPromise {k : Nat} (f : PromiseBool k) : PromiseBool k where
  dom := f.dom
  val x := !f.val x

private def queryDTNot {k : Nat} : QueryDT k Bool → QueryDT k Bool
  | .leaf b => .leaf (!b)
  | .branch v cont => .branch v fun b => queryDTNot (cont b)

private theorem queryDTNot_depth {k : Nat} : ∀ t : QueryDT k Bool, dtDepth (queryDTNot t) = dtDepth t
  | .leaf _ => rfl
  | .branch _ cont => by
      simp only [queryDTNot, dtDepth, queryDTNot_depth (cont false), queryDTNot_depth (cont true)]

private theorem queryDTNot_eval {k : Nat} (x : Assignment k) :
    ∀ t : QueryDT k Bool, (queryDTNot t).eval x = !(t.eval x)
  | .leaf _ => rfl
  | .branch v cont => by
      dsimp only [queryDTNot, PNP.QueryTFNP.QueryDT.eval]
      exact queryDTNot_eval x (cont (x v))

/-- `HasPromiseRandDTDepth (negPromise f) ε d` is equivalent to `HasPromiseRandDTDepth f ε d`. -/
theorem hasPromiseRandDTDepth_neg_iff {k d : Nat} {f : PromiseBool k} {ε : ℝ} (hε : 0 ≤ ε) :
    HasPromiseRandDTDepth (negPromise f) ε d ↔ HasPromiseRandDTDepth f ε d := by
  constructor
  · intro hf
    obtain ⟨T, hdep, herr⟩ := (hasPromiseRandDTDepth_iff (negPromise f) ε d hε).mp hf
    refine (hasPromiseRandDTDepth_iff f ε d hε).mpr ⟨T.map queryDTNot, ?_, fun x hx => ?_⟩
    · refine RandDT.depth_le_of_all _ d fun e he => ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      rw [queryDTNot_depth]
      exact le_trans (T.dtDepth_le_depth e₀ he₀) hdep
    · have hrew : RandDT.eventProb (T.map queryDTNot) (fun b => b != f.val x) x =
          T.eventProb (fun b => b != (negPromise f).val x) x := by
        dsimp only [RandDT.eventProb, FinDist.prob, negPromise]
        rw [FinDist.expect_map]
        refine T.expect_congr fun e _ => ?_
        simp only [queryDTNot_eval]
        have hb : ((!e.2.eval x) != f.val x) = (e.2.eval x != !f.val x) := by
          cases e.2.eval x <;> cases f.val x <;> rfl
        simp only [hb]
      rw [hrew]
      exact herr x hx
  · intro hf
    obtain ⟨T, hdep, herr⟩ := (hasPromiseRandDTDepth_iff f ε d hε).mp hf
    refine (hasPromiseRandDTDepth_iff (negPromise f) ε d hε).mpr ⟨T.map queryDTNot, ?_, fun x hx => ?_⟩
    · refine RandDT.depth_le_of_all _ d fun e he => ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      rw [queryDTNot_depth]
      exact le_trans (T.dtDepth_le_depth e₀ he₀) hdep
    · have hrew : RandDT.eventProb (T.map queryDTNot) (fun b => b != (negPromise f).val x) x =
          T.eventProb (fun b => b != f.val x) x := by
        dsimp only [RandDT.eventProb, FinDist.prob, negPromise]
        rw [FinDist.expect_map]
        refine T.expect_congr fun e _ => ?_
        simp only [queryDTNot_eval]
        have hb : ((!e.2.eval x) != !f.val x) = (e.2.eval x != f.val x) := by
          cases e.2.eval x <;> cases f.val x <;> rfl
        simp only [hb]
      rw [hrew]
      exact herr x hx

/-- Single-query zero-error `WAPP` algorithm for `gapOr m` (`t = 1/2`, via `RP(gapOr) ≤ 1`):
unlike `negPromise (gapOr m)`, `gapOr m` itself has `WAPP_0(gapOr m) ≤ 1`. -/
theorem wapp_gapOr_zero_error_le_one {m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m) :
    HasWAPPDepth (gapOr m) 0 1 := by
  let T : RandDT m Bool :=
    (uniformFinDist m hm).map fun i => .branch i fun b => .leaf b
  refine ⟨T, 1 / 2, ?_, by norm_num, fun x hx => ?_⟩
  · refine RandDT.depth_le_of_all T 1 fun e he => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    simp [dtDepth]
  · have hprob : T.eventProb id x = (hammingWt x : ℝ) / (m : ℝ) := by
      dsimp only [T, RandDT.eventProb, FinDist.prob]
      rw [FinDist.expect_map, uniformFinDist_expect]
      have hlen : ((List.finRange m).map fun i =>
          if id ((PNP.QueryTFNP.QueryDT.branch i PNP.QueryTFNP.QueryDT.leaf).eval x) = true
          then (1 : ℝ) else 0).sum =
          (hammingWt x : ℝ) := by
        have hnd : ((List.finRange m).filter fun i => x i).Nodup :=
          (List.nodup_finRange m).filter _
        have hto : ((List.finRange m).filter fun i => x i).toFinset =
            Finset.univ.filter fun i : Fin m => x i = true := by ext i; simp
        have hsum_flt : ∀ l : List (Fin m),
            (l.map fun i => if x i = true then (1 : ℝ) else 0).sum =
              ((l.filter fun i => x i).length : ℝ) := fun l => by
          induction l with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
                            cases x a <;> simp [add_comm]
        have hrew : ((List.finRange m).map fun i =>
            if id ((PNP.QueryTFNP.QueryDT.branch i PNP.QueryTFNP.QueryDT.leaf).eval x) = true
            then (1 : ℝ) else 0) =
            (List.finRange m).map fun i => if x i = true then (1 : ℝ) else 0 := by
          refine List.map_congr_left fun i _ => by rfl
        rw [hrew, hsum_flt (List.finRange m)]
        dsimp only [hammingWt]
        rw [← List.toFinset_card_of_nodup hnd, hto]
      rw [hlen, div_eq_mul_inv, mul_comm]
    obtain ⟨r, rfl⟩ := hdiv
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    constructor
    · intro h1
      have hwt := (gapOr_val_iff hx).2.mp h1
      rw [hprob, hwt, show (2 * r) / 2 = r by omega]
      push_cast
      have hhalf : (r : ℝ) / (2 * (r : ℝ)) = 1 / 2 := by field_simp
      rw [hhalf]
      constructor <;> norm_num
    · intro h0
      have hwt := (gapOr_val_iff hx).1.mp h0
      rw [hprob, hwt]
      simp

/-- Two-query `RP_{1/3}(gapOr m) ≤ 2` (`(1/2)^2 = 1/4 ≤ 1/3`). -/
theorem rp_gapOr_third_le_two {m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m) :
    HasPromiseRPDepth (gapOr m) (1 / 3) 2 := by
  obtain ⟨r, rfl⟩ := hdiv
  let mkTree : Fin (2 * r) × Fin (2 * r) → QueryDT (2 * r) Bool := fun p =>
    .branch p.1 fun b₁ => if b₁ then .leaf true else .branch p.2 fun b₂ => .leaf b₂
  let T : RandDT (2 * r) Bool :=
    ((uniformFinDist (2 * r) hm).prod (uniformFinDist (2 * r) hm)).map mkTree
  refine ⟨T, ?_, fun x hx h0 => ?_, fun x hx h1 => ?_⟩
  · refine RandDT.depth_le_of_all T 2 fun e he => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    dsimp only [mkTree, dtDepth]
    refine Nat.succ_le_succ (max_le ?_ ?_) <;> simp [dtDepth]
  · have hwt := (gapOr_val_iff hx).1.mp h0
    have hAllF : ∀ i : Fin (2 * r), x i = false := fun i => by
      by_contra hne
      have hti : x i = true := by cases hx : x i <;> simp_all
      have hpos : 0 < hammingWt x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩⟩
      omega
    dsimp only [T, RandDT.eventProb, FinDist.prob]
    rw [FinDist.expect_map, FinDist.expect_prod]
    have hcon : (uniformFinDist (2 * r) hm).expect (fun i =>
        (uniformFinDist (2 * r) hm).expect fun j =>
          if id ((mkTree (i, j)).eval x) = true then (1 : ℝ) else 0) =
        (uniformFinDist (2 * r) hm).expect fun _ => (0 : ℝ) :=
      (uniformFinDist (2 * r) hm).expect_congr fun ei _ => by
        have hinner0 : (uniformFinDist (2 * r) hm).expect (fun j =>
            if id ((mkTree (ei.2, j)).eval x) = true then (1 : ℝ) else 0) =
            (uniformFinDist (2 * r) hm).expect fun _ => (0 : ℝ) :=
          (uniformFinDist (2 * r) hm).expect_congr fun ej _ => by
            simp only [mkTree, PNP.QueryTFNP.QueryDT.eval, id, hAllF ei.2, hAllF ej.2,
              Bool.false_eq_true, ↓reduceIte]
        rw [hinner0, (uniformFinDist (2 * r) hm).expect_const 0]
    rw [hcon, (uniformFinDist (2 * r) hm).expect_const 0]
  · have hwt := (gapOr_val_iff hx).2.mp h1
    dsimp only [T, RandDT.eventProb, FinDist.prob]
    rw [FinDist.expect_map, FinDist.expect_prod]
    have hsum_not : ∀ l : List (Fin (2 * r)),
        (l.map fun i => if x i = true then (0 : ℝ) else 1).sum =
          ((l.filter fun i => !x i).length : ℝ) := fun l => by
      induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
                        cases x a <;> simp [add_comm]
    have hnd : ((List.finRange (2 * r)).filter fun i => !x i).Nodup :=
      (List.nodup_finRange (2 * r)).filter _
    have hto : ((List.finRange (2 * r)).filter fun i => !x i).toFinset =
        Finset.univ \ (Finset.univ.filter fun i : Fin (2 * r) => x i = true) := by
      ext i; simp
    have hcompl : ((List.finRange (2 * r)).filter fun i => !x i).length = 2 * r - hammingWt x := by
      rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_sdiff,
        Finset.card_univ, Fintype.card_fin]
      have hinter : (Finset.univ.filter fun i : Fin (2 * r) => x i = true) ∩ Finset.univ =
          Finset.univ.filter fun i : Fin (2 * r) => x i = true := Finset.inter_univ _
      rw [hinter]
      rfl
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hcompl_r : ((List.finRange (2 * r)).filter fun i => !x i).length = r := by
      rw [hcompl, hwt, show (2 * r) / 2 = r by omega]; omega
    have hinner : ∀ i : Fin (2 * r), (uniformFinDist (2 * r) hm).expect (fun j =>
        if (!(mkTree (i, j)).eval x) = true then (1 : ℝ) else 0) =
        if x i then (0 : ℝ) else 1 / 2 := fun i => by
      by_cases hxi : x i = true
      · simp only [hxi, ↓reduceIte]
        refine Eq.trans ((uniformFinDist (2 * r) hm).expect_congr fun _ _ => by
          simp only [mkTree, PNP.QueryTFNP.QueryDT.eval, hxi, ↓reduceIte, Bool.not_true,
            Bool.false_eq_true]) ((uniformFinDist (2 * r) hm).expect_const 0)
      · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        have hrew : (uniformFinDist (2 * r) hm).expect (fun j =>
            if (!(mkTree (i, j)).eval x) = true then (1 : ℝ) else 0) =
            (uniformFinDist (2 * r) hm).expect fun j => if x j = true then (0 : ℝ) else 1 :=
          (uniformFinDist (2 * r) hm).expect_congr fun ej _ => by
            simp only [mkTree, PNP.QueryTFNP.QueryDT.eval, hxf, Bool.false_eq_true, ↓reduceIte]
            cases x ej.2 <;> simp
        rw [hrew, uniformFinDist_expect, hsum_not, hcompl_r, div_eq_mul_inv, mul_comm]
        push_cast
        field_simp
    have hcon : (uniformFinDist (2 * r) hm).expect (fun i =>
        (uniformFinDist (2 * r) hm).expect fun j =>
          if (!(mkTree (i, j)).eval x) = true then (1 : ℝ) else 0) =
        (uniformFinDist (2 * r) hm).expect fun i => if x i = true then (0 : ℝ) else 1 / 2 :=
      (uniformFinDist (2 * r) hm).expect_congr fun ei _ => hinner ei.2
    rw [hcon, uniformFinDist_expect]
    have hsum_half : ∀ l : List (Fin (2 * r)),
        (l.map fun i => if x i = true then (0 : ℝ) else 1 / 2).sum =
          ((l.filter fun i => !x i).length : ℝ) * (1 / 2) := fun l => by
      induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          cases x a <;> (simp; try ring)
    rw [hsum_half, hcompl_r]
    push_cast
    have hq : ((2 * (r : ℝ))⁻¹ * ((r : ℝ) * (1 / 2))) = 1 / 4 := by field_simp; norm_num
    linarith

/-- Combining `Fact 7` and `Fact 9` on `negPromise (gapOr m)`: `WAPP_{1/n}(¬GapOr_m) = Ω(log n)`
(`m / 4 < d ∨ n ≤ 4 * 9 ^ d`). Notice `WAPP` is asymmetric: `gapOr m` itself satisfies
`WAPP_0(gapOr m) = 1` (`wapp_gapOr_zero_error_le_one`), whereas `¬GapOr_m` requires `Ω(log n)`
just like `BPP_{1/n}(gapOr m)`. -/
theorem wapp_neg_gapOr_inv_n_omega_log {m n d : Nat} (hm : 0 < m) (hdiv : 2 ∣ m) (hn : 10 ≤ n)
    (hwapp : HasWAPPDepth (negPromise (gapOr m)) (1 / (n : ℝ)) d) :
    m / 4 < d ∨ n ≤ 4 * 9 ^ d := by
  by_cases hdm : m / 4 < d
  · exact Or.inl hdm
  · right
    have hdle : d ≤ m / 4 := Nat.le_of_not_lt hdm
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hε0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hε10 : (1 : ℝ) / (n : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 10)]
      exact_mod_cast (by omega : 1 * 10 ≤ 1 * n)
    have hsupp_neg : ∀ (z : Bool),
        FinDistSupportedOnVal (gapOrDist m hm hdiv (!z)) (negPromise (gapOr m)) z := fun z e he => by
      rcases gapOrDist_supported m hm hdiv (!z) e he with h0 | ⟨hd, hv⟩
      · exact Or.inl h0
      · right
        refine ⟨hd, ?_⟩
        dsimp only [negPromise]
        rw [hv]
        cases z <;> rfl
    have hD2 : FinDistSupportedOnDom (gapOrDist m hm hdiv false) (negPromise (gapOr m)) := fun e he => by
      rcases hsupp_neg true e he with h0 | ⟨hd, _⟩
      · exact Or.inl h0
      · exact Or.inr hd
    obtain ⟨c, hwid, hpos1, hle0, _⟩ := fact7_wapp_conjunction_extraction hε0 hε10
      (hsupp_neg false) (hsupp_neg true) hD2 hwapp
    simp only [Bool.not_false, Bool.not_true] at hpos1 hle0
    rcases (fact9_gapOr_conjunction hm hdiv c).1.1 with h0 | h1
    · rw [h0] at hpos1; exact absurd hpos1 (lt_irrefl 0)
    · have hcomb := (fact9_gapOr_conjunction hm hdiv c).2 h1 (le_trans hwid hdle)
      rw [h1, mul_one] at hle0
      have hpow_le : (3 : ℝ)⁻¹ ^ d ≤ (3 : ℝ)⁻¹ ^ c.fixed.length := by
        rw [inv_pow, inv_pow, inv_eq_one_div, inv_eq_one_div]
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        exact pow_le_pow_right₀ (by norm_num) hwid
      have hsq : ((3 : ℝ)⁻¹ ^ d) ^ 2 ≤ (2 * Real.sqrt (1 / (n : ℝ))) ^ 2 := by
        have ha : 0 ≤ (3 : ℝ)⁻¹ ^ d := by positivity
        have hb := le_trans hpow_le (le_trans hcomb hle0)
        exact pow_le_pow_left₀ ha hb 2
      have hr : (2 * Real.sqrt (1 / (n : ℝ))) ^ 2 = 4 / (n : ℝ) := by
        calc (2 * Real.sqrt (1 / (n : ℝ))) ^ 2 = 4 * Real.sqrt (1 / (n : ℝ)) ^ 2 := by ring
          _ = 4 * (1 / (n : ℝ)) := by rw [Real.sq_sqrt (le_of_lt hε0)]
          _ = 4 / (n : ℝ) := by ring
      have hl : ((3 : ℝ)⁻¹ ^ d) ^ 2 = ((9 : ℝ) ^ d)⁻¹ := by
        rw [inv_pow, inv_pow]
        congr 1
        calc ((3 : ℝ) ^ d) ^ 2 = ((3 : ℝ) ^ 2) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ = (9 : ℝ) ^ d := by norm_num
      rw [hl, hr, inv_eq_one_div, div_le_div_iff₀ (by positivity) hnpos] at hsq
      have hnat : (n : ℝ) ≤ ((4 * 9 ^ d : Nat) : ℝ) := by push_cast; linarith
      exact_mod_cast hnat

/-- Combining `hasPromiseRandDTDepth_neg_iff` and `wapp_neg_gapOr_inv_n_omega_log`:
`BPP_{1/n}(GapOr_m) = Ω(log n)` (`m / 4 < d ∨ n ≤ 4 * 9 ^ d`). -/
theorem bpp_gapOr_inv_n_omega_log {m n d : Nat} (hm : 0 < m) (hdiv : 2 ∣ m) (hn : 10 ≤ n)
    (hbpp : HasPromiseRandDTDepth (gapOr m) (1 / (n : ℝ)) d) :
    m / 4 < d ∨ n ≤ 4 * 9 ^ d := by
  have hneg := (hasPromiseRandDTDepth_neg_iff (f := gapOr m) (by positivity)).mpr hbpp
  exact wapp_neg_gapOr_inv_n_omega_log hm hdiv hn
    (hasPromiseRandDTDepth_implies_hasWAPPDepth (by positivity) hneg)

/-! ## Section 4: `Claim 11`, Mixture Factorization, `Claim 10`, & `[BGKW20-E4]` Pure-`ℚ` Bounds -/

/-- **`Claim 11` (Cauchy–Schwarz / Variance Positivity):**
For nonnegative `α, β : ι → ℝ` on finite set `S` with `∃ k ∈ S, 0 < α k * β k`,
`(∑ k ∈ S, α k * β k) ^ 2 ≤ (∑ k ∈ S, α k) * (∑ k ∈ S, α k * β k ^ 2)`, proved via the
elementary identity `∑ α_k (A β_k - B)^2 = A (A ∑ α_k β_k^2 - B^2) ≥ 0`. -/
theorem claim11_cauchy_schwarz {ι : Type} (S : Finset ι) (α β : ι → ℝ)
    (hnn : ∀ k ∈ S, 0 ≤ α k ∧ 0 ≤ β k) (hpos : ∃ k ∈ S, 0 < α k * β k) :
    0 < (∑ k ∈ S, α k) ∧
    (∑ k ∈ S, α k * β k) ^ 2 ≤ (∑ k ∈ S, α k) * (∑ k ∈ S, α k * β k ^ 2) := by
  let A : ℝ := ∑ k ∈ S, α k
  let B : ℝ := ∑ k ∈ S, α k * β k
  obtain ⟨k₀, hk₀, hmul0⟩ := hpos
  have hα0 : 0 < α k₀ := by
    by_contra hle
    have h0 : α k₀ = 0 := le_antisymm (le_of_not_gt hle) (hnn k₀ hk₀).1
    rw [h0, zero_mul] at hmul0
    exact lt_irrefl 0 hmul0
  have hApos : 0 < A := by
    dsimp only [A]
    have hle : α k₀ ≤ ∑ k ∈ S, α k :=
      Finset.single_le_sum (fun k hk => (hnn k hk).1) hk₀
    linarith
  refine ⟨hApos, ?_⟩
  have hsq_nn : 0 ≤ ∑ k ∈ S, α k * (A * β k - B) ^ 2 :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hnn k hk).1 (sq_nonneg _)
  have hexpand : ∑ k ∈ S, α k * (A * β k - B) ^ 2 =
      A ^ 2 * (∑ k ∈ S, α k * β k ^ 2) - 2 * A * B * (∑ k ∈ S, α k * β k) +
        B ^ 2 * (∑ k ∈ S, α k) := by
    have hrew : ∀ k ∈ S, α k * (A * β k - B) ^ 2 =
        A ^ 2 * (α k * β k ^ 2) - (2 * A * B) * (α k * β k) + B ^ 2 * α k := fun k _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hid : ∑ k ∈ S, α k * (A * β k - B) ^ 2 = A * (A * (∑ k ∈ S, α k * β k ^ 2) - B ^ 2) := by
    rw [hexpand]
    change A ^ 2 * (∑ k ∈ S, α k * β k ^ 2) - 2 * A * B * B + B ^ 2 * A = _
    ring
  rw [hid] at hsq_nn
  have hdiff : 0 ≤ A * (∑ k ∈ S, α k * β k ^ 2) - B ^ 2 :=
    nonneg_of_mul_nonneg_right hsq_nn hApos
  change B ^ 2 ≤ A * (∑ k ∈ S, α k * β k ^ 2)
  linarith

/-- Uniform distribution over all `n`-bit assignments of exact Hamming weight `k` (`k ≤ n`). -/
noncomputable def weightDist (n k : Nat) (hk : k ≤ n) : FinDist (Assignment n) :=
  let sup := (Finset.univ.filter fun y : Assignment n => hammingWt y = k).toList
  { entries := sup.map fun y => ((sup.length : ℝ)⁻¹, y)
    nonneg := fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    sum_one := by
      have hne : sup ≠ [] := by
        let witness : Assignment n := fun i => decide (i.val < k)
        have hwt : hammingWt witness = k := by
          dsimp only [hammingWt, witness]
          have hfin : (Finset.univ.filter fun i : Fin n => decide (i.val < k) = true) =
              Finset.univ.filter fun i : Fin n => i.val < k := by ext i; simp
          have hcard : (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
            conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ (α := Fin k)]
            refine Finset.card_bij (fun (i : Fin n) hi =>
                (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          simpa [hfin] using hcard
        exact List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hwt⟩))
      have hlen_pos : 0 < sup.length := List.length_pos_iff.mpr hne
      rw [List.map_map]
      have hfl : ∀ (L : List (Assignment n)) (w : ℝ),
          (L.map (Prod.fst ∘ fun x => (w, x))).sum = (L.length : ℝ) * w := by
        intro L w
        induction L with
        | nil => simp
        | cons _ xs ih =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons, ih]
            push_cast; ring
      rw [hfl sup (sup.length : ℝ)⁻¹]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlen_pos)) }

private theorem weightDist_len {n k : Nat} (_hk : k ≤ n) :
    (Finset.univ.filter fun y : Assignment n => hammingWt y = k).toList.length = n.choose k := by
  have h0 : subcubePosCount (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube n Unit) = 0 := by
    simp [subcubePosCount]
  have htri := subcubeHammingCard
    (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube n Unit) k (by omega)
  have hmem_all : ∀ y : Assignment n,
      (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube n Unit).mem y = true := fun _ => rfl
  have hcard : (Finset.univ.filter fun y : Assignment n => hammingWt y = k).card = n.choose k := by
    simpa [h0, hmem_all] using htri
  rw [Finset.length_toList, hcard]

/-- Hard mixture distribution `D_ζ` for `Maj_n ◦ GapOr_m^n`: sample `y` uniformly of Hamming
weight `k` (`k ≤ n`) and independently sample block `i` from `gapOrDist m hm hdiv (y i)`. -/
noncomputable def majGapOrDist (n m : Nat) (_hn : 0 < n) (hm : 0 < m) (hdiv : 2 ∣ m)
    (k : Nat) (hk : k ≤ n) : FinDist (Assignment (n * m)) :=
  distBind (weightDist n k hk) fun y =>
    (finVecDist n fun i => gapOrDist m hm hdiv (y i)).map (joinBlocks hm)

private theorem majGapOrDist_supported {n m : Nat} (hn : 0 < n) (hm : 0 < m) (hdiv : 2 ∣ m)
    (k : Nat) (hk : k ≤ n) (z : Bool) (hz : ∀ y : Assignment n, hammingWt y = k → majFn n y = z) :
    FinDistSupportedOnVal (majGapOrDist n m hn hm hdiv k hk)
      ((PromiseBool.ofTotal (majFn n)).compose (gapOr m)) z := by
  intro e he
  right
  dsimp only [majGapOrDist, distBind] at he
  obtain ⟨ey, hey, hmap⟩ := List.mem_flatMap.mp he
  obtain ⟨ex, hex, rfl⟩ := List.mem_map.mp hmap
  obtain ⟨exs, hexs, rfl⟩ := List.mem_map.mp hex
  have hy_wt : hammingWt ey.2 = k := by
    dsimp only [weightDist] at hey
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hey
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
  have hxs_mem : ∀ i : Fin n, ∃ w, (w, exs.2 i) ∈ (gapOrDist m hm hdiv (ey.2 i)).entries := by
    intro i
    have hrec : ∀ (l : Nat) (F : Fin l → FinDist (Assignment m)) (ev : ℝ × (Fin l → Assignment m)),
        ev ∈ (finVecDist l F).entries → ∀ j : Fin l, ∃ w, (w, ev.2 j) ∈ (F j).entries := by
      intro l
      induction l with
      | zero => intro _ _ _ j; exact Fin.elim0 j
      | succ l ihl =>
          intro F ev hev j
          dsimp only [finVecDist, distBind] at hev
          obtain ⟨e₀, he₀, hm₁⟩ := List.mem_flatMap.mp hev
          obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hm₁
          obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he₁
          refine Fin.cases ?_ ?_ j
          · exact ⟨e₀.1, he₀⟩
          · intro j'; exact ihl (fun t => F t.succ) e₂ he₂ j'
    exact hrec n (fun l => gapOrDist m hm hdiv (ey.2 l)) exs hexs i
  have hdom_all : ∀ i : Fin n,
      (gapOr m).dom (blockSlice (joinBlocks hm exs.2) i) ∧
      (gapOr m).val (blockSlice (joinBlocks hm exs.2) i) = ey.2 i := fun i => by
    rw [blockSlice_joinBlocks hm exs.2 i]
    obtain ⟨w, hw⟩ := hxs_mem i
    rcases gapOrDist_supported m hm hdiv (ey.2 i) (w, exs.2 i) hw with hw0 | ⟨hd, hv⟩
    · exfalso
      cases hby : ey.2 i with
      | false =>
          simp only [gapOrDist, hby, FinDist.pure, List.mem_singleton] at hw
          have h10 : (1 : ℝ) = 0 := (congrArg Prod.fst hw).symm.trans hw0
          norm_num at h10
      | true =>
          simp only [gapOrDist, hby] at hw
          obtain ⟨_, _, hweq⟩ := List.mem_map.mp hw
          have hlen_ne : (Finset.univ.filter fun x : Assignment m =>
              hammingWt x = m / 2).toList.length ≠ 0 := by
            intro h0
            have hp := (gapOrDist m hm hdiv true).sum_one
            dsimp only [gapOrDist] at hp
            have hnil := List.eq_nil_of_length_eq_zero h0
            simp [hnil] at hp
          have hne : ((Finset.univ.filter fun x : Assignment m =>
              hammingWt x = m / 2).toList.length : ℝ)⁻¹ ≠ 0 :=
            inv_ne_zero (Nat.cast_ne_zero.mpr hlen_ne)
          exact hne ((congrArg Prod.fst hweq).trans hw0)
    · exact ⟨hd, hv⟩
  refine ⟨⟨fun i => (hdom_all i).1, trivial⟩, ?_⟩
  dsimp only [PromiseBool.compose, PromiseBool.ofTotal]
  have hveq : (fun i => (gapOr m).val (blockSlice (joinBlocks hm exs.2) i)) = ey.2 :=
    funext fun i => (hdom_all i).2
  rw [hveq]
  exact hz ey.2 hy_wt

private theorem powersetCard_step_sum {n : Nat} (A : Finset (Fin n)) (s : Nat) (w : Fin n → ℝ) :
    ((s + 1 : Nat) : ℝ) * (∑ T ∈ A.powersetCard (s + 1), ∏ k ∈ T, w k) =
      ∑ S ∈ A.powersetCard s, (∏ k ∈ S, w k) * ∑ i ∈ A \ S, w i := by
  classical
  let LHS_sig := (A.powersetCard (s + 1)).sigma fun T => T
  let RHS_sig := (A.powersetCard s).sigma fun S => A \ S
  have hL : ((s + 1 : Nat) : ℝ) * (∑ T ∈ A.powersetCard (s + 1), ∏ k ∈ T, w k) =
      ∑ p ∈ LHS_sig, ∏ k ∈ p.1, w k := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hcard : T.card = s + 1 := (Finset.mem_powersetCard.mp hT).2
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hR : (∑ S ∈ A.powersetCard s, (∏ k ∈ S, w k) * ∑ i ∈ A \ S, w i) =
      ∑ p ∈ RHS_sig, (∏ k ∈ insert p.2 p.1, w k) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    rw [Finset.prod_insert hiS, mul_comm (w i)]
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨T, i⟩ hp
    obtain ⟨hT, hiT⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hTA, hTc⟩ := Finset.mem_powersetCard.mp hT
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun j hj => hTA (Finset.erase_subset _ _ hj),
      by rw [Finset.card_erase_of_mem hiT, hTc]; omega⟩,
      Finset.mem_sdiff.mpr ⟨hTA hiT, Finset.notMem_erase i T⟩⟩
  · intro ⟨T₁, i₁⟩ hp₁ ⟨T₂, i₂⟩ hp₂ heq
    have hiT₁ := (Finset.mem_sigma.mp hp₁).2
    have hiT₂ := (Finset.mem_sigma.mp hp₂).2
    have hi : i₁ = i₂ := by injection heq
    have he : T₁.erase i₁ = T₂.erase i₂ := by
      dsimp only at heq
      exact congrArg Sigma.fst heq
    dsimp only at hiT₁ hiT₂
    have hT : T₁ = T₂ :=
      (Finset.insert_erase hiT₁).symm.trans ((congrArg₂ insert hi he).trans (Finset.insert_erase hiT₂))
    cases hT; cases hi; rfl
  · intro ⟨S, i⟩ hq
    obtain ⟨hS, hi⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hSA, hSc⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hiA, hiS⟩ := Finset.mem_sdiff.mp hi
    refine ⟨⟨insert i S, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hiA, hSA⟩, by rw [Finset.card_insert_of_notMem hiS, hSc]⟩,
      Finset.mem_insert_self i S⟩, ?_⟩
    simp [Finset.erase_insert hiS]
  · intro ⟨T, i⟩ hp
    have hiT := (Finset.mem_sigma.mp hp).2
    rw [Finset.insert_erase hiT]

private theorem powersetCard_step2_sum {n : Nat} (A : Finset (Fin n)) (s : Nat) (w : Fin n → ℝ) :
    (((s + 1) * (s + 2) : Nat) : ℝ) * (∑ T ∈ A.powersetCard (s + 2), ∏ k ∈ T, w k) =
      ∑ S ∈ A.powersetCard s, (∏ k ∈ S, w k) *
        ((∑ i ∈ A \ S, w i) ^ 2 - ∑ i ∈ A \ S, w i ^ 2) := by
  classical
  have hstep1 := powersetCard_step_sum A (s + 1) w
  have hmul : (((s + 1) * (s + 2) : Nat) : ℝ) * (∑ T ∈ A.powersetCard (s + 2), ∏ k ∈ T, w k) =
      ((s + 1 : Nat) : ℝ) * ∑ T ∈ A.powersetCard (s + 1), (∏ k ∈ T, w k) * ∑ j ∈ A \ T, w j := by
    calc (((s + 1) * (s + 2) : Nat) : ℝ) * (∑ T ∈ A.powersetCard (s + 2), ∏ k ∈ T, w k)
        = ((s + 1 : Nat) : ℝ) * (((s + 2 : Nat) : ℝ) * ∑ T ∈ A.powersetCard (s + 2), ∏ k ∈ T, w k) := by
            push_cast; ring
      _ = ((s + 1 : Nat) : ℝ) * _ := by rw [hstep1]
  rw [hmul]
  let LHS_sig := (A.powersetCard (s + 1)).sigma fun T => T
  let RHS_sig := (A.powersetCard s).sigma fun S => A \ S
  have hL : ((s + 1 : Nat) : ℝ) *
        (∑ T ∈ A.powersetCard (s + 1), (∏ k ∈ T, w k) * ∑ j ∈ A \ T, w j) =
      ∑ p ∈ LHS_sig, (∏ k ∈ p.1, w k) * ∑ j ∈ A \ p.1, w j := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hcard : T.card = s + 1 := (Finset.mem_powersetCard.mp hT).2
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hR : (∑ S ∈ A.powersetCard s, (∏ k ∈ S, w k) *
        ((∑ i ∈ A \ S, w i) ^ 2 - ∑ i ∈ A \ S, w i ^ 2)) =
      ∑ p ∈ RHS_sig, (∏ k ∈ insert p.2 p.1, w k) * ∑ j ∈ A \ insert p.2 p.1, w j := by
    have hinner : ∀ S ∈ A.powersetCard s,
        (∏ k ∈ S, w k) * ((∑ i ∈ A \ S, w i) ^ 2 - ∑ i ∈ A \ S, w i ^ 2) =
        ∑ i ∈ A \ S, (∏ k ∈ insert i S, w k) * ∑ j ∈ A \ insert i S, w j := fun S _ => by
      have hterm : ∀ i ∈ A \ S, (∏ k ∈ insert i S, w k) * ∑ j ∈ A \ insert i S, w j =
          (∏ k ∈ S, w k) * (w i * (∑ j ∈ A \ S, w j) - w i ^ 2) := fun i hi => by
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hsd : A \ insert i S = (A \ S).erase i := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [Finset.prod_insert hiS, hsd, Finset.sum_erase_eq_sub hi]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_mul, sq]
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl hinner
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨T, i⟩ hp
    obtain ⟨hT, hiT⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hTA, hTc⟩ := Finset.mem_powersetCard.mp hT
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun j hj => hTA (Finset.erase_subset _ _ hj),
      by rw [Finset.card_erase_of_mem hiT, hTc]; omega⟩,
      Finset.mem_sdiff.mpr ⟨hTA hiT, Finset.notMem_erase i T⟩⟩
  · intro ⟨T₁, i₁⟩ hp₁ ⟨T₂, i₂⟩ hp₂ heq
    have hiT₁ := (Finset.mem_sigma.mp hp₁).2
    have hiT₂ := (Finset.mem_sigma.mp hp₂).2
    have hi : i₁ = i₂ := by injection heq
    dsimp only at heq hiT₁ hiT₂
    have he : T₁.erase i₁ = T₂.erase i₂ := congrArg Sigma.fst heq
    have hT : T₁ = T₂ :=
      (Finset.insert_erase hiT₁).symm.trans ((congrArg₂ insert hi he).trans (Finset.insert_erase hiT₂))
    cases hT; cases hi; rfl
  · intro ⟨S, i⟩ hq
    obtain ⟨hS, hi⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hSA, hSc⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hiA, hiS⟩ := Finset.mem_sdiff.mp hi
    refine ⟨⟨insert i S, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hiA, hSA⟩, by rw [Finset.card_insert_of_notMem hiS, hSc]⟩,
      Finset.mem_insert_self i S⟩, ?_⟩
    simp [Finset.erase_insert hiS]
  · intro ⟨T, i⟩ hp
    have hiT := (Finset.mem_sigma.mp hp).2
    rw [Finset.insert_erase hiT]

private theorem nodup_list_map_sum {α : Type} [DecidableEq α] :
    ∀ (L : List α) (f : α → ℝ), L.Nodup → (L.map f).sum = ∑ a ∈ L.toFinset, f a
  | [], _, _ => by simp
  | a :: as, f, hnd => by
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      have hnotin : a ∉ as.toFinset := by simpa using ha
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnotin]
      exact congrArg (f a + ·) (nodup_list_map_sum as f hnd')

private noncomputable def setA {n m : Nat} (c : Subcube (n * m) Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => subcubePosCount (blockSubcube c i) = 0

private noncomputable def setB {n m : Nat} (c : Subcube (n * m) Bool) : Finset (Fin n) :=
  Finset.univ \ setA c

private noncomputable def ciProb {n m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m)
    (c : Subcube (n * m) Bool) (i : Fin n) : ℝ :=
  subcubeProb (gapOrDist m hm hdiv true) (blockSubcube c i)

private noncomputable def pCoeff {n m : Nat} (c : Subcube (n * m) Bool) (k : Nat) : ℝ :=
  if (setB c).card ≤ k then
    (((setA c).card.choose (k - (setB c).card) : Nat) : ℝ) / ((n.choose k : Nat) : ℝ)
  else 0

private noncomputable def qCoeff {n m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m)
    (c : Subcube (n * m) Bool) (s : Nat) : ℝ :=
  (∑ S ∈ (setA c).powersetCard s, ∏ i ∈ S, ciProb hm hdiv c i) /
    (((setA c).card.choose s : Nat) : ℝ)

private theorem majGapOrDist_subcubeProb_eq {n m : Nat} (hn : 0 < n) (hm : 0 < m) (hdiv : 2 ∣ m)
    (k : Nat) (hk : k ≤ n) (c : Subcube (n * m) Bool) :
    subcubeProb (majGapOrDist n m hn hm hdiv k hk) c =
      pCoeff c k * (∏ i ∈ setB c, ciProb hm hdiv c i) * qCoeff hm hdiv c (k - (setB c).card) := by
  classical
  have hprod_step : subcubeProb (majGapOrDist n m hn hm hdiv k hk) c =
      (weightDist n k hk).expect fun y =>
        ∏ i : Fin n, subcubeProb (gapOrDist m hm hdiv (y i)) (blockSubcube c i) := by
    dsimp only [subcubeProb, majGapOrDist]
    rw [distExpect_bind]
    refine (weightDist n k hk).expect_congr fun ey _ => ?_
    rw [FinDist.expect_map]
    have hcongr : (finVecDist n fun i => gapOrDist m hm hdiv (ey.2 i)).expect
        (fun xs => if c.mem (joinBlocks hm xs) then (1 : ℝ) else 0) =
        (finVecDist n fun i => gapOrDist m hm hdiv (ey.2 i)).expect
          (fun xs => ∏ i : Fin n, if (blockSubcube c i).mem (xs i) then (1 : ℝ) else 0) := by
      refine (finVecDist n fun i => gapOrDist m hm hdiv (ey.2 i)).expect_congr fun exs _ => ?_
      by_cases hmem : c.mem (joinBlocks hm exs.2) = true
      · have hall := (blockSubcube_mem_iff hm c exs.2).mp hmem
        simp only [hmem, ↓reduceIte]
        symm
        exact Finset.prod_eq_one fun i _ => by simp [hall i]
      · have hnot : ¬ ∀ i : Fin n, (blockSubcube c i).mem (exs.2 i) = true :=
          fun hall => hmem ((blockSubcube_mem_iff hm c exs.2).mpr hall)
        obtain ⟨i₀, hi₀⟩ := not_forall.mp hnot
        simp only [hmem, Bool.false_eq_true, ↓reduceIte]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hcongr]
    exact finVecDist_expect_prod n (fun i => gapOrDist m hm hdiv (ey.2 i))
      (fun i x => if (blockSubcube c i).mem x then (1 : ℝ) else 0)
  rw [hprod_step]
  dsimp only [weightDist, FinDist.expect]
  rw [List.map_map]
  let sup := (Finset.univ.filter fun y : Assignment n => hammingWt y = k).toList
  have hsum_sup : (sup.map ((fun e : ℝ × Assignment n =>
      e.1 * ∏ i : Fin n, subcubeProb (gapOrDist m hm hdiv (e.2 i)) (blockSubcube c i)) ∘
      fun y => ((sup.length : ℝ)⁻¹, y))).sum =
      (∑ y ∈ Finset.univ.filter (fun y : Assignment n => hammingWt y = k),
        ∏ i : Fin n, subcubeProb (gapOrDist m hm hdiv (y i)) (blockSubcube c i)) /
      ((n.choose k : Nat) : ℝ) := by
    have hfl : ∀ (l : List (Assignment n)) (w : ℝ) (f : Assignment n → ℝ),
        (l.map ((fun e : ℝ × Assignment n => e.1 * f e.2) ∘ fun y => (w, y))).sum =
          w * (l.map f).sum := fun l w f => by
      induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih]; ring
    rw [hfl sup (sup.length : ℝ)⁻¹
      (fun y => ∏ i : Fin n, subcubeProb (gapOrDist m hm hdiv (y i)) (blockSubcube c i)),
      weightDist_len hk, div_eq_mul_inv, mul_comm]
    congr 1
    rw [nodup_list_map_sum _ _ (Finset.nodup_toList _)]
    congr 1
    ext y; simp
  rw [hsum_sup]
  have hy_prod : ∀ y : Assignment n,
      (∏ i : Fin n, subcubeProb (gapOrDist m hm hdiv (y i)) (blockSubcube c i)) =
      if ∀ i ∈ setB c, y i = true then
        (∏ i ∈ setB c, ciProb hm hdiv c i) *
          (∏ i ∈ (setA c).filter (fun i => y i = true), ciProb hm hdiv c i)
      else 0 := fun y => by
    by_cases hB : ∀ i ∈ setB c, y i = true
    · split_ifs
      have hdisj : Disjoint (setB c) (setA c) := Finset.sdiff_disjoint
      have hunion : setB c ∪ setA c = Finset.univ := by
        ext i; simp [setB]
      have hsplit_AB : ∀ g : Fin n → ℝ, (∏ i : Fin n, g i) =
          (∏ i ∈ setB c, g i) * (∏ i ∈ setA c, g i) := fun g => by
        rw [← hunion, Finset.prod_union hdisj]
      rw [hsplit_AB]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [hB i hi]; rfl
      · have hdisj2 : Disjoint ((setA c).filter fun i => y i = true)
            ((setA c).filter fun i => y i = false) :=
          Finset.disjoint_left.mpr fun i h1 h2 => by
            have e1 := (Finset.mem_filter.mp h1).2
            have e2 := (Finset.mem_filter.mp h2).2
            rw [e1] at e2; cases e2
        have hunion2 : ((setA c).filter fun i => y i = true) ∪
            ((setA c).filter fun i => y i = false) = setA c := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro hi
            cases hyi : y i with
            | true => exact Or.inl ⟨hi, rfl⟩
            | false => exact Or.inr ⟨hi, rfl⟩
        have hsplit_A : ∀ g : Fin n → ℝ, (∏ i ∈ setA c, g i) =
            (∏ i ∈ (setA c).filter (fun i => y i = true), g i) *
            (∏ i ∈ (setA c).filter (fun i => y i = false), g i) := fun g => by
          conv_lhs => rw [← hunion2, Finset.prod_union hdisj2]
        rw [hsplit_A]
        have hones : (∏ i ∈ (setA c).filter (fun i => y i = false),
            subcubeProb (gapOrDist m hm hdiv (y i)) (blockSubcube c i)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            obtain ⟨hiA, hyi⟩ := Finset.mem_filter.mp hi
            rw [hyi]
            exact (fact9_gapOr_conjunction hm hdiv (blockSubcube c i)).1.2.mpr
              (Finset.mem_filter.mp hiA).2
        have htrues : (∏ i ∈ (setA c).filter (fun i => y i = true),
            subcubeProb (gapOrDist m hm hdiv (y i)) (blockSubcube c i)) =
            ∏ i ∈ (setA c).filter (fun i => y i = true), ciProb hm hdiv c i :=
          Finset.prod_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]; rfl
        rw [htrues, hones, mul_one]
    · simp only [hB, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hB
      obtain ⟨hi₀B, hynot⟩ := not_imp.mp hi₀
      have hy0 : y i₀ = false := Bool.eq_false_iff.mpr fun h => hynot h
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hy0]
      have hposne : subcubePosCount (blockSubcube c i₀) ≠ 0 := by
        simpa [setB, setA] using hi₀B
      rcases (fact9_gapOr_conjunction hm hdiv (blockSubcube c i₀)).1.1 with h0 | h1
      · exact h0
      · exact absurd ((fact9_gapOr_conjunction hm hdiv (blockSubcube c i₀)).1.2.mp h1) hposne
  rw [Finset.sum_congr rfl fun y _ => hy_prod y]
  by_cases hBk : (setB c).card ≤ k
  · have hfilter_sum : (∑ y ∈ Finset.univ.filter (fun y : Assignment n => hammingWt y = k),
        if ∀ i ∈ setB c, y i = true then
          (∏ i ∈ setB c, ciProb hm hdiv c i) *
            (∏ i ∈ (setA c).filter (fun i => y i = true), ciProb hm hdiv c i)
        else 0) =
        (∏ i ∈ setB c, ciProb hm hdiv c i) *
          (∑ S ∈ (setA c).powersetCard (k - (setB c).card), ∏ i ∈ S, ciProb hm hdiv c i) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun y _ => (setA c).filter fun i => y i = true) ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨hy1, hyB⟩ := Finset.mem_filter.mp hy
        have hywt : hammingWt y = k := (Finset.mem_filter.mp hy1).2
        have hsubA : ((setA c).filter fun i => y i = true) ⊆ setA c := Finset.filter_subset _ _
        have hY : (Finset.univ.filter fun i : Fin n => y i = true) =
            setB c ∪ ((setA c).filter fun i => y i = true) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hiB : i ∈ setB c
          · simp [hiB, hyB i hiB]
          · have hiA : i ∈ setA c := by simp [setB] at hiB; exact hiB
            simp [hiB, hiA]
        have hdisj : Disjoint (setB c) ((setA c).filter fun i => y i = true) :=
          Finset.disjoint_left.mpr fun i h1 h2 =>
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1
        have hwt : (setB c).card + ((setA c).filter fun i => y i = true).card = k := by
          have : (Finset.univ.filter fun i : Fin n => y i = true).card = k := hywt
          rwa [hY, Finset.card_union_of_disjoint hdisj] at this
        exact Finset.mem_powersetCard.mpr ⟨hsubA, by omega⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have hB₁ := (Finset.mem_filter.mp hy₁).2
        have hB₂ := (Finset.mem_filter.mp hy₂).2
        funext i
        by_cases hiB : i ∈ setB c
        · rw [hB₁ i hiB, hB₂ i hiB]
        · have hiA : i ∈ setA c := by simp [setB] at hiB; exact hiB
          have h1 : y₁ i = true ↔ i ∈ (setA c).filter fun j => y₁ j = true := by simp [hiA]
          have h2 : y₂ i = true ↔ i ∈ (setA c).filter fun j => y₂ j = true := by simp [hiA]
          cases hy1 : y₁ i <;> cases hy2 : y₂ i
          · rfl
          · exfalso
            have hm2 : i ∈ (setA c).filter fun j => y₂ j = true := h2.mp hy2
            rw [← heq] at hm2
            exact Bool.false_ne_true (hy1 ▸ h1.mpr hm2)
          · exfalso
            have hm1 : i ∈ (setA c).filter fun j => y₁ j = true := h1.mp hy1
            rw [heq] at hm1
            exact Bool.false_ne_true (hy2 ▸ h2.mpr hm1)
          · rfl
      · intro S hS
        obtain ⟨hSA, hSc⟩ := Finset.mem_powersetCard.mp hS
        let y : Assignment n := fun i => decide (i ∈ setB c ∪ S)
        have hywt : hammingWt y = k := by
          have hdisj : Disjoint (setB c) S :=
            Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (hSA h2)
          have hY : (Finset.univ.filter fun i : Fin n => y i = true) = setB c ∪ S := by
            ext i; simp [y]
          dsimp only [hammingWt]
          rw [hY, Finset.card_union_of_disjoint hdisj, hSc]
          exact Nat.add_sub_of_le hBk
        have hyB : ∀ i ∈ setB c, y i = true := fun i hi => by simp [y, hi]
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hywt⟩, hyB⟩, ?_⟩
        ext i
        simp only [Finset.mem_filter, y, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨hiA, hiB | hiS⟩
          · exact absurd hiA (Finset.mem_sdiff.mp hiB).2
          · exact hiS
        · intro hiS; exact ⟨hSA hiS, Or.inr hiS⟩
      · intro y _; rfl
    rw [hfilter_sum]
    dsimp only [pCoeff, qCoeff]
    simp only [hBk, ↓reduceIte]
    have hA_le : k - (setB c).card ≤ (setA c).card := by
      have hcardA : (setA c).card + (setB c).card = n := by
        have := Finset.card_sdiff_add_card_inter Finset.univ (setA c)
        rw [Finset.univ_inter] at this
        change (setB c).card + (setA c).card = Fintype.card (Fin n) at this
        rw [Fintype.card_fin] at this
        omega
      omega
    have hcho_pos : (((setA c).card.choose (k - (setB c).card) : Nat) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hA_le))
    field_simp
  · have hzero : (∑ y ∈ Finset.univ.filter (fun y : Assignment n => hammingWt y = k),
        if ∀ i ∈ setB c, y i = true then
          (∏ i ∈ setB c, ciProb hm hdiv c i) *
            (∏ i ∈ (setA c).filter (fun i => y i = true), ciProb hm hdiv c i)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hywt : hammingWt y = k := (Finset.mem_filter.mp hy).2
      have hnotB : ¬ ∀ i ∈ setB c, y i = true := fun hB => by
        have hsub : setB c ⊆ Finset.univ.filter fun i : Fin n => y i = true :=
          fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB i hi⟩
        have hle := Finset.card_le_card hsub
        change (setB c).card ≤ hammingWt y at hle
        omega
      simp [hnotB]
    rw [hzero]
    dsimp only [pCoeff]
    simp only [hBk, ↓reduceIte]
    simp

private theorem setA_card_add_setB_card {n m : Nat} (c : Subcube (n * m) Bool) :
    (setA c).card + (setB c).card = n := by
  have h := Finset.card_sdiff_add_card_inter Finset.univ (setA c)
  rw [Finset.univ_inter] at h
  change (setB c).card + (setA c).card = Fintype.card (Fin n) at h
  rw [Fintype.card_fin] at h
  omega

/-- **`Claim 10(i)` (Exact `p_ζ` Ratios):**
For `n = 2 * h` with `2 ≤ n` (`1 ≤ h`),
- if `|B| ≤ h`, `p_1 = ((h + 1 - |B|) / (h + 1)) * p_2` and `0 < p_1`;
- if `|B| ≤ h - 1`, `p_0 = ((h - |B|) / h) * p_1`, `0 < p_0`, and `p_1 ^ 2 < 2 * p_0 * p_2`. -/
private theorem claim10_p_ratio_12 {h m : Nat} (hh : 1 ≤ h) (c : Subcube ((2 * h) * m) Bool)
    (hBh : (setB c).card ≤ h) :
    0 < pCoeff c h ∧
    pCoeff c h = ((h + 1 - (setB c).card : Nat) : ℝ) / ((h + 1 : Nat) : ℝ) *
      pCoeff c (h + 1) := by
  have hsumAB := setA_card_add_setB_card c
  have hs1_le : h - (setB c).card ≤ (setA c).card := by omega
  have hs2_le : h + 1 - (setB c).card ≤ (setA c).card := by omega
  have hnh : (0 : ℝ) < ((2 * h).choose h : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnh1 : (0 : ℝ) < ((2 * h).choose (h + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hAch : (0 : ℝ) < ((setA c).card.choose (h - (setB c).card) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hs1_le)
  have hp1_pos : 0 < pCoeff c h := by
    dsimp only [pCoeff]
    simp only [hBh, ↓reduceIte]
    exact div_pos hAch hnh
  refine ⟨hp1_pos, ?_⟩
  dsimp only [pCoeff]
  simp only [hBh, show (setB c).card ≤ h + 1 by omega, ↓reduceIte]
  have hAstep := succ_mul_choose_eq_self (setA c).card (h - (setB c).card)
  have hNstep := succ_mul_choose_eq_self (2 * h) h
  have hs_eq : h - (setB c).card + 1 = h + 1 - (setB c).card := by omega
  have hAs_eq : (setA c).card - (h - (setB c).card) = h := by omega
  have hNs_eq : 2 * h - h = h := by omega
  rw [hs_eq, hAs_eq] at hAstep
  rw [hNs_eq] at hNstep
  have hAr : ((h + 1 - (setB c).card : Nat) : ℝ) *
      ((setA c).card.choose (h + 1 - (setB c).card) : ℝ) =
      (h : ℝ) * ((setA c).card.choose (h - (setB c).card) : ℝ) := by exact_mod_cast hAstep
  have hNr : ((h + 1 : Nat) : ℝ) * ((2 * h).choose (h + 1) : ℝ) =
      (h : ℝ) * ((2 * h).choose h : ℝ) := by exact_mod_cast hNstep
  have hrpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have h1pos : (0 : ℝ) < ((h + 1 : Nat) : ℝ) := by positivity
  rw [div_mul_div_comm,
    div_eq_div_iff (ne_of_gt hnh) (mul_ne_zero (ne_of_gt h1pos) (ne_of_gt hnh1))]
  nlinarith [hAr, hNr]

/-- **`Claim 10(i)` (Exact `p_ζ` Ratios):**
For `n = 2 * h` with `2 ≤ n` (`1 ≤ h`),
- if `|B| ≤ h`, `p_1 = ((h + 1 - |B|) / (h + 1)) * p_2` and `0 < p_1`;
- if `|B| ≤ h - 1`, `p_0 = ((h - |B|) / h) * p_1`, `0 < p_0`, and `p_1 ^ 2 < 2 * p_0 * p_2`. -/
theorem claim10_p_ratios {h m : Nat} (hh : 1 ≤ h) (c : Subcube ((2 * h) * m) Bool) :
    ((setB c).card ≤ h →
      0 < pCoeff c h ∧
      pCoeff c h = ((h + 1 - (setB c).card : Nat) : ℝ) / ((h + 1 : Nat) : ℝ) *
        pCoeff c (h + 1)) ∧
    ((setB c).card ≤ h - 1 →
      0 < pCoeff c (h - 1) ∧
      pCoeff c (h - 1) = ((h - (setB c).card : Nat) : ℝ) / (h : ℝ) * pCoeff c h ∧
      pCoeff c h ^ 2 < 2 * pCoeff c (h - 1) * pCoeff c (h + 1)) := by
  have hsumAB := setA_card_add_setB_card c
  refine ⟨claim10_p_ratio_12 hh c, fun hBm => ?_⟩
  have hBh : (setB c).card ≤ h := by omega
  have hs0_le : h - 1 - (setB c).card ≤ (setA c).card := by omega
  have hnh0 : (0 : ℝ) < ((2 * h).choose (h - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnh : (0 : ℝ) < ((2 * h).choose h : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hAch0 : (0 : ℝ) < ((setA c).card.choose (h - 1 - (setB c).card) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hs0_le)
  have hp0_pos : 0 < pCoeff c (h - 1) := by
    dsimp only [pCoeff]
    simp only [hBm, ↓reduceIte]
    exact div_pos hAch0 hnh0
  have hp0_eq : pCoeff c (h - 1) =
      ((h - (setB c).card : Nat) : ℝ) / (h : ℝ) * pCoeff c h := by
    dsimp only [pCoeff]
    simp only [hBm, hBh, ↓reduceIte]
    have hAstep := succ_mul_choose_eq_self (setA c).card (h - 1 - (setB c).card)
    have hNstep := succ_mul_choose_eq_self (2 * h) (h - 1)
    have hs_eq : h - 1 - (setB c).card + 1 = h - (setB c).card := by omega
    have hAs_eq : (setA c).card - (h - 1 - (setB c).card) = h + 1 := by omega
    have hNs1 : h - 1 + 1 = h := by omega
    have hNs2 : 2 * h - (h - 1) = h + 1 := by omega
    rw [hs_eq, hAs_eq] at hAstep
    rw [hNs1, hNs2] at hNstep
    have hAr : ((h - (setB c).card : Nat) : ℝ) *
        ((setA c).card.choose (h - (setB c).card) : ℝ) =
        ((h + 1 : Nat) : ℝ) * ((setA c).card.choose (h - 1 - (setB c).card) : ℝ) := by
      exact_mod_cast hAstep
    have hNr : (h : ℝ) * ((2 * h).choose h : ℝ) =
        ((h + 1 : Nat) : ℝ) * ((2 * h).choose (h - 1) : ℝ) := by exact_mod_cast hNstep
    have hrpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    rw [div_mul_div_comm,
      div_eq_div_iff (ne_of_gt hnh0) (mul_ne_zero (ne_of_gt hrpos) (ne_of_gt hnh))]
    nlinarith [hAr, hNr]
  refine ⟨hp0_pos, hp0_eq, ?_⟩
  obtain ⟨hp1_pos, hp1_eq⟩ := claim10_p_ratio_12 hh c hBh
  have hBpos : (0 : ℝ) < ((h + 1 - (setB c).card : Nat) : ℝ) := by
    exact_mod_cast (by omega : 0 < h + 1 - (setB c).card)
  have hrpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have h1pos : (0 : ℝ) < ((h + 1 : Nat) : ℝ) := by positivity
  have hp2_eq : pCoeff c (h + 1) =
      ((h + 1 : Nat) : ℝ) / ((h + 1 - (setB c).card : Nat) : ℝ) * pCoeff c h := by
    rw [hp1_eq]
    field_simp
  rw [hp0_eq, hp2_eq]
  have hnat_gt : (h : ℝ) * ((h + 1 - (setB c).card : Nat) : ℝ) <
      2 * ((h - (setB c).card : Nat) : ℝ) * ((h + 1 : Nat) : ℝ) := by
    have hsub_le : h + 1 - (setB c).card ≤ 2 * (h - (setB c).card) := by omega
    have hm1 : h * (h + 1 - (setB c).card) ≤ h * (2 * (h - (setB c).card)) :=
      Nat.mul_le_mul_left h hsub_le
    rw [Nat.mul_comm h (2 * (h - (setB c).card))] at hm1
    have hm2 : (2 * (h - (setB c).card)) * h < (2 * (h - (setB c).card)) * (h + 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hnat : h * (h + 1 - (setB c).card) < 2 * (h - (setB c).card) * (h + 1) :=
      Nat.lt_of_le_of_lt hm1 hm2
    exact_mod_cast hnat
  have hden_pos : 0 < (h : ℝ) * ((h + 1 - (setB c).card : Nat) : ℝ) := mul_pos hrpos hBpos
  have hp1sq : 0 < pCoeff c h ^ 2 := sq_pos_of_pos hp1_pos
  have hprod_eq : 2 * (((h - (setB c).card : Nat) : ℝ) / (h : ℝ) * pCoeff c h) *
      (((h + 1 : Nat) : ℝ) / ((h + 1 - (setB c).card : Nat) : ℝ) * pCoeff c h) =
      (2 * ((h - (setB c).card : Nat) : ℝ) * ((h + 1 : Nat) : ℝ)) /
        ((h : ℝ) * ((h + 1 - (setB c).card : Nat) : ℝ)) * pCoeff c h ^ 2 := by ring
  rw [hprod_eq]
  have hfrac : (1 : ℝ) < (2 * ((h - (setB c).card : Nat) : ℝ) * ((h + 1 : Nat) : ℝ)) /
      ((h : ℝ) * ((h + 1 - (setB c).card : Nat) : ℝ)) := by
    rwa [one_lt_div hden_pos]
  nlinarith

/-- Root-free pure-`ℚ` **`Claim 10(ii)`**:
Under `n = 2 * h ≥ 1024`, `Nat.clog 2 n ≤ m`, `|B| ≤ h`, and `4 * |(univ \ goodA)| < n` (where
`goodA` consists of blocks with `2 ^ (4 * w_i) ≤ n`), `q_1 ^ 2 ≤ n * q_2 ^ 2` holds without
`Real.sqrt` via `3^5 = 243 < 256 = 2^8` and `(n * c_i^2)^5 ≥ n ≥ 1024 = 4^5`. -/
theorem claim10_q1_sq_le_n_q2_sq {h m : Nat} (hh : 512 ≤ h) (hm : 0 < m) (hdiv : 2 ∣ m)
    (hlogm : Nat.clog 2 (2 * h) ≤ m) (c : Subcube ((2 * h) * m) Bool)
    (hBh : (setB c).card ≤ h)
    (hbad : 4 * (Finset.univ.filter fun i : Fin (2 * h) =>
        ¬ (2 ^ (4 * (blockSubcube c i).fixed.length) ≤ 2 * h)).card < 2 * h) :
    qCoeff hm hdiv c (h - (setB c).card) ^ 2 ≤
      ((2 * h : Nat) : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card) ^ 2 := by
  classical
  let n := 2 * h
  let s1 := h - (setB c).card
  let goodA : Finset (Fin n) := Finset.univ.filter fun i =>
    2 ^ (4 * (blockSubcube c i).fixed.length) ≤ n
  let badA : Finset (Fin n) := Finset.univ.filter fun i =>
    ¬ (2 ^ (4 * (blockSubcube c i).fixed.length) ≤ n)
  have hgood_card : 3 * h / 2 < goodA.card := by
    have hdisj : Disjoint goodA badA := Finset.disjoint_left.mpr fun i hg hb =>
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hg).2
    have hunion : goodA ∪ badA = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, goodA, badA]
      tauto
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at htot
    have hbad' : 4 * badA.card < 2 * h := hbad
    omega
  have hci_nn : ∀ i : Fin n, 0 ≤ ciProb hm hdiv c i := fun i => subcubeProb_nonneg _ _
  have hci_good : ∀ i ∈ setA c ∩ goodA,
      ((4 : ℝ) ≤ (n : ℝ) * ciProb hm hdiv c i ^ 2) := fun i hi => by
    obtain ⟨hiA, hiGood⟩ := Finset.mem_inter.mp hi
    have hpos0 : subcubePosCount (blockSubcube c i) = 0 := (Finset.mem_filter.mp hiA).2
    have hG0 : subcubeProb (gapOrDist m hm hdiv false) (blockSubcube c i) = 1 :=
      (fact9_gapOr_conjunction hm hdiv (blockSubcube c i)).1.2.mpr hpos0
    have h2w : 2 ^ (4 * (blockSubcube c i).fixed.length) ≤ n := (Finset.mem_filter.mp hiGood).2
    have hn_clog : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have h2m : 2 ^ Nat.clog 2 n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hlogm
    have h4w_le_m : 4 * (blockSubcube c i).fixed.length ≤ m := by
      have hpow : 2 ^ (4 * (blockSubcube c i).fixed.length) ≤ 2 ^ m := le_trans h2w (le_trans hn_clog h2m)
      exact Nat.pow_le_pow_iff_right (by decide) |>.mp hpow
    have hw_m4 : (blockSubcube c i).fixed.length ≤ m / 4 := by omega
    have hfact9 := (fact9_gapOr_conjunction hm hdiv (blockSubcube c i)).2 hG0 hw_m4
    have hpow3 : (1 : ℝ) ≤ (3 : ℝ) ^ (blockSubcube c i).fixed.length * ciProb hm hdiv c i := by
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ (blockSubcube c i).fixed.length := by positivity
      rw [inv_pow] at hfact9
      have hm := mul_le_mul_of_nonneg_left hfact9 (le_of_lt h3pos)
      simpa [ciProb, mul_inv_cancel₀ (ne_of_gt h3pos)] using hm
    have h35_pow : (3 : Nat) ^ (5 * (blockSubcube c i).fixed.length) ≤ n ^ 2 := by
      have h243 : (3 : Nat) ^ 5 ≤ 2 ^ 8 := by norm_num
      calc (3 : Nat) ^ (5 * (blockSubcube c i).fixed.length)
          = ((3 : Nat) ^ 5) ^ (blockSubcube c i).fixed.length := by rw [pow_mul]
        _ ≤ ((2 : Nat) ^ 8) ^ (blockSubcube c i).fixed.length := Nat.pow_le_pow_left h243 _
        _ = (2 ^ (4 * (blockSubcube c i).fixed.length)) ^ 2 := by
            rw [← pow_mul, ← pow_mul]; ring_nf
        _ ≤ n ^ 2 := Nat.pow_le_pow_left h2w 2
    have hpow5_lhs : (1 : ℝ) ≤ ((3 : ℝ) ^ (5 * (blockSubcube c i).fixed.length)) *
        ciProb hm hdiv c i ^ 5 := by
      have h5 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1) hpow3 5
      rw [one_pow, mul_pow, ← pow_mul, mul_comm (blockSubcube c i).fixed.length 5] at h5
      exact h5
    have hpow5_rhs : ((3 : ℝ) ^ (5 * (blockSubcube c i).fixed.length)) * ciProb hm hdiv c i ^ 5 ≤
        (n : ℝ) ^ 2 * ciProb hm hdiv c i ^ 5 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h35_pow) (pow_nonneg (hci_nn i) 5)
    have hsq10 : (1 : ℝ) ≤ ((n : ℝ) ^ 2 * ciProb hm hdiv c i ^ 5) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_trans hpow5_lhs hpow5_rhs) 2
      simpa using this
    have hn_ge_45 : (4 : ℝ) ^ 5 ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ^ 5 ≤ n)
    have hnc5 : (4 : ℝ) ^ 5 ≤ ((n : ℝ) * ciProb hm hdiv c i ^ 2) ^ 5 := by
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq10 hn_pos
      have hid : (n : ℝ) * ((n : ℝ) ^ 2 * ciProb hm hdiv c i ^ 5) ^ 2 =
          ((n : ℝ) * ciProb hm hdiv c i ^ 2) ^ 5 := by ring
      rw [mul_one, hid] at hmul
      exact le_trans hn_ge_45 hmul
    by_contra hlt4
    have hlt' : (n : ℝ) * ciProb hm hdiv c i ^ 2 < 4 := lt_of_not_ge hlt4
    have hpowlt : ((n : ℝ) * ciProb hm hdiv c i ^ 2) ^ 5 < (4 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hlt' (mul_nonneg (by positivity) (sq_nonneg _)) (by decide)
    linarith
  have hsum_U_sq : ∀ S ∈ (setA c).powersetCard s1,
      ((n : ℝ) * ((∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2)) ≥
        (h : ℝ) ^ 2 := fun S hS => by
    obtain ⟨hSA, hSc⟩ := Finset.mem_powersetCard.mp hS
    have hUcard : (setA c \ S).card = h := by
      have hsumAB := setA_card_add_setB_card c
      rw [Finset.card_sdiff_of_subset hSA, hSc]
      omega
    have hgoodU : h ≤ 2 * ((setA c \ S) ∩ goodA).card := by
      have hdisj : Disjoint ((setA c \ S) ∩ goodA) ((setA c \ S) \ goodA) :=
        Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : ((setA c \ S) ∩ goodA) ∪ ((setA c \ S) \ goodA) = setA c \ S := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hUcard] at htot
      have hbad_sub : (setA c \ S) \ goodA ⊆ badA := fun i hi => by
        simp only [Finset.mem_sdiff, goodA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩
      have hbad_le : 4 * ((setA c \ S) \ goodA).card < 2 * h :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Finset.card_le_card hbad_sub)) hbad
      omega
    let G := (setA c \ S) ∩ goodA
    have hGsub : G ⊆ setA c \ S := Finset.inter_subset_left
    have hGsum_ge : ∑ i ∈ G, ciProb hm hdiv c i ≤ ∑ i ∈ setA c \ S, ciProb hm hdiv c i :=
      Finset.sum_le_sum_of_subset_of_nonneg hGsub fun i _ _ => hci_nn i
    have hpair_ge : ∀ i ∈ G, ∀ j ∈ G, 4 ≤ (n : ℝ) * (ciProb hm hdiv c i * ciProb hm hdiv c j) := by
      intro i hi j hj
      have hiA : i ∈ setA c ∩ goodA := Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1 |>.1, (Finset.mem_inter.mp hi).2⟩
      have hjA : j ∈ setA c ∩ goodA := Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).1 |>.1, (Finset.mem_inter.mp hj).2⟩
      have h4i := hci_good i hiA
      have h4j := hci_good j hjA
      have hsq16 : (4 : ℝ) ^ 2 ≤ ((n : ℝ) * (ciProb hm hdiv c i * ciProb hm hdiv c j)) ^ 2 := by
        have hid : ((n : ℝ) * (ciProb hm hdiv c i * ciProb hm hdiv c j)) ^ 2 =
            ((n : ℝ) * ciProb hm hdiv c i ^ 2) * ((n : ℝ) * ciProb hm hdiv c j ^ 2) := by ring
        rw [hid]
        nlinarith
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n) (mul_nonneg (hci_nn i) (hci_nn j))]
    have hdbl : 4 * (G.card : ℝ) ^ 2 ≤ (n : ℝ) * (∑ i ∈ G, ciProb hm hdiv c i) ^ 2 := by
      have hid : (n : ℝ) * (∑ i ∈ G, ciProb hm hdiv c i) ^ 2 =
          ∑ i ∈ G, ∑ j ∈ G, (n : ℝ) * (ciProb hm hdiv c i * ciProb hm hdiv c j) := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc (n : ℝ) * (ciProb hm hdiv c i * ∑ j ∈ G, ciProb hm hdiv c j)
            = ((n : ℝ) * ciProb hm hdiv c i) * ∑ j ∈ G, ciProb hm hdiv c j := by ring
          _ = ∑ j ∈ G, ((n : ℝ) * ciProb hm hdiv c i) * ciProb hm hdiv c j := Finset.mul_sum ..
          _ = ∑ j ∈ G, (n : ℝ) * (ciProb hm hdiv c i * ciProb hm hdiv c j) :=
              Finset.sum_congr rfl fun j _ => by ring
      rw [hid]
      have hlb : ∑ _i ∈ G, ∑ _j ∈ G, (4 : ℝ) ≤
          ∑ i ∈ G, ∑ j ∈ G, (n : ℝ) * (ciProb hm hdiv c i * ciProb hm hdiv c j) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair_ge i hi j hj
      have hconst_sum : ∑ _i ∈ G, ∑ _j ∈ G, (4 : ℝ) = 4 * (G.card : ℝ) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    have hG_ge : (h : ℝ) ≤ 2 * (G.card : ℝ) := by exact_mod_cast hgoodU
    have h4G : (h : ℝ) ^ 2 ≤ 4 * (G.card : ℝ) ^ 2 := by nlinarith
    have hsq_mono : (∑ i ∈ G, ciProb hm hdiv c i) ^ 2 ≤ (∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hci_nn i) hGsum_ge 2
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from by positivity]
  have hstep := powersetCard_step_sum (setA c) s1 (ciProb hm hdiv c)
  have hs1_succ : s1 + 1 = h + 1 - (setB c).card := by omega
  have hAcard_ge : s1 + 1 ≤ (setA c).card := by
    have := setA_card_add_setB_card c; omega
  have hAcard_ge' : h + 1 - (setB c).card ≤ (setA c).card := by omega
  have hAm_eq : (setA c).card - s1 = h := by
    have := setA_card_add_setB_card c; omega
  have hcho_step := succ_mul_choose_eq_self (setA c).card s1
  rw [hs1_succ, hAm_eq] at hcho_step
  have hcho_s1_pos : (0 : ℝ) < ((setA c).card.choose s1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcho_s2_pos : (0 : ℝ) < ((setA c).card.choose (h + 1 - (setB c).card) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hAcard_ge')
  let N1 := ((setA c).card.choose s1 : ℝ)
  let N2 := ((setA c).card.choose (h + 1 - (setB c).card) : ℝ)
  have hcho_r : ((h + 1 - (setB c).card : Nat) : ℝ) * N2 = (h : ℝ) * N1 := by
    dsimp only [N1, N2]; exact_mod_cast hcho_step
  have hq2_eq : (h : ℝ) * N1 * qCoeff hm hdiv c (h + 1 - (setB c).card) =
      ∑ S ∈ (setA c).powersetCard s1,
        (∏ k ∈ S, ciProb hm hdiv c k) * (∑ i ∈ setA c \ S, ciProb hm hdiv c i) := by
    dsimp only [qCoeff]
    rw [← hs1_succ]
    have hden_eq : (h : ℝ) * N1 = ((s1 + 1 : Nat) : ℝ) * N2 := by
      simpa [hs1_succ] using hcho_r.symm
    have hN2 : N2 = ((setA c).card.choose (s1 + 1) : ℝ) := by
      dsimp only [N2]; rw [← hs1_succ]
    rw [hden_eq, mul_assoc, hN2, mul_div_cancel₀ _ (by rw [← hN2]; exact ne_of_gt hcho_s2_pos),
      hstep]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hterm_le : ∀ S ∈ (setA c).powersetCard s1,
      (h : ℝ) * (∏ k ∈ S, ciProb hm hdiv c k) ≤
        Real.sqrt (n : ℝ) *
          ((∏ k ∈ S, ciProb hm hdiv c k) * (∑ i ∈ setA c \ S, ciProb hm hdiv c i)) := by
    intro S hS
    have hU := hsum_U_sq S hS
    have hsum_nn : 0 ≤ ∑ i ∈ setA c \ S, ciProb hm hdiv c i :=
      Finset.sum_nonneg fun i _ => hci_nn i
    have hsqrt_le : (h : ℝ) ≤ Real.sqrt (n : ℝ) * ∑ i ∈ setA c \ S, ciProb hm hdiv c i := by
      have hid : (Real.sqrt (n : ℝ) * ∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 =
          (n : ℝ) * (∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 := by
        calc (Real.sqrt (n : ℝ) * ∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2
            = Real.sqrt (n : ℝ) ^ 2 * (∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 := by ring
          _ = (n : ℝ) * (∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 := by rw [hsq_n]
      have hsq_le : (h : ℝ) ^ 2 ≤
          (Real.sqrt (n : ℝ) * ∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 := by linarith
      nlinarith [show (0 : ℝ) ≤ (h : ℝ) from by positivity, mul_nonneg (le_of_lt hsqrt_pos) hsum_nn]
    have hprod_nn : 0 ≤ ∏ k ∈ S, ciProb hm hdiv c k :=
      Finset.prod_nonneg fun k _ => hci_nn k
    nlinarith
  have hsum_ineq : (h : ℝ) * (∑ S ∈ (setA c).powersetCard s1, ∏ k ∈ S, ciProb hm hdiv c k) ≤
      Real.sqrt (n : ℝ) *
        ∑ S ∈ (setA c).powersetCard s1,
          (∏ k ∈ S, ciProb hm hdiv c k) * (∑ i ∈ setA c \ S, ciProb hm hdiv c i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    simpa [mul_assoc] using hterm_le S hS
  have hq1_sum : (∑ S ∈ (setA c).powersetCard s1, ∏ k ∈ S, ciProb hm hdiv c k) =
      N1 * qCoeff hm hdiv c s1 := by
    dsimp only [qCoeff, N1]
    rw [mul_div_cancel₀ _ (ne_of_gt hcho_s1_pos)]
  rw [hq1_sum, ← hq2_eq] at hsum_ineq
  have hrpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hq1_le_sqrt : qCoeff hm hdiv c s1 ≤
      Real.sqrt (n : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card) := by
    have hmul : ((h : ℝ) * N1) * qCoeff hm hdiv c s1 ≤
        ((h : ℝ) * N1) * (Real.sqrt (n : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card)) := by
      linarith
    exact le_of_mul_le_mul_left hmul (mul_pos hrpos hcho_s1_pos)
  have hq1_nn : 0 ≤ qCoeff hm hdiv c s1 := by
    dsimp only [qCoeff]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun k _ => hci_nn k)
      (le_of_lt hcho_s1_pos)
  have hsq_fin := pow_le_pow_left₀ hq1_nn hq1_le_sqrt 2
  have hidR : (Real.sqrt (n : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card)) ^ 2 =
      (n : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card) ^ 2 := by
    calc (Real.sqrt (n : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card)) ^ 2
        = Real.sqrt (n : ℝ) ^ 2 * qCoeff hm hdiv c (h + 1 - (setB c).card) ^ 2 := by ring
      _ = (n : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card) ^ 2 := by rw [hsq_n]
  rw [hidR] at hsq_fin
  exact hsq_fin

private noncomputable def qStar2 {n m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m)
    (c : Subcube (n * m) Bool) (h : Nat) : ℝ :=
  (∑ S ∈ (setA c).powersetCard (h - 1 - (setB c).card),
    (∏ k ∈ S, ciProb hm hdiv c k) *
      ((∑ i ∈ setA c \ S, ciProb hm hdiv c i) / ((h + 1 : Nat) : ℝ)) ^ 2) /
    (((setA c).card.choose (h - 1 - (setB c).card) : Nat) : ℝ)

private theorem claim11_q1_sq_le_q0_qStar2 {h m : Nat} (hh : 1 ≤ h) (hm : 0 < m) (hdiv : 2 ∣ m)
    (c : Subcube ((2 * h) * m) Bool) (hBm : (setB c).card ≤ h - 1)
    (hq1_pos : 0 < qCoeff hm hdiv c (h - (setB c).card)) :
    0 < qCoeff hm hdiv c (h - 1 - (setB c).card) ∧
    qCoeff hm hdiv c (h - (setB c).card) ^ 2 ≤
      qCoeff hm hdiv c (h - 1 - (setB c).card) * qStar2 hm hdiv c h := by
  classical
  let s := h - 1 - (setB c).card
  let P := (setA c).powersetCard s
  have hsumAB := setA_card_add_setB_card c
  have hs_le : s ≤ (setA c).card := by omega
  have hs1_le : s + 1 ≤ (setA c).card := by omega
  have hs1_le' : h - (setB c).card ≤ (setA c).card := by omega
  have hN0_pos : (0 : ℝ) < ((setA c).card.choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hs_le)
  let N0 : ℝ := ((setA c).card.choose s : ℝ)
  let α : Finset (Fin (2 * h)) → ℝ := fun S => (∏ k ∈ S, ciProb hm hdiv c k) / N0
  let β : Finset (Fin (2 * h)) → ℝ := fun S =>
    (∑ i ∈ setA c \ S, ciProb hm hdiv c i) / ((h + 1 : Nat) : ℝ)
  have hci_nn : ∀ i : Fin (2 * h), 0 ≤ ciProb hm hdiv c i := fun i => subcubeProb_nonneg _ _
  have hnn : ∀ S ∈ P, 0 ≤ α S ∧ 0 ≤ β S := fun S _ =>
    ⟨div_nonneg (Finset.prod_nonneg fun k _ => hci_nn k) (le_of_lt hN0_pos),
     div_nonneg (Finset.sum_nonneg fun i _ => hci_nn i) (by positivity)⟩
  have hsum_α : ∑ S ∈ P, α S = qCoeff hm hdiv c s := by
    dsimp only [α, qCoeff, P]
    rw [← Finset.sum_div]
  have hsum_αβ : ∑ S ∈ P, α S * β S = qCoeff hm hdiv c (h - (setB c).card) := by
    have hs1_eq : s + 1 = h - (setB c).card := by omega
    have hcho_step := succ_mul_choose_eq_self (setA c).card s
    have hAm : (setA c).card - s = h + 1 := by omega
    rw [hAm] at hcho_step
    have hcho_r : ((s + 1 : Nat) : ℝ) * ((setA c).card.choose (s + 1) : ℝ) =
        ((h + 1 : Nat) : ℝ) * N0 := by
      dsimp only [N0]; exact_mod_cast hcho_step
    have hstep := powersetCard_step_sum (setA c) s (ciProb hm hdiv c)
    have hN1_pos : (0 : ℝ) < ((setA c).card.choose (s + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hs1_le)
    have hsum_eq : ∑ S ∈ P, α S * β S =
        (∑ S ∈ P, (∏ k ∈ S, ciProb hm hdiv c k) * (∑ i ∈ setA c \ S, ciProb hm hdiv c i)) /
          (((h + 1 : Nat) : ℝ) * N0) := by
      dsimp only [α, β]
      have hterm : ∀ S ∈ P, ((∏ k ∈ S, ciProb hm hdiv c k) / N0) *
          ((∑ i ∈ setA c \ S, ciProb hm hdiv c i) / ((h + 1 : Nat) : ℝ)) =
          ((∏ k ∈ S, ciProb hm hdiv c k) * (∑ i ∈ setA c \ S, ciProb hm hdiv c i)) /
            (((h + 1 : Nat) : ℝ) * N0) := fun S _ => by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    rw [hsum_eq, ← hstep, ← hcho_r, ← hs1_eq]
    dsimp only [qCoeff]
    have hs1pos : (0 : ℝ) < ((s + 1 : Nat) : ℝ) := by positivity
    rw [div_eq_div_iff (mul_ne_zero (ne_of_gt hs1pos) (ne_of_gt hN1_pos)) (ne_of_gt hN1_pos)]
    ring
  have hsum_αβ2 : ∑ S ∈ P, α S * β S ^ 2 = qStar2 hm hdiv c h := by
    dsimp only [α, β, qStar2, P, N0]
    have hterm : ∀ S ∈ (setA c).powersetCard s,
        ((∏ k ∈ S, ciProb hm hdiv c k) / ((setA c).card.choose s : ℝ)) *
          ((∑ i ∈ setA c \ S, ciProb hm hdiv c i) / ((h + 1 : Nat) : ℝ)) ^ 2 =
        ((∏ k ∈ S, ciProb hm hdiv c k) *
          ((∑ i ∈ setA c \ S, ciProb hm hdiv c i) / ((h + 1 : Nat) : ℝ)) ^ 2) /
          ((setA c).card.choose s : ℝ) := fun S _ => by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hpos_ex : ∃ S ∈ P, 0 < α S * β S := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ S ∈ P, α S * β S ≤ 0 := Finset.sum_nonpos fun S hS => hnone S hS
    rw [hsum_αβ] at hle0
    linarith
  obtain ⟨hq0_pos, hcs⟩ := claim11_cauchy_schwarz P α β hnn hpos_ex
  rw [hsum_α] at hq0_pos
  rw [hsum_α, hsum_αβ, hsum_αβ2] at hcs
  exact ⟨hq0_pos, hcs⟩

private theorem qStar2_le_ten_ninths_q2 {h m : Nat} (hh : 512 ≤ h) (hm : 0 < m) (hdiv : 2 ∣ m)
    (hlogm : Nat.clog 2 (2 * h) ≤ m) (c : Subcube ((2 * h) * m) Bool)
    (hBm : (setB c).card ≤ h - 1)
    (hbad : 4 * (Finset.univ.filter fun i : Fin (2 * h) =>
        ¬ (2 ^ (4 * (blockSubcube c i).fixed.length) ≤ 2 * h)).card < 2 * h) :
    9 * qStar2 hm hdiv c h ≤ 10 * qCoeff hm hdiv c (h + 1 - (setB c).card) := by
  classical
  let s := h - 1 - (setB c).card
  let P := (setA c).powersetCard s
  have hsumAB := setA_card_add_setB_card c
  have hs_le : s ≤ (setA c).card := by omega
  have hs2_le : s + 2 ≤ (setA c).card := by omega
  have hs2_eq : s + 2 = h + 1 - (setB c).card := by omega
  have hs1_eq : s + 1 = h - (setB c).card := by omega
  have hN0_pos : (0 : ℝ) < ((setA c).card.choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hs_le)
  have hN2_pos : (0 : ℝ) < ((setA c).card.choose (s + 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hs2_le)
  have hN1_pos : (0 : ℝ) < ((setA c).card.choose (s + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let N0 : ℝ := ((setA c).card.choose s : ℝ)
  let N1 : ℝ := ((setA c).card.choose (s + 1) : ℝ)
  let N2 : ℝ := ((setA c).card.choose (s + 2) : ℝ)
  have hcho1 := succ_mul_choose_eq_self (setA c).card s
  have hcho2 := succ_mul_choose_eq_self (setA c).card (s + 1)
  have hAm0 : (setA c).card - s = h + 1 := by omega
  have hAm1 : (setA c).card - (s + 1) = h := by omega
  rw [hAm0] at hcho1
  rw [hAm1] at hcho2
  have hcho1_r : ((s + 1 : Nat) : ℝ) * N1 = ((h + 1 : Nat) : ℝ) * N0 := by
    dsimp only [N0, N1]; exact_mod_cast hcho1
  have hcho2_r : ((s + 2 : Nat) : ℝ) * N2 = (h : ℝ) * N1 := by
    dsimp only [N1, N2]; exact_mod_cast hcho2
  have hcho12_r : (((s + 1) * (s + 2) : Nat) : ℝ) * N2 =
      ((h + 1 : Nat) : ℝ) * (h : ℝ) * N0 := by
    calc (((s + 1) * (s + 2) : Nat) : ℝ) * N2
        = ((s + 1 : Nat) : ℝ) * (((s + 2 : Nat) : ℝ) * N2) := by push_cast; ring
      _ = ((s + 1 : Nat) : ℝ) * ((h : ℝ) * N1) := by rw [hcho2_r]
      _ = (h : ℝ) * (((s + 1 : Nat) : ℝ) * N1) := by ring
      _ = (h : ℝ) * (((h + 1 : Nat) : ℝ) * N0) := by rw [hcho1_r]
      _ = ((h + 1 : Nat) : ℝ) * (h : ℝ) * N0 := by ring
  have hstep1 := powersetCard_step_sum (setA c) s (ciProb hm hdiv c)
  have hstep2 := powersetCard_step2_sum (setA c) s (ciProb hm hdiv c)
  have hci_nn : ∀ i : Fin (2 * h), 0 ≤ ciProb hm hdiv c i := fun i => subcubeProb_nonneg _ _
  have hci_le1 : ∀ i : Fin (2 * h), ciProb hm hdiv c i ≤ 1 := fun i => by
    dsimp only [ciProb, subcubeProb]
    have hconst := (gapOrDist m hm hdiv true).expect_const (1 : ℝ)
    refine le_trans (FinDist.expect_le_expect _ fun e _ => ?_) (le_of_eq hconst)
    by_cases hm_mem : (blockSubcube c i).mem e.2 = true <;> simp [hm_mem]
  have hdiag_le : ∑ S ∈ P, (∏ k ∈ S, ciProb hm hdiv c k) * ∑ i ∈ setA c \ S, ciProb hm hdiv c i ^ 2 ≤
      ∑ S ∈ P, (∏ k ∈ S, ciProb hm hdiv c k) * ∑ i ∈ setA c \ S, ciProb hm hdiv c i := by
    refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun k _ => hci_nn k)
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [hci_nn i, hci_le1 i]
  have hnum_split : ∑ S ∈ P, (∏ k ∈ S, ciProb hm hdiv c k) *
        (∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 =
      (((s + 1) * (s + 2) : Nat) : ℝ) *
        (∑ T ∈ (setA c).powersetCard (s + 2), ∏ k ∈ T, ciProb hm hdiv c k) +
      ∑ S ∈ P, (∏ k ∈ S, ciProb hm hdiv c k) * ∑ i ∈ setA c \ S, ciProb hm hdiv c i ^ 2 := by
    rw [hstep2]
    have hadd : ∀ S ∈ P, (∏ k ∈ S, ciProb hm hdiv c k) * (∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 =
        (∏ k ∈ S, ciProb hm hdiv c k) *
          ((∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 - ∑ i ∈ setA c \ S, ciProb hm hdiv c i ^ 2) +
        (∏ k ∈ S, ciProb hm hdiv c k) * ∑ i ∈ setA c \ S, ciProb hm hdiv c i ^ 2 := fun S _ => by ring
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib]
  have hT2 : (((s + 1) * (s + 2) : Nat) : ℝ) *
      (∑ T ∈ (setA c).powersetCard (s + 2), ∏ k ∈ T, ciProb hm hdiv c k) =
      ((h + 1 : Nat) : ℝ) * (h : ℝ) * N0 * qCoeff hm hdiv c (h + 1 - (setB c).card) := by
    dsimp only [qCoeff]
    rw [← hs2_eq]
    have heq2 : (∑ T ∈ (setA c).powersetCard (s + 2), ∏ k ∈ T, ciProb hm hdiv c k) =
        N2 * ((∑ T ∈ (setA c).powersetCard (s + 2), ∏ k ∈ T, ciProb hm hdiv c k) / N2) := by
      rw [mul_div_cancel₀ _ (ne_of_gt hN2_pos)]
    calc (((s + 1) * (s + 2) : Nat) : ℝ) *
          (∑ T ∈ (setA c).powersetCard (s + 2), ∏ k ∈ T, ciProb hm hdiv c k)
        = (((s + 1) * (s + 2) : Nat) : ℝ) *
            (N2 * ((∑ T ∈ (setA c).powersetCard (s + 2), ∏ k ∈ T, ciProb hm hdiv c k) / N2)) := by
            rw [← heq2]
      _ = ((((s + 1) * (s + 2) : Nat) : ℝ) * N2) *
            ((∑ T ∈ (setA c).powersetCard (s + 2), ∏ k ∈ T, ciProb hm hdiv c k) / N2) := by ring
      _ = ((h + 1 : Nat) : ℝ) * (h : ℝ) * N0 *
            ((∑ T ∈ (setA c).powersetCard (s + 2), ∏ k ∈ T, ciProb hm hdiv c k) / N2) := by
            rw [hcho12_r]
  have hT1 : ∑ S ∈ P, (∏ k ∈ S, ciProb hm hdiv c k) * ∑ i ∈ setA c \ S, ciProb hm hdiv c i =
      ((h + 1 : Nat) : ℝ) * N0 * qCoeff hm hdiv c (h - (setB c).card) := by
    rw [← hstep1, ← hs1_eq]
    dsimp only [qCoeff]
    have heq1 : (∑ T ∈ (setA c).powersetCard (s + 1), ∏ k ∈ T, ciProb hm hdiv c k) =
        N1 * ((∑ T ∈ (setA c).powersetCard (s + 1), ∏ k ∈ T, ciProb hm hdiv c k) / N1) := by
      rw [mul_div_cancel₀ _ (ne_of_gt hN1_pos)]
    calc ((s + 1 : Nat) : ℝ) *
          (∑ T ∈ (setA c).powersetCard (s + 1), ∏ k ∈ T, ciProb hm hdiv c k)
        = ((s + 1 : Nat) : ℝ) *
            (N1 * ((∑ T ∈ (setA c).powersetCard (s + 1), ∏ k ∈ T, ciProb hm hdiv c k) / N1)) := by
            rw [← heq1]
      _ = (((s + 1 : Nat) : ℝ) * N1) *
            ((∑ T ∈ (setA c).powersetCard (s + 1), ∏ k ∈ T, ciProb hm hdiv c k) / N1) := by ring
      _ = ((h + 1 : Nat) : ℝ) * N0 *
            ((∑ T ∈ (setA c).powersetCard (s + 1), ∏ k ∈ T, ciProb hm hdiv c k) / N1) := by
            rw [hcho1_r]
  have hqS_eq : ((h + 1 : Nat) : ℝ) ^ 2 * N0 * qStar2 hm hdiv c h =
      ∑ S ∈ P, (∏ k ∈ S, ciProb hm hdiv c k) * (∑ i ∈ setA c \ S, ciProb hm hdiv c i) ^ 2 := by
    dsimp only [qStar2, P, N0]
    have hmul : ((h + 1 : Nat) : ℝ) ^ 2 * ((setA c).card.choose s : ℝ) *
        ((∑ S ∈ (setA c).powersetCard s, (∏ k ∈ S, ciProb hm hdiv c k) *
          ((∑ i ∈ setA c \ S, ciProb hm hdiv c i) / ((h + 1 : Nat) : ℝ)) ^ 2) /
          ((setA c).card.choose s : ℝ)) =
        ((h + 1 : Nat) : ℝ) ^ 2 *
          (∑ S ∈ (setA c).powersetCard s, (∏ k ∈ S, ciProb hm hdiv c k) *
            ((∑ i ∈ setA c \ S, ciProb hm hdiv c i) / ((h + 1 : Nat) : ℝ)) ^ 2) := by
      rw [mul_assoc, mul_div_cancel₀ _ (ne_of_gt hN0_pos)]
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hne : ((h + 1 : Nat) : ℝ) ≠ 0 := by positivity
    field_simp
  have hcombined : ((h + 1 : Nat) : ℝ) ^ 2 * N0 * qStar2 hm hdiv c h ≤
      ((h + 1 : Nat) : ℝ) * (h : ℝ) * N0 * qCoeff hm hdiv c (h + 1 - (setB c).card) +
      ((h + 1 : Nat) : ℝ) * N0 * qCoeff hm hdiv c (h - (setB c).card) := by
    rw [hqS_eq, hnum_split, hT2]
    linarith [hdiag_le, hT1]
  have hq1_sq := claim10_q1_sq_le_n_q2_sq hh hm hdiv hlogm c (by omega) hbad
  have hq1_nn : 0 ≤ qCoeff hm hdiv c (h - (setB c).card) := by
    dsimp only [qCoeff]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun k _ => hci_nn k)
      (Nat.cast_nonneg _)
  have hq2_nn : 0 ≤ qCoeff hm hdiv c (h + 1 - (setB c).card) := by
    dsimp only [qCoeff]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun k _ => hci_nn k)
      (Nat.cast_nonneg _)
  have h81 : 81 * (2 * h) ≤ (h + 1) ^ 2 := by nlinarith
  have h81_r : (81 : ℝ) * ((2 * h : Nat) : ℝ) ≤ ((h + 1 : Nat) : ℝ) ^ 2 := by
    exact_mod_cast h81
  have hsq9 : (9 * qCoeff hm hdiv c (h - (setB c).card)) ^ 2 ≤
      (((h + 1 : Nat) : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card)) ^ 2 := by
    calc (9 * qCoeff hm hdiv c (h - (setB c).card)) ^ 2
        = 81 * qCoeff hm hdiv c (h - (setB c).card) ^ 2 := by ring
      _ ≤ 81 * (((2 * h : Nat) : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card) ^ 2) :=
          mul_le_mul_of_nonneg_left hq1_sq (by norm_num)
      _ = (81 * ((2 * h : Nat) : ℝ)) * qCoeff hm hdiv c (h + 1 - (setB c).card) ^ 2 := by ring
      _ ≤ ((h + 1 : Nat) : ℝ) ^ 2 * qCoeff hm hdiv c (h + 1 - (setB c).card) ^ 2 :=
          mul_le_mul_of_nonneg_right h81_r (sq_nonneg _)
      _ = (((h + 1 : Nat) : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card)) ^ 2 := by ring
  have hq1_le_9 : 9 * qCoeff hm hdiv c (h - (setB c).card) ≤
      ((h + 1 : Nat) : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card) := by
    by_contra hgt
    have hlt := lt_of_not_ge hgt
    have hlt2 := pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)
    linarith
  have h1 : 9 * (((h + 1 : Nat) : ℝ) ^ 2 * N0 * qStar2 hm hdiv c h) ≤
      9 * (((h + 1 : Nat) : ℝ) * (h : ℝ) * N0 * qCoeff hm hdiv c (h + 1 - (setB c).card)) +
      9 * (((h + 1 : Nat) : ℝ) * N0 * qCoeff hm hdiv c (h - (setB c).card)) := by
    have hm1 := mul_le_mul_of_nonneg_left hcombined (by norm_num : (0 : ℝ) ≤ 9)
    linarith
  have h2 : 9 * (((h + 1 : Nat) : ℝ) * N0 * qCoeff hm hdiv c (h - (setB c).card)) ≤
      ((h + 1 : Nat) : ℝ) ^ 2 * N0 * qCoeff hm hdiv c (h + 1 - (setB c).card) := by
    have hm2 := mul_le_mul_of_nonneg_left hq1_le_9 (by positivity : (0 : ℝ) ≤ ((h + 1 : Nat) : ℝ) * N0)
    calc 9 * (((h + 1 : Nat) : ℝ) * N0 * qCoeff hm hdiv c (h - (setB c).card))
        = (((h + 1 : Nat) : ℝ) * N0) * (9 * qCoeff hm hdiv c (h - (setB c).card)) := by ring
      _ ≤ (((h + 1 : Nat) : ℝ) * N0) *
            (((h + 1 : Nat) : ℝ) * qCoeff hm hdiv c (h + 1 - (setB c).card)) := hm2
      _ = ((h + 1 : Nat) : ℝ) ^ 2 * N0 * qCoeff hm hdiv c (h + 1 - (setB c).card) := by ring
  have h9q2 : 9 * (((h + 1 : Nat) : ℝ) * (h : ℝ) * N0 * qCoeff hm hdiv c (h + 1 - (setB c).card)) ≤
      9 * (((h + 1 : Nat) : ℝ) ^ 2 * N0 * qCoeff hm hdiv c (h + 1 - (setB c).card)) := by
    have hh_le : (h : ℝ) ≤ ((h + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : h ≤ h + 1)
    have hm3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh_le hq2_nn)
      (by positivity : (0 : ℝ) ≤ 9 * ((h + 1 : Nat) : ℝ) * N0)
    linarith
  have htot : ((h + 1 : Nat) : ℝ) ^ 2 * N0 * (9 * qStar2 hm hdiv c h) ≤
      ((h + 1 : Nat) : ℝ) ^ 2 * N0 * (10 * qCoeff hm hdiv c (h + 1 - (setB c).card)) := by
    linarith
  exact le_of_mul_le_mul_left htot (mul_pos (by positivity) hN0_pos)

/-! ## Section 5: `Theorem 4` (`WAPP_{1/36}(Maj ◦ GapOr^n) > (1/16) n log_2 n`) & `PostBPP` Contrast -/

/-- **`Theorem 4` (`WAPP_{1/36}(Maj_n ◦ GapOr_m^n) > (1/16) · n · log_2 n`, `[BGKW20-E4]`):**
For `Even n`, `Even m`, `1024 ≤ n`, and `Nat.clog 2 n ≤ m` (with `majFn n` tiebreaker `Maj = 1` at
`|y| = n/2`), any `WAPP_{1/36}` decision tree for `Maj_n ◦ GapOr_m^n` has depth `d` satisfying
`(n : ℝ) * Real.logb 2 (n : ℝ) < 16 * (d : ℝ)`. -/
theorem theorem4_wapp_maj_gapOr_gt_logb {n m d : Nat} (hn_even : Even n) (hm_even : Even m)
    (hn1024 : 1024 ≤ n) (hlogm : Nat.clog 2 n ≤ m)
    (hwapp : HasWAPPDepth ((PromiseBool.ofTotal (majFn n)).compose (gapOr m)) (1 / 36) d) :
    (n : ℝ) * Real.logb 2 (n : ℝ) < 16 * (d : ℝ) := by
  classical
  obtain ⟨h, rfl⟩ := hn_even
  have hh512 : 512 ≤ h := by omega
  have hh_pos : 0 < h := by omega
  have hn_eq : h + h = 2 * h := by omega
  rw [hn_eq] at hn1024 hlogm hwapp ⊢
  have hn_pos : 0 < 2 * h := by omega
  have hdiv : 2 ∣ m := hm_even.two_dvd
  have hm_pos : 0 < m := by
    have hc : 1 ≤ Nat.clog 2 (2 * h) := Nat.clog_pos (by decide) (by omega)
    omega
  by_contra hle
  have h16d : 16 * (d : ℝ) ≤ ((2 * h : Nat) : ℝ) * Real.logb 2 ((2 * h : Nat) : ℝ) :=
    le_of_not_gt hle
  let D0 := majGapOrDist (2 * h) m hn_pos hm_pos hdiv (h - 1) (by omega)
  let D1 := majGapOrDist (2 * h) m hn_pos hm_pos hdiv h (by omega)
  let D2 := majGapOrDist (2 * h) m hn_pos hm_pos hdiv (h + 1) (by omega)
  have hsupp0 : FinDistSupportedOnVal D0 ((PromiseBool.ofTotal (majFn (2 * h))).compose (gapOr m))
      false :=
    majGapOrDist_supported hn_pos hm_pos hdiv (h - 1) (by omega) false fun y hy =>
      (majFn_even_iff ⟨h, hn_eq.symm⟩ y).2.mpr (by rw [hy, show (2 * h) / 2 = h by omega]; omega)
  have hsupp1 : FinDistSupportedOnVal D1 ((PromiseBool.ofTotal (majFn (2 * h))).compose (gapOr m))
      true :=
    majGapOrDist_supported hn_pos hm_pos hdiv h (by omega) true fun y hy =>
      (majFn_even_iff ⟨h, hn_eq.symm⟩ y).1.mpr (by rw [hy, show (2 * h) / 2 = h by omega])
  have hsupp2_val : FinDistSupportedOnVal D2
      ((PromiseBool.ofTotal (majFn (2 * h))).compose (gapOr m)) true :=
    majGapOrDist_supported hn_pos hm_pos hdiv (h + 1) (by omega) true fun y hy =>
      (majFn_even_iff ⟨h, hn_eq.symm⟩ y).1.mpr (by rw [hy, show (2 * h) / 2 = h by omega]; omega)
  have hsupp2 : FinDistSupportedOnDom D2 ((PromiseBool.ofTotal (majFn (2 * h))).compose (gapOr m)) :=
    fun e he => by
      rcases hsupp2_val e he with h0 | ⟨hd, _⟩
      · exact Or.inl h0
      · exact Or.inr hd
  obtain ⟨c, hwid, hpos1, hle0, hle2⟩ :=
    fact7_wapp_conjunction_extraction_third hsupp0 hsupp1 hsupp2 hwapp
  let badA : Finset (Fin (2 * h)) := Finset.univ.filter fun i =>
    ¬ (2 ^ (4 * (blockSubcube c i).fixed.length) ≤ 2 * h)
  have hlog2n_pos : 0 < Real.logb 2 ((2 * h : Nat) : ℝ) := by
    have hgt1 : (1 : ℝ) < ((2 * h : Nat) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * h)
    exact Real.logb_pos (by norm_num) hgt1
  have hbad : 4 * badA.card < 2 * h := by
    by_cases hbe : badA.card = 0
    · rw [hbe]; omega
    · have hbnz : 0 < badA.card := Nat.pos_of_ne_zero hbe
      have hterm : ∀ i ∈ badA,
          Real.logb 2 ((2 * h : Nat) : ℝ) < 4 * ((blockSubcube c i).fixed.length : ℝ) := by
        intro i hi
        have hlt : 2 * h < 2 ^ (4 * (blockSubcube c i).fixed.length) :=
          Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
        have hlt_r : ((2 * h : Nat) : ℝ) < (2 : ℝ) ^ (4 * (blockSubcube c i).fixed.length) := by
          exact_mod_cast hlt
        have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
          (by positivity : (0 : ℝ) < ((2 * h : Nat) : ℝ)) hlt_r
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
        have hid_r : ((4 * (blockSubcube c i).fixed.length : Nat) : ℝ) =
            4 * ((blockSubcube c i).fixed.length : ℝ) := by push_cast; ring
        rwa [hid_r] at hlog
      have hsum_strict : (badA.card : ℝ) * Real.logb 2 ((2 * h : Nat) : ℝ) <
          4 * ∑ i ∈ badA, ((blockSubcube c i).fixed.length : ℝ) := by
        have hne : badA.Nonempty := Finset.card_pos.mp hbnz
        have hlt := Finset.sum_lt_sum_of_nonempty hne hterm
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        rwa [Finset.mul_sum]
      have hsum_le_d : ∑ i ∈ badA, ((blockSubcube c i).fixed.length : ℝ) ≤ (d : ℝ) := by
        have hsub : ∑ i ∈ badA, (blockSubcube c i).fixed.length ≤
            ∑ i : Fin (2 * h), (blockSubcube c i).fixed.length :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        exact_mod_cast le_trans hsub (le_trans (blockSubcube_sum_width_le c) hwid)
      have hmul_bnd : (badA.card : ℝ) * Real.logb 2 ((2 * h : Nat) : ℝ) <
          ((2 * h : Nat) : ℝ) / 4 * Real.logb 2 ((2 * h : Nat) : ℝ) := by
        linarith
      have hcard_lt : (badA.card : ℝ) < ((2 * h : Nat) : ℝ) / 4 := by
        by_contra hge
        have hge' : ((2 * h : Nat) : ℝ) / 4 ≤ (badA.card : ℝ) := le_of_not_gt hge
        have := mul_le_mul_of_nonneg_right hge' (le_of_lt hlog2n_pos)
        linarith
      have h4_lt : ((4 * badA.card : Nat) : ℝ) < ((2 * h : Nat) : ℝ) := by
        push_cast at hcard_lt ⊢; linarith
      exact_mod_cast h4_lt
  rw [majGapOrDist_subcubeProb_eq hn_pos hm_pos hdiv h (by omega) c] at hpos1
  rw [majGapOrDist_subcubeProb_eq hn_pos hm_pos hdiv (h - 1) (by omega) c,
    majGapOrDist_subcubeProb_eq hn_pos hm_pos hdiv h (by omega) c] at hle0
  rw [majGapOrDist_subcubeProb_eq hn_pos hm_pos hdiv (h + 1) (by omega) c,
    majGapOrDist_subcubeProb_eq hn_pos hm_pos hdiv h (by omega) c] at hle2
  let cB := ∏ i ∈ setB c, ciProb hm_pos hdiv c i
  have hci_nn : ∀ i : Fin (2 * h), 0 ≤ ciProb hm_pos hdiv c i := fun i => subcubeProb_nonneg _ _
  have hcB_nn : 0 ≤ cB := Finset.prod_nonneg fun i _ => hci_nn i
  have hp1_nn : 0 ≤ pCoeff c h := by
    dsimp only [pCoeff]
    split_ifs <;> positivity
  have hq1_nn : 0 ≤ qCoeff hm_pos hdiv c (h - (setB c).card) := by
    dsimp only [qCoeff]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun k _ => hci_nn k)
      (Nat.cast_nonneg _)
  have hcB_pos : 0 < cB := by
    by_contra hle0
    have h0 : cB = 0 := le_antisymm (le_of_not_gt hle0) hcB_nn
    change pCoeff c h * cB * qCoeff hm_pos hdiv c (h - (setB c).card) > 0 at hpos1
    rw [h0, mul_zero, zero_mul] at hpos1
    exact lt_irrefl 0 hpos1
  have hp1_pos : 0 < pCoeff c h := by
    by_contra hle0
    have h0 : pCoeff c h = 0 := le_antisymm (le_of_not_gt hle0) hp1_nn
    rw [h0, zero_mul, zero_mul] at hpos1
    exact lt_irrefl 0 hpos1
  have hq1_pos : 0 < qCoeff hm_pos hdiv c (h - (setB c).card) := by
    by_contra hle0
    have h0 : qCoeff hm_pos hdiv c (h - (setB c).card) = 0 := le_antisymm (le_of_not_gt hle0) hq1_nn
    rw [h0, mul_zero] at hpos1
    exact lt_irrefl 0 hpos1
  have hBh : (setB c).card ≤ h := by
    by_contra hgt
    have hneg : ¬ (setB c).card ≤ h := hgt
    have hp0 : pCoeff c h = 0 := by dsimp only [pCoeff]; simp [hneg]
    linarith
  have hle0_c : 3 * (pCoeff c (h - 1) * qCoeff hm_pos hdiv c (h - 1 - (setB c).card)) ≤
      pCoeff c h * qCoeff hm_pos hdiv c (h - (setB c).card) := by
    have hc1 : cB * (3 * (pCoeff c (h - 1) * qCoeff hm_pos hdiv c (h - 1 - (setB c).card))) ≤
        cB * (pCoeff c h * qCoeff hm_pos hdiv c (h - (setB c).card)) := by
      change pCoeff c (h - 1) * cB * qCoeff hm_pos hdiv c (h - 1 - (setB c).card) ≤
        1 / 3 * (pCoeff c h * cB * qCoeff hm_pos hdiv c (h - (setB c).card)) at hle0
      linarith
    exact le_of_mul_le_mul_left hc1 hcB_pos
  have hle2_c : 3 * (pCoeff c (h + 1) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card)) ≤
      4 * (pCoeff c h * qCoeff hm_pos hdiv c (h - (setB c).card)) := by
    have hc2 : cB * (3 * (pCoeff c (h + 1) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card))) ≤
        cB * (4 * (pCoeff c h * qCoeff hm_pos hdiv c (h - (setB c).card))) := by
      change pCoeff c (h + 1) * cB * qCoeff hm_pos hdiv c (h + 1 - (setB c).card) ≤
        4 / 3 * (pCoeff c h * cB * qCoeff hm_pos hdiv c (h - (setB c).card)) at hle2
      linarith
    exact le_of_mul_le_mul_left hc2 hcB_pos
  by_cases hBh_eq : (setB c).card = h
  · have hq1_one : qCoeff hm_pos hdiv c (h - (setB c).card) = 1 := by
      rw [hBh_eq, Nat.sub_self]
      simp [qCoeff]
    obtain ⟨_, hp1_eq⟩ := (claim10_p_ratios (by omega : 1 ≤ h) c).1 hBh
    rw [hBh_eq, show h + 1 - h = 1 by omega, Nat.cast_one] at hp1_eq
    have hp2_eq : pCoeff c (h + 1) = ((h + 1 : Nat) : ℝ) * pCoeff c h := by
      rw [hp1_eq]; field_simp
    rw [hq1_one, hp2_eq, mul_one] at hle2_c
    have hq2_le : pCoeff c h *
        (3 * ((h + 1 : Nat) : ℝ) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card)) ≤
        pCoeff c h * 4 := by linarith
    have hq2_bd := le_of_mul_le_mul_left hq2_le hp1_pos
    have hq2_nn : 0 ≤ qCoeff hm_pos hdiv c (h + 1 - (setB c).card) := by
      dsimp only [qCoeff]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun k _ => hci_nn k)
        (Nat.cast_nonneg _)
    have hsq_u : 9 * ((h + 1 : Nat) : ℝ) ^ 2 *
        qCoeff hm_pos hdiv c (h + 1 - (setB c).card) ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (mul_nonneg (by positivity) hq2_nn) hq2_bd 2
      linarith [show (3 * ((h + 1 : Nat) : ℝ) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card)) ^ 2 =
        9 * ((h + 1 : Nat) : ℝ) ^ 2 * qCoeff hm_pos hdiv c (h + 1 - (setB c).card) ^ 2 by ring]
    have hq1_sq := claim10_q1_sq_le_n_q2_sq hh512 hm_pos hdiv hlogm c hBh hbad
    rw [hq1_one, one_pow] at hq1_sq
    have hbad_r : 9 * ((h + 1 : Nat) : ℝ) ^ 2 ≤ 32 * (h : ℝ) := by
      have h9 : 9 * ((h + 1 : Nat) : ℝ) ^ 2 ≤
          9 * ((h + 1 : Nat) : ℝ) ^ 2 * (((2 * h : Nat) : ℝ) *
            qCoeff hm_pos hdiv c (h + 1 - (setB c).card) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hq1_sq
          (by positivity : (0 : ℝ) ≤ 9 * ((h + 1 : Nat) : ℝ) ^ 2)
        linarith
      have hid : 9 * ((h + 1 : Nat) : ℝ) ^ 2 * (((2 * h : Nat) : ℝ) *
          qCoeff hm_pos hdiv c (h + 1 - (setB c).card) ^ 2) =
          ((2 * h : Nat) : ℝ) * (9 * ((h + 1 : Nat) : ℝ) ^ 2 *
            qCoeff hm_pos hdiv c (h + 1 - (setB c).card) ^ 2) := by ring
      rw [hid] at h9
      have h32 := le_trans h9 (mul_le_mul_of_nonneg_left hsq_u (by positivity))
      push_cast at h32 ⊢
      linarith
    have hnat : 9 * (h + 1) ^ 2 ≤ 32 * h := by exact_mod_cast hbad_r
    have hsq : 512 * 512 ≤ h * h := Nat.mul_le_mul hh512 hh512
    nlinarith
  · have hBm : (setB c).card ≤ h - 1 := by omega
    obtain ⟨hp0_pos, _, hp_sq⟩ := (claim10_p_ratios (by omega : 1 ≤ h) c).2 hBm
    obtain ⟨hq0_pos, hq_cs⟩ := claim11_q1_sq_le_q0_qStar2 (by omega : 1 ≤ h) hm_pos hdiv c hBm hq1_pos
    have hqs := qStar2_le_ten_ninths_q2 hh512 hm_pos hdiv hlogm c hBm hbad
    have hp2_nn : 0 ≤ pCoeff c (h + 1) := by dsimp only [pCoeff]; split_ifs <;> positivity
    have hq2_nn : 0 ≤ qCoeff hm_pos hdiv c (h + 1 - (setB c).card) := by
      dsimp only [qCoeff]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun k _ => hci_nn k)
        (Nat.cast_nonneg _)
    have h9q : 9 * qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2 ≤
        10 * (qCoeff hm_pos hdiv c (h - 1 - (setB c).card) *
          qCoeff hm_pos hdiv c (h + 1 - (setB c).card)) := by
      have h1 := mul_le_mul_of_nonneg_left hq_cs (by norm_num : (0 : ℝ) ≤ 9)
      have h2 := mul_le_mul_of_nonneg_left hqs (le_of_lt hq0_pos)
      linarith
    have hprod_lo : 9 * (pCoeff c h ^ 2 * qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2) <
        20 * ((pCoeff c (h - 1) * qCoeff hm_pos hdiv c (h - 1 - (setB c).card)) *
          (pCoeff c (h + 1) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card))) := by
      have hq1sq_pos : 0 < qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2 := sq_pos_of_pos hq1_pos
      have hm1 : 9 * pCoeff c h ^ 2 * qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2 <
          (2 * pCoeff c (h - 1) * pCoeff c (h + 1)) *
            (9 * qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2) := by
        nlinarith
      have hm2 : (2 * pCoeff c (h - 1) * pCoeff c (h + 1)) *
            (9 * qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2) ≤
          (2 * pCoeff c (h - 1) * pCoeff c (h + 1)) *
            (10 * (qCoeff hm_pos hdiv c (h - 1 - (setB c).card) *
              qCoeff hm_pos hdiv c (h + 1 - (setB c).card))) :=
        mul_le_mul_of_nonneg_left h9q (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hp0_pos)) hp2_nn)
      have hid : (2 * pCoeff c (h - 1) * pCoeff c (h + 1)) *
          (10 * (qCoeff hm_pos hdiv c (h - 1 - (setB c).card) *
            qCoeff hm_pos hdiv c (h + 1 - (setB c).card))) =
          20 * ((pCoeff c (h - 1) * qCoeff hm_pos hdiv c (h - 1 - (setB c).card)) *
            (pCoeff c (h + 1) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card))) := by ring
      linarith
    have hprod_hi : 9 * ((pCoeff c (h - 1) * qCoeff hm_pos hdiv c (h - 1 - (setB c).card)) *
          (pCoeff c (h + 1) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card))) ≤
        4 * (pCoeff c h ^ 2 * qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2) := by
      have hb_nn : 0 ≤ 3 * (pCoeff c (h + 1) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card)) :=
        mul_nonneg (by norm_num) (mul_nonneg hp2_nn hq2_nn)
      have hmul := mul_le_mul hle0_c hle2_c hb_nn
        (mul_nonneg (le_of_lt hp1_pos) (le_of_lt hq1_pos))
      linarith
    have hY_pos : 0 < pCoeff c h ^ 2 * qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2 :=
      mul_pos (sq_pos_of_pos hp1_pos) (sq_pos_of_pos hq1_pos)
    have hm_lo : 9 * (9 * (pCoeff c h ^ 2 * qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2)) <
        9 * (20 * ((pCoeff c (h - 1) * qCoeff hm_pos hdiv c (h - 1 - (setB c).card)) *
          (pCoeff c (h + 1) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card)))) := by
      linarith
    have hm_hi : 20 * (9 * ((pCoeff c (h - 1) * qCoeff hm_pos hdiv c (h - 1 - (setB c).card)) *
          (pCoeff c (h + 1) * qCoeff hm_pos hdiv c (h + 1 - (setB c).card)))) ≤
        20 * (4 * (pCoeff c h ^ 2 * qCoeff hm_pos hdiv c (h - (setB c).card) ^ 2)) := by
      linarith
    linarith

/-- `Nat.log 2 n` corollary of `theorem4_wapp_maj_gapOr_gt_logb`:
`n * Nat.log 2 n < 16 * d` whenever `Even n`, `Even m`, `1024 ≤ n`, `Nat.clog 2 n ≤ m`, and
`HasWAPPDepth ((PromiseBool.ofTotal (majFn n)).compose (gapOr m)) (1 / 36) d`. -/
theorem theorem4_wapp_maj_gapOr_gt_natLog {n m d : Nat} (hn_even : Even n) (hm_even : Even m)
    (hn1024 : 1024 ≤ n) (hlogm : Nat.clog 2 n ≤ m)
    (hwapp : HasWAPPDepth ((PromiseBool.ofTotal (majFn n)).compose (gapOr m)) (1 / 36) d) :
    n * Nat.log 2 n < 16 * d := by
  have hreal := theorem4_wapp_maj_gapOr_gt_logb hn_even hm_even hn1024 hlogm hwapp
  have hnat_le_logb : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have h1 : ((n * Nat.log 2 n : Nat) : ℝ) < ((16 * d : Nat) : ℝ) := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  exact_mod_cast h1

/-- `Observation 1` 1-sided noisy `WAPP†` corollary (`ν_g = 1/2`, via `RP_{1/2}(gapOr m) ≤ 1`):
`WAPP†_{1/2, 1/36}(Maj_n) > (1 / 16) · n · log_2 n` for `Even n`, `1024 ≤ n`. -/
theorem theorem4_wappDagger_half_maj_gt_logb {n d : Nat} (hn_even : Even n) (hn1024 : 1024 ≤ n)
    (hdagger : HasOneSidedNoisyWAPPDepth (PromiseBool.ofTotal (majFn n)) (1 / 2) (1 / 36) d) :
    (n : ℝ) * Real.logb 2 (n : ℝ) < 16 * (d : ℝ) := by
  let m := 2 * Nat.clog 2 n
  have hm_even : Even m := ⟨Nat.clog 2 n, by omega⟩
  have hlogm : Nat.clog 2 n ≤ m := by omega
  have hm_pos : 0 < m := by
    have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n); omega
  have hrp : HasPromiseRPDepth (gapOr m) (1 / 2) 1 := rp_gapOr_le_one hm_pos hm_even.two_dvd
  have hcomp := obs1_wapp_compose_le_wappDagger_mul_rp hdagger hrp (by norm_num)
  simpa [mul_one] using theorem4_wapp_maj_gapOr_gt_logb hn_even hm_even hn1024 hlogm hcomp

/-- `Observation 1` 1-sided noisy `WAPP†` corollary (`ν_g = 1/3`, via `RP_{1/3}(gapOr m) ≤ 2`):
`WAPP†_{1/3, 1/36}(Maj_n) > (1 / 32) · n · log_2 n` for `Even n`, `1024 ≤ n`. -/
theorem theorem4_wappDagger_third_maj_gt_logb {n d : Nat} (hn_even : Even n) (hn1024 : 1024 ≤ n)
    (hdagger : HasOneSidedNoisyWAPPDepth (PromiseBool.ofTotal (majFn n)) (1 / 3) (1 / 36) d) :
    (n : ℝ) * Real.logb 2 (n : ℝ) < 32 * (d : ℝ) := by
  let m := 2 * Nat.clog 2 n
  have hm_even : Even m := ⟨Nat.clog 2 n, by omega⟩
  have hlogm : Nat.clog 2 n ≤ m := by omega
  have hm_pos : 0 < m := by
    have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n); omega
  have hrp : HasPromiseRPDepth (gapOr m) (1 / 3) 2 := rp_gapOr_third_le_two hm_pos hm_even.two_dvd
  have hcomp := obs1_wapp_compose_le_wappDagger_mul_rp hdagger hrp (by norm_num)
  have hreal := theorem4_wapp_maj_gapOr_gt_logb hn_even hm_even hn1024 hlogm hcomp
  push_cast at hreal
  linarith

private def detMajLoop {n m : Nat} (j : Fin n → Fin m) (coin : Bool) :
    Nat → Bool → Bool → QueryDT (n * m) (Option Bool)
  | i, all1, all0 =>
      if hi : i < n then
        .branch (blockIdx ⟨i, hi⟩ (j ⟨i, hi⟩)) fun b =>
          detMajLoop j coin (i + 1) (all1 && b) (all0 && !b)
      else
        .leaf (if all1 then some true else if all0 then (if coin then some false else none) else none)
termination_by i => n - i

private theorem detMajLoop_depth {n m : Nat} (j : Fin n → Fin m) (coin : Bool) :
    ∀ (k : Nat) (all1 all0 : Bool), k ≤ n → dtDepth (detMajLoop j coin (n - k) all1 all0) ≤ k
  | 0, all1, all0, _ => by
      simp [detMajLoop, dtDepth]
  | k + 1, all1, all0, hk => by
      rw [detMajLoop]
      by_cases hi : n - (k + 1) < n
      · simp only [hi, ↓reduceDIte, dtDepth, Bool.not_false, Bool.not_true]
        have hsucc : n - (k + 1) + 1 = n - k := by omega
        rw [hsucc]
        have hF := detMajLoop_depth j coin k (all1 && false) (all0 && true) (by omega)
        have hT := detMajLoop_depth j coin k (all1 && true) (all0 && false) (by omega)
        omega
      · omega

private theorem detMajLoop_eval {n m : Nat} (x : Assignment (n * m)) (j : Fin n → Fin m)
    (coin : Bool) :
    ∀ (k : Nat) (all1 all0 : Bool), k ≤ n →
      (detMajLoop j coin (n - k) all1 all0).eval x =
        if all1 && decide (∀ l : Fin n, n - k ≤ l.val → x (blockIdx l (j l)) = true) then
          some true
        else if all0 && decide (∀ l : Fin n, n - k ≤ l.val → x (blockIdx l (j l)) = false) then
          (if coin then some false else none)
        else none
  | 0, all1, all0, _ => by
      simp [detMajLoop, PNP.QueryTFNP.QueryDT.eval]
  | k + 1, all1, all0, hk => by
      rw [detMajLoop]
      by_cases hi : n - (k + 1) < n
      · have hsucc : n - (k + 1) + 1 = n - k := by omega
        simp only [hi, ↓reduceDIte, PNP.QueryTFNP.QueryDT.eval, hsucc]
        have ih := detMajLoop_eval x j coin k
          (all1 && x (blockIdx ⟨n - (k + 1), hi⟩ (j ⟨n - (k + 1), hi⟩)))
          (all0 && !(x (blockIdx ⟨n - (k + 1), hi⟩ (j ⟨n - (k + 1), hi⟩))))
          (by omega)
        rw [ih]
        have heqv1 : (all1 && x (blockIdx ⟨n - (k + 1), hi⟩ (j ⟨n - (k + 1), hi⟩)) &&
            decide (∀ l : Fin n, n - k ≤ l.val → x (blockIdx l (j l)) = true)) =
            (all1 && decide (∀ l : Fin n, n - (k + 1) ≤ l.val → x (blockIdx l (j l)) = true)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨ha, h0⟩, hrest⟩
            refine ⟨ha, fun l hl => ?_⟩
            by_cases heq : l.val = n - (k + 1)
            · have hfl : l = ⟨n - (k + 1), hi⟩ := Fin.ext heq
              rwa [hfl]
            · exact hrest l (by omega)
          · rintro ⟨ha, hall⟩
            exact ⟨⟨ha, hall ⟨n - (k + 1), hi⟩ (le_refl _)⟩, fun l hl => hall l (by omega)⟩
        have heqv0 : (all0 && !(x (blockIdx ⟨n - (k + 1), hi⟩ (j ⟨n - (k + 1), hi⟩))) &&
            decide (∀ l : Fin n, n - k ≤ l.val → x (blockIdx l (j l)) = false)) =
            (all0 && decide (∀ l : Fin n, n - (k + 1) ≤ l.val → x (blockIdx l (j l)) = false)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          constructor
          · rintro ⟨⟨ha, h0⟩, hrest⟩
            refine ⟨ha, fun l hl => ?_⟩
            by_cases heq : l.val = n - (k + 1)
            · have hfl : l = ⟨n - (k + 1), hi⟩ := Fin.ext heq
              rwa [hfl]
            · exact hrest l (by omega)
          · rintro ⟨ha, hall⟩
            exact ⟨⟨ha, hall ⟨n - (k + 1), hi⟩ (le_refl _)⟩, fun l hl => hall l (by omega)⟩
        rw [heqv1, heqv0]
      · omega

/-- **`PostBPP_{1/3}(Maj_n ◦ GapMaj_m^n) ≤ n` (`= O(n)` Contrast to `Theorem 4`):**
Unlike `WAPP_{1/36}(Maj_n ◦ GapOr_m^n) = Ω(n log n)`, post-selected query complexity computes
`Maj_n ◦ GapMaj_m^n` in just `n` queries (1 uniformly random bit per block, accepting when all `n`
bits are `1` and accepting with `1/2` weight when all `n` bits are `0`), even for `Even n` with
the `[BGKW20-E4]` tiebreaker `Maj = 1` at `|y| = n/2`. -/
theorem postBPP_maj_gapMaj_le_n {n m : Nat} (hn2 : 2 ≤ n) (hn_even : Even n)
    (hm : 0 < m) (hdiv : 3 ∣ m) :
    HasPostBPPDepth ((PromiseBool.ofTotal (majFn n)).compose (gapMaj m)) (1 / 3) n := by
  classical
  obtain ⟨r, rfl⟩ := hdiv
  let coinDist : FinDist Bool :=
    { entries := [(1 / 2, false), (1 / 2, true)]
      nonneg := fun e he => by
        rcases List.mem_cons.mp he with rfl | h
        · norm_num
        · rcases List.mem_singleton.mp h with rfl
          norm_num
      sum_one := by norm_num }
  let uvec : FinDist (Fin n → Fin (3 * r)) := finVecDist n fun _ => uniformFinDist (3 * r) hm
  let T : RandDT (n * (3 * r)) (Option Bool) :=
    (uvec.prod coinDist).map fun p => detMajLoop p.1 p.2 0 true true
  refine ⟨T, ?_, fun x hx => ?_⟩
  · refine RandDT.depth_le_of_all T n fun e he => ?_
    obtain ⟨ep, _, rfl⟩ := List.mem_map.mp he
    simpa [Nat.sub_self] using detMajLoop_depth ep.2.1 ep.2.2 n true true (le_refl n)
  · obtain ⟨hxg, _⟩ := hx
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let y : Assignment n := fun i => (gapMaj (3 * r)).val (blockSlice x i)
    have hrpos : 0 < r := by omega
    have hrpos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hev_all1 : ∀ (j : Fin n → Fin (3 * r)) (coin : Bool),
        ((detMajLoop j coin 0 true true).eval x == some true) =
          decide (∀ i : Fin n, x (blockIdx i (j i)) = true) := fun j coin => by
      have hev := detMajLoop_eval x j coin n true true (le_refl n)
      rw [Nat.sub_self] at hev
      simp only [Nat.zero_le, forall_true_left, Bool.true_and] at hev
      rw [hev]
      by_cases h1 : ∀ i : Fin n, x (blockIdx i (j i)) = true
      · simp [h1]
      · by_cases h0 : ∀ i : Fin n, x (blockIdx i (j i)) = false
        · cases coin <;> simp [h0]
        · simp [h1, h0]
    have hev_all0 : ∀ (j : Fin n → Fin (3 * r)) (coin : Bool),
        ((detMajLoop j coin 0 true true).eval x == some false) =
          (coin && decide (∀ i : Fin n, x (blockIdx i (j i)) = false)) := fun j coin => by
      have hev := detMajLoop_eval x j coin n true true (le_refl n)
      rw [Nat.sub_self] at hev
      simp only [Nat.zero_le, forall_true_left, Bool.true_and] at hev
      rw [hev]
      by_cases h1 : ∀ i : Fin n, x (blockIdx i (j i)) = true
      · simp [h1]
      · by_cases h0 : ∀ i : Fin n, x (blockIdx i (j i)) = false
        · cases coin <;> simp [h0]
        · simp [h1, h0]
    have hp_block1 : ∀ i : Fin n, (uniformFinDist (3 * r) hm).expect
        (fun ji => if x (blockIdx i ji) = true then (1 : ℝ) else 0) =
        if y i then 2 / 3 else 1 / 3 := fun i => by
      rw [uniformFinDist_expect]
      have hsum_flt : ∀ l : List (Fin (3 * r)),
          (l.map fun ji => if x (blockIdx i ji) = true then (1 : ℝ) else 0).sum =
            ((l.filter fun ji => x (blockIdx i ji)).length : ℝ) := fun l => by
        induction l with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
                          cases x (blockIdx i a) <;> simp [add_comm]
      have hnd : ((List.finRange (3 * r)).filter fun ji => x (blockIdx i ji)).Nodup :=
        (List.nodup_finRange _).filter _
      have hto : ((List.finRange (3 * r)).filter fun ji => x (blockIdx i ji)).toFinset =
          Finset.univ.filter fun ji : Fin (3 * r) => blockSlice x i ji = true := by
        ext ji
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange,
          Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      have hlen : ((List.finRange (3 * r)).filter fun ji => x (blockIdx i ji)).length =
          hammingWt (blockSlice x i) := by
        dsimp only [hammingWt]
        rw [← List.toFinset_card_of_nodup hnd, hto]
      rw [hsum_flt, hlen]
      cases hyi : y i with
      | false =>
          have hwt := (gapMaj_val_iff (hxg i)).1.mp hyi
          rw [hwt, show (3 * r) / 3 = r by omega]
          simp only [Bool.false_eq_true, ↓reduceIte]
          push_cast; field_simp
      | true =>
          have hwt := (gapMaj_val_iff (hxg i)).2.mp hyi
          rw [hwt, show (3 * r) / 3 = r by omega]
          simp only [↓reduceIte]
          push_cast; field_simp
    have hp_block0 : ∀ i : Fin n, (uniformFinDist (3 * r) hm).expect
        (fun ji => if x (blockIdx i ji) = false then (1 : ℝ) else 0) =
        if y i then 1 / 3 else 2 / 3 := fun i => by
      have hadd : (uniformFinDist (3 * r) hm).expect
          (fun ji => if x (blockIdx i ji) = true then (1 : ℝ) else 0) +
          (uniformFinDist (3 * r) hm).expect
          (fun ji => if x (blockIdx i ji) = false then (1 : ℝ) else 0) = 1 := by
        have hlin : (uniformFinDist (3 * r) hm).expect
            (fun ji => (if x (blockIdx i ji) = true then (1 : ℝ) else 0) +
              (if x (blockIdx i ji) = false then (1 : ℝ) else 0)) =
            (uniformFinDist (3 * r) hm).expect
              (fun ji => if x (blockIdx i ji) = true then (1 : ℝ) else 0) +
            (uniformFinDist (3 * r) hm).expect
              (fun ji => if x (blockIdx i ji) = false then (1 : ℝ) else 0) := by
          dsimp only [FinDist.expect]; clear * -
          induction (uniformFinDist (3 * r) hm).entries with
          | nil => simp
          | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [← hlin]
        refine Eq.trans ((uniformFinDist (3 * r) hm).expect_congr fun e _ => ?_)
          ((uniformFinDist (3 * r) hm).expect_const 1)
        cases x (blockIdx i e.2) <;> norm_num
      have h1 := hp_block1 i
      cases hyi : y i <;> rw [hyi] at h1 <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;>
        linarith
    have hprobT : T.eventProb (fun o => o == some true) x =
        ∏ i : Fin n, (if y i then (2 : ℝ) / 3 else 1 / 3) := by
      dsimp only [T, RandDT.eventProb, FinDist.prob]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hcon : uvec.expect (fun j => coinDist.expect fun c =>
          if ((detMajLoop j c 0 true true).eval x == some true) = true then (1 : ℝ) else 0) =
          uvec.expect fun j => ∏ i : Fin n, if x (blockIdx i (j i)) = true then (1 : ℝ) else 0 := by
        refine uvec.expect_congr fun ej _ => ?_
        have hc : coinDist.expect (fun c =>
            if ((detMajLoop ej.2 c 0 true true).eval x == some true) = true then (1 : ℝ) else 0) =
            if ∀ i : Fin n, x (blockIdx i (ej.2 i)) = true then (1 : ℝ) else 0 := by
          have hceq : coinDist.expect (fun c =>
              if ((detMajLoop ej.2 c 0 true true).eval x == some true) = true then (1 : ℝ) else 0) =
              coinDist.expect fun _ =>
                if ∀ i : Fin n, x (blockIdx i (ej.2 i)) = true then (1 : ℝ) else 0 :=
            coinDist.expect_congr fun ec _ => by
              rw [hev_all1 ej.2 ec.2]
              by_cases ha : ∀ i : Fin n, x (blockIdx i (ej.2 i)) = true <;> simp [ha]
          rw [hceq, coinDist.expect_const]
        rw [hc]
        by_cases ha : ∀ i : Fin n, x (blockIdx i (ej.2 i)) = true
        · have hLHS : (∏ i : Fin n, if x (blockIdx i (ej.2 i)) = true then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun i _ => by simp [ha i]
          have hRHS : (if ∀ i : Fin n, x (blockIdx i (ej.2 i)) = true then (1 : ℝ) else 0) = 1 := by
            split_ifs; rfl
          rw [hLHS, hRHS]
        · obtain ⟨i₀, hi₀⟩ := not_forall.mp ha
          simp only [ha, ↓reduceIte]; symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hcon]
      exact (finVecDist_expect_prod n (fun _ => uniformFinDist (3 * r) hm) _).trans
        (Finset.prod_congr rfl fun i _ => hp_block1 i)
    have hprobF : T.eventProb (fun o => o == some false) x =
        (1 / 2 : ℝ) * ∏ i : Fin n, (if y i then (1 : ℝ) / 3 else 2 / 3) := by
      dsimp only [T, RandDT.eventProb, FinDist.prob]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hcon : uvec.expect (fun j => coinDist.expect fun c =>
          if ((detMajLoop j c 0 true true).eval x == some false) = true then (1 : ℝ) else 0) =
          uvec.expect fun j => (1 / 2 : ℝ) *
            ∏ i : Fin n, if x (blockIdx i (j i)) = false then (1 : ℝ) else 0 := by
        refine uvec.expect_congr fun ej _ => ?_
        have hc : coinDist.expect (fun c =>
            if ((detMajLoop ej.2 c 0 true true).eval x == some false) = true then (1 : ℝ) else 0) =
            (1 / 2 : ℝ) * (if ∀ i : Fin n, x (blockIdx i (ej.2 i)) = false then (1 : ℝ) else 0) := by
          have hceq : coinDist.expect (fun c =>
              if ((detMajLoop ej.2 c 0 true true).eval x == some false) = true then (1 : ℝ) else 0) =
              coinDist.expect fun c =>
                if (c && decide (∀ i : Fin n, x (blockIdx i (ej.2 i)) = false)) = true
                then (1 : ℝ) else 0 :=
            coinDist.expect_congr fun ec _ => by rw [hev_all0 ej.2 ec.2]
          rw [hceq]
          dsimp only [coinDist, FinDist.expect]
          by_cases ha : ∀ i : Fin n, x (blockIdx i (ej.2 i)) = false <;> simp [ha]
        rw [hc]
        congr 1
        by_cases ha : ∀ i : Fin n, x (blockIdx i (ej.2 i)) = false
        · have hLHS : (∏ i : Fin n, if x (blockIdx i (ej.2 i)) = false then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun i _ => by simp [ha i]
          have hRHS : (if ∀ i : Fin n, x (blockIdx i (ej.2 i)) = false then (1 : ℝ) else 0) = 1 := by
            split_ifs; rfl
          rw [hLHS, hRHS]
        · obtain ⟨i₀, hi₀⟩ := not_forall.mp ha
          simp only [ha, ↓reduceIte]; symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hcon, FinDist.expect_const_mul]
      congr 1
      exact (finVecDist_expect_prod n (fun _ => uniformFinDist (3 * r) hm) _).trans
        (Finset.prod_congr rfl fun i _ => hp_block0 i)
    have hsplit : T.eventProb Option.isSome x =
        T.eventProb (fun o => o == some true) x + T.eventProb (fun o => o == some false) x := by
      dsimp only [RandDT.eventProb, FinDist.prob]
      have hadd : ∀ g₁ g₂ : QueryDT (n * (3 * r)) (Option Bool) → ℝ,
          T.expect (fun t => g₁ t + g₂ t) = T.expect g₁ + T.expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]; clear * -
        induction T.entries with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [← hadd]
      refine T.expect_congr fun e _ => ?_
      have hopt : ∀ o : Option Bool, (if o.isSome = true then (1 : ℝ) else 0) =
          (if (o == some true) = true then 1 else 0) +
          (if (o == some false) = true then 1 else 0) := fun o => by
        cases o with
        | none => simp
        | some b => cases b <;> simp
      exact hopt (e.2.eval x)
    have hTpos : 0 < T.eventProb (fun o => o == some true) x := by
      rw [hprobT]
      refine Finset.prod_pos fun i _ => ?_
      cases y i <;> norm_num
    have hFpos : 0 < T.eventProb (fun o => o == some false) x := by
      rw [hprobF]
      refine mul_pos (by norm_num) (Finset.prod_pos fun i _ => ?_)
      cases y i <;> norm_num
    have hSpos : 0 < T.eventProb Option.isSome x := by linarith
    let w := hammingWt y
    have hw_le : w ≤ n := hammingWt_le y
    have hprod1_eq : (∏ i : Fin n, (if y i then (2 : ℝ) / 3 else 1 / 3)) =
        (2 : ℝ) ^ w / (3 : ℝ) ^ n := by
      have hterm : ∀ i : Fin n, (if y i then (2 : ℝ) / 3 else 1 / 3) =
          (if y i then (2 : ℝ) else 1) / (3 : ℝ) := fun i => by cases y i <;> norm_num
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hpow : (∏ i : Fin n, if y i then (2 : ℝ) else 1) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => y i = true), (2 : ℝ) := by
        let P1 : Finset (Fin n) := Finset.univ.filter fun i => y i = true
        let P0 : Finset (Fin n) := Finset.univ.filter fun i => y i = false
        have hdisj : Disjoint P1 P0 :=
          Finset.disjoint_left.mpr fun i h1 h2 => by
            have e1 := (Finset.mem_filter.mp h1).2
            have e2 := (Finset.mem_filter.mp h2).2
            rw [e1] at e2; cases e2
        have hun : (Finset.univ : Finset (Fin n)) = P1 ∪ P0 := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P1, P0]
          cases y i <;> simp
        have h0 : ∏ i ∈ P0, (if y i then (2 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        have h1 : ∏ i ∈ P1, (if y i then (2 : ℝ) else 1) = ∏ _i ∈ P1, (2 : ℝ) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        calc (∏ i : Fin n, if y i then (2 : ℝ) else 1)
            = ∏ i ∈ P1 ∪ P0, (if y i then (2 : ℝ) else 1) := by rw [← hun]
          _ = (∏ i ∈ P1, if y i then (2 : ℝ) else 1) * (∏ i ∈ P0, if y i then (2 : ℝ) else 1) :=
              Finset.prod_union hdisj
          _ = ∏ _i ∈ P1, (2 : ℝ) := by rw [h1, h0, mul_one]
      rw [hpow, Finset.prod_const]
      rfl
    have hprod0_eq : (∏ i : Fin n, (if y i then (1 : ℝ) / 3 else 2 / 3)) =
        (2 : ℝ) ^ (n - w) / (3 : ℝ) ^ n := by
      have hterm : ∀ i : Fin n, (if y i then (1 : ℝ) / 3 else 2 / 3) =
          (if !y i then (2 : ℝ) else 1) / (3 : ℝ) := fun i => by cases y i <;> norm_num
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hpow : (∏ i : Fin n, if !y i then (2 : ℝ) else 1) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => y i = false), (2 : ℝ) := by
        let P1 : Finset (Fin n) := Finset.univ.filter fun i => y i = true
        let P0 : Finset (Fin n) := Finset.univ.filter fun i => y i = false
        have hdisj : Disjoint P1 P0 :=
          Finset.disjoint_left.mpr fun i h1 h2 => by
            have e1 := (Finset.mem_filter.mp h1).2
            have e2 := (Finset.mem_filter.mp h2).2
            rw [e1] at e2; cases e2
        have hun : (Finset.univ : Finset (Fin n)) = P1 ∪ P0 := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P1, P0]
          cases y i <;> simp
        have h0 : ∏ i ∈ P1, (if !y i then (2 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        have h1 : ∏ i ∈ P0, (if !y i then (2 : ℝ) else 1) = ∏ _i ∈ P0, (2 : ℝ) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        calc (∏ i : Fin n, if !y i then (2 : ℝ) else 1)
            = ∏ i ∈ P1 ∪ P0, (if !y i then (2 : ℝ) else 1) := by rw [← hun]
          _ = (∏ i ∈ P1, if !y i then (2 : ℝ) else 1) * (∏ i ∈ P0, if !y i then (2 : ℝ) else 1) :=
              Finset.prod_union hdisj
          _ = ∏ _i ∈ P0, (2 : ℝ) := by rw [h0, h1, one_mul]
      have hcard0 : (Finset.univ.filter fun i : Fin n => y i = false).card = n - w := by
        have hto : (Finset.univ.filter fun i : Fin n => y i = false) =
            Finset.univ \ (Finset.univ.filter fun i : Fin n => y i = true) := by
          ext i; simp
        rw [hto, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
        have hinter : (Finset.univ.filter fun i : Fin n => y i = true) ∩ Finset.univ =
            Finset.univ.filter fun i : Fin n => y i = true := Finset.inter_univ _
        rw [hinter]
        rfl
      rw [hpow, Finset.prod_const, hcard0]
    refine ⟨hSpos, ?_⟩
    rw [hsplit]
    obtain ⟨h, rfl⟩ := hn_even
    have heq_n2 : (h + h) / 2 = h := by omega
    have hval_maj : ((PromiseBool.ofTotal (majFn (h + h))).compose (gapMaj (3 * r))).val x =
        majFn (h + h) y := rfl
    rw [hval_maj]
    cases hmaj : majFn (h + h) y with
    | true =>
        have hle_w : h ≤ w := by
          have := (majFn_even_iff ⟨h, rfl⟩ y).1.mp hmaj
          change (h + h) / 2 ≤ w at this
          omega
        change T.eventProb (fun o => o == some false) x ≤
          1 / 3 * (T.eventProb (fun o => o == some true) x + T.eventProb (fun o => o == some false) x)
        rw [hprobT, hprobF, hprod1_eq, hprod0_eq]
        have hpow_le : (2 : ℝ) ^ (h + h - w) ≤ (2 : ℝ) ^ w :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (h + h) := by positivity
        have hdiv_le : (2 : ℝ) ^ (h + h - w) / (3 : ℝ) ^ (h + h) ≤
            (2 : ℝ) ^ w / (3 : ℝ) ^ (h + h) :=
          div_le_div_of_nonneg_right hpow_le (le_of_lt h3pos)
        linarith
    | false =>
        have hlt_w : w < h := by
          have := (majFn_even_iff ⟨h, rfl⟩ y).2.mp hmaj
          change w < (h + h) / 2 at this
          omega
        change T.eventProb (fun o => o == some true) x ≤
          1 / 3 * (T.eventProb (fun o => o == some true) x + T.eventProb (fun o => o == some false) x)
        rw [hprobT, hprobF, hprod1_eq, hprod0_eq]
        have hpow_le : (2 : ℝ) ^ (w + 2) ≤ (2 : ℝ) ^ (h + h - w) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h4 : (2 : ℝ) ^ (w + 2) = 4 * (2 : ℝ) ^ w := by rw [pow_add, mul_comm]; norm_num
        rw [h4] at hpow_le
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (h + h) := by positivity
        have hdiv_le : 4 * ((2 : ℝ) ^ w / (3 : ℝ) ^ (h + h)) ≤
            (2 : ℝ) ^ (h + h - w) / (3 : ℝ) ^ (h + h) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hpow_le (le_of_lt h3pos)
        linarith

end PNP.BGKW20WAPPOrGapOrSep
