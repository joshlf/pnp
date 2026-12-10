/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.BB19AbortMinimaxDirectSumCore
import PNP.BGKW20NoisyQueryCore
import PNP.ConicalJuntaAndNonnegRankCore

/-!
# Promise Aborting Minimax, Expected-Depth Claim 7, & Exact `r = 41` Amplification

This module establishes the query-complexity and minimax foundations for Mika Göös and Gilbert
Maystre, *A Majority Lemma for Randomised Query Complexity* (*36th CCC*, LIPIcs Vol. 200,
pp. 18:1–18:15, 2021, `https://doi.org/10.4230/LIPIcs.CCC.2021.18`):

1. **Promise Expected & Aborting Query Complexity (`R̄_ε`, `R_{γ, ε}`, `D^μ_{γ, ε}`):**
   - Defines `DomSupported g μ` for distributions supported on `g.dom`, promise aborting query
     complexity predicates `HasPromiseAbortRandDepth` and `HasPromiseAbortDistDepth`, exact
     minima `promiseExpQueryCost` (`R̄_ε(g)`), `promiseAbortRandDepth` (`R_{γ, ε}(g)`), and
     `promiseAbortDistDepth` (`D^μ_{γ, ε}(g)`), and bridges directly to
     `PNP.BB19AbortMinimaxDirectSumCore` on total functions `PromiseBool.ofTotal f`.
   - Proves that every non-constant partial function satisfies `1 - 2 * ε ≤ R̄_ε(g)` for `ε < 1/2`,
     and that a maximizing `g.dom`-supported distribution exists for `D^μ_{γ, ε}(g)`.
2. **Lemma 8 (Abort vs. Expected Depth on `PromiseBool`):**
   - Lifts Blais–Brody Proposition 14 (`BB19`, `https://doi.org/10.4230/LIPIcs.CCC.2019.29`) to
     arbitrary partial Boolean functions `g : PromiseBool m`:
     `γ · R_{γ, ε}(g) ≤ R̄_ε(g) ≤ (1 / (1 - γ)) · R_{γ, (1 - γ) ε}(g)`.
3. **Lemma 9 (Promise Err+Abort Yao Minimax via `farkas_cone_dichotomy`):**
   - Proves finite promise Yao minimax directly from
     `PNP.ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy` and lifts Blais–Brody Lemma 15
     (including the `γ = 0` and `ε = 0` boundary cases via uniform perturbation on `g.dom`) to
     `max_{μ ⊆ dom(g)} D^μ_{γ/α, ε/β}(g) ≤ R_{γ, ε}(g) ≤ max_{μ ⊆ dom(g)} D^μ_{αγ, βε}(g)`.
4. **Claim 7 (Worst-Case & Expected-Depth Amplification) & Exact `r = 41` Majority:**
   - Proves the sharp majority tail bound `(2 * ε) * (4 * ε * (1 - ε)) ^ m` and establishes
     **Claim 7** for **both** worst-case depth `R_{ε^k}(g) ≤ (4k - 1) · R_ε(g)` and expected
     depth `R̄_{ε^k}(g) ≤ (4k - 1) · R̄_ε(g)` (`k ≥ 1`, `0 ≤ ε ≤ 1/16`).
   - Formalizes exact finite binomial tails `binomTail` with a bottom-up exact integer recurrence
     proving both `binomTail 41 21 (1/3) ≤ 1/72` (giving `R_{1/72}(g) ≤ 41 · R_{1/3}(g)`) and
     the tightness counterexample `1/72 < binomTail 39 20 (1/3)`.

## References

- Mika Göös and Gilbert Maystre (2021), *A Majority Lemma for Randomised Query Complexity*,
  *36th Computational Complexity Conference (CCC 2021)*, LIPIcs Vol. 200, pp. 18:1–18:15,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.18`.
- Eric Blais and Joshua Brody (2019), *Optimal Separation and Strong Direct Sum for Randomized
  Query Complexity*, *34th Computational Complexity Conference (CCC 2019)*, LIPIcs Vol. 137,
  pp. 29:1–29:17, `https://doi.org/10.4230/LIPIcs.CCC.2019.29`.
- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2016),
  *Rectangles are nonnegative juntas*, *SIAM J. Comput.* 45(5):1835–1869,
  `https://doi.org/10.1137/15m103145x`.
-/

set_option autoImplicit false

namespace PNP.GM21PromiseAbortMinimaxCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.DeterministicQueryLiftingCore (dtDepth fullQueryDT fullQueryDT_spec)
open PNP.RandomizedQueryAndCommCore (FinDist InputDist RandDT seqDT majorityDT majorityDT_eval
  majorityDT_depth_le)
open PNP.BB19ResilientPtrSeparationCore (genQueries dtQueries dtQueries_le_dtDepth GenRandDT
  RandDT.avgQueries HasAvgRandDT finDist_expect_add finDist_expect_sub iidList_entry_length
  iidList_entry_mem)
open PNP.BB19AbortMinimaxDirectSumCore (AbortQueryDT AbortRandDT abortInd errInd dtDistAbort
  dtDistErrAbort HasAbortRandDepth HasAbortDistDepth truncateAbortDT retryAbortTree)
open PNP.BGKW20NoisyQueryCore (PromiseBool HasPromiseRandDTDepth hasPromiseRandDTDepth_iff
  dtPathCost randExpCost HasPromiseExpRandDT)
open PNP.ConicalJuntaAndNonnegRankCore (listAt listSum listSum_nil listSum_cons listSum_append
  listSum_map listSum_congr listSum_add listSum_mul_left listSum_mul_right listSum_nonneg
  listSum_eq_fin_sum mem_allAssignments_cube allAssignments_nodup_cube vecDot InCone
  farkas_cone_dichotomy inCone_iff_exists_fin_weights)

/-! ## Section 1: Promise Distributions, Aborting Measures, & Total-Function Bridges -/

/-- Exact equality between `BGKW20NoisyQueryCore.dtPathCost` and
`BB19ResilientPtrSeparationCore.dtQueries`. -/
theorem dtPathCost_eq_dtQueries {m : Nat} {α : Type} :
    ∀ (t : QueryDT (Fin m) Bool α) (x : Assignment m), dtPathCost t x = dtQueries t x
  | .leaf _, _ => rfl
  | .branch v k, x => by
      dsimp only [dtPathCost, dtQueries, genQueries]
      have h := dtPathCost_eq_dtQueries (k (x v)) x
      dsimp only [dtQueries] at h
      omega

/-- Exact equality between `randExpCost` and `RandDT.avgQueries`. -/
theorem randExpCost_eq_avgQueries {m : Nat} {α : Type} (T : RandDT m α) (x : Assignment m) :
    randExpCost T x = RandDT.avgQueries T x := by
  dsimp only [randExpCost, RandDT.avgQueries, GenRandDT.avgQueries]
  exact T.expect_congr fun e _ => by rw [dtPathCost_eq_dtQueries]

/-- An input distribution `μ` is supported on the promised domain `g.dom` of `g : PromiseBool m`. -/
def DomSupported {m : Nat} (g : PromiseBool m) (μ : InputDist (Assignment m)) : Prop :=
  ∀ x : Assignment m, ¬ g.dom x → μ.prob x = 0

/-- Predicate asserting that `g : PromiseBool m` has at least one promised input. -/
def DomNonempty {m : Nat} (g : PromiseBool m) : Prop :=
  ∃ x : Assignment m, g.dom x

/-- Predicate asserting that `g : PromiseBool m` attains both `false` and `true` on `g.dom`. -/
def NonConstant {m : Nat} (g : PromiseBool m) : Prop :=
  (∃ x0 : Assignment m, g.dom x0 ∧ g.val x0 = false) ∧
  (∃ x1 : Assignment m, g.dom x1 ∧ g.val x1 = true)

/-- Every non-constant partial function has nonempty domain. -/
theorem NonConstant.domNonempty {m : Nat} {g : PromiseBool m} (h : NonConstant g) :
    DomNonempty g :=
  let ⟨⟨x0, hx0, _⟩, _⟩ := h
  ⟨x0, hx0⟩

/-- Every non-constant partial Boolean function on `{0, 1}^m` requires `0 < m`. -/
theorem NonConstant.pos_dim {m : Nat} {g : PromiseBool m} (h : NonConstant g) : 0 < m := by
  rcases h with ⟨⟨x0, _, h0⟩, ⟨x1, _, h1⟩⟩
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have heq : x0 = x1 := funext fun i => Fin.elim0 i
  rw [heq, h1] at h0
  cases h0

/-- Worst-case promise aborting randomized query complexity `R_{γ, ε}(g) ≤ d`. -/
def HasPromiseAbortRandDepth {m : Nat} (g : PromiseBool m) (γ ε : ℝ) (d : Nat) : Prop :=
  ∃ T : AbortRandDT m Bool, T.depth ≤ d ∧
    ∀ x : Assignment m, g.dom x → T.abortProb x ≤ γ ∧ T.errProb g.val x ≤ ε

/-- Distributional promise aborting query complexity `D^μ_{γ, ε}(g) ≤ d`. -/
def HasPromiseAbortDistDepth {m : Nat} (g : PromiseBool m) (μ : InputDist (Assignment m))
    (γ ε : ℝ) (d : Nat) : Prop :=
  ∃ t : AbortQueryDT m Bool, dtDepth t ≤ d ∧
    dtDistAbort t μ ≤ γ ∧ dtDistErrAbort t g.val μ ≤ ε

/-- Exact bridge between `HasPromiseAbortRandDepth` on `PromiseBool.ofTotal f` and
`BB19AbortMinimaxDirectSumCore.HasAbortRandDepth f`. -/
theorem hasPromiseAbortRandDepth_ofTotal_iff {m : Nat} (f : Assignment m → Bool)
    (γ ε : ℝ) (d : Nat) :
    HasPromiseAbortRandDepth (PromiseBool.ofTotal f) γ ε d ↔ HasAbortRandDepth f γ ε d := by
  constructor
  · rintro ⟨T, hd, hspec⟩
    exact ⟨T, hd, fun x => hspec x trivial⟩
  · rintro ⟨T, hd, hspec⟩
    exact ⟨T, hd, fun x _ => hspec x⟩

/-- Exact bridge between `HasPromiseAbortDistDepth` on `PromiseBool.ofTotal f` and
`BB19AbortMinimaxDirectSumCore.HasAbortDistDepth f`. -/
theorem hasPromiseAbortDistDepth_ofTotal_iff {m : Nat} (f : Assignment m → Bool)
    (μ : InputDist (Assignment m)) (γ ε : ℝ) (d : Nat) :
    HasPromiseAbortDistDepth (PromiseBool.ofTotal f) μ γ ε d ↔ HasAbortDistDepth f μ γ ε d :=
  Iff.rfl

/-- Exact bridge between `HasPromiseExpRandDT` on `PromiseBool.ofTotal f` and
`BB19ResilientPtrSeparationCore.HasAvgRandDT f`. -/
theorem hasPromiseExpRandDT_ofTotal_iff {m : Nat} (f : Assignment m → Bool) (ε c : ℝ) :
    HasPromiseExpRandDT (PromiseBool.ofTotal f) ε c ↔ HasAvgRandDT f ε c := by
  classical
  constructor
  · rintro ⟨T, hexp, herr⟩
    refine ⟨T, fun x => ?_, fun x => ?_⟩
    · have heq : T.fnErrProb f x = T.relErrProb (PromiseBool.ofTotal f).promiseRel x := by
        dsimp only [RandDT.fnErrProb, RandDT.relErrProb, PromiseBool.promiseRel, PromiseBool.ofTotal]
        exact T.expect_congr fun e _ => by by_cases h : e.2.eval x = f x <;> simp [h]
      rw [heq]; exact herr x trivial
    · rw [← randExpCost_eq_avgQueries]; exact hexp x trivial
  · rintro ⟨T, herr, havg⟩
    refine ⟨T, fun x _ => ?_, fun x _ => ?_⟩
    · rw [randExpCost_eq_avgQueries]; exact havg x
    · have heq : T.relErrProb (PromiseBool.ofTotal f).promiseRel x = T.fnErrProb f x := by
        dsimp only [RandDT.fnErrProb, RandDT.relErrProb, PromiseBool.promiseRel, PromiseBool.ofTotal]
        exact T.expect_congr fun e _ => by by_cases h : e.2.eval x = f x <;> simp [h]
      rw [heq]; exact herr x

private theorem abortInd_nonneg {m : Nat} {α : Type} (t : AbortQueryDT m α) (x : Assignment m) :
    0 ≤ abortInd t x := by
  dsimp only [abortInd]; split_ifs <;> norm_num

private theorem errInd_nonneg {m : Nat} {α : Type} (t : AbortQueryDT m α) (f : Assignment m → α)
    (x : Assignment m) : 0 ≤ errInd t f x := by
  dsimp only [errInd]; split_ifs <;> norm_num

private theorem inputDist_expect_const {ι : Type} [Fintype ι] (μ : InputDist ι) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  dsimp only [InputDist.expect]; rw [← Finset.sum_mul, μ.sum_one, one_mul]

private theorem inputDist_expect_add {ι : Type} [Fintype ι] (μ : InputDist ι) (g₁ g₂ : ι → ℝ) :
    μ.expect (fun x => g₁ x + g₂ x) = μ.expect g₁ + μ.expect g₂ := by
  dsimp only [InputDist.expect]; simp_rw [mul_add]; exact Finset.sum_add_distrib

private theorem inputDist_expect_const_mul {ι : Type} [Fintype ι] (μ : InputDist ι) (c : ℝ)
    (g : ι → ℝ) : μ.expect (fun x => c * g x) = c * μ.expect g := by
  dsimp only [InputDist.expect]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem inputDist_expect_le_expect {ι : Type} [Fintype ι] (μ : InputDist ι) {g₁ g₂ : ι → ℝ}
    (h : ∀ x, g₁ x ≤ g₂ x) : μ.expect g₁ ≤ μ.expect g₂ :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

private theorem inputDist_expect_nonneg {ι : Type} [Fintype ι] (μ : InputDist ι) {g : ι → ℝ}
    (h : ∀ x, 0 ≤ g x) : 0 ≤ μ.expect g := by
  rw [← inputDist_expect_const μ 0]; exact inputDist_expect_le_expect μ h

private theorem inputDist_eq_zero_of_expect_le_zero {ι : Type} [Fintype ι] (μ : InputDist ι)
    {g : ι → ℝ} (hg : ∀ x, 0 ≤ g x) (hle : μ.expect g ≤ 0) {x : ι} (hpx : 0 < μ.prob x) :
    g x = 0 := by
  have hterm : μ.prob x * g x ≤ μ.expect g := by
    dsimp only [InputDist.expect]
    exact Finset.single_le_sum (fun y _ => mul_nonneg (μ.nonneg y) (hg y)) (Finset.mem_univ x)
  have hn : μ.prob x * g x ≤ 0 := le_trans hterm hle
  have hp : 0 ≤ μ.prob x * g x := mul_nonneg (μ.nonneg x) (hg x)
  exact (mul_eq_zero.mp (le_antisymm hn hp)).resolve_left (ne_of_gt hpx)

private theorem finDist_expect_swap_inputDist {α ι : Type} [Fintype ι]
    (D : FinDist α) (μ : InputDist ι) (F : α → ι → ℝ) :
    D.expect (fun a => μ.expect (fun x => F a x)) =
      μ.expect (fun x => D.expect (fun a => F a x)) := by
  dsimp only [InputDist.expect]
  rw [D.expect_finset_sum]
  exact Finset.sum_congr rfl fun x _ => D.expect_const_mul (μ.prob x) (fun a => F a x)

private theorem dtDepth_map {m : Nat} {α β : Type} (h : α → β) :
    ∀ t : QueryDT (Fin m) Bool α, dtDepth (QueryDT.map h t) = dtDepth t
  | .leaf _ => rfl
  | .branch _ k => by
      dsimp only [QueryDT.map, dtDepth]
      rw [dtDepth_map h (k false), dtDepth_map h (k true)]

/-- The full-query tree achieves zero error and expected cost at most `m` on every `PromiseBool m`. -/
theorem hasPromiseExpRandDT_fullQueryDT {m : Nat} (g : PromiseBool m) {ε : ℝ} (hε : 0 ≤ ε) :
    HasPromiseExpRandDT g ε (m : ℝ) := by
  let t0 := fullQueryDT g.val
  refine ⟨FinDist.pure t0, fun z _ => ?_, fun z _ => ?_⟩
  · dsimp only [randExpCost]
    rw [FinDist.expect_pure, dtPathCost_eq_dtQueries]
    exact_mod_cast Nat.le_trans (dtQueries_le_dtDepth t0 z) (fullQueryDT_spec g.val).1
  · dsimp only [RandDT.relErrProb]
    rw [FinDist.expect_pure]
    have hok : g.promiseRel z (t0.eval z) := fun _ => (fullQueryDT_spec g.val).2 z
    simp [hok, hε]

/-- The full-query tree achieves `HasPromiseAbortRandDepth g γ ε m` for all `γ, ε ≥ 0`. -/
theorem hasPromiseAbortRandDepth_fullQueryDT {m : Nat} (g : PromiseBool m) {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) : HasPromiseAbortRandDepth g γ ε m := by
  let t0 : AbortQueryDT m Bool := QueryDT.map some (fullQueryDT g.val)
  refine ⟨FinDist.pure t0, AbortRandDT.depth_le_of_all _ m (fun e he => by
    simp only [FinDist.pure, List.mem_singleton] at he; rw [he]
    rw [dtDepth_map]; exact (fullQueryDT_spec g.val).1), fun x _ => ⟨?_, ?_⟩⟩
  · dsimp only [AbortRandDT.abortProb, abortInd, t0]
    rw [FinDist.expect_pure, QueryDT.map_eval]
    simp [hγ]
  · dsimp only [AbortRandDT.errProb, errInd, t0]
    rw [FinDist.expect_pure, QueryDT.map_eval]
    have hval := (fullQueryDT_spec g.val).2 x
    simp [hval, hε]

/-- The full-query tree achieves `HasPromiseAbortDistDepth g μ γ ε m` for all `μ` and `γ, ε ≥ 0`. -/
theorem hasPromiseAbortDistDepth_fullQueryDT {m : Nat} (g : PromiseBool m)
    (μ : InputDist (Assignment m)) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    HasPromiseAbortDistDepth g μ γ ε m := by
  let t0 : AbortQueryDT m Bool := QueryDT.map some (fullQueryDT g.val)
  refine ⟨t0, by rw [dtDepth_map]; exact (fullQueryDT_spec g.val).1, ?_, ?_⟩
  · dsimp only [dtDistAbort, abortInd, t0]
    have h0 : μ.expect (fun x => if (QueryDT.map some (fullQueryDT g.val)).eval x = none
        then (1 : ℝ) else 0) = μ.expect (fun _ => 0) :=
      Finset.sum_congr rfl fun x _ => by dsimp only; rw [QueryDT.map_eval]; simp
    rw [h0, inputDist_expect_const]; exact hγ
  · dsimp only [dtDistErrAbort]
    have herr0 : ∀ x : Assignment m, errInd t0 g.val x = 0 := fun x => by
      dsimp only [errInd, t0]
      rw [QueryDT.map_eval, (fullQueryDT_spec g.val).2 x]; simp
    have h0 : μ.expect (fun x => errInd t0 g.val x) = μ.expect (fun _ => 0) :=
      Finset.sum_congr rfl fun x _ => by dsimp only; rw [herr0 x]
    rw [h0, inputDist_expect_const]; exact hε

/-- Expected `ε`-error randomized query complexity `R̄_ε(g)` of a partial function `g`. -/
noncomputable def promiseExpQueryCost {m : Nat} (g : PromiseBool m) (ε : ℝ) : ℝ :=
  sInf { c : ℝ | 0 ≤ c ∧ HasPromiseExpRandDT g ε c }

/-- `R̄_ε(g)` is always nonnegative. -/
theorem promiseExpQueryCost_nonneg {m : Nat} (g : PromiseBool m) (ε : ℝ) :
    0 ≤ promiseExpQueryCost g ε := by
  dsimp only [promiseExpQueryCost]
  by_cases hne : ({ c : ℝ | 0 ≤ c ∧ HasPromiseExpRandDT g ε c }).Nonempty
  · exact le_csInf hne fun c hc => hc.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Upper bound criterion for `R̄_ε(g)`: any achievable nonnegative cost `c` upper-bounds `R̄_ε(g)`. -/
theorem promiseExpQueryCost_le_of_has {m : Nat} {g : PromiseBool m} {ε c : ℝ}
    (hc : 0 ≤ c) (h : HasPromiseExpRandDT g ε c) : promiseExpQueryCost g ε ≤ c :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hc, h⟩

/-- Every `η > 0` admits a randomized decision tree realizing `R̄_ε(g) + η`. -/
theorem exists_hasPromiseExpRandDT_lt {m : Nat} {g : PromiseBool m} {ε : ℝ}
    (hε : 0 ≤ ε) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 ≤ c ∧ c < promiseExpQueryCost g ε + η ∧ HasPromiseExpRandDT g ε c := by
  have hne : ({ c : ℝ | 0 ≤ c ∧ HasPromiseExpRandDT g ε c }).Nonempty :=
    ⟨(m : ℝ), Nat.cast_nonneg m, hasPromiseExpRandDT_fullQueryDT g hε⟩
  obtain ⟨c, ⟨hc0, hcHas⟩, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith :
    promiseExpQueryCost g ε < promiseExpQueryCost g ε + η)
  exact ⟨c, hc0, hlt, hcHas⟩

/-- Monotonicity of `R̄_ε(g)` in the error parameter: larger error allows smaller expected cost. -/
theorem promiseExpQueryCost_antitone {m : Nat} (g : PromiseBool m) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    promiseExpQueryCost g ε₂ ≤ promiseExpQueryCost g ε₁ := by
  have hne : ({ c : ℝ | 0 ≤ c ∧ HasPromiseExpRandDT g ε₁ c }).Nonempty :=
    ⟨(m : ℝ), Nat.cast_nonneg m, hasPromiseExpRandDT_fullQueryDT g hε₁⟩
  refine le_csInf hne fun c ⟨hc0, T, hexp, herr⟩ => ?_
  exact promiseExpQueryCost_le_of_has hc0 ⟨T, hexp, fun z hz => le_trans (herr z hz) hle⟩

/-- Any constant partial function (`¬ NonConstant g`) has `R̄_ε(g) = 0`. -/
theorem promiseExpQueryCost_eq_zero_of_not_nonConstant {m : Nat} {g : PromiseBool m} {ε : ℝ}
    (hε : 0 ≤ ε) (hconst : ¬ NonConstant g) : promiseExpQueryCost g ε = 0 := by
  refine le_antisymm ?_ (promiseExpQueryCost_nonneg g ε)
  have hex : ∃ b : Bool, ∀ z : Assignment m, g.dom z → g.val z = b := by
    by_cases h0 : ∃ x0 : Assignment m, g.dom x0 ∧ g.val x0 = false
    · refine ⟨false, fun z hz => ?_⟩
      cases hv : g.val z with
      | false => rfl
      | true => exact False.elim (hconst ⟨h0, ⟨z, hz, hv⟩⟩)
    · refine ⟨true, fun z hz => ?_⟩
      cases hv : g.val z with
      | false => exact False.elim (h0 ⟨z, hz, hv⟩)
      | true => rfl
  obtain ⟨b, hb⟩ := hex
  refine promiseExpQueryCost_le_of_has le_rfl ⟨FinDist.pure (.leaf b), fun z _ => ?_, fun z hz => ?_⟩
  · simp [randExpCost, dtPathCost]
  · dsimp only [RandDT.relErrProb]
    rw [FinDist.expect_pure]
    have hok : g.promiseRel z ((QueryDT.leaf b : QueryDT (Fin m) Bool Bool).eval z) :=
      fun _ => (hb z hz).symm
    simp only [hok, ↓reduceIte]
    exact hε

/-- Every non-constant partial function satisfies `1 - 2 * ε ≤ R̄_ε(g)` for all `ε ≥ 0`
(strictly positive whenever `ε < 1/2`). -/
theorem promiseExpQueryCost_ge_of_nonConstant {m : Nat} {g : PromiseBool m}
    (hnc : NonConstant g) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 2 * ε ≤ promiseExpQueryCost g ε := by
  classical
  obtain ⟨⟨x0, hx0_dom, hx0_val⟩, ⟨x1, hx1_dom, hx1_val⟩⟩ := hnc
  have hne : ({ c : ℝ | 0 ≤ c ∧ HasPromiseExpRandDT g ε c }).Nonempty :=
    ⟨(m : ℝ), Nat.cast_nonneg m, hasPromiseExpRandDT_fullQueryDT g hε⟩
  refine le_csInf hne fun c ⟨_, T, hexp, herr⟩ => ?_
  have hsum : 1 ≤ randExpCost T x0 + T.relErrProb g.promiseRel x0 +
      T.relErrProb g.promiseRel x1 := by
    rw [← T.expect_const 1]
    dsimp only [randExpCost, RandDT.relErrProb]
    rw [← finDist_expect_add, ← finDist_expect_add]
    refine T.expect_le_expect fun e _ => ?_
    cases ht : e.2 with
    | leaf b =>
        simp only [dtPathCost, Nat.cast_zero, zero_add]
        cases b
        · have h1 : ¬ g.promiseRel x1 false := fun hr => by
            have := hr hx1_dom; rw [hx1_val] at this; cases this
          have hnn : (0 : ℝ) ≤ if g.promiseRel x0 false then 0 else 1 := by split_ifs <;> norm_num
          change 1 ≤ (if g.promiseRel x0 false then (0 : ℝ) else 1) +
            (if g.promiseRel x1 false then 0 else 1)
          simp only [h1, ↓reduceIte]; linarith
        · have h0 : ¬ g.promiseRel x0 true := fun hr => by
            have := hr hx0_dom; rw [hx0_val] at this; cases this
          have hnn : (0 : ℝ) ≤ if g.promiseRel x1 true then 0 else 1 := by split_ifs <;> norm_num
          change 1 ≤ (if g.promiseRel x0 true then (0 : ℝ) else 1) +
            (if g.promiseRel x1 true then 0 else 1)
          simp only [h0, ↓reduceIte]; linarith
    | branch v k =>
        have hq : (1 : ℝ) ≤ (dtPathCost (.branch v k) x0 : ℝ) := by
          dsimp only [dtPathCost]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (dtPathCost (k (x0 v)) x0)]
        have hnn0 : (0 : ℝ) ≤ if g.promiseRel x0 ((QueryDT.branch v k).eval x0) then 0 else 1 := by
          split_ifs <;> norm_num
        have hnn1 : (0 : ℝ) ≤ if g.promiseRel x1 ((QueryDT.branch v k).eval x1) then 0 else 1 := by
          split_ifs <;> norm_num
        linarith
  have h1 := hexp x0 hx0_dom
  have h2 := herr x0 hx0_dom
  have h3 := herr x1 hx1_dom
  linarith

/-- Minimum worst-case depth `R_{γ, ε}(g)` of a promise aborting randomized tree. -/
noncomputable def promiseAbortRandDepth {m : Nat} (g : PromiseBool m) (γ ε : ℝ) : Nat := by
  classical
  exact if h : ∃ d : Nat, HasPromiseAbortRandDepth g γ ε d then Nat.find h else 0

/-- `promiseAbortRandDepth g γ ε` is achieved whenever `γ, ε ≥ 0`. -/
theorem promiseAbortRandDepth_spec {m : Nat} (g : PromiseBool m) {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    HasPromiseAbortRandDepth g γ ε (promiseAbortRandDepth g γ ε) := by
  classical
  have hex : ∃ d : Nat, HasPromiseAbortRandDepth g γ ε d :=
    ⟨m, hasPromiseAbortRandDepth_fullQueryDT g hγ hε⟩
  dsimp only [promiseAbortRandDepth]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Minimality of `promiseAbortRandDepth g γ ε`. -/
theorem promiseAbortRandDepth_le {m : Nat} {g : PromiseBool m} {γ ε : ℝ} {d : Nat}
    (h : HasPromiseAbortRandDepth g γ ε d) : promiseAbortRandDepth g γ ε ≤ d := by
  classical
  have hex : ∃ k : Nat, HasPromiseAbortRandDepth g γ ε k := ⟨d, h⟩
  dsimp only [promiseAbortRandDepth]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex h

/-- Minimum depth `D^μ_{γ, ε}(g)` of a deterministic aborting tree under distribution `μ`. -/
noncomputable def promiseAbortDistDepth {m : Nat} (g : PromiseBool m)
    (μ : InputDist (Assignment m)) (γ ε : ℝ) : Nat := by
  classical
  exact if h : ∃ d : Nat, HasPromiseAbortDistDepth g μ γ ε d then Nat.find h else 0

/-- `promiseAbortDistDepth g μ γ ε` is achieved whenever `γ, ε ≥ 0`. -/
theorem promiseAbortDistDepth_spec {m : Nat} (g : PromiseBool m)
    (μ : InputDist (Assignment m)) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    HasPromiseAbortDistDepth g μ γ ε (promiseAbortDistDepth g μ γ ε) := by
  classical
  have hex : ∃ d : Nat, HasPromiseAbortDistDepth g μ γ ε d :=
    ⟨m, hasPromiseAbortDistDepth_fullQueryDT g μ hγ hε⟩
  dsimp only [promiseAbortDistDepth]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Minimality of `promiseAbortDistDepth g μ γ ε`. -/
theorem promiseAbortDistDepth_le {m : Nat} {g : PromiseBool m}
    {μ : InputDist (Assignment m)} {γ ε : ℝ} {d : Nat}
    (h : HasPromiseAbortDistDepth g μ γ ε d) : promiseAbortDistDepth g μ γ ε ≤ d := by
  classical
  have hex : ∃ k : Nat, HasPromiseAbortDistDepth g μ γ ε k := ⟨d, h⟩
  dsimp only [promiseAbortDistDepth]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex h

/-- `promiseAbortDistDepth g μ γ ε ≤ m` for all `μ` and `γ, ε ≥ 0`. -/
theorem promiseAbortDistDepth_le_dim {m : Nat} (g : PromiseBool m)
    (μ : InputDist (Assignment m)) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    promiseAbortDistDepth g μ γ ε ≤ m :=
  promiseAbortDistDepth_le (hasPromiseAbortDistDepth_fullQueryDT g μ hγ hε)

/-- Monotonicity of `promiseAbortDistDepth` in abort and error budgets: relaxing `(γ, ε)` can only
decrease the minimum depth. -/
theorem promiseAbortDistDepth_antitone {m : Nat} (g : PromiseBool m)
    (μ : InputDist (Assignment m)) {γ₁ γ₂ ε₁ ε₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hε₁ : 0 ≤ ε₁) (hγ : γ₁ ≤ γ₂) (hε : ε₁ ≤ ε₂) :
    promiseAbortDistDepth g μ γ₂ ε₂ ≤ promiseAbortDistDepth g μ γ₁ ε₁ := by
  obtain ⟨t, htd, hta, hte⟩ := promiseAbortDistDepth_spec g μ hγ₁ hε₁
  exact promiseAbortDistDepth_le ⟨t, htd, le_trans hta hγ, le_trans hte hε⟩

/-- Dirac point mass on `x₀ : Assignment m`. -/
noncomputable def diracInputDist {m : Nat} (x₀ : Assignment m) : InputDist (Assignment m) where
  prob x := by classical exact if x = x₀ then 1 else 0
  nonneg x := by classical split_ifs <;> norm_num
  sum_one := by classical simp

/-- Existence of a `g.dom`-supported distribution maximizing `promiseAbortDistDepth g μ γ ε`. -/
theorem exists_max_promiseAbortDistDepth {m : Nat} {g : PromiseBool m}
    (hdom : DomNonempty g) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    ∃ μ : InputDist (Assignment m), DomSupported g μ ∧
      ∀ ν : InputDist (Assignment m), DomSupported g ν →
        promiseAbortDistDepth g ν γ ε ≤ promiseAbortDistDepth g μ γ ε := by
  classical
  let S : Finset Nat := (Finset.range (m + 1)).filter fun d =>
    ∃ μ : InputDist (Assignment m), DomSupported g μ ∧ promiseAbortDistDepth g μ γ ε = d
  obtain ⟨x₀, hx₀⟩ := hdom
  let μ₀ := diracInputDist x₀
  have hμ₀ : DomSupported g μ₀ := fun x hx => by
    dsimp only [μ₀, diracInputDist]
    split_ifs with heq
    · subst heq; exact absurd hx₀ hx
    · rfl
  have hS_ne : S.Nonempty := by
    refine ⟨promiseAbortDistDepth g μ₀ γ ε, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      ⟨μ₀, hμ₀, rfl⟩⟩⟩
    exact Nat.lt_succ_of_le (promiseAbortDistDepth_le_dim g μ₀ hγ hε)
  let dMax := S.max' hS_ne
  obtain ⟨μ, hμ_supp, hμ_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  refine ⟨μ, hμ_supp, fun ν hν_supp => ?_⟩
  rw [hμ_eq]
  have hmem : promiseAbortDistDepth g ν γ ε ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (promiseAbortDistDepth_le_dim g ν hγ hε)), ⟨ν, hν_supp, rfl⟩⟩
  exact Finset.le_max' S _ hmem

/-! ## Section 2: Lemma 8 (`γ · R_{γ, ε}(g) ≤ R̄_ε(g) ≤ (1 / (1 - γ)) · R_{γ, (1 - γ)ε}(g)`) -/

private theorem truncateAbortDT_depth_le' {m : Nat} {α : Type} :
    ∀ (B : Nat) (t : QueryDT (Fin m) Bool α), dtDepth (truncateAbortDT B t) ≤ B
  | B, .leaf _ => by cases B <;> simp [truncateAbortDT, dtDepth]
  | 0, .branch _ _ => Nat.le_refl 0
  | B + 1, .branch _ k => by
      dsimp only [truncateAbortDT, dtDepth]
      have h0 := truncateAbortDT_depth_le' B (k false)
      have h1 := truncateAbortDT_depth_le' B (k true)
      omega

private theorem truncateAbortDT_eval_spec' {m : Nat} {α : Type} :
    ∀ (B : Nat) (t : QueryDT (Fin m) Bool α) (x : Assignment m),
      (dtQueries t x ≤ B → (truncateAbortDT B t).eval x = some (t.eval x)) ∧
      (B < dtQueries t x → (truncateAbortDT B t).eval x = none)
  | B, .leaf a, x => by
      cases B <;> simp [truncateAbortDT, QueryDT.eval, dtQueries, genQueries]
  | 0, .branch _ _, _ => ⟨fun h => by simp [dtQueries, genQueries] at h, fun _ => rfl⟩
  | B + 1, .branch v k, x => by
      have ih := truncateAbortDT_eval_spec' B (k (x v)) x
      dsimp only [truncateAbortDT, QueryDT.eval, dtQueries, genQueries] at ih ⊢
      exact ⟨fun h => ih.1 (by omega), fun h => ih.2 (by omega)⟩

/-- **Lemma 8 (Part 1, Markov Truncation on `PromiseBool`):**
Any `HasPromiseExpRandDT g ε c` algorithm truncates at depth `⌊c / γ⌋` to a promise aborting tree
with abort probability `≤ γ` and error `≤ ε`. -/
theorem lemma8_avg_to_abort {m : Nat} {g : PromiseBool m} {ε c γ : ℝ}
    (hγ : 0 < γ) (h : HasPromiseExpRandDT g ε c) :
    HasPromiseAbortRandDepth g γ ε (Nat.floor (c / γ)) := by
  classical
  obtain ⟨T, hexp, herr⟩ := h
  let B := Nat.floor (c / γ)
  let T' : AbortRandDT m Bool := T.map (truncateAbortDT B)
  refine ⟨T', AbortRandDT.depth_le_of_all T' B fun e he => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he; exact truncateAbortDT_depth_le' B e₀.2
  · dsimp only [AbortRandDT.abortProb, T']; rw [FinDist.expect_map]
    have hB_pos : (0 : ℝ) < ((B + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
    have hlt : c / γ < ((B + 1 : Nat) : ℝ) := by
      simpa [B, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (c / γ)
    have hc_lt : c < γ * ((B + 1 : Nat) : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hγ).mp hlt
    have hmarkov : ((B + 1 : Nat) : ℝ) *
          T.expect (fun t => abortInd (truncateAbortDT B t) x) ≤ randExpCost T x := by
      rw [← T.expect_const_mul, randExpCost_eq_avgQueries]
      dsimp only [RandDT.avgQueries, GenRandDT.avgQueries]
      refine T.expect_le_expect fun e _ => ?_
      dsimp only [abortInd]
      by_cases hgt : B < dtQueries e.2 x
      · rw [(truncateAbortDT_eval_spec' B e.2 x).2 hgt]; simp only [↓reduceIte, mul_one]
        exact_mod_cast hgt
      · have hle : dtQueries e.2 x ≤ B := Nat.le_of_not_gt hgt
        rw [(truncateAbortDT_eval_spec' B e.2 x).1 hle]
        simp only [Option.some_ne_none, ↓reduceIte, mul_zero, Nat.cast_nonneg]
    have h1 : ((B + 1 : Nat) : ℝ) * T.expect (fun t => abortInd (truncateAbortDT B t) x) ≤
        ((B + 1 : Nat) : ℝ) * γ := le_trans hmarkov (le_trans (hexp x hx) (by linarith))
    exact le_of_mul_le_mul_left h1 hB_pos
  · dsimp only [AbortRandDT.errProb, T']; rw [FinDist.expect_map]
    refine le_trans (T.expect_le_expect fun e _ => ?_) (herr x hx)
    dsimp only [errInd]
    by_cases hle : dtQueries e.2 x ≤ B
    · rw [(truncateAbortDT_eval_spec' B e.2 x).1 hle]
      by_cases hval : e.2.eval x = g.val x
      · simp [hval, PromiseBool.promiseRel, hx]
      · have hpr : ¬ g.promiseRel x (e.2.eval x) := fun hr => hval (hr hx)
        simp [hval, hpr]
    · rw [(truncateAbortDT_eval_spec' B e.2 x).2 (Nat.lt_of_not_ge hle)]
      simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte]
      split_ifs <;> norm_num

private theorem seqDT_eval_eq' {m : Nat} {α β : Type} :
    ∀ (t : QueryDT (Fin m) Bool α) (cont : α → QueryDT (Fin m) Bool β) (x : Assignment m),
      (seqDT t cont).eval x = (cont (t.eval x)).eval x
  | .leaf _, _, _ => rfl
  | .branch _ k, cont, x => seqDT_eval_eq' (k (x _)) cont x

private theorem seqDT_dtQueries_eq' {m : Nat} {α β : Type} :
    ∀ (t : QueryDT (Fin m) Bool α) (cont : α → QueryDT (Fin m) Bool β) (x : Assignment m),
      dtQueries (seqDT t cont) x = dtQueries t x + dtQueries (cont (t.eval x)) x
  | .leaf _, _, _ => by simp [seqDT, dtQueries, genQueries, QueryDT.eval]
  | .branch v k, cont, x => by
      dsimp only [seqDT, dtQueries, genQueries, QueryDT.eval]
      have h := seqDT_dtQueries_eq' (k (x v)) cont x; dsimp only [dtQueries] at h; omega

private theorem retryAbortTree_cons_eval' {m : Nat} {α : Type} (fb : QueryDT (Fin m) Bool α)
    (t : AbortQueryDT m α) (ts : List (AbortQueryDT m α)) (x : Assignment m) :
    (retryAbortTree fb (t :: ts)).eval x =
      (t.eval x).elim ((retryAbortTree fb ts).eval x) id := by
  dsimp only [retryAbortTree]; rw [seqDT_eval_eq']; cases t.eval x <;> rfl

private theorem retryAbortTree_cons_dtQueries' {m : Nat} {α : Type} (fb : QueryDT (Fin m) Bool α)
    (t : AbortQueryDT m α) (ts : List (AbortQueryDT m α)) (x : Assignment m) :
    dtQueries (retryAbortTree fb (t :: ts)) x =
      dtQueries t x + (t.eval x).elim (dtQueries (retryAbortTree fb ts) x) (fun _ => 0) := by
  dsimp only [retryAbortTree]; rw [seqDT_dtQueries_eq']
  cases t.eval x <;> simp [dtQueries, genQueries]

private theorem retryAbortTree_eval_iidList_point {m : Nat} (T : AbortRandDT m Bool)
    {g : PromiseBool m} {γ ε : ℝ} (hε0 : 0 ≤ ε)
    {x : Assignment m} (hpa : T.abortProb x ≤ γ) (hpe : T.errProb g.val x ≤ (1 - γ) * ε)
    (fb : QueryDT (Fin m) Bool Bool) (hfb : fb.eval x = g.val x) :
    ∀ M : Nat,
      (FinDist.iidList M T).expect (fun ts =>
        if (retryAbortTree fb ts).eval x = g.val x then (0 : ℝ) else 1) ≤ ε := by
  intro M
  induction M with
  | zero =>
      simp only [FinDist.iidList, FinDist.expect_pure, retryAbortTree, hfb, ↓reduceIte]; exact hε0
  | succ M ih =>
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hstep : ∀ t : AbortQueryDT m Bool, (FinDist.iidList M T).expect (fun ts =>
            if (retryAbortTree fb (t :: ts)).eval x = g.val x then (0 : ℝ) else 1) ≤
          errInd t g.val x + abortInd t x * ε := fun t => by
        dsimp only [errInd, abortInd]
        cases hte : t.eval x with
        | none =>
            have hrew : (FinDist.iidList M T).expect (fun ts =>
                  if (retryAbortTree fb (t :: ts)).eval x = g.val x then (0 : ℝ) else 1) =
                (FinDist.iidList M T).expect (fun ts =>
                  if (retryAbortTree fb ts).eval x = g.val x then (0 : ℝ) else 1) :=
              (FinDist.iidList M T).expect_congr fun _ _ => by simp [retryAbortTree_cons_eval', hte]
            rw [hrew]; simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, zero_add,
              one_mul]; exact ih
        | some v =>
            have hrew : (FinDist.iidList M T).expect (fun ts =>
                  if (retryAbortTree fb (t :: ts)).eval x = g.val x then (0 : ℝ) else 1) =
                (FinDist.iidList M T).expect (fun _ =>
                  if v = g.val x then (0 : ℝ) else 1) :=
              (FinDist.iidList M T).expect_congr fun _ _ => by simp [retryAbortTree_cons_eval', hte]
            rw [hrew, (FinDist.iidList M T).expect_const]
            simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, ↓reduceIte, zero_mul,
              add_zero]
            split_ifs <;> norm_num
      have h1 : T.expect (fun t => (FinDist.iidList M T).expect fun ts =>
            if (retryAbortTree fb (t :: ts)).eval x = g.val x then (0 : ℝ) else 1) ≤
          T.expect (fun t => errInd t g.val x + abortInd t x * ε) :=
        T.expect_le_expect fun et _ => hstep et.2
      have hlin : T.expect (fun t => errInd t g.val x + abortInd t x * ε) =
          T.errProb g.val x + T.abortProb x * ε := by
        rw [finDist_expect_add]; congr 1
        have hmul : T.expect (fun t => abortInd t x * ε) = ε * T.abortProb x := by
          dsimp only [AbortRandDT.abortProb]; rw [← T.expect_const_mul]
          exact T.expect_congr fun _ _ => mul_comm _ _
        rw [hmul, mul_comm]
      have hpa_mul : T.abortProb x * ε ≤ γ * ε := mul_le_mul_of_nonneg_right hpa hε0
      linarith

private theorem retryAbortTree_queries_iidList_point {m : Nat} (T : AbortRandDT m Bool)
    {d : Nat} (hdep : T.depth ≤ d) {γ : ℝ} (hγ0 : 0 ≤ γ)
    {x : Assignment m} (hab : T.abortProb x ≤ γ) (fb : QueryDT (Fin m) Bool Bool) :
    ∀ M : Nat,
      (FinDist.iidList M T).expect (fun ts => (dtQueries (retryAbortTree fb ts) x : ℝ)) ≤
        (d : ℝ) * (∑ r ∈ Finset.range M, γ ^ r) + γ ^ M * (dtQueries fb x : ℝ) := by
  intro M
  induction M with
  | zero => simp [FinDist.iidList, retryAbortTree]
  | succ M ih =>
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      let qPrev := (FinDist.iidList M T).expect fun ts => (dtQueries (retryAbortTree fb ts) x : ℝ)
      have hqPrev_nn : 0 ≤ qPrev :=
        calc (0 : ℝ) = (FinDist.iidList M T).expect (fun _ => 0) :=
              ((FinDist.iidList M T).expect_const 0).symm
          _ ≤ _ := (FinDist.iidList M T).expect_le_expect fun _ _ => Nat.cast_nonneg _
      have hstep : ∀ t : AbortQueryDT m Bool, (FinDist.iidList M T).expect (fun ts =>
            (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
          (dtQueries t x : ℝ) + abortInd t x * qPrev := fun t => by
        dsimp only [abortInd]
        cases hte : t.eval x with
        | none =>
            have hrew : (FinDist.iidList M T).expect (fun ts =>
                  (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
                (FinDist.iidList M T).expect (fun ts =>
                  (dtQueries t x : ℝ) + (dtQueries (retryAbortTree fb ts) x : ℝ)) :=
              (FinDist.iidList M T).expect_congr fun _ _ => by
                rw [retryAbortTree_cons_dtQueries', hte]; push_cast; rfl
            rw [hrew, finDist_expect_add, (FinDist.iidList M T).expect_const]; simp [qPrev]
        | some _ =>
            have hrew : (FinDist.iidList M T).expect (fun ts =>
                  (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
                (FinDist.iidList M T).expect (fun _ => (dtQueries t x : ℝ)) :=
              (FinDist.iidList M T).expect_congr fun _ _ => by
                rw [retryAbortTree_cons_dtQueries', hte]; simp
            rw [hrew, (FinDist.iidList M T).expect_const]; simp
      have hrew_t : T.expect (fun t => (FinDist.iidList M T).expect fun ts =>
            (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
          T.expect (fun t => (dtQueries t x : ℝ)) + T.abortProb x * qPrev := by
        have hcon : T.expect (fun t => (FinDist.iidList M T).expect fun ts =>
              (dtQueries (retryAbortTree fb (t :: ts)) x : ℝ)) =
            T.expect (fun t => (dtQueries t x : ℝ) + abortInd t x * qPrev) :=
          T.expect_congr fun et _ => hstep et.2
        rw [hcon, finDist_expect_add]; congr 1
        have hmul : T.expect (fun t => abortInd t x * qPrev) = qPrev * T.abortProb x := by
          dsimp only [AbortRandDT.abortProb]; rw [← T.expect_const_mul]
          exact T.expect_congr fun _ _ => mul_comm _ _
        rw [hmul, mul_comm]
      rw [hrew_t]
      have hTq_le : T.expect (fun t => (dtQueries t x : ℝ)) ≤ d := by
        rw [← T.expect_const (d : ℝ)]
        exact T.expect_le_expect fun e he => by
          exact_mod_cast Nat.le_trans (dtQueries_le_dtDepth e.2 x)
            (Nat.le_trans (T.dtDepth_le_depth e he) hdep)
      have h1 : T.abortProb x * qPrev ≤ γ * qPrev := mul_le_mul_of_nonneg_right hab hqPrev_nn
      have h2 : γ * qPrev ≤ γ * ((d : ℝ) * (∑ r ∈ Finset.range M, γ ^ r) +
          γ ^ M * (dtQueries fb x : ℝ)) := mul_le_mul_of_nonneg_left ih hγ0
      have hgeom : (d : ℝ) + γ * ((d : ℝ) * (∑ r ∈ Finset.range M, γ ^ r) +
            γ ^ M * (dtQueries fb x : ℝ)) =
          (d : ℝ) * (∑ r ∈ Finset.range (M + 1), γ ^ r) + γ ^ (M + 1) * (dtQueries fb x : ℝ) := by
        rw [Finset.sum_range_succ']
        have hsub : ∑ r ∈ Finset.range M, γ ^ (r + 1) = γ * ∑ r ∈ Finset.range M, γ ^ r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [pow_succ']
        rw [hsub, pow_zero, pow_succ']; ring
      linarith

private theorem geom_sum_le_inv_sub' {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (M : Nat) :
    ∑ r ∈ Finset.range M, γ ^ r ≤ 1 / (1 - γ) := by
  have h1m : 0 < 1 - γ := by linarith
  have hsum : ∀ N : Nat, (∑ x ∈ Finset.range N, γ ^ x) * (1 - γ) = 1 - γ ^ N := fun N => by
    induction N with
    | zero => simp
    | succ k ihk => rw [Finset.sum_range_succ, add_mul, ihk]; ring
  rw [le_div_iff₀ h1m, hsum M]; linarith [pow_nonneg hγ0 M]

/-- **Lemma 8 (Part 2, Retry Compiler on `PromiseBool`):**
Any promise aborting algorithm of worst-case depth `d`, abort probability `≤ γ < 1`, and error
probability `≤ (1 - γ) * ε` yields an expected-cost randomized tree for `g` with error `≤ ε` and
expected cost at most `d / (1 - γ) + η` for every `η > 0`. -/
theorem lemma8_abort_to_avg {m : Nat} {g : PromiseBool m} {γ ε : ℝ} {d : Nat}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε0 : 0 ≤ ε)
    (h : HasPromiseAbortRandDepth g γ ((1 - γ) * ε) d) {η : ℝ} (hη : 0 < η) :
    HasPromiseExpRandDT g ε ((d : ℝ) / (1 - γ) + η) := by
  classical
  obtain ⟨T, hdep, hspec⟩ := h
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hη hm1) hγ1
  have hM_mul : γ ^ M * ((m : ℝ) + 1) < η := (lt_div_iff₀ hm1).mp hM
  let fb := fullQueryDT g.val
  let T' : RandDT m Bool := (FinDist.iidList M T).map (retryAbortTree fb)
  refine ⟨T', fun x hx => ?_, fun x hx => ?_⟩
  · rw [randExpCost_eq_avgQueries]
    dsimp only [RandDT.avgQueries, GenRandDT.avgQueries, T']
    rw [FinDist.expect_map]
    have hq := retryAbortTree_queries_iidList_point T hdep hγ0 (hspec x hx).1 fb M
    have hfb_le : dtQueries fb x ≤ m :=
      Nat.le_trans (dtQueries_le_dtDepth fb x) (fullQueryDT_spec g.val).1
    have hfb_r : (dtQueries fb x : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hfb_le
    have hpow_le : γ ^ M * (dtQueries fb x : ℝ) ≤ η :=
      le_trans (mul_le_mul_of_nonneg_left hfb_r (pow_nonneg hγ0 M)) (le_of_lt hM_mul)
    have hgeom := mul_le_mul_of_nonneg_left (geom_sum_le_inv_sub' hγ0 hγ1 M) (Nat.cast_nonneg d)
    rw [mul_one_div] at hgeom
    linarith
  · dsimp only [RandDT.relErrProb, T']
    rw [FinDist.expect_map]
    have hres := retryAbortTree_eval_iidList_point T hε0 (hspec x hx).1 (hspec x hx).2 fb
      ((fullQueryDT_spec g.val).2 x) M
    refine le_trans (FinDist.expect_le_expect _ fun e _ => ?_) hres
    by_cases hc : (retryAbortTree fb e.2).eval x = g.val x
    · simp [hc, PromiseBool.promiseRel]
    · have hpr : ¬ g.promiseRel x ((retryAbortTree fb e.2).eval x) := fun hr => hc (hr hx)
      simp [hc, hpr]

/-- **Lemma 8 (Exact Quantitative Form, GM21 §4.1):**
For every `g : PromiseBool m`, `γ ∈ (0, 1)`, and `0 ≤ ε`:
`γ · R_{γ, ε}(g) ≤ R̄_ε(g) ≤ (1 / (1 - γ)) · R_{γ, (1 - γ) ε}(g)`. -/
theorem lemma8_promise_abort_vs_exp {m : Nat} (g : PromiseBool m) {γ ε : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 ≤ ε) :
    γ * (promiseAbortRandDepth g γ ε : ℝ) ≤ promiseExpQueryCost g ε ∧
    promiseExpQueryCost g ε ≤
      (promiseAbortRandDepth g γ ((1 - γ) * ε) : ℝ) / (1 - γ) := by
  constructor
  · have hne : ({ c : ℝ | 0 ≤ c ∧ HasPromiseExpRandDT g ε c }).Nonempty :=
      ⟨(m : ℝ), Nat.cast_nonneg m, hasPromiseExpRandDT_fullQueryDT g hε0⟩
    refine le_csInf hne fun c ⟨hc0, hcHas⟩ => ?_
    have hle_nat : promiseAbortRandDepth g γ ε ≤ Nat.floor (c / γ) :=
      promiseAbortRandDepth_le (lemma8_avg_to_abort hγ0 hcHas)
    have hle_r : (promiseAbortRandDepth g γ ε : ℝ) ≤ c / γ :=
      le_trans (Nat.cast_le.mpr hle_nat) (Nat.floor_le (div_nonneg hc0 (le_of_lt hγ0)))
    exact (le_div_iff₀' hγ0).mp hle_r
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have h1m : 0 ≤ 1 - γ := by linarith
    have hab := promiseAbortRandDepth_spec g (le_of_lt hγ0) (mul_nonneg h1m hε0)
    have havg := lemma8_abort_to_avg (le_of_lt hγ0) hγ1 hε0 hab hη
    have hnn : 0 ≤ (promiseAbortRandDepth g γ ((1 - γ) * ε) : ℝ) / (1 - γ) + η := by
      have h1m_pos : 0 < 1 - γ := by linarith
      positivity
    exact promiseExpQueryCost_le_of_has hnn havg

/-! ## Section 3: Promise Yao Minimax via `farkas_cone_dichotomy` & Lemma 9 -/

private theorem list_sum_le_of_le' {α : Type} (L : List (ℝ × α)) (f g : α → ℝ)
    (hnn : ∀ e ∈ L, 0 ≤ e.1) (hle : ∀ e ∈ L, 0 < e.1 → f e.2 ≤ g e.2) :
    (L.map fun e => e.1 * f e.2).sum ≤ (L.map fun e => e.1 * g e.2).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha_nn : 0 ≤ a.1 := hnn a List.mem_cons_self
      have h1 : a.1 * f a.2 ≤ a.1 * g a.2 := by
        rcases eq_or_lt_of_le ha_nn with ha0 | hapos
        · rw [← ha0]; norm_num
        · exact mul_le_mul_of_nonneg_left (hle a List.mem_cons_self hapos) ha_nn
      exact add_le_add h1 (ih (fun e he => hnn e (List.mem_cons_of_mem a he))
        fun e he => hle e (List.mem_cons_of_mem a he))

private theorem list_sum_lt_of_le_of_lt' {α : Type} (L : List (ℝ × α)) (f g : α → ℝ)
    (hnn : ∀ e ∈ L, 0 ≤ e.1) (hle : ∀ e ∈ L, 0 < e.1 → f e.2 ≤ g e.2)
    {e₀ : ℝ × α} (he₀ : e₀ ∈ L) (hw₀ : 0 < e₀.1) (hlt₀ : f e₀.2 < g e₀.2) :
    (L.map fun e => e.1 * f e.2).sum < (L.map fun e => e.1 * g e.2).sum := by
  induction L with
  | nil => cases he₀
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hrest_nn : ∀ e ∈ rest, 0 ≤ e.1 := fun e he => hnn e (List.mem_cons_of_mem a he)
      have hrest_le : ∀ e ∈ rest, 0 < e.1 → f e.2 ≤ g e.2 :=
        fun e he => hle e (List.mem_cons_of_mem a he)
      rcases List.mem_cons.mp he₀ with rfl | hmem
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt₀ hw₀)
          (list_sum_le_of_le' rest f g hrest_nn hrest_le)
      · have ha_nn : 0 ≤ a.1 := hnn a List.mem_cons_self
        have h1 : a.1 * f a.2 ≤ a.1 * g a.2 := by
          rcases eq_or_lt_of_le ha_nn with ha0 | hapos
          · rw [← ha0]; norm_num
          · exact mul_le_mul_of_nonneg_left (hle a List.mem_cons_self hapos) ha_nn
        exact add_lt_add_of_le_of_lt h1 (ih hrest_nn hrest_le hmem)

private theorem exists_pos_weight_lt_of_expect_lt' {α : Type} (D : FinDist α) {g : α → ℝ}
    {c : ℝ} (hlt : D.expect g < c) : ∃ e ∈ D.entries, 0 < e.1 ∧ g e.2 < c := by
  by_contra hnone; push Not at hnone
  have hge : D.expect (fun _ => c) ≤ D.expect g :=
    list_sum_le_of_le' D.entries (fun _ => c) g D.nonneg hnone
  rw [D.expect_const] at hge; linarith

private theorem finDist_eq_zero_of_expect_le_zero' {α : Type} (D : FinDist α) {g : α → ℝ}
    (hg : ∀ a, 0 ≤ g a) (hle : D.expect g ≤ 0) {e : ℝ × α} (he : e ∈ D.entries) (hw : 0 < e.1) :
    g e.2 = 0 := by
  by_contra hne
  have hpos : 0 < g e.2 := lt_of_le_of_ne (hg e.2) (Ne.symm hne)
  have hlt : D.expect (fun _ => (0 : ℝ)) < D.expect g :=
    list_sum_lt_of_le_of_lt' D.entries (fun _ => 0) g D.nonneg (fun x _ _ => hg x.2) he hw hpos
  rw [D.expect_const] at hlt; linarith

private theorem markov_exceed_lt' {α : Type} (D : FinDist α) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    {μ_ub w : ℝ} (hw : 0 < w) (hμ : 0 ≤ μ_ub) (hE : D.expect p ≤ μ_ub) :
    D.expect (fun a => if μ_ub / w < p a then (1 : ℝ) else 0) < w := by
  by_cases hex : ∃ e ∈ D.entries, 0 < e.1 ∧ μ_ub / w < p e.2
  · obtain ⟨e₀, he₀, hw₀, hgt₀⟩ := hex
    rcases eq_or_lt_of_le hμ with rfl | hμpos
    · have hz := finDist_eq_zero_of_expect_le_zero' D hp hE he₀ hw₀
      simp only [zero_div, hz, lt_self_iff_false] at hgt₀
    · have hlt_exp : D.expect (fun a => (μ_ub / w) * (if μ_ub / w < p a then (1 : ℝ) else 0)) <
          D.expect p :=
        list_sum_lt_of_le_of_lt' D.entries
          (fun a => (μ_ub / w) * (if μ_ub / w < p a then 1 else 0)) p D.nonneg
          (fun e _ _ => by
            split_ifs with h
            · rw [mul_one]; exact le_of_lt h
            · rw [mul_zero]; exact hp e.2)
          he₀ hw₀ (by simp [hgt₀])
      rw [D.expect_const_mul] at hlt_exp
      have hmul : (μ_ub / w) * D.expect (fun a => if μ_ub / w < p a then (1 : ℝ) else 0) <
          (μ_ub / w) * w := by
        rw [div_mul_cancel₀ μ_ub (ne_of_gt hw)]; exact lt_of_lt_of_le hlt_exp hE
      exact lt_of_mul_lt_mul_left hmul (div_nonneg (le_of_lt hμpos) (le_of_lt hw))
  · push Not at hex
    have hz : D.expect (fun a => if μ_ub / w < p a then (1 : ℝ) else 0) ≤
        D.expect (fun _ => 0) :=
      list_sum_le_of_le' D.entries (fun a => if μ_ub / w < p a then (1 : ℝ) else 0) (fun _ => 0)
        D.nonneg fun e he hpos => by
          have hnot := hex e he hpos
          simp [not_lt.mpr hnot]
    rw [D.expect_const] at hz
    linarith

private noncomputable def domList {m : Nat} (g : PromiseBool m) : List (Assignment m) := by
  classical
  exact (allAssignments m).filter fun x => decide (g.dom x)

private theorem mem_domList {m : Nat} (g : PromiseBool m) (x : Assignment m) :
    x ∈ domList g ↔ g.dom x := by
  classical
  simp [domList, mem_allAssignments_cube]

private theorem domList_nodup {m : Nat} (g : PromiseBool m) : (domList g).Nodup := by
  classical
  exact (allAssignments_nodup_cube m).filter _

private theorem domList_pos {m : Nat} {g : PromiseBool m} (hdom : DomNonempty g) :
    0 < (domList g).length := by
  obtain ⟨x, hx⟩ := hdom
  exact List.length_pos_of_mem ((mem_domList g x).mpr hx)

/-- Uniform input distribution supported strictly on `g.dom`. -/
noncomputable def domUniform {m : Nat} (g : PromiseBool m) (hdom : DomNonempty g) :
    InputDist (Assignment m) := by
  classical
  let X := domList g
  have hpos : 0 < X.length := domList_pos hdom
  refine
    { prob := fun x => if x ∈ X then (X.length : ℝ)⁻¹ else 0
      nonneg := fun x => by split_ifs <;> [exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl]
      sum_one := ?_ }
  have hfilt : (Finset.univ.filter fun x : Assignment m => x ∈ X) = X.toFinset := by
    ext x; simp
  have hsum : ∑ x : Assignment m, (if x ∈ X then (X.length : ℝ)⁻¹ else 0) =
      ∑ _x ∈ Finset.univ.filter (fun x : Assignment m => x ∈ X), (X.length : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
  rw [hsum, hfilt, Finset.sum_const, List.toFinset_card_of_nodup (domList_nodup g), nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))

/-- `domUniform g hdom` is supported on `g.dom` and assigns strictly positive probability to every
`x` with `g.dom x`. -/
theorem domUniform_spec {m : Nat} (g : PromiseBool m) (hdom : DomNonempty g) :
    DomSupported g (domUniform g hdom) ∧
    ∀ x : Assignment m, g.dom x → 0 < (domUniform g hdom).prob x := by
  classical
  constructor
  · intro x hx
    dsimp only [domUniform]
    have hnot : x ∉ domList g := fun hmem => hx ((mem_domList g x).mp hmem)
    simp [hnot]
  · intro x hx
    dsimp only [domUniform]
    have hmem : x ∈ domList g := (mem_domList g x).mpr hx
    simp only [hmem, ↓reduceIte]
    exact inv_pos.mpr (Nat.cast_pos.mpr (domList_pos hdom))

private theorem listSum_apply {α ι F : Type} [AddCommMonoid F]
    (l : List α) (f : α → ι → F) (j : ι) :
    listSum l f j = listSum l (fun a => f a j) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [listSum_cons, Pi.add_apply, ih]

private theorem listSum_fin_eq_sum {N : Nat} (f : Fin N → ℝ) :
    listSum (List.finRange N) f = ∑ i : Fin N, f i := by
  have h := listSum_eq_fin_sum (F := ℝ) (List.finRange N) f
  rw [h]
  refine Fintype.sum_equiv (finCongr (List.length_finRange))
    (fun i : Fin (List.finRange N).length => f (listAt (List.finRange N) i)) f fun i => ?_
  dsimp only [listAt, finCongr]
  congr 1
  exact Fin.ext (by simp)

private theorem listSum_eq_list_map_sum' {α : Type} (l : List α) (f : α → ℝ) :
    listSum l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [listSum_cons, List.map_cons, List.sum_cons, ih]

/-- **Promise Yao Minimax Principle via `farkas_cone_dichotomy`:**
For any partial Boolean function `g : PromiseBool m` with nonempty domain, nonempty strategy space
`Strat`, finitely ranged payoff `cost : Strat → Assignment m → ℝ`, and threshold `θ : ℝ`, a mixed
strategy `D : FinDist Strat` achieves expected cost `≤ θ` on every `x` with `g.dom x` if and only
if every `g.dom`-supported distribution `μ` admits a deterministic strategy `σ` with
`μ.expect (cost σ) ≤ θ`. -/
theorem promise_yao_minimax_farkas {m : Nat} {g : PromiseBool m} (hdom : DomNonempty g)
    {Strat : Type} [Nonempty Strat] (cost : Strat → Assignment m → ℝ)
    (hfin : (Set.range cost).Finite) (θ : ℝ) :
    (∃ D : FinDist Strat, ∀ x : Assignment m, g.dom x → D.expect (fun σ => cost σ x) ≤ θ) ↔
    (∀ μ : InputDist (Assignment m), DomSupported g μ →
      ∃ σ : Strat, μ.expect (fun x => cost σ x) ≤ θ) := by
  classical
  constructor
  · rintro ⟨D, hD⟩ μ hμ
    have havg : D.expect (fun σ => μ.expect (fun x => cost σ x)) ≤ θ := by
      rw [finDist_expect_swap_inputDist]
      calc μ.expect (fun x => D.expect fun σ => cost σ x)
          ≤ μ.expect (fun _ => θ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : g.dom x
            · exact mul_le_mul_of_nonneg_left (hD x hx) (μ.nonneg x)
            · rw [hμ x hx, zero_mul, zero_mul]
        _ = θ := inputDist_expect_const μ θ
    by_contra hnone; push Not at hnone
    have hlt : θ < D.expect (fun σ => μ.expect (fun x => cost σ x)) := by
      have hpos_mem : ∃ e ∈ D.entries, 0 < e.1 := by
        by_contra hall; push Not at hall
        have hz : (D.entries.map Prod.fst).sum ≤ 0 := by
          have : ∀ L : List (ℝ × Strat), (∀ e ∈ L, e.1 ≤ 0) → (L.map Prod.fst).sum ≤ 0 := fun L => by
            induction L with
            | nil => intro _; simp
            | cons a r ih =>
                intro hL; simp only [List.map_cons, List.sum_cons]
                linarith [hL a List.mem_cons_self, ih fun e he => hL e (List.mem_cons_of_mem a he)]
          exact this D.entries hall
        linarith [D.sum_one]
      obtain ⟨e₀, he₀, hw₀⟩ := hpos_mem
      have hstrict := list_sum_lt_of_le_of_lt' D.entries (fun _ => θ)
        (fun σ => μ.expect fun x => cost σ x) D.nonneg (fun e _ _ => le_of_lt (hnone e.2))
        he₀ hw₀ (hnone e₀.2)
      have hc := D.expect_const θ
      dsimp only [FinDist.expect] at hc ⊢
      linarith
    linarith
  · intro hdist
    let X : List (Assignment m) := domList g
    let N : Nat := X.length
    have hN_pos : 0 < N := domList_pos hdom
    -- Extract a finite nonempty list `S : List Strat` covering all distinct payoff vectors.
    let Rfin : Finset (Assignment m → ℝ) := hfin.toFinset
    have hR_ne : Rfin.Nonempty := by
      obtain ⟨σ₀⟩ := ‹Nonempty Strat›
      exact ⟨cost σ₀, hfin.mem_toFinset.mpr ⟨σ₀, rfl⟩⟩
    let pickStrat : (Assignment m → ℝ) → Strat := fun v =>
      if h : v ∈ Set.range cost then Classical.choose h else Classical.arbitrary Strat
    let S : List Strat := Rfin.toList.map pickStrat
    have hS_ne : S ≠ [] := by
      intro hnil
      have hRnil : Rfin.toList = [] := List.map_eq_nil_iff.mp hnil
      obtain ⟨v, hv⟩ := hR_ne
      have := (Finset.mem_toList (s := Rfin)).mpr hv
      rw [hRnil] at this; cases this
    have hS_cover : ∀ σ : Strat, ∃ σ' ∈ S, ∀ x : Assignment m, cost σ' x = cost σ x := by
      intro σ
      have hv : cost σ ∈ Rfin := hfin.mem_toFinset.mpr ⟨σ, rfl⟩
      refine ⟨pickStrat (cost σ), List.mem_map.mpr ⟨cost σ, Finset.mem_toList.mpr hv, rfl⟩, ?_⟩
      intro x
      have hr : cost σ ∈ Set.range cost := ⟨σ, rfl⟩
      dsimp only [pickStrat]
      simp only [hr, ↓reduceDIte]
      exact congrFun (Classical.choose_spec hr) x
    let stratVec : Strat → Fin (N + 1) → ℝ := fun σ j =>
      if h : j.val < N then cost σ (listAt X ⟨j.val, h⟩) - θ else 1
    let slackVec : Fin N → Fin (N + 1) → ℝ := fun i j =>
      if j.val = i.val then 1 else 0
    let target : Fin (N + 1) → ℝ := fun j => if j.val < N then 0 else 1
    let W : List (Fin (N + 1) → ℝ) := S.map stratVec ++ (List.finRange N).map slackVec
    have hin : InCone ℝ W target := by
      rw [farkas_cone_dichotomy]
      rintro ⟨ψ, hW, hpos⟩
      have hψN : 0 < ψ ⟨N, Nat.lt_succ_self N⟩ := by
        have hdot : vecDot target ψ = ψ ⟨N, Nat.lt_succ_self N⟩ := by
          dsimp only [vecDot]
          rw [Fin.sum_univ_castSucc]
          have h0 : ∑ i : Fin N, target i.castSucc * ψ i.castSucc = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [target, i.isLt]
          rw [h0, zero_add]
          have hlast : target (Fin.last N) = 1 := by simp [target, Fin.last]
          rw [hlast, one_mul]; rfl
        linarith
      have hψ_le : ∀ i : Fin N, ψ i.castSucc ≤ 0 := fun i => by
        have hmem : slackVec i ∈ W :=
          List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        have hle := hW (slackVec i) hmem
        have hdot : vecDot (slackVec i) ψ = ψ i.castSucc := by
          dsimp only [vecDot]
          rw [Fin.sum_univ_castSucc]
          have hlast : slackVec i (Fin.last N) * ψ (Fin.last N) = 0 := by
            have hne : N ≠ i.val := Nat.ne_of_gt i.isLt
            simp [slackVec, Fin.last, hne]
          rw [hlast, add_zero]
          rw [Finset.sum_eq_single i]
          · simp [slackVec]
          · intro j _ hji
            have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
            simp [slackVec, hne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        linarith
      let q : Fin N → ℝ := fun i => -ψ i.castSucc
      have hq_nn : ∀ i : Fin N, 0 ≤ q i := fun i => by dsimp only [q]; linarith [hψ_le i]
      have hstrat_dot : ∀ σ ∈ S,
          (∑ i : Fin N, q i) * θ + ψ ⟨N, Nat.lt_succ_self N⟩ ≤
            ∑ i : Fin N, q i * cost σ (listAt X i) := fun σ hσ => by
        have hmem : stratVec σ ∈ W := List.mem_append_left _ (List.mem_map.mpr ⟨σ, hσ, rfl⟩)
        have hle := hW (stratVec σ) hmem
        have hdot : vecDot (stratVec σ) ψ =
            -(∑ i : Fin N, q i * (cost σ (listAt X i) - θ)) + ψ ⟨N, Nat.lt_succ_self N⟩ := by
          dsimp only [vecDot]
          rw [Fin.sum_univ_castSucc]
          have hlast : stratVec σ (Fin.last N) * ψ (Fin.last N) = ψ ⟨N, Nat.lt_succ_self N⟩ := by
            simp [stratVec, Fin.last]
          rw [hlast, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [stratVec, q]
          simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
          ring
        have hsub : ∑ i : Fin N, q i * (cost σ (listAt X i) - θ) =
            (∑ i : Fin N, q i * cost σ (listAt X i)) - (∑ i : Fin N, q i) * θ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hQ_pos : 0 < ∑ i : Fin N, q i := by
        have hQ_nn : 0 ≤ ∑ i : Fin N, q i := Finset.sum_nonneg fun i _ => hq_nn i
        rcases eq_or_lt_of_le hQ_nn with hQ0 | hQpos
        · exfalso
          have hq0 : ∀ i : Fin N, q i = 0 := fun i => by
            have hle_sum : q i ≤ ∑ j : Fin N, q j :=
              Finset.single_le_sum (fun j _ => hq_nn j) (Finset.mem_univ i)
            linarith [hq_nn i]
          obtain ⟨σ₀, hσ₀⟩ := List.exists_mem_of_ne_nil S hS_ne
          have hbd := hstrat_dot σ₀ hσ₀
          have h0 : ∑ i : Fin N, q i * cost σ₀ (listAt X i) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hq0 i, zero_mul]
          rw [← hQ0, zero_mul, zero_add] at hbd
          linarith
        · exact hQpos
      let Q : ℝ := ∑ i : Fin N, q i
      let μ : InputDist (Assignment m) :=
        { prob := fun x =>
            if h : x ∈ X then q ⟨X.idxOf x, List.idxOf_lt_length_iff.mpr h⟩ / Q else 0
          nonneg := fun x => by
            split_ifs with h
            · exact div_nonneg (hq_nn _) (le_of_lt hQ_pos)
            · exact le_rfl
          sum_one := by
            have hfilt : ∑ x : Assignment m,
                (if h : x ∈ X then q ⟨X.idxOf x, List.idxOf_lt_length_iff.mpr h⟩ / Q else 0) =
                ∑ i : Fin N, q i / Q := by
              have hsub : ∑ x : Assignment m,
                  (if h : x ∈ X then q ⟨X.idxOf x, List.idxOf_lt_length_iff.mpr h⟩ / Q else 0) =
                  ∑ x ∈ X.toFinset,
                    (if h : x ∈ X then q ⟨X.idxOf x, List.idxOf_lt_length_iff.mpr h⟩ / Q else 0) :=
                (Finset.sum_subset (Finset.subset_univ X.toFinset) fun x _ hx => by
                  have hnot : x ∉ X := by simpa using hx
                  simp [hnot]).symm
              rw [hsub, List.sum_toFinset _ (domList_nodup g), ← listSum_eq_list_map_sum',
                listSum_eq_fin_sum (F := ℝ)]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hmem : listAt (domList g) i ∈ X := List.getElem_mem i.isLt
              simp only [hmem, ↓reduceDIte]
              have hidx : (⟨X.idxOf (listAt (domList g) i), List.idxOf_lt_length_iff.mpr hmem⟩ : Fin N) = i :=
                Fin.ext ((domList_nodup g).idxOf_getElem i.val i.isLt)
              rw [hidx]
            rw [hfilt, ← Finset.sum_div, div_self (ne_of_gt hQ_pos)] }
      have hμ_supp : DomSupported g μ := fun x hx => by
        dsimp only [μ]
        have hnot : x ∉ X := fun hm => hx ((mem_domList g x).mp hm)
        simp [hnot]
      obtain ⟨σ, hσ_le⟩ := hdist μ hμ_supp
      obtain ⟨σ', hσ'_mem, hσ'_eq⟩ := hS_cover σ
      have hexp_eq : μ.expect (fun x => cost σ x) =
          (∑ i : Fin N, q i * cost σ' (listAt X i)) / Q := by
        dsimp only [InputDist.expect, μ]
        have hsub : ∑ x : Assignment m,
            (if h : x ∈ X then q ⟨X.idxOf x, List.idxOf_lt_length_iff.mpr h⟩ / Q else 0) *
              cost σ x =
            ∑ x ∈ X.toFinset,
              (if h : x ∈ X then q ⟨X.idxOf x, List.idxOf_lt_length_iff.mpr h⟩ / Q else 0) *
                cost σ x :=
          (Finset.sum_subset (Finset.subset_univ X.toFinset) fun x _ hx => by
            have hnot : x ∉ X := by simpa using hx
            simp [hnot]).symm
        rw [hsub, List.sum_toFinset _ (domList_nodup g), ← listSum_eq_list_map_sum',
          listSum_eq_fin_sum (F := ℝ), Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmem : listAt (domList g) i ∈ X := List.getElem_mem i.isLt
        simp only [hmem, ↓reduceDIte]
        have hidx : (⟨X.idxOf (listAt (domList g) i), List.idxOf_lt_length_iff.mpr hmem⟩ : Fin N) = i :=
          Fin.ext ((domList_nodup g).idxOf_getElem i.val i.isLt)
        rw [hidx, hσ'_eq (listAt (domList g) i)]; ring
      have hmul := (div_le_iff₀ hQ_pos).mp (hexp_eq ▸ hσ_le)
      have hbd := hstrat_dot σ' hσ'_mem
      linarith
    obtain ⟨cs, hcs_nn, hcs_sum⟩ := (inCone_iff_exists_fin_weights W target).mp hin
    have hW_len : W.length = S.length + N := by
      simp [W]
    let cS : Fin S.length → ℝ := fun k => cs ⟨k.val, by omega⟩
    let cSlack : Fin N → ℝ := fun i => cs ⟨S.length + i.val, by omega⟩
    have hcS_nn : ∀ k : Fin S.length, 0 ≤ cS k := fun k => hcs_nn _
    have hcSlack_nn : ∀ i : Fin N, 0 ≤ cSlack i := fun i => hcs_nn _
    have hsplit_j : ∀ j : Fin (N + 1),
        (∑ k : Fin S.length, cS k * stratVec (listAt S k) j) +
        (∑ i : Fin N, cSlack i * slackVec i j) = target j := fun j => by
      have hj := congrFun hcs_sum j
      rw [listSum_apply, listSum_fin_eq_sum] at hj
      have hsplit : ∑ idx : Fin W.length, (cs idx • listAt W idx) j =
          (∑ k : Fin S.length, cS k * stratVec (listAt S k) j) +
          (∑ i : Fin N, cSlack i * slackVec i j) := by
        let e : Fin (S.length + N) ≃ Fin W.length := finCongr hW_len.symm
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hlt : k.val < (S.map stratVec).length := by simp [k.isLt]
          have hget : listAt W (e (Fin.castAdd N k)) = stratVec (listAt S k) := by
            have hv : (e (Fin.castAdd N k)).val = k.val := rfl
            dsimp only [listAt]
            have h1 : W[(e (Fin.castAdd N k)).val]'(e (Fin.castAdd N k)).isLt =
                W[k.val]'(by omega) := by congr 1
            rw [h1]
            dsimp only [W]
            rw [List.getElem_append_left hlt, List.getElem_map]
          change cs (e (Fin.castAdd N k)) * listAt W (e (Fin.castAdd N k)) j =
            cS k * stratVec (listAt S k) j
          rw [hget]; rfl
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hge : (S.map stratVec).length ≤ S.length + i.val := by simp
          have hget : listAt W (e (Fin.natAdd S.length i)) = slackVec i := by
            have hv : (e (Fin.natAdd S.length i)).val = S.length + i.val := rfl
            dsimp only [listAt]
            have h1 : W[(e (Fin.natAdd S.length i)).val]'(e (Fin.natAdd S.length i)).isLt =
                W[S.length + i.val]'(by omega) := by congr 1
            rw [h1]
            dsimp only [W]
            rw [List.getElem_append_right hge]
            simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map,
              List.getElem_finRange]
            congr 1
          change cs (e (Fin.natAdd S.length i)) * listAt W (e (Fin.natAdd S.length i)) j =
            cSlack i * slackVec i j
          rw [hget]; rfl
      linarith
    have hsum1 : ∑ k : Fin S.length, cS k = 1 := by
      have hlast := hsplit_j (Fin.last N)
      have hs1 : ∑ k : Fin S.length, cS k * stratVec (listAt S k) (Fin.last N) =
          ∑ k : Fin S.length, cS k :=
        Finset.sum_congr rfl fun k _ => by simp [stratVec, Fin.last]
      have hs2 : ∑ i : Fin N, cSlack i * slackVec i (Fin.last N) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hne : N ≠ i.val := Nat.ne_of_gt i.isLt
          simp [slackVec, Fin.last, hne]
      have ht : target (Fin.last N) = 1 := by simp [target, Fin.last]
      linarith
    let D : FinDist Strat :=
      { entries := (List.finRange S.length).map fun k => (cS k, listAt S k)
        nonneg := fun e he => by
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp he; exact hcS_nn k
        sum_one := by
          rw [List.map_map]
          have h1 : ((List.finRange S.length).map (Prod.fst ∘ fun k => (cS k, listAt S k))).sum =
              listSum (List.finRange S.length) cS := by
            rw [listSum_eq_list_map_sum']; congr 1
          rw [h1, listSum_fin_eq_sum, hsum1] }
    refine ⟨D, fun x hx => ?_⟩
    have hxX : x ∈ X := (mem_domList g x).mpr hx
    let i : Fin N := ⟨X.idxOf x, List.idxOf_lt_length_iff.mpr hxX⟩
    have hxi : listAt X i = x := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hxX)
    have hcoord := hsplit_j i.castSucc
    have hs1 : ∑ k : Fin S.length, cS k * stratVec (listAt S k) i.castSucc =
        (∑ k : Fin S.length, cS k * cost (listAt S k) x) - θ := by
      have hrew : ∑ k : Fin S.length, cS k * stratVec (listAt S k) i.castSucc =
          ∑ k : Fin S.length, (cS k * cost (listAt S k) x - cS k * θ) :=
        Finset.sum_congr rfl fun k _ => by
          dsimp only [stratVec]
          simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
          have hxi' : listAt X ⟨i.val, i.isLt⟩ = x := hxi
          rw [hxi']; ring
      rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    have hs2 : ∑ j : Fin N, cSlack j * slackVec j i.castSucc = cSlack i := by
      rw [Finset.sum_eq_single i]
      · simp [slackVec]
      · intro j _ hji
        have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [slackVec, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have ht : target i.castSucc = 0 := by simp [target, i.isLt]
    have hDexp : D.expect (fun σ => cost σ x) = ∑ k : Fin S.length, cS k * cost (listAt S k) x := by
      dsimp only [FinDist.expect, D]
      rw [List.map_map, ← listSum_eq_list_map_sum', listSum_fin_eq_sum]
      rfl
    have hci_nn : 0 ≤ cSlack i := hcSlack_nn i
    linarith

/-- **Lemma 9 (Easy Direction on `PromiseBool`, `D^μ_{γ/α, ε/β}(g) ≤ R_{γ, ε}(g)`):** -/
theorem lemma9_promise_minimax_easy {m : Nat} {g : PromiseBool m} {γ ε α β : ℝ} {d : Nat}
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β ≤ 1) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (h : HasPromiseAbortRandDepth g γ ε d) :
    ∀ μ : InputDist (Assignment m), DomSupported g μ →
      HasPromiseAbortDistDepth g μ (γ / α) (ε / β) d := by
  classical
  obtain ⟨T, hdep, hspec⟩ := h
  intro μ hμ
  let pA : AbortQueryDT m Bool → ℝ := fun t => dtDistAbort t μ
  let pE : AbortQueryDT m Bool → ℝ := fun t => dtDistErrAbort t g.val μ
  have hpA_nn : ∀ t, 0 ≤ pA t := fun t => inputDist_expect_nonneg μ (fun x => abortInd_nonneg t x)
  have hpE_nn : ∀ t, 0 ≤ pE t := fun t => inputDist_expect_nonneg μ (fun x => errInd_nonneg t g.val x)
  have hEA : T.expect pA ≤ γ := by
    dsimp only [pA, dtDistAbort]; rw [finDist_expect_swap_inputDist, ← inputDist_expect_const μ γ]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : g.dom x
    · exact mul_le_mul_of_nonneg_left (hspec x hx).1 (μ.nonneg x)
    · rw [hμ x hx, zero_mul, zero_mul]
  have hEE : T.expect pE ≤ ε := by
    dsimp only [pE, dtDistErrAbort]; rw [finDist_expect_swap_inputDist, ← inputDist_expect_const μ ε]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : g.dom x
    · exact mul_le_mul_of_nonneg_left (hspec x hx).2 (μ.nonneg x)
    · rw [hμ x hx, zero_mul, zero_mul]
  let indA : AbortQueryDT m Bool → ℝ := fun t => if γ / α < pA t then 1 else 0
  let indE : AbortQueryDT m Bool → ℝ := fun t => if ε / β < pE t then 1 else 0
  have hindA_lt : T.expect indA < α := markov_exceed_lt' T pA hpA_nn hα hγ hEA
  have hindE_lt : T.expect indE < β := markov_exceed_lt' T pE hpE_nn hβ hε hEE
  have hlt1 : T.expect (fun t => indA t + indE t) < 1 := by rw [finDist_expect_add]; linarith
  obtain ⟨e, he, _, hlt⟩ := exists_pos_weight_lt_of_expect_lt' T hlt1
  have hA0 : ¬ (γ / α < pA e.2) := fun hgt => by
    have : (0 : ℝ) ≤ indE e.2 := by dsimp only [indE]; by_cases h : ε / β < pE e.2 <;> simp [h]
    simp only [indA, hgt, ↓reduceIte] at hlt; linarith
  have hE0 : ¬ (ε / β < pE e.2) := fun hgt => by
    have : (0 : ℝ) ≤ indA e.2 := by dsimp only [indA]; by_cases h : γ / α < pA e.2 <;> simp [h]
    simp only [indE, hgt, ↓reduceIte] at hlt; linarith
  exact ⟨e.2, Nat.le_trans (T.dtDepth_le_depth e he) hdep, le_of_not_gt hA0, le_of_not_gt hE0⟩

/-- **Lemma 9 (Hard Direction on `PromiseBool`, `R_{γ, ε}(g) ≤ max_{μ ⊆ dom(g)} D^μ_{αγ, βε}(g)`):**
Handles all four `(γ = 0 ∨ γ > 0) × (ε = 0 ∨ ε > 0)` cases via `domUniform` support perturbation
and `promise_yao_minimax_farkas`. -/
theorem lemma9_promise_minimax_hard {m : Nat} {g : PromiseBool m} (hdom : DomNonempty g)
    {γ ε α β : ℝ} {d : Nat}
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β ≤ 1) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (h : ∀ μ : InputDist (Assignment m), DomSupported g μ →
      HasPromiseAbortDistDepth g μ (α * γ) (β * ε) d) :
    HasPromiseAbortRandDepth g γ ε d := by
  classical
  let unif := domUniform g hdom
  obtain ⟨hunif_supp, hunif_pos⟩ := domUniform_spec g hdom
  rcases eq_or_lt_of_le hγ with rfl | hγpos <;> rcases eq_or_lt_of_le hε with rfl | hεpos
  · obtain ⟨t, htd, hta, hte⟩ := h unif hunif_supp
    have hno_ab : ∀ x, g.dom x → t.eval x ≠ none := fun x hx => by
      dsimp only [dtDistAbort] at hta
      have hz := inputDist_eq_zero_of_expect_le_zero unif (abortInd_nonneg t)
        (by simpa using hta) (hunif_pos x hx)
      dsimp only [abortInd] at hz; by_contra hne; simp [hne] at hz
    have hno_er : ∀ x v, g.dom x → t.eval x = some v → v = g.val x := fun x v hx hv => by
      dsimp only [dtDistErrAbort] at hte
      have hz := inputDist_eq_zero_of_expect_le_zero unif (errInd_nonneg t g.val)
        (by simpa using hte) (hunif_pos x hx)
      dsimp only [errInd] at hz; by_contra hne; simp [hv, hne] at hz
    refine ⟨FinDist.pure t, AbortRandDT.depth_le_of_all _ d (fun e he => by
      simp only [FinDist.pure, List.mem_singleton] at he; rw [he]; exact htd), fun x hx => ?_⟩
    simp only [AbortRandDT.abortProb, AbortRandDT.errProb, FinDist.expect_pure, abortInd, errInd]
    constructor
    · simp [hno_ab x hx]
    · by_cases hex : ∃ v, t.eval x = some v ∧ v ≠ g.val x
      · obtain ⟨v, hv, hne⟩ := hex; exact False.elim (hne (hno_er x v hx hv))
      · simp [hex]
  · obtain ⟨t₀, htd₀, hta₀, _⟩ := h unif hunif_supp
    have hno_ab₀ : ∀ x, g.dom x → t₀.eval x ≠ none := fun x hx => by
      dsimp only [dtDistAbort] at hta₀
      have hz := inputDist_eq_zero_of_expect_le_zero unif (abortInd_nonneg t₀)
        (by simpa using hta₀) (hunif_pos x hx)
      dsimp only [abortInd] at hz; by_contra hne; simp [hne] at hz
    let Strat₀ := { t : AbortQueryDT m Bool // dtDepth t ≤ d ∧ ∀ x, g.dom x → t.eval x ≠ none }
    let _ : Nonempty Strat₀ := ⟨⟨t₀, htd₀, hno_ab₀⟩⟩
    let cost : Strat₀ → Assignment m → ℝ := fun σ x => errInd σ.1 g.val x
    have hfin : (Set.range cost).Finite := by
      refine (Set.Finite.pi fun _ => Set.toFinite ({0, 1} : Set ℝ)).subset ?_
      rintro _ ⟨σ, rfl⟩ x _; dsimp only [cost, errInd]; split_ifs <;> simp
    have h1mb : 0 < 1 - β := by linarith
    have hdist : ∀ μ : InputDist (Assignment m), DomSupported g μ →
        ∃ σ : Strat₀, μ.expect (fun x => cost σ x) ≤ ε := fun μ hμ => by
      let ν : InputDist (Assignment m) :=
        { prob := fun x => β * μ.prob x + (1 - β) * unif.prob x
          nonneg := fun x => add_nonneg (mul_nonneg (le_of_lt hβ) (μ.nonneg x))
            (mul_nonneg (le_of_lt h1mb) (unif.nonneg x))
          sum_one := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_one, unif.sum_one]; ring }
      have hν_supp : DomSupported g ν := fun x hx => by
        dsimp only [ν]; rw [hμ x hx, hunif_supp x hx]; ring
      obtain ⟨t, htd, hta, hte⟩ := h ν hν_supp
      have hν_pos : ∀ x, g.dom x → 0 < ν.prob x := fun x hx => add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt hβ) (μ.nonneg x)) (mul_pos h1mb (hunif_pos x hx))
      have hno_ab : ∀ x, g.dom x → t.eval x ≠ none := fun x hx => by
        dsimp only [dtDistAbort] at hta
        have hz := inputDist_eq_zero_of_expect_le_zero ν (abortInd_nonneg t)
          (by simpa using hta) (hν_pos x hx)
        dsimp only [abortInd] at hz; by_contra hne; simp [hne] at hz
      have hE_le : β * μ.expect (fun x => errInd t g.val x) ≤ β * ε := by
        have h1 : β * μ.expect (fun x => errInd t g.val x) ≤
            ν.expect (fun x => errInd t g.val x) := by
          dsimp only [InputDist.expect, ν]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          have h2 : 0 ≤ (1 - β) * unif.prob x * errInd t g.val x :=
            mul_nonneg (mul_nonneg (le_of_lt h1mb) (unif.nonneg x)) (errInd_nonneg t g.val x)
          nlinarith
        exact le_trans h1 hte
      exact ⟨⟨t, htd, hno_ab⟩, le_of_mul_le_mul_left hE_le hβ⟩
    obtain ⟨D, hD⟩ := (promise_yao_minimax_farkas hdom cost hfin ε).mpr hdist
    let T' : AbortRandDT m Bool := D.map Subtype.val
    refine ⟨T', AbortRandDT.depth_le_of_all T' d fun e he => ?_, fun x hx => ⟨?_, ?_⟩⟩
    · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he; exact e₀.2.property.1
    · dsimp only [AbortRandDT.abortProb, T']; rw [FinDist.expect_map, ← D.expect_const 0]
      exact le_of_eq (D.expect_congr fun e _ => by dsimp only [abortInd]; simp [e.2.property.2 x hx])
    · dsimp only [AbortRandDT.errProb, T']; rw [FinDist.expect_map]; exact hD x hx
  · obtain ⟨t₁, htd₁, _, hte₁⟩ := h unif hunif_supp
    have hno_er₁ : ∀ x v, g.dom x → t₁.eval x = some v → v = g.val x := fun x v hx hv => by
      dsimp only [dtDistErrAbort] at hte₁
      have hz := inputDist_eq_zero_of_expect_le_zero unif (errInd_nonneg t₁ g.val)
        (by simpa using hte₁) (hunif_pos x hx)
      dsimp only [errInd] at hz; by_contra hne; simp [hv, hne] at hz
    let Strat₁ := { t : AbortQueryDT m Bool //
      dtDepth t ≤ d ∧ ∀ x v, g.dom x → t.eval x = some v → v = g.val x }
    let _ : Nonempty Strat₁ := ⟨⟨t₁, htd₁, hno_er₁⟩⟩
    let cost : Strat₁ → Assignment m → ℝ := fun σ x => abortInd σ.1 x
    have hfin : (Set.range cost).Finite := by
      refine (Set.Finite.pi fun _ => Set.toFinite ({0, 1} : Set ℝ)).subset ?_
      rintro _ ⟨σ, rfl⟩ x _; dsimp only [cost, abortInd]; split_ifs <;> simp
    have h1ma : 0 < 1 - α := by linarith
    have hdist : ∀ μ : InputDist (Assignment m), DomSupported g μ →
        ∃ σ : Strat₁, μ.expect (fun x => cost σ x) ≤ γ := fun μ hμ => by
      let ν : InputDist (Assignment m) :=
        { prob := fun x => α * μ.prob x + (1 - α) * unif.prob x
          nonneg := fun x => add_nonneg (mul_nonneg (le_of_lt hα) (μ.nonneg x))
            (mul_nonneg (le_of_lt h1ma) (unif.nonneg x))
          sum_one := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_one, unif.sum_one]; ring }
      have hν_supp : DomSupported g ν := fun x hx => by
        dsimp only [ν]; rw [hμ x hx, hunif_supp x hx]; ring
      obtain ⟨t, htd, hta, hte⟩ := h ν hν_supp
      have hν_pos : ∀ x, g.dom x → 0 < ν.prob x := fun x hx => add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt hα) (μ.nonneg x)) (mul_pos h1ma (hunif_pos x hx))
      have hno_er : ∀ x v, g.dom x → t.eval x = some v → v = g.val x := fun x v hx hv => by
        dsimp only [dtDistErrAbort] at hte
        have hz := inputDist_eq_zero_of_expect_le_zero ν (errInd_nonneg t g.val)
          (by simpa using hte) (hν_pos x hx)
        dsimp only [errInd] at hz; by_contra hne; simp [hv, hne] at hz
      have hA_le : α * μ.expect (fun x => abortInd t x) ≤ α * γ := by
        have h1 : α * μ.expect (fun x => abortInd t x) ≤ ν.expect (fun x => abortInd t x) := by
          dsimp only [InputDist.expect, ν]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          have h2 : 0 ≤ (1 - α) * unif.prob x * abortInd t x :=
            mul_nonneg (mul_nonneg (le_of_lt h1ma) (unif.nonneg x)) (abortInd_nonneg t x)
          nlinarith
        exact le_trans h1 hta
      exact ⟨⟨t, htd, hno_er⟩, le_of_mul_le_mul_left hA_le hα⟩
    obtain ⟨D, hD⟩ := (promise_yao_minimax_farkas hdom cost hfin γ).mpr hdist
    let T' : AbortRandDT m Bool := D.map Subtype.val
    refine ⟨T', AbortRandDT.depth_le_of_all T' d fun e he => ?_, fun x hx => ⟨?_, ?_⟩⟩
    · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he; exact e₀.2.property.1
    · dsimp only [AbortRandDT.abortProb, T']; rw [FinDist.expect_map]; exact hD x hx
    · dsimp only [AbortRandDT.errProb, T']; rw [FinDist.expect_map, ← D.expect_const 0]
      exact le_of_eq (D.expect_congr fun e _ => by
        dsimp only [errInd]
        by_cases hex : ∃ v, e.2.1.eval x = some v ∧ v ≠ g.val x
        · obtain ⟨v, hv, hne⟩ := hex; exact False.elim (hne (e.2.property.2 x v hx hv))
        · simp [hex])
  · let Strat := { t : AbortQueryDT m Bool // dtDepth t ≤ d }
    let _ : Nonempty Strat := ⟨⟨.leaf none, Nat.zero_le d⟩⟩
    let cost : Strat → Assignment m → ℝ := fun σ x => ε * abortInd σ.1 x + γ * errInd σ.1 g.val x
    have hfin : (Set.range cost).Finite := by
      refine (Set.Finite.pi fun _ => Set.toFinite ({0, ε, γ} : Set ℝ)).subset ?_
      rintro _ ⟨σ, rfl⟩ x _; dsimp only [cost, abortInd, errInd]
      cases ht : σ.1.eval x with
      | none => simp
      | some v => by_cases hv : v = g.val x <;> simp [hv]
    have hdist : ∀ μ : InputDist (Assignment m), DomSupported g μ →
        ∃ σ : Strat, μ.expect (fun x => cost σ x) ≤ ε * γ := fun μ hμ => by
      obtain ⟨t, htd, hta, hte⟩ := h μ hμ
      refine ⟨⟨t, htd⟩, ?_⟩
      have hexp : μ.expect (fun x => cost ⟨t, htd⟩ x) =
          ε * dtDistAbort t μ + γ * dtDistErrAbort t g.val μ := by
        dsimp only [cost, dtDistAbort, dtDistErrAbort]
        rw [inputDist_expect_add, inputDist_expect_const_mul, inputDist_expect_const_mul]
      rw [hexp]
      have h1 : ε * dtDistAbort t μ ≤ ε * (α * γ) := mul_le_mul_of_nonneg_left hta (le_of_lt hεpos)
      have h2 : γ * dtDistErrAbort t g.val μ ≤ γ * (β * ε) :=
        mul_le_mul_of_nonneg_left hte (le_of_lt hγpos)
      have h3 : (α + β) * (ε * γ) ≤ 1 * (ε * γ) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg (le_of_lt hεpos) (le_of_lt hγpos))
      linarith
    obtain ⟨D, hD⟩ := (promise_yao_minimax_farkas hdom cost hfin (ε * γ)).mpr hdist
    let T' : AbortRandDT m Bool := D.map Subtype.val
    refine ⟨T', AbortRandDT.depth_le_of_all T' d fun e he => ?_, fun x hx => ?_⟩
    · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he; exact e₀.2.property
    · have hsum_x : ε * T'.abortProb x + γ * T'.errProb g.val x ≤ ε * γ := by
        dsimp only [AbortRandDT.abortProb, AbortRandDT.errProb, T']
        rw [FinDist.expect_map, FinDist.expect_map, ← D.expect_const_mul, ← D.expect_const_mul,
          ← finDist_expect_add]
        exact hD x hx
      have ha_nn : 0 ≤ T'.abortProb x := by
        dsimp only [AbortRandDT.abortProb, T']; rw [FinDist.expect_map, ← D.expect_const 0]
        exact D.expect_le_expect fun e _ => abortInd_nonneg e.2.1 x
      have he_nn : 0 ≤ T'.errProb g.val x := by
        dsimp only [AbortRandDT.errProb, T']; rw [FinDist.expect_map, ← D.expect_const 0]
        exact D.expect_le_expect fun e _ => errInd_nonneg e.2.1 g.val x
      have ha_mul : ε * T'.abortProb x ≤ ε * γ := by nlinarith [mul_nonneg (le_of_lt hγpos) he_nn]
      have he_mul : γ * T'.errProb g.val x ≤ γ * ε := by nlinarith [mul_nonneg (le_of_lt hεpos) ha_nn]
      exact ⟨le_of_mul_le_mul_left ha_mul hεpos, le_of_mul_le_mul_left he_mul hγpos⟩

/-- **Lemma 9 (Combined Quantitative Form, GM21 §4.1):**
For every `g : PromiseBool m` with nonempty domain, `α, β > 0` with `α + β ≤ 1`, and `γ, ε ≥ 0`:
1. Every `g.dom`-supported `μ` satisfies `D^μ_{γ/α, ε/β}(g) ≤ R_{γ, ε}(g)`.
2. Every `d` bounding `D^μ_{αγ, βε}(g)` over all `g.dom`-supported `μ` satisfies `R_{γ, ε}(g) ≤ d`. -/
theorem lemma9_promise_abort_minimax {m : Nat} {g : PromiseBool m} (hdom : DomNonempty g)
    {γ ε α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β ≤ 1) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    (∀ μ : InputDist (Assignment m), DomSupported g μ →
      promiseAbortDistDepth g μ (γ / α) (ε / β) ≤ promiseAbortRandDepth g γ ε) ∧
    (∀ d : Nat,
      (∀ μ : InputDist (Assignment m), DomSupported g μ →
        promiseAbortDistDepth g μ (α * γ) (β * ε) ≤ d) →
      promiseAbortRandDepth g γ ε ≤ d) := by
  constructor
  · intro μ hμ
    exact promiseAbortDistDepth_le
      (lemma9_promise_minimax_easy hα hβ hsum hγ hε (promiseAbortRandDepth_spec g hγ hε) μ hμ)
  · intro d hd
    refine promiseAbortRandDepth_le
      (lemma9_promise_minimax_hard hdom hα hβ hsum hγ hε fun μ hμ => ?_)
    obtain ⟨t, htd, hta, hte⟩ :=
      promiseAbortDistDepth_spec g μ (mul_nonneg (le_of_lt hα) hγ) (mul_nonneg (le_of_lt hβ) hε)
    exact ⟨t, Nat.le_trans htd (hd μ hμ), hta, hte⟩

/-! ## Section 4: Claim 7 (Worst-Case & Expected-Depth) & Exact `r = 41` Amplification -/

private theorem iidList_exp_moment_gm {α : Type} (D : FinDist α) (fail : α → Bool) (r : ℝ) :
    ∀ m : Nat,
      (FinDist.iidList m D).expect (fun ls => r ^ (ls.filter fail).length) =
        (1 - D.prob fail + D.prob fail * r) ^ m
  | 0 => by simp [FinDist.iidList]
  | m + 1 => by
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hstep : ∀ a : α, (FinDist.iidList m D).expect
            (fun ls => r ^ ((a :: ls).filter fail).length) =
          (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m := fun a => by
        cases hfa : fail a
        · simp only [List.filter_cons, hfa, Bool.false_eq_true, ↓reduceIte, one_mul]
          exact iidList_exp_moment_gm D fail r m
        · simp only [List.filter_cons, hfa, ↓reduceIte, List.length_cons, pow_succ']
          rw [FinDist.expect_const_mul, iidList_exp_moment_gm D fail r m]
      have hrew : D.expect (fun a => (FinDist.iidList m D).expect
            fun b => r ^ ((a :: b).filter fail).length) =
          D.expect fun a => (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m :=
        D.expect_congr fun e _ => hstep e.2
      rw [hrew]
      have hpull : D.expect (fun a => (if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m) =
          D.expect (fun a => if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m := by
        rw [mul_comm (D.expect _), ← D.expect_const_mul]; exact D.expect_congr fun _ _ => mul_comm _ _
      rw [hpull, pow_succ']; congr 1
      have hlin : D.expect (fun a => if fail a then r else 1) =
          D.expect (fun a => 1 + (r - 1) * (if fail a then 1 else 0)) :=
        D.expect_congr fun e _ => by cases fail e.2 <;> (simp; try ring)
      rw [hlin, finDist_expect_add, D.expect_const, D.expect_const_mul]
      dsimp only [FinDist.prob]; ring

/-- Sharp Chernoff majority-tail bound preserving the leading `2 * ε` factor:
for `(2 * k + 1)` independent trials with failure probability `≤ ε < 1/2`, the probability of at
least `k + 1` failures is at most `(2 * ε) * (4 * ε * (1 - ε)) ^ k`. -/
theorem iidList_fail_tail_bound_sharp {α : Type} (D : FinDist α) (fail : α → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hprob : D.prob fail ≤ ε) (k : Nat) :
    (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
      (2 * ε) * (4 * ε * (1 - ε)) ^ k := by
  have hp0 : 0 ≤ D.prob fail := (D.prob_bounds fail).1
  by_cases hε_zero : ε = 0
  · subst hε_zero
    have hp_zero : D.prob fail = 0 := le_antisymm hprob hp0
    have hmom := iidList_exp_moment_gm D fail 2 (2 * k + 1)
    rw [hp_zero] at hmom; simp only [sub_zero, zero_mul, add_zero, one_pow] at hmom
    have hle : (FinDist.iidList (2 * k + 1) D).expect
          (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (FinDist.iidList (2 * k + 1) D).expect (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) := by
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (e.2.filter fail).length :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h2; linarith
      · simp only [hc, ↓reduceIte]
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := (e.2.filter fail).length)]
    rw [finDist_expect_sub, FinDist.expect_const, hmom, sub_self] at hle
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
      rw [← FinDist.expect_const_mul]; refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]; rw [inv_mul_eq_div, one_le_div (pow_pos hr_pos _)]
        exact pow_le_pow_right₀ hr_ge1 hc
      · simp only [hc, ↓reduceIte]
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))
          (pow_nonneg (le_of_lt hr_pos) _)
    rw [iidList_exp_moment_gm] at h1
    have hbase_le : 1 - D.prob fail + D.prob fail * r ≤ 1 - ε + ε * r := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ ε - D.prob fail) (by linarith : 0 ≤ r - 1)]
    have hbase_nn : 0 ≤ 1 - D.prob fail + D.prob fail * r := by
      have := (D.prob_bounds fail).2; nlinarith
    have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le (2 * k + 1)
    have hcalc : (r ^ (k + 1))⁻¹ * (1 - ε + ε * r) ^ (2 * k + 1) =
        (2 * ε) * (4 * ε * (1 - ε)) ^ k := by
      have hmgf : 1 - ε + ε * r = 2 * (1 - ε) := by dsimp only [r]; field_simp [ne_of_gt hεpos]; ring
      rw [hmgf, ← inv_pow, show r⁻¹ = ε / (1 - ε) by dsimp only [r]; rw [inv_div],
        pow_succ, pow_succ, pow_mul, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hstep : (ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k = (4 * ε * (1 - ε)) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [ne_of_gt h1mε]
      have hhead : (ε / (1 - ε)) * (2 * (1 - ε)) = 2 * ε := by field_simp [ne_of_gt h1mε]
      calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
          = ((ε / (1 - ε)) * (2 * (1 - ε))) * ((ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k) := by ring
        _ = (2 * ε) * (4 * ε * (1 - ε)) ^ k := by rw [hhead, hstep]
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hpow_le
      (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))) (le_of_eq hcalc))

private theorem countTrueDT_dtQueries' {m : Nat} :
    ∀ (ts : List (QueryDT (Fin m) Bool Bool)) (acc : Nat) (z : Assignment m),
      dtQueries (PNP.RandomizedQueryAndCommCore.countTrueDT ts acc) z =
        (ts.map fun t => dtQueries t z).sum
  | [], _, _ => by simp [PNP.RandomizedQueryAndCommCore.countTrueDT, dtQueries, genQueries]
  | t :: ts, acc, z => by
      dsimp only [PNP.RandomizedQueryAndCommCore.countTrueDT]
      rw [seqDT_dtQueries_eq', countTrueDT_dtQueries' ts _ z, List.map_cons, List.sum_cons]

private theorem majorityDT_dtQueries' {m : Nat} (ts : List (QueryDT (Fin m) Bool Bool))
    (z : Assignment m) :
    dtQueries (majorityDT ts) z = (ts.map fun t => dtQueries t z).sum := by
  dsimp only [majorityDT]
  rw [seqDT_dtQueries_eq', countTrueDT_dtQueries']
  simp [dtQueries, genQueries]

private theorem iidList_expect_sum' {α : Type} (D : FinDist α) (g : α → ℝ) :
    ∀ r : Nat, (FinDist.iidList r D).expect (fun ls => (ls.map g).sum) = (r : ℝ) * D.expect g
  | 0 => by simp [FinDist.iidList]
  | r + 1 => by
      dsimp only [FinDist.iidList]; rw [FinDist.expect_map, FinDist.expect_prod]
      have hinner : ∀ a : α, (FinDist.iidList r D).expect (fun b => ((a :: b).map g).sum) =
          g a + (r : ℝ) * D.expect g := fun a => by
        rw [show (fun b : List α => ((a :: b).map g).sum) = fun b => g a + (b.map g).sum from
              funext fun b => by simp [List.map_cons, List.sum_cons],
            finDist_expect_add, (FinDist.iidList r D).expect_const, iidList_expect_sum' D g r]
      have hrew : D.expect (fun a => (FinDist.iidList r D).expect fun b => ((a :: b).map g).sum) =
          D.expect fun a => g a + (r : ℝ) * D.expect g := D.expect_congr fun e _ => hinner e.2
      rw [hrew, finDist_expect_add, D.expect_const]; push_cast; ring

private theorem majorityDT_relErr_le_tail {m : Nat} (T : RandDT m Bool) (g : PromiseBool m)
    {z : Assignment m} (_hz : g.dom z) (r : Nat) :
    RandDT.relErrProb ((FinDist.iidList (2 * r + 1) T).map majorityDT) g.promiseRel z ≤
      (FinDist.iidList (2 * r + 1) T).expect
        (fun ls => if r + 1 ≤ (ls.filter fun t => decide (t.eval z ≠ g.val z)).length
          then (1 : ℝ) else 0) := by
  classical
  dsimp only [RandDT.relErrProb]
  rw [FinDist.expect_map]
  refine FinDist.expect_le_expect _ fun e he => ?_
  let fail : QueryDT (Fin m) Bool Bool → Bool := fun t => decide (t.eval z ≠ g.val z)
  have hlen := iidList_entry_length T (2 * r + 1) e he
  have hpart : (e.2.filter fun t => t.eval z).length +
      (e.2.filter fun t => !t.eval z).length = 2 * r + 1 := by
    rw [← hlen]; clear hlen he
    induction e.2 with
    | nil => simp
    | cons t _ ih => simp only [List.filter_cons, List.length_cons]; cases t.eval z <;> (simp; omega)
  change (if g.promiseRel z ((majorityDT e.2).eval z) then (0 : ℝ) else 1) ≤
    if r + 1 ≤ (e.2.filter fail).length then (1 : ℝ) else 0
  by_cases hfail : r + 1 ≤ (e.2.filter fail).length
  · simp only [hfail, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hfail, ↓reduceIte]
    have hok : (majorityDT e.2).eval z = g.val z := by
      rw [majorityDT_eval, hlen]
      cases hgz : g.val z with
      | true =>
          rw [show e.2.filter fail = e.2.filter fun t => !t.eval z from
            List.filter_congr fun t _ => by
              dsimp only [fail]; rw [hgz]; cases t.eval z <;> decide] at hfail
          exact decide_eq_true (by omega)
      | false =>
          rw [show e.2.filter fail = e.2.filter fun t => t.eval z from
            List.filter_congr fun t _ => by
              dsimp only [fail]; rw [hgz]; cases t.eval z <;> decide] at hfail
          exact decide_eq_false (by omega)
    have hrel : g.promiseRel z ((majorityDT e.2).eval z) := fun _ => hok
    simp [hrel]

private theorem prob_fail_eq_relErr {m : Nat} (T : RandDT m Bool) (g : PromiseBool m)
    {z : Assignment m} (hz : g.dom z) :
    T.prob (fun t => decide (t.eval z ≠ g.val z)) = T.relErrProb g.promiseRel z := by
  dsimp only [FinDist.prob, RandDT.relErrProb]
  exact T.expect_congr fun e _ => by
    by_cases h : e.2.eval z = g.val z
    · simp [h, PromiseBool.promiseRel]
    · have hn : ¬ g.promiseRel z (e.2.eval z) := fun hr => h (hr hz)
      simp [h, hn]

private theorem claim7_error_bound {k : Nat} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε16 : ε ≤ 1 / 16) :
    (2 * ε) * (4 * ε * (1 - ε)) ^ (2 * k - 1) ≤ ε ^ k := by
  have h1m : 0 ≤ 1 - ε := by linarith
  have h1m_le : 1 - ε ≤ 1 := by linarith
  have h4ε_nn : 0 ≤ 4 * ε := by linarith
  have hstep1 : (4 * ε * (1 - ε)) ^ (2 * k - 1) ≤ (4 * ε) ^ (2 * k - 1) :=
    pow_le_pow_left₀ (mul_nonneg h4ε_nn h1m) (by nlinarith) (2 * k - 1)
  have hexp : 2 * k - 1 + 1 = 2 * k := by omega
  have hstep2 : (2 * ε) * (4 * ε) ^ (2 * k - 1) = (1 / 2 : ℝ) * (16 * ε ^ 2) ^ k := by
    have hmul : 2 * ((2 * ε) * (4 * ε) ^ (2 * k - 1)) = (4 * ε) ^ (2 * k) := by
      calc 2 * ((2 * ε) * (4 * ε) ^ (2 * k - 1))
          = (4 * ε) ^ (2 * k - 1) * (4 * ε) := by ring
        _ = (4 * ε) ^ (2 * k - 1 + 1) := (pow_succ (4 * ε) (2 * k - 1)).symm
        _ = (4 * ε) ^ (2 * k) := by rw [hexp]
    have hsq : (4 * ε) ^ (2 * k) = (16 * ε ^ 2) ^ k := by
      rw [pow_mul]; congr 1; ring
    linarith
  have h16ε : 16 * ε ^ 2 ≤ ε := by nlinarith
  have hstep3 : (16 * ε ^ 2) ^ k ≤ ε ^ k :=
    pow_le_pow_left₀ (by positivity) h16ε k
  have hstep4 : (2 * ε) * (4 * ε * (1 - ε)) ^ (2 * k - 1) ≤ (1 / 2 : ℝ) * (16 * ε ^ 2) ^ k := by
    calc (2 * ε) * (4 * ε * (1 - ε)) ^ (2 * k - 1)
        ≤ (2 * ε) * (4 * ε) ^ (2 * k - 1) := mul_le_mul_of_nonneg_left hstep1 (by linarith)
      _ = (1 / 2 : ℝ) * (16 * ε ^ 2) ^ k := hstep2
  have hpow_nn : 0 ≤ ε ^ k := pow_nonneg hε0 k
  linarith

/-- **Claim 7 (Worst-Case Depth Form, GM21 §2):**
For every partial function `g`, `k ≥ 1`, and `0 ≤ ε ≤ 1/16`, repeating a depth-`d` `ε`-error tree
`4k - 1` times and taking majority reduces error to `ε^k` in depth `(4k - 1) * d ≤ 4k * d`. -/
theorem claim7_worstCase {m d k : Nat} {g : PromiseBool m} {ε : ℝ}
    (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hε16 : ε ≤ 1 / 16)
    (hdt : HasPromiseRandDTDepth g ε d) :
    HasPromiseRandDTDepth g (ε ^ k) ((4 * k - 1) * d) := by
  classical
  obtain ⟨T, hTdep, hTerr⟩ := hdt
  let r : Nat := 2 * k - 1
  have hr : 2 * r + 1 = 4 * k - 1 := by omega
  let Tmaj : RandDT m Bool := (FinDist.iidList (2 * r + 1) T).map majorityDT
  refine ⟨Tmaj, ?_, fun z => ?_⟩
  · refine RandDT.depth_le_of_all Tmaj _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hlen := iidList_entry_length T (2 * r + 1) e₀ he₀
    have hmem : ∀ t ∈ e₀.2, dtDepth t ≤ d := fun t ht => by
      obtain ⟨w, hw⟩ := iidList_entry_mem T (2 * r + 1) e₀ he₀ t ht
      exact Nat.le_trans (T.dtDepth_le_depth (w, t) hw) hTdep
    rw [← hr, ← hlen]
    exact majorityDT_depth_le d e₀.2 hmem
  · by_cases hz : g.dom z
    · have htail := majorityDT_relErr_le_tail T g hz r
      have hprob : T.prob (fun t => decide (t.eval z ≠ g.val z)) ≤ ε := by
        rw [prob_fail_eq_relErr T g hz]; exact hTerr z
      have hch := iidList_fail_tail_bound_sharp T (fun t => decide (t.eval z ≠ g.val z))
        hε0 (by linarith) hprob r
      exact le_trans htail (le_trans hch (claim7_error_bound hk hε0 hε16))
    · have h0 : Tmaj.relErrProb g.promiseRel z = 0 := by
        dsimp only [RandDT.relErrProb]
        have hcon : Tmaj.expect (fun t => if g.promiseRel z (t.eval z) then (0 : ℝ) else 1) =
            Tmaj.expect (fun _ => 0) :=
          Tmaj.expect_congr fun e _ => by
            have hpr : g.promiseRel z (e.2.eval z) := fun hd => absurd hd hz
            simp [hpr]
        rw [hcon, Tmaj.expect_const]
      rw [h0]
      exact pow_nonneg hε0 k

/-- **Claim 7 (Expected-Depth Form, `[GM21-E2]`):**
By linearity of expectation across `4k - 1` independent runs, `HasPromiseExpRandDT g ε c`
amplifies to `HasPromiseExpRandDT g (ε ^ k) (((4 * k - 1 : Nat) : ℝ) * c)`. -/
theorem claim7_expected {m k : Nat} {g : PromiseBool m} {ε c : ℝ}
    (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hε16 : ε ≤ 1 / 16)
    (havg : HasPromiseExpRandDT g ε c) :
    HasPromiseExpRandDT g (ε ^ k) (((4 * k - 1 : Nat) : ℝ) * c) := by
  classical
  obtain ⟨T, hTexp, hTerr⟩ := havg
  let r : Nat := 2 * k - 1
  have hr : 2 * r + 1 = 4 * k - 1 := by omega
  let Tmaj : RandDT m Bool := (FinDist.iidList (2 * r + 1) T).map majorityDT
  refine ⟨Tmaj, fun z hz => ?_, fun z hz => ?_⟩
  · rw [randExpCost_eq_avgQueries]
    dsimp only [RandDT.avgQueries, GenRandDT.avgQueries, Tmaj]
    rw [FinDist.expect_map]
    have hcongr : (FinDist.iidList (2 * r + 1) T).expect
          (fun ls => (dtQueries (majorityDT ls) z : ℝ)) =
        (FinDist.iidList (2 * r + 1) T).expect
          (fun ls => (ls.map fun t => (dtQueries t z : ℝ)).sum) := by
      refine (FinDist.iidList (2 * r + 1) T).expect_congr fun e _ => ?_
      rw [majorityDT_dtQueries']
      have hcast : ∀ L : List (QueryDT (Fin m) Bool Bool),
          ((L.map fun t => dtQueries t z).sum : ℝ) =
            (L.map fun t => (dtQueries t z : ℝ)).sum := fun L => by
        induction L with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      exact hcast e.2
    rw [hcongr, iidList_expect_sum' T (fun t => (dtQueries t z : ℝ)) (2 * r + 1), hr]
    have hTz : T.expect (fun t => (dtQueries t z : ℝ)) ≤ c := by
      have h1 := hTexp z hz
      rw [randExpCost_eq_avgQueries] at h1
      exact h1
    exact mul_le_mul_of_nonneg_left hTz (Nat.cast_nonneg _)
  · have htail := majorityDT_relErr_le_tail T g hz r
    have hprob : T.prob (fun t => decide (t.eval z ≠ g.val z)) ≤ ε := by
      rw [prob_fail_eq_relErr T g hz]; exact hTerr z hz
    have hch := iidList_fail_tail_bound_sharp T (fun t => decide (t.eval z ≠ g.val z))
      hε0 (by linarith) hprob r
    exact le_trans htail (le_trans hch (claim7_error_bound hk hε0 hε16))

/-- **Claim 7 (`promiseExpQueryCost` Form, `[GM21-E2]`):**
`R̄_{ε^k}(g) ≤ (4k - 1) · R̄_ε(g) ≤ 4k · R̄_ε(g)` for every `g : PromiseBool m`, `k ≥ 1`, and
`0 ≤ ε ≤ 1/16`. -/
theorem claim7_promiseExpQueryCost {m k : Nat} (g : PromiseBool m) {ε : ℝ}
    (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hε16 : ε ≤ 1 / 16) :
    promiseExpQueryCost g (ε ^ k) ≤ ((4 * k - 1 : Nat) : ℝ) * promiseExpQueryCost g ε ∧
    promiseExpQueryCost g (ε ^ k) ≤ (4 * (k : ℝ)) * promiseExpQueryCost g ε := by
  have h1 : promiseExpQueryCost g (ε ^ k) ≤ ((4 * k - 1 : Nat) : ℝ) * promiseExpQueryCost g ε := by
    have hpos : (0 : ℝ) < ((4 * k - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← div_le_iff₀' hpos]
    have hne : ({ c : ℝ | 0 ≤ c ∧ HasPromiseExpRandDT g ε c }).Nonempty :=
      ⟨(m : ℝ), Nat.cast_nonneg m, hasPromiseExpRandDT_fullQueryDT g hε0⟩
    refine le_csInf hne fun c ⟨hc0, hcHas⟩ => ?_
    rw [div_le_iff₀' hpos]
    exact promiseExpQueryCost_le_of_has (mul_nonneg (Nat.cast_nonneg _) hc0)
      (claim7_expected hk hε0 hε16 hcHas)
  refine ⟨h1, le_trans h1 ?_⟩
  have hle : ((4 * k - 1 : Nat) : ℝ) ≤ 4 * (k : ℝ) := by
    have : 4 * k - 1 ≤ 4 * k := Nat.sub_le _ _
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hle (promiseExpQueryCost_nonneg g ε)

/-- Exact binomial upper tail `P[Bin(m, p) ≥ k]`, defined recursively via Pascal's recurrence. -/
def binomTail : Nat → Nat → ℝ → ℝ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | m + 1, k + 1, p => p * binomTail m k p + (1 - p) * binomTail m (k + 1) p

/-- Exact binomial tail identity for `FinDist.iidList`: the probability that at least `k` of `m`
i.i.d. trials satisfy `fail` equals `binomTail m k (D.prob fail)`. -/
theorem iidList_filter_tail_eq_binomTail {α : Type} (D : FinDist α) (fail : α → Bool) :
    ∀ m k : Nat,
      (FinDist.iidList m D).expect
          (fun ls => if k ≤ (ls.filter fail).length then (1 : ℝ) else 0) =
        binomTail m k (D.prob fail)
  | m, 0 => by
      have hcon : (FinDist.iidList m D).expect
            (fun ls => if 0 ≤ (ls.filter fail).length then (1 : ℝ) else 0) =
          (FinDist.iidList m D).expect (fun _ => 1) :=
        (FinDist.iidList m D).expect_congr fun _ _ => by simp
      rw [hcon, FinDist.expect_const]; cases m <;> rfl
  | 0, k + 1 => by simp [FinDist.iidList, binomTail]
  | m + 1, k + 1 => by
      dsimp only [FinDist.iidList, binomTail]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hinner : ∀ a : α,
          (FinDist.iidList m D).expect
            (fun ls => if k + 1 ≤ ((a :: ls).filter fail).length then (1 : ℝ) else 0) =
          if fail a then binomTail m k (D.prob fail) else binomTail m (k + 1) (D.prob fail) := by
        intro a
        cases hfa : fail a with
        | false =>
            simp only [List.filter_cons, hfa, Bool.false_eq_true, ↓reduceIte]
            exact iidList_filter_tail_eq_binomTail D fail m (k + 1)
        | true =>
            simp only [List.filter_cons, hfa, ↓reduceIte, List.length_cons, Nat.add_le_add_iff_right]
            exact iidList_filter_tail_eq_binomTail D fail m k
      have hrew : D.expect (fun a => (FinDist.iidList m D).expect fun ls =>
            if k + 1 ≤ ((a :: ls).filter fail).length then (1 : ℝ) else 0) =
          D.expect (fun a =>
            (if fail a then (1 : ℝ) else 0) * binomTail m k (D.prob fail) +
            (1 - if fail a then (1 : ℝ) else 0) * binomTail m (k + 1) (D.prob fail)) :=
        D.expect_congr fun e _ => by
          rw [hinner e.2]; cases fail e.2 <;> simp
      rw [hrew, finDist_expect_add]
      have h1 : D.expect (fun a => (if fail a then (1 : ℝ) else 0) * binomTail m k (D.prob fail)) =
          D.prob fail * binomTail m k (D.prob fail) := by
        dsimp only [FinDist.prob]
        rw [mul_comm, ← D.expect_const_mul]
        exact D.expect_congr fun _ _ => mul_comm _ _
      have h2 : D.expect (fun a => (1 - if fail a then (1 : ℝ) else 0) *
            binomTail m (k + 1) (D.prob fail)) =
          (1 - D.prob fail) * binomTail m (k + 1) (D.prob fail) := by
        have hsub : D.expect (fun a => 1 - if fail a then (1 : ℝ) else 0) = 1 - D.prob fail := by
          rw [finDist_expect_sub, D.expect_const]; rfl
        rw [mul_comm, ← hsub, ← D.expect_const_mul]
        exact D.expect_congr fun _ _ => mul_comm _ _
      rw [h1, h2]

/-- `binomTail m k p` is antitone in the threshold `k` for `p ∈ [0, 1]`. -/
theorem binomTail_antitone_k {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m k : Nat, binomTail m (k + 1) p ≤ binomTail m k p
  | 0, k => by cases k <;> simp [binomTail]
  | m + 1, 0 => by
      dsimp only [binomTail]
      have hle : binomTail m 1 p ≤ 1 := by
        simpa [binomTail] using binomTail_antitone_k hp0 hp1 m 0
      have h0 : binomTail m 0 p = 1 := by cases m <;> rfl
      rw [h0]; nlinarith
  | m + 1, k + 1 => by
      dsimp only [binomTail]
      have ih1 := binomTail_antitone_k hp0 hp1 m k
      have ih2 := binomTail_antitone_k hp0 hp1 m (k + 1)
      have h1mp : 0 ≤ 1 - p := by linarith
      nlinarith

/-- `binomTail m k p` is monotone in the success probability `p ∈ [0, 1]`. -/
theorem binomTail_mono_p {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    ∀ m k : Nat, binomTail m k p ≤ binomTail m k q
  | _, 0 => by simp [binomTail]
  | 0, _ + 1 => by simp [binomTail]
  | m + 1, k + 1 => by
      dsimp only [binomTail]
      have hq0 : 0 ≤ q := le_trans hp0 hpq
      have h1mp : 0 ≤ 1 - p := by linarith
      have ih1 := binomTail_mono_p hp0 hpq hq1 m k
      have ih2 := binomTail_mono_p hp0 hpq hq1 m (k + 1)
      have hanti := binomTail_antitone_k hq0 hq1 m k
      nlinarith

/-- Bottom-up exact integer table for `3 ^ m * binomTail m k (1 / 3)` (fast kernel reduction). -/
def binomRowThird : Nat → List Nat
  | 0 => [1]
  | m + 1 =>
      let prev := binomRowThird m
      3 ^ (m + 1) :: (List.range (m + 1)).map fun k => prev.getD k 0 + 2 * prev.getD (k + 1) 0

/-- Exact numerator `3 ^ m * binomTail m k (1 / 3)` extracted from `binomRowThird m`. -/
def binomTailThirdNum (m k : Nat) : Nat :=
  (binomRowThird m).getD k 0

private theorem binomRowThird_length : ∀ m : Nat, (binomRowThird m).length = m + 1
  | 0 => rfl
  | m + 1 => by simp [binomRowThird]

private theorem binomTailThirdNum_eq_zero_of_gt {m k : Nat} (hk : m < k) :
    binomTailThirdNum m k = 0 := by
  dsimp only [binomTailThirdNum]
  have hge : (binomRowThird m).length ≤ k := by rw [binomRowThird_length]; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem binomTailThirdNum_zero (m : Nat) : binomTailThirdNum m 0 = 3 ^ m := by
  cases m <;> rfl

private theorem binomTailThirdNum_succ_succ (m k : Nat) :
    binomTailThirdNum (m + 1) (k + 1) =
      binomTailThirdNum m k + 2 * binomTailThirdNum m (k + 1) := by
  dsimp only [binomTailThirdNum]
  by_cases hk : k < m + 1
  · simp only [binomRowThird, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
  · have hge1 : m < k := by omega
    have hge2 : m < k + 1 := by omega
    have hge3 : m + 1 < k + 1 := by omega
    rw [show ((binomRowThird (m + 1)).getD (k + 1) 0) = binomTailThirdNum (m + 1) (k + 1) from rfl,
      show ((binomRowThird m).getD k 0) = binomTailThirdNum m k from rfl,
      show ((binomRowThird m).getD (k + 1) 0) = binomTailThirdNum m (k + 1) from rfl,
      binomTailThirdNum_eq_zero_of_gt hge3, binomTailThirdNum_eq_zero_of_gt hge1,
      binomTailThirdNum_eq_zero_of_gt hge2]

/-- Exact rational identity `binomTail m k (1 / 3) = binomTailThirdNum m k / 3 ^ m`. -/
theorem binomTail_third_eq :
    ∀ m k : Nat, binomTail m k (1 / 3 : ℝ) = (binomTailThirdNum m k : ℝ) / ((3 : ℝ) ^ m)
  | m, 0 => by
      rw [binomTail, binomTailThirdNum_zero]; push_cast
      exact (div_self (pow_ne_zero m (by norm_num : (3 : ℝ) ≠ 0))).symm
  | 0, k + 1 => by
      rw [binomTail, binomTailThirdNum_eq_zero_of_gt (Nat.zero_lt_succ k)]; simp
  | m + 1, k + 1 => by
      dsimp only [binomTail]
      rw [binomTail_third_eq m k, binomTail_third_eq m (k + 1), binomTailThirdNum_succ_succ m k]
      push_cast
      have h3m : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      rw [pow_succ]
      field_simp [h3m]
      ring

/-- **Exact `r = 41` vs `r = 39` Witnesses (`[GM21-E1]`):**
At `p = 1 / 3`, `41`-fold majority clears error `1 / 72` (`0.013515 ≤ 1/72`), whereas `39`-fold
majority strictly fails (`0.015496 > 1/72`). -/
theorem exact_r41_and_r39_witnesses :
    binomTail 41 21 (1 / 3 : ℝ) ≤ 1 / 72 ∧ 1 / 72 < binomTail 39 20 (1 / 3 : ℝ) := by
  have h41_nat : 72 * binomTailThirdNum 41 21 ≤ 3 ^ 41 := by decide
  have h39_nat : 3 ^ 39 < 72 * binomTailThirdNum 39 20 := by decide
  rw [binomTail_third_eq, binomTail_third_eq]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 72), one_mul]
    have h41_r : ((72 * binomTailThirdNum 41 21 : Nat) : ℝ) ≤ ((3 ^ 41 : Nat) : ℝ) := by
      exact_mod_cast h41_nat
    push_cast at h41_r ⊢; linarith
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 72) (by positivity), one_mul]
    have h39_r : ((3 ^ 39 : Nat) : ℝ) < ((72 * binomTailThirdNum 39 20 : Nat) : ℝ) := by
      exact_mod_cast h39_nat
    push_cast at h39_r ⊢; linarith

/-- **Exact `41`-Fold Majority Amplification (`1 / 3 → 1 / 72`, `[GM21-E1]`):**
Repeating any depth-`d` `1/3`-error randomized decision tree for `g : PromiseBool m` independently
`41` times and taking majority yields error at most `1 / 72` in depth `41 * d`. -/
theorem promise_majority_amplify_41_seventy_second {m d : Nat} {g : PromiseBool m}
    (hdt : HasPromiseRandDTDepth g (1 / 3) d) :
    HasPromiseRandDTDepth g (1 / 72) (41 * d) := by
  classical
  obtain ⟨T, hTdep, hTerr⟩ := hdt
  let Tmaj : RandDT m Bool := (FinDist.iidList 41 T).map majorityDT
  refine ⟨Tmaj, ?_, fun z => ?_⟩
  · refine RandDT.depth_le_of_all Tmaj _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hlen := iidList_entry_length T 41 e₀ he₀
    have hmem : ∀ t ∈ e₀.2, dtDepth t ≤ d := fun t ht => by
      obtain ⟨w, hw⟩ := iidList_entry_mem T 41 e₀ he₀ t ht
      exact Nat.le_trans (T.dtDepth_le_depth (w, t) hw) hTdep
    rw [← hlen]
    exact majorityDT_depth_le d e₀.2 hmem
  · by_cases hz : g.dom z
    · have htail := majorityDT_relErr_le_tail T g hz 20
      rw [iidList_filter_tail_eq_binomTail] at htail
      have hprob : T.prob (fun t => decide (t.eval z ≠ g.val z)) ≤ 1 / 3 := by
        rw [prob_fail_eq_relErr T g hz]; exact hTerr z
      have hp0 : 0 ≤ T.prob (fun t => decide (t.eval z ≠ g.val z)) := (T.prob_bounds _).1
      have hmono := binomTail_mono_p hp0 hprob (by norm_num : (1 / 3 : ℝ) ≤ 1) 41 21
      exact le_trans htail (le_trans hmono exact_r41_and_r39_witnesses.1)
    · have h0 : Tmaj.relErrProb g.promiseRel z = 0 := by
        dsimp only [RandDT.relErrProb]
        have hcon : Tmaj.expect (fun t => if g.promiseRel z (t.eval z) then (0 : ℝ) else 1) =
            Tmaj.expect (fun _ => 0) :=
          Tmaj.expect_congr fun e _ => by
            have hpr : g.promiseRel z (e.2.eval z) := fun hd => absurd hd hz
            simp [hpr]
        rw [hcon, Tmaj.expect_const]
      rw [h0]; norm_num

end PNP.GM21PromiseAbortMinimaxCore
