/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Hema87StrongExpHierCore
import PNP.BF99OneSidedTwoSidedCore
import PNP.BF99BPPInPRPSeparationCore
import PNP.BF99ProbabilisticErrorGapTheorem
import PNP.ClockedCF91BF99AndKV87SpaceRepair

/-!
# Clocked Buhrman–Fortnow (1999) Unified Relativized Probabilistic Oracle Repair

This module completes the clean-room clocked soundness repair of Harry Buhrman and Lance Fortnow,
*"One-Sided Versus Two-Sided Error in Probabilistic Computation"*, *STACS 1999*, LNCS **1563**,
pp. 100-109 (`doi:10.1007/3-540-49116-3_9`), resolving the uncountable-machine collapse exhibited
in `PNP.ClockedCF91BF99AndKV87SpaceRepair` (`bf99_legacy_inP_collapses_to_all`) by replacing the
uncountable `ProbOracleMachine` carrier with a single unified, strictly `Type 0`, `Countable`
clocked probabilistic oracle machine space `ClockedProbOracleMachine`.

## Main Results

1. **Unified Countable Machine Space (`ClockedProbOracleMachine`):**
   Embeds every concrete clocked `PNP.Hema87.OracleProg` (with explicit polynomial coin and step
   clocks compiled to adaptive query trees via `Hema87.buildQueryTree` and clamped to the declared
   polynomial depth/query-length envelope) together with uniform finite-code probabilistic machine
   combinators (`density`, `queryAux`, `complement`, `liftToBase`, `liftToAux`, `orAmplify`,
   `andAmplify`, `majorityAmplify`, `slUncovered`, `slShiftSampler`, `slComposeCoRP`, `retagAux`,
   `composeDetAux`, `tagDispatch`). Every `ClockedProbOracleMachine` compiles deterministically to a
   `BF99OneSidedTwoSidedCore.ProbOracleMachine`, and the full space is strictly `Type 0` and
   `Countable`.
2. **Countable Anti-Collapse (`clocked_bf99_anti_collapse`):**
   For EVERY oracle `A`, there exist languages outside `InClockedP A`, `InClockedRP A`,
   `InClockedCoRP A`, `InClockedZPP A`, `InClockedBPP A`, and `InClockedNP A`.
3. **Unified Positive Lattice Inclusions and Collapses (`clocked_bf99_positive_inclusions_summary`):**
   Within the single `ClockedProbOracleMachine` carrier for EVERY oracle `A`:
   - `P^A ⊆ ZPP^A = RP^A ∩ coRP^A ⊆ RP^A ∪ coRP^A ⊆ BPP^A`, `RP^A ⊆ NP^A`, `coRP^A ⊆ coNP^A`,
   - `P^{P^A} = P^A`, `RP^{P^A} = RP^A`, `coRP^{P^A} = coRP^A`, `ZPP^{P^A} = ZPP^A`, `NP^{P^A} = NP^A`,
   - `BPP^A ⊆ RP^{PromiseRP^A}`, `BPP^A ⊆ coRP^{PromiseRP^A}`, `BPP^A ⊆ ZPP^{PromiseRP^A}`,
   - `BPP^A ⊆ ZPP^{NP^A}`,
   - Conditional collapses: `P^A = NP^A → BPP^A = P^A`, `NP^A = ZPP^A → BPP^A = ZPP^A`,
     `PromiseRP^A ⊆ P^A → BPP^A = P^A`, `PromiseRP^A ⊆ ZPP^A → BPP^A = ZPP^A`, and
     `PromiseRP^A ⊆ coRP^A → BPP^A = ZPP^A`.
4. **Unified Relativized Oracle Separations & Promise-vs-Language Dichotomy:**
   - `clocked_bf99_oracle_bpp_not_in_rp_cup_corp`: `∃ A L, InClockedBPP A L ∧ ¬ InClockedRP A L ∧ ¬ InClockedCoRP A L`.
   - `clocked_bf99_oracle_bpp_not_in_p_rp`: `∃ B L, InClockedBPP B L ∧ ¬ InClockedP_RP B L`.
   - `clocked_bf99_promise_vs_language_rp_gap`: exhibits ONE oracle `B` simultaneously witnessing
     `∀ L, InClockedBPP B L → InClockedRP_PromiseRP B L ∧ InClockedZPP_NP B L`,
     `∃ L, InClockedBPP B L ∧ ¬ InClockedP_RP B L ∧ ¬ InClockedRP B L ∧ ¬ InClockedZPP B L ∧ ¬ InClockedP B L`,
     `¬ ClockedPromiseRPInP B`, and `¬ ClockedPromiseRPInCoRP B` — all in ONE unified carrier.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedBF99ProbabilisticOracleRepair

open scoped BigOperators
open PNP.BF99OneSidedTwoSidedCore
open PNP.BF99BPPInPRPSeparationCore
open PNP.BF99ProbabilisticErrorGapTheorem
open PNP.ClockedCF91BF99AndKV87SpaceRepair

/-! ## Section 1: `Hema87.OracleProg` Bridge and Proof-Free Machine Combinators -/

section MachineCombinators

/-- Converts an adaptive `Hema87.OracleQueryTree` into a `BF99OneSidedTwoSidedCore.QueryTree`. -/
def oracleQueryTreeToBF99 : PNP.Hema87.OracleQueryTree → QueryTree
  | .leaf b => .ret b
  | .branch q f t => .query q (oracleQueryTreeToBF99 f) (oracleQueryTreeToBF99 t)

/-- `oracleQueryTreeToBF99` preserves evaluation identically on every oracle `A`. -/
@[simp] theorem oracleQueryTreeToBF99_eval (A : Oracle) :
    ∀ T : PNP.Hema87.OracleQueryTree, (oracleQueryTreeToBF99 T).eval A = T.eval A
  | .leaf _ => rfl
  | .branch q f t => by
    simp only [oracleQueryTreeToBF99, QueryTree.eval, PNP.Hema87.OracleQueryTree.eval,
      oracleQueryTreeToBF99_eval A f, oracleQueryTreeToBF99_eval A t]

/-- `oracleQueryTreeToBF99` preserves adaptive query depth identically. -/
@[simp] theorem oracleQueryTreeToBF99_depth :
    ∀ T : PNP.Hema87.OracleQueryTree, (oracleQueryTreeToBF99 T).depth = T.depth
  | .leaf _ => rfl
  | .branch q f t => by
    simp [oracleQueryTreeToBF99, QueryTree.depth, PNP.Hema87.OracleQueryTree.depth,
      oracleQueryTreeToBF99_depth f, oracleQueryTreeToBF99_depth t]

/-- `oracleQueryTreeToBF99` preserves maximum query length identically. -/
@[simp] theorem oracleQueryTreeToBF99_maxQueryLen :
    ∀ T : PNP.Hema87.OracleQueryTree, (oracleQueryTreeToBF99 T).maxQueryLen = T.maxQueryLen
  | .leaf _ => rfl
  | .branch q f t => by
    simp [oracleQueryTreeToBF99, QueryTree.maxQueryLen, PNP.Hema87.OracleQueryTree.maxQueryLen,
      oracleQueryTreeToBF99_maxQueryLen f, oracleQueryTreeToBF99_maxQueryLen t]

/-- Clamps a `QueryTree` to explicit depth cap `d` and query-length cap `l` (returning `false` if
a branch exceeds either budget). -/
def clampQueryTree (d l : ℕ) : QueryTree → QueryTree
  | .ret b => .ret b
  | .query q f t =>
    match d with
    | 0 => .ret false
    | d + 1 =>
      if q.length ≤ l then .query q (clampQueryTree d l f) (clampQueryTree d l t)
      else .ret false

/-- `clampQueryTree d l T` always has depth at most `d`. -/
theorem clampQueryTree_depth_le :
    ∀ (d l : ℕ) (T : QueryTree), (clampQueryTree d l T).depth ≤ d
  | _, _, .ret _ => by simp [clampQueryTree, QueryTree.depth]
  | 0, _, .query _ _ _ => le_rfl
  | d + 1, l, .query q f t => by
    unfold clampQueryTree
    split_ifs
    · simp only [QueryTree.depth]
      have hf := clampQueryTree_depth_le d l f
      have ht := clampQueryTree_depth_le d l t
      omega
    · exact Nat.zero_le _

/-- `clampQueryTree d l T` always has maximum query length at most `l`. -/
theorem clampQueryTree_maxQueryLen_le :
    ∀ (d l : ℕ) (T : QueryTree), (clampQueryTree d l T).maxQueryLen ≤ l
  | _, _, .ret _ => by simp [clampQueryTree, QueryTree.maxQueryLen]
  | 0, _, .query _ _ _ => Nat.zero_le _
  | d + 1, l, .query q f t => by
    unfold clampQueryTree
    split_ifs with hq
    · simp only [QueryTree.maxQueryLen]
      exact max_le hq (max_le (clampQueryTree_maxQueryLen_le d l f)
        (clampQueryTree_maxQueryLen_le d l t))
    · exact Nat.zero_le _

/-- Whenever `T.depth ≤ d` and `T.maxQueryLen ≤ l`, `clampQueryTree d l T = T`. -/
theorem clampQueryTree_eq_self :
    ∀ (d l : ℕ) (T : QueryTree), T.depth ≤ d → T.maxQueryLen ≤ l →
      clampQueryTree d l T = T
  | _, _, .ret _, _, _ => by simp [clampQueryTree]
  | 0, _, .query _ _ _, hd, _ => by simp [QueryTree.depth] at hd
  | d + 1, l, .query q f t, hd, hl => by
    simp only [QueryTree.depth, QueryTree.maxQueryLen] at hd hl
    have hq : q.length ≤ l := le_trans (le_max_left _ _) hl
    have hft : max f.maxQueryLen t.maxQueryLen ≤ l := le_trans (le_max_right _ _) hl
    unfold clampQueryTree
    simp only [hq, ↓reduceIte]
    rw [clampQueryTree_eq_self d l f (by omega) (le_trans (le_max_left _ _) hft),
        clampQueryTree_eq_self d l t (by omega) (le_trans (le_max_right _ _) hft)]

/-- Compiles any concrete `Hema87.OracleProg` with polynomial coin parameters `(coinC, coinD)` and
polynomial step/query clock `(timeC, timeD)` into a `ProbOracleMachine`. -/
def progToProbOracleMachine (p : PNP.Hema87.OracleProg) (coinC coinD timeC timeD : ℕ) :
    ProbOracleMachine where
  polyCoeff := max coinC timeC
  polyExp := max coinD timeD
  coinBound n := polyBound coinC coinD n
  coinBound_le _ := polyBound_mono_cd (le_max_left _ _) (le_max_left _ _)
  tree x r :=
    let B := polyBound (max coinC timeC) (max coinD timeD) x.length
    let T := polyBound timeC timeD x.length
    let inp := PNP.OracleComplexityClasses.pairWord x (bitsOfFin (polyBound coinC coinD x.length) r)
    clampQueryTree B B (oracleQueryTreeToBF99 (PNP.Hema87.buildQueryTree T p inp []))
  depth_le _ _ := clampQueryTree_depth_le _ _ _
  qlen_le _ _ := clampQueryTree_maxQueryLen_le _ _ _

/-- Zero-coin deterministic projection of any `ProbOracleMachine`: evaluates `M` on coin `0`,
agreeing identically with `M` whenever `∀ n, M.coinBound n = 0`. -/
def detZeroCoin (M : ProbOracleMachine) : ProbOracleMachine where
  polyCoeff := M.polyCoeff
  polyExp := M.polyExp
  coinBound _ := 0
  coinBound_le _ := Nat.zero_le _
  tree x _ := M.tree x ⟨0, Nat.two_pow_pos _⟩
  depth_le x _ := M.depth_le x _
  qlen_le x _ := M.qlen_le x _

/-- `detZeroCoin M` always has `coinBound = 0`. -/
theorem detZeroCoin_coinBound (M : ProbOracleMachine) (n : ℕ) :
    (detZeroCoin M).coinBound n = 0 := rfl

/-- Whenever `M` is deterministic (`DecidesDet M A L`), `detZeroCoin M` decides `L` identically. -/
theorem decidesDet_detZeroCoin {M : ProbOracleMachine} {A : Oracle} {L : Language}
    (hM : DecidesDet M A L) : DecidesDet (detZeroCoin M) A L := by
  refine ⟨fun _ => rfl, fun x => ?_⟩
  rw [← hM.2 x]
  unfold accProb accCount evalRun detZeroCoin
  have hc0 : M.coinBound x.length = 0 := hM.1 x.length
  have hcard :
      (Finset.univ.filter fun r : Fin (2 ^ 0) => (M.tree x ⟨0, Nat.two_pow_pos _⟩).eval A = true).card =
      (Finset.univ.filter fun r : Fin (2 ^ M.coinBound x.length) => (M.tree x r).eval A = true).card := by
    refine Finset.card_bij (fun _ _ => ⟨0, Nat.two_pow_pos _⟩) ?_ ?_ ?_
    · intro _ hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ _, hr.2⟩
    · intro a _ b _ _
      ext; omega
    · intro r hr
      have hr0 : r = ⟨0, Nat.two_pow_pos _⟩ := by
        apply Fin.ext
        have h1 : (r : ℕ) < 1 := by simpa [hc0] using r.isLt
        change (r : ℕ) = 0
        omega
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, hr0.symm⟩
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ _, hr0 ▸ hr.2⟩
  simp only [hc0, hcard]

/-- Proof-free wrapper for `composeDetAuxMachine` substituting `detZeroCoin D` into auxiliary
queries of `M`. -/
def composeDetAuxSafe (M D : ProbOracleMachine) : ProbOracleMachine :=
  composeDetAuxMachine M (detZeroCoin D) (detZeroCoin_coinBound D)

/-- Exact acceptance probability preservation of `composeDetAuxSafe M D` whenever `DecidesDet D A E`. -/
theorem accProb_composeDetAuxSafe {M D : ProbOracleMachine} {A : Oracle} {E : Language}
    (hD : DecidesDet D A E) (x : Word) :
    accProb (composeDetAuxSafe M D) A x = accProb M (oracleSum A E) x :=
  accProb_composeDetAuxMachine (decidesDet_detZeroCoin hD) x

/-- Tagged disjoint-sum machine `tagDispatchMachine M₀ M₁`: runs `M₀` on `false :: u`, `M₁` on
`true :: u`, and rejects `[]`. -/
def tagDispatchMachine (M₀ M₁ : ProbOracleMachine) : ProbOracleMachine where
  polyCoeff := M₀.polyCoeff + M₁.polyCoeff
  polyExp := max M₀.polyExp M₁.polyExp
  coinBound n := polyBound (M₀.polyCoeff + M₁.polyCoeff) (max M₀.polyExp M₁.polyExp) n
  coinBound_le _ := le_rfl
  tree w r :=
    match w with
    | [] => QueryTree.ret false
    | false :: u =>
      have hle : M₀.coinBound u.length ≤
          polyBound (M₀.polyCoeff + M₁.polyCoeff) (max M₀.polyExp M₁.polyExp) (u.length + 1) :=
        le_trans (M₀.coinBound_le u.length)
          (le_trans (polyBound_mono_n (Nat.le_succ u.length))
            (polyBound_mono_cd (Nat.le_add_right _ _) (le_max_left _ _)))
      M₀.tree u (truncCoins hle r)
    | true :: u =>
      have hle : M₁.coinBound u.length ≤
          polyBound (M₀.polyCoeff + M₁.polyCoeff) (max M₀.polyExp M₁.polyExp) (u.length + 1) :=
        le_trans (M₁.coinBound_le u.length)
          (le_trans (polyBound_mono_n (Nat.le_succ u.length))
            (polyBound_mono_cd (Nat.le_add_left _ _) (le_max_right _ _)))
      M₁.tree u (truncCoins hle r)
  depth_le w r := by
    cases w with
    | nil => simp [QueryTree.depth]
    | cons b u =>
      cases b with
      | false =>
        exact le_trans (M₀.depth_le u _)
          (le_trans (polyBound_mono_n (Nat.le_succ u.length))
            (polyBound_mono_cd (Nat.le_add_right _ _) (le_max_left _ _)))
      | true =>
        exact le_trans (M₁.depth_le u _)
          (le_trans (polyBound_mono_n (Nat.le_succ u.length))
            (polyBound_mono_cd (Nat.le_add_left _ _) (le_max_right _ _)))
  qlen_le w r := by
    cases w with
    | nil => simp [QueryTree.maxQueryLen]
    | cons b u =>
      cases b with
      | false =>
        exact le_trans (M₀.qlen_le u _)
          (le_trans (polyBound_mono_n (Nat.le_succ u.length))
            (polyBound_mono_cd (Nat.le_add_right _ _) (le_max_left _ _)))
      | true =>
        exact le_trans (M₁.qlen_le u _)
          (le_trans (polyBound_mono_n (Nat.le_succ u.length))
            (polyBound_mono_cd (Nat.le_add_left _ _) (le_max_right _ _)))

/-- Exact acceptance probability of `tagDispatchMachine M₀ M₁` on `[]`, `false :: u`, and `true :: u`. -/
theorem accProb_tagDispatchMachine (M₀ M₁ : ProbOracleMachine) (A : Oracle) :
    accProb (tagDispatchMachine M₀ M₁) A [] = 0 ∧
    (∀ u : Word, accProb (tagDispatchMachine M₀ M₁) A (false :: u) = accProb M₀ A u) ∧
    (∀ u : Word, accProb (tagDispatchMachine M₀ M₁) A (true :: u) = accProb M₁ A u) := by
  refine ⟨by rw [accProb_eq_zero_iff]; intro _; rfl, fun u => ?_, fun u => ?_⟩
  · have hle : M₀.coinBound u.length ≤
        polyBound (M₀.polyCoeff + M₁.polyCoeff) (max M₀.polyExp M₁.polyExp) (u.length + 1) :=
      le_trans (M₀.coinBound_le u.length)
        (le_trans (polyBound_mono_n (Nat.le_succ u.length))
          (polyBound_mono_cd (Nat.le_add_right _ _) (le_max_left _ _)))
    unfold accProb accCount evalRun tagDispatchMachine
    exact prob_truncCoins hle (fun s => evalRun M₀ A u s)
  · have hle : M₁.coinBound u.length ≤
        polyBound (M₀.polyCoeff + M₁.polyCoeff) (max M₀.polyExp M₁.polyExp) (u.length + 1) :=
      le_trans (M₁.coinBound_le u.length)
        (le_trans (polyBound_mono_n (Nat.le_succ u.length))
          (polyBound_mono_cd (Nat.le_add_left _ _) (le_max_right _ _)))
    unfold accProb accCount evalRun tagDispatchMachine
    exact prob_truncCoins hle (fun s => evalRun M₁ A u s)

end MachineCombinators

/-! ## Section 2: Unified `Type 0`, `Countable` `ClockedProbOracleMachine` Carrier -/

section ClockedCarrier

/-- Strictly `Type 0`, `Countable` unified clocked probabilistic oracle machine syntax: embeds all
concrete `Hema87.OracleProg` clocked oracle programs together with standard uniform polynomial-time
oracle machine combinators (`density`, `queryAux`, `complement`, `liftToBase`, `liftToAux`,
`orAmplify`, `andAmplify`, `majorityAmplify`, `slUncovered`, `slShiftSampler`, `slComposeCoRP`,
`retagAux`, `composeDetAux`, `tagDispatch`). -/
inductive ClockedProbOracleMachine : Type where
  -- Arbitrary clocked `Hema87.OracleProg` with polynomial coin and step/query bounds.
  | ofProg (p : PNP.Hema87.OracleProg) (coinC coinD timeC timeD : ℕ)
  -- The single-query `(1/4, 3/4)` density `BPP` verifier `densityBPP`.
  | density
  -- The single-query deterministic auxiliary oracle reader `queryAuxMachine`.
  | queryAux
  -- Output-bit negation (`complementMachine`).
  | complement (M : ClockedProbOracleMachine)
  -- Lift base-oracle queries into the left branch of `oracleSum`.
  | liftToBase (M : ClockedProbOracleMachine)
  -- Lift base-oracle queries into the right branch of `oracleSum`.
  | liftToAux (M : ClockedProbOracleMachine)
  -- `k`-fold independent `OR`-amplification (`orAmplify`).
  | orAmplify (M : ClockedProbOracleMachine) (k : ℕ)
  -- `k`-fold independent `AND`-amplification (`andAmplify`).
  | andAmplify (M : ClockedProbOracleMachine) (k : ℕ)
  -- `(2 * k + 1)`-fold independent majority amplification (`majorityAmplify`).
  | majorityAmplify (M : ClockedProbOracleMachine) (k : ℕ)
  -- Sipser–Lautemann uncovered-point `PromiseRP` verifier (`slUncoveredVerifier`).
  | slUncovered (M : ClockedProbOracleMachine)
  -- Sipser–Lautemann shift-sampling `RP` machine (`slShiftSamplerMachine`).
  | slShiftSampler (M : ClockedProbOracleMachine)
  -- `3`-fold amplified shift-sampler composition with a `coRP` separator (`slComposeCoRPMachine`).
  | slComposeCoRP (M N : ClockedProbOracleMachine)
  -- Auxiliary-query retagging into a tagged disjoint sum (`retagAuxMachine`).
  | retagAux (M : ClockedProbOracleMachine) (tag : Bool)
  -- Deterministic auxiliary oracle substitution (`composeDetAuxSafe`).
  | composeDetAux (M D : ClockedProbOracleMachine)
  -- Tagged disjoint-sum dispatcher (`tagDispatchMachine`).
  | tagDispatch (M₀ M₁ : ClockedProbOracleMachine)

/-- Compiles any `ClockedProbOracleMachine` to its underlying `ProbOracleMachine`. -/
def ClockedProbOracleMachine.toMachine : ClockedProbOracleMachine → ProbOracleMachine
  | .ofProg p cC cD tC tD => progToProbOracleMachine p cC cD tC tD
  | .density => densityBPP
  | .queryAux => queryAuxMachine
  | .complement M => complementMachine M.toMachine
  | .liftToBase M => liftToBaseOracle M.toMachine
  | .liftToAux M => liftToAuxOracle M.toMachine
  | .orAmplify M k => BF99OneSidedTwoSidedCore.orAmplify M.toMachine k
  | .andAmplify M k => BF99OneSidedTwoSidedCore.andAmplify M.toMachine k
  | .majorityAmplify M k => BF99OneSidedTwoSidedCore.majorityAmplify M.toMachine k
  | .slUncovered M => slUncoveredVerifier M.toMachine
  | .slShiftSampler M => slShiftSamplerMachine M.toMachine
  | .slComposeCoRP M N => slComposeCoRPMachine M.toMachine N.toMachine
  | .retagAux M tag => retagAuxMachine M.toMachine tag
  | .composeDetAux M D => composeDetAuxSafe M.toMachine D.toMachine
  | .tagDispatch M₀ M₁ => tagDispatchMachine M₀.toMachine M₁.toMachine

/-- Explicit injective Gödel numbering `ClockedProbOracleMachine → ℕ`. -/
def ClockedProbOracleMachine.encode : ClockedProbOracleMachine → ℕ
  | .ofProg p cC cD tC tD =>
    Nat.pair 0 (Nat.pair (PNP.Hema87.encodeProg p) (Nat.pair cC (Nat.pair cD (Nat.pair tC tD))))
  | .density => Nat.pair 1 0
  | .queryAux => Nat.pair 2 0
  | .complement M => Nat.pair 3 M.encode
  | .liftToBase M => Nat.pair 4 M.encode
  | .liftToAux M => Nat.pair 5 M.encode
  | .orAmplify M k => Nat.pair 6 (Nat.pair M.encode k)
  | .andAmplify M k => Nat.pair 7 (Nat.pair M.encode k)
  | .majorityAmplify M k => Nat.pair 8 (Nat.pair M.encode k)
  | .slUncovered M => Nat.pair 9 M.encode
  | .slShiftSampler M => Nat.pair 10 M.encode
  | .slComposeCoRP M N => Nat.pair 11 (Nat.pair M.encode N.encode)
  | .retagAux M tag => Nat.pair 12 (Nat.pair M.encode (if tag then 1 else 0))
  | .composeDetAux M D => Nat.pair 13 (Nat.pair M.encode D.encode)
  | .tagDispatch M₀ M₁ => Nat.pair 14 (Nat.pair M₀.encode M₁.encode)

private theorem nat_pair_inj {a₁ b₁ a₂ b₂ : ℕ} (h : Nat.pair a₁ b₁ = Nat.pair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hu := congrArg Nat.unpair h
  simpa [Nat.unpair_pair] using hu

/-- `ClockedProbOracleMachine.encode` is injective. -/
theorem ClockedProbOracleMachine.encode_injective :
    Function.Injective ClockedProbOracleMachine.encode := by
  intro M₁
  induction M₁ with
  | ofProg p₁ cC₁ cD₁ tC₁ tD₁ =>
    intro M₂ h; cases M₂ with
    | ofProg p₂ cC₂ cD₂ tC₂ tD₂ =>
      obtain ⟨_, h1⟩ := nat_pair_inj h
      obtain ⟨hp, h2⟩ := nat_pair_inj h1
      obtain ⟨hcC, h3⟩ := nat_pair_inj h2
      obtain ⟨hcD, h4⟩ := nat_pair_inj h3
      obtain ⟨htC, htD⟩ := nat_pair_inj h4
      rw [PNP.Hema87.encodeProg_injective hp, hcC, hcD, htC, htD]
    | _ => simp [encode] at h
  | density =>
    intro M₂ h; cases M₂ with
    | density => rfl
    | _ => simp [encode] at h
  | queryAux =>
    intro M₂ h; cases M₂ with
    | queryAux => rfl
    | _ => simp [encode] at h
  | complement M₁ ih =>
    intro M₂ h; cases M₂ with
    | complement M₂ => exact congrArg _ (ih (nat_pair_inj h).2)
    | _ => simp [encode] at h
  | liftToBase M₁ ih =>
    intro M₂ h; cases M₂ with
    | liftToBase M₂ => exact congrArg _ (ih (nat_pair_inj h).2)
    | _ => simp [encode] at h
  | liftToAux M₁ ih =>
    intro M₂ h; cases M₂ with
    | liftToAux M₂ => exact congrArg _ (ih (nat_pair_inj h).2)
    | _ => simp [encode] at h
  | orAmplify M₁ k₁ ih =>
    intro M₂ h; cases M₂ with
    | orAmplify M₂ k₂ =>
      obtain ⟨hM, hk⟩ := nat_pair_inj (nat_pair_inj h).2
      rw [ih hM, hk]
    | _ => simp [encode] at h
  | andAmplify M₁ k₁ ih =>
    intro M₂ h; cases M₂ with
    | andAmplify M₂ k₂ =>
      obtain ⟨hM, hk⟩ := nat_pair_inj (nat_pair_inj h).2
      rw [ih hM, hk]
    | _ => simp [encode] at h
  | majorityAmplify M₁ k₁ ih =>
    intro M₂ h; cases M₂ with
    | majorityAmplify M₂ k₂ =>
      obtain ⟨hM, hk⟩ := nat_pair_inj (nat_pair_inj h).2
      rw [ih hM, hk]
    | _ => simp [encode] at h
  | slUncovered M₁ ih =>
    intro M₂ h; cases M₂ with
    | slUncovered M₂ => exact congrArg _ (ih (nat_pair_inj h).2)
    | _ => simp [encode] at h
  | slShiftSampler M₁ ih =>
    intro M₂ h; cases M₂ with
    | slShiftSampler M₂ => exact congrArg _ (ih (nat_pair_inj h).2)
    | _ => simp [encode] at h
  | slComposeCoRP M₁ N₁ ihM ihN =>
    intro M₂ h; cases M₂ with
    | slComposeCoRP M₂ N₂ =>
      obtain ⟨hM, hN⟩ := nat_pair_inj (nat_pair_inj h).2
      rw [ihM hM, ihN hN]
    | _ => simp [encode] at h
  | retagAux M₁ t₁ ih =>
    intro M₂ h; cases M₂ with
    | retagAux M₂ t₂ =>
      obtain ⟨hM, ht⟩ := nat_pair_inj (nat_pair_inj h).2
      have hteq : t₁ = t₂ := by cases t₁ <;> cases t₂ <;> simp at ht ⊢
      rw [ih hM, hteq]
    | _ => simp [encode] at h
  | composeDetAux M₁ D₁ ihM ihD =>
    intro M₂ h; cases M₂ with
    | composeDetAux M₂ D₂ =>
      obtain ⟨hM, hD⟩ := nat_pair_inj (nat_pair_inj h).2
      rw [ihM hM, ihD hD]
    | _ => simp [encode] at h
  | tagDispatch M₀ M₁ ih0 ih1 =>
    intro M₂ h; cases M₂ with
    | tagDispatch M₀' M₁' =>
      obtain ⟨h0, h1⟩ := nat_pair_inj (nat_pair_inj h).2
      rw [ih0 h0, ih1 h1]
    | _ => simp [encode] at h

/-- `ClockedProbOracleMachine` is `Countable`. -/
instance instCountableClockedProbOracleMachine : Countable ClockedProbOracleMachine :=
  ClockedProbOracleMachine.encode_injective.countable

/-- `ClockedProbOracleMachine` is `Nonempty`. -/
instance instNonemptyClockedProbOracleMachine : Nonempty ClockedProbOracleMachine :=
  ⟨.density⟩

/-! ### Unified Clocked Relativized Complexity Classes -/

/-- Unified clocked relativized `P^A`. -/
def InClockedP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ClockedProbOracleMachine, DecidesDet M.toMachine A L

/-- Unified clocked relativized `RP^A`. -/
def InClockedRP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ClockedProbOracleMachine, DecidesRP M.toMachine A L

/-- Unified clocked relativized `coRP^A`. -/
def InClockedCoRP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ClockedProbOracleMachine, DecidesCoRP M.toMachine A L

/-- Unified clocked relativized `ZPP^A = RP^A ∩ coRP^A`. -/
def InClockedZPP (A : Oracle) (L : Language) : Prop :=
  InClockedRP A L ∧ InClockedCoRP A L

/-- Unified clocked relativized `BPP^A`. -/
def InClockedBPP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ClockedProbOracleMachine, DecidesBPP M.toMachine A L

/-- Unified clocked relativized `NP^A`. -/
def InClockedNP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ClockedProbOracleMachine, DecidesNP M.toMachine A L

/-- Unified clocked relativized `coNP^A`. -/
def InClockedCoNP (A : Oracle) (L : Language) : Prop :=
  InClockedNP A (fun x => !(L x))

/-- Unified clocked relativized `PromiseRP^A`. -/
def InClockedPromiseRP (A : Oracle) (P : PromiseProblem) : Prop :=
  ∃ M : ClockedProbOracleMachine, DecidesPromiseRP M.toMachine A P

/-- Unified clocked relativized `PromiseBPP^A`. -/
def InClockedPromiseBPP (A : Oracle) (P : PromiseProblem) : Prop :=
  ∃ M : ClockedProbOracleMachine, DecidesPromiseBPP M.toMachine A P

/-- Unified clocked relativized `P^{RP^A}`. -/
def InClockedP_RP (A : Oracle) (L : Language) : Prop :=
  ∃ E : Language, InClockedRP A E ∧ InClockedP (oracleSum A E) L

/-- Unified clocked relativized `ZPP^{NP^A}`. -/
def InClockedZPP_NP (A : Oracle) (L : Language) : Prop :=
  ∃ E : Language, InClockedNP A E ∧ InClockedZPP (oracleSum A E) L

/-- Unified clocked relativized `RP^{PromiseRP^A}`. -/
def InClockedRP_PromiseRP (A : Oracle) (L : Language) : Prop :=
  ∃ P : PromiseProblem, InClockedPromiseRP A P ∧
    ∃ M : ClockedProbOracleMachine, ∀ O : Oracle, SolvesPromise O P →
      DecidesRP M.toMachine (oracleSum A O) L

/-- Unified clocked relativized `coRP^{PromiseRP^A}`. -/
def InClockedCoRP_PromiseRP (A : Oracle) (L : Language) : Prop :=
  ∃ P : PromiseProblem, InClockedPromiseRP A P ∧
    ∃ M : ClockedProbOracleMachine, ∀ O : Oracle, SolvesPromise O P →
      DecidesCoRP M.toMachine (oracleSum A O) L

/-- Unified clocked relativized `ZPP^{PromiseRP^A} = RP^{PromiseRP^A} ∩ coRP^{PromiseRP^A}`. -/
def InClockedZPP_PromiseRP (A : Oracle) (L : Language) : Prop :=
  InClockedRP_PromiseRP A L ∧ InClockedCoRP_PromiseRP A L

/-- Unified clocked collapse hypothesis `PromiseRP^A ⊆ P^A`. -/
def ClockedPromiseRPInP (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InClockedPromiseRP A P →
    ∃ O : Language, SolvesPromise O P ∧ InClockedP A O

/-- Unified clocked collapse hypothesis `PromiseRP^A ⊆ coRP^A`. -/
def ClockedPromiseRPInCoRP (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InClockedPromiseRP A P →
    ∃ O : Language, SolvesPromise O P ∧ InClockedCoRP A O

/-- Unified clocked collapse hypothesis `PromiseRP^A ⊆ ZPP^A`. -/
def ClockedPromiseRPInZPP (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InClockedPromiseRP A P →
    ∃ O : Language, SolvesPromise O P ∧ InClockedZPP A O

/-! ### Countable Anti-Collapse for All Relativized Classes -/

private theorem exists_lang_not_decided_by_countable {α : Type} [Countable α]
    (P : α → Language → Prop)
    (huniq : ∀ a L₁ L₂, P a L₁ → P a L₂ → L₁ = L₂) :
    ∃ L : Language, ∀ a : α, ¬ P a L := by
  classical
  by_cases hne : Nonempty α
  · obtain ⟨g, hg⟩ := exists_surjective_nat α
    let diag : Language := fun x =>
      if h : ∃ L : Language, P (g x.length) L then !(Classical.choose h x) else true
    refine ⟨diag, fun a ha => ?_⟩
    obtain ⟨k, rfl⟩ := hg a
    have hex' : ∃ L : Language, P (g (List.replicate k false).length) L := by
      simpa using ⟨diag, ha⟩
    have hch : P (g k) (Classical.choose hex') := by
      simpa using Classical.choose_spec hex'
    have heq : Classical.choose hex' = diag := huniq (g k) _ _ hch ha
    have hval := congrFun heq (List.replicate k false)
    have hdiag : diag (List.replicate k false) = !(Classical.choose hex' (List.replicate k false)) := by
      dsimp only [diag]
      simp only [hex', ↓reduceDIte]
    rw [hdiag] at hval
    cases hc : Classical.choose hex' (List.replicate k false) <;> simp [hc] at hval
  · exact ⟨fun _ => false, fun a _ => hne ⟨a⟩⟩

/-- **Anti-Collapse for Unified Clocked Buhrman–Fortnow Classes (`clocked_bf99_anti_collapse`):**
For EVERY oracle `A`, there exist languages outside `InClockedP A`, `InClockedRP A`,
`InClockedCoRP A`, `InClockedZPP A`, `InClockedBPP A`, and `InClockedNP A` (refuting any
uncountable-carrier collapse). -/
theorem clocked_bf99_anti_collapse (A : Oracle) :
    (∃ L, ¬ InClockedP A L) ∧
    (∃ L, ¬ InClockedRP A L) ∧
    (∃ L, ¬ InClockedCoRP A L) ∧
    (∃ L, ¬ InClockedZPP A L) ∧
    (∃ L, ¬ InClockedBPP A L) ∧
    (∃ L, ¬ InClockedNP A L) := by
  have hBPP : ∃ L, ¬ InClockedBPP A L := by
    obtain ⟨L, hL⟩ := exists_lang_not_decided_by_countable
      (fun (M : ClockedProbOracleMachine) L => DecidesBPP M.toMachine A L)
      (fun M L₁ L₂ h1 h2 => by
        funext x
        cases hv1 : L₁ x <;> cases hv2 : L₂ x
        · rfl
        · have := (h1 x).2 hv1; have := (h2 x).1 hv2; linarith
        · have := (h1 x).1 hv1; have := (h2 x).2 hv2; linarith
        · rfl)
    exact ⟨L, fun ⟨M, hM⟩ => hL M hM⟩
  have hNP : ∃ L, ¬ InClockedNP A L := by
    obtain ⟨L, hL⟩ := exists_lang_not_decided_by_countable
      (fun (M : ClockedProbOracleMachine) L => DecidesNP M.toMachine A L)
      (fun M L₁ L₂ h1 h2 => by
        funext x
        have hiff : L₁ x = true ↔ L₂ x = true := (h1 x).trans (h2 x).symm
        cases hv1 : L₁ x <;> cases hv2 : L₂ x <;> simp_all)
    exact ⟨L, fun ⟨M, hM⟩ => hL M hM⟩
  obtain ⟨L_B, hL_B⟩ := hBPP
  have hRP_sub_BPP : ∀ L, InClockedRP A L → InClockedBPP A L := fun L ⟨M, hM⟩ => by
    refine ⟨.orAmplify M 2, fun x => ?_⟩
    change (L x = true → 1 - 1 / 3 ≤ accProb (BF99OneSidedTwoSidedCore.orAmplify M.toMachine 2) A x) ∧
      (L x = false → accProb (BF99OneSidedTwoSidedCore.orAmplify M.toMachine 2) A x ≤ 1 / 3)
    rw [orAmplify_accProb]
    constructor
    · intro ht
      have hge := (hM x).1 ht
      have hle1 := accProb_le_one M.toMachine A x
      have hsq : (1 - accProb M.toMachine A x) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      norm_num at hsq; linarith
    · intro hf; rw [(hM x).2 hf]; norm_num
  have hCoRP_sub_BPP : ∀ L, InClockedCoRP A L → InClockedBPP A L := fun L ⟨M, hM⟩ => by
    refine ⟨.andAmplify M 2, fun x => ?_⟩
    change (L x = true → 1 - 1 / 3 ≤ accProb (BF99OneSidedTwoSidedCore.andAmplify M.toMachine 2) A x) ∧
      (L x = false → accProb (BF99OneSidedTwoSidedCore.andAmplify M.toMachine 2) A x ≤ 1 / 3)
    rw [andAmplify_accProb]
    constructor
    · intro ht; rw [(hM x).1 ht]; norm_num
    · intro hf
      have hle := (hM x).2 hf
      have hnn := accProb_nonneg M.toMachine A x
      have hsq : (accProb M.toMachine A x) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
        pow_le_pow_left₀ hnn hle 2
      norm_num at hsq; linarith
  have hP_sub_RP : ∀ L, InClockedP A L → InClockedRP A L := fun L ⟨M, hM⟩ =>
    ⟨M, fun x => ⟨fun ht => by rw [hM.2 x, ht]; norm_num, fun hf => by rw [hM.2 x, hf]; norm_num⟩⟩
  exact ⟨⟨L_B, fun h => hL_B (hRP_sub_BPP _ (hP_sub_RP _ h))⟩,
    ⟨L_B, fun h => hL_B (hRP_sub_BPP _ h)⟩,
    ⟨L_B, fun h => hL_B (hCoRP_sub_BPP _ h)⟩,
    ⟨L_B, fun h => hL_B (hRP_sub_BPP _ h.1)⟩,
    ⟨L_B, hL_B⟩, hNP⟩

end ClockedCarrier

/-! ## Section 3: Unified Positive Lattice Inclusions & Conditional Collapses -/

section PositiveInclusions

/-- `InClockedP A` is closed under complement. -/
theorem inClockedP_compl {A : Oracle} {L : Language} (h : InClockedP A L) :
    InClockedP A (fun x => !(L x)) := by
  rcases h with ⟨M, hcoin, hacc⟩
  refine ⟨.complement M, hcoin, fun x => ?_⟩
  change accProb (complementMachine M.toMachine) A x = _
  rw [accProb_complement, hacc x]
  cases hL : L x <;> simp [hL]

/-- `InClockedRP A L ↔ InClockedCoRP A (fun x => !L x)`. -/
theorem inClockedRP_compl_iff_inClockedCoRP (A : Oracle) (L : Language) :
    InClockedRP A (fun x => !(L x)) ↔ InClockedCoRP A L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨.complement M, fun x => ?_⟩
    change (L x = true → accProb (complementMachine M.toMachine) A x = 1) ∧
      (L x = false → accProb (complementMachine M.toMachine) A x ≤ 1 / 2)
    rw [accProb_complement]
    exact ⟨fun ht => by rw [(hM x).2 (by simp [ht])]; norm_num,
      fun hf => by have := (hM x).1 (by simp [hf]); linarith⟩
  · rintro ⟨M, hM⟩
    refine ⟨.complement M, fun x => ?_⟩
    change ((!(L x)) = true → 1 / 2 ≤ accProb (complementMachine M.toMachine) A x) ∧
      ((!(L x)) = false → accProb (complementMachine M.toMachine) A x = 0)
    rw [accProb_complement]
    constructor
    · intro hnt
      have hf : L x = false := by cases hL : L x <;> simp [hL] at hnt ⊢
      have := (hM x).2 hf; linarith
    · intro hnf
      have ht : L x = true := by cases hL : L x <;> simp [hL] at hnf ⊢
      rw [(hM x).1 ht]; norm_num

/-- `InClockedBPP A` is closed under complement. -/
theorem inClockedBPP_compl {A : Oracle} {L : Language} (h : InClockedBPP A L) :
    InClockedBPP A (fun x => !(L x)) := by
  rcases h with ⟨M, hM⟩
  refine ⟨.complement M, fun x => ?_⟩
  change ((!(L x)) = true → 1 - 1 / 3 ≤ accProb (complementMachine M.toMachine) A x) ∧
    ((!(L x)) = false → accProb (complementMachine M.toMachine) A x ≤ 1 / 3)
  rw [accProb_complement]
  constructor
  · intro hnt
    have hf : L x = false := by cases hL : L x <;> simp [hL] at hnt ⊢
    have := (hM x).2 hf; linarith
  · intro hnf
    have ht : L x = true := by cases hL : L x <;> simp [hL] at hnf ⊢
    have := (hM x).1 ht; linarith

/-- `P^A ⊆ ZPP^A`. -/
theorem inClockedP_subset_inClockedZPP {A : Oracle} {L : Language} (h : InClockedP A L) :
    InClockedZPP A L := by
  rcases h with ⟨M, _, hacc⟩
  exact ⟨⟨M, fun x => ⟨fun ht => by rw [hacc x, ht]; norm_num, fun hf => by rw [hacc x, hf]; norm_num⟩⟩,
    ⟨M, fun x => ⟨fun ht => by rw [hacc x, ht]; norm_num, fun hf => by rw [hacc x, hf]; norm_num⟩⟩⟩

/-- `RP^A ⊆ BPP^A`. -/
theorem inClockedRP_subset_inClockedBPP {A : Oracle} {L : Language} (h : InClockedRP A L) :
    InClockedBPP A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨.orAmplify M 2, fun x => ?_⟩
  change (L x = true → 1 - 1 / 3 ≤ accProb (BF99OneSidedTwoSidedCore.orAmplify M.toMachine 2) A x) ∧
    (L x = false → accProb (BF99OneSidedTwoSidedCore.orAmplify M.toMachine 2) A x ≤ 1 / 3)
  rw [orAmplify_accProb]
  constructor
  · intro ht
    have hge := (hM x).1 ht
    have hle1 := accProb_le_one M.toMachine A x
    have hsq : (1 - accProb M.toMachine A x) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    norm_num at hsq; linarith
  · intro hf; rw [(hM x).2 hf]; norm_num

/-- `coRP^A ⊆ BPP^A`. -/
theorem inClockedCoRP_subset_inClockedBPP {A : Oracle} {L : Language} (h : InClockedCoRP A L) :
    InClockedBPP A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨.andAmplify M 2, fun x => ?_⟩
  change (L x = true → 1 - 1 / 3 ≤ accProb (BF99OneSidedTwoSidedCore.andAmplify M.toMachine 2) A x) ∧
    (L x = false → accProb (BF99OneSidedTwoSidedCore.andAmplify M.toMachine 2) A x ≤ 1 / 3)
  rw [andAmplify_accProb]
  constructor
  · intro ht; rw [(hM x).1 ht]; norm_num
  · intro hf
    have hle := (hM x).2 hf
    have hnn := accProb_nonneg M.toMachine A x
    have hsq : (accProb M.toMachine A x) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    norm_num at hsq; linarith

/-- `RP^A ⊆ NP^A`. -/
theorem inClockedRP_subset_inClockedNP {A : Oracle} {L : Language} (h : InClockedRP A L) :
    InClockedNP A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨M, fun x => ?_⟩
  constructor
  · intro ht; have := (hM x).1 ht; linarith
  · intro hpos
    cases hLx : L x with
    | true => rfl
    | false => rw [(hM x).2 hLx] at hpos; linarith

/-- `RP^A ⊆ P^{RP^A}` via `ClockedProbOracleMachine.queryAux`. -/
theorem inClockedRP_subset_inClockedP_RP {A : Oracle} {L : Language} (h : InClockedRP A L) :
    InClockedP_RP A L :=
  ⟨L, h, .queryAux, queryAuxMachine_decidesDet A L⟩

/-- Deterministic oracle substitution collapses `P^{P^A} = P^A`. -/
theorem clocked_p_p_eq_p {A : Oracle} {E L : Language}
    (hE : InClockedP A E) (hL : InClockedP (oracleSum A E) L) : InClockedP A L := by
  rcases hE with ⟨D, hD⟩; rcases hL with ⟨M, hM⟩
  exact ⟨.composeDetAux M D, hM.1, fun x => by
    change accProb (composeDetAuxSafe M.toMachine D.toMachine) A x = _
    rw [accProb_composeDetAuxSafe hD, hM.2 x]⟩

/-- Deterministic oracle substitution collapses `RP^{P^A} = RP^A`. -/
theorem clocked_rp_p_eq_rp {A : Oracle} {E L : Language}
    (hE : InClockedP A E) (hL : InClockedRP (oracleSum A E) L) : InClockedRP A L := by
  rcases hE with ⟨D, hD⟩; rcases hL with ⟨M, hM⟩
  exact ⟨.composeDetAux M D, fun x => by
    change (L x = true → 1 / 2 ≤ accProb (composeDetAuxSafe M.toMachine D.toMachine) A x) ∧
      (L x = false → accProb (composeDetAuxSafe M.toMachine D.toMachine) A x = 0)
    rw [accProb_composeDetAuxSafe hD]; exact hM x⟩

/-- Deterministic oracle substitution collapses `coRP^{P^A} = coRP^A`. -/
theorem clocked_corp_p_eq_corp {A : Oracle} {E L : Language}
    (hE : InClockedP A E) (hL : InClockedCoRP (oracleSum A E) L) : InClockedCoRP A L := by
  rcases hE with ⟨D, hD⟩; rcases hL with ⟨M, hM⟩
  exact ⟨.composeDetAux M D, fun x => by
    change (L x = true → accProb (composeDetAuxSafe M.toMachine D.toMachine) A x = 1) ∧
      (L x = false → accProb (composeDetAuxSafe M.toMachine D.toMachine) A x ≤ 1 / 2)
    rw [accProb_composeDetAuxSafe hD]; exact hM x⟩

/-- Deterministic oracle substitution collapses `ZPP^{P^A} = ZPP^A`. -/
theorem clocked_zpp_p_eq_zpp {A : Oracle} {E L : Language}
    (hE : InClockedP A E) (hL : InClockedZPP (oracleSum A E) L) : InClockedZPP A L :=
  ⟨clocked_rp_p_eq_rp hE hL.1, clocked_corp_p_eq_corp hE hL.2⟩

/-- Helper: `slUncovered M` decides `slUncoveredPromise M.toMachine A` in `InClockedPromiseRP A`. -/
theorem clocked_slUncovered_inPromiseRP (M : ClockedProbOracleMachine) (A : Oracle) :
    InClockedPromiseRP A (slUncoveredPromise M.toMachine A) := by
  refine ⟨.slUncovered M, ?_, ?_⟩
  · rintro w ⟨x, s, rfl, hge⟩
    change (1 / 2 : ℚ) ≤ accProb (slUncoveredVerifier M.toMachine) A _
    rw [accProb_slUncoveredVerifier]; exact hge
  · rintro w ⟨x, s, rfl, hcov⟩
    change accProb (slUncoveredVerifier M.toMachine) A _ = 0
    rw [accProb_slUncoveredVerifier]
    have hempty :
        (Finset.univ.filter fun y : Fin (2 ^ slAmpCoinLen (M.toMachine.coinBound x.length)) =>
          isCoveredAt (slAmpCoinLen (M.toMachine.coinBound x.length))
            (slShiftCount (M.toMachine.coinBound x.length))
            (fun z => evalRun (slAmplifiedMachine M.toMachine) A x (z.cast (by simp)))
            (coinSlice _ _ s) y = false) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _
      have ht := (isCoveredAt_eq_true_iff
        (slAmpCoinLen (M.toMachine.coinBound x.length))
        (slShiftCount (M.toMachine.coinBound x.length))
        (fun z => evalRun (slAmplifiedMachine M.toMachine) A x (z.cast (by simp)))
        (coinSlice _ _ s) y).2 (hcov y)
      simp [ht]
    rw [hempty, Finset.card_empty]; simp

/-- Helper: `slUncovered M` decides `slUncoveredNP M.toMachine A` in `InClockedNP A`. -/
theorem clocked_slUncoveredNP_inNP (M : ClockedProbOracleMachine) (A : Oracle) :
    InClockedNP A (slUncoveredNP M.toMachine A) := by
  refine ⟨.slUncovered M, fun w => ?_⟩
  change slUncoveredNP M.toMachine A w = true ↔ 0 < accProb (slUncoveredVerifier M.toMachine) A w
  unfold slUncoveredNP accProb
  have hpos : (0 : ℚ) < (2 ^ (slUncoveredVerifier M.toMachine).coinBound w.length : ℚ) := by positivity
  rw [decide_eq_true_eq, div_pos_iff_of_pos_right hpos, Nat.cast_pos]

/-- `InClockedNP A` is closed under tagged disjoint sums `oracleSum E₀ E₁`. -/
theorem inClockedNP_oracleSum {A : Oracle} {E₀ E₁ : Language}
    (h₀ : InClockedNP A E₀) (h₁ : InClockedNP A E₁) : InClockedNP A (oracleSum E₀ E₁) := by
  rcases h₀ with ⟨M₀, hM₀⟩; rcases h₁ with ⟨M₁, hM₁⟩
  refine ⟨.tagDispatch M₀ M₁, fun w => ?_⟩
  have hacc := accProb_tagDispatchMachine M₀.toMachine M₁.toMachine A
  cases w with
  | nil =>
    change false = true ↔ 0 < accProb (tagDispatchMachine M₀.toMachine M₁.toMachine) A []
    rw [hacc.1]; simp
  | cons b u =>
    cases b with
    | false =>
      change E₀ u = true ↔ 0 < accProb (tagDispatchMachine M₀.toMachine M₁.toMachine) A (false :: u)
      rw [hacc.2.1 u]; exact hM₀ u
    | true =>
      change E₁ u = true ↔ 0 < accProb (tagDispatchMachine M₀.toMachine M₁.toMachine) A (true :: u)
      rw [hacc.2.2 u]; exact hM₁ u

/-- **Buhrman–Fortnow (1999) Relativizing Inclusion (`BPP^A ⊆ RP^{PromiseRP^A}`):**
unified clocked version in `ClockedProbOracleMachine`. -/
theorem clocked_bf99_bpp_subset_rp_promise_rp {A : Oracle} {L : Language}
    (h : InClockedBPP A L) : InClockedRP_PromiseRP A L := by
  rcases h with ⟨M, hM⟩
  exact ⟨slUncoveredPromise M.toMachine A, clocked_slUncovered_inPromiseRP M A,
    .slShiftSampler M, fun O hO => slShiftSampler_decidesRP hM hO⟩

/-- **Buhrman–Fortnow (1999) Relativizing Inclusion (`BPP^A ⊆ coRP^{PromiseRP^A}`):**
unified clocked version in `ClockedProbOracleMachine`. -/
theorem clocked_bf99_bpp_subset_corp_promise_rp {A : Oracle} {L : Language}
    (h : InClockedBPP A L) : InClockedCoRP_PromiseRP A L := by
  rcases clocked_bf99_bpp_subset_rp_promise_rp (inClockedBPP_compl h) with ⟨P, hP, M, hM⟩
  refine ⟨P, hP, .complement M, fun O hO x => ?_⟩
  have hrp := hM O hO x
  change (L x = true → accProb (complementMachine M.toMachine) (oracleSum A O) x = 1) ∧
    (L x = false → accProb (complementMachine M.toMachine) (oracleSum A O) x ≤ 1 / 2)
  rw [accProb_complement]
  exact ⟨fun ht => by rw [hrp.2 (by simp [ht])]; norm_num,
    fun hf => by have := hrp.1 (by simp [hf]); linarith⟩

/-- **Buhrman–Fortnow (1999) Relativizing Inclusion (`BPP^A ⊆ ZPP^{PromiseRP^A}`):**
unified clocked version in `ClockedProbOracleMachine`. -/
theorem clocked_bf99_bpp_subset_zpp_promise_rp {A : Oracle} {L : Language}
    (h : InClockedBPP A L) : InClockedZPP_PromiseRP A L :=
  ⟨clocked_bf99_bpp_subset_rp_promise_rp h, clocked_bf99_bpp_subset_corp_promise_rp h⟩

/-- **Buhrman–Fortnow (1999) Relativizing Inclusion (`BPP^A ⊆ ZPP^{NP^A}`):**
unified clocked version in `ClockedProbOracleMachine`. -/
theorem clocked_bf99_bpp_subset_zpp_np {A : Oracle} {L : Language}
    (h : InClockedBPP A L) : InClockedZPP_NP A L := by
  rcases h with ⟨M, hM⟩
  have hMc : DecidesBPP (ClockedProbOracleMachine.complement M).toMachine A (fun x => !(L x)) := by
    intro x
    change ((!(L x)) = true → 1 - 1 / 3 ≤ accProb (complementMachine M.toMachine) A x) ∧
      ((!(L x)) = false → accProb (complementMachine M.toMachine) A x ≤ 1 / 3)
    rw [accProb_complement]
    constructor
    · intro hnt; have hf : L x = false := by cases hL : L x <;> simp [hL] at hnt ⊢
      have := (hM x).2 hf; linarith
    · intro hnf; have ht : L x = true := by cases hL : L x <;> simp [hL] at hnf ⊢
      have := (hM x).1 ht; linarith
  let E₀ := slUncoveredNP M.toMachine A
  let E₁ := slUncoveredNP (ClockedProbOracleMachine.complement M).toMachine A
  have hE : InClockedNP A (oracleSum E₀ E₁) :=
    inClockedNP_oracleSum (clocked_slUncoveredNP_inNP M A)
      (clocked_slUncoveredNP_inNP (.complement M) A)
  have hRP : InClockedRP (oracleSum A (oracleSum E₀ E₁)) L := by
    refine ⟨.retagAux (.slShiftSampler M) false, fun x => ?_⟩
    change (L x = true → 1 / 2 ≤ accProb (retagAuxMachine (slShiftSamplerMachine M.toMachine) false)
      (oracleSum A (oracleSum E₀ E₁)) x) ∧
      (L x = false → accProb (retagAuxMachine (slShiftSamplerMachine M.toMachine) false)
        (oracleSum A (oracleSum E₀ E₁)) x = 0)
    rw [accProb_retagAuxMachine]
    exact slShiftSampler_decidesRP hM (slUncoveredNP_solves_promise M.toMachine A) x
  have hCoRP : InClockedCoRP (oracleSum A (oracleSum E₀ E₁)) L := by
    rw [← inClockedRP_compl_iff_inClockedCoRP]
    refine ⟨.retagAux (.slShiftSampler (.complement M)) true, fun x => ?_⟩
    change ((!(L x)) = true → 1 / 2 ≤ accProb
      (retagAuxMachine (slShiftSamplerMachine (complementMachine M.toMachine)) true)
      (oracleSum A (oracleSum E₀ E₁)) x) ∧
      ((!(L x)) = false → accProb
        (retagAuxMachine (slShiftSamplerMachine (complementMachine M.toMachine)) true)
        (oracleSum A (oracleSum E₀ E₁)) x = 0)
    rw [accProb_retagAuxMachine]
    exact slShiftSampler_decidesRP hMc (slUncoveredNP_solves_promise (complementMachine M.toMachine) A) x
  exact ⟨oracleSum E₀ E₁, hE, hRP, hCoRP⟩

/-- **`PromiseRP^A ⊆ coRP^A → BPP^A = ZPP^A`** in the unified `ClockedProbOracleMachine` carrier. -/
theorem clocked_bf99_promise_rp_in_corp_implies_bpp_eq_zpp {A : Oracle}
    (hPR : ClockedPromiseRPInCoRP A) : ∀ L, InClockedBPP A L → InClockedZPP A L := by
  have hBPP_in_RP : ∀ L', InClockedBPP A L' → InClockedRP A L' := by
    intro L' ⟨M, hM⟩
    rcases hPR (slUncoveredPromise M.toMachine A) (clocked_slUncovered_inPromiseRP M A) with
      ⟨O, hO, hOcorp⟩
    rcases (inClockedRP_compl_iff_inClockedCoRP A O).2 hOcorp with ⟨N, hN⟩
    exact ⟨.slComposeCoRP M N, slComposeCoRPMachine_decidesRP hM hO hN⟩
  intro L hL
  exact ⟨hBPP_in_RP L hL, (inClockedRP_compl_iff_inClockedCoRP A L).1 (hBPP_in_RP _ (inClockedBPP_compl hL))⟩

/-- **`PromiseRP^A ⊆ ZPP^A → BPP^A = ZPP^A`** in the unified carrier. -/
theorem clocked_bf99_promise_rp_in_zpp_implies_bpp_eq_zpp {A : Oracle}
    (hPR : ClockedPromiseRPInZPP A) : ∀ L, InClockedBPP A L → InClockedZPP A L :=
  clocked_bf99_promise_rp_in_corp_implies_bpp_eq_zpp fun P hP =>
    let ⟨O, hO, hOz⟩ := hPR P hP; ⟨O, hO, hOz.2⟩

/-- **`PromiseRP^A ⊆ P^A → BPP^A = P^A`** in the unified carrier. -/
theorem clocked_bf99_promise_rp_in_p_implies_bpp_eq_p {A : Oracle}
    (hPR : ClockedPromiseRPInP A) : ∀ L, InClockedBPP A L → InClockedP A L := by
  have hRP_in_P : ∀ L', InClockedRP A L' → InClockedP A L' := by
    intro L' ⟨M, hM⟩
    have hprp : InClockedPromiseRP A (languageToPromise L') :=
      ⟨M, fun x hx => (hM x).1 hx, fun x hx => (hM x).2 hx⟩
    rcases hPR (languageToPromise L') hprp with ⟨O, hO, hOp⟩
    have heq : O = L' := by
      funext x; cases hLx : L' x
      · exact hO.2 x hLx
      · exact hO.1 x hLx
    exact heq ▸ hOp
  intro L hL
  rcases clocked_bf99_bpp_subset_rp_promise_rp hL with ⟨P, hP, M, hM⟩
  rcases hPR P hP with ⟨O, hO, hOp⟩
  exact hRP_in_P L (clocked_rp_p_eq_rp hOp ⟨M, hM O hO⟩)

/-- **`P^A = NP^A → BPP^A = P^A`** in the unified carrier. -/
theorem clocked_bf99_p_eq_np_implies_bpp_eq_p {A : Oracle}
    (hPeqNP : ∀ L, InClockedNP A L → InClockedP A L) :
    ∀ L, InClockedBPP A L → InClockedP A L := by
  intro L hL
  rcases clocked_bf99_bpp_subset_zpp_np hL with ⟨E, hEnp, hLzpp⟩
  have hLzppA := clocked_zpp_p_eq_zpp (hPeqNP E hEnp) hLzpp
  exact hPeqNP L (inClockedRP_subset_inClockedNP hLzppA.1)

/-- **`NP^A = ZPP^A → BPP^A = ZPP^A`** in the unified carrier. -/
theorem clocked_bf99_np_eq_zpp_implies_bpp_eq_zpp {A : Oracle}
    (hNPeqZPP : ∀ L, InClockedNP A L → InClockedZPP A L) :
    ∀ L, InClockedBPP A L → InClockedZPP A L := by
  have hBPP_in_RP : ∀ L', InClockedBPP A L' → InClockedRP A L' := by
    intro L' ⟨M, hM⟩
    let E := slUncoveredNP M.toMachine A
    have hEzpp := hNPeqZPP E (clocked_slUncoveredNP_inNP M A)
    rcases (inClockedRP_compl_iff_inClockedCoRP A E).2 hEzpp.2 with ⟨N, hN⟩
    exact ⟨.slComposeCoRP M N,
      slComposeCoRPMachine_decidesRP hM (slUncoveredNP_solves_promise M.toMachine A) hN⟩
  intro L hL
  exact ⟨hBPP_in_RP L hL, (inClockedRP_compl_iff_inClockedCoRP A L).1 (hBPP_in_RP _ (inClockedBPP_compl hL))⟩

/-- **Unified Positive Inclusions Summary (`clocked_bf99_positive_inclusions_summary`):**
all eight Buhrman–Fortnow (1999) relativizing inclusions and collapse theorems proved inside the
single unified `Type 0`, `Countable` `ClockedProbOracleMachine` carrier. -/
theorem clocked_bf99_positive_inclusions_summary (A : Oracle) :
    (∀ L, InClockedP A L → InClockedZPP A L) ∧
    (∀ L, InClockedRP A L ∨ InClockedCoRP A L → InClockedBPP A L) ∧
    (∀ L, InClockedBPP A L → InClockedZPP_PromiseRP A L) ∧
    (∀ L, InClockedBPP A L → InClockedZPP_NP A L) ∧
    ((∀ L, InClockedNP A L → InClockedP A L) → ∀ L, InClockedBPP A L → InClockedP A L) ∧
    ((∀ L, InClockedNP A L → InClockedZPP A L) → ∀ L, InClockedBPP A L → InClockedZPP A L) ∧
    (ClockedPromiseRPInP A → ∀ L, InClockedBPP A L → InClockedP A L) ∧
    (ClockedPromiseRPInCoRP A → ∀ L, InClockedBPP A L → InClockedZPP A L) :=
  ⟨fun _ h => inClockedP_subset_inClockedZPP h,
   fun _ h => h.elim inClockedRP_subset_inClockedBPP inClockedCoRP_subset_inClockedBPP,
   fun _ h => clocked_bf99_bpp_subset_zpp_promise_rp h,
   fun _ h => clocked_bf99_bpp_subset_zpp_np h,
   clocked_bf99_p_eq_np_implies_bpp_eq_p,
   clocked_bf99_np_eq_zpp_implies_bpp_eq_zpp,
   clocked_bf99_promise_rp_in_p_implies_bpp_eq_p,
   clocked_bf99_promise_rp_in_corp_implies_bpp_eq_zpp⟩

end PositiveInclusions

/-! ## Section 4: Unified Relativized Oracle Separations & Promise-vs-Language Dichotomy -/

section RelativizedSeparations

private noncomputable def enumClockedMachine : ℕ → ClockedProbOracleMachine :=
  Classical.choose (exists_surjective_nat ClockedProbOracleMachine)

private theorem enumClockedMachine_surj : Function.Surjective enumClockedMachine :=
  Classical.choose_spec (exists_surjective_nat ClockedProbOracleMachine)

/-- Canonical `UniformOracleModel` whose enumeration surjects onto the ENTIRE
`ClockedProbOracleMachine` carrier (with `densityIdx = 0` pinned to `densityBPP`). -/
noncomputable def clockedOracleModel : UniformOracleModel where
  enum
    | 0 => densityBPP
    | n + 1 => (enumClockedMachine n).toMachine
  densityIdx := 0
  density_eq := rfl

private theorem clockedOracleModel_eq_iff (P : ProbOracleMachine → Prop) :
    (∃ i : ℕ, P (clockedOracleModel.enum i)) ↔ ∃ M : ClockedProbOracleMachine, P M.toMachine := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact ⟨.density, hi⟩
    | succ n => exact ⟨enumClockedMachine n, hi⟩
  · rintro ⟨M, hM⟩
    obtain ⟨n, rfl⟩ := enumClockedMachine_surj M
    exact ⟨n + 1, hM⟩

private theorem inUniformP_iff_clocked (A : Oracle) (L : Language) :
    InUniformP clockedOracleModel A L ↔ InClockedP A L :=
  clockedOracleModel_eq_iff (fun M => DecidesDet M A L)

private theorem inUniformRP_iff_clocked (A : Oracle) (L : Language) :
    InUniformRP clockedOracleModel A L ↔ InClockedRP A L :=
  clockedOracleModel_eq_iff (fun M => DecidesRP M A L)

private theorem inUniformCoRP_iff_clocked (A : Oracle) (L : Language) :
    InUniformCoRP clockedOracleModel A L ↔ InClockedCoRP A L :=
  clockedOracleModel_eq_iff (fun M => DecidesCoRP M A L)

private theorem inUniformBPP_iff_clocked (A : Oracle) (L : Language) :
    InUniformBPP clockedOracleModel A L ↔ InClockedBPP A L :=
  clockedOracleModel_eq_iff (fun M => DecidesBPP M A L)

private theorem inUniformP_RP_iff_clocked (A : Oracle) (L : Language) :
    InUniformP_RP clockedOracleModel A L ↔ InClockedP_RP A L := by
  constructor
  · rintro ⟨E, hE, hL⟩
    exact ⟨E, (inUniformRP_iff_clocked A E).mp hE, (inUniformP_iff_clocked (oracleSum A E) L).mp hL⟩
  · rintro ⟨E, hE, hL⟩
    exact ⟨E, (inUniformRP_iff_clocked A E).mpr hE, (inUniformP_iff_clocked (oracleSum A E) L).mpr hL⟩

/-- **Unified Clocked Buhrman–Fortnow Separation 1 (`∃ A, BPP^A ⊄ RP^A ∪ coRP^A`):**
there exists an oracle `A` and language `L` in `InClockedBPP A` outside both `InClockedRP A` and
`InClockedCoRP A`. -/
theorem clocked_bf99_oracle_bpp_not_in_rp_cup_corp :
    ∃ A : Oracle, ∃ L : Language,
      InClockedBPP A L ∧ ¬ InClockedRP A L ∧ ¬ InClockedCoRP A L := by
  obtain ⟨A, L, hBPP, hnotRP, hnotCoRP⟩ := bf99_oracle_bpp_not_in_rp_cup_corp clockedOracleModel
  exact ⟨A, L, (inUniformBPP_iff_clocked A L).mp hBPP,
    fun h => hnotRP ((inUniformRP_iff_clocked A L).mpr h),
    fun h => hnotCoRP ((inUniformCoRP_iff_clocked A L).mpr h)⟩

/-- **Unified Clocked Buhrman–Fortnow Separation 2 (`∃ B, BPP^B ⊄ P^{RP^B}`):**
there exists an oracle `B` and language `L` in `InClockedBPP B` outside `InClockedP_RP B`. -/
theorem clocked_bf99_oracle_bpp_not_in_p_rp :
    ∃ B : Oracle, ∃ L : Language,
      InClockedBPP B L ∧ ¬ InClockedP_RP B L := by
  obtain ⟨B, L, hBPP, hnotPRP⟩ := bf99_oracle_bpp_not_in_p_rp clockedOracleModel
  exact ⟨B, L, (inUniformBPP_iff_clocked B L).mp hBPP,
    fun h => hnotPRP ((inUniformP_RP_iff_clocked B L).mpr h)⟩

/-- **Unified Clocked Buhrman–Fortnow Promise-vs-Language Dichotomy
(`clocked_bf99_promise_vs_language_rp_gap`):**
in ONE unified `Type 0`, `Countable` `ClockedProbOracleMachine` carrier, exhibits a single oracle `B`
simultaneously witnessing:
1. Every `InClockedBPP B` language belongs to `InClockedRP_PromiseRP B` and `InClockedZPP_NP B`.
2. There is a language `L ∈ InClockedBPP B` outside `InClockedP_RP B`, `InClockedRP B`,
   `InClockedZPP B`, and `InClockedP B`.
3. Neither `ClockedPromiseRPInP B` nor `ClockedPromiseRPInCoRP B` holds relative to `B`. -/
theorem clocked_bf99_promise_vs_language_rp_gap :
    ∃ B : Oracle,
      (∀ L : Language, InClockedBPP B L →
        InClockedRP_PromiseRP B L ∧ InClockedZPP_NP B L) ∧
      (∃ L : Language,
        InClockedBPP B L ∧
        ¬ InClockedP_RP B L ∧
        ¬ InClockedRP B L ∧
        ¬ InClockedZPP B L ∧
        ¬ InClockedP B L) ∧
      ¬ ClockedPromiseRPInP B ∧
      ¬ ClockedPromiseRPInCoRP B := by
  obtain ⟨B, L, hBPP, hnotPRP⟩ := clocked_bf99_oracle_bpp_not_in_p_rp
  have hnotRP : ¬ InClockedRP B L := fun hRP => hnotPRP (inClockedRP_subset_inClockedP_RP hRP)
  have hnotZPP : ¬ InClockedZPP B L := fun hZPP => hnotRP hZPP.1
  have hnotP : ¬ InClockedP B L := fun hP => hnotZPP (inClockedP_subset_inClockedZPP hP)
  have hnotPromCoRP : ¬ ClockedPromiseRPInCoRP B := fun hPR =>
    hnotZPP (clocked_bf99_promise_rp_in_corp_implies_bpp_eq_zpp hPR L hBPP)
  have hnotPromP : ¬ ClockedPromiseRPInP B := fun hPR =>
    hnotP (clocked_bf99_promise_rp_in_p_implies_bpp_eq_p hPR L hBPP)
  exact ⟨B,
    fun _ hL' => ⟨clocked_bf99_bpp_subset_rp_promise_rp hL', clocked_bf99_bpp_subset_zpp_np hL'⟩,
    ⟨L, hBPP, hnotPRP, hnotRP, hnotZPP, hnotP⟩,
    hnotPromP, hnotPromCoRP⟩

end RelativizedSeparations

end PNP.ClockedBF99ProbabilisticOracleRepair
