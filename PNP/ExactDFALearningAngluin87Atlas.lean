/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ang87LStarLearningTheorem
import PNP.NisanZuckermanExtractorCore
import PNP.NaturalProofsBarrier
import PNP.HardnessVsRandomnessNW
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Angluin (1987) Exact DFA Learning (`L*`) & Complexity-Barrier Atlas

This module integrates Dana Angluin's exact regular-language learning theory (*Learning regular
sets from queries and counterexamples*, *Inf. Comput.* 75(2):87–106, 1987,
`doi:10.1016/0890-5401(87)90052-6`) with the repository's complexity-barrier, pseudorandomness,
and derandomization infrastructure across five verified bridges:

1. **Layered Read-Once Branching Programs & `PAC`-via-`EQ` Simulation
   (`PNP.NisanZuckermanExtractorCore`):**
   - Compiles any `n`-state binary DFA `M` into a width-`n` layered read-once branching program
     `dfaToLayeredROBP M len : LayeredROBP n len` preserving semantics identically on every
     input length (`dfaToLayeredROBP_eval_eq`). Hence `L*` learns a uniform family of bounded-width
     layered ROBPs across all input lengths from black-box `MAT` queries (`lstar_learns_exact_layeredROBP_family`).
   - Models i.i.d. sampling `iidDist D t : Dist (Fin t → α)` over finite `ℚ`-valued probability
     distributions (`NisanZuckermanExtractorCore.Dist`) and proves Angluin's exact `PAC`-via-`EQ`
     counterexample-sampling miss bound (`angluin87_pac_via_eq_miss_prob`): `t` independent draws
     from `D` fail to witness a hypothesis with error `≥ ε` with probability `≤ (1 - ε) ^ t`,
     contrasting randomized extraction (`twoUniversal_lhl_minEntropy`, `toeplitzHash_lhl`) against
     zero-randomness exact `MAT` learning.
2. **Natural-Proofs Barrier & Constant-Circuit Comparison (`PNP.NaturalProofsBarrier`):**
   - Connects the `1`-state empty DFA `falseDFA` to `NaturalProofsBarrier.constFalseCircuit`
     (`falseDFA_matches_constFalseCircuit`), and pairs `L*`'s polynomial-query learnability
     against `razborov_rudich_natural_proofs_barrier`, anti-large `firstHardTable`, and
     consistency-switched `switchedHardTable` (`angluin87_lstar_vs_natural_proofs_barrier`).
3. **Hardness vs. Randomness & Sparse-Singleton Uniform Indistinguishability
   (`PNP.HardnessVsRandomnessNW`):**
   - Computes the exact slice-`n` distinguishing count `acceptCount = 1` between `singletonDFA w`
     and `falseDFA` (`acceptCount_singleton_xor_false`), proving that no distinguisher with
     advantage `≥ 1 / invEps` (`invEps < 2 ^ n`) separates them under uniform `n`-bit sampling
     (`singleton_vs_false_constant_adv_impossible`), explaining why `MQ`-only and proper-`EQ`-only
     learners both suffer `Ω(2 ^ n)` query lower bounds while non-proper `EQ(falseDFA)` wins in
     `1` query (`angluin87_vs_hardness_randomness`).
4. **Decidable Regular Equivalence vs. Self-Reducible `PSPACE` (`PNP.SelfReduciblePSPACE`):**
   - Contrasts unconditional decidable DFA equivalence (`dfaEquivCheck_none_iff`) and polynomial
     `MAT` synthesis (`angluin87_lstar_terminates_exact`) against `TQBF` local self-reducibility
     (`passesQBFLocalTests_iff_correct`) and uniform-oracle non-collapse (`no_uniform_qbf_collapsing_solver`)
     in `angluin87_vs_self_reducible_pspace`.
5. **Grand Complexity-Barrier Synthesis (`PNP.GrandBarrierSynthesis`):**
   - Unites all Angluin (1987) positive theorems, `MQ`/`EQ` necessity lower bounds, concrete
     verified `L*` execution traces (`EVEN_ONES`, `DIV3_BINARY`, `CONTAINS_01`), constructive
     separations, and four-barrier syntheses in `angluin87_unconditional_atlas` and
     `angluin87_and_grand_barrier_atlas`.

**Scope boundary & related formalizations.**
- Angluin (1987) also gives a polynomial-time `PAC + MQ` reduction by replacing `EQ` with
  sufficiently many independent labeled examples (`Section 1` here proves the exact `ℚ`-valued
  i.i.d. miss bound `(1 - ε) ^ t` over `NisanZuckermanExtractorCore.Dist`, while `angluin87_lstar_terminates_exact`
  treats `MAT.eq` as an abstract exact equivalence oracle and `matOfDFA`/`dfaEquivCheck` implement
  it computably when given a target DFA).
- Uniform-distribution membership-query learning in a distinct Boolean-function/Fourier framework
  is formalized separately in `cslib-frontier`'s `MachineLearning/UniformLearning/MembershipQuery.lean`.
-/

set_option autoImplicit false

namespace PNP.ExactDFALearningAngluin87Atlas

open scoped BigOperators
open PNP.Ang87DFAMyhillNerodeCore
open PNP.Ang87ObservationTableCore
open PNP.Ang87LStarLearningTheorem
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Layered Width-`n` ROBPs & `PAC`-via-`EQ` over `NisanZuckermanExtractorCore` -/

/-- A fixed-length layered read-once branching program (ROBP) of width `width` and input length
`len`, reading bit `i` cleanly once at layer `i`. -/
structure LayeredROBP (width len : Nat) where
  -- Initial node in `Fin width`.
  start : Fin width
  -- Layer-`i` transition mapping `(state, inputBit)` to the next layer's state.
  step : Fin len → Fin width → Bool → Fin width
  -- Acceptance predicate on terminal nodes in `Fin width`.
  accept : Fin width → Bool

/-- Drop layer `0` of a `LayeredROBP width (len + 1)` to obtain its suffix program on `len` bits. -/
def LayeredROBP.tail {width len : Nat} (R : LayeredROBP width (len + 1)) :
    LayeredROBP width len where
  start := R.start
  step i := R.step i.succ
  accept := R.accept

/-- Execute a `LayeredROBP` from state `q` across the `len` bits of `x : Fin len → Bool`. -/
def LayeredROBP.runFrom {width : Nat} :
    ∀ {len : Nat}, LayeredROBP width len → Fin width → (Fin len → Bool) → Fin width
  | 0, _, q, _ => q
  | _ + 1, R, q, x => LayeredROBP.runFrom R.tail (R.step 0 q (x 0)) (fun i => x i.succ)

/-- Evaluate a `LayeredROBP` from `R.start` on `x : Fin len → Bool`. -/
def LayeredROBP.eval {width len : Nat} (R : LayeredROBP width len) (x : Fin len → Bool) : Bool :=
  R.accept (R.runFrom R.start x)

/-- Compile any finite-state binary DFA `M : AngDFA Bool (Fin n)` into a width-`n` layered ROBP
of arbitrary fixed input length `len`. -/
def dfaToLayeredROBP {n : Nat} (M : AngDFA Bool (Fin n)) (len : Nat) : LayeredROBP n len where
  start := M.start
  step _ q b := M.step q b
  accept := M.accept

private theorem finVecToWord_succ {k : Nat} (x : Fin (k + 1) → Bool) :
    HardnessVsRandomnessNW.finVecToWord x =
      x 0 :: HardnessVsRandomnessNW.finVecToWord (fun i => x i.succ) := by
  unfold HardnessVsRandomnessNW.finVecToWord
  rw [List.finRange_succ, List.map_cons, List.map_map]
  rfl

private theorem finVecToWord_zero (x : Fin 0 → Bool) :
    HardnessVsRandomnessNW.finVecToWord x = [] := by
  rfl

/-- State-transition correspondence: running `dfaToLayeredROBP M len` from `q` on `x` yields the
exact state reached by `M.runFrom q (finVecToWord x)`. -/
theorem dfaToLayeredROBP_runFrom_eq {n : Nat} (M : AngDFA Bool (Fin n)) :
    ∀ (len : Nat) (q : Fin n) (x : Fin len → Bool),
      (dfaToLayeredROBP M len).runFrom q x = M.runFrom q (HardnessVsRandomnessNW.finVecToWord x)
  | 0, q, x => by
      rw [finVecToWord_zero, AngDFA.runFrom_nil]
      rfl
  | k + 1, q, x => by
      dsimp only [LayeredROBP.runFrom]
      rw [finVecToWord_succ, AngDFA.runFrom_cons]
      exact dfaToLayeredROBP_runFrom_eq M k (M.step q (x 0)) (fun i => x i.succ)

/-- Semantic equivalence between `dfaToLayeredROBP M len` and `M.eval ∘ finVecToWord` on all
`len`-bit inputs. -/
theorem dfaToLayeredROBP_eval_eq {n : Nat} (M : AngDFA Bool (Fin n)) (len : Nat)
    (x : Fin len → Bool) :
    (dfaToLayeredROBP M len).eval x = M.eval (HardnessVsRandomnessNW.finVecToWord x) := by
  unfold LayeredROBP.eval AngDFA.eval AngDFA.run
  exact congrArg M.accept (dfaToLayeredROBP_runFrom_eq M len M.start x)

/-- **`L*` Learns Uniform Constant-Width Layered ROBP Families:**
For every regular language `L` recognized by an `n`-state binary DFA `M`, `L*` terminates from
black-box `MAT` queries with an exact minimal hypothesis `res.hyp` of width
`res.stateCount = nerodeIndex L ≤ n` whose compiled width-`res.stateCount` layered ROBP
`dfaToLayeredROBP res.hyp len` computes `L (finVecToWord x)` identically on **every** input length
`len`, using `≤ nerodeIndex L` `EQ` calls and `≤ 3 * (n + (n - 1) * m) * n` `MQ` calls. -/
theorem lstar_learns_exact_layeredROBP_family {Q : Type} [Fintype Q]
    (M : AngDFA Bool Q) {L : List Bool → Bool} (hM : M.lang = L)
    {m : Nat} {mat : MAT Bool} (hmat : CorrectMAT L m mat) :
    ∃ res : LStarResult Bool,
      lstarLearn (Fintype.card Q) [false, true] mat = some res ∧
      res.stateCount = nerodeIndex L ∧
      res.stateCount ≤ Fintype.card Q ∧
      res.finalState.eqCount ≤ nerodeIndex L ∧
      res.finalState.cache.length ≤
        3 * (Fintype.card Q + (Fintype.card Q - 1) * m) * Fintype.card Q ∧
      ∀ (len : Nat) (x : Fin len → Bool),
        (dfaToLayeredROBP res.hyp len).eval x = L (HardnessVsRandomnessNW.finVecToWord x) := by
  have halpha : ∀ a : Bool, a ∈ [false, true] := by intro a; cases a <;> decide
  obtain ⟨res, hrun, hlang, hner, hle, _, heq_le, _⟩ :=
    angluin87_lstar_terminates_exact [false, true] halpha M hM hmat
  obtain ⟨res2, hrun2, _, _, hcache, _⟩ :=
    angluin87_lstar_poly_mq_bound [false, true] halpha M hM hmat
  have hres_eq : res = res2 := Option.some.inj (hrun.symm.trans hrun2)
  subst hres_eq
  refine ⟨res, hrun, hner, hle, heq_le, by simpa [List.length_cons] using hcache,
    fun len x => ?_⟩
  rw [dfaToLayeredROBP_eval_eq]
  change res.hyp.lang (HardnessVsRandomnessNW.finVecToWord x) =
    L (HardnessVsRandomnessNW.finVecToWord x)
  rw [hlang]

private def piSuccEquiv {α : Type} (t : Nat) : (Fin (t + 1) → α) ≃ α × (Fin t → α) where
  toFun xs := (xs 0, fun i => xs i.succ)
  invFun pr := Fin.cons (α := fun _ => α) pr.1 pr.2
  left_inv xs := by
    funext i
    exact Fin.cases (motive := fun i =>
      Fin.cons (α := fun _ => α) (xs 0) (fun j => xs j.succ) i = xs i)
      rfl (fun _ => rfl) i
  right_inv pr := Prod.ext rfl (funext fun _ => rfl)

/-- Independent `t`-fold product distribution `(D)^t` over `Fin t → α` built atop
`NisanZuckermanExtractorCore.Dist`. -/
def iidDist {α : Type} [Fintype α] (D : Dist α) : (t : Nat) → Dist (Fin t → α)
  | 0 =>
      { p := fun _ => 1
        nonneg := fun _ => zero_le_one
        sum_one := by simp }
  | t + 1 =>
      { p := fun xs => D.p (xs 0) * (iidDist D t).p (fun i => xs i.succ)
        nonneg := fun xs => mul_nonneg (D.nonneg (xs 0)) ((iidDist D t).nonneg _)
        sum_one := by
          let e := piSuccEquiv (α := α) t
          rw [Fintype.sum_equiv e _
            (fun pr => D.p pr.1 * (iidDist D t).p pr.2)
            (fun xs => by
              have hpr : e.symm (e xs) = xs := e.left_inv xs
              dsimp only [e, piSuccEquiv]
              rfl)]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (iidDist D t).sum_one, mul_one, D.sum_one] }

private theorem all_finRange_succ {t : Nat} (p : Fin (t + 1) → Bool) :
    (List.finRange (t + 1)).all p = (p 0 && (List.finRange t).all (fun i => p i.succ)) := by
  rw [List.finRange_succ, List.all_cons, List.all_map]
  rfl

/-- Exact i.i.d. product probability of an event holding on all `t` independent samples from `D`. -/
theorem probEvent_iidDist_all {α : Type} [Fintype α] (D : Dist α) (good : α → Bool) :
    ∀ t : Nat,
      probEvent (iidDist D t) (fun xs => (List.finRange t).all (fun i => good (xs i))) =
        (probEvent D good) ^ t
  | 0 => by
      unfold probEvent iidDist
      simp
  | t + 1 => by
      conv_lhs => unfold probEvent
      let e := piSuccEquiv (α := α) t
      have hterm : ∀ xs : Fin (t + 1) → α,
          (if (List.finRange (t + 1)).all (fun i => good (xs i)) = true
           then (iidDist D (t + 1)).p xs else 0) =
          (if good (e xs).1 = true then D.p (e xs).1 else 0) *
          (if (List.finRange t).all (fun i => good ((e xs).2 i)) = true
           then (iidDist D t).p (e xs).2 else 0) := by
        intro xs
        rw [all_finRange_succ (fun i => good (xs i))]
        dsimp only [iidDist, e, piSuccEquiv]
        by_cases h0 : good (xs 0) = true
        · by_cases ht : (List.finRange t).all (fun i => good (xs i.succ)) = true
          · simp [h0, ht]
          · simp [h0, Bool.eq_false_iff.mpr ht]
        · have h0f := Bool.eq_false_iff.mpr h0
          by_cases ht : (List.finRange t).all (fun i => good (xs i.succ)) = true
          · simp [h0f, ht]
          · simp [h0f, Bool.eq_false_iff.mpr ht]
      simp_rw [hterm]
      rw [Fintype.sum_equiv e _
        (fun pr =>
          (if good pr.1 = true then D.p pr.1 else 0) *
          (if (List.finRange t).all (fun i => good (pr.2 i)) = true
           then (iidDist D t).p pr.2 else 0))
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hsub :
          (∑ x : α, ∑ w : Fin t → α,
            (if good x = true then D.p x else 0) *
            (if (List.finRange t).all (fun i => good (w i)) = true
             then (iidDist D t).p w else 0)) =
          probEvent D good *
            probEvent (iidDist D t) (fun w => (List.finRange t).all (fun i => good (w i))) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rfl
      rw [hsub, probEvent_iidDist_all D good t, pow_succ']

/-- Whenever `probEvent D E > 0`, there exists a deterministic witness `x : α` with `E x = true`. -/
theorem exists_witness_of_probEvent_pos {α : Type} [Fintype α] (D : Dist α) (E : α → Bool)
    (hpos : 0 < probEvent D E) :
    ∃ x : α, E x = true := by
  by_contra hnone
  have hzero : probEvent D E = 0 := by
    unfold probEvent
    refine Finset.sum_eq_zero fun x _ => ?_
    have hfalse : ¬(E x = true) := fun hx => hnone ⟨x, hx⟩
    simp [hfalse]
  linarith

/-- **Angluin (1987) `PAC`-via-`EQ` Sampling Miss Bound & Extractor Contrast
(`angluin87_pac_via_eq_miss_prob`):**
Over any finite distribution `D : Dist α`, let `errEvent x := xor (hyp x) (target x)` mark
inputs where `hyp` and `target` disagree:
1. If `ε ≤ probEvent D errEvent`, then `t` independent samples from `D` miss ALL
   counterexamples with probability `(1 - probEvent D errEvent) ^ t ≤ (1 - ε) ^ t`.
2. Whenever `0 < probEvent D errEvent`, an explicit deterministic counterexample witness exists.
3. Combining with `NisanZuckermanExtractorCore.twoUniversal_lhl_minEntropy`, `k`-min-entropy
   sources extract uniform seeds within `tvDist ≤ 2 ^ (-(u + 1))` for randomized protocols, while
   `L*` with exact `MAT` needs zero random seeds (`angluin87_lstar_terminates_exact`). -/
theorem angluin87_pac_via_eq_miss_prob {α : Type} [Fintype α]
    (D : Dist α) (hyp target : α → Bool) {ε : ℚ} (t : Nat)
    (hε_le : ε ≤ probEvent D (fun x => xor (hyp x) (target x))) :
    let errEvent : α → Bool := fun x => xor (hyp x) (target x)
    probEvent (iidDist D t) (fun xs => (List.finRange t).all (fun i => !(errEvent (xs i)))) =
      (1 - probEvent D errEvent) ^ t ∧
    probEvent (iidDist D t) (fun xs => (List.finRange t).all (fun i => !(errEvent (xs i)))) ≤
      (1 - ε) ^ t ∧
    (0 < probEvent D errEvent → ∃ x : α, hyp x ≠ target x) ∧
    (∀ {σ β γ : Type} [Fintype σ] [Fintype β] [Fintype γ]
      [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq β] [DecidableEq γ]
      (H : σ → β → γ), IsAlmostTwoUniversal H 0 → ∀ (X : Dist β) {m k u : Nat},
      HasMinEntropy X k → Fintype.card γ ≤ 2 ^ m → m + 2 * u ≤ k →
      tvDist (lhlJointDist H X) (unifDist (σ × γ)) ≤ (1 : ℚ) / (2 : ℚ) ^ (u + 1)) := by
  intro errEvent
  have heq :
      probEvent (iidDist D t) (fun xs => (List.finRange t).all (fun i => !(errEvent (xs i)))) =
        (1 - probEvent D errEvent) ^ t := by
    rw [probEvent_iidDist_all D (fun x => !errEvent x) t, probEvent_compl]
  have hle1 : probEvent D errEvent ≤ 1 := probEvent_le_one D errEvent
  have hbase_nn : 0 ≤ 1 - probEvent D errEvent := sub_nonneg.mpr hle1
  have hbase_le : 1 - probEvent D errEvent ≤ 1 - ε := sub_le_sub_left hε_le 1
  have hpow : ∀ k : Nat, (1 - probEvent D errEvent) ^ k ≤ (1 - ε) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hbase_le hbase_nn (pow_nonneg (hbase_nn.trans hbase_le) k)
  refine ⟨heq, heq ▸ hpow t, fun hpos => ?_, fun H hU X _ _ _ hmin hG hmk =>
      twoUniversal_lhl_minEntropy H hU X hmin hG hmk⟩
  obtain ⟨x, hx⟩ := exists_witness_of_probEvent_pos D errEvent hpos
  refine ⟨x, fun heq_x => ?_⟩
  dsimp only [errEvent] at hx
  rw [heq_x, Bool.xor_self] at hx
  cases hx

/-! ## Section 2: `L*` Polynomial Learnability vs. `PNP.NaturalProofsBarrier` -/

private theorem false_evalPure_constFalseCircuit (n : Nat) (z : OracleCircuit.Word)
    (_hz : z.length = n) :
    ConstructiveKarpLipton.evalPure (NaturalProofsBarrier.constFalseCircuit n) z = false := rfl

/-- On every slice `{0,1}^n`, the `1`-state empty DFA `falseDFA` computes the exact same function
as `NaturalProofsBarrier.constFalseCircuit n` (encoded bit-size `n + 7`), and both are trivial
to learn via `L*`. -/
theorem falseDFA_matches_constFalseCircuit (n : Nat) :
    (OracleCircuit.encode (NaturalProofsBarrier.constFalseCircuit n)).length = n + 7 ∧
    ∀ z : OracleCircuit.Word, z.length = n →
      falseDFA.eval z =
        ConstructiveKarpLipton.evalPure (NaturalProofsBarrier.constFalseCircuit n) z := by
  refine ⟨NaturalProofsBarrier.constFalseCircuit_encode_length n, fun z hz => ?_⟩
  rw [show falseDFA.eval z = false from rfl, false_evalPure_constFalseCircuit n z hz]

/-- **Exact Regular Learning vs. Razborov–Rudich Natural Proofs (`angluin87_lstar_vs_natural_proofs_barrier`):**
1. Every DFA `M` recognizing `L` is exact-learned by `L*` in polynomial `MAT` queries
   (`≤ nerodeIndex L` `EQ` calls and `≤ (1+|alpha|)*(n+(n-1)*m)*n` `MQ` calls), and `falseDFA`
   agrees slice-by-slice with `constFalseCircuit n`.
2. In stark contrast, against any `PRFSecure F invDenom` circuit family of bit-size `≤ S`, **no**
   `TruthTableProperty` can simultaneously be constructive, large (`1 / invDenom`), and useful
   against `S`-bit circuits (`razborov_rudich_natural_proofs_barrier`).
3. Anti-large explicit hard tables (`firstHardTable_useful_yet_anti_large`) escape natural
   proofs by accepting only `1` truth table per slice. -/
theorem angluin87_lstar_vs_natural_proofs_barrier :
    (∀ {Q : Type} [Fintype Q] (M : AngDFA Bool Q) {L : List Bool → Bool}, M.lang = L →
      ∀ {m : Nat} (mat : MAT Bool), CorrectMAT L m mat →
      ∃ res : LStarResult Bool,
        lstarLearn (Fintype.card Q) [false, true] mat = some res ∧
        res.hyp.lang = L ∧
        res.stateCount = nerodeIndex L ∧
        res.finalState.eqCount ≤ nerodeIndex L ∧
        res.finalState.cache.length ≤
          3 * (Fintype.card Q + (Fintype.card Q - 1) * m) * Fintype.card Q) ∧
    (∀ n : Nat, ∀ z : OracleCircuit.Word, z.length = n →
      falseDFA.eval z =
        ConstructiveKarpLipton.evalPure (NaturalProofsBarrier.constFalseCircuit n) z) ∧
    (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : NaturalProofsBarrier.TruthTableProperty,
        ¬(NaturalProofsBarrier.ConstructiveProperty P ∧
          NaturalProofsBarrier.LargeDensity P invDenom ∧
          NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      NaturalProofsBarrier.UsefulAgainstBitSize (NaturalProofsBarrier.isFirstHardProp S) S ∧
      ∀ n : Nat, S n + 1 ≤ 2 ^ n →
        NaturalProofsBarrier.uniformHits (NaturalProofsBarrier.isFirstHardProp S) n = 1) := by
  have halpha : ∀ a : Bool, a ∈ [false, true] := by intro a; cases a <;> decide
  refine ⟨?_, fun n => (falseDFA_matches_constFalseCircuit n).2,
    fun F hSec P => NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun S hS => ?_⟩
  · intro Q _ M L hM m mat hmat
    obtain ⟨res, hrun, hlang, hner, _, _, heq_le, _⟩ :=
      angluin87_lstar_terminates_exact [false, true] halpha M hM hmat
    obtain ⟨res2, hrun2, _, _, hcache, _⟩ :=
      angluin87_lstar_poly_mq_bound [false, true] halpha M hM hmat
    have hres_eq : res = res2 := Option.some.inj (hrun.symm.trans hrun2)
    subst hres_eq
    exact ⟨res, hrun, hlang, hner, heq_le, by simpa [List.length_cons] using hcache⟩
  · have h := NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
    exact ⟨h.1, h.2.1⟩

/-- Gödel/Peano companion to `angluin87_lstar_vs_natural_proofs_barrier`: under
`[Entailment.Consistent Peano]`, `switchedHardTable` yields genuine non-polynomial circuit
lower bounds on every slice `S + 1 ≤ 2 ^ n` while uniform non-collapse guards remain unprovable
in `Peano`. -/
theorem angluin87_lstar_vs_switched_hard_table
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬ConstructiveKarpLipton.HasCircuitOfBitSize
          (ConstructiveKarpLipton.evalTable n (NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ NaturalProofsBarrier.switchedGuardASTSentence) := by
  have hnat := NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat
  have hpa := NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  exact ⟨hnat.2.2, hpa.2.1⟩

/-! ## Section 3: Hardness vs. Randomness & Sparse Singleton Gaps (`PNP.HardnessVsRandomnessNW`) -/

private theorem filter_eq_singleton_length {β : Type} [DecidableEq β] :
    ∀ {l : List β} {x : β}, l.Nodup → x ∈ l →
      (l.filter (fun y => decide (y = x))).length = 1
  | [], _, _, hx => by cases hx
  | y :: ys, x, hnd, hx => by
      obtain ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.filter_cons]
      by_cases hyx : y = x
      · subst hyx
        have hnil : ys.filter (fun z => decide (z = y)) = [] :=
          List.filter_eq_nil_iff.mpr fun z hz h => hy_not (of_decide_eq_true h ▸ hz)
        simp [hnil]
      · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (fun h => hyx h.symm)
        simp only [decide_eq_false hyx, Bool.false_eq_true, ↓reduceIte]
        exact filter_eq_singleton_length hys_nd hx'

/-- On slice `{0,1}^n`, any `n`-bit singleton language `singletonDFA w` agrees with `falseDFA`
on every string except `w`, so their uniform distinguishing count is **exactly `1`** out of `2 ^ n`. -/
theorem acceptCount_singleton_xor_false {n : Nat} (w : List Bool) (hw : w.length = n) :
    HardnessVsRandomnessNW.acceptCount n
      (fun v => xor ((singletonDFA w).eval (HardnessVsRandomnessNW.finVecToWord v))
        (falseDFA.eval (HardnessVsRandomnessNW.finVecToWord v))) = 1 := by
  unfold HardnessVsRandomnessNW.acceptCount
  let wVec := HardnessVsRandomnessNW.wordToFinVec n w
  have hpred :
      (fun v => xor ((singletonDFA w).eval (HardnessVsRandomnessNW.finVecToWord v))
        (falseDFA.eval (HardnessVsRandomnessNW.finVecToWord v))) =
      (fun v => decide (v = wVec)) := by
    funext v
    rw [show falseDFA.eval (HardnessVsRandomnessNW.finVecToWord v) = false from rfl,
      Bool.xor_false]
    change (singletonDFA w).lang (HardnessVsRandomnessNW.finVecToWord v) = decide (v = wVec)
    rw [singletonDFA_lang]
    dsimp only [singletonLang, wVec]
    apply decide_eq_decide.mpr
    constructor
    · intro h
      have := congrArg (HardnessVsRandomnessNW.wordToFinVec n) h
      simpa only [HardnessVsRandomnessNW.wordToFinVec_finVecToWord] using this
    · intro h
      subst h
      exact HardnessVsRandomnessNW.finVecToWord_wordToFinVec hw
  rw [hpred]
  exact filter_eq_singleton_length (HardnessVsRandomnessNW.allFinVecs_nodup n)
    (HardnessVsRandomnessNW.mem_allFinVecs n wVec)

/-- Consequently, whenever `invEps < 2 ^ n`, **no** distinguisher on `{0,1}^n` separating
`singletonDFA w` from `falseDFA` can attain distinguishing advantage `≥ 1 / invEps`. -/
theorem singleton_vs_false_constant_adv_impossible {n invEps : Nat} (w : List Bool)
    (hw : w.length = n) (hinv : invEps < 2 ^ n) :
    ¬ (2 ^ n ≤ invEps * HardnessVsRandomnessNW.acceptCount n
      (fun v => xor ((singletonDFA w).eval (HardnessVsRandomnessNW.finVecToWord v))
        (falseDFA.eval (HardnessVsRandomnessNW.finVecToWord v)))) := by
  rw [acceptCount_singleton_xor_false w hw, Nat.mul_one]
  omega

/-- **Exact Learning Lower Bounds vs. Nisan–Wigderson Hardness-vs-Randomness
(`angluin87_vs_hardness_randomness`):**
Unites:
1. Sparse-singleton uniform indistinguishability (`singleton_vs_false_constant_adv_impossible`),
2. Exponential `MQ`-only impossibility (`angluin87_mq_only_impossible`),
3. Exponential proper-`EQ`-only impossibility (`angluin87_eq_only_impossible`) vs. `1`-query
   non-proper `EQ(falseDFA)` (`angluin87_nonproper_eq_one_query`),
4. The full bidirectional Nisan–Wigderson hardness-vs-randomness synthesis
   (`HardnessVsRandomnessNW.hardness_vs_randomness_synthesis`) and hitting-set natural-property
   extraction (`HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table`). -/
theorem angluin87_vs_hardness_randomness :
    (∀ {n invEps : Nat} (w : List Bool), w.length = n → invEps < 2 ^ n →
      ¬ (2 ^ n ≤ invEps * HardnessVsRandomnessNW.acceptCount n
        (fun v => xor ((singletonDFA w).eval (HardnessVsRandomnessNW.finVecToWord v))
          (falseDFA.eval (HardnessVsRandomnessNW.finVecToWord v))))) ∧
    (∀ (n : Nat) (learner : MQOnlyLearner),
      learner.queryBound + 1 < 2 ^ n →
      ∃ w : List Bool, w.length = n ∧
        (learner.run (singletonLang w)).1 ≠ singletonLang w) ∧
    (∀ (n B : Nat) (learner : EQOnlyLearner Bool),
      learner.WithinBudget B → learner.AllNonEmpty → B + 1 < 2 ^ n →
      ∃ (w : List Bool) (eq : ∀ {k : Nat}, AngDFA Bool (Fin k) → Option (List Bool)),
        w.length = n ∧ SoundEQ (singletonLang w) eq ∧
        (learner.evalOracle eq).2.lang ≠ singletonLang w) ∧
    (let np : EQOnlyLearner Bool :=
      EQOnlyLearner.query 1 falseDFA (EQOnlyLearner.output 1 falseDFA)
        (fun γ => EQOnlyLearner.output (γ.length + 2) (singletonDFA γ));
      np.WithinBudget 1 ∧
      ∀ (w : List Bool) (eq : ∀ {k : Nat}, AngDFA Bool (Fin k) → Option (List Bool)),
        SoundEQ (singletonLang w) eq → (np.evalOracle eq).2.lang = singletonLang w) ∧
    (∀ {q ℓ a : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q),
      HardnessVsRandomnessNW.IsNWDesign (q ^ (a + 1)) (q ^ 2) ℓ a
        (HardnessVsRandomnessNW.polyNWDesign q ℓ a hq hprime.pos)) ∧
    (∀ {n m d ℓ a s : Nat}, 1 ≤ m →
      ∀ {S : Fin m → Finset (Fin d)}, HardnessVsRandomnessNW.IsNWDesign m d ℓ a S →
      ∀ {f : (Fin ℓ → Bool) → Bool},
        HardnessVsRandomnessNW.IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
      ∀ {C : NearMaxCircuitAndLinearBounds.B2Circuit}, C.size ≤ s →
      ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
        HardnessVsRandomnessNW.IsPromiseBPPCircuit n m C prom L →
      ∀ x : Fin n → Bool, prom x →
        HardnessVsRandomnessNW.derandBPP n d m (HardnessVsRandomnessNW.nwGen S f) C x = L x) ∧
    (∀ {S invDenom : Nat → Nat} {P : NaturalProofsBarrier.TruthTableProperty},
      NaturalProofsBarrier.UsefulAgainstBitSize P S →
      NaturalProofsBarrier.LargeDensity P invDenom →
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ (d : Nat) (G : (Fin d → Bool) → (Fin (2 ^ n) → Bool)),
        ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv d (2 ^ n) G
            (fun v => P n (HardnessVsRandomnessNW.finVecToWord v)) (invDenom n) →
        ∃ z : Fin d → Bool,
          ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
              (ConstructiveKarpLipton.evalTable n
                (HardnessVsRandomnessNW.finVecToWord (G z))) n (S n)) := by
  have hsyn := HardnessVsRandomnessNW.hardness_vs_randomness_synthesis
  refine ⟨fun {_ _} w hw hinv => singleton_vs_false_constant_adv_impossible w hw hinv,
    fun n learner hlt => (angluin87_mq_only_impossible n learner).2 hlt,
    fun n B learner hBud hNE hlt => angluin87_eq_only_impossible n B learner hBud hNE hlt,
    angluin87_nonproper_eq_one_query, hsyn.1, hsyn.2.2.1,
    fun hU hL => HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table hU hL⟩

/-! ## Section 4: Decidable DFA Equivalence vs. Self-Reducible `PSPACE` (`PNP.SelfReduciblePSPACE`) -/

/-- **Regular Equivalence Decidability vs. `TQBF` Oracle Non-Collapse (`angluin87_vs_self_reducible_pspace`):**
1. For finite-state DFAs over alphabet list `alpha`, `dfaEquivCheck` constructively decides
   language equivalence (`dfaEquivCheck_none_iff`), returning minimal counterexamples when they
   differ (`dfaEquivCheck_some_spec`), and `L*` synthesizes minimal DFAs in polynomial `MAT`
   queries (`angluin87_lstar_terminates_exact`).
2. For prenex `QBF` (`PSPACE`), local 3-call Bellman self-reducibility characterizes exact
   evaluation (`passesQBFLocalTests_iff_correct`), yet in the oracle regime `TQBF^A` no uniform
   oracle machine decides `OracleQBF.Sat A` across all `QBFCollapsingOracle A`
   (`no_uniform_qbf_collapsing_solver_unbounded_fuel`, `no_uniform_qbf_collapsing_solver`). -/
theorem angluin87_vs_self_reducible_pspace :
    (∀ {α : Type} {n₁ n₂ : Nat} (alpha : List α), (∀ a, a ∈ alpha) →
      ∀ (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)),
      (dfaEquivCheck alpha M₁ M₂ = none ↔ M₁.lang = M₂.lang) ∧
      (∀ {γ : List α}, dfaEquivCheck alpha M₁ M₂ = some γ → M₁.eval γ ≠ M₂.eval γ)) ∧
    (∀ {α Q : Type} [DecidableEq α] [Fintype Q] (alpha : List α), (∀ a, a ∈ alpha) →
      ∀ (M : AngDFA α Q) {L : List α → Bool}, M.lang = L →
      ∀ {m : Nat} (mat : MAT α), CorrectMAT L m mat →
      ∃ res : LStarResult α,
        lstarLearn (Fintype.card Q) alpha mat = some res ∧
        res.hyp.lang = L ∧ res.stateCount = nerodeIndex L) ∧
    (∀ run : SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : Nat,
      (∃ c₀ k₀ : Nat, ∀ x : OracleCircuit.Word, ∃ b : Bool,
        OracleTapeMachine.evalCode e SelfReduciblePSPACE.bstarQBF x
          (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔ SelfReduciblePSPACE.OracleQBF.Sat SelfReduciblePSPACE.bstarQBF x)) ∧
      (∀ A : OracleCircuit.Word → Bool, SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∀ x : OracleCircuit.Word, ∃ t : Nat, ∃ b : Bool,
          OracleTapeMachine.evalCode e A x t = some b ∧
          (b = true ↔ SelfReduciblePSPACE.OracleQBF.Sat A x))) ∧
    (¬ ∃ e : Nat, ∀ A : OracleCircuit.Word → Bool, SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : OracleCircuit.Word, ∃ b : Bool,
        OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨fun alpha halpha M₁ M₂ =>
      ⟨dfaEquivCheck_none_iff alpha halpha M₁ M₂, fun h => dfaEquivCheck_some_spec alpha M₁ M₂ h⟩,
    ?_,
    SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver_unbounded_fuel,
    SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  intro α Q _ _ alpha halpha M L hM m mat hmat
  obtain ⟨res, hrun, hlang, hner, _⟩ := angluin87_lstar_terminates_exact alpha halpha M hM hmat
  exact ⟨res, hrun, hlang, hner⟩

/-! ## Section 5: Grand Complexity-Barrier Atlas (`PNP.GrandBarrierSynthesis`) -/

/-- **Unconditional Choice-Free-Compatible Angluin (1987) & Separation Atlas
(`angluin87_unconditional_atlas`):**
Packages without `[Entailment.Consistent Peano]`:
1. Exact minimal `L*` termination (`angluin87_lstar_terminates_exact`) and explicit `O(|Σ|·m·n^2)`
   polynomial `MQ` bound (`angluin87_lstar_poly_mq_bound`);
2. Strict necessity of BOTH `EQ` (`angluin87_mq_only_impossible`) and proper `MQ`
   (`angluin87_eq_only_impossible`), contrasted with `1`-query non-proper `EQ(falseDFA)`
   (`angluin87_nonproper_eq_one_query`);
3. Concrete kernel-verified `L*` execution traces on `EVEN_ONES` (`2` states), `DIV3_BINARY`
   (`3` states), and `CONTAINS_01` (`3` states);
4. `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
   `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`. -/
theorem angluin87_unconditional_atlas :
    (∀ {α Q : Type} [DecidableEq α] [Fintype Q] (alpha : List α), (∀ a, a ∈ alpha) →
      ∀ (M : AngDFA α Q) {L : List α → Bool}, M.lang = L →
      ∀ {m : Nat} (mat : MAT α), CorrectMAT L m mat →
      ∃ res : LStarResult α,
        lstarLearn (Fintype.card Q) alpha mat = some res ∧
        res.hyp.lang = L ∧
        res.stateCount = nerodeIndex L ∧
        res.stateCount ≤ Fintype.card Q ∧
        res.finalState.eqCount ≤ nerodeIndex L ∧
        res.finalState.cache.length ≤
          (1 + alpha.length) * (Fintype.card Q + (Fintype.card Q - 1) * m) * Fintype.card Q) ∧
    (∀ (n : Nat) (learner : MQOnlyLearner),
      learner.queryBound + 1 < 2 ^ n →
      ∃ w : List Bool, w.length = n ∧
        (learner.run (singletonLang w)).1 ≠ singletonLang w) ∧
    (∀ (n B : Nat) (learner : EQOnlyLearner Bool),
      learner.WithinBudget B → learner.AllNonEmpty → B + 1 < 2 ^ n →
      ∃ (w : List Bool) (eq : ∀ {k : Nat}, AngDFA Bool (Fin k) → Option (List Bool)),
        w.length = n ∧ SoundEQ (singletonLang w) eq ∧
        (learner.evalOracle eq).2.lang ≠ singletonLang w) ∧
    (∃ res : LStarResult Bool,
      lstarLearn 2 [false, true] (matOfDFA evenOnesDFA) = some res ∧
      res.stateCount = 2 ∧ res.stateCount = nerodeIndex evenOnesLang ∧
      res.hyp.lang = evenOnesLang ∧ res.finalState.eqCount ≤ 2) ∧
    (∃ res : LStarResult Bool,
      lstarLearn 3 [false, true] (matOfDFA div3BinaryDFA) = some res ∧
      res.stateCount = 3 ∧ res.stateCount = nerodeIndex div3BinaryLang ∧
      res.hyp.lang = div3BinaryLang ∧ res.finalState.eqCount ≤ 3) ∧
    (∃ res : LStarResult Bool,
      lstarLearn 3 [false, true] (matOfDFA contains01DFA) = some res ∧
      res.stateCount = 3 ∧ res.stateCount = nerodeIndex contains01Lang ∧
      res.hyp.lang = contains01Lang ∧ res.finalState.eqCount ≤ 3) ∧
    (¬ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ c k : Nat,
        KannanTheorem.InPolySigma3 (KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬ConstructiveKarpLipton.HasCircuitOfBitSize
            (KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
    (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : NaturalProofsBarrier.TruthTableProperty,
        ¬(NaturalProofsBarrier.ConstructiveProperty P ∧
          NaturalProofsBarrier.LargeDensity P invDenom ∧
          NaturalProofsBarrier.UsefulAgainstBitSize P S)) := by
  have hsep := GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨?_,
    fun n learner hlt => (angluin87_mq_only_impossible n learner).2 hlt,
    fun n B learner hBud hNE hlt => angluin87_eq_only_impossible n B learner hBud hNE hlt,
    lstar_trace_evenOnes, lstar_trace_div3Binary, lstar_trace_contains01,
    ⟨hsep.2.1, hsep.2.2.1⟩, NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier⟩
  intro α Q _ _ alpha halpha M L hM m mat hmat
  obtain ⟨res, hrun, hlang, hner, hle, _, heq_le, _⟩ :=
    angluin87_lstar_terminates_exact alpha halpha M hM hmat
  obtain ⟨res2, hrun2, _, _, hcache, _⟩ :=
    angluin87_lstar_poly_mq_bound alpha halpha M hM hmat
  have hres_eq : res = res2 := Option.some.inj (hrun.symm.trans hrun2)
  subst hres_eq
  exact ⟨res, hrun, hlang, hner, hle, heq_le, hcache⟩

/-- **Grand Angluin (1987) & Complexity-Barrier Synthesis Atlas
(`angluin87_and_grand_barrier_atlas`):**
Master capstone combining `angluin87_unconditional_atlas` with:
1. Width-`n` layered ROBP exact learning (`lstar_learns_exact_layeredROBP_family`),
2. Sparse-singleton uniform indistinguishability & Nisan–Wigderson synthesis
   (`angluin87_vs_hardness_randomness`),
3. Regular equivalence decidability vs. `TQBF` uniform-oracle non-collapse
   (`angluin87_vs_self_reducible_pspace`),
4. The full four-barrier & escape-route synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem angluin87_and_grand_barrier_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {α Q : Type} [DecidableEq α] [Fintype Q] (alpha : List α), (∀ a, a ∈ alpha) →
      ∀ (M : AngDFA α Q) {L : List α → Bool}, M.lang = L →
      ∀ {m : Nat} (mat : MAT α), CorrectMAT L m mat →
      ∃ res : LStarResult α,
        lstarLearn (Fintype.card Q) alpha mat = some res ∧
        res.hyp.lang = L ∧ res.stateCount = nerodeIndex L ∧
        res.stateCount ≤ Fintype.card Q ∧
        res.finalState.eqCount ≤ nerodeIndex L ∧
        res.finalState.cache.length ≤
          (1 + alpha.length) * (Fintype.card Q + (Fintype.card Q - 1) * m) * Fintype.card Q) ∧
    (∃ res : LStarResult Bool,
      lstarLearn 2 [false, true] (matOfDFA evenOnesDFA) = some res ∧
      res.hyp.lang = evenOnesLang) ∧
    (∃ res : LStarResult Bool,
      lstarLearn 3 [false, true] (matOfDFA div3BinaryDFA) = some res ∧
      res.hyp.lang = div3BinaryLang) ∧
    (∃ res : LStarResult Bool,
      lstarLearn 3 [false, true] (matOfDFA contains01DFA) = some res ∧
      res.hyp.lang = contains01Lang) ∧
    (∀ {n invEps : Nat} (w : List Bool), w.length = n → invEps < 2 ^ n →
      ¬ (2 ^ n ≤ invEps * HardnessVsRandomnessNW.acceptCount n
        (fun v => xor ((singletonDFA w).eval (HardnessVsRandomnessNW.finVecToWord v))
          (falseDFA.eval (HardnessVsRandomnessNW.finVecToWord v))))) ∧
    (¬ ∃ e : Nat, ∀ A : OracleCircuit.Word → Bool, SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : OracleCircuit.Word, ∃ b : Bool,
        OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    ((∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
        NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : NaturalProofsBarrier.TruthTableProperty,
          ¬(NaturalProofsBarrier.ConstructiveProperty P ∧
            NaturalProofsBarrier.LargeDensity P invDenom ∧
            NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
        CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hua := angluin87_unconditional_atlas
  have h4 := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  obtain ⟨resE, hE1, _, _, hE2, _⟩ := hua.2.2.2.1
  obtain ⟨resD, hD1, _, _, hD2, _⟩ := hua.2.2.2.2.1
  obtain ⟨resC, hC1, _, _, hC2, _⟩ := hua.2.2.2.2.2.1
  exact ⟨hua.1, ⟨resE, hE1, hE2⟩, ⟨resD, hD1, hD2⟩, ⟨resC, hC1, hC2⟩,
    fun w hw hinv => singleton_vs_false_constant_adv_impossible w hw hinv,
    SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    ⟨h4.2.1.1, h4.2.2.2.1, h4.2.2.2.2.2.2⟩⟩

end PNP.ExactDFALearningAngluin87Atlas
