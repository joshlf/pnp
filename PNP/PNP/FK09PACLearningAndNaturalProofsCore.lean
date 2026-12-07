/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FK09LearningModelsCore
import PNP.FK09ExactLearningToExpNPTheorem
import PNP.NaturalProofsBarrier

/-!
# Uniform-Distribution PAC Learning & Natural Proofs (`PNP.FK09PACLearningAndNaturalProofsCore`)

This module develops the uniform-distribution PAC learning and Razborov–Rudich Natural Proofs
side of Fortnow and Klivans (*JCSS* 75(1):27–36, 2009; *COLT* 2006) and Carmosino–Impagliazzo–
Kabanets–Kolokolova (*CCC* 2016), together with end-to-end concrete lower-bound instantiations:

1. **Strong `PAC + MQ` Learning `⇒` Natural Property (`pacDistinguisher`,
   `pac_learning_yields_natural_property`):**
   Every uniform-distribution `PAC + MQ` learner `L` for `bitSizeClass S` at error `1/8` and
   confidence `2/3` with `2 * L.maxQueries n ≤ 2^n` yields an explicit `TruthTableProperty`
   satisfying both `NaturalProofsBarrier.UsefulAgainstBitSize` (zero false positives on `S`-size
   circuits for `n ≥ 7`) and `NaturalProofsBarrier.LargeDensity` at density `≥ 1/2`.
2. **Weak `PAC + MQ` Learning (`1/2 + 1/invGamma`) `⇒` Natural Property
   (`weakPacDistinguisher`, `weak_pac_learning_yields_natural_property`):**
   Using the general subcube Chebyshev bound (`pac_fixed_seed_general_bound`), even a weak
   learner with advantage `1 / invGamma n` (for `32 * (invGamma n)^2 ≤ 2^n` and
   `invGamma n * L.maxQueries n ≤ 2^n`) produces a large, useful natural property against
   `bitSizeClass S`.
3. **Single-Seed Distinguisher & Empirical Fresh-Sample Testing (`pacSingleSeedDistinguisher`,
   `pac_single_seed_breaks_prf`, `pacEmpiricalError`):**
   By exact finite averaging over random seeds, any `PAC + MQ` learner for `bitSizeClass S`
   admits a concrete single seed `r*` whose deterministic truth-table tester distinguishes any
   `PRFEnsemble S` from uniform random truth tables with advantage `≥ 1/2` (hence `≥ 1/3`).
4. **Learning vs. Pseudorandomness / Natural Proofs Trade-Off (`no_pac_learning_with_prf`,
   `no_weak_pac_learning_with_prf`):**
   Directly composes with `NaturalProofsBarrier.razborov_rudich_barrier` to prove that a circuit
   class containing a secure `PRFEnsemble` cannot be `PAC + MQ` learned (strongly or weakly)
   under the uniform distribution whenever the resulting truth-table tester lies in the
   adversary's distinguisher class.
5. **Concrete End-to-End Instantiations:**
   Applies the Module 1 exact learners (`parityMQLearner`, `monoConjEQLearner`,
   `halvingExactLearner` for dictators/`k`-juntas) to Module 2's unconditional diagonalizer to
   obtain explicit computable languages outside `parityCircuitClass`, `monoConjCircuitClass`,
   and bounded dictator/junta classes, plus a concrete natural property against `𝔽₂`-linear
   functions.
-/

namespace PNP.FK09PACLearningAndNaturalProofsCore

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.NaturalProofsBarrier
open PNP.FK09LearningModelsCore
open PNP.FK09ExactLearningToExpNPTheorem

/-- Binary words `{0,1}^*`, matching `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Strong `PAC + MQ` Learning Yields a Razborov–Rudich Natural Property -/

/-- Explicit truth-table property derived from a `PACMQLearner` `L`:
for `n < 7` accepts unconditionally (preserving `LargeDensity` at all small slices), and for
`n ≥ 7` accepts a truth table `T` iff `L` fails to `1/8`-approximate `evalTable n T` on more
than `1/3` of its random seeds (`pacDefeatsTable L n T`). -/
def pacDistinguisher {H : Type} (L : PACMQLearner H) : TruthTableProperty :=
  fun n T => if n < 7 then true else pacDefeatsTable L n T

/-- Pointwise agreement of `evalTable n (circuitTable n C)` with `evalPure C` on `{0,1}^n`. -/
theorem evalTable_circuitTable_eq (n : Nat) (C : OracleCircuit.Circuit) :
    ∀ x : Word, x.length = n → evalTable n (circuitTable n C) x = evalPure C x := by
  intro x hx
  have hmem : x ∈ wordsOfLen n := (mem_wordsOfLen_iff n x).mpr hx
  have hrec : (wordsOfLen n).map (evalTable n (circuitTable n C)) =
      (wordsOfLen n).map (evalPure C) :=
    map_evalTable_eq_of_length (circuitTable_length n C)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have h1 := congrArg (fun l => l[i]?) hrec
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi] using h1

/-- `pacGoodSeeds` depends only on the target function's values on `{0,1}^n` when `L` is
evaluated on truth tables? Wait: `runPACMQ L n r f` may query points `x` with `x.length ≠ n`,
so we define `sliceOnly f n x := if x.length = n then f x else false` and observe that
`evalTable n T` is ALREADY `false` off slice `n`, and `evalTable n (circuitTable n C)` is
in `bitSizeClass S` at slice `n` whenever `C ∈ bitSizeClass S`! -/
theorem inBitSizeClassAt_evalTable_circuitTable {S : Nat → Nat} {n : Nat}
    {C : OracleCircuit.Circuit} (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hlen : (OracleCircuit.encode C).length ≤ S n) :
    InCircuitClassAt (bitSizeClass S) (evalTable n (circuitTable n C)) n := by
  refine ⟨C, ⟨hwf, hvc, hlen⟩, hwf, hvc, fun z hz => ?_⟩
  exact (evalTable_circuitTable_eq n C z hz).symm

/-- **Usefulness of `pacDistinguisher` (`pacDistinguisher_useful`):**
If `L` `PAC`-learns `bitSizeClass S` at error `1/8` and confidence `2/3`, then
`pacDistinguisher L` rejects EVERY truth table computed by an `S n`-bit circuit for all `n ≥ 7`. -/
theorem pacDistinguisher_useful {H : Type} (L : PACMQLearner H) (S : Nat → Nat)
    (hlearn : PACLearnsUniform L (bitSizeClass S) (fun _ => 8) (fun _ => 3)) :
    UsefulAgainstBitSize (pacDistinguisher L) S := by
  refine ⟨7, fun n hn C hwf hvc hlen => ?_⟩
  have hnotlt : ¬ (n < 7) := by omega
  unfold pacDistinguisher
  simp only [hnotlt, ↓reduceIte]
  have hin := inBitSizeClassAt_evalTable_circuitTable hwf hvc hlen
  have hgood : (3 - 1) * 2 ^ (L.randBits n) ≤
      3 * pacGoodSeeds L n 8 (evalTable n (circuitTable n C)) :=
    hlearn n (evalTable n (circuitTable n C)) hin
  unfold pacDefeatsTable
  exact decide_eq_false (by omega)

/-- **Largeness of `pacDistinguisher` (`pacDistinguisher_large`):**
Whenever `2 * L.maxQueries n ≤ 2 ^ n` for all `n ≥ 7`, `pacDistinguisher L` accepts at least
`1/2` of all `2^(2^n)` truth tables at EVERY slice `n`. -/
theorem pacDistinguisher_large {H : Type} (L : PACMQLearner H)
    (hq : ∀ n ≥ 7, 2 * L.maxQueries n ≤ 2 ^ n) :
    LargeDensity (pacDistinguisher L) (fun _ => 2) := by
  intro n
  unfold uniformHits allTruthTables pacDistinguisher
  by_cases hlt : n < 7
  · simp only [hlt, ↓reduceIte]
    have hfilt : (wordsOfLen (2 ^ n)).filter (fun _ => true) = wordsOfLen (2 ^ n) := by
      rw [List.filter_eq_self]
      intro _ _; rfl
    rw [hfilt, wordsOfLen_length (2 ^ n)]
    omega
  · simp only [hlt, ↓reduceIte]
    exact pac_hard_tables_majority L (by omega) (hq n (by omega))

/-- **Strong `PAC + MQ` Learning `⇒` Natural Property & Zero-False-Positive PRF Distinguisher:**
Packages usefulness, largeness (`density ≥ 1/2`), and unconditional distinguishing of any
`PRFEnsemble S` with zero false positives via `NaturalProofsBarrier`. -/
theorem pac_learning_yields_natural_property {H : Type} (L : PACMQLearner H) (S : Nat → Nat)
    (hlearn : PACLearnsUniform L (bitSizeClass S) (fun _ => 8) (fun _ => 3))
    (hq : ∀ n ≥ 7, 2 * L.maxQueries n ≤ 2 ^ n) :
    UsefulAgainstBitSize (pacDistinguisher L) S ∧
      LargeDensity (pacDistinguisher L) (fun _ => 2) ∧
      ∀ F : PRFEnsemble S, ∃ n₀ : Nat, ∀ n ≥ n₀,
        prfHits F (pacDistinguisher L) n = 0 ∧
        DistinguishesPRFWithInvAdvantage F (pacDistinguisher L) (fun _ => 2) n := by
  have hUse := pacDistinguisher_useful L S hlearn
  have hLarge := pacDistinguisher_large L hq
  refine ⟨hUse, hLarge, fun F => ?_⟩
  obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_prf_with_zero_false_positives F hUse hLarge
  exact ⟨n₀, fun n hn => ⟨(hn₀ n hn).1, (hn₀ n hn).2.2⟩⟩

/-! ## Section 2: Weak `PAC + MQ` Learning (`1/2 + 1/invGamma`) Yields a Natural Property -/

/-- Truth-table predicate identifying truth tables that defeat a weak `PACMQLearner L`
at advantage `1 / invGamma n` and confidence `2/3`. -/
def weakPacDefeatsTable {H : Type} (L : PACMQLearner H) (invGamma : Nat → Nat)
    (n : Nat) (T : Word) : Bool :=
  decide (3 * weakPacGoodSeeds L n (invGamma n) (evalTable n T) < 2 * 2 ^ (L.randBits n))

/-- Natural truth-table property associated with a weak `PACMQLearner L` with threshold `n₀`. -/
def weakPacDistinguisher {H : Type} (L : PACMQLearner H) (invGamma : Nat → Nat)
    (n₀ : Nat) : TruthTableProperty :=
  fun n T => if n < n₀ then true else weakPacDefeatsTable L invGamma n T

/-- Fixed-seed Chebyshev bound for weak learners (`WeakApproxCorrect n g`):
whenever `4 ≤ g`, `2 * g ≤ 2 ^ n`, and `g * L.maxQueries n ≤ 2 ^ n`, for every fixed seed `r`,
the number `c` of truth tables `T` weakly approximated by `runPACMQ L n r (evalTable n T)`
at advantage `1 / g` satisfies `2 ^ n * c ≤ 4 * g * g * 2 ^ (2 ^ n)`. -/
theorem weak_pac_fixed_seed_bound {H : Type} (L : PACMQLearner H) {n g : Nat}
    (hg : 4 ≤ g) (h2g : 2 * g ≤ 2 ^ n) (hq : g * L.maxQueries n ≤ 2 ^ n) (r : Word) :
    2 ^ n * ((wordsOfLen (2 ^ n)).filter fun T =>
      decide (WeakApproxCorrect n g (L.evalHyp (runPACMQ L n r (evalTable n T)))
        (evalTable n T))).length ≤
      4 * g * g * 2 ^ (2 ^ n) := by
  let D := 2 ^ n / g
  have hg_pos : 0 < g := by omega
  have hD_pos : 1 ≤ D := by
    dsimp only [D]
    exact (Nat.le_div_iff_mul_le hg_pos).mpr (by omega)
  have hgD_le : g * D ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) g
  have h2gD_ge : 2 ^ n ≤ 2 * g * D := by
    have hlt : 2 ^ n < g * (D + 1) := by
      have hdiv := Nat.lt_mul_div_succ (2 ^ n) hg_pos
      simpa [D, Nat.mul_comm] using hdiv
    have hmul : g * (D + 1) ≤ 2 * g * D := by
      have : g * (D + 1) = g * D + g := by ring
      have : 2 * g * D = g * D + g * D := by ring
      have hle : g ≤ g * D := Nat.le_mul_of_pos_right g hD_pos
      omega
    omega
  have hgen := pac_fixed_seed_general_bound L n D r
  have hsub :
      ((wordsOfLen (2 ^ n)).filter fun T =>
        decide (WeakApproxCorrect n g (L.evalHyp (runPACMQ L n r (evalTable n T)))
          (evalTable n T))).length ≤
      ((wordsOfLen (2 ^ n)).filter fun T =>
        decide (2 * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T) +
          D ≤ 2 ^ n - L.maxQueries n)).length := by
    have hmono : ∀ (l : List Word) (p q : Word → Bool),
        (∀ T ∈ l, p T = true → q T = true) → (l.filter p).length ≤ (l.filter q).length := by
      intro l p q hpq
      induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.filter_cons]
          have hr := ih (fun b hb => hpq b (List.mem_cons_of_mem a hb))
          cases hpa : p a with
          | false => cases q a <;> simp <;> omega
          | true => simp [hpq a List.mem_cons_self hpa]; omega
    refine hmono (wordsOfLen (2 ^ n)) _ _ fun T _ hp => ?_
    have hw : 2 * g * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T)))
        (evalTable n T) ≤ (g - 2) * 2 ^ n := of_decide_eq_true hp
    have hsum : g * (2 * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T)))
        (evalTable n T) + D + L.maxQueries n) ≤ g * 2 ^ n := by
      have h1 : g * (2 * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T)))
          (evalTable n T)) = 2 * g * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T)))
          (evalTable n T) := by ring
      have h2 : (g - 2) * 2 ^ n + 2 ^ n + 2 ^ n = g * 2 ^ n := by
        cases g with
        | zero => omega
        | succ g1 =>
            cases g1 with
            | zero => omega
            | succ g2 =>
                have hsub : g2 + 1 + 1 - 2 = g2 := by omega
                rw [hsub]
                ring
      rw [Nat.mul_add, Nat.mul_add, h1]
      omega
    have hcancel := Nat.le_of_mul_le_mul_left hsum hg_pos
    exact decide_eq_true (by omega)
  have hbound : D * D * ((wordsOfLen (2 ^ n)).filter fun T =>
      decide (WeakApproxCorrect n g (L.evalHyp (runPACMQ L n r (evalTable n T)))
        (evalTable n T))).length ≤ 2 ^ n * 2 ^ (2 ^ n) :=
    Nat.le_trans (Nat.mul_le_mul_left (D * D) hsub) hgen
  have hmul4gg := Nat.mul_le_mul_left (4 * g * g) hbound
  have hsq : 2 ^ n * 2 ^ n ≤ (2 * g * D) * (2 * g * D) := Nat.mul_le_mul h2gD_ge h2gD_ge
  have hsq_eq : (2 * g * D) * (2 * g * D) = (4 * g * g) * (D * D) := by ring
  rw [hsq_eq] at hsq
  have hstep : (2 ^ n * 2 ^ n) * ((wordsOfLen (2 ^ n)).filter fun T =>
      decide (WeakApproxCorrect n g (L.evalHyp (runPACMQ L n r (evalTable n T)))
        (evalTable n T))).length ≤ (4 * g * g) * (2 ^ n * 2 ^ (2 ^ n)) := by
    calc (2 ^ n * 2 ^ n) * _
        ≤ ((4 * g * g) * (D * D)) * _ := Nat.mul_le_mul_right _ hsq
      _ = (4 * g * g) * (D * D * _) := by ring
      _ ≤ (4 * g * g) * (2 ^ n * 2 ^ (2 ^ n)) := hmul4gg
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have hstep' : 2 ^ n * (2 ^ n * ((wordsOfLen (2 ^ n)).filter fun T =>
      decide (WeakApproxCorrect n g (L.evalHyp (runPACMQ L n r (evalTable n T)))
        (evalTable n T))).length) ≤ 2 ^ n * (4 * g * g * 2 ^ (2 ^ n)) := by
    have hl : 2 ^ n * (2 ^ n * ((wordsOfLen (2 ^ n)).filter fun T =>
        decide (WeakApproxCorrect n g (L.evalHyp (runPACMQ L n r (evalTable n T)))
          (evalTable n T))).length) = (2 ^ n * 2 ^ n) * ((wordsOfLen (2 ^ n)).filter fun T =>
        decide (WeakApproxCorrect n g (L.evalHyp (runPACMQ L n r (evalTable n T)))
          (evalTable n T))).length := by ring
    have hr : 2 ^ n * (4 * g * g * 2 ^ (2 ^ n)) = (4 * g * g) * (2 ^ n * 2 ^ (2 ^ n)) := by ring
    rw [hl, hr]
    exact hstep
  exact Nat.le_of_mul_le_mul_left hstep' hpos

/-- **Majority Hard-Table Theorem for Weak Learners (`weak_pac_hard_tables_majority`):**
Whenever `4 ≤ invGamma n`, `32 * (invGamma n)^2 ≤ 2^n`, and `invGamma n * L.maxQueries n ≤ 2^n`,
strictly more than half of all `2^(2^n)` truth tables defeat the weak learner `L` at
advantage `1 / invGamma n` and confidence `2/3`. -/
theorem weak_pac_hard_tables_majority {H : Type} (L : PACMQLearner H) (invGamma : Nat → Nat)
    {n : Nat} (hg : 4 ≤ invGamma n) (hgap : 32 * invGamma n * invGamma n ≤ 2 ^ n)
    (hq : invGamma n * L.maxQueries n ≤ 2 ^ n) :
    2 ^ (2 ^ n) ≤ 2 * ((wordsOfLen (2 ^ n)).filter (weakPacDefeatsTable L invGamma n)).length := by
  let g := invGamma n
  let Ts := wordsOfLen (2 ^ n)
  let Rs := wordsOfLen (L.randBits n)
  let goodPair (T r : Word) : Bool :=
    decide (WeakApproxCorrect n g (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T))
  have hfub := sum_filter_indicators Ts Rs goodPair
  have h2g : 2 * g ≤ 2 ^ n := by
    have h4 : 2 * g ≤ 32 * g * g := by nlinarith
    exact Nat.le_trans h4 hgap
  have hrow_ub : ∀ r ∈ Rs, 8 * (Ts.filter fun T => goodPair T r).length ≤ 2 ^ (2 ^ n) := by
    intro r _
    have hb := weak_pac_fixed_seed_bound L hg h2g hq r
    have hmul : (32 * g * g) * (Ts.filter fun T => goodPair T r).length ≤
        (4 * g * g) * 2 ^ (2 ^ n) :=
      Nat.le_trans (Nat.mul_le_mul_right _ hgap) hb
    have hgg_pos : 0 < 4 * g * g := by nlinarith
    have hmul' : (4 * g * g) * (8 * (Ts.filter fun T => goodPair T r).length) ≤
        (4 * g * g) * 2 ^ (2 ^ n) := by
      have hl : (4 * g * g) * (8 * (Ts.filter fun T => goodPair T r).length) =
          (32 * g * g) * (Ts.filter fun T => goodPair T r).length := by ring
      rw [hl]
      exact hmul
    exact Nat.le_of_mul_le_mul_left hmul' hgg_pos
  have hsum_ub : 8 * (Rs.map fun r => (Ts.filter fun T => goodPair T r).length).sum ≤
      Rs.length * 2 ^ (2 ^ n) := by
    have hmul_sum : (Rs.map fun r => 8 * (Ts.filter fun T => goodPair T r).length).sum =
        8 * (Rs.map fun r => (Ts.filter fun T => goodPair T r).length).sum := by
      clear hrow_ub hfub
      induction Rs with
      | nil => simp
      | cons r tl ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    rw [← hmul_sum]
    exact list_sum_le_mul_length Rs (fun r => 8 * (Ts.filter fun T => goodPair T r).length)
      (2 ^ (2 ^ n)) hrow_ub
  let learnedPred (T : Word) : Bool := !weakPacDefeatsTable L invGamma n T
  have hlb : (Ts.filter learnedPred).length * (2 * 2 ^ (L.randBits n)) ≤
      3 * (Ts.map fun T => (Rs.filter fun r => goodPair T r).length).sum := by
    have hmul_sum : (Ts.map fun T => 3 * (Rs.filter fun r => goodPair T r).length).sum =
        3 * (Ts.map fun T => (Rs.filter fun r => goodPair T r).length).sum := by
      clear hsum_ub hrow_ub hfub
      induction Ts with
      | nil => simp
      | cons T tl ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    rw [← hmul_sum]
    refine list_mul_filter_le_sum Ts
      (fun T => 3 * (Rs.filter fun r => goodPair T r).length)
      learnedPred (2 * 2 ^ (L.randBits n)) fun T _ hT => ?_
    dsimp only [learnedPred, weakPacDefeatsTable] at hT
    have hnot : ¬ (3 * weakPacGoodSeeds L n g (evalTable n T) < 2 * 2 ^ (L.randBits n)) := by
      simpa [Bool.not_eq_true', decide_eq_false_iff_not] using hT
    have hge : 2 * 2 ^ (L.randBits n) ≤ 3 * weakPacGoodSeeds L n g (evalTable n T) := by omega
    exact hge
  have hlearned_bound : 16 * (Ts.filter learnedPred).length ≤ 3 * 2 ^ (2 ^ n) := by
    have hmul8 := Nat.mul_le_mul_left 8 hlb
    have hmul3 := Nat.mul_le_mul_left 3 hsum_ub
    rw [← hfub] at hmul3
    have hRs_len : Rs.length = 2 ^ (L.randBits n) := wordsOfLen_length (L.randBits n)
    rw [hRs_len] at hmul3
    have hcomb : 8 * ((Ts.filter learnedPred).length * (2 * 2 ^ (L.randBits n))) ≤
        3 * (2 ^ (L.randBits n) * 2 ^ (2 ^ n)) := by
      calc 8 * ((Ts.filter learnedPred).length * (2 * 2 ^ (L.randBits n)))
          ≤ 8 * (3 * (Ts.map fun T => (Rs.filter fun r => goodPair T r).length).sum) := hmul8
        _ = 3 * (8 * (Ts.map fun T => (Rs.filter fun r => goodPair T r).length).sum) := by ring
        _ ≤ 3 * (2 ^ (L.randBits n) * 2 ^ (2 ^ n)) := hmul3
    have hpos : 0 < 2 ^ (L.randBits n) := Nat.pow_pos (by omega)
    have hcomb' : 2 ^ (L.randBits n) * (16 * (Ts.filter learnedPred).length) ≤
        2 ^ (L.randBits n) * (3 * 2 ^ (2 ^ n)) := by
      have hl : 2 ^ (L.randBits n) * (16 * (Ts.filter learnedPred).length) =
          8 * ((Ts.filter learnedPred).length * (2 * 2 ^ (L.randBits n))) := by ring
      have hr : 2 ^ (L.randBits n) * (3 * 2 ^ (2 ^ n)) =
          3 * (2 ^ (L.randBits n) * 2 ^ (2 ^ n)) := by ring
      rw [hl, hr]
      exact hcomb
    exact Nat.le_of_mul_le_mul_left hcomb' hpos
  have hpart := list_filter_partition_length Ts (weakPacDefeatsTable L invGamma n)
  have hTlen : Ts.length = 2 ^ (2 ^ n) := wordsOfLen_length (2 ^ n)
  rw [hTlen] at hpart
  change (Ts.filter (weakPacDefeatsTable L invGamma n)).length +
      (Ts.filter learnedPred).length = 2 ^ (2 ^ n) at hpart
  change 2 ^ (2 ^ n) ≤ 2 * (Ts.filter (weakPacDefeatsTable L invGamma n)).length
  omega

/-- **Weak `PAC + MQ` Learning `⇒` Natural Property (`weak_pac_learning_yields_natural_property`):**
Even a weak uniform-distribution learner achieving accuracy `1/2 + 1 / invGamma n` with
`32 * (invGamma n)^2 ≤ 2^n` and `invGamma n * L.maxQueries n ≤ 2^n` for `n ≥ n₀` yields a
large (`density ≥ 1/2`), useful natural property against `bitSizeClass S`! -/
theorem weak_pac_learning_yields_natural_property {H : Type} (L : PACMQLearner H)
    (S invGamma : Nat → Nat) (n₀ : Nat)
    (hlearn : WeakPACLearnsUniform L (bitSizeClass S) invGamma (fun _ => 3))
    (hg : ∀ n ≥ n₀, 4 ≤ invGamma n)
    (hgap : ∀ n ≥ n₀, 32 * invGamma n * invGamma n ≤ 2 ^ n)
    (hq : ∀ n ≥ n₀, invGamma n * L.maxQueries n ≤ 2 ^ n) :
    UsefulAgainstBitSize (weakPacDistinguisher L invGamma n₀) S ∧
      LargeDensity (weakPacDistinguisher L invGamma n₀) (fun _ => 2) := by
  constructor
  · refine ⟨n₀, fun n hn C hwf hvc hlen => ?_⟩
    have hnotlt : ¬ (n < n₀) := by omega
    unfold weakPacDistinguisher
    simp only [hnotlt, ↓reduceIte]
    have hin := inBitSizeClassAt_evalTable_circuitTable hwf hvc hlen
    have hgood : (3 - 1) * 2 ^ (L.randBits n) ≤
        3 * weakPacGoodSeeds L n (invGamma n) (evalTable n (circuitTable n C)) :=
      hlearn n (evalTable n (circuitTable n C)) hin
    unfold weakPacDefeatsTable
    exact decide_eq_false (by omega)
  · intro n
    unfold uniformHits allTruthTables weakPacDistinguisher
    by_cases hlt : n < n₀
    · simp only [hlt, ↓reduceIte]
      have hfilt : (wordsOfLen (2 ^ n)).filter (fun _ => true) = wordsOfLen (2 ^ n) := by
        rw [List.filter_eq_self]
        intro _ _; rfl
      rw [hfilt, wordsOfLen_length (2 ^ n)]
      omega
    · simp only [hlt, ↓reduceIte]
      exact weak_pac_hard_tables_majority L invGamma (hg n (by omega))
        (hgap n (by omega)) (hq n (by omega))

/-! ## Section 3: Single-Seed Constructive Distinguisher & Empirical Sample Testing -/

/-- Deterministic truth-table distinguisher obtained by fixing a SINGLE random seed `r`:
accepts truth table `T` iff the hypothesis output by `runPACMQ L n r (evalTable n T)` has
error strictly greater than `1/8` on `evalTable n T`. Runs in `poly(2^n)` time whenever `L`
runs in `poly(n)` time! -/
def pacSingleSeedDistinguisher {H : Type} (L : PACMQLearner H) (r : Word) : TruthTableProperty :=
  fun n T => decide (¬ ApproxCorrect n 8 (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T))

/-- Empirical error count of hypothesis `h` against truth table `T` on an explicit finite list
of fresh test samples `samples : List Word`. -/
def pacEmpiricalDisagreements (n : Nat) (h : Word → Bool) (T : Word) (samples : List Word) : Nat :=
  (samples.filter fun x => decide (h x ≠ evalTable n T x)).length

/-- Empirical fresh-sample distinguisher: runs `L` with seed `r` on `evalTable n T`, then checks
whether empirical error on `samples` exceeds `samples.length / 8`. -/
def pacEmpiricalDistinguisher {H : Type} (L : PACMQLearner H) (r : Word)
    (samples : Nat → List Word) : TruthTableProperty :=
  fun n T =>
    let h := runPACMQ L n r (evalTable n T)
    decide ((samples n).length < 8 * pacEmpiricalDisagreements n (L.evalHyp h) T (samples n))

/-- When `samples n = wordsOfLen n`, `pacEmpiricalDistinguisher` coincides identically with
`pacSingleSeedDistinguisher` on every truth table `T`. -/
theorem pacEmpiricalDistinguisher_full_eq {H : Type} (L : PACMQLearner H) (r : Word) (n : Nat)
    (T : Word) :
    pacEmpiricalDistinguisher L r wordsOfLen n T = pacSingleSeedDistinguisher L r n T := by
  unfold pacEmpiricalDistinguisher pacSingleSeedDistinguisher
  dsimp only
  have heq_cnt : pacEmpiricalDisagreements n (L.evalHyp (runPACMQ L n r (evalTable n T))) T
      (wordsOfLen n) = disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T) :=
    rfl
  rw [heq_cnt, wordsOfLen_length n]
  by_cases h : ApproxCorrect n 8 (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T)
  · have hle : 8 * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T) ≤
        2 ^ n := h
    rw [decide_eq_false (by omega), decide_eq_false (not_not.mpr h)]
  · have hgt : 2 ^ n < 8 * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T)))
        (evalTable n T) := by
      unfold ApproxCorrect at h
      omega
    rw [decide_eq_true hgt, decide_eq_true h]

private theorem exists_le_avg {α : Type} :
    ∀ (l : List α) (w : α → Nat) (M : Nat), l ≠ [] →
      (l.map w).sum ≤ l.length * M → ∃ a ∈ l, w a ≤ M
  | [], _, _, hne, _ => absurd rfl hne
  | [a], w, M, _, hsum => by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        List.length_cons, List.length_nil] at hsum
      exact ⟨a, List.mem_cons_self, by omega⟩
  | a :: b :: tl, w, M, _, hsum => by
      by_cases ha : w a ≤ M
      · exact ⟨a, List.mem_cons_self, ha⟩
      · have hsum' : w a + ((b :: tl).map w).sum ≤ ((b :: tl).length + 1) * M := by
          simpa only [List.map_cons, List.sum_cons, List.length_cons] using hsum
        have htl_sum : ((b :: tl).map w).sum ≤ (b :: tl).length * M := by
          have hmul : ((b :: tl).length + 1) * M = (b :: tl).length * M + M := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        obtain ⟨x, hx, hxw⟩ := exists_le_avg (b :: tl) w M (List.cons_ne_nil _ _) htl_sum
        exact ⟨x, List.mem_cons_of_mem a hx, hxw⟩

/-- **Single-Seed PRF Breaking Theorem (`pac_single_seed_breaks_prf`):**
Given any `PACMQLearner L` learning `bitSizeClass S` at `(invEps = 8, invDelta = 3)` and any
`PRFEnsemble S` `F`, at every slice `n ≥ 7` with `2 * L.maxQueries n ≤ 2 ^ n` there exists a
concrete single random seed `r* ∈ wordsOfLen (L.randBits n)` such that the deterministic
single-seed tester `pacSingleSeedDistinguisher L r*` distinguishes `F` from uniform random
truth tables with advantage at least `1/2` (and hence `DistinguishesPRFWithInvAdvantage ... (fun _ => 2) n`)! -/
theorem pac_single_seed_breaks_prf {H : Type} (L : PACMQLearner H) (S : Nat → Nat)
    (F : PRFEnsemble S) (n : Nat)
    (hlearn : PACLearnsUniform L (bitSizeClass S) (fun _ => 8) (fun _ => 3))
    (hn : 7 ≤ n) (hq : 2 * L.maxQueries n ≤ 2 ^ n) :
    ∃ rStar ∈ wordsOfLen (L.randBits n),
      DistinguishesPRFWithInvAdvantage F (pacSingleSeedDistinguisher L rStar) (fun _ => 2) n := by
  let Rs := wordsOfLen (L.randBits n)
  let Ks := List.finRange (F.seedCount n)
  let failPair (k : Fin (F.seedCount n)) (r : Word) : Bool :=
    pacSingleSeedDistinguisher L r n (circuitTable n (F.fn n k))
  have hfub := sum_filter_indicators Ks Rs failPair
  have hkey_ub : ∀ k ∈ Ks, 3 * (Rs.filter fun r => failPair k r).length ≤ 2 ^ (L.randBits n) := by
    intro k _
    have hin := inBitSizeClassAt_evalTable_circuitTable
      (F.wellFormed n k) (F.varCount_eq n k) (F.size_le n k)
    have hgood : (3 - 1) * 2 ^ (L.randBits n) ≤
        3 * pacGoodSeeds L n 8 (evalTable n (circuitTable n (F.fn n k))) :=
      hlearn n (evalTable n (circuitTable n (F.fn n k))) hin
    let pred (r : Word) : Bool :=
      decide (ApproxCorrect n 8
        (L.evalHyp (runPACMQ L n r (evalTable n (circuitTable n (F.fn n k)))))
        (evalTable n (circuitTable n (F.fn n k))))
    have hpart : (Rs.filter pred).length + (Rs.filter fun r => !pred r).length = 2 ^ (L.randBits n) := by
      have hp := list_filter_partition_length Rs pred
      rwa [wordsOfLen_length (L.randBits n)] at hp
    have hfilt_eq : Rs.filter (fun r => failPair k r) = Rs.filter (fun r => !pred r) := by
      refine List.filter_congr fun r _ => ?_
      dsimp only [failPair, pacSingleSeedDistinguisher, pred]
      by_cases ha : ApproxCorrect n 8
          (L.evalHyp (runPACMQ L n r (evalTable n (circuitTable n (F.fn n k)))))
          (evalTable n (circuitTable n (F.fn n k)))
      · simp [ha]
      · simp [ha]
    have hgood' : (3 - 1) * 2 ^ (L.randBits n) ≤ 3 * (Rs.filter pred).length := hgood
    rw [hfilt_eq]
    omega
  have hsum_ub : (Rs.map fun r => 3 * (Ks.filter fun k => failPair k r).length).sum ≤
      Rs.length * F.seedCount n := by
    have hmul_l : (Rs.map fun r => 3 * (Ks.filter fun k => failPair k r).length).sum =
        3 * (Rs.map fun r => (Ks.filter fun k => failPair k r).length).sum := by
      clear hkey_ub hfub
      induction Rs with
      | nil => simp
      | cons r tl ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    have hmul_k : (Ks.map fun k => 3 * (Rs.filter fun r => failPair k r).length).sum =
        3 * (Ks.map fun k => (Rs.filter fun r => failPair k r).length).sum := by
      clear hkey_ub hfub
      induction Ks with
      | nil => simp
      | cons k tl ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    have hKbound := list_sum_le_mul_length Ks
      (fun k => 3 * (Rs.filter fun r => failPair k r).length) (2 ^ (L.randBits n)) hkey_ub
    rw [hmul_l, ← hfub, ← hmul_k]
    have hKlen : Ks.length = F.seedCount n := List.length_finRange
    have hRlen : Rs.length = 2 ^ (L.randBits n) := wordsOfLen_length (L.randBits n)
    rw [hKlen] at hKbound
    rw [hRlen, Nat.mul_comm (2 ^ (L.randBits n))]
    exact hKbound
  have hRs_ne : Rs ≠ [] := by
    intro he
    have hl : Rs.length = 2 ^ (L.randBits n) := wordsOfLen_length (L.randBits n)
    rw [he] at hl
    have hpos : 0 < 2 ^ (L.randBits n) := Nat.pow_pos (by omega)
    simp at hl
    omega
  obtain ⟨rStar, hrMem, hrBound⟩ := exists_le_avg Rs
    (fun r => 3 * (Ks.filter fun k => failPair k r).length) (F.seedCount n) hRs_ne hsum_ub
  refine ⟨rStar, hrMem, ?_⟩
  -- Lower bound `uniformHits (pacSingleSeedDistinguisher L rStar) n ≥ (7/8) * 2^(2^n)`.
  have h128 : 128 ≤ 2 ^ n := by
    have h7 : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    simpa using h7
  have hgood_uni : 8 * ((wordsOfLen (2 ^ n)).filter fun T =>
      decide (ApproxCorrect n 8 (L.evalHyp (runPACMQ L n rStar (evalTable n T)))
        (evalTable n T))).length ≤ 2 ^ (2 ^ n) := by
    have hb := pac_fixed_seed_approx8_bound L (by omega) hq rStar
    have h128_mul := Nat.le_trans (Nat.mul_le_mul_right _ h128) hb
    omega
  have hpart_uni := list_filter_partition_length (wordsOfLen (2 ^ n)) (fun T =>
    decide (ApproxCorrect n 8 (L.evalHyp (runPACMQ L n rStar (evalTable n T))) (evalTable n T)))
  rw [wordsOfLen_length (2 ^ n)] at hpart_uni
  have huni_eq : uniformHits (pacSingleSeedDistinguisher L rStar) n =
      ((wordsOfLen (2 ^ n)).filter fun T =>
        !decide (ApproxCorrect n 8 (L.evalHyp (runPACMQ L n rStar (evalTable n T)))
          (evalTable n T))).length := by
    unfold uniformHits allTruthTables pacSingleSeedDistinguisher
    congr 1
    refine List.filter_congr fun T _ => ?_
    by_cases ha : ApproxCorrect n 8 (L.evalHyp (runPACMQ L n rStar (evalTable n T))) (evalTable n T)
    · simp [ha]
    · simp [ha]
  have huni_lb : 7 * 2 ^ (2 ^ n) ≤ 8 * uniformHits (pacSingleSeedDistinguisher L rStar) n := by
    rw [huni_eq]
    omega
  have hprf_ub : 3 * prfHits F (pacSingleSeedDistinguisher L rStar) n ≤ F.seedCount n := hrBound
  -- Combine `8 * u ≥ 7 * U` and `3 * f ≤ s` to get `2 * (u * s - f * U) ≥ U * s` (`13/24 ≥ 1/2`).
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap
  dsimp only
  set U := 2 ^ (2 ^ n)
  set s := F.seedCount n
  set u := uniformHits (pacSingleSeedDistinguisher L rStar) n
  set f := prfHits F (pacSingleSeedDistinguisher L rStar) n
  have hge : u * s ≥ f * U := by
    have h1 : 21 * (U * s) ≤ 24 * (u * s) := by nlinarith
    have h2 : 24 * (f * U) ≤ 8 * (U * s) := by nlinarith
    nlinarith
  simp only [hge, ↓reduceIte]
  have hgap24 : 13 * (U * s) ≤ 24 * (u * s - f * U) := by
    have hsub : 24 * (u * s - f * U) = 24 * (u * s) - 24 * (f * U) := Nat.mul_sub_left_distrib _ _ _
    have h1 : 21 * (U * s) ≤ 24 * (u * s) := by nlinarith
    have h2 : 24 * (f * U) ≤ 8 * (U * s) := by nlinarith
    omega
  rw [Nat.mul_comm s U]
  omega

/-! ## Section 4: Learning vs. Pseudorandomness / Natural Proofs Trade-Off -/

/-- **No Strong `PAC + MQ` Learning in the Presence of a Secure PRF (`no_pac_learning_with_prf`):**
Directly invokes `NaturalProofsBarrier.razborov_rudich_barrier`: if `F : PRFEnsemble S` is
secure against distinguisher class `IsEasy` at advantage `1/2`, and `pacDistinguisher L` lies
in `IsEasy` with `2 * L.maxQueries n ≤ 2^n` for `n ≥ 7`, then `L` CANNOT `PAC`-learn
`bitSizeClass S` at error `1/8` and confidence `2/3`. -/
theorem no_pac_learning_with_prf {H : Type} (L : PACMQLearner H) (S : Nat → Nat)
    (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop)
    (hSec : ∀ D : TruthTableProperty, IsEasy D →
      ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D (fun _ => 2) n)
    (hEasy : IsEasy (pacDistinguisher L))
    (hq : ∀ n ≥ 7, 2 * L.maxQueries n ≤ 2 ^ n) :
    ¬ PACLearnsUniform L (bitSizeClass S) (fun _ => 8) (fun _ => 3) := by
  intro hlearn
  have hUse := pacDistinguisher_useful L S hlearn
  have hLarge := pacDistinguisher_large L hq
  exact razborov_rudich_barrier F IsEasy hSec (pacDistinguisher L) ⟨hEasy, hLarge, hUse⟩

/-- **Concrete `BinaryMachine` Version (`no_pac_learning_with_constructive_prf`):**
Directly invokes `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` when
`pacDistinguisher L` satisfies `NaturalProofsBarrier.ConstructiveProperty`. -/
theorem no_pac_learning_with_constructive_prf {H : Type} (L : PACMQLearner H) (S : Nat → Nat)
    (F : PRFEnsemble S) (hSec : PRFSecure F (fun _ => 2))
    (hCons : ConstructiveProperty (pacDistinguisher L))
    (hq : ∀ n ≥ 7, 2 * L.maxQueries n ≤ 2 ^ n) :
    ¬ PACLearnsUniform L (bitSizeClass S) (fun _ => 8) (fun _ => 3) := by
  intro hlearn
  have hUse := pacDistinguisher_useful L S hlearn
  have hLarge := pacDistinguisher_large L hq
  exact razborov_rudich_natural_proofs_barrier F hSec (pacDistinguisher L) ⟨hCons, hLarge, hUse⟩

/-- **No Weak `PAC + MQ` Learning in the Presence of a Secure PRF (`no_weak_pac_learning_with_prf`):**
Even weak uniform-distribution learning at advantage `1 / invGamma n` is ruled out by a secure
`PRFEnsemble S` whenever `weakPacDistinguisher L invGamma n₀` lies in `IsEasy`. -/
theorem no_weak_pac_learning_with_prf {H : Type} (L : PACMQLearner H)
    (S invGamma : Nat → Nat) (n₀ : Nat)
    (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop)
    (hSec : ∀ D : TruthTableProperty, IsEasy D →
      ¬ ∃ m₀ : Nat, ∀ n ≥ m₀, DistinguishesPRFWithInvAdvantage F D (fun _ => 2) n)
    (hEasy : IsEasy (weakPacDistinguisher L invGamma n₀))
    (hg : ∀ n ≥ n₀, 4 ≤ invGamma n)
    (hgap : ∀ n ≥ n₀, 32 * invGamma n * invGamma n ≤ 2 ^ n)
    (hq : ∀ n ≥ n₀, invGamma n * L.maxQueries n ≤ 2 ^ n) :
    ¬ WeakPACLearnsUniform L (bitSizeClass S) invGamma (fun _ => 3) := by
  intro hlearn
  obtain ⟨hUse, hLarge⟩ := weak_pac_learning_yields_natural_property L S invGamma n₀ hlearn hg hgap hq
  exact razborov_rudich_barrier F IsEasy hSec (weakPacDistinguisher L invGamma n₀)
    ⟨hEasy, hLarge, hUse⟩

/-! ## Section 5: Concrete End-to-End Instantiations from Module 1 Learners -/

/-- Explicit computable diagonal language separating deterministic `poly(n)`-time diagonalization
from `parityCircuitClass`, obtained directly from `parityMQLearner`! -/
def parityDiagLang : Word → Bool :=
  fkDiagLang parityMQLearner

/-- **Concrete Instantiation Corollary 1 (`parity_exact_learning_yields_lower_bound`):**
Combining `parityMQLearner_exact` (Module 1) with `fk09_det_exact_learning_implies_lower_bound`
(Module 2) yields an explicit computable language `parityDiagLang` unconditionally outside
`parityCircuitClass` on EVERY slice `n ≥ 1`! -/
theorem parity_exact_learning_yields_lower_bound :
    (∀ n ≥ 1, ¬ InCircuitClassAt parityCircuitClass parityDiagLang n) ∧
      ¬ InCircuitClass parityCircuitClass parityDiagLang := by
  refine fk09_det_exact_learning_implies_lower_bound parityMQLearner parityCircuitClass 1
    parityMQLearner_exact fun n _ => ?_
  change n < 2 ^ n
  exact Nat.lt_two_pow_self

/-- Explicit computable diagonal language obtained directly from `monoConjEQLearner`! -/
def monoConjDiagLang : Word → Bool :=
  fkDiagLang monoConjEQLearner

private theorem succ_lt_two_pow_of_ge_two : ∀ n : Nat, 2 ≤ n → n + 1 < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | n + 1, h => by
      by_cases hn : 2 ≤ n
      · have ih := succ_lt_two_pow_of_ge_two n hn
        rw [Nat.pow_succ]
        omega
      · have heq : n = 1 := by omega
        subst heq
        decide

/-- **Concrete Instantiation Corollary 2 (`monoConj_exact_learning_yields_lower_bound`):**
Combining `monoConjEQLearner_exact` (Module 1) with `fk09_det_exact_learning_implies_lower_bound`
(Module 2) yields an explicit computable language `monoConjDiagLang` unconditionally outside
`monoConjCircuitClass` on EVERY slice `n ≥ 2`! -/
theorem monoConj_exact_learning_yields_lower_bound :
    (∀ n ≥ 2, ¬ InCircuitClassAt monoConjCircuitClass monoConjDiagLang n) ∧
      ¬ InCircuitClass monoConjCircuitClass monoConjDiagLang := by
  refine fk09_det_exact_learning_implies_lower_bound monoConjEQLearner monoConjCircuitClass 2
    monoConjEQLearner_exact fun n hn => ?_
  change n + 1 < 2 ^ n
  exact succ_lt_two_pow_of_ge_two n hn

/-- Concrete circuit class of signed dictator (`1`-junta) functions computed by well-formed
circuits of bit-size `≤ 100 * (n + 1)^2`. -/
def dictatorCircuit (n i : Nat) (neg : Bool) : OracleCircuit.Circuit :=
  if neg then
    ⟨n, [.input i, .neg 0], 1⟩
  else
    ⟨n, [.input i], 0⟩

/-- `dictatorCircuit n i neg` is well-formed whenever `i < n`. -/
theorem dictatorCircuit_wellFormed {n i : Nat} (hi : i < n) (neg : Bool) :
    (dictatorCircuit n i neg).WellFormed := by
  cases neg with
  | false =>
      refine ⟨by simp [dictatorCircuit], fun ⟨idx, hidx⟩ => ?_⟩
      simp [dictatorCircuit] at hidx ⊢
      have h0 : idx = 0 := by omega
      subst h0
      simp [Gate.valid, hi]
  | true =>
      refine ⟨by simp [dictatorCircuit], fun ⟨idx, hidx⟩ => ?_⟩
      simp [dictatorCircuit] at hidx ⊢
      have hcases : idx = 0 ∨ idx = 1 := by omega
      rcases hcases with rfl | rfl <;> simp [Gate.valid, hi]

/-- `dictatorCircuit n i neg` computes `dictatorFn i neg` on `{0,1}^n`. -/
theorem dictatorCircuit_computesSlice {n i : Nat} (hi : i < n) (neg : Bool) :
    ComputesSlice (dictatorCircuit n i neg) (dictatorFn i neg) n := by
  refine ⟨dictatorCircuit_wellFormed hi neg, by cases neg <;> rfl, fun z _ => ?_⟩
  cases neg with
  | false =>
      simp [evalPure, evaluate, dictatorCircuit, dictatorFn, evalGates, Gate.eval, lookup]
  | true =>
      simp [evalPure, evaluate, dictatorCircuit, dictatorFn, evalGates, Gate.eval, lookup]

/-- Circuit class of all signed dictator (`1`-junta) circuits. -/
def dictatorCircuitClass : CircuitClass where
  sizeBound := fun n => 10 * (n + 1) + 30
  mem := fun n C => ∃ i < n, ∃ neg : Bool, C = dictatorCircuit n i neg
  wellFormed := by
    rintro n C ⟨i, hi, neg, rfl⟩
    exact ⟨dictatorCircuit_wellFormed hi neg, by cases neg <;> rfl⟩
  size_le := by
    rintro n C ⟨i, hi, neg, rfl⟩
    cases neg with
    | false =>
        simp [dictatorCircuit, OracleCircuit.encode, encodeGates, encodeGate, unary_length]
        omega
    | true =>
        simp [dictatorCircuit, OracleCircuit.encode, encodeGates, encodeGate, unary_length]
        omega

/-- Concrete Halving exact learner for `dictatorCircuitClass` using `n + 2` equivalence queries. -/
def dictatorHalvingLearner : DetMQEQLearner (List (Nat × Bool)) :=
  halvingExactLearner (fun p x => dictatorFn p.1 p.2 x) allDictators (fun n => n + 2)

/-- Explicit diagonal language against `dictatorCircuitClass` via Halving! -/
def dictatorDiagLang : Word → Bool :=
  fkDiagLang dictatorHalvingLearner

private theorem n_plus_two_lt_two_pow : ∀ n : Nat, 3 ≤ n → n + 2 < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | n + 1, h => by
      by_cases hn : 3 ≤ n
      · have ih := n_plus_two_lt_two_pow n hn
        rw [Nat.pow_succ]
        omega
      · have heq : n = 2 := by omega
        subst heq
        decide

private theorem two_mul_lt_two_pow_plus_two (n : Nat) : 2 * n < 2 ^ (n + 2) := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  rw [Nat.pow_succ, Nat.pow_succ]
  omega

/-- **Concrete Instantiation Corollary 3 (`dictator_halving_yields_lower_bound`):**
Combining `junta_halving_exact_bound` (Module 1) with `fk09_det_exact_learning_implies_lower_bound`
(Module 2) yields an explicit computable language `dictatorDiagLang` unconditionally outside
`dictatorCircuitClass` on EVERY slice `n ≥ 3`! -/
theorem dictator_halving_yields_lower_bound :
    (∀ n ≥ 3, ¬ InCircuitClassAt dictatorCircuitClass dictatorDiagLang n) ∧
      ¬ InCircuitClass dictatorCircuitClass dictatorDiagLang := by
  have hlearn : ExactLearnsDet dictatorHalvingLearner dictatorCircuitClass := by
    intro n f ⟨C, ⟨i, hi, neg, hC⟩, _, _, hcomp⟩ mqAns eqAns hcons x hx
    subst hC
    have hmem : (i, neg) ∈ allDictators n := by
      unfold allDictators
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      cases neg <;> simp
    have hcf : ∀ y : Word, y.length = n → dictatorFn i neg y = f y := by
      intro y hy
      exact ((dictatorCircuit_computesSlice hi neg).2.2 y hy).symm.trans (hcomp y hy)
    have hcard : (allDictators n).length < 2 ^ (n + 2) := by
      rw [allDictators_length]
      exact two_mul_lt_two_pow_plus_two n
    exact junta_halving_exact_bound (fun p y => dictatorFn p.1 p.2 y) allDictators (fun m => m + 2)
      n f ⟨(i, neg), hmem, hcf⟩ hcard mqAns eqAns hcons x hx
  refine fk09_det_exact_learning_implies_lower_bound dictatorHalvingLearner dictatorCircuitClass 3
    hlearn fun n hn => ?_
  change n + 2 < 2 ^ n
  exact n_plus_two_lt_two_pow n hn

/-- Lift `parityMQLearner` (which issues only `MQ`s) directly into a `0`-random-bit
`PACMQLearner Word` with `maxQueries n = n`. -/
def parityPACMQLearner : PACMQLearner Word where
  State := List Bool
  evalHyp := parityFn
  defaultHyp := fun n => List.replicate n false
  randBits := fun _ => 0
  maxQueries := fun n => n
  init := fun _ _ => []
  action := fun n acc =>
    if acc.length < n then .mq (basisWord n acc.length) else .halt acc
  transition := fun _ acc b => acc ++ [b]

private theorem parityPACMQ_trace_eq (n : Nat) (mask : Word) (hmask : mask.length = n)
    (f : Word → Bool) (hf : ∀ x : Word, x.length = n → f x = parityFn mask x) :
    ∀ (rem : Nat) (acc : List Bool) (log : List (Word × Bool)),
      acc.length + rem = n →
      (∀ i < acc.length, lookup acc i = lookup mask i) →
      (runPACMQTrace parityPACMQLearner n f rem acc log).1 = mask := by
  intro rem
  induction rem with
  | zero =>
      intro acc log hsum hpref
      have hlen : acc.length = n := by omega
      simp only [runPACMQTrace, parityPACMQLearner, hlen, lt_irrefl, ↓reduceIte]
      refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
      have hl := hpref i hi1
      unfold lookup at hl
      simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using hl
  | succ rem ih =>
      intro acc log hsum hpref
      have hlt : acc.length < n := by omega
      simp only [runPACMQTrace, parityPACMQLearner, hlt, ↓reduceIte]
      have hfi : f (basisWord n acc.length) = lookup mask acc.length := by
        rw [hf (basisWord n acc.length) (basisWord_length n acc.length), ← hmask]
        exact parityFn_basisWord mask (by omega)
      rw [hfi]
      refine ih (acc ++ [lookup mask acc.length]) _ (by simp; omega) fun i hi => ?_
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hia : i < acc.length
      · unfold lookup
        rw [List.getElem?_append_left hia]
        exact hpref i hia
      · have hieq : i = acc.length := by omega
        subst hieq
        unfold lookup
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp

/-- **Concrete Instantiation Corollary 4 (`parity_pac_natural_property`):**
`parityPACMQLearner` `PAC + MQ`-learns `parityCircuitClass` with `0` random bits and `n` MQs,
yielding a concrete `LargeDensity (pacDistinguisher parityPACMQLearner) (fun _ => 2)` truth-table
property that rejects every `𝔽₂`-linear (`PARITY`) truth table for all `n ≥ 7`! -/
theorem parity_pac_natural_property :
    PACLearnsUniform parityPACMQLearner parityCircuitClass (fun _ => 8) (fun _ => 3) ∧
      LargeDensity (pacDistinguisher parityPACMQLearner) (fun _ => 2) ∧
      ∀ n ≥ 7, ∀ mask : Word, mask.length = n →
        pacDistinguisher parityPACMQLearner n (circuitTable n (parityCircuit mask)) = false := by
  have hlearn : PACLearnsUniform parityPACMQLearner parityCircuitClass (fun _ => 8) (fun _ => 3) := by
    intro n f hin
    rcases hin with ⟨C, ⟨mask, hmask, hC⟩, _, _, hcomp⟩
    subst hC
    have hf_eq : ∀ y : Word, y.length = n → f y = parityFn mask y := by
      intro y hy
      exact (hcomp y hy).symm.trans ((parityCircuit_computesSlice mask).2.2 y (by omega))
    have hrun : ∀ r : Word, runPACMQ parityPACMQLearner n r f = mask := fun r =>
      parityPACMQ_trace_eq n mask hmask f hf_eq n [] [] (by simp)
        (fun i hi => absurd hi (Nat.not_lt_zero i))
    have hgood_all : pacGoodSeeds parityPACMQLearner n 8 f = 1 := by
      unfold pacGoodSeeds
      have hws0 : wordsOfLen (parityPACMQLearner.randBits n) = [[]] := rfl
      rw [hws0, List.filter_cons, List.filter_nil]
      have happ : ApproxCorrect n 8
          (parityPACMQLearner.evalHyp (runPACMQ parityPACMQLearner n [] f)) f := by
        change ApproxCorrect n 8 (parityFn (runPACMQ parityPACMQLearner n [] f)) f
        rw [hrun []]
        exact approxCorrect_of_eq fun y hy => (hf_eq y hy).symm
      rw [decide_eq_true happ]
      rfl
    rw [hgood_all]
    have hr0 : parityPACMQLearner.randBits n = 0 := rfl
    rw [hr0]
    omega
  have hLarge : LargeDensity (pacDistinguisher parityPACMQLearner) (fun _ => 2) := by
    refine pacDistinguisher_large parityPACMQLearner fun n hn => ?_
    change 2 * n ≤ 2 ^ n
    have h2 : 2 * n ≤ 2 ^ n := by
      induction n with
      | zero => omega
      | succ k ih =>
          by_cases hk : 7 ≤ k
          · have hih := ih hk
            rw [Nat.pow_succ]
            omega
          · have hkeq : k = 6 := by omega
            subst hkeq
            norm_num
    exact h2
  refine ⟨hlearn, hLarge, fun n hn mask hmask => ?_⟩
  have hnotlt : ¬ (n < 7) := by omega
  unfold pacDistinguisher
  simp only [hnotlt, ↓reduceIte]
  have hin : InCircuitClassAt parityCircuitClass
      (evalTable n (circuitTable n (parityCircuit mask))) n := by
    refine ⟨parityCircuit mask, ⟨mask, hmask, rfl⟩,
      parityCircuit_wellFormed mask, hmask, fun z hz => ?_⟩
    exact (evalTable_circuitTable_eq n (parityCircuit mask) z hz).symm
  have hgood : (3 - 1) * 2 ^ (parityPACMQLearner.randBits n) ≤
      3 * pacGoodSeeds parityPACMQLearner n 8
        (evalTable n (circuitTable n (parityCircuit mask))) :=
    hlearn n (evalTable n (circuitTable n (parityCircuit mask))) hin
  unfold pacDefeatsTable
  exact decide_eq_false (by omega)

end PNP.FK09PACLearningAndNaturalProofsCore
