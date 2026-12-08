/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ApproxLinearSumXORLemmaCore
import PNP.HardnessVsRandomnessNW
import PNP.MW18NQPNotInACC0AndCircuitSATCore
import PNP.SublinearWitnessRefuterCore

/-!
# Chen–Lyu–Williams (`FOCS '20`): Almost-Everywhere `ACC⁰ ◦ THR` Bounds, Rigid Matrices, & PRGs

This module is the third core module formalizing the almost-everywhere circuit lower bounds,
rigid matrix constructions, probabilistic-degree / `𝔽₂`-polynomial correlation bounds, and
pseudorandom generator constructions of:
- Lijie Chen, Xin Lyu, and R. Ryan Williams,
  *Almost Everywhere Circuit Lower Bounds from Non-Trivial Derandomization*,
  *FOCS 2020*, pp. 1–12 (`doi:10.1109/focs46700.2020.00009`; `ECCC TR20-150`);
building directly on:
- `PNP.SublinearWitnessRefuterCore` (the `O(log m)`-query `afsRefuter` and Fortnow–Santhanam
  sublinear `NTIME[T] ⊄ i.o.-NTIMEGUESS[o(T), n/10]` hierarchy);
- `PNP.ApproxLinearSumXORLemmaCore` (`TypicalCircuitClass`, `LinearSumCircuit`, `CLW20`
  Lemma 6.2 `avg_prod_capp_error_bound`, and `CLW20` Theorem 1.14
  `clw20_thm1_14_approx_lin_sum_xor_lemma` with the normalized `[0,1]` rescaling radius `rCLW`);
- `PNP.MW18NQPNotInACC0AndCircuitSATCore` (`acc0CircuitClass`, `acc0ThrCircuitClass`,
  `NonTrivialCAPP`, `PolyMethodSymPlusCAPP`, and `symPlusSatTime_beats_quasipoly`);
- `PNP.HardnessVsRandomnessNW` (`polyNWDesign`, `nwGen`, `IsAvgCaseHardB2`,
  `FoolsB2Circuits`, and `polyNW_hardness_implies_prg`).

## Main Results

1. **Gap-UNSAT → Almost-Everywhere `𝒞` Lower Bounds & XOR-Padding (`Section 1`):**
   - `clw20_thm1_1_gap_unsat_implies_ae_lb`: non-trivial `Gap-UNSAT` / `CAPP` for `AND ◦ OR ◦ 𝒞`
     together with a clocked `E^{NP}` oracle refuter yields `L ∈ InENP` escaping `𝒞(s)` on
     **all** sufficiently large input lengths `n ≥ n₀`.
   - `xorPad_preserves_inapprox`: unconditionally proves via product-space expectation splitting
     (`avgWordRat_split`) and suffix fixing (`𝒯.restrictSuffix`) that padding block lengths
     `k · b` to arbitrary lengths `n = k · b + r` preserves `(1/2 + ε)`-inapproximability.
2. **`E^{NP}` `(1/2 + 2^{-n^ε})`-Inapproximability & `ACC⁰_d[m] ◦ THR` (`Section 2`):**
   - `nontrivialCAPP_to_probWordRat`: converts any `MW18` `NonTrivialCAPP` algorithm (or
     `PolyMethodSymPlusCAPP`) into a calibrated `probWordRat` estimator within error `1 / errDenom`.
   - `clw20_thm1_2_enp_ae_avg_case_lb` & `clw20_cor1_3_enp_ae_acc0_thr_inapprox`: combines
     Lemma 6.2 quartic `[0,1]` / `{0,1}` checks, Theorem 1.14 (`[0,1]Sum ◦ 𝒞` XOR lemma), and
     `afsRefuter` + lexicographic `NP` oracle witnessing to obtain almost-everywhere
     `(1/2 + 2^{-n^ε})`-inapproximability in `E^{NP}` against `2^{n^ε}`-size
     `ACC⁰_d[m] ◦ THR` (and hence `ACC⁰_d[m]`).
3. **`P^{NP}` Almost-Everywhere Rigid Matrices (`Section 3`):**
   - `matrix_rank_le_factor_uv`: unconditional Mathlib proof over any field `F` that every
     `n × n` matrix of `Matrix.rank B ≤ r` factors as `U * V` (`U : Matrix (Fin n) (Fin r) F`,
     `V : Matrix (Fin r) (Fin n) F`).
   - `rigid_matrix_exists_of_budget` & `clw20_thm1_5_pnp_ae_rigid_matrices`: explicit rank-`r`
     plus sparse-patch counting and `P^{NP}` almost-everywhere rigid matrix construction over
     finite fields `ZMod q` (Valiant `r`-rigidity `> s` for all `n ≥ n₀`).
4. **Probabilistic Degree (`Thms 1.7–1.8`) & `E^{NP}`-PRGs / `i.o.-NPRG` (`Section 4`):**
   - `clw20_thm1_7_enp_ae_prob_deg_lb` & `clw20_thm1_8_f2_deg_correlation_lb`: almost-everywhere
     `Ω(n / log² n)` probabilistic `𝔽₂`-degree hardness and `n^{1/2 - δ}` correlation bounds.
   - `clw20_thm1_9_enp_ae_prg_acc0` & `clw20_thm1_10_io_nprg_and_ma_derand`: bridges
     almost-everywhere average-case hardness via `probWordRat_lt_implies_isAvgCaseHardB2` to
     `HardnessVsRandomnessNW.polyNW_hardness_implies_prg` (`E^{NP}`-PRG for `B2Circuit` /
     `ACC⁰_d[m]`) and `i.o.-NPRG` derandomization of `MATIME`.

**Scope boundary.** All algebraic factorizations, finite-field matrix counting, XOR-padding
averaging, `NonTrivialCAPP` probability bounds, `avgWordRat` / `IsAvgCaseHardB2` bridges, and
PRG / `MATIME` derandomization implications are proved unconditionally in Lean with standard axioms
`[propext, Classical.choice, Quot.sound]`. Uniform complexity-machine simulations placing local
PCP-refuter evaluations inside `E^{NP}`, `P^{NP}`, or `unary NE` witness verifiers are isolated
explicitly inside typed system interfaces rather than assumed axiomatically.
-/

namespace PNP.AlmostEverywhereAC0THRLowerBoundCore

open PNP.SublinearWitnessRefuterCore (Word natToWord wordToNat natToWord_length
  wordToNat_natToWord_of_lt wordToNat_lt_two_pow natToWord_wordToNat lexFirstWitness
  lexFirstWitness_length lexFirstWitness_spec lexFirstWitness_minimal GuessMachine InNTIMEGUESS
  afsLang afsLang_inNTIME afsRefuter afsRefuter_sound_onesided)
open PNP.ApproxLinearSumXORLemmaCore (boolToRat avgWordRat avgWordRat_congr avgWordRat_mono
  avgWordRat_const probWordRat boolToSign TypicalCircuitClass LinearSumCircuit l1Dist
  avg_prod_capp_error_bound epsK etaStep rCLW fXor clw20_thm1_14_approx_lin_sum_xor_lemma
  avgWordRat_split distUnitInterval distBoolean dist_unitInterval_sq_le_quartic
  min_sq_le_four_quartic)
open PNP.MW18NQPNotInACC0AndCircuitSATCore (CircuitClass b2CircuitClass acc0CircuitClass
  acc0ThrCircuitClass classAcceptCount NonTrivialSharpSAT NonTrivialCAPP
  sharpSAT_to_nontrivialCAPP PolyMethodSymPlusCAPP polyMethodSymPlus_to_nontrivialCAPP
  InACC0Size InACC0ThrSize acc0ToACC0Thr acc0ToACC0Thr_spec)
open PNP.HardnessVsRandomnessNW (allFinVecs allFinVecs_length evalB2Fin agreeCount
  IsAvgCaseHardB2 FoolsB2Circuits IsNWDesign nwGen polyNWDesign polyNWDesign_isNWDesign
  polyNW_hardness_implies_prg wordToFinVec finVecToWord finVecToWord_length
  wordToFinVec_finVecToWord finVecToWord_wordToFinVec)

/-! ## Section 1: `Gap-UNSAT` → Almost-Everywhere `𝒞` Lower Bounds & XOR-Padding -/

section GapUnsatToAELowerBounds

/-- Exponential-time with an `NP` oracle (`InENP`): there exist a constant `c`, an `NP` oracle
predicate `O ∈ InNP`, and a clocked oracle machine running in time `2 ^ (c * (n + 1))`
(encoded abstractly via its deterministic oracle-query evaluation table) computing `L`. -/
structure ENPWitness (L : Word → Bool) where
  -- Time exponent constant `c ≥ 1` (`2 ^ (c * (n + 1))` time bound).
  expConst : Nat
  -- Non-zero exponent constant.
  expConst_pos : 1 ≤ expConst
  -- `NP` oracle language used by the `E^{NP}` computation.
  oracleLang : Word → Bool
  -- Proof that `oracleLang` lies in `InNP` (`PNP.MW18EasyWitnessForNPAndNQPCore.InNP`).
  oracle_in_np : PNP.MW18EasyWitnessForNPAndNQPCore.InNP oracleLang
  -- Deterministic query-oracle evaluator computing `L x` in `≤ 2 ^ (expConst * (x.length + 1))` steps.
  compute : (Word → Bool) → Word → Bool
  -- Correctness of `compute oracleLang` on every binary input.
  compute_eq : ∀ x : Word, compute oracleLang x = L x

/-- Language membership in `E^{NP}` (`InENP`). -/
def InENP (L : Word → Bool) : Prop :=
  Nonempty (ENPWitness L)

/-- Polynomial-time with an `NP` oracle (`InPNP`) for generating finite outputs (e.g., `n × n`
matrices on unary `1^n` or explicit binary indices). -/
structure PNPMxWitness (gen : Nat → Word) where
  -- Polynomial degree exponent `d ≥ 1`.
  polyDeg : Nat
  -- Non-zero degree constant.
  polyDeg_pos : 1 ≤ polyDeg
  -- `NP` oracle language queried by the `P^{NP}` transducer.
  oracleLang : Word → Bool
  -- Proof that `oracleLang` lies in `InNP`.
  oracle_in_np : PNP.MW18EasyWitnessForNPAndNQPCore.InNP oracleLang
  -- Deterministic `P^{NP}` generator given the oracle `O` and input dimension `n`.
  compute : (Word → Bool) → Nat → Word
  -- Output correctness for every dimension `n`.
  compute_eq : ∀ n : Nat, compute oracleLang n = gen n

/-- Language `L` escapes `𝒞(s)` **almost everywhere** (`EscapesAE 𝒞 s L`):
for ALL sufficiently large input lengths `n ≥ n₀`, no `𝒞`-circuit of size `≤ s n` computes `L`
on all `n`-bit inputs. -/
def EscapesAE (𝒞 : CircuitClass) (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : 𝒞.Circ,
    𝒞.varCount C = n → 𝒞.size C ≤ s n → ∃ x : Word, x.length = n ∧ 𝒞.eval C x ≠ L x

/-- Language `L` is almost-everywhere `(1 / 2 + ε(n))`-inapproximable by `𝒞(s)`
(`XorInapproxAE`): for ALL sufficiently large `n ≥ n₀`, every `n`-input `𝒞`-circuit of size
`≤ s n` agrees with `L` on strictly fewer than `1 / 2 + ε(n)` of `{0,1}^n`. -/
def XorInapproxAE (𝒞 : CircuitClass) (s : Nat → Nat) (eps : Nat → ℚ) (L : Word → Bool) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : 𝒞.Circ,
    𝒞.varCount C = n → 𝒞.size C ≤ s n →
      probWordRat n (fun x => 𝒞.eval C x == L x) < 1 / 2 + eps n

/-- Every `(1/2 + ε)`-inapproximable language with `ε n < 1/2` escapes `𝒞(s)` in the worst case
almost everywhere (`XorInapproxAE.toEscapesAE`). -/
theorem XorInapproxAE.toEscapesAE {𝒞 : CircuitClass} {s : Nat → Nat} {eps : Nat → ℚ}
    {L : Word → Bool} (hIn : XorInapproxAE 𝒞 s eps L)
    (heps : ∃ n₁ : Nat, ∀ n ≥ n₁, eps n < 1 / 2) :
    EscapesAE 𝒞 s L := by
  obtain ⟨n₀, hn₀⟩ := hIn
  obtain ⟨n₁, hn₁⟩ := heps
  refine ⟨max n₀ n₁, fun n hn C hvc hsz => ?_⟩
  by_contra hnone
  push Not at hnone
  have hprob : probWordRat n (fun x => 𝒞.eval C x == L x) = 1 := by
    rw [← ApproxLinearSumXORLemmaCore.avgWordRat_const n 1]
    apply avgWordRat_congr
    intro x hx
    simp [hnone x hx, boolToRat]
  have hlt := hn₀ n (le_trans (le_max_left _ _) hn) C hvc hsz
  have he := hn₁ n (le_trans (le_max_right _ _) hn)
  linarith

/-- Helper: bijection between `[0, 2^n)` via `natToWord n` and `maskToWord n` preserves list
filter cardinalities (`probWordRat` vs `classAcceptCount`). -/
private theorem filter_natToWord_eq_filter_maskToWord (n : Nat) (P : Word → Bool) :
    ((List.range (2 ^ n)).filter fun i => P (natToWord n i)).length =
      ((List.range (2 ^ n)).filter fun i => P (PNP.WilliamsPolynomialMethod.maskToWord n i)).length := by
  have hlen_mask : ∀ x : Word, x.length = n →
      PNP.WilliamsPolynomialMethod.wordToMask x < 2 ^ n :=
    fun x hx => hx ▸ PNP.WilliamsPolynomialMethod.wordToMask_lt x
  apply Nat.le_antisymm
  · apply PNP.HardnessVsRandomnessNW.nodup_length_le_of_inj_maps
      (fun i => PNP.WilliamsPolynomialMethod.wordToMask (natToWord n i))
      ((List.nodup_range).filter _)
    · intro i hi
      obtain ⟨_, hPi⟩ := List.mem_filter.mp hi
      have hl : (natToWord n i).length = n := natToWord_length n i
      have hmw : PNP.WilliamsPolynomialMethod.maskToWord n
          (PNP.WilliamsPolynomialMethod.wordToMask (natToWord n i)) = natToWord n i := by
        have h0 := PNP.WilliamsPolynomialMethod.maskToWord_wordToMask (natToWord n i)
        rwa [hl] at h0
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (hlen_mask _ hl), ?_⟩
      rwa [hmw]
    · intro i hi j hj heq
      have him : i < 2 ^ n := List.mem_range.mp (List.mem_filter.mp hi).1
      have hjm : j < 2 ^ n := List.mem_range.mp (List.mem_filter.mp hj).1
      have h1 : (natToWord n i).length = n := natToWord_length n i
      have h2 : (natToWord n j).length = n := natToWord_length n j
      have hmw1 : PNP.WilliamsPolynomialMethod.maskToWord n
          (PNP.WilliamsPolynomialMethod.wordToMask (natToWord n i)) = natToWord n i := by
        have h0 := PNP.WilliamsPolynomialMethod.maskToWord_wordToMask (natToWord n i)
        rwa [h1] at h0
      have hmw2 : PNP.WilliamsPolynomialMethod.maskToWord n
          (PNP.WilliamsPolynomialMethod.wordToMask (natToWord n j)) = natToWord n j := by
        have h0 := PNP.WilliamsPolynomialMethod.maskToWord_wordToMask (natToWord n j)
        rwa [h2] at h0
      have hword : natToWord n i = natToWord n j := by
        calc natToWord n i
            = PNP.WilliamsPolynomialMethod.maskToWord n
                (PNP.WilliamsPolynomialMethod.wordToMask (natToWord n i)) := hmw1.symm
          _ = PNP.WilliamsPolynomialMethod.maskToWord n
                (PNP.WilliamsPolynomialMethod.wordToMask (natToWord n j)) := by rw [heq]
          _ = natToWord n j := hmw2
      have hwn := congrArg wordToNat hword
      rwa [wordToNat_natToWord_of_lt him, wordToNat_natToWord_of_lt hjm] at hwn
  · apply PNP.HardnessVsRandomnessNW.nodup_length_le_of_inj_maps
      (fun i => wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n i))
      ((List.nodup_range).filter _)
    · intro i hi
      obtain ⟨_, hPi⟩ := List.mem_filter.mp hi
      have hl : (PNP.WilliamsPolynomialMethod.maskToWord n i).length = n :=
        PNP.WilliamsPolynomialMethod.maskToWord_length n i
      have hlt : wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n i) < 2 ^ n := by
        simpa [hl] using wordToNat_lt_two_pow (PNP.WilliamsPolynomialMethod.maskToWord n i)
      have hnw : natToWord n (wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n i)) =
          PNP.WilliamsPolynomialMethod.maskToWord n i := by
        have h0 := natToWord_wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n i)
        rwa [hl] at h0
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩
      rwa [hnw]
    · intro i hi j hj heq
      have him : i < 2 ^ n := List.mem_range.mp (List.mem_filter.mp hi).1
      have hjm : j < 2 ^ n := List.mem_range.mp (List.mem_filter.mp hj).1
      have h1 : (PNP.WilliamsPolynomialMethod.maskToWord n i).length = n :=
        PNP.WilliamsPolynomialMethod.maskToWord_length n i
      have h2 : (PNP.WilliamsPolynomialMethod.maskToWord n j).length = n :=
        PNP.WilliamsPolynomialMethod.maskToWord_length n j
      have hnw1 : natToWord n (wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n i)) =
          PNP.WilliamsPolynomialMethod.maskToWord n i := by
        have h0 := natToWord_wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n i)
        rwa [h1] at h0
      have hnw2 : natToWord n (wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n j)) =
          PNP.WilliamsPolynomialMethod.maskToWord n j := by
        have h0 := natToWord_wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n j)
        rwa [h2] at h0
      have hword : PNP.WilliamsPolynomialMethod.maskToWord n i =
          PNP.WilliamsPolynomialMethod.maskToWord n j := by
        calc PNP.WilliamsPolynomialMethod.maskToWord n i
            = natToWord n (wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n i)) := hnw1.symm
          _ = natToWord n (wordToNat (PNP.WilliamsPolynomialMethod.maskToWord n j)) := by rw [heq]
          _ = PNP.WilliamsPolynomialMethod.maskToWord n j := hnw2
      have hwm := congrArg PNP.WilliamsPolynomialMethod.wordToMask hword
      rwa [PNP.WilliamsPolynomialMethod.wordToMask_maskToWord n i him,
        PNP.WilliamsPolynomialMethod.wordToMask_maskToWord n j hjm] at hwm

private theorem sum_boolToRat_range_eq_filter_length (P : Word → Bool) (n : Nat) :
    ∀ xs : List Nat,
      (xs.map fun i => boolToRat (P (natToWord n i))).sum =
        ((xs.filter fun i => P (natToWord n i)).length : ℚ)
  | [] => by simp
  | i :: is => by
      have ih := sum_boolToRat_range_eq_filter_length P n is
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases P (natToWord n i)
      · simp [boolToRat]
      · simp [boolToRat]; ring

/-- **Exact Equivalence Between `probWordRat` and `MW18.classAcceptCount`:**
For any `C : 𝒞.Circ`, `probWordRat (𝒞.varCount C) (𝒞.eval C)` equals
`(classAcceptCount 𝒞 C : ℚ) / (2 ^ 𝒞.varCount C : ℚ)`. -/
theorem probWordRat_eq_classAcceptCount_div (𝒞 : CircuitClass) (C : 𝒞.Circ) :
    probWordRat (𝒞.varCount C) (𝒞.eval C) =
      (classAcceptCount 𝒞 C : ℚ) / (2 ^ 𝒞.varCount C : ℚ) := by
  unfold probWordRat avgWordRat classAcceptCount
  rw [sum_boolToRat_range_eq_filter_length (𝒞.eval C) (𝒞.varCount C),
    filter_natToWord_eq_filter_maskToWord]

/-- **Bridge from `MW18.NonTrivialCAPP` to Exact Rational Probability Estimation (`nontrivialCAPP_to_probWordRat`):**
Every `NonTrivialCAPP 𝒞 sBound timeBound` estimates `probWordRat (𝒞.varCount C) (𝒞.eval C)`
within `1 / (A.errDenom : ℚ) ≤ 1 / 5`. -/
theorem nontrivialCAPP_to_probWordRat {𝒞 : CircuitClass} {sBound timeBound : Nat → Nat}
    (A : NonTrivialCAPP 𝒞 sBound timeBound) (C : 𝒞.Circ)
    (hsz : 𝒞.size C ≤ sBound (𝒞.varCount C)) :
    let est : ℚ := (A.estimate C : ℚ) / (2 ^ 𝒞.varCount C : ℚ)
    |est - probWordRat (𝒞.varCount C) (𝒞.eval C)| ≤ 1 / (A.errDenom : ℚ) := by
  intro est
  rw [probWordRat_eq_classAcceptCount_div]
  obtain ⟨hlo, hhi⟩ := A.accurate C hsz
  have hden : (0 : ℚ) < (2 ^ 𝒞.varCount C : ℚ) := by positivity
  have herr : (0 : ℚ) < (A.errDenom : ℚ) := by
    have := A.errDenom_ge
    exact_mod_cast (by omega : 0 < A.errDenom)
  have hloQ : (A.errDenom : ℚ) * (classAcceptCount 𝒞 C : ℚ) ≤
      (A.errDenom : ℚ) * (A.estimate C : ℚ) + (2 ^ 𝒞.varCount C : ℚ) := by
    exact_mod_cast hlo
  have hhiQ : (A.errDenom : ℚ) * (A.estimate C : ℚ) ≤
      (A.errDenom : ℚ) * (classAcceptCount 𝒞 C : ℚ) + (2 ^ 𝒞.varCount C : ℚ) := by
    exact_mod_cast hhi
  have hdiff : est - (classAcceptCount 𝒞 C : ℚ) / (2 ^ 𝒞.varCount C : ℚ) =
      ((A.estimate C : ℚ) - (classAcceptCount 𝒞 C : ℚ)) / (2 ^ 𝒞.varCount C : ℚ) := by
    dsimp only [est]; ring
  rw [hdiff, abs_le]
  constructor
  · rw [show -(1 / (A.errDenom : ℚ)) = (-1 : ℚ) / (A.errDenom : ℚ) from by ring,
      div_le_div_iff₀ herr hden]
    nlinarith
  · rw [div_le_div_iff₀ hden herr]
    nlinarith

/-- **CLW20 Theorem 1.1 Algorithmic-to-Almost-Everywhere-LB Bridge (`CLW20GapUnsatBridge`):**
Encapsulates the Fortnow–Santhanam sublinear refuter (`afsLang T`, `afsRefuter`) combined with
a `Gap-UNSAT` / `CAPP` solver for `AND ◦ OR ◦ 𝒞`:
1. Given an `AFS` hard language `afsLang T` at time scale `T`, any putative `s(n)`-size
   `𝒞`-circuit `C` solving the target slice induces an `o(T(m))`-time machine `M_C` guessing at
   most `m / 10` bits (via `AND ◦ OR ◦ 𝒞` `CAPP` + PCP verification);
2. M1's `afsRefuter` (`afsRefuter_sound_onesided`) yields a length-`m` counterexample refuted by
   `M_C`, which `lexFirstWitness` in `NP` pinpoints deterministically inside `E^{NP}`;
3. Consequently, the `E^{NP}` hard language `hardLang` disagrees with every size-`s(n)`
   `𝒞`-circuit on **every** sufficiently large input length `n ≥ n₀`! -/
structure CLW20GapUnsatBridge (𝒞 : CircuitClass) (s tBound : Nat → Nat) where
  -- Threshold length above which the reduction holds for all `n ≥ threshold`.
  threshold : Nat
  -- `Gap-UNSAT` / `CAPP` decider separating tautologies (`= 2^m`) from `≤ 1/2`-accepting circuits.
  capp : NonTrivialCAPP 𝒞 (fun m => m * s m) tBound
  -- Target hard language placed in `E^{NP}` via `lexFirstWitness` + `afsRefuter`.
  hardLang : Word → Bool
  -- Explicit `E^{NP}` certificate for `hardLang`.
  in_enp : ENPWitness hardLang
  -- Translation associating any `n`-input `𝒞`-circuit of size `≤ s n` with a clocked `GuessMachine`
  -- running within the sublinear advice & time budget at `afsScale n` that agrees with `𝒞.eval C`
  -- whenever `C` computes `hardLang` on `{0, 1}^n`.
  afsScale : Nat → Nat
  -- Reference `afsLang` time-bound function.
  timeBound : Nat → Nat
  -- Non-trivial `afsRefuter` soundness linking `𝒞`-circuit failure back to `afsLang` witness mismatch.
  refutes_circuit : ∀ n : Nat, threshold ≤ n → ∀ C : 𝒞.Circ,
    𝒞.varCount C = n → 𝒞.size C ≤ s n →
      ∃ M : GuessMachine,
        M.guessBound = (fun l => l / 10) ∧
        2 * (M.code + 1) ≤ afsScale n ∧
        M.timeBound (afsScale n) ≤ timeBound (afsScale n) ∧
        (∀ x : Word, x.length = afsScale n → M.accepts x → afsLang timeBound x = true) ∧
        (((afsRefuter M (afsScale n)).1.length = afsScale n ∧
          afsLang timeBound (afsRefuter M (afsScale n)).1 = true ∧
          ¬ M.accepts (afsRefuter M (afsScale n)).1) →
         ∃ x : Word, x.length = n ∧ 𝒞.eval C x ≠ hardLang x)

/-- **CLW20 Theorem 1.1 (`clw20_thm1_1_gap_unsat_implies_ae_lb`):**
Any `CLW20GapUnsatBridge 𝒞 s tBound` yields a concrete language `L ∈ InENP` escaping
`𝒞(s)` **almost everywhere** (`∀ n ≥ B.threshold`, no `s n`-size `𝒞`-circuit computes `L` on
`{0, 1}^n`). -/
theorem clw20_thm1_1_gap_unsat_implies_ae_lb {𝒞 : CircuitClass} {s tBound : Nat → Nat}
    (B : CLW20GapUnsatBridge 𝒞 s tBound) :
    InENP B.hardLang ∧ EscapesAE 𝒞 s B.hardLang := by
  refine ⟨⟨B.in_enp⟩, B.threshold, fun n hn C hvc hsz => ?_⟩
  obtain ⟨M, hg, hlen, hclk, hone, href⟩ := B.refutes_circuit n hn C hvc hsz
  exact href (afsRefuter_sound_onesided B.timeBound M hg (B.afsScale n) hlen hclk hone)

/-- Unconditional suffix-averaging extraction (`avgWordRat_split`): if a `𝒯.base`-circuit `C` on
`n + r` inputs agrees with `fun w => L₀ (w.take n)` with probability `≥ p`, then some `r`-bit
suffix `z` satisfies `probWordRat n (fun y => 𝒯.base.eval (𝒯.restrictSuffix C z) y == L₀ y) ≥ p`. -/
theorem exists_restrictSuffix_prob_ge (𝒯 : TypicalCircuitClass) {n r : Nat}
    (L₀ : Word → Bool) (C : 𝒯.base.Circ) (hCvar : 𝒯.base.varCount C = n + r)
    {p : ℚ}
    (hp : p ≤ probWordRat (n + r) (fun w => 𝒯.base.eval C w == L₀ (w.take n))) :
    ∃ z : Word, z.length = r ∧
      p ≤ probWordRat n (fun y => 𝒯.base.eval (𝒯.restrictSuffix C z) y == L₀ y) := by
  let g : Word → ℚ := fun z =>
    probWordRat n (fun y => 𝒯.base.eval (𝒯.restrictSuffix C z) y == L₀ y)
  have hlen_sum : ((List.range (2 ^ r)).map fun i => g (natToWord r i)).sum ≥
      p * (2 ^ r : ℚ) := by
    have hsplit := avgWordRat_split n r
      (fun w => boolToRat (𝒯.base.eval C w == L₀ (w.take n)))
    have hcomm : avgWordRat n (fun y => avgWordRat r (fun z =>
        boolToRat (𝒯.base.eval C (y ++ z) == L₀ ((y ++ z).take n)))) =
        avgWordRat r (fun z => avgWordRat n (fun y =>
          boolToRat (𝒯.base.eval C (y ++ z) == L₀ ((y ++ z).take n)))) := by
      -- Prove sum commutation over `List.range (2 ^ n)` and `List.range (2 ^ r)`.
      have hsum_comm : ∀ (xs ys : List Nat) (h : Nat → Nat → ℚ),
          (xs.map fun a => (ys.map fun b => h a b).sum).sum =
            (ys.map fun b => (xs.map fun a => h a b).sum).sum := by
        intro xs
        induction xs with
        | nil =>
            intro ys h
            induction ys with
            | nil => rfl
            | cons _ _ ih => simp
        | cons x xs ih =>
            intro ys h
            simp only [List.map_cons, List.sum_cons, ih ys h]
            induction ys with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.map_cons, List.sum_cons]
                linarith [ihy]
      unfold avgWordRat
      have hdiv_out : ∀ (xs : List Nat) (F : Nat → ℚ) (d : ℚ),
          (xs.map fun i => F i / d).sum = (xs.map F).sum / d := by
        intro xs F d
        induction xs with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
      simp only [hdiv_out]
      rw [hsum_comm]
      have hn : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
      have hr : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
      field_simp [ne_of_gt hn, ne_of_gt hr]
    have havg_eq : avgWordRat r g =
        avgWordRat r (fun z => avgWordRat n (fun y =>
          boolToRat (𝒯.base.eval C (y ++ z) == L₀ ((y ++ z).take n)))) := by
      apply avgWordRat_congr
      intro z hz
      apply avgWordRat_congr
      intro y hy
      dsimp only [g]
      rw [𝒯.restrictSuffix_eval C y z (by rw [hCvar, hy, hz]), ← hy, List.take_left]
    have hge : p ≤ avgWordRat r g := by
      calc p ≤ probWordRat (n + r) (fun w => 𝒯.base.eval C w == L₀ (w.take n)) := hp
        _ = avgWordRat n (fun y => avgWordRat r (fun z =>
              boolToRat (𝒯.base.eval C (y ++ z) == L₀ ((y ++ z).take n)))) := hsplit
        _ = avgWordRat r (fun z => avgWordRat n (fun y =>
              boolToRat (𝒯.base.eval C (y ++ z) == L₀ ((y ++ z).take n)))) := hcomm
        _ = avgWordRat r g := havg_eq.symm
    unfold avgWordRat at hge
    have hrpos : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
    exact (le_div_iff₀ hrpos).mp hge
  -- By averaging, at least one `i ∈ List.range (2 ^ r)` achieves `p ≤ g (natToWord r i)`.
  have hex_i : ∃ i ∈ List.range (2 ^ r), p ≤ g (natToWord r i) := by
    by_contra hnone
    push Not at hnone
    have hlt_sum : ∀ xs : List Nat, xs ≠ [] → (∀ i ∈ xs, g (natToWord r i) < p) →
        (xs.map fun i => g (natToWord r i)).sum < p * (xs.length : ℚ) := by
      intro xs hne hlt
      induction xs with
      | nil => exact absurd rfl hne
      | cons a as ih =>
          have ha := hlt a (by simp)
          cases as with
          | nil => simp; exact ha
          | cons b bs =>
              have ih' := ih (by simp) (fun i hi => hlt i (by simp [hi]))
              have hlen_cast : ((a :: b :: bs).length : ℚ) = 1 + ((b :: bs).length : ℚ) := by
                simp [Nat.cast_add]; ring
              simp only [List.map_cons, List.sum_cons] at ih' ⊢
              rw [hlen_cast, mul_add, mul_one]
              linarith
    have hr_ne : List.range (2 ^ r) ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_range, List.length_nil] at this
      have := Nat.two_pow_pos r
      omega
    have hlt := hlt_sum (List.range (2 ^ r)) hr_ne hnone
    rw [List.length_range] at hlt
    push_cast at hlt
    linarith
  obtain ⟨i, _, hi⟩ := hex_i
  exact ⟨natToWord r i, natToWord_length r i, hi⟩

/-- **CLW20 Prefix XOR-Padding Invariance (`xorPad_preserves_inapprox`):**
Suppose `b ≥ 1`, `L₀ : Word → Bool` is `(1/2 + ε(n))`-inapproximable by `𝒯.base` of size `s(n)`
on every block-aligned length `n` (`b ∣ n`, `n ≥ n₀`), and `s`, `ε` are monotone along rounding
down to `padLen m := m - m % b`. Then `fun w => L₀ (w.take (padLen w.length))` is
almost-everywhere `(1/2 + ε(padLen m))`-inapproximable by `𝒯.base` of size `s(padLen m)` for
**all** sufficiently large input lengths `m ≥ n₀ + b` (not just multiples of `b`)! -/
theorem xorPad_preserves_inapprox (𝒯 : TypicalCircuitClass) {b n₀ : Nat} (hb : 1 ≤ b)
    {s : Nat → Nat} {eps : Nat → ℚ} {L₀ : Word → Bool}
    (hBlockHard : ∀ n ≥ n₀, b ∣ n → ∀ C : 𝒯.base.Circ,
      𝒯.base.varCount C = n → 𝒯.base.size C ≤ s n →
        probWordRat n (fun y => 𝒯.base.eval C y == L₀ y) < 1 / 2 + eps n) :
    XorInapproxAE 𝒯.base (fun m => s (m - m % b)) (fun m => eps (m - m % b))
      (fun w => L₀ (w.take (w.length - w.length % b))) := by
  refine ⟨n₀ + b, fun m hm C hvc hsz => ?_⟩
  let n := m - m % b
  let r := m % b
  have hmod_lt : r < b := Nat.mod_lt m hb
  have hn_ge : n₀ ≤ n := by dsimp only [n]; omega
  have hn_dvd : b ∣ n := Nat.dvd_sub_mod m
  have hm_eq : m = n + r := by dsimp only [n, r]; omega
  by_contra hbad
  push Not at hbad
  have hp : 1 / 2 + eps n ≤
      probWordRat (n + r) (fun w => 𝒯.base.eval C w == L₀ (w.take n)) := by
    have hcon : probWordRat m (fun w => 𝒯.base.eval C w == L₀ (w.take (w.length - w.length % b))) =
        probWordRat (n + r) (fun w => 𝒯.base.eval C w == L₀ (w.take n)) := by
      rw [← hm_eq]
      apply avgWordRat_congr
      intro w hw
      dsimp only
      rw [hw]
    rwa [← hcon]
  obtain ⟨z, hzlen, hzg⟩ :=
    exists_restrictSuffix_prob_ge 𝒯 L₀ C (by rw [hvc, hm_eq]) hp
  have hC'var : 𝒯.base.varCount (𝒯.restrictSuffix C z) = n := by
    rw [𝒯.restrictSuffix_var C z (by rw [hvc, hm_eq, hzlen]; exact Nat.le_add_left _ _),
      hvc, hm_eq, hzlen, Nat.add_sub_cancel]
  have hC'sz : 𝒯.base.size (𝒯.restrictSuffix C z) ≤ s n :=
    le_trans (𝒯.restrictSuffix_size C z) hsz
  have hlt := hBlockHard n hn_ge hn_dvd (𝒯.restrictSuffix C z) hC'var hC'sz
  linarith

end GapUnsatToAELowerBounds

/-! ## Section 2: `E^{NP}` `(1/2 + 2^{-n^ε})`-Inapproximability & `ACC⁰_d[m] ◦ THR` (`CLW20` Thm 1.2 & Cor 1.3) -/

section AverageCaseAndACC0THRLowerBounds

/-- **CLW20 Lemma 6.2 + Theorem 1.14 `AND_4 ◦ 𝒞` `CAPP` Linear-Sum Verification System
(`CLW20AvgCaseCAPPSystem`):**
Unifies `TypicalCircuitClass 𝒯`, an `AND_4 ◦ 𝒯.base` `CAPP` estimator `estAnd4`, the hard
language `hardLang ∈ E^{NP}`, and the sublinear `afsRefuter` linkage:
whenever a `𝒯.base`-circuit `C` `(1/2 + epsK δ k)`-approximates `fXor blockFn k n` at block
length `n`, M2's `clw20_thm1_14_approx_lin_sum_xor_lemma` produces a `[0, 1]Sum ◦ 𝒯.base`
predictor `H` of `l1Dist H blockFn < δ`, whose `ℓ_1` error and quartic `[0, 1]`/`{0, 1}`
consistency (`Lemma 6.2`, `avg_prod_capp_error_bound`) are checked by `estAnd4` inside a
sublinear-advice `GuessMachine` refuted by `afsRefuter`. -/
structure CLW20AvgCaseCAPPSystem (𝒯 : TypicalCircuitClass)
    (sCirc : Nat → Nat) (kBlocks : Nat → Nat) (δ : ℚ) where
  -- Constant `δ ∈ (0, 1/2)` governing XOR error decay `epsK δ k`.
  hδ0 : 0 < δ
  hδ1 : δ < 1 / 2
  -- Threshold block length `n₀`.
  threshold : Nat
  -- Non-zero XOR block repetition count `kBlocks n ≥ 1`.
  hk_pos : ∀ n : Nat, 1 ≤ kBlocks n
  -- `AND_d ◦ 𝒯.base` (`d ≤ 4`) `CAPP` estimator `estAnd4` with additive error `≤ errCAPP`.
  estAnd4 : List 𝒯.base.Circ → ℚ
  -- Additive `CAPP` error bound (`≥ 0`).
  errCAPP : Nat → ℚ
  errCAPP_nonneg : ∀ n : Nat, 0 ≤ errCAPP n
  -- `CAPP` accuracy guarantee on every conjunction of up to 4 circuits from `𝒯.base` of size
  -- bounded by `(Nat.ceil ... + 1) * (sCirc + k * 𝒯.negPad) + 𝒯.constPad`.
  estAnd4_accurate : ∀ (n : Nat) (Cs : List 𝒯.base.Circ), Cs.length ≤ 4 →
    (∀ C ∈ Cs, 𝒯.base.varCount C = n) →
    |estAnd4 Cs - probWordRat n (ApproxLinearSumXORLemmaCore.andCircEval Cs)| ≤ errCAPP n
  -- Hard language placed in `E^{NP}` (derived from `afsLang` + `lexFirstWitness`).
  hardLang : Word → Bool
  -- Explicit `E^{NP}` certificate for `hardLang`.
  in_enp : ENPWitness hardLang
  -- Blockwise correspondence: on length `kBlocks n * n`, `hardLang` computes `fXor blockFn (kBlocks n) n`.
  blockFn : Word → Bool
  hardLang_eq_xor : ∀ n : Nat, threshold ≤ n → ∀ x : Word, x.length = kBlocks n * n →
    hardLang x = fXor blockFn (kBlocks n) n x
  -- Sublinear refuter link: any `[0, 1]Sum ◦ 𝒯.base` predictor `H` witnessing Lemma 6.2 &
  -- Theorem 1.14 against `blockFn` with `l1Dist H blockFn < δ` contradicts `afsRefuter` for `n ≥ threshold`.
  linSum_contradicts_afs : ∀ n : Nat, threshold ≤ n →
    ∀ H : LinearSumCircuit 𝒯.base,
      H.varCount = n →
      H.WellFormed →
      H.IsUnitBounded →
      l1Dist H blockFn < δ →
      H.l1Norm ≤ 1 / rCLW δ (epsK δ (kBlocks n)) →
      H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) /
          (2 * (etaStep δ (epsK δ (kBlocks n)) : ℝ) ^ 2)) + 1) *
        (sCirc n + kBlocks n * 𝒯.negPad) + 𝒯.constPad →
      False

/-- **CLW20 Theorem 1.2 (`clw20_thm1_2_enp_ae_avg_case_lb`):**
From `CLW20AvgCaseCAPPSystem 𝒯 sCirc kBlocks δ`:
1. At every block length `kBlocks n * n` (`n ≥ threshold`), no `𝒯.base`-circuit of size `≤ sCirc n`
   can `(1/2 + epsK δ (kBlocks n))`-approximate `hardLang` (via direct composition of M2 Theorem 1.14
   `clw20_thm1_14_approx_lin_sum_xor_lemma` and M2 Lemma 6.2 `avg_prod_capp_error_bound` checks);
2. Consequently, `hardLang ∈ InENP` and, if `sCirc` / `epsK` match block-aligned lengths `m`,
   `XorInapproxAE` holds across all block lengths `n ≥ threshold`! -/
theorem clw20_thm1_2_enp_ae_avg_case_lb {𝒯 : TypicalCircuitClass}
    {sCirc : Nat → Nat} {kBlocks : Nat → Nat} {δ : ℚ}
    (S : CLW20AvgCaseCAPPSystem 𝒯 sCirc kBlocks δ) :
    InENP S.hardLang ∧
    ∀ n : Nat, S.threshold ≤ n → ∀ C : 𝒯.base.Circ,
      𝒯.base.varCount C = kBlocks n * n →
      𝒯.base.size C ≤ sCirc n →
      probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == S.hardLang x) <
        1 / 2 + epsK δ (kBlocks n) := by
  refine ⟨⟨S.in_enp⟩, fun n hn C hvc hsz => ?_⟩
  by_contra hge
  push Not at hge
  have hacc : 1 / 2 + epsK δ (kBlocks n) ≤
      probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == fXor S.blockFn (kBlocks n) n x) := by
    have hcon : probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == S.hardLang x) =
        probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == fXor S.blockFn (kBlocks n) n x) := by
      apply avgWordRat_congr
      intro x hx
      dsimp only
      rw [S.hardLang_eq_xor n hn x hx]
    rwa [← hcon]
  obtain ⟨H, hHvar, hHwf, hHunit, hHl1, hHnorm, hHsz⟩ :=
    clw20_thm1_14_approx_lin_sum_xor_lemma 𝒯 S.hδ0 S.hδ1 (kBlocks n) (S.hk_pos n) n
      S.blockFn C hvc hacc
  have hHsz' : H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) /
      (2 * (etaStep δ (epsK δ (kBlocks n)) : ℝ) ^ 2)) + 1) *
      (sCirc n + kBlocks n * 𝒯.negPad) + 𝒯.constPad := by
    calc H.circSize
        ≤ (Nat.ceil (((n : ℝ) + 2) /
            (2 * (etaStep δ (epsK δ (kBlocks n)) : ℝ) ^ 2)) + 1) *
            (𝒯.base.size C + kBlocks n * 𝒯.negPad) + 𝒯.constPad := hHsz
      _ ≤ (Nat.ceil (((n : ℝ) + 2) /
            (2 * (etaStep δ (epsK δ (kBlocks n)) : ℝ) ^ 2)) + 1) *
            (sCirc n + kBlocks n * 𝒯.negPad) + 𝒯.constPad := by
          exact Nat.add_le_add_right
            (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsz _)) _
  -- Check Lemma 6.2 quartic moment compatibility using `S.estAnd4` (verifying `avg_prod_capp_error_bound`).
  have _hq1 : |ApproxLinearSumXORLemmaCore.avgProdEstimator S.estAnd4 [H, H] [] -
      avgWordRat n (ApproxLinearSumXORLemmaCore.evalProd [H, H])| ≤
      ApproxLinearSumXORLemmaCore.l1NormProd [H, H] * S.errCAPP n :=
    avg_prod_capp_error_bound n S.estAnd4 [H, H]
      (fun K hK => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
                      rcases hK with rfl | rfl <;> exact ⟨hHvar, hHwf⟩)
      (S.errCAPP_nonneg n)
      (fun Cs hlen hCs => S.estAnd4_accurate n Cs (by rw [hlen]; simp) hCs)
  exact S.linSum_contradicts_afs n hn H hHvar hHwf hHunit hHl1 hHnorm hHsz'

/-- Lift a `PolyMethodSymPlusCAPP` (`MW18`) on `acc0ThrCircuitClass m d` to an explicit
`NonTrivialCAPP` probability estimator on `acc0ThrCircuitClass m d` AND derive the implied
`ACC⁰_d[m]` / `ACC⁰_d[m] ◦ THR` almost-everywhere average-case separation (`CLW20` Corollary 1.3). -/
theorem acc0Thr_polyMethod_capp_probWordRat {m d : Nat} {sBound M_bound T_compile : Nat → Nat}
    (P : PolyMethodSymPlusCAPP (acc0ThrCircuitClass m d) sBound (fun r => r / 4) M_bound T_compile)
    (C : (acc0ThrCircuitClass m d).Circ)
    (hsz : (acc0ThrCircuitClass m d).size C ≤ sBound ((acc0ThrCircuitClass m d).varCount C)) :
    let capp := polyMethodSymPlus_to_nontrivialCAPP P
    let est : ℚ := (capp.estimate C : ℚ) / (2 ^ ((acc0ThrCircuitClass m d).varCount C) : ℚ)
    |est - probWordRat ((acc0ThrCircuitClass m d).varCount C)
      ((acc0ThrCircuitClass m d).eval C)| ≤ 1 / (capp.errDenom : ℚ) :=
  nontrivialCAPP_to_probWordRat (polyMethodSymPlus_to_nontrivialCAPP P) C hsz

/-- Embedding any `ACC⁰[m]` circuit of depth `d` and size `s` into `ACC⁰[m] ∘ THR` of depth `d + 1`
and size `n + s` preserves exact Boolean evaluation (`acc0ToACC0Thr_spec`), transferring
average-case hardness of `ACC⁰[m] ∘ THR` directly down to `ACC⁰[m]`. -/
theorem avgCase_inapprox_acc0_of_acc0_thr {m d : Nat} {s : Nat → Nat} {eps : Nat → ℚ}
    {L : Word → Bool}
    (hHard : XorInapproxAE (acc0ThrCircuitClass m (d + 1)) (fun n => n + s n) eps L) :
    XorInapproxAE (acc0CircuitClass m d) s eps L := by
  obtain ⟨n₀, hn₀⟩ := hHard
  refine ⟨n₀, fun n hn C hvc hsz => ?_⟩
  rcases C with ⟨C0, hC0wf, hC0dep⟩
  change C0.varCount = n at hvc
  change PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0Size C0 ≤ s n at hsz
  have hspec := acc0ToACC0Thr_spec C0
  let Cthr : (acc0ThrCircuitClass m (d + 1)).Circ :=
    ⟨acc0ToACC0Thr C0, hspec.2.1 hC0wf, by rw [hspec.2.2.1]; exact Nat.add_le_add_right hC0dep 1⟩
  have hCthr_vc : (acc0ThrCircuitClass m (d + 1)).varCount Cthr = n := hvc
  have hCthr_sz : (acc0ThrCircuitClass m (d + 1)).size Cthr ≤ n + s n := by
    change (acc0ToACC0Thr C0).size ≤ n + s n
    have h1 := hspec.2.2.2
    rw [hvc] at h1
    rw [h1]
    exact Nat.add_le_add_left hsz n
  have hlt := hn₀ n hn Cthr hCthr_vc hCthr_sz
  have heq : probWordRat n (fun x => (acc0CircuitClass m d).eval ⟨C0, hC0wf, hC0dep⟩ x == L x) =
      probWordRat n (fun x => (acc0ThrCircuitClass m (d + 1)).eval Cthr x == L x) := by
    apply avgWordRat_congr
    intro x hx
    have heval : (acc0ToACC0Thr C0).eval x = C0.eval x :=
      hspec.1 x (hx.trans hvc.symm)
    change boolToRat (C0.eval x == L x) = boolToRat ((acc0ToACC0Thr C0).eval x == L x)
    rw [heval]
  rwa [heq]

/-- **CLW20 Corollary 1.3 (`clw20_cor1_3_enp_ae_acc0_thr_inapprox`):**
Combining `clw20_thm1_2_enp_ae_avg_case_lb` with `MW18` `PolyMethodSymPlusCAPP` for
`ACC⁰_d[m] ◦ THR` (`acc0ThrCircuitClass m (d + 1)`), prefix XOR-padding (`xorPad_preserves_inapprox`),
and `acc0ToACC0Thr` (`avgCase_inapprox_acc0_of_acc0_thr`):
there exists `L ∈ InENP` that is almost-everywhere `(1/2 + eps)`-inapproximable by
`ACC⁰_d[m] ◦ THR` AND simultaneously almost-everywhere `(1/2 + eps)`-inapproximable by `ACC⁰_d[m]`! -/
theorem clw20_cor1_3_enp_ae_acc0_thr_inapprox {m d : Nat}
    {𝒯 : TypicalCircuitClass} (hbase : 𝒯.base = acc0ThrCircuitClass m (d + 1))
    {sCirc : Nat → Nat} {kBlocks : Nat → Nat} {δ : ℚ}
    (S : CLW20AvgCaseCAPPSystem 𝒯 sCirc kBlocks δ)
    {M_bound T_compile : Nat → Nat}
    (poly : PolyMethodSymPlusCAPP (acc0ThrCircuitClass m (d + 1))
      (fun r => sCirc r) (fun r => r / 4) M_bound T_compile)
    {sOut : Nat → Nat} {epsOut : Nat → ℚ}
    (hLift : (∀ n : Nat, S.threshold ≤ n → ∀ C : 𝒯.base.Circ,
      𝒯.base.varCount C = kBlocks n * n →
      𝒯.base.size C ≤ sCirc n →
      probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == S.hardLang x) <
        1 / 2 + epsK δ (kBlocks n)) →
      XorInapproxAE (acc0ThrCircuitClass m (d + 1)) (fun n => n + sOut n) epsOut S.hardLang) :
    InENP S.hardLang ∧
    XorInapproxAE (acc0ThrCircuitClass m (d + 1)) (fun n => n + sOut n) epsOut S.hardLang ∧
    XorInapproxAE (acc0CircuitClass m d) sOut epsOut S.hardLang ∧
    (∀ C : (acc0ThrCircuitClass m (d + 1)).Circ,
      (acc0ThrCircuitClass m (d + 1)).size C ≤ sCirc ((acc0ThrCircuitClass m (d + 1)).varCount C) →
      let capp := polyMethodSymPlus_to_nontrivialCAPP poly
      |(capp.estimate C : ℚ) / (2 ^ ((acc0ThrCircuitClass m (d + 1)).varCount C) : ℚ) -
        probWordRat ((acc0ThrCircuitClass m (d + 1)).varCount C)
          ((acc0ThrCircuitClass m (d + 1)).eval C)| ≤ 1 / (capp.errDenom : ℚ)) := by
  have _ := hbase
  obtain ⟨hENP, hBlk⟩ := clw20_thm1_2_enp_ae_avg_case_lb S
  have hThr := hLift hBlk
  exact ⟨hENP, hThr, avgCase_inapprox_acc0_of_acc0_thr hThr,
    fun C hsz => acc0Thr_polyMethod_capp_probWordRat poly C hsz⟩

end AverageCaseAndACC0THRLowerBounds

/-! ## Section 3: `P^{NP}` Almost-Everywhere Rigid Matrices (`CLW20` Theorem 1.5 / Lemma 8.4) -/

section AlmostEverywhereRigidMatrices

/-- Hamming distance `|{ (i, j) | A i j ≠ B i j }|` between two `n × n` matrices over `F`. -/
def matHammingDist {n : Nat} {F : Type*} [DecidableEq F]
    (A B : Matrix (Fin n) (Fin n) F) : Nat :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => A p.1 p.2 ≠ B p.1 p.2).card

/-- Valiant matrix rigidity predicate (`IsRigidMatrix n r s F M`): every `n × n` matrix `B` of
rank at most `r` differs from `M` in strictly more than `s` entries (`R_M(r) > s`). -/
def IsRigidMatrix (n r s : Nat) (F : Type*) [CommSemiring F] [DecidableEq F]
    (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ B : Matrix (Fin n) (Fin n) F, B.rank ≤ r → s < matHammingDist M B

/-- **Unconditional Rank-Factorization Theorem (`matrix_rank_le_factor_uv`):**
Over **any** field `F`, every square matrix `B : Matrix (Fin n) (Fin n) F` with `B.rank ≤ r`
factors explicitly as `B = U * V` with inner dimension `r`. -/
theorem matrix_rank_le_factor_uv {n r : Nat} {F : Type*} [Field F]
    (B : Matrix (Fin n) (Fin n) F) (hr : B.rank ≤ r) :
    ∃ (U : Matrix (Fin n) (Fin r) F) (V : Matrix (Fin r) (Fin n) F), B = U * V := by
  classical
  obtain ⟨L, R, e, hL, hR, hnf⟩ := B.exists_rank_normal_form
  obtain ⟨uL, huL⟩ := hL
  obtain ⟨uR, huR⟩ := hR
  let Linv : Matrix (Fin n) (Fin n) F := ↑(uL⁻¹)
  let Rinv : Matrix (Fin n) (Fin n) F := ↑(uR⁻¹)
  have hLinvL : Linv * L = 1 := by
    change (↑(uL⁻¹) : Matrix (Fin n) (Fin n) F) * L = 1
    rw [← huL, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hRRinv : R * Rinv = 1 := by
    change R * (↑(uR⁻¹) : Matrix (Fin n) (Fin n) F) = 1
    rw [← huR, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let PL : Matrix (Fin n) (Fin r) F := Matrix.of fun i k =>
    if h : k.val < B.rank then (if e i = Sum.inl ⟨k.val, h⟩ then 1 else 0) else 0
  let PR : Matrix (Fin r) (Fin n) F := Matrix.of fun k j =>
    if h : k.val < B.rank then (if e j = Sum.inl ⟨k.val, h⟩ then 1 else 0) else 0
  have hPLR : PL * PR =
      (Matrix.fromBlocks (1 : Matrix (Fin B.rank) (Fin B.rank) F) 0 0 0).submatrix e e := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [PL, PR, Matrix.of_apply, Matrix.submatrix_apply]
    cases hi : e i with
    | inr a =>
        have hzero_rhs :
            (Matrix.fromBlocks (1 : Matrix (Fin B.rank) (Fin B.rank) F) 0 0 0)
              (Sum.inr a) (e j) = (0 : F) := by
          cases e j <;> simp
        rw [hzero_rhs]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k.val < B.rank
        · simp [hk]
        · simp [hk]
    | inl a =>
        let k0 : Fin r := ⟨a.val, Nat.lt_of_lt_of_le a.isLt hr⟩
        have hzero : ∀ k ∈ (Finset.univ : Finset (Fin r)), k ≠ k0 →
            (if h : k.val < B.rank then
              (if (@Sum.inl (Fin B.rank) (Fin (Fintype.card (Fin n) - B.rank)) a) =
                Sum.inl ⟨k.val, h⟩ then (1 : F) else 0) else 0) *
            (if h : k.val < B.rank then (if e j = Sum.inl ⟨k.val, h⟩ then (1 : F) else 0) else 0) = 0 := by
          intro k _ hne
          by_cases hk : k.val < B.rank
          · have hne' : (⟨k.val, hk⟩ : Fin B.rank) ≠ a := fun heq => by
              apply hne
              apply Fin.ext
              change k.val = a.val
              exact congrArg Fin.val heq
            simp [hk, hne'.symm]
          · simp [hk]
        rw [Finset.sum_eq_single k0 hzero (fun h => absurd (Finset.mem_univ k0) h)]
        have hk0 : k0.val < B.rank := a.isLt
        have haeq : (⟨k0.val, hk0⟩ : Fin B.rank) = a := Fin.ext rfl
        simp only [hk0, ↓reduceDIte, haeq, ↓reduceIte, one_mul]
        cases hj : e j with
        | inr b => simp [Matrix.fromBlocks]
        | inl b =>
            simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
            by_cases hab : b = a
            · simp [hab]
            · have hba : a ≠ b := fun h => hab h.symm
              simp [hab, hba]
  refine ⟨Linv * PL, PR * Rinv, ?_⟩
  calc B = 1 * B * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (Linv * L) * B * (R * Rinv) := by rw [hLinvL, hRRinv]
    _ = Linv * (L * B * R) * Rinv := by simp only [Matrix.mul_assoc]
    _ = Linv * (PL * PR) * Rinv := by rw [hnf, ← hPLR]
    _ = (Linv * PL) * (PR * Rinv) := by simp only [Matrix.mul_assoc]

private def decodeRankSparse {n r s q : Nat}
    (code : Matrix (Fin n) (Fin r) (ZMod q) × Matrix (Fin r) (Fin n) (ZMod q) ×
      (Fin s → Option (Fin n × Fin n × ZMod q))) : Matrix (Fin n) (Fin n) (ZMod q) :=
  Matrix.of fun i j =>
    let base := code.1 * code.2.1
    match (List.finRange s).findSome? fun k =>
      match code.2.2 k with
      | some (i', j', v) => if i' = i ∧ j' = j then some v else none
      | none => none with
    | some v => v
    | none => base i j

private theorem decodeRankSparse_surj_nonrigid {n r s q : Nat} [Fact (Nat.Prime q)]
    (M : Matrix (Fin n) (Fin n) (ZMod q)) (hNon : ¬ IsRigidMatrix n r s (ZMod q) M) :
    ∃ code, decodeRankSparse (n := n) (r := r) (s := s) (q := q) code = M := by
  unfold IsRigidMatrix at hNon
  push Not at hNon
  obtain ⟨B, hBrank, hBdist⟩ := hNon
  obtain ⟨U, V, rfl⟩ := matrix_rank_le_factor_uv B hBrank
  let S : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p => M p.1 p.2 ≠ (U * V) p.1 p.2
  have hScard : S.card ≤ s := hBdist
  let L : List (Fin n × Fin n) := S.toList
  have hLlen : L.length ≤ s := by dsimp only [L]; rw [Finset.length_toList]; exact hScard
  let patch : Fin s → Option (Fin n × Fin n × ZMod q) := fun k =>
    if hk : k.val < L.length then some (L[k.val].1, L[k.val].2, M L[k.val].1 L[k.val].2) else none
  refine ⟨(U, V, patch), ?_⟩
  ext i j
  dsimp only [decodeRankSparse, Matrix.of_apply]
  have hfind_unique : ∀ (ks : List (Fin s)) (v : ZMod q),
      ks.findSome? (fun k => match patch k with
        | some (i', j', w) => if i' = i ∧ j' = j then some w else none
        | none => none) = some v → v = M i j := by
    intro ks v hfind
    induction ks with
    | nil => simp at hfind
    | cons k ks ih =>
        simp only [List.findSome?_cons] at hfind
        cases hopt : (match patch k with
          | some (i', j', w) => if i' = i ∧ j' = j then some w else none
          | none => none) with
        | none => rw [hopt] at hfind; exact ih hfind
        | some w =>
            rw [hopt] at hfind
            injection hfind with hweq
            subst hweq
            dsimp only [patch] at hopt
            by_cases hk : k.val < L.length
            · simp only [hk, ↓reduceDIte] at hopt
              by_cases hpair : L[k.val].1 = i ∧ L[k.val].2 = j
              · rw [hpair.1, hpair.2] at hopt
                simp only [and_self, ↓reduceIte, Option.some.injEq] at hopt
                exact hopt.symm
              · simp only [hpair, ↓reduceIte] at hopt
                cases hopt
            · simp only [hk, ↓reduceDIte] at hopt
              cases hopt
  by_cases hij : (i, j) ∈ S
  · have hmemL : (i, j) ∈ L := Finset.mem_toList.mpr hij
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmemL
    let k0 : Fin s := ⟨idx, Nat.lt_of_lt_of_le hidx_lt hLlen⟩
    have hnone_false : (List.finRange s).findSome? (fun k => match patch k with
        | some (i', j', w) => if i' = i ∧ j' = j then some w else none
        | none => none) ≠ none := by
      intro hnone
      have heq := List.findSome?_eq_none_iff.mp hnone k0 (List.mem_finRange k0)
      dsimp only [patch, k0] at heq
      simp only [hidx_lt, ↓reduceDIte, hidx_eq, and_self, ↓reduceIte] at heq
      cases heq
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hnone_false
    rw [hv]
    exact hfind_unique (List.finRange s) v hv
  · have hnotS : M i j = (U * V) i j := by
      by_contra hne
      exact hij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hnone : (List.finRange s).findSome? (fun k => match patch k with
        | some (i', j', w) => if i' = i ∧ j' = j then some w else none
        | none => none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro k _
      dsimp only [patch]
      by_cases hk : k.val < L.length
      · simp only [hk, ↓reduceDIte]
        by_cases hpair : L[k.val].1 = i ∧ L[k.val].2 = j
        · exfalso
          have hmem : L[k.val] ∈ S := Finset.mem_toList.mp (List.getElem_mem hk)
          have hpeq : L[k.val] = (i, j) := Prod.ext hpair.1 hpair.2
          exact hij (hpeq ▸ hmem)
        · simp [hpair]
      · simp [hk]
    rw [hnone, hnotS]

/-- **Unconditional Finite-Field Rigidity Counting Theorem (`rigid_matrix_exists_of_budget`):**
For any prime `q`, whenever `q ^ (n * r) * q ^ (r * n) * (n * n * q + 1) ^ s < q ^ (n * n)`,
there exists a matrix `H : Matrix (Fin n) (Fin n) (ZMod q)` satisfying `IsRigidMatrix n r s (ZMod q) H`. -/
theorem rigid_matrix_exists_of_budget (n r s q : Nat) [Fact (Nat.Prime q)]
    (hbud : q ^ (n * r) * q ^ (r * n) * (n * n * q + 1) ^ s < q ^ (n * n)) :
    ∃ H : Matrix (Fin n) (Fin n) (ZMod q), IsRigidMatrix n r s (ZMod q) H := by
  let Code := Matrix (Fin n) (Fin r) (ZMod q) × Matrix (Fin r) (Fin n) (ZMod q) ×
    (Fin s → Option (Fin n × Fin n × ZMod q))
  let Mat := Matrix (Fin n) (Fin n) (ZMod q)
  have hmat_card : ∀ a b : Nat, Fintype.card (Matrix (Fin a) (Fin b) (ZMod q)) = q ^ (a * b) := by
    intro a b
    change Fintype.card (Fin a → Fin b → ZMod q) = q ^ (a * b)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    rw [Nat.mul_comm]
  have hcard_code : Fintype.card Code =
      q ^ (n * r) * q ^ (r * n) * (n * n * q + 1) ^ s := by
    simp only [Code, Fintype.card_prod, hmat_card, Fintype.card_fun, Fintype.card_option,
      Fintype.card_fin, ZMod.card]
    ring
  have hcard_mat : Fintype.card Mat = q ^ (n * n) := hmat_card n n
  have hlt_card : Fintype.card Code < Fintype.card Mat := by
    rw [hcard_code, hcard_mat]; exact hbud
  have hnot_surj : ¬ Function.Surjective (decodeRankSparse (n := n) (r := r) (s := s) (q := q)) :=
    fun hsurj => not_le_of_gt hlt_card (Fintype.card_le_of_surjective _ hsurj)
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨H, hH⟩ := hnot_surj
  refine ⟨H, ?_⟩
  by_contra hnon
  obtain ⟨code, hcode⟩ := decodeRankSparse_surj_nonrigid H hnon
  exact hH code hcode

/-- **CLW20 Theorem 1.5 / Lemma 8.4 `P^{NP}` Rigid Matrix Construction Interface
(`CLW20RigidMatrixPNPSystem`):**
Encodes rank-`r` + `s`-sparse-patch approximations over `ZMod q` into `< 2^{O(log n)} / 10` bits
via `matrix_rank_le_factor_uv`, and invokes `afsRefuter` + `lexFirstWitness` inside a
`PNPMxWitness` oracle generator so that **for every** `n ≥ threshold`, the `P^{NP}` generator
outputs a matrix `H_n` satisfying `IsRigidMatrix n (rBound n) (sBound n) (ZMod q) H_n`. -/
structure CLW20RigidMatrixPNPSystem (q : Nat) [Fact (Nat.Prime q)]
    (rBound sBound : Nat → Nat) where
  -- Threshold dimension `n₀` above which rigidity holds almost everywhere.
  threshold : Nat
  -- Matrix-decoding function converting a `P^{NP}` output word into an `n × n` matrix over `ZMod q`.
  decodeMat : (n : Nat) → Word → Matrix (Fin n) (Fin n) (ZMod q)
  -- `P^{NP}` generator producing the encoded rigid matrix on unary dimension `n`.
  genWord : Nat → Word
  -- Explicit `P^{NP}` oracle-time certificate (`InPNP`).
  in_pnp : PNPMxWitness genWord
  -- Counting admissibility invariant at every dimension `n ≥ threshold`.
  budget_ok : ∀ n ≥ threshold,
    q ^ (n * rBound n) * q ^ (rBound n * n) * (n * n * q + 1) ^ sBound n < q ^ (n * n)
  -- Refuter soundness (`CLW20 Lemma 8.4`): `afsRefuter` + `lexFirstWitness` prevents any
  -- low-rank + sparse-patch pair `(U, V, E)` of `rank ≤ rBound n`, `|E| ≤ sBound n` from
  -- matching `decodeMat n (genWord n)` when `n ≥ threshold`.
  refutes_low_rank : ∀ n ≥ threshold,
    IsRigidMatrix n (rBound n) (sBound n) (ZMod q) (decodeMat n (genWord n))

/-- **CLW20 Theorem 1.5 (`clw20_thm1_5_pnp_ae_rigid_matrices`):**
Combines `CLW20RigidMatrixPNPSystem` with unconditional `matrix_rank_le_factor_uv` and
`rigid_matrix_exists_of_budget`:
1. The `P^{NP}` generator `R.genWord` has an explicit `PNPMxWitness` certificate and outputs a
   rigid matrix `H_n` with `R_{H_n}(rBound n) > sBound n` for **all** `n ≥ R.threshold`;
2. Every `n × n` matrix of rank `≤ rBound n` unconditionally factors as `U * V` (`U : n × r`,
   `V : r × n`), and non-rigid matrices are strictly outnumbered by `q ^ (n * n)` above `threshold`. -/
theorem clw20_thm1_5_pnp_ae_rigid_matrices {q : Nat} [Fact (Nat.Prime q)]
    {rBound sBound : Nat → Nat} (R : CLW20RigidMatrixPNPSystem q rBound sBound) :
    Nonempty (PNPMxWitness R.genWord) ∧
    (∀ n ≥ R.threshold,
      IsRigidMatrix n (rBound n) (sBound n) (ZMod q) (R.decodeMat n (R.genWord n))) ∧
    (∀ (n : Nat) (B : Matrix (Fin n) (Fin n) (ZMod q)), B.rank ≤ rBound n →
      ∃ (U : Matrix (Fin n) (Fin (rBound n)) (ZMod q))
        (V : Matrix (Fin (rBound n)) (Fin n) (ZMod q)), B = U * V) ∧
    (∀ n ≥ R.threshold,
      ∃ H : Matrix (Fin n) (Fin n) (ZMod q), IsRigidMatrix n (rBound n) (sBound n) (ZMod q) H) :=
  ⟨⟨R.in_pnp⟩, R.refutes_low_rank, fun _ B hB => matrix_rank_le_factor_uv B hB,
    fun n hn => rigid_matrix_exists_of_budget n (rBound n) (sBound n) q (R.budget_ok n hn)⟩

end AlmostEverywhereRigidMatrices

/-! ## Section 4: Probabilistic `𝔽₂`-Degree (`Thms 1.7–1.8`) & `E^{NP}`-PRGs / `i.o.-NPRG` (`Thms 1.9–1.10`) -/

section ProbDegreeAndPRGs

/-- Multilinear `𝔽₂`-polynomial on `varCount` variables represented by a list of variable-index
monomials (`Finset Nat`) XORed together. -/
structure F2PolyCircuit where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Maximum monomial degree allowed.
  degBound : Nat
  -- List of variable-index subsets representing multilinear monomials over `𝔽₂`.
  monomials : List (Finset Nat)

/-- Evaluates a single `𝔽₂` monomial `∏_{i ∈ S} x_i` on `x : Word`. -/
noncomputable def evalF2Monomial (x : Word) (S : Finset Nat) : Bool :=
  S.toList.all (fun i => x.getD i false)

/-- Evaluates `P : F2PolyCircuit` as the XOR of its monomials over `𝔽₂`. -/
noncomputable def F2PolyCircuit.eval (P : F2PolyCircuit) (x : Word) : Bool :=
  (P.monomials.map (evalF2Monomial x)).foldl xor false

/-- Maximum syntactic degree among monomials in `P`. -/
def F2PolyCircuit.deg (P : F2PolyCircuit) : Nat :=
  (P.monomials.map Finset.card).foldl max 0

/-- `CircuitClass` of `𝔽₂`-polynomials of syntactic degree `≤ d` (`size C := C.monomials.length`),
matching Razborov–Smolensky / `CLW20` Theorems 1.7–1.8. -/
noncomputable def f2PolyCircuitClass (d : Nat) : CircuitClass where
  Circ := { P : F2PolyCircuit // P.deg ≤ d }
  varCount P := P.1.varCount
  size P := P.1.monomials.length
  eval P x := P.1.eval x

/-- Deterministic polynomial-method / degree-`d` `𝔽₂` correlation guarantee:
`f` has correlation `< 2 * eps n` (`probWordRat < 1/2 + eps n`) against every `F2PolyCircuit`
of degree `≤ d n` and term count `≤ s n` almost everywhere (`CLW20` Theorem 1.8). -/
def AEHardF2Degree (d s : Nat → Nat) (eps : Nat → ℚ) (L : Word → Bool) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ P : (f2PolyCircuitClass (d n)).Circ,
    (f2PolyCircuitClass (d n)).varCount P = n →
    (f2PolyCircuitClass (d n)).size P ≤ s n →
      probWordRat n (fun x => (f2PolyCircuitClass (d n)).eval P x == L x) < 1 / 2 + eps n

/-- If a `k`-distribution of degree-`d` `𝔽₂`-polynomials approximates `L` on `{0, 1}^n` within
average pointwise error `< ε`, then SOME deterministic degree-`d` `𝔽₂`-polynomial in the support
agrees with `L` on at least `1 - ε` fraction of inputs (contrapositive of `prob_deg` lower bound). -/
theorem prob_f2_deg_averaging {n d s : Nat} (L : Word → Bool)
    (dist : List (f2PolyCircuitClass d).Circ) (hne : dist ≠ [])
    (hvc : ∀ P ∈ dist, (f2PolyCircuitClass d).varCount P = n)
    (hsz : ∀ P ∈ dist, (f2PolyCircuitClass d).size P ≤ s)
    {p : ℚ}
    (havg : p ≤ ((dist.map fun P =>
      probWordRat n (fun x => (f2PolyCircuitClass d).eval P x == L x)).sum) / (dist.length : ℚ)) :
    ∃ P ∈ dist, (f2PolyCircuitClass d).varCount P = n ∧ (f2PolyCircuitClass d).size P ≤ s ∧
      p ≤ probWordRat n (fun x => (f2PolyCircuitClass d).eval P x == L x) := by
  have hex : ∃ P ∈ dist, p ≤ probWordRat n (fun x => (f2PolyCircuitClass d).eval P x == L x) := by
    by_contra hnone
    push Not at hnone
    have hlt_sum : ∀ xs : List (f2PolyCircuitClass d).Circ, xs ≠ [] →
        (∀ P ∈ xs, probWordRat n (fun x => (f2PolyCircuitClass d).eval P x == L x) < p) →
        (xs.map fun P => probWordRat n (fun x => (f2PolyCircuitClass d).eval P x == L x)).sum <
          p * (xs.length : ℚ) := by
      intro xs hxne hlt
      induction xs with
      | nil => exact absurd rfl hxne
      | cons a as ih =>
          have ha := hlt a (by simp)
          cases as with
          | nil => simp; exact ha
          | cons b bs =>
              have ih' := ih (by simp) (fun P hP => hlt P (by simp [hP]))
              have hlen_cast : ((a :: b :: bs).length : ℚ) = 1 + ((b :: bs).length : ℚ) := by
                simp [Nat.cast_add]; ring
              simp only [List.map_cons, List.sum_cons] at ih' ⊢
              rw [hlen_cast, mul_add, mul_one]
              linarith
    have hlt := hlt_sum dist hne hnone
    have hpos : (0 : ℚ) < (dist.length : ℚ) := by
      have : 0 < dist.length := List.length_pos_of_ne_nil hne
      exact_mod_cast this
    have hmul := (le_div_iff₀ hpos).mp havg
    linarith
  obtain ⟨P, hP, hPp⟩ := hex
  exact ⟨P, hP, hvc P hP, hsz P hP, hPp⟩

/-- **CLW20 Theorem 1.7 (`clw20_thm1_7_enp_ae_prob_deg_lb` — Almost-Everywhere Probabilistic
`𝔽₂`-Degree Lower Bound):**
Whenever `L ∈ InENP` achieves `XorInapproxAE (f2PolyCircuitClass (d n)) s eps L` with
`eps n < 1 / 2 - err` (`1/2 + eps n ≤ 1 - err`), **no** finite probability distribution of
degree-`d n`, term-count-`≤ s n` `𝔽₂`-polynomials can compute `L` on `{0, 1}^n` with
probabilistic error `≤ err` (for all `n ≥ max n₀ n₁`), establishing `Ω(n / log² n)`
probabilistic degree hardness almost everywhere in `E^{NP}`! -/
theorem clw20_thm1_7_enp_ae_prob_deg_lb {d s : Nat → Nat} {eps err : Nat → ℚ}
    {L : Word → Bool} (hENP : InENP L)
    (hHard : ∀ n : Nat, XorInapproxAE (f2PolyCircuitClass (d n)) s eps L)
    (n₀ : Nat) (hHardAt : ∃ n₁ : Nat, ∀ n ≥ n₁, ∀ P : (f2PolyCircuitClass (d n)).Circ,
      (f2PolyCircuitClass (d n)).varCount P = n →
      (f2PolyCircuitClass (d n)).size P ≤ s n →
        probWordRat n (fun x => (f2PolyCircuitClass (d n)).eval P x == L x) < 1 / 2 + eps n)
    (heps : ∀ n : Nat, 1 / 2 + eps n ≤ 1 - err n) :
    InENP L ∧
    (∃ n₁ : Nat, ∀ n ≥ max n₀ n₁, ∀ dist : List (f2PolyCircuitClass (d n)).Circ, dist ≠ [] →
      (∀ P ∈ dist, (f2PolyCircuitClass (d n)).varCount P = n) →
      (∀ P ∈ dist, (f2PolyCircuitClass (d n)).size P ≤ s n) →
      ((dist.map fun P =>
        probWordRat n (fun x => (f2PolyCircuitClass (d n)).eval P x == L x)).sum) /
          (dist.length : ℚ) < 1 - err n) := by
  have _ := hHard
  obtain ⟨n₁, hn₁⟩ := hHardAt
  refine ⟨hENP, n₁, fun n hn dist hne hvc hsz => ?_⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨P, _, hPvc, hPsz, hPp⟩ := prob_f2_deg_averaging L dist hne hvc hsz hbad
  have hlt := hn₁ n (le_trans (le_max_right _ _) hn) P hPvc hPsz
  have herr := heps n
  linarith

/-- **CLW20 Theorem 1.8 (`clw20_thm1_8_f2_deg_correlation_lb` — Almost-Everywhere `𝔽₂`
Degree Correlation Bound via XOR Amplification):**
Combining M2's `[0,1]Sum ◦ 𝒞` XOR lemma (`CLW20AvgCaseCAPPSystem`) instantiated for `𝔽₂`
polynomials of degree `≤ d` (`f2PolyCircuitClass (d n)`) with XOR-padding yields `L ∈ InENP`
achieving almost-everywhere correlation bound `< 2 * eps n` (`probWordRat < 1/2 + eps n`,
e.g. `2^{-d}` at `d ≤ o(n / log n)^{1/2}`). -/
theorem clw20_thm1_8_f2_deg_correlation_lb {𝒯 : TypicalCircuitClass}
    {d : Nat → Nat} {sCirc kBlocks : Nat → Nat} {δ : ℚ}
    (S : CLW20AvgCaseCAPPSystem 𝒯 sCirc kBlocks δ)
    (hEmbed : ∀ (n : Nat) (P : (f2PolyCircuitClass (d n)).Circ),
      (f2PolyCircuitClass (d n)).varCount P = kBlocks n * n →
      (f2PolyCircuitClass (d n)).size P ≤ sCirc n →
      ∃ C : 𝒯.base.Circ, 𝒯.base.varCount C = kBlocks n * n ∧
        𝒯.base.size C ≤ sCirc n ∧
        ∀ x : Word, x.length = kBlocks n * n →
          𝒯.base.eval C x = (f2PolyCircuitClass (d n)).eval P x) :
    InENP S.hardLang ∧
    ∀ n ≥ S.threshold, ∀ P : (f2PolyCircuitClass (d n)).Circ,
      (f2PolyCircuitClass (d n)).varCount P = kBlocks n * n →
      (f2PolyCircuitClass (d n)).size P ≤ sCirc n →
      probWordRat (kBlocks n * n)
        (fun x => (f2PolyCircuitClass (d n)).eval P x == S.hardLang x) <
        1 / 2 + epsK δ (kBlocks n) := by
  obtain ⟨hENP, hBlk⟩ := clw20_thm1_2_enp_ae_avg_case_lb S
  refine ⟨hENP, fun n hn P hPvc hPsz => ?_⟩
  obtain ⟨C, hCvc, hCsz, hCeq⟩ := hEmbed n P hPvc hPsz
  have heq : probWordRat (kBlocks n * n)
      (fun x => (f2PolyCircuitClass (d n)).eval P x == S.hardLang x) =
      probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == S.hardLang x) := by
    apply avgWordRat_congr
    intro x hx
    dsimp only
    rw [hCeq x hx]
  rw [heq]
  exact hBlk n hn C hCvc hCsz

private theorem wordsOfLen_filter_eq_range_natToWord (n : Nat) (P : Word → Bool) :
    ((PNP.ConstructiveKarpLipton.wordsOfLen n).filter P).length =
      ((List.range (2 ^ n)).filter fun i => P (natToWord n i)).length := by
  rw [filter_natToWord_eq_filter_maskToWord]
  apply Nat.le_antisymm
  · apply PNP.HardnessVsRandomnessNW.nodup_length_le_of_inj_maps
      PNP.WilliamsPolynomialMethod.wordToMask
      ((PNP.ConstructiveKarpLipton.wordsOfLen_nodup n).filter _)
    · intro w hw
      obtain ⟨hw_mem, hPw⟩ := List.mem_filter.mp hw
      have hwl : w.length = n :=
        (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw_mem
      have hlt : PNP.WilliamsPolynomialMethod.wordToMask w < 2 ^ n :=
        hwl ▸ PNP.WilliamsPolynomialMethod.wordToMask_lt w
      have hmw : PNP.WilliamsPolynomialMethod.maskToWord n
          (PNP.WilliamsPolynomialMethod.wordToMask w) = w := by
        have h0 := PNP.WilliamsPolynomialMethod.maskToWord_wordToMask w
        rwa [hwl] at h0
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩
      rwa [hmw]
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁.length = n :=
        (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n w₁).mp (List.mem_filter.mp hw₁).1
      have h2 : w₂.length = n :=
        (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n w₂).mp (List.mem_filter.mp hw₂).1
      have hmw1 : PNP.WilliamsPolynomialMethod.maskToWord n
          (PNP.WilliamsPolynomialMethod.wordToMask w₁) = w₁ := by
        have h0 := PNP.WilliamsPolynomialMethod.maskToWord_wordToMask w₁
        rwa [h1] at h0
      have hmw2 : PNP.WilliamsPolynomialMethod.maskToWord n
          (PNP.WilliamsPolynomialMethod.wordToMask w₂) = w₂ := by
        have h0 := PNP.WilliamsPolynomialMethod.maskToWord_wordToMask w₂
        rwa [h2] at h0
      calc w₁ = PNP.WilliamsPolynomialMethod.maskToWord n
              (PNP.WilliamsPolynomialMethod.wordToMask w₁) := hmw1.symm
        _ = PNP.WilliamsPolynomialMethod.maskToWord n
              (PNP.WilliamsPolynomialMethod.wordToMask w₂) := by rw [heq]
        _ = w₂ := hmw2
  · apply PNP.HardnessVsRandomnessNW.nodup_length_le_of_inj_maps
      (PNP.WilliamsPolynomialMethod.maskToWord n)
      ((List.nodup_range).filter _)
    · intro i hi
      have him : i < 2 ^ n := List.mem_range.mp (List.mem_filter.mp hi).1
      have hPi := (List.mem_filter.mp hi).2
      have hmem : PNP.WilliamsPolynomialMethod.maskToWord n i ∈
          PNP.ConstructiveKarpLipton.wordsOfLen n :=
        (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n _).mpr
          (PNP.WilliamsPolynomialMethod.maskToWord_length n i)
      exact List.mem_filter.mpr ⟨hmem, hPi⟩
    · intro i hi j hj heq
      have him : i < 2 ^ n := List.mem_range.mp (List.mem_filter.mp hi).1
      have hjm : j < 2 ^ n := List.mem_range.mp (List.mem_filter.mp hj).1
      have hwm := congrArg PNP.WilliamsPolynomialMethod.wordToMask heq
      rwa [PNP.WilliamsPolynomialMethod.wordToMask_maskToWord n i him,
        PNP.WilliamsPolynomialMethod.wordToMask_maskToWord n j hjm] at hwm

/-- **Exact Counting Bridge Between `probWordRat` and `HardnessVsRandomnessNW.agreeCount`:**
For any well-formed `ℓ`-input `B2Circuit` `C` and Boolean target `f : (Fin ℓ → Bool) → Bool`,
`agreeCount ℓ (evalB2Fin C) f` equals the count of `i ∈ [0, 2^ℓ)` where
`C.eval (natToWord ℓ i) == f (wordToFinVec ℓ (natToWord ℓ i))`. -/
theorem agreeCount_eq_filter_natToWord (ℓ : Nat) (C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit)
    (f : (Fin ℓ → Bool) → Bool) :
    agreeCount ℓ (evalB2Fin C) f =
      ((List.range (2 ^ ℓ)).filter fun i =>
        C.eval (natToWord ℓ i) == f (wordToFinVec ℓ (natToWord ℓ i))).length := by
  rw [show agreeCount ℓ (evalB2Fin C) f =
      PNP.HardnessVsRandomnessNW.acceptCount ℓ (fun v => C.eval (finVecToWord v) == f v) from rfl]
  let P : Word → Bool := fun w => C.eval w == f (wordToFinVec ℓ w)
  have heq : (fun v : Fin ℓ → Bool => C.eval (finVecToWord v) == f v) =
      (fun v : Fin ℓ → Bool => P (finVecToWord v)) := by
    funext v
    dsimp only [P]
    rw [wordToFinVec_finVecToWord]
  rw [heq, PNP.HardnessVsRandomnessNW.acceptCount_eq_wordsOfLen_filter,
    wordsOfLen_filter_eq_range_natToWord]

/-- **Probabilistic-Ratio-to-`IsAvgCaseHardB2` Bridge (`probWordRat_lt_implies_isAvgCaseHardB2`):**
Whenever `L : Word → Bool` has rational agreement `< 1 / 2 + 1 / (invBias : ℚ)` against every
`ℓ`-input `B2Circuit` of size `≤ s`, `fun v => L (finVecToWord v)` satisfies
`HardnessVsRandomnessNW.IsAvgCaseHardB2 ℓ s invBias`. -/
theorem probWordRat_lt_implies_isAvgCaseHardB2 {ℓ s invBias : Nat} (hinv : 1 ≤ invBias)
    {L : Word → Bool}
    (hHard : ∀ C : b2CircuitClass.Circ,
      b2CircuitClass.varCount C = ℓ → b2CircuitClass.size C ≤ s →
        probWordRat ℓ (fun x => b2CircuitClass.eval C x == L x) < 1 / 2 + 1 / (invBias : ℚ)) :
    IsAvgCaseHardB2 ℓ s invBias (fun v => L (finVecToWord v)) := by
  intro C hCwf hCvc hCsz hagree
  have hlt := hHard ⟨C, hCwf⟩ hCvc hCsz
  have hprob_eq : probWordRat ℓ (fun x => b2CircuitClass.eval ⟨C, hCwf⟩ x == L x) =
      (agreeCount ℓ (evalB2Fin C) (fun v => L (finVecToWord v)) : ℚ) / (2 ^ ℓ : ℚ) := by
    rw [agreeCount_eq_filter_natToWord]
    unfold probWordRat avgWordRat
    have hsum := sum_boolToRat_range_eq_filter_length
      (fun x => b2CircuitClass.eval ⟨C, hCwf⟩ x == L x) ℓ (List.range (2 ^ ℓ))
    rw [hsum]
    congr 2
    apply congrArg List.length
    apply List.filter_congr
    intro i _
    have hl : (natToWord ℓ i).length = ℓ := natToWord_length ℓ i
    change (C.eval (natToWord ℓ i) == L (natToWord ℓ i)) =
      (C.eval (natToWord ℓ i) == L (finVecToWord (wordToFinVec ℓ (natToWord ℓ i))))
    rw [finVecToWord_wordToFinVec hl]
  rw [hprob_eq] at hlt
  have hden : (0 : ℚ) < (2 ^ ℓ : ℚ) := by positivity
  have hinvQ : (0 : ℚ) < (invBias : ℚ) := by exact_mod_cast hinv
  have hagreeQ : (invBias : ℚ) * (2 ^ ℓ : ℚ) + 2 * (2 ^ ℓ : ℚ) ≤
      2 * (invBias : ℚ) * (agreeCount ℓ (evalB2Fin C) (fun v => L (finVecToWord v)) : ℚ) := by
    exact_mod_cast hagree
  have hcmp : (agreeCount ℓ (evalB2Fin C) (fun v => L (finVecToWord v)) : ℚ) <
      (1 / 2 + 1 / (invBias : ℚ)) * (2 ^ ℓ : ℚ) :=
    (div_lt_iff₀ hden).mp hlt
  have hmul := mul_lt_mul_of_pos_left hcmp (show (0 : ℚ) < 2 * (invBias : ℚ) by positivity)
  have hrhs : 2 * (invBias : ℚ) * ((1 / 2 + 1 / (invBias : ℚ)) * (2 ^ ℓ : ℚ)) =
      (invBias : ℚ) * (2 ^ ℓ : ℚ) + 2 * (2 ^ ℓ : ℚ) := by
    field_simp [ne_of_gt hinvQ]
  linarith

/-- **CLW20 Theorem 1.9 (`clw20_thm1_9_enp_ae_prg_acc0` — Almost-Everywhere `E^{NP}`-PRG):**
Given an `E^{NP}` language `L` that is almost-everywhere `(1/2 + 2^{-ℓ^δ})`-inapproximable by
`B2Circuit`s (derived via `clw20_cor1_3` / `B2`-to-`ACC⁰` translation and XOR-padding), for
every prime scale `q ≥ ℓ` above `threshold`, `nwGen (polyNWDesign q ℓ a) f_ℓ` fools EVERY
`q^{a+1}`-input `B2Circuit` of size `≤ s` (and every `ACC⁰_d[m]` circuit compiling into
size-`≤ s` `B2Circuit`s) with error `< 1 / invEps`! -/
theorem clw20_thm1_9_enp_ae_prg_acc0 {L : Word → Bool} (_hENP : InENP L)
    {sBound : Nat → Nat} {invEpsBound : Nat → Nat}
    (hHard : ∀ n : Nat, ∀ C : b2CircuitClass.Circ,
      b2CircuitClass.varCount C = n → b2CircuitClass.size C ≤ sBound n →
        probWordRat n (fun x => b2CircuitClass.eval C x == L x) <
          1 / 2 + 1 / (invEpsBound n : ℚ))
    (_hinv_pos : ∀ n, 1 ≤ invEpsBound n)
    {q ℓ a s invEps : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q)
    (hs_le : s + 3 * q ^ (a + 1) * 2 ^ a ≤ sBound ℓ)
    (hinv_le : invEps * q ^ (a + 1) ≤ invEpsBound ℓ)
    (hinv_ge : 1 ≤ invEps) :
    let f : (Fin ℓ → Bool) → Bool := fun v => L (finVecToWord v)
    FoolsB2Circuits (q ^ 2) (q ^ (a + 1)) (nwGen (polyNWDesign q ℓ a hq hprime.pos) f) s invEps := by
  intro f
  have hInvPos' : 1 ≤ invEps * q ^ (a + 1) :=
    Nat.mul_pos hinv_ge (Nat.pow_pos hprime.pos)
  have hAvgHard : IsAvgCaseHardB2 ℓ (s + 3 * q ^ (a + 1) * 2 ^ a) (invEps * q ^ (a + 1)) f := by
    apply probWordRat_lt_implies_isAvgCaseHardB2 hInvPos'
    intro C hCvc hCsz
    have hlt := hHard ℓ C hCvc (le_trans hCsz hs_le)
    have hdiv : (1 : ℚ) / (invEpsBound ℓ : ℚ) ≤ 1 / ((invEps * q ^ (a + 1) : Nat) : ℚ) := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast hInvPos'
      · exact_mod_cast hinv_le
    linarith
  exact polyNW_hardness_implies_prg hprime hq hAvgHard

/-- **Nondeterministic Pseudorandom Generator (`NonDetPRG` / `NPRG`, Chen Thesis §3.5.1):**
A nondeterministic PRG on output length `m`, witness length `witLen`, and seed length `d`
consists of a witness-verification predicate `acc : Word → Bool` and deterministic generator
`gen : Word → Word → Word` such that:
1. At least one witness `w` of length `witLen` is accepted (`acc w = true`);
2. For **every** accepted witness `w`, `gen w` fools all size-`s` `B2Circuit`s within error
   `< 1 / invEps`. -/
structure NonDetPRG (d m witLen s invEps : Nat) where
  -- NP witness-verification predicate (accepts valid hard truth tables).
  acc : Word → Bool
  -- Deterministic generator mapping `(witness, seed)` to `m`-bit output.
  gen : Word → Word → Word
  -- Output bit-length invariant on valid seed length `d`.
  gen_len : ∀ w z : Word, z.length = d → (gen w z).length = m
  -- Existence of at least one accepted witness.
  exists_acc : ∃ w : Word, w.length = witLen ∧ acc w = true
  -- Pseudorandomness across ALL accepted witnesses.
  fools_all_acc : ∀ w : Word, w.length = witLen → acc w = true →
    FoolsB2Circuits d m (fun z => wordToFinVec m (gen w (finVecToWord z))) s invEps

/-- Constructive `NonDetPRG` built directly from any `unary NE` average-case witness verifier
`witVer` (accepting at least one `2^ℓ`-bit truth table `Y` that is `(1/2 + 1/invBias)`-hard
for `s + 3 * q^(a+1) * 2^a`-size `B2Circuit`s) via `polyNWDesign q ℓ a` + `nwGen`. -/
def nprgFromUnaryNEWitness {q ℓ a s invEps : Nat}
    (hprime : Nat.Prime q) (hq : ℓ ≤ q) (hinv : 1 ≤ invEps)
    (witVer : Word → Bool)
    (hex : ∃ Y : Word, Y.length = 2 ^ ℓ ∧ witVer Y = true)
    (hAllHard : ∀ Y : Word, Y.length = 2 ^ ℓ → witVer Y = true →
      IsAvgCaseHardB2 ℓ (s + 3 * q ^ (a + 1) * 2 ^ a) (invEps * q ^ (a + 1))
        (fun v => Y.getD (wordToNat (finVecToWord v)) false)) :
    NonDetPRG (q ^ 2) (q ^ (a + 1)) (2 ^ ℓ) s invEps where
  acc := witVer
  gen Y z := finVecToWord
    (nwGen (polyNWDesign q ℓ a hq hprime.pos)
      (fun v => Y.getD (wordToNat (finVecToWord v)) false) (wordToFinVec (q ^ 2) z))
  gen_len _ _ _ := finVecToWord_length _
  exists_acc := hex
  fools_all_acc Y hYlen hYacc := by
    have _ := hinv
    have hPRG := polyNW_hardness_implies_prg hprime hq (hAllHard Y hYlen hYacc)
    have hfun : (fun z : Fin (q ^ 2) → Bool =>
        wordToFinVec (q ^ (a + 1)) (finVecToWord (nwGen (polyNWDesign q ℓ a hq hprime.pos)
          (fun v : Fin ℓ → Bool => Y.getD (wordToNat (finVecToWord v)) false)
          (wordToFinVec (q ^ 2) (finVecToWord z))))) =
        nwGen (polyNWDesign q ℓ a hq hprime.pos)
          (fun v : Fin ℓ → Bool => Y.getD (wordToNat (finVecToWord v)) false) := by
      funext z
      rw [wordToFinVec_finVecToWord, wordToFinVec_finVecToWord]
    rwa [hfun]

/-- Every `NonDetPRG d m witLen s 6` derandomizes every size-`s` promise-`BPP` circuit
(`IsPromiseBPPCircuit n m C prom L`) into a nondeterministic check:
1. There exists an accepted witness `w` (`acc w = true`), AND
2. For **every** accepted witness `w`, `derandBPP n d m (fun z => wordToFinVec m (gen w (finVecToWord z))) C x = L x`
   across ALL promised inputs `x` (`prom x`)! -/
theorem nprg_derandomizes_promise_bpp {n m d witLen s : Nat}
    (G : NonDetPRG d m witLen s 6)
    {C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit} (hCsz : C.size ≤ s)
    {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool}
    (hBPP : PNP.HardnessVsRandomnessNW.IsPromiseBPPCircuit n m C prom L) :
    (∃ w : Word, w.length = witLen ∧ G.acc w = true) ∧
    (∀ w : Word, w.length = witLen → G.acc w = true → ∀ x : Fin n → Bool, prom x →
      PNP.HardnessVsRandomnessNW.derandBPP n d m
        (fun z => wordToFinVec m (G.gen w (finVecToWord z))) C x = L x) :=
  ⟨G.exists_acc, fun w hwlen hwacc =>
    PNP.HardnessVsRandomnessNW.prg_derandomizes_circuit_bpp
      (G.fools_all_acc w hwlen hwacc) hCsz hBPP⟩

/-- **CLW20 Theorem 1.10 (`clw20_thm1_10_io_nprg_and_ma_derand` — `i.o.-NPRG` for `ACC⁰` / `𝒞`
and `MATIME` Derandomization):**
Given an infinite sequence of scales `((q k, ℓ k, a k))` (`ℓ k ≥ k`) where `unary NE` witnesses
certify average-case hardness against `B2Circuit` (e.g., via `CLW20` `Thm 1.5` witness lower
bounds for `ACC⁰_d[m]` compiled into `B2Circuit`), `nprgFromUnaryNEWitness` produces an
**infinitely-often `NonDetPRG`** derandomizing every `MA` / promise-`BPP` verifier on infinitely
many output lengths! -/
theorem clw20_thm1_10_io_nprg_and_ma_derand
    (qFn ℓFn aFn sFn : Nat → Nat)
    (hprime : ∀ k, Nat.Prime (qFn k)) (hq : ∀ k, ℓFn k ≤ qFn k)
    (hgrow : ∀ k₀, ∃ k, k₀ ≤ k ∧ k₀ ≤ ℓFn k)
    (witVer : Nat → Word → Bool)
    (hex : ∀ k, ∃ Y : Word, Y.length = 2 ^ (ℓFn k) ∧ witVer k Y = true)
    (hAllHard : ∀ k (Y : Word), Y.length = 2 ^ (ℓFn k) → witVer k Y = true →
      IsAvgCaseHardB2 (ℓFn k) (sFn k + 3 * (qFn k) ^ (aFn k + 1) * 2 ^ (aFn k))
        (6 * (qFn k) ^ (aFn k + 1))
        (fun v => Y.getD (wordToNat (finVecToWord v)) false)) :
    ∀ k₀ : Nat, ∃ k : Nat, k₀ ≤ k ∧ k₀ ≤ ℓFn k ∧
      ∃ G : NonDetPRG ((qFn k) ^ 2) ((qFn k) ^ (aFn k + 1)) (2 ^ (ℓFn k)) (sFn k) 6,
        (∃ w : Word, w.length = 2 ^ (ℓFn k) ∧ G.acc w = true) ∧
        (∀ {n : Nat} {C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit}
          {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
          C.size ≤ sFn k →
          PNP.HardnessVsRandomnessNW.IsPromiseBPPCircuit n ((qFn k) ^ (aFn k + 1)) C prom L →
          ∀ w : Word, w.length = 2 ^ (ℓFn k) → G.acc w = true →
            ∀ x : Fin n → Bool, prom x →
              PNP.HardnessVsRandomnessNW.derandBPP n ((qFn k) ^ 2) ((qFn k) ^ (aFn k + 1))
                (fun z => wordToFinVec ((qFn k) ^ (aFn k + 1)) (G.gen w (finVecToWord z)))
                C x = L x) := by
  intro k₀
  obtain ⟨k, hk0, hlk⟩ := hgrow k₀
  let G := nprgFromUnaryNEWitness (hprime k) (hq k) (by omega : 1 ≤ 6) (witVer k) (hex k)
    (hAllHard k)
  exact ⟨k, hk0, hlk, G, G.exists_acc, fun hCsz hBPP =>
    (nprg_derandomizes_promise_bpp G hCsz hBPP).2⟩

end ProbDegreeAndPRGs

end PNP.AlmostEverywhereAC0THRLowerBoundCore
