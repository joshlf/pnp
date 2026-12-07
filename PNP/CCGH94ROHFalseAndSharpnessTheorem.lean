/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CCGH94QueryCollisionMeasureCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Refutation of the Random Oracle Hypothesis and Sharpness (CCGH 1994, Part 3)

This module delivers the flagship theorems formalizing Richard Chang, Benny Chor, Oded Goldreich,
Juris Hartmanis, Johan Håstad, Desh Ranjan, and Pankaj Rohatgi, *"The random oracle hypothesis
is false"*, *Journal of Computer and System Sciences* 49(1):24–39 (August 1994),
`doi:10.1016/s0022-0000(05)80084-4`:

1. **Flagship Theorem 1 — Measure-Zero Bad Set & Measure-1 Separation
   (`ccgh94_measure_one_separations`):**
   - For every oracle `A`, `L_ROH A ∈ co-NP^A ⊆ PSPACE^A` unconditionally (`lROH_in_coNPA`,
     `lROH_in_PSPACEA`).
   - Taking the countable union over `Countable OracleIPVerifier` of
     `single_verifier_decides_lROH_null`, the set `{A | L_ROH A ∈ IP^A}` has constructive dyadic
     outer measure `0` (`lROH_in_IPA_isDyadicNull`) and Cantor product measure `0`
     (`lROH_in_IPA_cantorMeasure_zero`).
   - Consequently **`Pr_A[co-NP^A ⊄ IP^A] = 1`** (`ccgh94_coNP_not_subset_IP_probOne`),
     **`Pr_A[IP^A ≠ PSPACE^A] = 1`** (`ccgh94_IP_neq_PSPACE_probOne`), both in constructive dyadic
     outer measure and in Mathlib's `cantorMeasure = Measure.infinitePi (fun _ => coin)`, with the
     Fortnow–Sipser (1988) existential separation (`exists_oracle_coNP_not_subset_IP_and_IP_neq_PSPACE`)
     as an immediate corollary.
2. **Flagship Theorem 2 — Formal Refutation of Bennett–Gill's Random Oracle Hypothesis:**
   - Defines `SatisfiesROH` (dyadic outer measure) and `SatisfiesROHMeasure` (Cantor measure)
     for any oracle-relativized assertion `Φ : Oracle → Prop`: `Φ emptyOracle ↔ Pr_A[Φ A] = 1`.
   - Proves unconditionally `¬ SatisfiesROH (fun A => InIPA A (L_ROH A))` (`roh_falsified_for_lROH`)
     as well as the class-level refutations `roh_falsified_by_coNP_subset_IP` and
     `roh_falsified_by_IP_eq_PSPACE` pairing our unconditional `Pr_A = 0` theorems with the
     unrelativized assertions `co-NP^{∅} ⊆ IP^{∅}` and `IP^{∅} = PSPACE^{∅}`.
   - Includes an explicit finite-domain univariate sum-check completeness/soundness witness
     (`finite_degree1_sumcheck_completeness_soundness`) illustrating the algebraic structure behind
     unrelativized interactive proofs that black-box random oracles obstruct.
3. **Flagship Theorem 3 — Query-Budget Sharpness, Block-Length Sharpness, & Kernel Witnesses:**
   - **Query-budget sharpness (`query_budget_sharpness_exp_queries`):** With `n * 2 ^ n` oracle
     queries, a deterministic `0`-round evaluator decides `L_ROH A (unary n)` with `0` error on
     ALL oracles `A`.
   - **Block-length sharpness (`block_length_sharpness`):** Contrasts the balanced CCGH94 choice
     `b = n` (both `Yes` and `No₁` mass `≥ 1 / 4`) against overly short blocks (`b = 1`: `Yes`
     mass is `1 / 2 ^ (2 ^ n)`) and overly long blocks (`b = 3 * n`: `No` mass is `≤ 2 ^ (-2 * n)`).
   - **Kernel-checked `decide` / `rfl` witnesses:** On `n = 2` (`4` blocks of `2` bits, `256`
     slice oracles), verifies exact counts (`81` `Yes`, `108` `No₁`, `3`-to-`1` preimages,
     `81 * 4 = 108 * 3 = 324`), verifies that EVERY deterministic `1`-block-query verifier on
     `n = 2` fails on at least `81` of the `256` oracles (`ccgh94_n2_one_query_verifiers_fail_decide`),
     and verifies Gödel-codec round-trip on concrete `OracleStmt` programs.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.CCGH94

open MeasureTheory
open scoped BigOperators

/-! ## Section 1: Flagship Theorem 1 — Measure-Zero Bad Set & Measure-1 Separation -/

/-- The complexity assertion `co-NP^A ⊆ IP^A` relative to oracle `A`. -/
def CoNPSubsetIP (A : Oracle) : Prop :=
  ∀ L : Lang, InCoNPA A L → InIPA A L

/-- The complexity assertion `IP^A = PSPACE^A` relative to oracle `A`. -/
def IPEqPSPACE (A : Oracle) : Prop :=
  ∀ L : Lang, InIPA A L ↔ InPSPACEA A L

/-- **Measure-Zero Bad Set (`IsDyadicNull`):** The set of all oracles `A` for which `L_ROH A`
belongs to `IP^A` has constructive dyadic outer measure zero, by countable union over all
`OracleIPVerifier`s. -/
theorem lROH_in_IPA_isDyadicNull : IsDyadicNull {A : Oracle | InIPA A (L_ROH A)} := by
  have heq : {A : Oracle | InIPA A (L_ROH A)} =
      ⋃ V : OracleIPVerifier, {A : Oracle | V.decides A (L_ROH A)} := by
    ext A
    simp [InIPA]
  rw [heq]
  exact isDyadicNull_iUnion (fun V : OracleIPVerifier => {A | V.decides A (L_ROH A)})
    single_verifier_decides_lROH_null

/-- **Measure-Zero Bad Set (Cantor Measure):** Under Mathlib's product probability measure
`cantorMeasure = Measure.infinitePi (fun _ => coin)`, `cantorMeasure {A | L_ROH A ∈ IP^A} = 0`. -/
theorem lROH_in_IPA_cantorMeasure_zero :
    cantorMeasure {A : Oracle | InIPA A (L_ROH A)} = 0 :=
  isDyadicNull_imp_cantorMeasure_zero lROH_in_IPA_isDyadicNull

/-- **Flagship Separation 1 (`Pr_A[co-NP^A ⊄ IP^A] = 1`):** Relative to a uniformly random oracle
`A`, `co-NP^A ⊄ IP^A` holds with probability `1` (constructive dyadic outer measure). -/
theorem ccgh94_coNP_not_subset_IP_probOne : ProbOne (fun A => ¬ CoNPSubsetIP A) := by
  apply isDyadicNull_mono _ lROH_in_IPA_isDyadicNull
  intro A hA
  simp only [Set.mem_ofPred_eq, not_not] at hA ⊢
  exact hA (L_ROH A) (lROH_in_coNPA A)

/-- **Flagship Separation 2 (`Pr_A[IP^A ≠ PSPACE^A] = 1`):** Relative to a uniformly random
oracle `A`, `IP^A ≠ PSPACE^A` holds with probability `1` (constructive dyadic outer measure). -/
theorem ccgh94_IP_neq_PSPACE_probOne : ProbOne (fun A => ¬ IPEqPSPACE A) := by
  apply isDyadicNull_mono _ lROH_in_IPA_isDyadicNull
  intro A hA
  simp only [Set.mem_ofPred_eq, not_not] at hA ⊢
  exact (hA (L_ROH A)).mpr (lROH_in_PSPACEA A)

/-- `CoNPSubsetIP` holds with probability `0` (`ProbZero`). -/
theorem coNPSubsetIP_probZero : ProbZero CoNPSubsetIP := by
  apply isDyadicNull_mono _ lROH_in_IPA_isDyadicNull
  intro A hA
  exact hA (L_ROH A) (lROH_in_coNPA A)

/-- `IPEqPSPACE` holds with probability `0` (`ProbZero`). -/
theorem ipEqPSPACE_probZero : ProbZero IPEqPSPACE := by
  apply isDyadicNull_mono _ lROH_in_IPA_isDyadicNull
  intro A hA
  exact (hA (L_ROH A)).mpr (lROH_in_PSPACEA A)

/-- **Flagship Theorem 1 (Full Measure-1 Random-Oracle Separation Bundle):**
Unites unconditional `L_ROH(A) ∈ co-NP^A ∩ PSPACE^A`, constructive dyadic nullity and
`cantorMeasure = 0` of `{A | L_ROH A ∈ IP^A}`, probability-`1` and `cantorMeasure = 1` (and
`∀ᵐ A ∂cantorMeasure`) separations `co-NP^A ⊄ IP^A` and `IP^A ≠ PSPACE^A`. -/
theorem ccgh94_measure_one_separations :
    (∀ A : Oracle, InCoNPA A (L_ROH A) ∧ InPSPACEA A (L_ROH A)) ∧
    IsDyadicNull {A : Oracle | InIPA A (L_ROH A)} ∧
    cantorMeasure {A : Oracle | InIPA A (L_ROH A)} = 0 ∧
    ProbOne (fun A => ¬ CoNPSubsetIP A) ∧
    cantorMeasure {A : Oracle | ¬ CoNPSubsetIP A} = 1 ∧
    (∀ᵐ A ∂cantorMeasure, ∃ L : Lang, InCoNPA A L ∧ ¬ InIPA A L) ∧
    ProbOne (fun A => ¬ IPEqPSPACE A) ∧
    cantorMeasure {A : Oracle | ¬ IPEqPSPACE A} = 1 ∧
    (∀ᵐ A ∂cantorMeasure, ∃ L : Lang, InPSPACEA A L ∧ ¬ InIPA A L) := by
  have hae_lROH : ∀ᵐ A ∂cantorMeasure, ¬ InIPA A (L_ROH A) :=
    probOne_imp_ae (by
      unfold ProbOne
      simpa using lROH_in_IPA_isDyadicNull)
  refine ⟨fun A => ⟨lROH_in_coNPA A, lROH_in_PSPACEA A⟩,
    lROH_in_IPA_isDyadicNull,
    lROH_in_IPA_cantorMeasure_zero,
    ccgh94_coNP_not_subset_IP_probOne,
    probOne_imp_cantorMeasure_one ccgh94_coNP_not_subset_IP_probOne,
    hae_lROH.mono (fun A hA => ⟨L_ROH A, lROH_in_coNPA A, hA⟩),
    ccgh94_IP_neq_PSPACE_probOne,
    probOne_imp_cantorMeasure_one ccgh94_IP_neq_PSPACE_probOne,
    hae_lROH.mono (fun A hA => ⟨L_ROH A, lROH_in_PSPACEA A, hA⟩)⟩

/-- **Existential Corollary (Fortnow–Sipser 1988):** There exists an oracle `A` relative to which
`co-NP^A ⊄ IP^A` and `IP^A ≠ PSPACE^A`. -/
theorem exists_oracle_coNP_not_subset_IP_and_IP_neq_PSPACE :
    ∃ A : Oracle, (∃ L : Lang, InCoNPA A L ∧ ¬ InIPA A L) ∧
      (∃ L : Lang, InPSPACEA A L ∧ ¬ InIPA A L) := by
  have h1 : ProbOne (fun A => ¬ InIPA A (L_ROH A)) := by
    unfold ProbOne
    simpa using lROH_in_IPA_isDyadicNull
  obtain ⟨A, hA⟩ := probOne_imp_exists h1
  exact ⟨A, ⟨L_ROH A, lROH_in_coNPA A, hA⟩, ⟨L_ROH A, lROH_in_PSPACEA A, hA⟩⟩

/-! ## Section 2: Flagship Theorem 2 — Formal Refutation of the Random Oracle Hypothesis -/

/-- Formal Bennett–Gill (1981) **Random Oracle Hypothesis** (`ROH`) predicate for an
oracle-relativized complexity assertion `Φ : Oracle → Prop` (constructive dyadic measure form):
`Φ` holds unrelativized (`emptyOracle`) iff `Φ` holds with probability `1` relative to a random
oracle. -/
def SatisfiesROH (Φ : Oracle → Prop) : Prop :=
  Φ emptyOracle ↔ ProbOne Φ

/-- Measure-theoretic Bennett–Gill **Random Oracle Hypothesis** predicate using Mathlib's
`cantorMeasure`: `Φ emptyOracle ↔ cantorMeasure {A | Φ A} = 1`. -/
def SatisfiesROHMeasure (Φ : Oracle → Prop) : Prop :=
  Φ emptyOracle ↔ cantorMeasure {A | Φ A} = 1

/-- **Unconditional ROH Falsification on the Concrete Test Language `L_ROH`:**
`L_ROH emptyOracle ∈ IP^{emptyOracle}` holds unconditionally, whereas `L_ROH A ∈ IP^A` has
probability `0`, falsifying both `SatisfiesROH` and `SatisfiesROHMeasure`. -/
theorem roh_falsified_for_lROH :
    ¬ SatisfiesROH (fun A => InIPA A (L_ROH A)) ∧
    ¬ SatisfiesROHMeasure (fun A => InIPA A (L_ROH A)) := by
  constructor
  · intro hroh
    have h1 : ProbOne (fun A => InIPA A (L_ROH A)) := hroh.mp lROH_emptyOracle_in_IPA
    exact not_probOne_of_probZero lROH_in_IPA_isDyadicNull h1
  · intro hroh
    have h1 : cantorMeasure {A | InIPA A (L_ROH A)} = 1 := hroh.mp lROH_emptyOracle_in_IPA
    rw [lROH_in_IPA_cantorMeasure_zero] at h1
    exact zero_ne_one h1

/-- **Flagship Theorem 2a (Class-Level ROH Refutation via `co-NP ⊆ IP`):**
Given unrelativized `co-NP^{∅} ⊆ IP^{∅}` (Lund–Fortnow–Karloff–Nisan 1990), the Random Oracle
Hypothesis fails for the oracle-independent complexity class assertion `CoNPSubsetIP`, in both
the constructive dyadic outer-measure formulation and Mathlib's `cantorMeasure` formulation. -/
theorem roh_falsified_by_coNP_subset_IP (hunrel : CoNPSubsetIP emptyOracle) :
    ¬ SatisfiesROH CoNPSubsetIP ∧ ¬ SatisfiesROHMeasure CoNPSubsetIP := by
  constructor
  · intro hroh
    exact not_probOne_of_probZero coNPSubsetIP_probZero (hroh.mp hunrel)
  · intro hroh
    have h1 : cantorMeasure {A | CoNPSubsetIP A} = 1 := hroh.mp hunrel
    have h0 : cantorMeasure {A | CoNPSubsetIP A} = 0 :=
      isDyadicNull_imp_cantorMeasure_zero coNPSubsetIP_probZero
    rw [h0] at h1
    exact zero_ne_one h1

/-- **Flagship Theorem 2b (Class-Level ROH Refutation via `IP = PSPACE`):**
Given unrelativized `IP^{∅} = PSPACE^{∅}` (Shamir 1992), the Random Oracle Hypothesis fails for
the oracle-independent complexity class assertion `IPEqPSPACE`, in both the constructive dyadic
outer-measure formulation and Mathlib's `cantorMeasure` formulation. -/
theorem roh_falsified_by_IP_eq_PSPACE (hunrel : IPEqPSPACE emptyOracle) :
    ¬ SatisfiesROH IPEqPSPACE ∧ ¬ SatisfiesROHMeasure IPEqPSPACE := by
  constructor
  · intro hroh
    exact not_probOne_of_probZero ipEqPSPACE_probZero (hroh.mp hunrel)
  · intro hroh
    have h1 : cantorMeasure {A | IPEqPSPACE A} = 1 := hroh.mp hunrel
    have h0 : cantorMeasure {A | IPEqPSPACE A} = 0 :=
      isDyadicNull_imp_cantorMeasure_zero ipEqPSPACE_probZero
    rw [h0] at h1
    exact zero_ne_one h1

/-- Evaluates a univariate linear (degree-`≤ 1`) polynomial `c₀ + c₁ * r` over `ℚ`. -/
def evalLinearRat (c₀ c₁ r : Rat) : Rat := c₀ + c₁ * r

/-- **Algebraic Contrast (1-Round Linear Sum-Check Completeness & Soundness):**
Illustrating why unrelativized `co-NP ⊆ IP` succeeds via arithmetization while black-box oracles
fail: for any linear function `f(x) = a₀ + a₁ * x` over `ℚ` and challenge set `Fin S` (`S ≥ 3`):
- **Completeness (`100%`):** Sending the honest coefficients `(a₀, a₁)` passes the sum-check
  `g(0) + g(1) = f(0) + f(1)` and matches `f(r)` on all `S` challenges.
- **Soundness (`≤ 1 / S`):** Any distinct cheating linear polynomial `(b₀, b₁) ≠ (a₀, a₁)`
  whose Boolean sum `b₀ + (b₀ + b₁)` differs from `a₀ + (a₀ + a₁)` can agree with `f(r)` on at
  most `1` challenge `r ∈ Fin S`! -/
theorem finite_degree1_sumcheck_completeness_soundness (a₀ a₁ : Rat) (S : Nat) :
    (evalLinearRat a₀ a₁ 0 + evalLinearRat a₀ a₁ 1 = 2 * a₀ + a₁ ∧
      ∀ r : Fin S, evalLinearRat a₀ a₁ (r.val : Rat) = evalLinearRat a₀ a₁ (r.val : Rat)) ∧
    (∀ b₀ b₁ : Rat, (b₀ ≠ a₀ ∨ b₁ ≠ a₁) →
      ((Finset.univ : Finset (Fin S)).filter
        (fun r => evalLinearRat b₀ b₁ (r.val : Rat) = evalLinearRat a₀ a₁ (r.val : Rat))).card ≤ 1) := by
  refine ⟨⟨by unfold evalLinearRat; ring, fun _ => rfl⟩, ?_⟩
  intro b₀ b₁ hne
  apply Finset.card_le_one.mpr
  intro r₁ hr₁ r₂ hr₂
  have h1 : b₀ + b₁ * (r₁.val : Rat) = a₀ + a₁ * (r₁.val : Rat) := by
    simpa [evalLinearRat] using (Finset.mem_filter.mp hr₁).2
  have h2 : b₀ + b₁ * (r₂.val : Rat) = a₀ + a₁ * (r₂.val : Rat) := by
    simpa [evalLinearRat] using (Finset.mem_filter.mp hr₂).2
  have hdiff : (b₁ - a₁) * ((r₁.val : Rat) - (r₂.val : Rat)) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hslope | hr
  · exfalso
    have hb1 : b₁ = a₁ := sub_eq_zero.mp hslope
    have hb0 : b₀ = a₀ := by rw [hb1] at h1; linarith
    rcases hne with h | h
    · exact h hb0
    · exact h hb1
  · have hreq : (r₁.val : Rat) = (r₂.val : Rat) := sub_eq_zero.mp hr
    have hnat : r₁.val = r₂.val := by exact_mod_cast hreq
    exact Fin.ext hnat

/-! ## Section 3: Flagship Theorem 3 — Query-Budget Sharpness, Block-Length Sharpness, & `decide` -/

/-- Exact `0`-round deterministic oracle evaluator for `L_ROH A (unary n)` returning both the
Boolean decision and the exact list of `n * 2 ^ n` oracle addresses queried. -/
def evalSliceExact (A : Oracle) (n : Nat) : Bool × List Nat :=
  let coords := (List.range (2 ^ n)).flatMap fun y =>
    (List.range n).map fun i => sliceBit n y i
  (hasNoZeroBlock A n n, coords)

/-- **Query-Budget Sharpness:** With `n * 2 ^ n` oracle queries (exponential in `n`), the
`0`-round deterministic evaluator `evalSliceExact` decides `L_ROH A (unary n)` with zero error
on EVERY oracle `A`, and our compiled `PSPACE^A` machine decides `L_ROH A` on all words for
every oracle `A`. -/
theorem query_budget_sharpness_exp_queries :
    (∀ (A : Oracle) (n : Nat), 1 ≤ n →
      (evalSliceExact A n).1 = L_ROH A (unary n) ∧
      (evalSliceExact A n).2.length = n * 2 ^ n) ∧
    (∀ A : Oracle, InPSPACEA A (L_ROH A)) := by
  refine ⟨fun A n hn => ⟨(lROH_unary A hn).symm, ?_⟩, lROH_in_PSPACEA⟩
  simp only [evalSliceExact, List.length_flatMap, List.map_map, Function.comp_def,
    List.length_map, List.length_range]
  have hconst : (List.range (2 ^ n)).map (fun _ => n) = List.replicate (2 ^ n) n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hconst, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Generalized slice assignments with `2 ^ n` blocks of length `b` bits each. -/
abbrev SliceAssignParam (n b : Nat) := Fin (2 ^ n) → Fin (2 ^ b)

/-- `Yes` slices (zero empty blocks) for parameterized block length `b`. -/
def yesSlicesParam (n b : Nat) : Finset (SliceAssignParam n b) :=
  Finset.univ.filter (fun σ => ∀ y : Fin (2 ^ n), (σ y).val ≠ 0)

/-- Exact cardinality of `yesSlicesParam n b`: `(2 ^ b - 1) ^ (2 ^ n)`. -/
theorem card_yesSlicesParam (n b : Nat) :
    (yesSlicesParam n b).card = (2 ^ b - 1) ^ (2 ^ n) := by
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  let f : (Fin (2 ^ n) → Fin (2 ^ b - 1)) → SliceAssignParam n b :=
    fun g y => ⟨(g y).val + 1, by omega⟩
  have hinj : Function.Injective f := by
    intro g₁ g₂ h
    funext y
    have hy := congrArg (fun k => (k y).val) h
    dsimp [f] at hy
    exact Fin.ext (by omega)
  have himg : Finset.univ.image f = yesSlicesParam n b := by
    ext σ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, yesSlicesParam, Finset.mem_filter]
    constructor
    · rintro ⟨g, rfl⟩ y; dsimp [f]; omega
    · intro hnz
      refine ⟨fun y => ⟨(σ y).val - 1, by have := (σ y).isLt; have := hnz y; omega⟩, ?_⟩
      funext y
      have := hnz y
      exact Fin.ext (by dsimp [f]; omega)
  rw [← himg, Finset.card_image_of_injective _ hinj]
  simp

/-- Elementary natural-number Bernoulli difference bound: for `a ≥ 1` and any `k`,
`a ^ k - (a - 1) ^ k ≤ k * a ^ (k - 1)`. -/
theorem pow_sub_pred_pow_le {a : Nat} (ha : 1 ≤ a) (k : Nat) :
    a ^ k - (a - 1) ^ k ≤ k * a ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp; omega
    | succ r =>
      have h1 : (a - 1) ^ (r + 1) ≤ a ^ (r + 1) := Nat.pow_le_pow_left (Nat.sub_le a 1) _
      have h2 : a ^ (r + 2) - (a - 1) ^ (r + 2) =
          (a - 1) * (a ^ (r + 1) - (a - 1) ^ (r + 1)) + a ^ (r + 1) := by
        have hstep1 : a ^ (r + 2) = (a - 1) * a ^ (r + 1) + a ^ (r + 1) := by
          rw [pow_succ']
          have hsub : (a - 1) + 1 = a := by omega
          calc a * a ^ (r + 1) = ((a - 1) + 1) * a ^ (r + 1) := by rw [hsub]
            _ = (a - 1) * a ^ (r + 1) + a ^ (r + 1) := by ring
        have hstep2 : (a - 1) ^ (r + 2) = (a - 1) * (a - 1) ^ (r + 1) := by rw [pow_succ']
        have hmul : (a - 1) * (a - 1) ^ (r + 1) ≤ (a - 1) * a ^ (r + 1) :=
          Nat.mul_le_mul_left _ h1
        rw [hstep1, hstep2, Nat.mul_sub]
        omega
      rw [h2]
      have hsub_r : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      have hsub_r2 : r + 2 - 1 = r + 1 := Nat.add_sub_cancel (r + 1) 1
      rw [hsub_r] at ih
      rw [hsub_r2]
      have hmul_ih : (a - 1) * (a ^ (r + 1) - (a - 1) ^ (r + 1)) ≤
          a * ((r + 1) * a ^ r) := by
        calc (a - 1) * (a ^ (r + 1) - (a - 1) ^ (r + 1))
            ≤ a * (a ^ (r + 1) - (a - 1) ^ (r + 1)) := Nat.mul_le_mul_right _ (Nat.sub_le a 1)
          _ ≤ a * ((r + 1) * a ^ r) := Nat.mul_le_mul_left a ih
      have hpow_r : a * ((r + 1) * a ^ r) = (r + 1) * a ^ (r + 1) := by
        rw [pow_succ']; ring
      have hfinal : (r + 1) * a ^ (r + 1) + a ^ (r + 1) = (r + 1 + 1) * a ^ (r + 1) := by ring
      omega

/-- **Block-Length Sharpness Theorem:** Contrasts the balanced CCGH94 choice `b = n` against
overly short (`b = 1`) and overly long (`b = 3 * n`) block lengths:
1. **Balanced `b = n` (`n ≥ 1`):** BOTH `Yes` mass and `No₁` mass are at least `1 / 4` of all
   `(2 ^ n) ^ (2 ^ n)` slice oracles (`4 * |Yes| ≥ N` and `4 * |No₁| ≥ N`).
2. **Overly short `b = 1`:** Only `1` of the `2 ^ (2 ^ n)` slice oracles is a `Yes` instance
   (`Yes` mass vanishes doubly-exponentially as `2 ^ (-(2 ^ n))`).
3. **Overly long `b = 3 * n` (`n ≥ 1`):** The `No` fraction is at most `2 ^ (-2 * n)`
   (`2 ^ (2 * n) * |No| ≤ (2 ^ (3 * n)) ^ (2 ^ n)`). -/
theorem block_length_sharpness (n : Nat) (hn : 1 ≤ n) :
    let M := 2 ^ n
    (M ^ M ≤ 4 * (yesSlices M).card ∧ M ^ M ≤ 4 * (uniqueZeroSlices M).card) ∧
    (yesSlicesParam n 1).card = 1 ∧
    (2 ^ (2 * n) * ((2 ^ (3 * n)) ^ (2 ^ n) - (yesSlicesParam n (3 * n)).card) ≤
      (2 ^ (3 * n)) ^ (2 ^ n)) := by
  have hM2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [card_yesSlices (by omega)]
    exact pow_le_four_mul_pred_pow hM2
  · rw [card_uniqueZeroSlices hM2]
    have h1 := pow_le_four_mul_pred_pow hM2
    have hpow : (2 ^ n - 1) ^ (2 ^ n) = (2 ^ n - 1) * (2 ^ n - 1) ^ (2 ^ n - 1) := by
      have hM1 : 2 ^ n = (2 ^ n - 1) + 1 := by omega
      nth_rw 2 [hM1]; rw [pow_succ']
    have hle : (2 ^ n - 1) * (2 ^ n - 1) ^ (2 ^ n - 1) ≤ 2 ^ n * (2 ^ n - 1) ^ (2 ^ n - 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    omega
  · rw [card_yesSlicesParam n 1]
    simp
  · rw [card_yesSlicesParam n (3 * n)]
    have hbern := pow_sub_pred_pow_le (a := 2 ^ (3 * n)) Nat.one_le_two_pow (2 ^ n)
    have hmul := Nat.mul_le_mul_left (2 ^ (2 * n)) hbern
    have hpow_eq : 2 ^ (2 * n) * (2 ^ n * (2 ^ (3 * n)) ^ (2 ^ n - 1)) =
        (2 ^ (3 * n)) ^ (2 ^ n) := by
      have h23 : 2 ^ (2 * n) * 2 ^ n = 2 ^ (3 * n) := by
        rw [← pow_add]; congr 1; omega
      have hM1 : 2 ^ n = (2 ^ n - 1) + 1 := by omega
      calc 2 ^ (2 * n) * (2 ^ n * (2 ^ (3 * n)) ^ (2 ^ n - 1))
          = (2 ^ (2 * n) * 2 ^ n) * (2 ^ (3 * n)) ^ (2 ^ n - 1) := by ring
        _ = 2 ^ (3 * n) * (2 ^ (3 * n)) ^ (2 ^ n - 1) := by rw [h23]
        _ = (2 ^ (3 * n)) ^ ((2 ^ n - 1) + 1) := (pow_succ' _ _).symm
        _ = (2 ^ (3 * n)) ^ (2 ^ n) := by rw [← hM1]
    omega

/-! ### Concrete Kernel-Checked `decide` and `rfl` Witnesses (`n = 2`) -/

/-- Unrolled 4-way sum over `Fin 4` for shallow-depth kernel `decide` witnesses. -/
def sumFin4 (f : Fin 4 → Nat) : Nat := f 0 + f 1 + f 2 + f 3

/-- Unrolled 4-way conjunction over `Fin 4` for shallow-depth kernel `decide` witnesses. -/
def allFin4 (p : Fin 4 → Bool) : Bool := p 0 && p 1 && p 2 && p 3

/-- Counts how many of the `4 ^ 4 = 256` slice assignments `(a, b, c, d)` at `n = 2` satisfy `p`. -/
def countSlicesN2 (p : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool) : Nat :=
  sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d =>
    if p a b c d then 1 else 0

/-- `Yes` predicate on `n = 2` slice 4-tuples (all `4` blocks nonzero). -/
def isYesN2 (a b c d : Fin 4) : Bool :=
  (a.val != 0) && (b.val != 0) && (c.val != 0) && (d.val != 0)

/-- `No₁` predicate on `n = 2` slice 4-tuples (exact count of zero blocks equals `1`). -/
def isNo1N2 (a b c d : Fin 4) : Bool :=
  let z := (if a.val == 0 then 1 else 0) + (if b.val == 0 then 1 else 0) +
    (if c.val == 0 then 1 else 0) + (if d.val == 0 then 1 else 0)
  z == 1

/-- Extracts block `y : Fin 4` from an `n = 2` slice 4-tuple. -/
def getBlockN2 (a b c d y : Fin 4) : Fin 4 :=
  match y.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Checks whether planting `0` at block `y` in `(a, b, c, d)` equals `(t0, t1, t2, t3)`. -/
def plantEqN2 (a b c d y t0 t1 t2 t3 : Fin 4) : Bool :=
  match y.val with
  | 0 => (0 == t0) && (b == t1) && (c == t2) && (d == t3)
  | 1 => (a == t0) && (0 == t1) && (c == t2) && (d == t3)
  | 2 => (a == t0) && (b == t1) && (0 == t2) && (d == t3)
  | _ => (a == t0) && (b == t1) && (c == t2) && (0 == t3)

/-- Number of `n = 2` slices on which a deterministic `1`-block-query verifier (querying block
`y₀ : Fin 4` and answering according to 4-bit truth-table mask `mask < 16`) makes an error. -/
def oneQueryErrCountN2 (y₀ : Fin 4) (mask : Nat) : Nat :=
  countSlicesN2 fun a b c d =>
    let v := (getBlockN2 a b c d y₀).val
    let pred := Nat.testBit mask v
    pred != isYesN2 a b c d

/-- **Kernel-Checked `decide` Witness 1 (`n = 2` Exact Bipartite Counts & `3`-to-`1` Preimages):**
Verifies directly by kernel computation over all `256` slice oracles at `n = 2` that:
- total slices = `256`,
- `|Yes| = 81 = 3 ^ 4`,
- `|No₁| = 108 = 4 * 3 ^ 3`,
- `81 * 4 = 108 * 3 = 324`, and
- every single one of the `108` `No₁` slices has **exact** preimage multiplicity `3` from
  `Yes × Fin 4` under single-block zero planting! -/
theorem ccgh94_n2_bipartite_counts_decide :
    countSlicesN2 (fun _ _ _ _ => true) = 256 ∧
    countSlicesN2 isYesN2 = 81 ∧
    countSlicesN2 isNo1N2 = 108 ∧
    countSlicesN2 isYesN2 * 4 = countSlicesN2 isNo1N2 * 3 ∧
    (allFin4 fun t0 => allFin4 fun t1 => allFin4 fun t2 => allFin4 fun t3 =>
      if isNo1N2 t0 t1 t2 t3 then
        (sumFin4 fun y =>
          countSlicesN2 fun a b c d => isYesN2 a b c d && plantEqN2 a b c d y t0 t1 t2 t3) == 3
      else true) = true := by
  decide

/-- Exact `Finset` specialization of `card_yesSlices`, `card_uniqueZeroSlices`, and
`yes_no1_double_count` at `M = 4` (`n = 2`). -/
theorem ccgh94_n2_finset_exact_counts :
    (yesSlices 4).card = 81 ∧
    (uniqueZeroSlices 4).card = 108 ∧
    (yesSlices 4).card * 4 = 324 ∧
    (uniqueZeroSlices 4).card * 3 = 324 := by
  have hY : (yesSlices 4).card = 81 := by rw [card_yesSlices (by decide)]; decide
  have hN : (uniqueZeroSlices 4).card = 108 := by rw [card_uniqueZeroSlices (by decide)]; decide
  omega

/-- **Kernel-Checked `decide` Witness 2 (Exhaustive `1`-Query Verifier Failure Lower Bound at
`n = 2`):** Every one of the `4 * 16 = 64` deterministic `1`-block-query verifiers at `n = 2`
fails on at least `81` of the `256` slice oracles (matching the exact `3 ^ 4 = 81` bound). -/
theorem ccgh94_n2_one_query_verifiers_fail_decide :
    (allFin4 fun y₀ =>
      (List.range 16).all fun mask => decide (81 ≤ oneQueryErrCountN2 y₀ mask)) = true := by
  decide

/-- **Kernel-Checked `rfl` & Round-Trip Witness 3:**
Verifies concrete `rfl` evaluation of `encodePolyBound ⟨20, 1⟩ = 421`, `wordBits (unary 4) = 15`,
`sliceBit 2 3 1 = 171`, `evalSliceExact emptyOracle 2 = (false, ...)`, and Gödel round-trips for
`PolyBound` and `lROHCoNPStmt`. -/
theorem ccgh94_stmt_codec_roundtrip_rfl :
    encodePolyBound ⟨20, 1⟩ = 421 ∧
    wordBits (unary 4) = 15 ∧
    sliceBit 2 3 1 = 171 ∧
    (evalSliceExact emptyOracle 2).1 = false ∧
    decodePolyBound (encodePolyBound ⟨20, 1⟩) = ⟨20, 1⟩ ∧
    decodeStmt (encodeStmt lROHCoNPStmt) = lROHCoNPStmt :=
  ⟨rfl, rfl, rfl, rfl, decodePolyBound_encodePolyBound ⟨20, 1⟩, decodeStmt_encodeStmt lROHCoNPStmt⟩

end PNP.CCGH94
