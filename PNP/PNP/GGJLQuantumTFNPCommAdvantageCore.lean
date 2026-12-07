/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BCW98QuantumQueryToCommSimCore
import PNP.STV01ReedSolomonListDecodingCore
import PNP.TFNPCommClassesAndLiftingCore

/-!
# Göös–Gur–Jain–Li (2025): Bipartite Null Codeword (`BiNC`), List-Recoverable RS Codes, & `Q^{SMP}`

This module formalizes the mathematical core of Mika Göös, Tom Gur, Siddhartha Jain, and Jiawei Li,
*Quantum Communication Advantage in TFNP* (*STOC* 2025, `doi:10.1145/3717823.3718155`), adapting
the *NullCodeword* framework of Takashi Yamakawa and Mark Zhandry (*Verifiable quantum advantage
without structure*, *J. ACM* / *FOCS* 2022) to total two-party communication search problems
(`TFNP^{cc}`).

Prior-art attribution: complements white-box `TFNP` formalizations in
`https://github.com/cslib-community/cslib-frontier` (`TFNP/*`) and
`https://github.com/google-deepmind/formal-papers` (`PPAD.lean`).

## Main contents

1. **Reed–Solomon `BiNC` and choice-free counting totality (`Section 1`):**
   - Represents degree-`≤ d` Reed–Solomon polynomials constructively over `ZMod q` via
     coefficient tuples `c : Fin (d + 1) → ZMod q` (`coeffsToPoly`, `coeffsEval`), bridged
     to `PNP.STV01ReedSolomonListDecodingCore.rs_distinct_agree_le`.
   - Proves the exact evaluation fiber bijection `coeffsEvalFiberEquiv` and fiber count
     `card_coeffs_eval_eq`, yielding choice-free union-bound totality `biNC_union_bound_total`,
     the totalized `CommTFNPProblem` variants `biNCDenseProb` and `biNCTotalProb`, and a
     pure-kernel `𝔽_5` `decide` witness `f5BiNC_decide_witness`.
2. **Folded Reed–Solomon evaluation and combinatorial list-recovery (`Section 2`):**
   - Defines folded RS block evaluation `foldedEval` and proves MDS complementarity
     `rsAgreeComplement_ge`, unique list-recovery `rs_list_recovery_unique`, and the
     unconditional Cauchy–Schwarz Johnson list-recovery bound `rs_list_recovery_johnson_bound`
     using `PNP.STV01ReedSolomonListDecodingCore.nat_sq_sum_le_card_mul_sum_sq`.
3. **`QSMPProtocol`, Walsh–Hadamard unitarity, SWAP test, & 1-way exponential lower bounds (`Section 3`):**
   - Defines quantum simultaneous message passing (`QSMPProtocol`) over
     `PNP.BCW98QuantumQueryToCommSimCore` (`QState`, `OrthOp`, `normSq`, `qInner`), proving
     normalization (`qsmp_total_prob_eq_one`), inductive `n`-qubit real Walsh–Hadamard unitarity
     (`walshOp`), exact SWAP-test probability (`qsmp_swap_test_prob_false`), an unconditional
     `Ω(q)` 1-way deterministic communication lower bound (`biNC_detOneWay_exp_lb`) on `BiNC`
     inputs of size `Θ(q)` bits, and a `2^n`-bit equality fooling-set lower bound.
4. **Full STOC 2025 separation interface and honest scope (`Section 4`):**
   - Connects `PNP.CommunicationComplexityClassesCore.PubRandProtocol` (`HasBPPCost`) to
     per-coin monochromatic rectangle partitions, summarizes the unconditional core in
     `ggjl_bipartite_null_codeword_core`, and isolates the full 2-way `BPP^{cc}` folded-RS
     indistinguishability claim in an explicit hypothesis structure
     `GGJLFullBiNCAdvantageHypothesis`.

## Honest scope notes

- Sections 1–3 prove unconditionally (using only standard Lean assumptions) the Reed–Solomon `BiNC`
  totality theorems, the `𝔽_5` kernel witness, the Johnson list-recovery theorem, `QSMPProtocol`
  normalization, `n`-qubit Walsh–Hadamard unitarity, the exact SWAP-test probability formula,
  the `Ω(q)` 1-way deterministic lower bound on `BiNC`, and the `2^n`-bit 2-way deterministic
  lower bound on equality.
- In any `CommTFNPProblem` on product domain `X × Y`, Alice can send `x` classically in
  `⌈log₂ |X|⌉` bits, so an exponential `poly(n)`-qubit `Q^{SMP}` vs `2^{n^{Ω(1)}}`-bit `BPP^{cc}`
  gap strictly requires classical input tables of size `2^{n^{Ω(1)}}` bits (e.g. `q ≥ 2^n`).
- The full 2-way public-coin `BPP^{cc}` lower bound `2^{n^{Ω(1)}}` for folded-RS `BiNC` and the
  end-to-end Yamakawa–Zhandry `QFT` list-recovery acceptance analysis for general random oracles
  are packaged explicitly in `GGJLFullBiNCAdvantageHypothesis`.
-/

set_option autoImplicit false

namespace PNP.GGJLQuantumTFNPCommAdvantageCore

open PNP.BCW98QuantumQueryToCommSimCore
open PNP.STV01ReedSolomonListDecodingCore
open PNP.TFNPCommClassesAndLiftingCore
open PNP.DeterministicQueryLiftingCore
open PNP.CommunicationComplexityClassesCore

/-! ## Section 1: Reed–Solomon Coefficients over `ZMod q` & Bipartite Null Codeword (`BiNC`) -/

/-- Direct coefficient-tuple evaluation of a degree-`≤ d` polynomial at `α : F`. -/
def coeffsEval {F : Type*} [Semiring F] (d : Nat) (c : Fin (d + 1) → F) (α : F) : F :=
  ∑ k : Fin (d + 1), c k * α ^ k.val

/-- Univariate polynomial in `Polynomial F` built from coefficient tuple `c : Fin (d + 1) → F`. -/
noncomputable def coeffsToPoly {F : Type*} [Semiring F] (d : Nat) (c : Fin (d + 1) → F) :
    Polynomial F :=
  ∑ k : Fin (d + 1), Polynomial.monomial k.val (c k)

/-- Evaluating `coeffsToPoly d c` at `α` agrees with `coeffsEval d c α`. -/
theorem coeffsToPoly_eval {F : Type*} [Semiring F] (d : Nat) (c : Fin (d + 1) → F) (α : F) :
    (coeffsToPoly d c).eval α = coeffsEval d c α := by
  dsimp only [coeffsToPoly, coeffsEval]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Polynomial.eval_monomial

/-- Coefficient `j` of `coeffsToPoly d c` equals `c ⟨j, _⟩` when `j ≤ d`, and `0` otherwise. -/
theorem coeffsToPoly_coeff {F : Type*} [Semiring F] (d : Nat) (c : Fin (d + 1) → F) (j : Nat) :
    (coeffsToPoly d c).coeff j =
      if hj : j ≤ d then c ⟨j, Nat.lt_succ_of_le hj⟩ else 0 := by
  dsimp only [coeffsToPoly]
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ d
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
    · simp
    · intro k _ hne
      have hkne : k.val ≠ j := fun h => hne (Fin.ext h)
      simp [Polynomial.coeff_monomial, hkne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hkne : k.val ≠ j := by have := k.isLt; omega
    simp [Polynomial.coeff_monomial, hkne]

/-- Every `coeffsToPoly d c` has `natDegree ≤ d`. -/
theorem coeffsToPoly_natDegree_le {F : Type*} [Semiring F] (d : Nat) (c : Fin (d + 1) → F) :
    (coeffsToPoly d c).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeffsToPoly_coeff]
  have hnot : ¬ n ≤ d := by omega
  simp [hnot]

/-- `coeffsToPoly d` is injective on coefficient tuples `Fin (d + 1) → F`. -/
theorem coeffsToPoly_injective {F : Type*} [Semiring F] (d : Nat) :
    Function.Injective (coeffsToPoly (F := F) d) := by
  intro c₁ c₂ heq
  funext k
  have hk := congrArg (fun p : Polynomial F => p.coeff k.val) heq
  rw [coeffsToPoly_coeff, coeffsToPoly_coeff] at hk
  have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
  simpa [hk_le] using hk

/-- Distinct coefficient tuples of degree `≤ d` agree on at most `d` evaluation points of `S`. -/
theorem coeffsEval_distinct_agree_le {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {d : Nat} {c₁ c₂ : Fin (d + 1) → F} (hne : c₁ ≠ c₂) :
    (S.filter fun α => coeffsEval d c₁ α = coeffsEval d c₂ α).card ≤ d := by
  have hp : coeffsToPoly d c₁ ≠ coeffsToPoly d c₂ :=
    fun h => hne (coeffsToPoly_injective d h)
  have hle := rs_distinct_agree_le S (coeffsToPoly_natDegree_le d c₁)
    (coeffsToPoly_natDegree_le d c₂) hp
  refine le_trans (Finset.card_le_card ?_) hle
  intro α hα
  simp only [Finset.mem_filter, coeffsToPoly_eval] at hα ⊢
  exact hα

/-- Splitting `coeffsEval d c α` into the constant term `c 0` and the higher-degree tail sum. -/
theorem coeffsEval_eq_add_tail {F : Type*} [Semiring F] (d : Nat) (c : Fin (d + 1) → F)
    (α : F) :
    coeffsEval d c α = c 0 + ∑ k : Fin d, c k.succ * α ^ (k.val + 1) := by
  dsimp only [coeffsEval]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]

/-- Explicit bijection between degree-`≤ d` coefficient tuples evaluating to `z` at `α` and
higher-order tail tuples `Fin d → F`. -/
def coeffsEvalFiberEquiv {F : Type*} [CommRing F] (d : Nat) (α z : F) :
    {c : Fin (d + 1) → F // coeffsEval d c α = z} ≃ (Fin d → F) where
  toFun p k := p.1 k.succ
  invFun tail :=
    ⟨Fin.cons (z - ∑ k : Fin d, tail k * α ^ (k.val + 1)) tail, by
      rw [coeffsEval_eq_add_tail]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel z _⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun k => by simp) i
    have hp : p.1 0 + ∑ k : Fin d, p.1 k.succ * α ^ (k.val + 1) = z := by
      simpa only [coeffsEval_eq_add_tail] using p.2
    simp only [Fin.cons_zero]
    exact (eq_sub_of_add_eq hp).symm
  right_inv tail := by
    funext k
    simp

/-- For any evaluation point `α : ZMod q` and target value `z : ZMod q`, exactly `q ^ d`
degree-`≤ d` polynomials evaluate to `z` at `α`. -/
theorem card_coeffs_eval_eq {q : Nat} [NeZero q] (d : Nat) (α z : ZMod q) :
    (Finset.univ.filter fun c : Fin (d + 1) → ZMod q => coeffsEval d c α = z).card =
      q ^ d := by
  rw [← Fintype.card_subtype]
  calc
    Fintype.card {c : Fin (d + 1) → ZMod q // coeffsEval d c α = z}
        = Fintype.card (Fin d → ZMod q) :=
      Fintype.card_congr (coeffsEvalFiberEquiv d α z)
    _ = (Fintype.card (ZMod q)) ^ d := by simp [Fintype.card_fin]
    _ = q ^ d := by rw [ZMod.card q]

/-- For any evaluation point `α : ZMod q` and forbidden subset `B : Finset (ZMod q)`,
exactly `B.card * q ^ d` degree-`≤ d` polynomials map `α` into `B`. -/
theorem card_coeffs_eval_mem {q : Nat} [NeZero q] (d : Nat) (α : ZMod q)
    (B : Finset (ZMod q)) :
    (Finset.univ.filter fun c : Fin (d + 1) → ZMod q => coeffsEval d c α ∈ B).card =
      B.card * q ^ d := by
  have hunion :
      (Finset.univ.filter fun c : Fin (d + 1) → ZMod q => coeffsEval d c α ∈ B) =
        B.biUnion fun z =>
          Finset.univ.filter fun c : Fin (d + 1) → ZMod q => coeffsEval d c α = z := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨coeffsEval d c α, h, rfl⟩, fun ⟨z, hz, heq⟩ => heq ▸ hz⟩
  rw [hunion, Finset.card_biUnion]
  · simp [card_coeffs_eval_eq d α]
  · intro z₁ _ z₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hne (hc₁.symm.trans hc₂)

/-- Parameters of a Reed–Solomon Bipartite Null Codeword (`BiNC`) instance over `ZMod q`. -/
structure BiNCParams where
  -- Prime modulus `q` of the underlying finite field `ZMod q`.
  q : Nat
  -- Witness that `q` is prime.
  hq : Nat.Prime q
  -- Number of evaluation blocks held by Alice.
  mA : Nat
  -- Number of evaluation blocks held by Bob.
  mB : Nat
  -- Maximum degree `d` of Reed–Solomon codewords.
  d : Nat
  -- Alice's evaluation points in `ZMod q`.
  evalA : Fin mA → ZMod q
  -- Bob's evaluation points in `ZMod q`.
  evalB : Fin mB → ZMod q

instance (P : BiNCParams) : NeZero P.q := ⟨P.hq.ne_zero⟩

/-- Set of field values rejected by a single coordinate null predicate `null : ZMod q → Bool`. -/
def badNullSet {q : Nat} [NeZero q] (null : ZMod q → Bool) : Finset (ZMod q) :=
  Finset.univ.filter fun z => null z = false

/-- Number of field values rejected by `null : ZMod q → Bool`. -/
def badNullCount {q : Nat} [NeZero q] (null : ZMod q → Bool) : Nat :=
  (badNullSet null).card

/-- Verification relation for Reed–Solomon `BiNC`: codeword `c` evaluates into every accepted
zero-set of Alice and Bob. -/
def biNCVerify (P : BiNCParams) (nullA : Fin P.mA → ZMod P.q → Bool)
    (nullB : Fin P.mB → ZMod P.q → Bool) (c : Fin (P.d + 1) → ZMod P.q) : Prop :=
  (∀ i : Fin P.mA, nullA i (coeffsEval P.d c (P.evalA i)) = true) ∧
  (∀ j : Fin P.mB, nullB j (coeffsEval P.d c (P.evalB j)) = true)

/-- Decidable instance for `biNCVerify`. -/
instance (P : BiNCParams) (nullA : Fin P.mA → ZMod P.q → Bool)
    (nullB : Fin P.mB → ZMod P.q → Bool) (c : Fin (P.d + 1) → ZMod P.q) :
    Decidable (biNCVerify P nullA nullB c) :=
  inferInstanceAs (Decidable
    ((∀ i : Fin P.mA, nullA i (coeffsEval P.d c (P.evalA i)) = true) ∧
     (∀ j : Fin P.mB, nullB j (coeffsEval P.d c (P.evalB j)) = true)))

/-- Choice-free counting proof of `BiNC` totality whenever the total number of forbidden symbol
evaluations across Alice's and Bob's blocks is strictly less than `P.q`. -/
theorem biNC_union_bound_total (P : BiNCParams) (nullA : Fin P.mA → ZMod P.q → Bool)
    (nullB : Fin P.mB → ZMod P.q → Bool)
    (hlt : (∑ i : Fin P.mA, badNullCount (nullA i)) +
      (∑ j : Fin P.mB, badNullCount (nullB j)) < P.q) :
    ∃ c : Fin (P.d + 1) → ZMod P.q, biNCVerify P nullA nullB c := by
  let badCoeffs : Finset (Fin (P.d + 1) → ZMod P.q) :=
    Finset.univ.filter fun c => ¬ biNCVerify P nullA nullB c
  let unionA : Finset (Fin (P.d + 1) → ZMod P.q) :=
    (Finset.univ : Finset (Fin P.mA)).biUnion fun i =>
      Finset.univ.filter fun c => coeffsEval P.d c (P.evalA i) ∈ badNullSet (nullA i)
  let unionB : Finset (Fin (P.d + 1) → ZMod P.q) :=
    (Finset.univ : Finset (Fin P.mB)).biUnion fun j =>
      Finset.univ.filter fun c => coeffsEval P.d c (P.evalB j) ∈ badNullSet (nullB j)
  have hsub : badCoeffs ⊆ unionA ∪ unionB := by
    intro c hc
    rw [Finset.mem_filter] at hc
    by_contra hnot
    apply hc.2
    refine ⟨fun i => ?_, fun j => ?_⟩
    · by_cases hi : nullA i (coeffsEval P.d c (P.evalA i)) = true
      · exact hi
      · exfalso
        apply hnot
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩)
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hi⟩⟩
    · by_cases hj : nullB j (coeffsEval P.d c (P.evalB j)) = true
      · exact hj
      · exfalso
        apply hnot
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩)
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hj⟩⟩
  have hcardA : unionA.card ≤ (∑ i : Fin P.mA, badNullCount (nullA i)) * P.q ^ P.d := by
    calc
      unionA.card
          ≤ ∑ i : Fin P.mA, (Finset.univ.filter fun c : Fin (P.d + 1) → ZMod P.q =>
              coeffsEval P.d c (P.evalA i) ∈ badNullSet (nullA i)).card :=
            Finset.card_biUnion_le
      _ = ∑ i : Fin P.mA, badNullCount (nullA i) * P.q ^ P.d := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact card_coeffs_eval_mem P.d (P.evalA i) (badNullSet (nullA i))
      _ = (∑ i : Fin P.mA, badNullCount (nullA i)) * P.q ^ P.d :=
            (Finset.sum_mul Finset.univ _ (P.q ^ P.d)).symm
  have hcardB : unionB.card ≤ (∑ j : Fin P.mB, badNullCount (nullB j)) * P.q ^ P.d := by
    calc
      unionB.card
          ≤ ∑ j : Fin P.mB, (Finset.univ.filter fun c : Fin (P.d + 1) → ZMod P.q =>
              coeffsEval P.d c (P.evalB j) ∈ badNullSet (nullB j)).card :=
            Finset.card_biUnion_le
      _ = ∑ j : Fin P.mB, badNullCount (nullB j) * P.q ^ P.d := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact card_coeffs_eval_mem P.d (P.evalB j) (badNullSet (nullB j))
      _ = (∑ j : Fin P.mB, badNullCount (nullB j)) * P.q ^ P.d :=
            (Finset.sum_mul Finset.univ _ (P.q ^ P.d)).symm
  have hbad_le : badCoeffs.card ≤
      ((∑ i : Fin P.mA, badNullCount (nullA i)) +
        ∑ j : Fin P.mB, badNullCount (nullB j)) * P.q ^ P.d := by
    calc
      badCoeffs.card ≤ (unionA ∪ unionB).card := Finset.card_le_card hsub
      _ ≤ unionA.card + unionB.card := Finset.card_union_le unionA unionB
      _ ≤ (∑ i : Fin P.mA, badNullCount (nullA i)) * P.q ^ P.d +
            (∑ j : Fin P.mB, badNullCount (nullB j)) * P.q ^ P.d := Nat.add_le_add hcardA hcardB
      _ = ((∑ i : Fin P.mA, badNullCount (nullA i)) +
            ∑ j : Fin P.mB, badNullCount (nullB j)) * P.q ^ P.d := by ring
  have hbad_lt : badCoeffs.card < (Finset.univ : Finset (Fin (P.d + 1) → ZMod P.q)).card := by
    have hcard_univ : (Finset.univ : Finset (Fin (P.d + 1) → ZMod P.q)).card = P.q ^ (P.d + 1) := by
      simp [ZMod.card, Fintype.card_fin]
    rw [hcard_univ, pow_succ']
    exact lt_of_le_of_lt hbad_le (Nat.mul_lt_mul_of_pos_right hlt (pow_pos P.hq.pos P.d))
  have hne : (Finset.univ \ badCoeffs).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub_u : Finset.univ ⊆ badCoeffs := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle_u := Finset.card_le_card hsub_u
    omega
  obtain ⟨c, hc⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_filter] at hc
  refine ⟨c, ?_⟩
  by_contra hno
  exact hc.2 ⟨Finset.mem_univ c, hno⟩

/-- Dense-block subtype `CommTFNPProblem` for `BiNC` where each of Alice's `mA` blocks rejects
at most `rA` values, each of Bob's `mB` blocks rejects at most `rB` values, and
`mA * rA + mB * rB < q`. -/
def biNCDenseProb (P : BiNCParams) (rA rB : Nat)
    (hr : P.mA * rA + P.mB * rB < P.q) : CommTFNPProblem where
  X := {nullA : Fin P.mA → ZMod P.q → Bool // ∀ i, badNullCount (nullA i) ≤ rA}
  Y := {nullB : Fin P.mB → ZMod P.q → Bool // ∀ j, badNullCount (nullB j) ≤ rB}
  Sol := Fin (P.d + 1) → ZMod P.q
  Verify x y c := biNCVerify P x.1 y.1 c
  total x y := by
    apply biNC_union_bound_total
    have hA : ∑ i : Fin P.mA, badNullCount (x.1 i) ≤ P.mA * rA := by
      calc
        ∑ i : Fin P.mA, badNullCount (x.1 i) ≤ ∑ _i : Fin P.mA, rA :=
          Finset.sum_le_sum fun i _ => x.2 i
        _ = P.mA * rA := by simp
    have hB : ∑ j : Fin P.mB, badNullCount (y.1 j) ≤ P.mB * rB := by
      calc
        ∑ j : Fin P.mB, badNullCount (y.1 j) ≤ ∑ _j : Fin P.mB, rB :=
          Finset.sum_le_sum fun j _ => y.2 j
        _ = P.mB * rB := by simp
    omega

/-- Unconstrained totalized `CommTFNPProblem` for Reed–Solomon `BiNC`: any valid polynomial
`c` is accepted (`some c`), and `none` certifies that at least one party rejects `≥ q / 2` total
values across its blocks. -/
def biNCTotalProb (P : BiNCParams) : CommTFNPProblem where
  X := Fin P.mA → ZMod P.q → Bool
  Y := Fin P.mB → ZMod P.q → Bool
  Sol := Option (Fin (P.d + 1) → ZMod P.q)
  Verify nullA nullB
    | some c => biNCVerify P nullA nullB c
    | none => P.q ≤ 2 * (∑ i : Fin P.mA, badNullCount (nullA i)) ∨
        P.q ≤ 2 * (∑ j : Fin P.mB, badNullCount (nullB j))
  total nullA nullB := by
    by_cases hA : P.q ≤ 2 * (∑ i : Fin P.mA, badNullCount (nullA i))
    · exact ⟨none, Or.inl hA⟩
    · by_cases hB : P.q ≤ 2 * (∑ j : Fin P.mB, badNullCount (nullB j))
      · exact ⟨none, Or.inr hB⟩
      · have hsum : (∑ i : Fin P.mA, badNullCount (nullA i)) +
            (∑ j : Fin P.mB, badNullCount (nullB j)) < P.q := by omega
        obtain ⟨c, hc⟩ := biNC_union_bound_total P nullA nullB hsum
        exact ⟨some c, hc⟩

/-- Concrete `𝔽_5` Reed–Solomon `BiNC` parameters (`q = 5, mA = 2, mB = 2, d = 1`) evaluating on
four distinct points `0, 1, 2, 3 ∈ ZMod 5`. -/
def f5BiNCParams : BiNCParams where
  q := 5
  hq := by decide
  mA := 2
  mB := 2
  d := 1
  evalA := ![0, 1]
  evalB := ![2, 3]

/-- Concrete Alice null table over `𝔽_5` forbidding one symbol per block. -/
def f5AliceNull : Fin 2 → ZMod 5 → Bool
  | ⟨0, _⟩, z => decide (z ≠ 0)
  | ⟨1, _⟩, z => decide (z ≠ 1)

/-- Concrete Bob null table over `𝔽_5` forbidding one symbol per block. -/
def f5BobNull : Fin 2 → ZMod 5 → Bool
  | ⟨0, _⟩, z => decide (z ≠ 2)
  | ⟨1, _⟩, z => decide (z ≠ 4)

/-- Pure-kernel verification of a concrete `𝔽_5` Reed–Solomon `BiNC` codeword `1 + 2X`
together with the per-coordinate rejection count bound `badNullCount ≤ 1`. -/
theorem f5BiNC_decide_witness :
    biNCVerify f5BiNCParams f5AliceNull f5BobNull ![1, 2] ∧
    (∀ i : Fin 2, badNullCount (f5AliceNull i) ≤ 1) ∧
    (∀ j : Fin 2, badNullCount (f5BobNull j) ≤ 1) := by
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> decide
  · fin_cases j <;> decide
  · fin_cases i
    · refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [badNullSet, Finset.mem_filter, f5AliceNull, decide_eq_false_iff_not,
        ne_eq, not_not] at ha hb
      exact ha.2.trans hb.2.symm
    · refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [badNullSet, Finset.mem_filter, f5AliceNull, decide_eq_false_iff_not,
        ne_eq, not_not] at ha hb
      exact ha.2.trans hb.2.symm
  · fin_cases j
    · refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [badNullSet, Finset.mem_filter, f5BobNull, decide_eq_false_iff_not,
        ne_eq, not_not] at ha hb
      exact ha.2.trans hb.2.symm
    · refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [badNullSet, Finset.mem_filter, f5BobNull, decide_eq_false_iff_not,
        ne_eq, not_not] at ha hb
      exact ha.2.trans hb.2.symm

/-! ## Section 2: Folded Reed–Solomon Evaluation & Combinatorial Johnson List-Recovery -/

/-- Folded Reed–Solomon evaluation of codeword `c` along generator `γ` at base point `α` over a
folding block of length `s`. -/
def foldedEval {F : Type*} [CommRing F] (d s : Nat) (γ α : F) (c : Fin (d + 1) → F) :
    Fin s → F :=
  fun r => coeffsEval d c (α * γ ^ r.val)

/-- MDS disagreement lower bound: distinct degree-`≤ d` polynomials disagree on at least
`S.card - d` points of `S`. -/
theorem rsAgreeComplement_ge {F : Type*} [Field F] [DecidableEq F] (S : Finset F)
    {d : Nat} {c₁ c₂ : Fin (d + 1) → F} (hne : c₁ ≠ c₂) :
    S.card - d ≤ (S.filter fun α => coeffsEval d c₁ α ≠ coeffsEval d c₂ α).card := by
  have hagree := coeffsEval_distinct_agree_le S hne
  have hpart := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun α => coeffsEval d c₁ α = coeffsEval d c₂ α)
  have heq : (S.filter fun α => ¬ coeffsEval d c₁ α = coeffsEval d c₂ α) =
      S.filter fun α => coeffsEval d c₁ α ≠ coeffsEval d c₂ α := rfl
  rw [heq] at hpart
  omega

/-- Combinatorial list-recoverability predicate for degree-`≤ d` Reed–Solomon evaluations on `S`:
any per-coordinate lists `T α` of size at most `ℓ` can jointly contain at least `t` evaluations
from at most `L` codewords. -/
def IsRSListRecoverable {F : Type*} [Field F] [DecidableEq F] (S : Finset F)
    (d t ℓ L : Nat) : Prop :=
  ∀ (T : F → Finset F), (∀ α ∈ S, (T α).card ≤ ℓ) →
    ∀ 𝒞 : Finset (Fin (d + 1) → F),
      (∀ c ∈ 𝒞, t ≤ (S.filter fun α => coeffsEval d c α ∈ T α).card) →
      𝒞.card ≤ L

/-- Unique-list regime (`ℓ = 1` and `S.card + d < 2 * t`): at most one codeword matches `≥ t` points. -/
theorem rs_list_recovery_unique {F : Type*} [Field F] [DecidableEq F] (S : Finset F)
    {d t : Nat} (ht : S.card + d < 2 * t) : IsRSListRecoverable S d t 1 1 := by
  intro T hT 𝒞 h𝒞
  by_contra hgt
  have htwo : 1 < 𝒞.card := by omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp htwo
  have h1 := h𝒞 c₁ hc₁
  have h2 := h𝒞 c₂ hc₂
  let A₁ := S.filter fun α => coeffsEval d c₁ α ∈ T α
  let A₂ := S.filter fun α => coeffsEval d c₂ α ∈ T α
  change t ≤ A₁.card at h1
  change t ≤ A₂.card at h2
  have hsub1 : A₁ ⊆ S := Finset.filter_subset _ _
  have hsub2 : A₂ ⊆ S := Finset.filter_subset _ _
  have hunion : (A₁ ∪ A₂).card ≤ S.card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have hinc : A₁.card + A₂.card = (A₁ ∪ A₂).card + (A₁ ∩ A₂).card :=
    (Finset.card_union_add_card_inter A₁ A₂).symm
  have hinter_gt : d < (A₁ ∩ A₂).card := by omega
  have hagree : A₁ ∩ A₂ ⊆ S.filter fun α => coeffsEval d c₁ α = coeffsEval d c₂ α := by
    intro α hα
    rw [Finset.mem_inter] at hα
    have hα₁ := hα.1
    have hα₂ := hα.2
    rw [Finset.mem_filter] at hα₁ hα₂ ⊢
    refine ⟨hα₁.1, ?_⟩
    have hcard : (T α).card ≤ 1 := hT α hα₁.1
    exact Finset.card_le_one.mp hcard _ hα₁.2 _ hα₂.2
  have hle_d := coeffsEval_distinct_agree_le S hne
  have hle_inter := Finset.card_le_card hagree
  omega

/-- Full-agreement unique recovery (`t = S.card` and `d < S.card`, `ℓ = 1`): at most one codeword. -/
theorem rs_list_recovery_unique_full {F : Type*} [Field F] [DecidableEq F] (S : Finset F)
    {d : Nat} (hd : d < S.card) : IsRSListRecoverable S d S.card 1 1 :=
  rs_list_recovery_unique S (by omega)

/-- Cauchy–Schwarz double-counting quadratic inequality for Reed–Solomon list recovery over
buckets `S × T`. -/
theorem rs_list_recovery_johnson_quad {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (T : F → Finset F) {d t ℓ : Nat}
    (hT : ∀ α ∈ S, (T α).card ≤ ℓ)
    (𝒞 : Finset (Fin (d + 1) → F))
    (h𝒞 : ∀ c ∈ 𝒞, t ≤ (S.filter fun α => coeffsEval d c α ∈ T α).card) :
    (𝒞.card * t) ^ 2 ≤ (S.card * ℓ) * (𝒞.card * (𝒞.card - 1) * d +
      ∑ b ∈ S.biUnion (fun α => (T α).image fun z => (α, z)),
        (𝒞.filter fun c => coeffsEval d c b.1 = b.2).card) ∧
    (∑ b ∈ S.biUnion (fun α => (T α).image fun z => (α, z)),
      (𝒞.filter fun c => coeffsEval d c b.1 = b.2).card) ^ 2 ≤
      (S.card * ℓ) * (𝒞.card * (𝒞.card - 1) * d +
        ∑ b ∈ S.biUnion (fun α => (T α).image fun z => (α, z)),
          (𝒞.filter fun c => coeffsEval d c b.1 = b.2).card) ∧
    𝒞.card * t ≤
      ∑ b ∈ S.biUnion (fun α => (T α).image fun z => (α, z)),
        (𝒞.filter fun c => coeffsEval d c b.1 = b.2).card := by
  classical
  let buckets : Finset (F × F) := S.biUnion fun α => (T α).image fun z => (α, z)
  let mult : F × F → Nat := fun b => (𝒞.filter fun c => coeffsEval d c b.1 = b.2).card
  let I : Nat := ∑ b ∈ buckets, mult b
  have hbuckets_card : buckets.card ≤ S.card * ℓ := by
    calc
      buckets.card ≤ ∑ α ∈ S, ((T α).image fun z => (α, z)).card := Finset.card_biUnion_le
      _ ≤ ∑ α ∈ S, (T α).card :=
            Finset.sum_le_sum fun α _ => Finset.card_image_le
      _ ≤ ∑ _α ∈ S, ℓ := Finset.sum_le_sum fun α hα => hT α hα
      _ = S.card * ℓ := by simp
  have hI_eq : I = ∑ c ∈ 𝒞, (S.filter fun α => coeffsEval d c α ∈ T α).card := by
    dsimp only [I, mult]
    calc
      ∑ b ∈ buckets, (𝒞.filter fun c => coeffsEval d c b.1 = b.2).card
          = ∑ b ∈ buckets, ∑ c ∈ 𝒞, if coeffsEval d c b.1 = b.2 then 1 else 0 := by
            refine Finset.sum_congr rfl fun b _ => Finset.card_filter _ _
      _ = ∑ c ∈ 𝒞, ∑ b ∈ buckets, if coeffsEval d c b.1 = b.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ c ∈ 𝒞, (S.filter fun α => coeffsEval d c α ∈ T α).card := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.card_filter]
            symm
            refine Finset.card_bij (fun α _ => (α, coeffsEval d c α)) ?_ ?_ ?_
            · intro α hα
              rw [Finset.mem_filter] at hα
              rw [Finset.mem_filter]
              refine ⟨?_, rfl⟩
              simp only [buckets, Finset.mem_biUnion, Finset.mem_image]
              exact ⟨α, hα.1, coeffsEval d c α, hα.2, rfl⟩
            · intro α₁ _ α₂ _ heq
              exact congrArg Prod.fst heq
            · intro b hb
              rw [Finset.mem_filter] at hb
              rcases hb with ⟨hb_in, heq⟩
              simp only [buckets, Finset.mem_biUnion, Finset.mem_image] at hb_in
              rcases hb_in with ⟨α, hαS, z, hzT, hbz⟩
              have hb1 : b.1 = α := (congrArg Prod.fst hbz).symm
              have hb2 : b.2 = z := (congrArg Prod.snd hbz).symm
              refine ⟨α, ?_, ?_⟩
              · rw [Finset.mem_filter]
                refine ⟨hαS, ?_⟩
                have hcz : z = coeffsEval d c α := by rw [← hb2, ← heq, hb1]
                rw [← hcz]
                exact hzT
              · exact Prod.ext hb1.symm (by rw [← hb1, heq])
  have hI_ge : 𝒞.card * t ≤ I := by
    rw [hI_eq]
    calc
      𝒞.card * t = ∑ _c ∈ 𝒞, t := by simp
      _ ≤ ∑ c ∈ 𝒞, (S.filter fun α => coeffsEval d c α ∈ T α).card :=
            Finset.sum_le_sum fun c hc => h𝒞 c hc
  have hpair_eq : ∀ b ∈ buckets,
      mult b * (mult b - 1) =
        ((𝒞.offDiag).filter fun pq =>
          coeffsEval d pq.1 b.1 = b.2 ∧ coeffsEval d pq.2 b.1 = b.2).card := by
    intro b _
    let B := 𝒞.filter fun c => coeffsEval d c b.1 = b.2
    have hcard : B.offDiag.card = B.card * B.card - B.card := Finset.offDiag_card (s := B)
    have hmul : B.card * (B.card - 1) = B.card * B.card - B.card := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [show mult b = B.card from rfl, hmul, ← hcard]
    congr 1
    ext ⟨p, q⟩
    simp only [B, Finset.mem_offDiag, Finset.mem_filter]
    tauto
  have hsum_pairs : ∑ b ∈ buckets, mult b * (mult b - 1) ≤ 𝒞.card * (𝒞.card - 1) * d := by
    calc
      ∑ b ∈ buckets, mult b * (mult b - 1)
          = ∑ b ∈ buckets, ((𝒞.offDiag).filter fun pq =>
              coeffsEval d pq.1 b.1 = b.2 ∧ coeffsEval d pq.2 b.1 = b.2).card :=
            Finset.sum_congr rfl hpair_eq
      _ = ∑ b ∈ buckets, ∑ pq ∈ 𝒞.offDiag,
            if coeffsEval d pq.1 b.1 = b.2 ∧ coeffsEval d pq.2 b.1 = b.2 then 1 else 0 := by
            refine Finset.sum_congr rfl fun b _ => Finset.card_filter _ _
      _ = ∑ pq ∈ 𝒞.offDiag, ∑ b ∈ buckets,
            if coeffsEval d pq.1 b.1 = b.2 ∧ coeffsEval d pq.2 b.1 = b.2 then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ pq ∈ 𝒞.offDiag, (buckets.filter fun b =>
            coeffsEval d pq.1 b.1 = b.2 ∧ coeffsEval d pq.2 b.1 = b.2).card := by
            refine Finset.sum_congr rfl fun pq _ => by rw [Finset.card_filter]
      _ ≤ ∑ _pq ∈ 𝒞.offDiag, d := by
            refine Finset.sum_le_sum fun pq hpq => ?_
            rw [Finset.mem_offDiag] at hpq
            have hcard_le : (buckets.filter fun b =>
                coeffsEval d pq.1 b.1 = b.2 ∧ coeffsEval d pq.2 b.1 = b.2).card ≤
                (S.filter fun α => coeffsEval d pq.1 α = coeffsEval d pq.2 α).card := by
              refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
              · intro b hb
                rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
                rcases hb with ⟨hb_in, h1, h2⟩
                simp only [buckets, Finset.mem_biUnion, Finset.mem_image] at hb_in
                rcases hb_in with ⟨α, hαS, z, _, hbz⟩
                have hb1 : b.1 = α := (congrArg Prod.fst hbz).symm
                refine ⟨hb1 ▸ hαS, h1.trans h2.symm⟩
              · intro b₁ hb₁ b₂ hb₂ heq
                rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
                exact Prod.ext heq (hb₁.2.1.symm.trans (by rw [heq]; exact hb₂.2.1))
            exact le_trans hcard_le (coeffsEval_distinct_agree_le S hpq.2.2)
      _ = 𝒞.offDiag.card * d := by simp
      _ = 𝒞.card * (𝒞.card - 1) * d := by
            rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hsq_split : ∑ b ∈ buckets, (mult b) ^ 2 =
      (∑ b ∈ buckets, mult b * (mult b - 1)) + I := by
    dsimp only [I]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    cases hm : mult b with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hI_quad : I ^ 2 ≤ (S.card * ℓ) * (𝒞.card * (𝒞.card - 1) * d + I) := by
    calc
      I ^ 2 ≤ buckets.card * ∑ b ∈ buckets, (mult b) ^ 2 :=
            nat_sq_sum_le_card_mul_sum_sq buckets mult
      _ = buckets.card * ((∑ b ∈ buckets, mult b * (mult b - 1)) + I) := by rw [hsq_split]
      _ ≤ (S.card * ℓ) * (𝒞.card * (𝒞.card - 1) * d + I) :=
            Nat.mul_le_mul hbuckets_card (Nat.add_le_add_right hsum_pairs I)
  refine ⟨?_, hI_quad, hI_ge⟩
  exact le_trans (Nat.pow_le_pow_left hI_ge 2) hI_quad

/-- **Johnson List-Recovery Bound for Reed–Solomon Codes (`rs_list_recovery_johnson_bound`):**
whenever `S.card * ℓ * d < t * t` and `0 < t`, every finite list `𝒞` of degree-`≤ d` polynomials
whose evaluations hit `T α` (`|(T α)| ≤ ℓ`) on at least `t` points of `S` has cardinality
satisfying `𝒞.card * (t * t - S.card * ℓ * d) ≤ S.card * ℓ * t`. -/
theorem rs_list_recovery_johnson_bound {F : Type*} [Field F] [DecidableEq F] (S : Finset F)
    (T : F → Finset F) {d t ℓ : Nat} (ht_pos : 0 < t)
    (hthresh : S.card * ℓ * d < t * t) (hT : ∀ α ∈ S, (T α).card ≤ ℓ)
    (𝒞 : Finset (Fin (d + 1) → F))
    (h𝒞 : ∀ c ∈ 𝒞, t ≤ (S.filter fun α => coeffsEval d c α ∈ T α).card) :
    𝒞.card * (t * t - S.card * ℓ * d) ≤ S.card * ℓ * t := by
  classical
  by_cases hC0 : 𝒞.card = 0
  · simp [hC0]
  · have hCpos : 0 < 𝒞.card := Nat.pos_of_ne_zero hC0
    obtain ⟨_, hI_quad, hI_ge⟩ := rs_list_recovery_johnson_quad S T hT 𝒞 h𝒞
    let I := ∑ b ∈ S.biUnion (fun α => (T α).image fun z => (α, z)),
      (𝒞.filter fun c => coeffsEval d c b.1 = b.2).card
    have hI_quad' : I ^ 2 ≤ (S.card * ℓ) * (𝒞.card * (𝒞.card - 1) * d + I) := hI_quad
    have hI_ge' : 𝒞.card * t ≤ I := hI_ge
    by_cases hsmall : I ≤ S.card * ℓ
    · have hCt : 𝒞.card * t ≤ S.card * ℓ := le_trans hI_ge' hsmall
      have hmul : 𝒞.card * (t * t - S.card * ℓ * d) ≤ 𝒞.card * (t * t) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hmul2 : 𝒞.card * (t * t) = (𝒞.card * t) * t := by ring
      have hmul3 : (𝒞.card * t) * t ≤ (S.card * ℓ) * t := Nat.mul_le_mul_right t hCt
      omega
    · have hbig : S.card * ℓ ≤ I := by omega
      have hC1 : 1 ≤ 𝒞.card := hCpos
      have hsub_le : S.card * ℓ * d ≤ t * t := le_of_lt hthresh
      zify [hC1, hsub_le] at hI_quad' hI_ge' hbig ⊢
      have hdiff1 : (0 : ℤ) ≤ (I : ℤ) - (𝒞.card : ℤ) * (t : ℤ) := by linarith
      have hdiff2 : (0 : ℤ) ≤ (I : ℤ) + (𝒞.card : ℤ) * (t : ℤ) - (S.card * ℓ : ℤ) := by
        have hct0 : (0 : ℤ) ≤ (𝒞.card : ℤ) * (t : ℤ) := by positivity
        linarith
      have hprod_nn : (0 : ℤ) ≤
          ((I : ℤ) - (𝒞.card : ℤ) * (t : ℤ)) *
            ((I : ℤ) + (𝒞.card : ℤ) * (t : ℤ) - (S.card * ℓ : ℤ)) :=
        mul_nonneg hdiff1 hdiff2
      have hquad_lin : ((𝒞.card : ℤ) * (t : ℤ)) ^ 2 ≤
          ((S.card : ℤ) * (ℓ : ℤ)) *
            (((𝒞.card : ℤ) * (((𝒞.card : ℤ) - 1) * (d : ℤ))) + (𝒞.card : ℤ) * (t : ℤ)) := by
        nlinarith [hI_quad', hprod_nn]
      have hposZ : (0 : ℤ) < (𝒞.card : ℤ) := by exact_mod_cast hCpos
      have hcancel_z : (𝒞.card : ℤ) * ((𝒞.card : ℤ) * ((t : ℤ) * (t : ℤ))) ≤
          (𝒞.card : ℤ) * ((S.card : ℤ) * (ℓ : ℤ) * (((𝒞.card : ℤ) - 1) * (d : ℤ) + (t : ℤ))) := by
        nlinarith [hquad_lin]
      have hlin_z : (𝒞.card : ℤ) * ((t : ℤ) * (t : ℤ)) ≤
          (S.card : ℤ) * (ℓ : ℤ) * (((𝒞.card : ℤ) - 1) * (d : ℤ) + (t : ℤ)) :=
        le_of_mul_le_mul_left hcancel_z hposZ
      have hle_d : (S.card : ℤ) * (ℓ : ℤ) * ((𝒞.card : ℤ) - 1) * (d : ℤ) ≤
          (S.card : ℤ) * (ℓ : ℤ) * (𝒞.card : ℤ) * (d : ℤ) := by
        have hd0 : (0 : ℤ) ≤ (S.card : ℤ) * (ℓ : ℤ) * (d : ℤ) := by positivity
        nlinarith
      linarith

/-- Full-agreement Johnson list-recovery (`t = S.card`) in the double-rate regime
`2 * ℓ * d ≤ S.card`: every RS instance is `(S, d, S.card, ℓ, 2 * ℓ)`-list-recoverable. -/
theorem rs_list_recovery_double_rate_bound {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {d ℓ : Nat} (hSpos : 0 < S.card) (hdouble : 2 * ℓ * d ≤ S.card) :
    IsRSListRecoverable S d S.card ℓ (2 * ℓ) := by
  intro T hT 𝒞 h𝒞
  have hthresh : S.card * ℓ * d < S.card * S.card := by
    have hmul : 2 * (S.card * ℓ * d) ≤ S.card * S.card := by
      have : 2 * (S.card * ℓ * d) = S.card * (2 * ℓ * d) := by ring
      rw [this]
      exact Nat.mul_le_mul_left S.card hdouble
    by_cases hzero : ℓ * d = 0
    · have : S.card * ℓ * d = 0 := by rw [Nat.mul_assoc, hzero, Nat.mul_zero]
      rw [this]
      exact Nat.mul_pos hSpos hSpos
    · have hpos2 : 0 < S.card * ℓ * d := by
        rw [Nat.mul_assoc]
        exact Nat.mul_pos hSpos (Nat.pos_of_ne_zero hzero)
      omega
  have hbound := rs_list_recovery_johnson_bound S T hSpos hthresh hT 𝒞 h𝒞
  have hden : S.card ≤ 2 * (S.card - ℓ * d) := by
    have : 2 * ℓ * d = 2 * (ℓ * d) := by ring
    omega
  have hfactor : S.card * S.card - S.card * ℓ * d = S.card * (S.card - ℓ * d) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_assoc]
  rw [hfactor] at hbound
  have hmul_c : 𝒞.card * (S.card - ℓ * d) ≤ S.card * ℓ := by
    have hdiv : S.card * (𝒞.card * (S.card - ℓ * d)) ≤ S.card * (S.card * ℓ) := by
      have hcomm : S.card * (𝒞.card * (S.card - ℓ * d)) =
          𝒞.card * (S.card * (S.card - ℓ * d)) := by ring
      rw [hcomm]
      calc
        𝒞.card * (S.card * (S.card - ℓ * d)) ≤ S.card * ℓ * S.card := hbound
        _ = S.card * (S.card * ℓ) := by ring
    exact Nat.le_of_mul_le_mul_left hdiv hSpos
  have h2 : 𝒞.card * S.card ≤ 2 * (S.card * ℓ) := by
    calc
      𝒞.card * S.card ≤ 𝒞.card * (2 * (S.card - ℓ * d)) := Nat.mul_le_mul_left _ hden
      _ = 2 * (𝒞.card * (S.card - ℓ * d)) := by ring
      _ ≤ 2 * (S.card * ℓ) := Nat.mul_le_mul_left 2 hmul_c
  have hfin : 𝒞.card * S.card ≤ (2 * ℓ) * S.card := by
    calc
      𝒞.card * S.card ≤ 2 * (S.card * ℓ) := h2
      _ = (2 * ℓ) * S.card := by ring
  exact Nat.le_of_mul_le_mul_right hfin hSpos

/-! ## Section 3: `QSMPProtocol`, Walsh–Hadamard Unitarity, SWAP Test, & Lower Bounds -/

/-- Tensor product of two real quantum state vectors `u : QState α` and `v : QState β`. -/
def tensorState {α β : Type*} (u : QState α) (v : QState β) : QState (α × β) :=
  fun p => u p.1 * v p.2

/-- Squared norm factorizes across `tensorState`: `normSq (u ⊗ v) = normSq u * normSq v`. -/
theorem normSq_tensorState {α β : Type*} [Fintype α] [Fintype β]
    (u : QState α) (v : QState β) :
    normSq (tensorState u v) = normSq u * normSq v := by
  dsimp only [normSq, tensorState]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : α, (∑ b : β, (u a * v b) ^ 2) = u a ^ 2 * ∑ b : β, v b ^ 2 := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun a _ => hrow a, ← Finset.sum_mul]

/-- Quantum Simultaneous Message Passing (`Q^{SMP}`) protocol: Alice prepares a normalized
state in `Fin dA`, Bob independently prepares a normalized state in `Fin dB`, and the Referee
applies an orthogonal operator on `Fin dA × Fin dB` followed by a basis measurement decoded via
`out`. -/
structure QSMPProtocol (X Y Sol : Type) where
  -- Hilbert-space dimension of Alice's quantum message (`dA > 0`).
  dA : Nat
  -- Hilbert-space dimension of Bob's quantum message (`dB > 0`).
  dB : Nat
  -- Witness that Alice's register is nonempty.
  hdA : 0 < dA
  -- Witness that Bob's register is nonempty.
  hdB : 0 < dB
  -- Alice's state-preparation map.
  stateA : X → QState (Fin dA)
  -- Bob's state-preparation map.
  stateB : Y → QState (Fin dB)
  -- Normalization of Alice's sent state on every input.
  unitA : ∀ x : X, normSq (stateA x) = 1
  -- Normalization of Bob's sent state on every input.
  unitB : ∀ y : Y, normSq (stateB y) = 1
  -- Orthogonal referee transformation on the joint bipartite quantum message.
  refereeOp : OrthOp (Fin dA × Fin dB)
  -- Classical outcome decoded from each computational basis state `(a, b)`.
  out : Fin dA × Fin dB → Sol

/-- Total qubit communication cost `⌈log₂ dA⌉ + ⌈log₂ dB⌉` of a `QSMPProtocol`. -/
def QSMPQubitCost {X Y Sol : Type} (P : QSMPProtocol X Y Sol) : Nat :=
  Nat.clog 2 P.dA + Nat.clog 2 P.dB

/-- Final joint state held by the Referee after applying `P.refereeOp` to `stateA x ⊗ stateB y`. -/
def QSMPProtocol.finalState {X Y Sol : Type} (P : QSMPProtocol X Y Sol) (x : X) (y : Y) :
    QState (Fin P.dA × Fin P.dB) :=
  P.refereeOp.apply (tensorState (P.stateA x) (P.stateB y))

/-- Measurement probability that `P` outputs a solution satisfying `pred` on `(x, y)`. -/
def QSMPProtocol.probOf {X Y Sol : Type} (P : QSMPProtocol X Y Sol) (x : X) (y : Y)
    (pred : Sol → Bool) : ℝ :=
  ∑ p : Fin P.dA × Fin P.dB, if pred (P.out p) then (P.finalState x y p) ^ 2 else 0

/-- Total measurement probability equals `1` on every input `(x, y)`. -/
theorem qsmp_total_prob_eq_one {X Y Sol : Type} (P : QSMPProtocol X Y Sol) (x : X) (y : Y) :
    normSq (P.finalState x y) = 1 ∧ P.probOf x y (fun _ => true) = 1 := by
  have hnorm : normSq (P.finalState x y) = 1 := by
    dsimp only [QSMPProtocol.finalState]
    rw [P.refereeOp.normSq_apply, normSq_tensorState, P.unitA x, P.unitB y, mul_one]
  refine ⟨hnorm, ?_⟩
  simpa [QSMPProtocol.probOf, normSq] using hnorm

/-- Every `QSMPProtocol.probOf` value lies in `[0, 1]`. -/
theorem qsmp_probOf_bounds {X Y Sol : Type} (P : QSMPProtocol X Y Sol) (x : X) (y : Y)
    (pred : Sol → Bool) :
    0 ≤ P.probOf x y pred ∧ P.probOf x y pred ≤ 1 := by
  have hnn : 0 ≤ P.probOf x y pred := by
    refine Finset.sum_nonneg fun p _ => ?_
    split_ifs <;> positivity
  have hle : P.probOf x y pred ≤ normSq (P.finalState x y) := by
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · exact le_refl _
    · positivity
  exact ⟨hnn, hle.trans_eq (qsmp_total_prob_eq_one P x y).1⟩

/-- Monotonicity of `QSMPProtocol.probOf` under predicate implication. -/
theorem qsmp_probOf_mono {X Y Sol : Type} (P : QSMPProtocol X Y Sol) (x : X) (y : Y)
    {p q : Sol → Bool} (h : ∀ s, p s = true → q s = true) :
    P.probOf x y p ≤ P.probOf x y q := by
  refine Finset.sum_le_sum fun idx _ => ?_
  by_cases hp : p (P.out idx) = true
  · simp only [hp, ↓reduceIte, h _ hp]
    exact le_refl _
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> positivity

/-- Bounded-error `Q^{SMP}` solvability of a `CommTFNPProblem` using at most `k` qubits and
error at most `eps`. -/
noncomputable def HasQSMPCost (P : CommTFNPProblem) (k : Nat) (eps : ℝ) : Prop :=
  ∃ π : QSMPProtocol P.X P.Y P.Sol,
    QSMPQubitCost π ≤ k ∧
    ∀ x y, 1 - eps ≤ π.probOf x y (fun s => @decide (P.Verify x y s) (Classical.propDecidable _))

/-- Communication search class `Q^{SMP}` (`polylog(inputBits)` qubits, error `≤ 1/3`). -/
def InQSMP (F : CommTFNPFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧
    ∀ n : Nat, HasQSMPCost (F.prob n) (cost n) ((1 : ℝ) / 3)

/-- Explicit bijection `Fin (2 ^ (n + 1)) ≃ Bool × Fin (2 ^ n)` splitting the top bit. -/
def finTwoPowEquiv (n : Nat) : Fin (2 ^ (n + 1)) ≃ Bool × Fin (2 ^ n) where
  toFun i :=
    (decide (2 ^ n ≤ i.val),
      ⟨if i.val < 2 ^ n then i.val else i.val - 2 ^ n, by
        have := i.isLt
        have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
        split_ifs <;> omega⟩)
  invFun p :=
    ⟨if p.1 then 2 ^ n + p.2.val else p.2.val, by
      have := p.2.isLt
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
      cases hp : p.1 <;> simp <;> omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < 2 ^ n
    · have hge : ¬ 2 ^ n ≤ i.val := by omega
      simp [h, hge]
    · have hge : 2 ^ n ≤ i.val := by omega
      simp [h, hge, Nat.add_sub_cancel' hge]
  right_inv p := by
    cases p with
    | mk b lo =>
      apply Prod.ext
      · cases b <;> simp [lo.isLt]
      · apply Fin.ext
        cases b <;> simp [lo.isLt]

/-- Recursive Walsh–Hadamard sign character `⟨i, j⟩₂` on `Fin (2 ^ n)`. -/
def walshSign : (n : Nat) → Fin (2 ^ n) → Fin (2 ^ n) → Bool
  | 0, _, _ => false
  | n + 1, i, j =>
      let pi := finTwoPowEquiv n i
      let pj := finTwoPowEquiv n j
      xor (pi.1 && pj.1) (walshSign n pi.2 pj.2)

/-- Normalization factor `2 ^ (-n / 2)` in `ℝ`. -/
noncomputable def walshScale (n : Nat) : ℝ := ((Real.sqrt 2)⁻¹) ^ n

/-- Squared normalization factor `(walshScale n) ^ 2 = (1 / 2) ^ n`. -/
theorem walshScale_sq (n : Nat) : (walshScale n) ^ 2 = ((1 : ℝ) / 2) ^ n := by
  dsimp only [walshScale]
  rw [← pow_mul, mul_comm n 2, pow_mul]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq]

/-- Matrix entries `(walshOp n).mat i j = walshScale n * sgn (walshSign n i j)`. -/
noncomputable def walshMat (n : Nat) (i j : Fin (2 ^ n)) : ℝ :=
  walshScale n * sgn (walshSign n i j)

private theorem walshOp_norm_apply : ∀ (n : Nat) (v : QState (Fin (2 ^ n))),
    normSq (fun i => ∑ j, walshMat n i j * v j) = normSq v
  | 0, v => by
      dsimp only [normSq, walshMat, walshScale, walshSign, sgn]
      simp
  | n + 1, v => by
      let v₀ : QState (Fin (2 ^ n)) := fun j => v ((finTwoPowEquiv n).symm (false, j))
      let v₁ : QState (Fin (2 ^ n)) := fun j => v ((finTwoPowEquiv n).symm (true, j))
      let u₀ : QState (Fin (2 ^ n)) := fun k => ∑ j, walshMat n k j * v₀ j
      let u₁ : QState (Fin (2 ^ n)) := fun k => ∑ j, walshMat n k j * v₁ j
      have hsum_v : normSq v = normSq v₀ + normSq v₁ := by
        dsimp only [normSq, v₀, v₁]
        rw [← Equiv.sum_comp (finTwoPowEquiv n).symm (fun i => v i ^ 2)]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        ring
      have hstep_row : ∀ (b : Bool) (k : Fin (2 ^ n)),
          (∑ j : Fin (2 ^ (n + 1)),
            walshMat (n + 1) ((finTwoPowEquiv n).symm (b, k)) j * v j) =
            (Real.sqrt 2)⁻¹ * (u₀ k + sgn b * u₁ k) := by
        intro b k
        rw [← Equiv.sum_comp (finTwoPowEquiv n).symm
          (fun j => walshMat (n + 1) ((finTwoPowEquiv n).symm (b, k)) j * v j)]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hfalse : ∀ j : Fin (2 ^ n),
            walshMat (n + 1) ((finTwoPowEquiv n).symm (b, k))
              ((finTwoPowEquiv n).symm (false, j)) * v ((finTwoPowEquiv n).symm (false, j)) =
            (Real.sqrt 2)⁻¹ * (walshMat n k j * v₀ j) := by
          intro j
          have hi : finTwoPowEquiv n ((finTwoPowEquiv n).symm (b, k)) = (b, k) := by simp
          have hj : finTwoPowEquiv n ((finTwoPowEquiv n).symm (false, j)) = (false, j) := by simp
          dsimp only [walshMat, walshSign, walshScale]
          rw [hi, hj]
          have hb : (b && false) = false := Bool.and_false b
          have hsgn : sgn (xor false (walshSign n k j)) = sgn (walshSign n k j) := by
            rw [Bool.false_xor]
          rw [hb, hsgn, pow_succ']
          dsimp only [v₀]
          ring
        have htrue : ∀ j : Fin (2 ^ n),
            walshMat (n + 1) ((finTwoPowEquiv n).symm (b, k))
              ((finTwoPowEquiv n).symm (true, j)) * v ((finTwoPowEquiv n).symm (true, j)) =
            (Real.sqrt 2)⁻¹ * (sgn b * (walshMat n k j * v₁ j)) := by
          intro j
          have hi : finTwoPowEquiv n ((finTwoPowEquiv n).symm (b, k)) = (b, k) := by simp
          have hj : finTwoPowEquiv n ((finTwoPowEquiv n).symm (true, j)) = (true, j) := by simp
          dsimp only [walshMat, walshSign, walshScale]
          rw [hi, hj]
          have hb : (b && true) = b := Bool.and_true b
          rw [hb, sgn_xor, pow_succ']
          dsimp only [v₁]
          ring
        rw [Finset.sum_congr rfl fun j _ => htrue j, Finset.sum_congr rfl fun j _ => hfalse j]
        simp only [← Finset.mul_sum]
        dsimp only [u₀, u₁]
        ring
      have hrow_pair : ∀ k : Fin (2 ^ n),
          (∑ j : Fin (2 ^ (n + 1)),
            walshMat (n + 1) ((finTwoPowEquiv n).symm (true, k)) j * v j) ^ 2 +
            (∑ j : Fin (2 ^ (n + 1)),
              walshMat (n + 1) ((finTwoPowEquiv n).symm (false, k)) j * v j) ^ 2 =
            u₀ k ^ 2 + u₁ k ^ 2 := by
        intro k
        rw [hstep_row true k, hstep_row false k]
        have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) / 2 := by
          rw [inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        have ht : sgn true = -1 := rfl
        have hf : sgn false = 1 := rfl
        rw [ht, hf]
        calc
          ((Real.sqrt 2)⁻¹ * (u₀ k + (-1) * u₁ k)) ^ 2 +
              ((Real.sqrt 2)⁻¹ * (u₀ k + 1 * u₁ k)) ^ 2
              = ((Real.sqrt 2)⁻¹) ^ 2 * ((u₀ k - u₁ k) ^ 2 + (u₀ k + u₁ k) ^ 2) := by ring
          _ = ((1 : ℝ) / 2) * ((u₀ k - u₁ k) ^ 2 + (u₀ k + u₁ k) ^ 2) := by rw [hsq2]
          _ = u₀ k ^ 2 + u₁ k ^ 2 := by ring
      dsimp only [normSq]
      rw [← Equiv.sum_comp (finTwoPowEquiv n).symm (fun i =>
        (∑ j : Fin (2 ^ (n + 1)), walshMat (n + 1) i j * v j) ^ 2)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hrow_pair k,
        Finset.sum_add_distrib]
      have ih0 : normSq u₀ = normSq v₀ := walshOp_norm_apply n v₀
      have ih1 : normSq u₁ = normSq v₁ := walshOp_norm_apply n v₁
      dsimp only [normSq] at ih0 ih1
      rw [ih0, ih1]
      exact hsum_v.symm

/-- Inductive `n`-qubit real Walsh–Hadamard orthogonal matrix `H^{\otimes n}` on `Fin (2 ^ n)`. -/
noncomputable def walshOp (n : Nat) : OrthOp (Fin (2 ^ n)) where
  mat := walshMat n
  norm_apply := walshOp_norm_apply n

/-- Pointwise evaluation of `(walshOp n).apply v`. -/
theorem walshOp_apply_formula (n : Nat) (v : QState (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    (walshOp n).apply v i = ∑ j : Fin (2 ^ n), walshScale n * sgn (walshSign n i j) * v j :=
  rfl

/-- Phase-encoded `2^n`-bit truth-table quantum state `2^(-n/2) ∑ (-1)^{f a} |a⟩`. -/
noncomputable def phaseState {n : Nat} (f : Fin (2 ^ n) → Bool) : QState (Fin (2 ^ n)) :=
  fun a => walshScale n * sgn (f a)

/-- Every `phaseState f` has unit Euclidean norm (`normSq = 1`). -/
theorem normSq_phaseState {n : Nat} (f : Fin (2 ^ n) → Bool) : normSq (phaseState f) = 1 := by
  dsimp only [normSq, phaseState]
  have hterm : ∀ a : Fin (2 ^ n), (walshScale n * sgn (f a)) ^ 2 = ((1 : ℝ) / 2) ^ n := by
    intro a
    rw [mul_pow, sgn_sq, mul_one, walshScale_sq]
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

/-- Applying `walshOp n` to a linear phase character `f a = xor c (walshSign n s a)` collapses
probability mass `1` onto basis vector `s`. -/
theorem walshOp_phaseState_linear {n : Nat} (c : Bool) (s : Fin (2 ^ n)) :
    ((walshOp n).apply (phaseState (fun a => xor c (walshSign n s a))) s) ^ 2 = 1 := by
  rw [walshOp_apply_formula]
  have hterm : ∀ j : Fin (2 ^ n),
      walshScale n * sgn (walshSign n s j) * phaseState (fun a => xor c (walshSign n s a)) j =
        ((1 : ℝ) / 2) ^ n * sgn c := by
    intro j
    dsimp only [phaseState]
    rw [sgn_xor]
    have hsq : sgn (walshSign n s j) * sgn (walshSign n s j) = 1 := by
      rw [← sq, sgn_sq]
    calc
      walshScale n * sgn (walshSign n s j) * (walshScale n * (sgn c * sgn (walshSign n s j)))
          = (walshScale n) ^ 2 * sgn c * (sgn (walshSign n s j) * sgn (walshSign n s j)) := by ring
      _ = ((1 : ℝ) / 2) ^ n * sgn c := by rw [walshScale_sq, hsq, mul_one]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : ((2 : ℝ) ^ n * (((1 : ℝ) / 2) ^ n * sgn c)) = sgn c := by
    calc
      (2 : ℝ) ^ n * (((1 : ℝ) / 2) ^ n * sgn c)
          = ((2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ n) * sgn c := by ring
      _ = (2 * ((1 : ℝ) / 2)) ^ n * sgn c := by rw [← mul_pow]
      _ = sgn c := by norm_num
  rw [h1, sgn_sq]

/-- Equivalence `Bool × Fin d ≃ Fin (2 * d)` embedding a control ancilla qubit cleanly. -/
def boolProdFinEquiv (d : Nat) : Bool × Fin d ≃ Fin (2 * d) where
  toFun p := ⟨if p.1 then d + p.2.val else p.2.val, by
    have := p.2.isLt; cases hp : p.1 <;> simp <;> omega⟩
  invFun i :=
    (decide (d ≤ i.val),
      ⟨if i.val < d then i.val else i.val - d, by have := i.isLt; split_ifs <;> omega⟩)
  left_inv p := by
    cases p with
    | mk b k =>
      apply Prod.ext
      · cases b <;> simp [k.isLt]
      · apply Fin.ext; cases b <;> simp [k.isLt]
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val < d
    · have hge : ¬ d ≤ i.val := by omega
      simp [h, hge]
    · have hge : d ≤ i.val := by omega
      simp [h, hge, Nat.add_sub_cancel' hge]

/-- One-qubit Hadamard operator on `Bool` (`(√2)⁻¹ * (-1)^{a && b}`). -/
noncomputable def hadamardBoolOp : OrthOp Bool where
  mat a b := (Real.sqrt 2)⁻¹ * sgn (a && b)
  norm_apply v := by
    dsimp only [normSq]
    simp only [Fintype.sum_bool]
    have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h1 : sgn (true && true) = -1 := rfl
    have h2 : sgn (true && false) = 1 := rfl
    have h3 : sgn (false && true) = 1 := rfl
    have h4 : sgn (false && false) = 1 := rfl
    rw [h1, h2, h3, h4]
    calc
      ((Real.sqrt 2)⁻¹ * -1 * v true + (Real.sqrt 2)⁻¹ * 1 * v false) ^ 2 +
          ((Real.sqrt 2)⁻¹ * 1 * v true + (Real.sqrt 2)⁻¹ * 1 * v false) ^ 2
          = ((Real.sqrt 2)⁻¹) ^ 2 *
              ((v false - v true) ^ 2 + (v false + v true) ^ 2) := by ring
      _ = ((1 : ℝ) / 2) * ((v false - v true) ^ 2 + (v false + v true) ^ 2) := by rw [hsq2]
      _ = v true ^ 2 + v false ^ 2 := by ring

/-- Controlled-SWAP permutation equivalence `(b, (x, y)) ↦ (b, if b then (y, x) else (x, y))`. -/
def cswapEquiv (d : Nat) : Bool × (Fin d × Fin d) ≃ Bool × (Fin d × Fin d) where
  toFun p := (p.1, if p.1 then (p.2.2, p.2.1) else p.2)
  invFun p := (p.1, if p.1 then (p.2.2, p.2.1) else p.2)
  left_inv p := by cases p with | mk b xy => cases b <;> simp
  right_inv p := by cases p with | mk b xy => cases b <;> simp

/-- Full SWAP-test orthogonal operator on `Bool × (Fin d × Fin d)`. -/
noncomputable def swapTestTriOp (d : Nat) : OrthOp (Bool × (Fin d × Fin d)) :=
  (OrthOp.onFst hadamardBoolOp).comp
    ((OrthOp.ofEquiv (cswapEquiv d)).comp (OrthOp.onFst hadamardBoolOp))

/-- Flat transport equivalence `(Bool × (Fin d × Fin d)) ≃ (Fin (2 * d) × Fin d)`. -/
def swapFlatEquiv (d : Nat) : Bool × (Fin d × Fin d) ≃ Fin (2 * d) × Fin d :=
  (Equiv.prodAssoc Bool (Fin d) (Fin d)).symm.trans
    (Equiv.prodCongr (boolProdFinEquiv d) (Equiv.refl (Fin d)))

/-- Closed-form action of `swapTestTriOp d` when the ancilla qubit starts in `false`:
at `(false, a, b)` the amplitude is `(v (false, a, b) + v (false, b, a)) / 2`. -/
theorem swapTestTriOp_false_apply (d : Nat) (u w : QState (Fin d)) (a b : Fin d) :
    (swapTestTriOp d).apply (fun p : Bool × (Fin d × Fin d) =>
      if p.1 then 0 else u p.2.1 * w p.2.2) (false, a, b) =
      (u a * w b + u b * w a) / 2 := by
  let v0 : QState (Bool × (Fin d × Fin d)) :=
    fun p => if p.1 then 0 else u p.2.1 * w p.2.2
  have h1 : ∀ (q : Bool) (x y : Fin d),
      (OrthOp.onFst hadamardBoolOp).apply v0 (q, x, y) =
        (Real.sqrt 2)⁻¹ * (u x * w y) := by
    intro q x y
    rw [OrthOp.apply_onFst]
    dsimp only [OrthOp.apply, hadamardBoolOp]
    rw [Fintype.sum_bool]
    simp only [v0, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add,
      Bool.and_false, sgn]
    ring
  let B := (OrthOp.ofEquiv (cswapEquiv d)).comp (OrthOp.onFst hadamardBoolOp)
  have h2 : ∀ (q : Bool) (x y : Fin d),
      B.apply v0 (q, x, y) = (Real.sqrt 2)⁻¹ * (if q then u y * w x else u x * w y) := by
    intro q x y
    dsimp only [B]
    rw [OrthOp.apply_comp, OrthOp.apply_ofEquiv]
    have hsymm : (cswapEquiv d).symm (q, x, y) = (q, if q then (y, x) else (x, y)) := rfl
    rw [hsymm]
    cases q <;> simp [h1]
  dsimp only [swapTestTriOp]
  rw [OrthOp.apply_comp]
  change (OrthOp.onFst hadamardBoolOp).apply (B.apply v0) (false, a, b) = _
  rw [OrthOp.apply_onFst]
  have had : hadamardBoolOp.apply (fun b' => B.apply v0 (b', a, b)) false =
      (Real.sqrt 2)⁻¹ * sgn (false && true) * B.apply v0 (true, a, b) +
      (Real.sqrt 2)⁻¹ * sgn (false && false) * B.apply v0 (false, a, b) := by
    dsimp only [OrthOp.apply, hadamardBoolOp]
    rw [Fintype.sum_bool]
  rw [had, h2 true a b, h2 false a b]
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsf : sgn (false && false) = 1 := rfl
  have hst : sgn (false && true) = 1 := rfl
  rw [hsf, hst]
  simp only [↓reduceIte, Bool.false_eq_true]
  calc
    (Real.sqrt 2)⁻¹ * 1 * ((Real.sqrt 2)⁻¹ * (u b * w a)) +
        (Real.sqrt 2)⁻¹ * 1 * ((Real.sqrt 2)⁻¹ * (u a * w b))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (u a * w b + u b * w a) := by ring
    _ = ((1 : ℝ) / 2) * (u a * w b + u b * w a) := by rw [hsq2]
    _ = (u a * w b + u b * w a) / 2 := by ring

/-- Explicit `(2 * Nat.clog 2 d + 1)`-qubit `QSMPProtocol` implementing the SWAP test between
normalized Alice states `stateA x : QState (Fin d)` and Bob states `stateB y : QState (Fin d)`
by prepending one `|false⟩` ancilla qubit to Alice's message. -/
noncomputable def qsmpSwapTestProto {X Y : Type} (d : Nat) (hd : 0 < d)
    (stateA : X → QState (Fin d)) (stateB : Y → QState (Fin d))
    (unitA : ∀ x, normSq (stateA x) = 1) (unitB : ∀ y, normSq (stateB y) = 1) :
    QSMPProtocol X Y Bool where
  dA := 2 * d
  dB := d
  hdA := by omega
  hdB := hd
  stateA x i :=
    let p := (boolProdFinEquiv d).symm i
    if p.1 then 0 else stateA x p.2
  stateB := stateB
  unitA x := by
    dsimp only [normSq]
    rw [← Equiv.sum_comp (boolProdFinEquiv d) (fun i =>
      (if ((boolProdFinEquiv d).symm i).1 then 0 else stateA x ((boolProdFinEquiv d).symm i).2) ^ 2)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hsum : ∑ a : Fin d, (stateA x a) ^ 2 = 1 := unitA x
    simp [hsum]
  unitB := unitB
  refereeOp := OrthOp.conjEquiv (swapFlatEquiv d) (swapTestTriOp d)
  out p := ((swapFlatEquiv d).symm p).1

/-- Exact SWAP-test acceptance probability formula for `qsmpSwapTestProto`:
`Pr[out = false] = (1 + (qInner (stateA x) (stateB y)) ^ 2) / 2`. -/
theorem qsmp_swap_test_prob_false {X Y : Type} (d : Nat) (hd : 0 < d)
    (stateA : X → QState (Fin d)) (stateB : Y → QState (Fin d))
    (unitA : ∀ x, normSq (stateA x) = 1) (unitB : ∀ y, normSq (stateB y) = 1)
    (x : X) (y : Y) :
    (qsmpSwapTestProto d hd stateA stateB unitA unitB).probOf x y (fun b => !b) =
      (1 + qInner (stateA x) (stateB y) ^ 2) / 2 := by
  let P := qsmpSwapTestProto d hd stateA stateB unitA unitB
  dsimp only [QSMPProtocol.probOf, QSMPProtocol.finalState, P]
  have hsum_comp :
      (∑ p : Fin (2 * d) × Fin d,
        if !P.out p then (P.finalState x y p) ^ 2 else 0) =
      ∑ p : Bool × (Fin d × Fin d),
        if !((swapFlatEquiv d).symm (swapFlatEquiv d p)).1 then
          ((OrthOp.conjEquiv (swapFlatEquiv d) (swapTestTriOp d)).apply
            (tensorState ((qsmpSwapTestProto d hd stateA stateB unitA unitB).stateA x) (stateB y))
            (swapFlatEquiv d p)) ^ 2
        else 0 :=
    (Equiv.sum_comp (swapFlatEquiv d)
      (fun p => if !P.out p then (P.finalState x y p) ^ 2 else 0)).symm
  change (∑ p : Fin (2 * d) × Fin d,
      if !P.out p then (P.finalState x y p) ^ 2 else 0) = _
  rw [hsum_comp]
  have hfinal_eq : ∀ p : Bool × (Fin d × Fin d),
      (OrthOp.conjEquiv (swapFlatEquiv d) (swapTestTriOp d)).apply
        (tensorState ((qsmpSwapTestProto d hd stateA stateB unitA unitB).stateA x) (stateB y))
        (swapFlatEquiv d p) =
      (swapTestTriOp d).apply (fun q : Bool × (Fin d × Fin d) =>
        if q.1 then 0 else stateA x q.2.1 * stateB y q.2.2) p := by
    intro p
    rw [OrthOp.apply_conjEquiv]
    simp only [Equiv.symm_apply_apply]
    congr 1
    funext q
    cases q with
    | mk b xy =>
      cases xy with
      | mk a' b' =>
        dsimp only [tensorState, swapFlatEquiv, qsmpSwapTestProto]
        simp only [Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply]
        cases b <;> simp
  have hrewrite :
      ∑ p : Bool × (Fin d × Fin d),
        (if !((swapFlatEquiv d).symm (swapFlatEquiv d p)).1 then
          ((OrthOp.conjEquiv (swapFlatEquiv d) (swapTestTriOp d)).apply
            (tensorState ((qsmpSwapTestProto d hd stateA stateB unitA unitB).stateA x) (stateB y))
            (swapFlatEquiv d p)) ^ 2
        else 0) =
      ∑ a : Fin d, ∑ b : Fin d,
        ((stateA x a * stateB y b + stateA x b * stateB y a) / 2) ^ 2 := by
    rw [Finset.sum_congr rfl fun p _ => by
      simp only [Equiv.symm_apply_apply]
      rw [hfinal_eq p]]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add,
      Bool.not_false]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [swapTestTriOp_false_apply]
  have hprod_expand :
      ∑ a : Fin d, ∑ b : Fin d,
        ((stateA x a * stateB y b + stateA x b * stateB y a) / 2) ^ 2 =
      (1 + qInner (stateA x) (stateB y) ^ 2) / 2 := by
    have hsplit : ∀ a b : Fin d,
        ((stateA x a * stateB y b + stateA x b * stateB y a) / 2) ^ 2 =
          (stateA x a ^ 2 * stateB y b ^ 2 + stateA x b ^ 2 * stateB y a ^ 2 +
            2 * ((stateA x a * stateB y a) * (stateA x b * stateB y b))) / 4 := by
      intro a b; ring
    simp only [hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
    have hS1 : ∑ a : Fin d, ∑ b : Fin d, stateA x a ^ 2 * stateB y b ^ 2 = 1 := by
      simp only [← Finset.mul_sum, show ∑ b : Fin d, stateB y b ^ 2 = 1 from unitB y, mul_one]
      exact unitA x
    have hS2 : ∑ a : Fin d, ∑ b : Fin d, stateA x b ^ 2 * stateB y a ^ 2 = 1 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, show ∑ a : Fin d, stateB y a ^ 2 = 1 from unitB y, mul_one]
      exact unitA x
    have hS3 : ∑ a : Fin d, ∑ b : Fin d,
        2 * ((stateA x a * stateB y a) * (stateA x b * stateB y b)) =
        2 * qInner (stateA x) (stateB y) ^ 2 := by
      simp only [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      dsimp only [qInner]
      ring
    rw [hS1, hS2, hS3]
    ring
  exact hrewrite.trans hprod_expand

/-- Qubit cost bound for `qsmpSwapTestProto`: at most `2 * Nat.clog 2 d + 1` qubits. -/
theorem qsmp_swap_test_qubitCost_le {X Y : Type} (d : Nat) (hd : 0 < d)
    (stateA : X → QState (Fin d)) (stateB : Y → QState (Fin d))
    (unitA : ∀ x, normSq (stateA x) = 1) (unitB : ∀ y, normSq (stateB y) = 1) :
    QSMPQubitCost (qsmpSwapTestProto d hd stateA stateB unitA unitB) ≤ 2 * Nat.clog 2 d + 1 := by
  dsimp only [QSMPQubitCost, qsmpSwapTestProto]
  have h2d : Nat.clog 2 (2 * d) ≤ Nat.clog 2 d + 1 := by
    have hle : 2 * d ≤ 2 ^ (Nat.clog 2 d + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) d)
    calc
      Nat.clog 2 (2 * d) ≤ Nat.clog 2 (2 ^ (Nat.clog 2 d + 1)) := Nat.clog_mono_right 2 hle
      _ = Nat.clog 2 d + 1 := Nat.clog_pow 2 _ (by decide)
  omega

/-- Deterministic 1-way communication protocol `Alice → Bob` of communication cost `c` bits. -/
structure DetOneWayProtocol (X Y Sol : Type) (c : Nat) where
  -- Alice's `c`-bit message function.
  msg : X → Fin (2 ^ c)
  -- Bob's output decoder given Alice's message and Bob's local input.
  bob : Fin (2 ^ c) → Y → Sol

/-- Predicate that `P` has a `c`-bit deterministic 1-way protocol. -/
def HasDetOneWayCost (P : CommTFNPProblem) (c : Nat) : Prop :=
  ∃ π : DetOneWayProtocol P.X P.Y P.Sol c, ∀ x y, P.Verify x y (π.bob (π.msg x) y)

private def finsetPairToHalfZMod (K : Nat) (T : Finset (Fin K)) (z : ZMod (2 * K + 1)) : Bool :=
  if h2 : z.val < 2 * K then
    let j : Fin K := ⟨z.val / 2, by omega⟩
    let bit := decide (z.val % 2 = 1)
    decide (bit = decide (j ∈ T))
  else
    true

private def pairHalfZMod (K : Nat) (T : Finset (Fin K)) (j : Fin K) : ZMod (2 * K + 1) :=
  ((2 * j.val + if j ∈ T then 0 else 1 : Nat) : ZMod (2 * K + 1))

private theorem pairHalfZMod_val {K : Nat} (T : Finset (Fin K)) (j : Fin K) :
    (pairHalfZMod K T j).val = 2 * j.val + if j ∈ T then 0 else 1 := by
  dsimp only [pairHalfZMod]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := j.isLt; split_ifs <;> omega

private theorem pairHalfZMod_injective {K : Nat} (T : Finset (Fin K)) :
    Function.Injective (pairHalfZMod K T) := by
  intro j₁ j₂ hij
  have hv := congrArg ZMod.val hij
  rw [pairHalfZMod_val, pairHalfZMod_val] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private theorem finsetPairToHalfZMod_pairHalfZMod {K : Nat} (T : Finset (Fin K)) (j : Fin K) :
    finsetPairToHalfZMod K T (pairHalfZMod K T j) = false := by
  have hv := pairHalfZMod_val T j
  have hlt2 : (pairHalfZMod K T j).val < 2 * K := by rw [hv]; have := j.isLt; split_ifs <;> omega
  dsimp only [finsetPairToHalfZMod]
  by_cases h2 : (pairHalfZMod K T j).val < 2 * K
  · simp only [h2, ↓reduceDIte]
    have hdiv : (pairHalfZMod K T j).val / 2 = j.val := by rw [hv]; split_ifs <;> omega
    have hj' : (⟨(pairHalfZMod K T j).val / 2, by omega⟩ : Fin K) = j := Fin.ext hdiv
    rw [hj']
    by_cases hj : j ∈ T
    · have hmod : (pairHalfZMod K T j).val % 2 = 0 := by rw [hv]; simp [hj]
      simp [hj, hmod]
    · have hmod : (pairHalfZMod K T j).val % 2 = 1 := by rw [hv]; simp [hj]
      simp [hj, hmod]
  · exact absurd hlt2 h2

private theorem finsetPairToHalfZMod_odd {K : Nat} (T : Finset (Fin K)) (j : Fin K) :
    finsetPairToHalfZMod K T ((2 * j.val + 1 : Nat) : ZMod (2 * K + 1)) = decide (j ∈ T) := by
  let z0 : ZMod (2 * K + 1) := ((2 * j.val + 1 : Nat) : ZMod (2 * K + 1))
  have hz0_val : z0.val = 2 * j.val + 1 := by
    dsimp only [z0]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have := j.isLt; omega
  have hz0_lt : z0.val < 2 * K := by rw [hz0_val]; have := j.isLt; omega
  dsimp only [finsetPairToHalfZMod]
  split_ifs with h2
  · have hdiv : z0.val / 2 = j.val := by rw [hz0_val]; omega
    have hmod : z0.val % 2 = 1 := by rw [hz0_val]; omega
    have hj' : (⟨z0.val / 2, by omega⟩ : Fin K) = j := Fin.ext hdiv
    rw [hj', hmod]
    simp
  · exact absurd hz0_lt h2

private theorem finsetPairToHalfZMod_bad_eq {K : Nat} (T : Finset (Fin K)) :
    badNullCount (finsetPairToHalfZMod K T) = K := by
  have hle : badNullCount (finsetPairToHalfZMod K T) ≤ K := by
    have hsub : badNullSet (finsetPairToHalfZMod K T) ⊆
        (Finset.univ : Finset (Fin K)).image (pairHalfZMod K T) := by
      intro z hz
      rw [badNullSet, Finset.mem_filter] at hz
      have hzf : finsetPairToHalfZMod K T z = false := hz.2
      dsimp only [finsetPairToHalfZMod] at hzf
      split_ifs at hzf with h2
      · let j : Fin K := ⟨z.val / 2, by omega⟩
        have hmod : z.val % 2 = if j ∈ T then 0 else 1 := by
          by_cases hj : j ∈ T
          · have hneq : decide (z.val % 2 = 1) ≠ true := by simpa [j, hj] using hzf
            have hm := z.val.mod_lt (by decide : 0 < 2)
            simp only [hj, ↓reduceIte]
            by_contra h0
            exact hneq (decide_eq_true (by omega))
          · have heq : decide (z.val % 2 = 1) = true := by simpa [j, hj] using hzf
            simp only [hj, ↓reduceIte]
            exact of_decide_eq_true heq
        rw [Finset.mem_image]
        refine ⟨j, Finset.mem_univ j, ?_⟩
        apply ZMod.val_injective (2 * K + 1)
        rw [pairHalfZMod_val, ← hmod]
        exact Nat.div_add_mod z.val 2
    calc
      badNullCount (finsetPairToHalfZMod K T)
          ≤ ((Finset.univ : Finset (Fin K)).image (pairHalfZMod K T)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
      _ = K := Fintype.card_fin K
  have hge : K ≤ badNullCount (finsetPairToHalfZMod K T) := by
    let im := (Finset.univ : Finset (Fin K)).image (pairHalfZMod K T)
    have him_sub : im ⊆ badNullSet (finsetPairToHalfZMod K T) := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨j, _, rfl⟩
      rw [badNullSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, finsetPairToHalfZMod_pairHalfZMod T j⟩
    calc
      K = (Finset.univ : Finset (Fin K)).card := (Fintype.card_fin K).symm
      _ = im.card := (Finset.card_image_of_injective _ (pairHalfZMod_injective T)).symm
      _ ≤ badNullCount (finsetPairToHalfZMod K T) := Finset.card_le_card him_sub
  omega

private theorem finsetPairToHalfZMod_injective {K : Nat} {T₁ T₂ : Finset (Fin K)}
    (heq : finsetPairToHalfZMod K T₁ = finsetPairToHalfZMod K T₂) : T₁ = T₂ := by
  ext j
  have h1 := finsetPairToHalfZMod_odd T₁ j
  have h2 := finsetPairToHalfZMod_odd T₂ j
  have he := congrFun heq ((2 * j.val + 1 : Nat) : ZMod (2 * K + 1))
  rw [h1, h2] at he
  exact decide_eq_decide.mp he

private theorem card_true_eq_sub_badNullCount {q : Nat} [NeZero q] (f : ZMod q → Bool) :
    (Finset.univ.filter fun z => f z = true).card + badNullCount f = q := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod q)))
    (p := fun z => f z = true)
  have hu : (Finset.univ : Finset (ZMod q)).card = q := ZMod.card q
  have hbad_eq : badNullCount f =
      (Finset.univ.filter fun z => ¬ f z = true).card := by
    dsimp only [badNullCount, badNullSet]
    congr 1; ext z; cases f z <;> simp
  omega

/-- Single-block `d = 0` Reed–Solomon `BiNC` parameters over `ZMod (2 * K + 1)`. -/
def singleBlockBiNCParams (K : Nat) (hq : Nat.Prime (2 * K + 1)) : BiNCParams where
  q := 2 * K + 1
  hq := hq
  mA := 1
  mB := 1
  d := 0
  evalA := fun _ => 0
  evalB := fun _ => 0

/-- Arithmetic guard showing `singleBlockBiNCParams K hq` with `rA = rB = K` satisfies
`mA * K + mB * K < q`. -/
theorem singleBlock_guard (K : Nat) (hq : Nat.Prime (2 * K + 1)) :
    (singleBlockBiNCParams K hq).mA * K + (singleBlockBiNCParams K hq).mB * K <
      (singleBlockBiNCParams K hq).q := by
  dsimp only [singleBlockBiNCParams]
  omega

/-- **Unconditional `Ω(q)` 1-Way Classical Exponential Lower Bound on `BiNC` (`biNC_detOneWay_exp_lb`):**
for any prime `q = 2 * K + 1` and dense-block single-coordinate `BiNC` parameters `(mA = 1, mB = 1, d = 0, rA = rB = K)`
(where input bit-length is `O(q)`), every deterministic 1-way protocol solving `biNCDenseProb` requires
`2 ^ K ≤ 2 ^ c`, hence `K ≤ c`. -/
theorem biNC_detOneWay_exp_lb (K : Nat) (hq : Nat.Prime (2 * K + 1)) (c : Nat)
    (h1way : HasDetOneWayCost
      (biNCDenseProb (singleBlockBiNCParams K hq) K K (singleBlock_guard K hq)) c) :
    K ≤ c := by
  classical
  obtain ⟨π, hsolve⟩ := h1way
  let enc : Finset (Fin K) →
      (biNCDenseProb (singleBlockBiNCParams K hq) K K (singleBlock_guard K hq)).X := fun T =>
    ⟨fun _ => finsetPairToHalfZMod K T, fun _ => le_of_eq (finsetPairToHalfZMod_bad_eq T)⟩
  have henc_inj : Function.Injective (fun T : Finset (Fin K) => π.msg (enc T)) := by
    intro T₁ T₂ hmsg
    by_contra hne
    have hfn_ne : finsetPairToHalfZMod K T₁ ≠ finsetPairToHalfZMod K T₂ :=
      fun h => hne (finsetPairToHalfZMod_injective h)
    let A₁ : Finset (ZMod (2 * K + 1)) :=
      Finset.univ.filter fun z => finsetPairToHalfZMod K T₁ z = true
    let A₂ : Finset (ZMod (2 * K + 1)) :=
      Finset.univ.filter fun z => finsetPairToHalfZMod K T₂ z = true
    have hA1_eq : A₁.card = K + 1 := by
      have hp := card_true_eq_sub_badNullCount (finsetPairToHalfZMod K T₁)
      have hb := finsetPairToHalfZMod_bad_eq T₁
      change A₁.card + badNullCount (finsetPairToHalfZMod K T₁) = 2 * K + 1 at hp
      omega
    have hA2_eq : A₂.card = K + 1 := by
      have hp := card_true_eq_sub_badNullCount (finsetPairToHalfZMod K T₂)
      have hb := finsetPairToHalfZMod_bad_eq T₂
      change A₂.card + badNullCount (finsetPairToHalfZMod K T₂) = 2 * K + 1 at hp
      omega
    have hA12_ne : A₁ ≠ A₂ := by
      intro heq
      apply hfn_ne
      funext z
      have hz := congrArg (fun s : Finset (ZMod (2 * K + 1)) => z ∈ s) heq
      have hmem : (z ∈ A₁) ↔ (z ∈ A₂) := iff_of_eq hz
      simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : finsetPairToHalfZMod K T₁ z <;> cases h2 : finsetPairToHalfZMod K T₂ z
      · rfl
      · simp [h1, h2] at hmem
      · simp [h1, h2] at hmem
      · rfl
    have hinter_lt : (A₁ ∩ A₂).card < K + 1 := by
      by_contra hge
      have hle1 : (A₁ ∩ A₂).card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_left
      have heq1 : A₁ ∩ A₂ = A₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub12 : A₁ ⊆ A₂ := heq1 ▸ Finset.inter_subset_right
      exact hA12_ne (Finset.eq_of_subset_of_card_le hsub12 (by omega))
    have hcompl : K + 1 ≤ (Finset.univ \ (A₁ ∩ A₂)).card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
      have hu : (Finset.univ : Finset (ZMod (2 * K + 1))).card = 2 * K + 1 := ZMod.card (2 * K + 1)
      omega
    obtain ⟨B₀, hB0_sub, hB0_card⟩ := Finset.exists_subset_card_eq hcompl
    let bB₀ : ZMod (2 * K + 1) → Bool := fun z => decide (z ∈ B₀)
    let y : (biNCDenseProb (singleBlockBiNCParams K hq) K K (singleBlock_guard K hq)).Y :=
      ⟨fun _ => bB₀, fun _ => by
        dsimp only [singleBlockBiNCParams, badNullCount]
        have heq_filter : badNullSet bB₀ = Finset.univ \ B₀ := by
          ext z; simp [badNullSet, bB₀]
        rw [heq_filter, Finset.card_sdiff, Finset.inter_univ]
        have hu : (Finset.univ : Finset (ZMod (2 * K + 1))).card = 2 * K + 1 :=
          ZMod.card (2 * K + 1)
        omega⟩
    have hv1 := hsolve (enc T₁) y
    have hv2 := hsolve (enc T₂) y
    have hmsg' : π.msg (enc T₁) = π.msg (enc T₂) := hmsg
    rw [hmsg'] at hv1
    let sol := π.bob (π.msg (enc T₂)) y
    have hsol1 : biNCVerify (singleBlockBiNCParams K hq) (enc T₁).1 y.1 sol := hv1
    have hsol2 : biNCVerify (singleBlockBiNCParams K hq) (enc T₂).1 y.1 sol := hv2
    let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    let zstar : ZMod (2 * K + 1) := coeffsEval 0 sol 0
    have hz1 : zstar ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsol1.1 idx0⟩
    have hz2 : zstar ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsol2.1 idx0⟩
    have hzb_bool : bB₀ zstar = true := hsol2.2 idx0
    have hzb : zstar ∈ B₀ := of_decide_eq_true hzb_bool
    have hz_sdiff := hB0_sub hzb
    rw [Finset.mem_sdiff, Finset.mem_inter] at hz_sdiff
    exact hz_sdiff.2 ⟨hz1, hz2⟩
  have hcard_le : Fintype.card (Finset (Fin K)) ≤ Fintype.card (Fin (2 ^ c)) :=
    Fintype.card_le_of_injective _ henc_inj
  have hcard_pow : 2 ^ K = Fintype.card (Finset (Fin K)) := by
    rw [Fintype.card_finset, Fintype.card_fin]
  have hc_pow : 2 ^ K ≤ 2 ^ c :=
    le_trans (le_of_eq hcard_pow) (le_trans hcard_le (by rw [Fintype.card_fin]))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc_pow

/-- **Unconditional 2-Way Deterministic Fooling-Set Lower Bound (`detComm_equality_lower_bound`):**
for `M`-bit inputs (`X = Y = Fin M → Bool`), any deterministic two-way protocol `DetCommProtocol`
computing equality `fun x y => decide (x = y)` requires at least `M` bits of communication (while
`qsmpSwapTestProto` evaluates inner products on `phaseState` in `2 * n + 1` qubits when `M = 2 ^ n`). -/
theorem detComm_equality_lower_bound (M c : Nat)
    (hcc : HasCCCost (fun (x y : Fin M → Bool) => decide (x = y)) c) : M ≤ c := by
  classical
  obtain ⟨π, hcost, hcomp⟩ := hcc
  let P := detComm_to_rectPartition π hcomp
  let diagRect : (Fin M → Bool) → MonoRect (Fin M → Bool) (Fin M → Bool) Bool :=
    fun x => Classical.choose (P.covers x x)
  have hdiag_mem : ∀ x, diagRect x ∈ P.parts := fun x => (Classical.choose_spec (P.covers x x)).1
  have hdiag_in : ∀ x, (diagRect x).mem x x = true :=
    fun x => (Classical.choose_spec (P.covers x x)).2
  have hinj : ∀ x₁ x₂ : Fin M → Bool, diagRect x₁ = diagRect x₂ → x₁ = x₂ := by
    intro x₁ x₂ heq
    have hm1 := hdiag_in x₁
    have hm2 := hdiag_in x₂
    have hmix : (diagRect x₁).mem x₁ x₂ = true := by
      simp only [MonoRect.mem, Bool.and_eq_true] at hm1 hm2 ⊢
      refine ⟨hm1.1, ?_⟩
      rw [heq]
      exact hm2.2
    have hmono := P.monochromatic _ (hdiag_mem x₁) x₁ x₂ hmix
    have hval1 : (diagRect x₁).val = true := by
      have h1 := P.monochromatic _ (hdiag_mem x₁) x₁ x₁ hm1
      simpa using h1.symm
    rw [hval1] at hmono
    exact of_decide_eq_true hmono
  let f : (Fin M → Bool) → {rc : MonoRect (Fin M → Bool) (Fin M → Bool) Bool // rc ∈ P.parts} :=
    fun x => ⟨diagRect x, hdiag_mem x⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ h => hinj x₁ x₂ (congrArg Subtype.val h)
  have hcard_le : Fintype.card (Fin M → Bool) ≤ P.parts.length := by
    let g : {rc : MonoRect (Fin M → Bool) (Fin M → Bool) Bool // rc ∈ P.parts} →
        {rc : MonoRect (Fin M → Bool) (Fin M → Bool) Bool // rc ∈ P.parts.toFinset} :=
      fun rc => ⟨rc.1, List.mem_toFinset.mpr rc.2⟩
    have hg_inj : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
    calc
      Fintype.card (Fin M → Bool) ≤ Fintype.card {rc // rc ∈ P.parts} :=
        Fintype.card_le_of_injective f hf_inj
      _ ≤ Fintype.card {rc // rc ∈ P.parts.toFinset} :=
        Fintype.card_le_of_injective g hg_inj
      _ = P.parts.toFinset.card := Fintype.card_coe P.parts.toFinset
      _ ≤ P.parts.length := List.toFinset_card_le P.parts
  have hlen_le : P.parts.length ≤ 2 ^ c := by
    have hsz : P.size ≤ 2 ^ π.ccCost := by
      dsimp only [P]
      rw [PNP.DeterministicQueryLiftingCore.detComm_to_rectPartition_size]
      exact π.leafCount_le_two_pow_ccCost
    exact le_trans hsz (Nat.pow_le_pow_right (by decide) hcost)
  have hpow : 2 ^ M ≤ 2 ^ c := by
    calc
      2 ^ M = Fintype.card (Fin M → Bool) := by simp [Fintype.card_bool, Fintype.card_fin]
      _ ≤ P.parts.length := hcard_le
      _ ≤ 2 ^ c := hlen_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-! ## Section 4: `BPP^{cc}` Monochromatic Covers, Unconditional Summary, & GGJL STOC '25 Interface -/

/-- Bounded-error public-coin randomized two-way communication bound `R_{1/3}(R) ≤ c` for a
total search relation `R : X → Y → Sol → Prop`. -/
def HasBPPRelCost {X Y Sol : Type} (R : X → Y → Sol → Prop) (c : Nat) : Prop :=
  ∃ (π : PubRandProtocol X Y Sol),
    π.cost ≤ c ∧
    ∀ x y, 3 * countFin (fun r => !@decide (R x y ((π.prot r).eval x y)) (Classical.propDecidable _)) ≤
      π.R

/-- Every `c`-bit two-way `BPP^{cc}` protocol (`HasBPPCost f c`) yields, on every public coin
outcome `r`, an unambiguous monochromatic rectangle partition of the `r`-th deterministic branch's
`b`-preimage of size at most `2 ^ c`. -/
theorem bpp_perCoin_unambigRectPartition {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (hbpp : HasBPPCost f c) (b : Bool) :
    ∃ π : PubRandProtocol X Y Bool,
      π.cost ≤ c ∧
      (∀ r : Fin π.R, ∃ P : UnambigRectPartition (fun x y => (π.prot r).eval x y) b,
        P.size ≤ 2 ^ c) ∧
      (∀ x y, 3 * countFin (fun r => (π.prot r).eval x y != f x y) ≤ π.R) := by
  obtain ⟨π, hcost, herr⟩ := hbpp
  refine ⟨π, hcost, fun r => detComm_to_unambigRectPartition b
    ⟨π.prot r, le_trans (π.cost_le r) hcost, fun _ _ => rfl⟩, herr⟩

/-- Every `c`-bit two-way `BPP^{cc}` search protocol (`HasBPPRelCost R c`) yields, on every public
coin outcome `r`, a disjoint monochromatic rectangle partition of size at most `2 ^ c` on `X × Y`
together with worst-case error probability at most `1 / 3`. -/
theorem bppRel_perCoin_leafPartition {X Y Sol : Type} {R : X → Y → Sol → Prop} {c : Nat}
    (hbpp : HasBPPRelCost R c) :
    ∃ π : PubRandProtocol X Y Sol,
      π.cost ≤ c ∧
      (∀ r : Fin π.R, ∃ P : MonoRectPartition (fun x y => (π.prot r).eval x y),
        P.size ≤ 2 ^ c) ∧
      (∀ x y, 3 * countFin
        (fun r => !@decide (R x y ((π.prot r).eval x y)) (Classical.propDecidable _)) ≤ π.R) := by
  obtain ⟨π, hcost, herr⟩ := hbpp
  refine ⟨π, hcost, fun r => ?_, herr⟩
  let πr := π.prot r
  have hcomp : πr.ComputesFn πr.eval := fun _ _ => rfl
  refine ⟨detComm_to_rectPartition πr hcomp, ?_⟩
  have hsz : (detComm_to_rectPartition πr hcomp).size = πr.leafCount :=
    PNP.DeterministicQueryLiftingCore.detComm_to_rectPartition_size πr hcomp
  exact le_trans (hsz.le.trans πr.leafCount_le_two_pow_ccCost)
    (Nat.pow_le_pow_right (by decide) (le_trans (π.cost_le r) hcost))

/-- Asymptotic `CommTFNPFamily` built from Reed–Solomon `BiNC` parameter schedule `params`. -/
def biNCFamily (params : Nat → BiNCParams) : CommTFNPFamily where
  prob n := biNCTotalProb (params n)
  inputBits n := ((params n).mA + (params n).mB) * (params n).q

/-- Bounded-error public-coin randomized `BPP^{cc}` membership predicate for total communication
search problem families (`polylog(inputBits)` bits). -/
def InBPPccRel (F : CommTFNPFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧
    ∀ n : Nat, HasBPPRelCost (F.prob n).Verify (cost n)

private theorem two_mul_sq_add_two_mul_lt_two_pow (z : Nat) :
    2 * (z + 7) * (z + 7) + 2 * (z + 7) < 2 ^ (z + 7) := by
  induction z with
  | zero => decide
  | succ z ih =>
    have hstep : 2 * (z + 1 + 7) * (z + 1 + 7) + 2 * (z + 1 + 7) =
        (2 * (z + 7) * (z + 7) + 2 * (z + 7)) + (4 * (z + 7) + 4) := by ring
    have hdom : 4 * (z + 7) + 4 ≤ 2 * (z + 7) * (z + 7) + 2 * (z + 7) := by nlinarith
    have hpow : 2 ^ (z + 1 + 7) = 2 * 2 ^ (z + 7) := by
      rw [show z + 1 + 7 = (z + 7) + 1 by ring, Nat.pow_succ]; ring
    omega

private theorem exp_poly_bound_helper (B k m : Nat) (h7 : 7 ≤ m)
    (hB : B ≤ m) (hk : k ≤ m) :
    B + (2 * m + 1) * k < 2 ^ m := by
  have hm_eq : m = (m - 7) + 7 := by omega
  have hquad : 2 * m * m + 2 * m < 2 ^ m := by
    have hq := two_mul_sq_add_two_mul_lt_two_pow (m - 7)
    rwa [← hm_eq] at hq
  have hmul : (2 * m + 1) * k ≤ (2 * m + 1) * m := Nat.mul_le_mul_left _ hk
  have hid : m + (2 * m + 1) * m = 2 * m * m + 2 * m := by ring
  omega

private theorem poly_lt_two_pow_sqrt (r C k N₀ : Nat) :
    ∃ n ≥ N₀, r * (C * (n + 1) ^ k) < 2 ^ (Nat.sqrt n) := by
  let B := Nat.clog 2 (r * (C + 1) + 1)
  let L := Nat.clog 2 (N₀ + 1)
  obtain ⟨m, hmB, hmk, hmL, hm7⟩ :
      ∃ m : Nat, B ≤ m ∧ k ≤ m ∧ L ≤ m ∧ 7 ≤ m :=
    ⟨max B (max k L) + 7,
      le_trans (le_max_left _ _) (Nat.le_add_right _ 7),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_right _ 7),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_add_right _ 7),
      Nat.le_add_left 7 _⟩
  let y := 2 ^ m
  let n := y * y
  have hn_sqrt : Nat.sqrt n = y := Nat.sqrt_eq y
  have hn_ge : N₀ ≤ n := by
    have h1 : N₀ + 1 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ L ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hmL
    have h3 : 1 ≤ y := Nat.one_le_two_pow
    have h4 : y ≤ n := Nat.le_mul_of_pos_right y h3
    exact Nat.le_trans (Nat.le_of_succ_le (Nat.le_trans h1 h2)) h4
  have hrc : r * C < 2 ^ B := by
    have hle : r * (C + 1) + 1 ≤ 2 ^ B := Nat.le_pow_clog (by decide) _
    have hlt1 : r * C < r * (C + 1) + 1 := by
      have : r * (C + 1) = r * C + r := by ring
      omega
    exact lt_of_lt_of_le hlt1 hle
  have hn1 : n + 1 ≤ 2 ^ (2 * m + 1) := by
    have hpow : n = 2 ^ (2 * m) := by
      dsimp only [n, y]
      rw [← Nat.pow_add, Nat.two_mul]
    have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    have h2 : 2 ^ (2 * m + 1) = 2 ^ (2 * m) + 2 ^ (2 * m) := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow, h2]
    exact Nat.add_le_add_left h1 _
  have hexp_lt : B + (2 * m + 1) * k < y := exp_poly_bound_helper B k m hm7 hmB hmk
  refine ⟨n, hn_ge, ?_⟩
  rw [hn_sqrt]
  calc
    r * (C * (n + 1) ^ k)
        = (r * C) * (n + 1) ^ k := by ring
    _ ≤ (r * C) * (2 ^ (2 * m + 1)) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 k)
    _ < 2 ^ B * (2 ^ (2 * m + 1)) ^ k :=
          Nat.mul_lt_mul_of_pos_right hrc (pow_pos (pow_pos (by decide : 0 < 2) (2 * m + 1)) k)
    _ = 2 ^ (B + (2 * m + 1) * k) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ < 2 ^ y := Nat.pow_lt_pow_right (by decide) hexp_lt

/-- **Unconditional Core of Göös–Gur–Jain–Li (`ggjl_bipartite_null_codeword_core`):**
packages the complete assumption-free formalization in Sections 1–4:
1. Reed–Solomon `BiNC` union-bound totality (`biNC_union_bound_total`) & `𝔽_5` `decide` witness;
2. Unique (`ℓ = 1`) and Johnson (`rs_list_recovery_johnson_bound`) Reed–Solomon list-recovery;
3. `QSMPProtocol` unitarity (`qsmp_total_prob_eq_one`), inductive `n`-qubit Walsh–Hadamard
   transform (`walshOp_phaseState_linear`), and exact SWAP-test acceptance probability;
4. Unconditional `Ω(q)` 1-way exponential lower bound on dense `BiNC` (`biNC_detOneWay_exp_lb`)
   and `2^n`-bit 2-way deterministic equality fooling-set bound (`detComm_equality_lower_bound`),
   plus per-coin monochromatic rectangle decomposition (`bppRel_perCoin_leafPartition`) for any
   `HasBPPRelCost` protocol. -/
theorem ggjl_bipartite_null_codeword_core :
    (∀ (P : BiNCParams) (nullA : Fin P.mA → ZMod P.q → Bool)
        (nullB : Fin P.mB → ZMod P.q → Bool),
      (∑ i : Fin P.mA, badNullCount (nullA i)) +
        (∑ j : Fin P.mB, badNullCount (nullB j)) < P.q →
      ∃ c : Fin (P.d + 1) → ZMod P.q, biNCVerify P nullA nullB c) ∧
    (biNCVerify f5BiNCParams f5AliceNull f5BobNull ![1, 2]) ∧
    (∀ (q : Nat) [Fact (Nat.Prime q)] (S : Finset (ZMod q)) (d t : Nat),
      S.card + d < 2 * t → IsRSListRecoverable S d t 1 1) ∧
    (∀ (q : Nat) [Fact (Nat.Prime q)] (S : Finset (ZMod q)) (d ℓ : Nat),
      0 < S.card → 2 * ℓ * d ≤ S.card → IsRSListRecoverable S d S.card ℓ (2 * ℓ)) ∧
    (∀ (n : Nat) (c : Bool) (s : Fin (2 ^ n)),
      ((walshOp n).apply (phaseState (fun a => xor c (walshSign n s a))) s) ^ 2 = 1) ∧
    (∀ (K : Nat) (hq : Nat.Prime (2 * K + 1)) (c : Nat),
      HasDetOneWayCost (biNCDenseProb (singleBlockBiNCParams K hq) K K (singleBlock_guard K hq)) c →
        K ≤ c) ∧
    (∀ M c : Nat,
      HasCCCost (fun (x y : Fin M → Bool) => decide (x = y)) c → M ≤ c) :=
  ⟨fun P nullA nullB h => biNC_union_bound_total P nullA nullB h,
   f5BiNC_decide_witness.1,
   fun _ _ S _ _ ht => rs_list_recovery_unique S ht,
   fun _ _ S _ _ hS hd => rs_list_recovery_double_rate_bound S hS hd,
   fun _ c s => walshOp_phaseState_linear c s,
   fun K hq c h1w => biNC_detOneWay_exp_lb K hq c h1w,
   fun M c hcc => detComm_equality_lower_bound M c hcc⟩

/-- Explicit hypothesis structure encapsulating the Göös–Gur–Jain–Li (*STOC* 2025) full
two-way `Q^{SMP}` vs. `BPP^{cc}` separation on Reed–Solomon `BiNC`.

Note the input-size scaling requirement: `2 ^ n ≤ (params n).q` gives exponential classical input
length `inputBits n ≥ 2 ^ n` while `(params n).q ≤ 2 ^ (C₁ * (n + 1) ^ k₁)` and
`mA + mB ≤ C₀ * (n + 1) ^ k₀` make `polylog(inputBits n) = poly(n)`. Under these conditions,
`InQSMP` uses `poly(n)` qubits whereas any 2-way `BPP^{cc}` protocol requires `2^{n^{Ω(1)}}` bits. -/
structure GGJLFullBiNCAdvantageHypothesis where
  -- Security-parameterized `BiNC` problem sequence.
  params : Nat → BiNCParams
  -- Constants certifying exponential-vs-polylog input scaling `(q ≥ 2^n)` and `poly(n)` blocks.
  C0 : Nat
  k0 : Nat
  C1 : Nat
  k1 : Nat
  -- Block counts grow at most polynomially and field size `q` lies in `[2^n, 2^{poly(n)}]`.
  scaling : ∀ n : Nat,
    2 ^ n ≤ (params n).q ∧
    1 ≤ (params n).mA ∧ 1 ≤ (params n).mB ∧
    (params n).mA + (params n).mB ≤ C0 * (n + 1) ^ k0 ∧
    (params n).q ≤ 2 ^ (C1 * (n + 1) ^ k1)
  -- `Q^{SMP}` upper bound: `biNCFamily params` is solved in `polylog(inputBits) = poly(n)` qubits
  -- with error `≤ 1 / 3`.
  qsmp_upper : InQSMP (biNCFamily params)
  -- Subexponential `2^{Ω(√n)}` 2-way public-coin `BPP^{cc}` communication lower bound.
  r : Nat
  N0 : Nat
  hr_pos : 1 ≤ r
  bpp_lower : ∀ n ≥ N0, ∀ c : Nat,
    r * c < 2 ^ (Nat.sqrt n) → ¬ HasBPPRelCost (biNCTotalProb (params n)).Verify c

/-- **Conditional Göös–Gur–Jain–Li Separation (`ggjl_quantum_tfnp_comm_advantage_of_hyp`):**
under `GGJLFullBiNCAdvantageHypothesis`, the `BiNC` `CommTFNPFamily` lies in `Q^{SMP}` (hence
uses `poly(n)` qubits on `2^{Ω(n)}`-bit inputs), yet lies strictly outside `InBPPccRel` and `InFPcc`
and rules out every `poly(n)`-bit two-way `BPP^{cc}` protocol. -/
theorem ggjl_quantum_tfnp_comm_advantage_of_hyp (H : GGJLFullBiNCAdvantageHypothesis) :
    ∃ F : CommTFNPFamily,
      (∀ n : Nat, 2 ^ (n + 1) ≤ F.inputBits n) ∧
      InQSMP F ∧
      ¬ InBPPccRel F ∧
      ¬ InFPcc F ∧
      (∀ C k : Nat, ∃ n : Nat, ¬ HasBPPRelCost (F.prob n).Verify (C * (n + 1) ^ k)) := by
  let F := biNCFamily H.params
  have hbits_ge : ∀ n : Nat, 2 ^ (n + 1) ≤ F.inputBits n := by
    intro n
    obtain ⟨hq, hmA, hmB, _, _⟩ := H.scaling n
    have h2 : 2 ≤ (H.params n).mA + (H.params n).mB := by omega
    have hmul : 2 * 2 ^ n ≤ ((H.params n).mA + (H.params n).mB) * (H.params n).q :=
      Nat.mul_le_mul h2 hq
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
    simpa [F, biNCFamily, hp] using hmul
  have hbits_le : ∀ n : Nat,
      F.inputBits n + 2 ≤ 2 ^ (H.C0 * (n + 1) ^ H.k0 + H.C1 * (n + 1) ^ H.k1 + 2) := by
    intro n
    obtain ⟨_, _, _, hm, hq⟩ := H.scaling n
    have hm2 : (H.params n).mA + (H.params n).mB ≤ 2 ^ (H.C0 * (n + 1) ^ H.k0) := by
      have hlin : H.C0 * (n + 1) ^ H.k0 < 2 ^ (H.C0 * (n + 1) ^ H.k0) :=
        Nat.lt_two_pow_self
      omega
    have hmul : F.inputBits n ≤ 2 ^ (H.C0 * (n + 1) ^ H.k0 + H.C1 * (n + 1) ^ H.k1) := by
      calc
        F.inputBits n = ((H.params n).mA + (H.params n).mB) * (H.params n).q := rfl
        _ ≤ 2 ^ (H.C0 * (n + 1) ^ H.k0) * 2 ^ (H.C1 * (n + 1) ^ H.k1) :=
              Nat.mul_le_mul hm2 hq
        _ = 2 ^ (H.C0 * (n + 1) ^ H.k0 + H.C1 * (n + 1) ^ H.k1) := (Nat.pow_add _ _ _).symm
    have hpos : 1 ≤ 2 ^ (H.C0 * (n + 1) ^ H.k0 + H.C1 * (n + 1) ^ H.k1) := Nat.one_le_two_pow
    have h4 : 2 ^ (H.C0 * (n + 1) ^ H.k0 + H.C1 * (n + 1) ^ H.k1 + 2) =
        4 * 2 ^ (H.C0 * (n + 1) ^ H.k0 + H.C1 * (n + 1) ^ H.k1) := by
      rw [Nat.pow_add]; ring
    omega
  have hlog_poly : ∃ A e : Nat, ∀ n : Nat,
      Nat.log 2 (F.inputBits n + 2) + 1 ≤ A * (n + 1) ^ e := by
    refine ⟨H.C0 + H.C1 + 3, H.k0 + H.k1, fun n => ?_⟩
    have hlog_le : Nat.log 2 (F.inputBits n + 2) ≤
        H.C0 * (n + 1) ^ H.k0 + H.C1 * (n + 1) ^ H.k1 + 2 := by
      have hmon := Nat.log_mono_right (b := 2) (hbits_le n)
      have h2 := @Nat.log_pow 2 (by decide : 1 < 2)
        (H.C0 * (n + 1) ^ H.k0 + H.C1 * (n + 1) ^ H.k1 + 2)
      omega
    have hk0 : (n + 1) ^ H.k0 ≤ (n + 1) ^ (H.k0 + H.k1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have hk1 : (n + 1) ^ H.k1 ≤ (n + 1) ^ (H.k0 + H.k1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    have h1 : 1 ≤ (n + 1) ^ (H.k0 + H.k1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hno_poly_bpp : ∀ C k : Nat, ∃ n : Nat,
      ¬ HasBPPRelCost (F.prob n).Verify (C * (n + 1) ^ k) := by
    intro C k
    obtain ⟨n, hn_ge, hn_lt⟩ := poly_lt_two_pow_sqrt H.r C k H.N0
    exact ⟨n, H.bpp_lower n hn_ge (C * (n + 1) ^ k) hn_lt⟩
  have hno_bppcc : ¬ InBPPccRel F := by
    rintro ⟨cost, ⟨C, d, hcost_le⟩, hbpp⟩
    obtain ⟨A, e, hlog⟩ := hlog_poly
    let Ctot := C * A ^ d
    let ktot := e * d
    obtain ⟨n, hnot⟩ := hno_poly_bpp Ctot ktot
    have hle_n : cost n ≤ Ctot * (n + 1) ^ ktot := by
      have h1 := hcost_le n
      have h2 : (Nat.log 2 (F.inputBits n + 2) + 1) ^ d ≤ (A * (n + 1) ^ e) ^ d :=
        Nat.pow_le_pow_left (hlog n) d
      have h3 : (A * (n + 1) ^ e) ^ d = A ^ d * (n + 1) ^ (e * d) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      calc
        cost n ≤ C * (Nat.log 2 (F.inputBits n + 2) + 1) ^ d := h1
        _ ≤ C * (A ^ d * (n + 1) ^ (e * d)) := Nat.mul_le_mul_left C (h2.trans_eq h3)
        _ = Ctot * (n + 1) ^ ktot := by dsimp only [Ctot, ktot]; ring
    obtain ⟨π, hcost_n, herr⟩ := hbpp n
    exact hnot ⟨π, le_trans hcost_n hle_n, herr⟩
  have hno_fpcc : ¬ InFPcc F := by
    rintro ⟨cost, hpl, hdet⟩
    apply hno_bppcc
    refine ⟨cost, hpl, fun n => ?_⟩
    obtain ⟨π, hcost_n, hsolve⟩ := hdet n
    let pubπ : PubRandProtocol (F.prob n).X (F.prob n).Y (F.prob n).Sol :=
      { R := 1
        hR := by decide
        prot := fun _ => π
        cost := π.ccCost
        cost_le := fun _ => le_refl _ }
    refine ⟨pubπ, hcost_n, fun x y => ?_⟩
    have hok : @decide ((F.prob n).Verify x y (π.eval x y)) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) (hsolve x y)
    have hzero : countFin (fun _ : Fin 1 =>
        !@decide ((F.prob n).Verify x y (π.eval x y)) (Classical.propDecidable _)) = 0 := by
      dsimp only [countFin]
      simp [hok]
    change 3 * countFin (fun _ : Fin 1 =>
        !@decide ((F.prob n).Verify x y (π.eval x y)) (Classical.propDecidable _)) ≤ 1
    rw [hzero]
    omega
  exact ⟨F, hbits_ge, H.qsmp_upper, hno_bppcc, hno_fpcc, hno_poly_bpp⟩

end PNP.GGJLQuantumTFNPCommAdvantageCore
