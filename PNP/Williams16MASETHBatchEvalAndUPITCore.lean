/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WilliamsPolynomialMethod
import PNP.IPZSERFReductionsAndETHSETH
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `MA`-`SETH` Refutation via Curve Batch Evaluation & `UPIT ⇒ ¬NSETH` (`Williams '16`)

Formalizes the interactive-proof and fine-grained identity-testing algorithms of Richard Ryan
Williams (2016), *"Strong ETH Breaks with Merlin and Arthur: Short Non-Interactive Proofs of Batch
Evaluation"*, *Proceedings of the 31st Conference on Computational Complexity (CCC 2016)*, LIPIcs
Vol. 50, Article 2, pp. 2:1–2:17 (`doi:10.4230/LIPIcs.CCC.2016.2`):

1. **Finite-Field Merlin–Arthur Curve Batch Evaluation & Field-Size Guard (`Section 1`):**
   - Formalizes Arthur's verifier for a Merlin-supplied univariate curve polynomial `Q : Polynomial F`
     against the true restricted polynomial `P_true` of degree `≤ K * d` over a finite evaluation
     domain `E : Finset F`.
   - Proves completeness (`maBatch_completeness`) and Schwartz–Zippel soundness (`maBatch_soundness_card`,
     `maBatch_soundness_prob_lt_one`, `maBatch_soundness_third`) under the **mandatory finite-field
     guard** `K * d < E.card` (and `3 * (K * d) ≤ E.card`).
   - Exhibits the concrete `ZMod 5` cheating-prover counterexample when the field-size guard is
     violated (`williams16_zmod5_cheating_prover_trap` & computable `decide` witness
     `williams16_zmod5_cheating_prover_decide`): for `K = 2, d = 3` (`K * d = 6 ≥ 5 = |ZMod 5|`),
     `Q = X ^ 5 - X ≠ 0` vanishes identically on all `5` points of `ZMod 5`, achieving acceptance
     probability `1` despite `Q ≠ 0`.

2. **`O*(2^{n/2})` `MA` Batch-Eval Protocol for `k`-SAT, `MA-SETH`/`AM-SETH` Refutation, & Bridge
   to `WilliamsPolynomialMethod` (`Section 2`):**
   - Arithmetizes `IPZSparsificationCore.CNF` formulas over arbitrary commutative rings (`arithCNF`),
     splits variables `n = n / 2 + (n - n / 2)`, constructs an interpolating Lagrange curve `halfCurve`
     through all `2 ^ (n / 2)` Boolean prefix assignments, proves degree `≤ 2 ^ (n / 2) * (k * φ.card)`
     (`sumHalfPoly_natDegree_le`), and proves exact counting correspondence over `ZMod p` when
     `2 ^ (n - n / 2) < p` (`sumHalfPoly_nonzero_iff_satisfiable`).
   - Defines `MAModel`, `MASETH`, and `AMSETH`, proving `williams16_refutes_MASETH_and_AMSETH`:
     any model realizing the `O*(2 ^ (n / 2))` curve-batch verifier places every `k`-SAT into
     `InMATime M (kSAT k) 1 2`, refuting both `MASETH` and `AMSETH` cleanly without claiming any
     unconditional `NEXP` separation.
   - Bridges deterministic polynomial batching (`WilliamsPolynomialMethod.AdmitsPolynomialBatchSAT`)
     to the `MA` evaluator (`admitsBatchSAT_to_maBatch_and_nexp_bridge`) and links directly to
     `WilliamsPolynomialMethod.williams_polynomial_batch_implies_nexp_lower_bound`.

3. **Univariate Polynomial Identity Testing (`UPIT`) Refutes `NSETH` (`Section 3`):**
   - Proves exact finite-field divisibility characterization `vanishes_on_finset_iff_prod_dvd` and
     the concrete `sumHalfPoly` UNSAT divisibility certificate (`kUNSAT_iff_exists_quotient_poly`):
     `φ` is unsatisfiable iff `(∏ y, (X - C (pts y))) ∣ sumHalfPoly (halfCurve pts) φ`.
   - Defines syntactic univariate expressions `UPITExpr` over `ℤ`, `probUPIT`, `NTimeModel`, `kUNSAT`,
     `NSETH`, and `UPITInSubQuad`, proving `upit_subquad_ntime_refutes_nseth`: `UPIT ∈ NTIME[N^{2 - ε}]`
     compresses `k`-`UNSAT` into `NTIME[2^{(1 - ε / 2) n}]` for every `k`, refuting `NSETH` (`CGIMPS '16`).
-/

namespace PNP.Williams16MASETHBatchEvalAndUPITCore

open Finset
open PNP.IPZSparsificationCore
open PNP.IPZSERFReductionsAndETHSETH
open PNP.EasyWitnessWilliamsBridge
open PNP.WilliamsPolynomialMethod

/-! ## Section 1: Finite-Field Merlin–Arthur Curve Batch Evaluation & Field-Size Guard -/

/-- Set of points in `E` where Merlin's univariate polynomial `Q` matches `P_true`. -/
def acceptSet {F : Type} [CommRing F] [DecidableEq F]
    (E : Finset F) (Q P_true : Polynomial F) : Finset F :=
  E.filter fun r => Q.eval r = P_true.eval r

/-- Rational acceptance probability over uniform `r ∈ E` (`0` if `E` is empty). -/
def acceptProb {F : Type} [CommRing F] [DecidableEq F]
    (E : Finset F) (Q P_true : Polynomial F) : ℚ :=
  if E.card = 0 then 0 else ((acceptSet E Q P_true).card : ℚ) / (E.card : ℚ)

/-- **Completeness:** when Merlin supplies the exact restricted polynomial `Q = P_true` on a
nonempty domain `E`, Arthur accepts with probability `1`. -/
theorem maBatch_completeness {F : Type} [CommRing F] [DecidableEq F]
    (E : Finset F) (hE : 0 < E.card) (P_true : Polynomial F) :
    acceptSet E P_true P_true = E ∧ acceptProb E P_true P_true = 1 := by
  have hEq : acceptSet E P_true P_true = E := by
    ext r
    simp [acceptSet]
  refine ⟨hEq, ?_⟩
  have hne : (E.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hE)
  rw [acceptProb, ite_eq_right_iff.mpr (fun h0 => absurd h0 (Nat.ne_of_gt hE)), hEq, div_self hne]

/-- **Schwartz–Zippel Counting Bound (`maBatch_soundness_card`):**
If `Q ≠ P_true` over an integral domain and both have degree at most `D`, they agree on at most
`D` points of `E`. -/
theorem maBatch_soundness_card {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    (E : Finset F) {Q P_true : Polynomial F} {D : ℕ}
    (hne : Q ≠ P_true) (hQ : Q.natDegree ≤ D) (hP : P_true.natDegree ≤ D) :
    (acceptSet E Q P_true).card ≤ D := by
  let R : Polynomial F := Q - P_true
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hne
  have hRdeg : R.natDegree ≤ D :=
    le_trans (Polynomial.natDegree_sub_le Q P_true) (max_le hQ hP)
  have hsub : acceptSet E Q P_true ⊆ R.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0]
    have hmatch : Q.eval r = P_true.eval r := (Finset.mem_filter.mp hr).2
    simp [R, Polynomial.IsRoot, hmatch]
  calc
    (acceptSet E Q P_true).card ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card R.roots := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ ≤ D := hRdeg

/-- **Mandatory Finite-Field Size Guard (`K * d < E.card`):**
Under `K * d < E.card`, any cheating prover polynomial `Q ≠ P_true` of degree `≤ K * d` is
accepted with probability strictly less than `1` (at most `(K * d) / E.card`). -/
theorem maBatch_soundness_prob_lt_one {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    (E : Finset F) {Q P_true : Polynomial F} {K d : ℕ}
    (hguard : K * d < E.card) (hne : Q ≠ P_true)
    (hQ : Q.natDegree ≤ K * d) (hP : P_true.natDegree ≤ K * d) :
    (acceptSet E Q P_true).card < E.card ∧
      acceptProb E Q P_true ≤ ((K * d : ℕ) : ℚ) / (E.card : ℚ) ∧
      acceptProb E Q P_true < 1 := by
  have hcard : (acceptSet E Q P_true).card ≤ K * d :=
    maBatch_soundness_card E hne hQ hP
  have hlt : (acceptSet E Q P_true).card < E.card := lt_of_le_of_lt hcard hguard
  have hEpos : 0 < E.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hguard
  have hEqpos : (0 : ℚ) < (E.card : ℚ) := Nat.cast_pos.mpr hEpos
  have hprob_eq : acceptProb E Q P_true = ((acceptSet E Q P_true).card : ℚ) / (E.card : ℚ) := by
    simp [acceptProb, Nat.ne_of_gt hEpos]
  have hprob_le : acceptProb E Q P_true ≤ ((K * d : ℕ) : ℚ) / (E.card : ℚ) := by
    rw [hprob_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (le_of_lt hEqpos)
  have hprob_lt : acceptProb E Q P_true < 1 := by
    rw [hprob_eq, div_lt_one hEqpos]
    exact Nat.cast_lt.mpr hlt
  exact ⟨hlt, hprob_le, hprob_lt⟩

/-- **`1/3`-Soundness Under `3 * (K * d) ≤ E.card`:**
Choosing a domain (or finite field) with `|E| ≥ 3 * K * d` (`|E| > 0`) bounds cheating prover
acceptance by `1 / 3`. -/
theorem maBatch_soundness_third {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    (E : Finset F) {Q P_true : Polynomial F} {K d : ℕ}
    (hEpos : 0 < E.card) (hguard : 3 * (K * d) ≤ E.card) (hne : Q ≠ P_true)
    (hQ : Q.natDegree ≤ K * d) (hP : P_true.natDegree ≤ K * d) :
    acceptProb E Q P_true ≤ 1 / 3 := by
  have hcard : (acceptSet E Q P_true).card ≤ K * d :=
    maBatch_soundness_card E hne hQ hP
  have h3 : (3 : ℚ) * ((acceptSet E Q P_true).card : ℚ) ≤ (E.card : ℚ) := by
    have hn : 3 * (acceptSet E Q P_true).card ≤ E.card :=
      le_trans (Nat.mul_le_mul_left 3 hcard) hguard
    exact_mod_cast hn
  have hEqpos : (0 : ℚ) < (E.card : ℚ) := Nat.cast_pos.mpr hEpos
  have hprob_eq : acceptProb E Q P_true = ((acceptSet E Q P_true).card : ℚ) / (E.card : ℚ) := by
    simp [acceptProb, Nat.ne_of_gt hEpos]
  rw [hprob_eq, div_le_div_iff₀ hEqpos (by norm_num : (0 : ℚ) < 3)]
  nlinarith

/-- Package bundling a finite-field Merlin–Arthur curve batch evaluation instance with explicit
field-size guard `K * d < evalDomain.card`. -/
structure CurveBatchSpec (F : Type) [Field F] [DecidableEq F] where
  -- Number of batched evaluation points.
  K : ℕ
  -- Degree bound of the underlying polynomial on each curve coordinate product.
  d : ℕ
  -- True restricted univariate polynomial `P(γ(T))`.
  truePoly : Polynomial F
  -- Degree bound on the true curve composition `truePoly`.
  truePoly_deg : truePoly.natDegree ≤ K * d
  -- Finite set `E ⊆ F` sampled uniformly by Arthur.
  evalDomain : Finset F
  -- Mandatory field-size guard preventing `|F| ≤ K * d` vanishing-polynomial cheats.
  domain_guard : K * d < evalDomain.card

/-- Soundness error of any cheating `Q` on a `CurveBatchSpec` stays strictly below `1`. -/
theorem CurveBatchSpec.soundness_of_ne {F : Type} [Field F] [DecidableEq F]
    (B : CurveBatchSpec F) {Q : Polynomial F} (hne : Q ≠ B.truePoly)
    (hQ : Q.natDegree ≤ B.K * B.d) :
    acceptProb B.evalDomain Q B.truePoly < 1 :=
  (maBatch_soundness_prob_lt_one B.evalDomain B.domain_guard hne hQ B.truePoly_deg).2.2

/-- Non-zero cheating polynomial over `ZMod 5`: `Q(X) = X ^ 5 - X`. -/
noncomputable def cheatPolyZMod5Math : Polynomial (ZMod 5) :=
  Polynomial.X ^ 5 - Polynomial.X

/-- Computable point evaluator for `X ^ 5 - X` over `ZMod 5`. -/
def cheatPolyZMod5Eval (r : ZMod 5) : ZMod 5 := r ^ 5 - r

/-- **Computable `decide` Witness of the `|F| ≤ K * d` Cheating-Prover Trap (`ZMod 5`):**
Over `ZMod 5` (`|ZMod 5| = 5 ≤ K * d = 2 * 3 = 6`), every `r : ZMod 5` satisfies `r ^ 5 - r = 0`,
demonstrating why the strict `K * d < |E|` guard is essential. -/
theorem williams16_zmod5_cheating_prover_decide :
    (List.finRange 5).all (fun i => decide (cheatPolyZMod5Eval (i : ℕ) = 0)) = true ∧
      Fintype.card (ZMod 5) ≤ 2 * 3 := by
  decide

/-- **Full Polynomial `ZMod 5` Cheating-Prover Trap (`williams16_zmod5_cheating_prover_trap`):**
For `K = 2`, `d = 3`, `F = ZMod 5` (`|F| = 5 ≤ K * d = 6`), `Q = X ^ 5 - X ≠ 0` has degree `≤ 6`
yet passes Arthur's equality test against `P_true = 0` at **every** point in `F` with
acceptance probability `1`. -/
theorem williams16_zmod5_cheating_prover_trap :
    cheatPolyZMod5Math ≠ 0 ∧
      cheatPolyZMod5Math.natDegree ≤ 2 * 3 ∧
      Fintype.card (ZMod 5) ≤ 2 * 3 ∧
      (∀ r : ZMod 5, cheatPolyZMod5Math.eval r = (0 : Polynomial (ZMod 5)).eval r) ∧
      acceptProb Finset.univ cheatPolyZMod5Math 0 = 1 := by
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  have hc5 : cheatPolyZMod5Math.coeff 5 = 1 := by
    dsimp only [cheatPolyZMod5Math]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    decide
  have hne : cheatPolyZMod5Math ≠ 0 := by
    intro hz
    rw [hz, Polynomial.coeff_zero] at hc5
    exact absurd hc5 (by decide)
  have hdeg : cheatPolyZMod5Math.natDegree ≤ 2 * 3 := by
    have hsub := Polynomial.natDegree_sub_le (Polynomial.X ^ 5 : Polynomial (ZMod 5)) Polynomial.X
    have hx5 : (Polynomial.X ^ 5 : Polynomial (ZMod 5)).natDegree ≤ 5 :=
      Polynomial.natDegree_X_pow_le 5
    have hx1 : (Polynomial.X : Polynomial (ZMod 5)).natDegree ≤ 1 :=
      Polynomial.natDegree_X_le
    exact le_trans hsub (max_le (le_trans hx5 (by norm_num)) (le_trans hx1 (by norm_num)))
  have hev : ∀ r : ZMod 5, cheatPolyZMod5Math.eval r = (0 : Polynomial (ZMod 5)).eval r := by
    intro r
    simp only [cheatPolyZMod5Math, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero]
    fin_cases r <;> decide
  have hacc : acceptSet (Finset.univ : Finset (ZMod 5)) cheatPolyZMod5Math 0 = Finset.univ := by
    ext r
    simp [acceptSet, hev r]
  have hprob : acceptProb (Finset.univ : Finset (ZMod 5)) cheatPolyZMod5Math 0 = 1 := by
    simp [acceptProb, hacc, ZMod.card]
  exact ⟨hne, hdeg, by simp [ZMod.card], hev, hprob⟩

/-! ## Section 2: `O*(2^{n/2})` `MA` Batch Eval Refuting `MA-SETH` / `AM-SETH` & Williams Bridge -/

/-- Exact Boolean literal arithmetization over any ring `R`: `x_i` if positive, `1 - x_i` if negated. -/
def arithLit {R : Type} [Ring R] {n : ℕ} (x : Fin n → R) (l : Lit n) : R :=
  if l.val then x l.var else 1 - x l.var

/-- Exact Boolean clause arithmetization over any commutative ring `R`:
`1 - ∏_{l ∈ c} (1 - arithLit x l)`. -/
def arithClause {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) (c : Clause n) : R :=
  1 - ∏ l ∈ c, (1 - arithLit x l)

/-- Exact CNF formula arithmetization over any commutative ring `R`:
`∏_{c ∈ φ} arithClause x c`. -/
def arithCNF {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) (φ : CNF n) : R :=
  ∏ c ∈ φ, arithClause x c

/-- Embed a Boolean vector `Fin n → Bool` into `Fin n → R` (`1` for `true`, `0` for `false`). -/
def boolToRing {R : Type} [Ring R] {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : R :=
  if σ i then 1 else 0

private theorem arithLit_boolToRing {R : Type} [Ring R] {n : ℕ} (σ : Fin n → Bool) (l : Lit n) :
    arithLit (boolToRing (R := R) σ) l = if σ l.var = l.val then 1 else 0 := by
  unfold arithLit boolToRing
  cases hval : l.val <;> cases hvar : σ l.var <;> simp

private theorem arithClause_boolToRing {R : Type} [CommRing R] {n : ℕ}
    (σ : Fin n → Bool) (c : Clause n) [Decidable (clauseHolds σ c)] :
    arithClause (boolToRing (R := R) σ) c = if clauseHolds σ c then 1 else 0 := by
  unfold arithClause
  by_cases hc : clauseHolds σ c
  · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
    obtain ⟨l, hl, hσ⟩ := hc
    have hprod0 : (∏ x ∈ c, (1 - arithLit (boolToRing (R := R) σ) x)) = 0 :=
      Finset.prod_eq_zero hl
        (by rw [arithLit_boolToRing, ite_eq_left_iff.mpr fun h => absurd hσ h, sub_self])
    rw [hprod0, sub_zero]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
    have hprod1 : (∏ x ∈ c, (1 - arithLit (boolToRing (R := R) σ) x)) = 1 :=
      Finset.prod_eq_one fun l hl => by
        have hne : σ l.var ≠ l.val := fun h => hc ⟨l, hl, h⟩
        rw [arithLit_boolToRing, ite_eq_right_iff.mpr fun h => absurd h hne, sub_zero]
    rw [hprod1, sub_self]

/-- On any `{0, 1}` assignment `σ`, `arithCNF (boolToRing σ) φ` equals `1` if `cnfHolds σ φ`
and `0` otherwise. -/
theorem arithCNF_boolToRing {R : Type} [CommRing R] {n : ℕ} (σ : Fin n → Bool) (φ : CNF n)
    [Decidable (cnfHolds σ φ)] :
    arithCNF (boolToRing (R := R) σ) φ = if cnfHolds σ φ then 1 else 0 := by
  classical
  unfold arithCNF
  by_cases hsat : cnfHolds σ φ
  · rw [ite_eq_left_iff.mpr fun h => absurd hsat h]
    refine Finset.prod_eq_one fun c hc => ?_
    rw [arithClause_boolToRing, ite_eq_left_iff.mpr fun h => absurd (hsat c hc) h]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hsat]
    have hex : ∃ c ∈ φ, ¬ clauseHolds σ c := by
      by_contra hnone
      push Not at hnone
      exact hsat hnone
    obtain ⟨c, hc, hcf⟩ := hex
    exact Finset.prod_eq_zero hc
      (by rw [arithClause_boolToRing, ite_eq_right_iff.mpr fun h => absurd h hcf])

/-- Concatenate an assignment on the first `n / 2` variables with an assignment on the
remaining `n - n / 2` variables into a function on `Fin n`. -/
def splitVec {α : Type} {n : ℕ} (x₁ : Fin (n / 2) → α) (x₂ : Fin (n - n / 2) → α)
    (i : Fin n) : α :=
  if hi : i.val < n / 2 then x₁ ⟨i.val, hi⟩ else x₂ ⟨i.val - n / 2, by omega⟩

private theorem splitVec_boolToRing {R : Type} [Ring R] {n : ℕ}
    (σ₁ : Fin (n / 2) → Bool) (σ₂ : Fin (n - n / 2) → Bool) :
    splitVec (boolToRing (R := R) σ₁) (boolToRing (R := R) σ₂) =
      boolToRing (R := R) (splitVec σ₁ σ₂) := by
  funext i
  simp only [splitVec, boolToRing]
  split_ifs <;> rfl

/-- Equiv decomposing `Fin n → Bool` into `(Fin (n / 2) → Bool) × (Fin (n - n / 2) → Bool)`. -/
def splitBoolEquiv (n : ℕ) : (Fin (n / 2) → Bool) × (Fin (n - n / 2) → Bool) ≃ (Fin n → Bool) where
  toFun p := splitVec p.1 p.2
  invFun σ := (fun i => σ ⟨i.val, by omega⟩, fun j => σ ⟨n / 2 + j.val, by omega⟩)
  left_inv p := by
    ext i
    · dsimp only [splitVec]
      simp [i.isLt]
    · dsimp only [splitVec]
      have hnot : ¬ (n / 2 + i.val < n / 2) := by omega
      simp [hnot]
  right_inv σ := by
    funext i
    dsimp only [splitVec]
    split_ifs with hi
    · rfl
    · congr 1
      exact Fin.ext (by dsimp only; omega)

/-- Number of satisfying suffix extensions `σ₂` for a fixed prefix `σ₁`. -/
noncomputable def countSuffixSols {n : ℕ} (φ : CNF n) (σ₁ : Fin (n / 2) → Bool) : ℕ :=
  letI := Classical.decPred fun σ₂ : Fin (n - n / 2) → Bool => cnfHolds (splitVec σ₁ σ₂) φ
  ((Finset.univ : Finset (Fin (n - n / 2) → Bool)).filter
    fun σ₂ => cnfHolds (splitVec σ₁ σ₂) φ).card

/-- `countSuffixSols φ σ₁` is bounded by `2 ^ (n - n / 2)`. -/
theorem countSuffixSols_le {n : ℕ} (φ : CNF n) (σ₁ : Fin (n / 2) → Bool) :
    countSuffixSols φ σ₁ ≤ 2 ^ (n - n / 2) := by
  classical
  unfold countSuffixSols
  calc
    ((Finset.univ : Finset (Fin (n - n / 2) → Bool)).filter _).card ≤
        (Finset.univ : Finset (Fin (n - n / 2) → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ (n - n / 2) := by simp

/-- A CNF `φ` is satisfiable iff some prefix `σ₁` has positive `countSuffixSols φ σ₁`. -/
theorem satisfiable_iff_exists_countSuffixSols_pos {n : ℕ} (φ : CNF n) :
    Satisfiable φ ↔ ∃ σ₁ : Fin (n / 2) → Bool, 0 < countSuffixSols φ σ₁ := by
  classical
  unfold countSuffixSols Satisfiable Assignment
  constructor
  · rintro ⟨σ, hsat⟩
    let p := (splitBoolEquiv n).symm σ
    refine ⟨p.1, Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    change cnfHolds ((splitBoolEquiv n) p) φ
    rwa [Equiv.apply_symm_apply]
  · rintro ⟨σ₁, hpos⟩
    obtain ⟨σ₂, hmem⟩ := Finset.card_pos.mp hpos
    exact ⟨splitVec σ₁ σ₂, (Finset.mem_filter.mp hmem).2⟩

/-- Explicit Lagrange basis polynomial for `a : α` over distinct nodes `pts : α → F`. -/
noncomputable def lagrangeBasis {F α : Type} [Field F] [Fintype α] [DecidableEq α]
    (pts : α → F) (a : α) : Polynomial F :=
  ∏ b ∈ Finset.univ.filter (· ≠ a),
    Polynomial.C ((pts a - pts b)⁻¹) * (Polynomial.X - Polynomial.C (pts b))

private theorem lagrangeBasis_natDegree_le {F α : Type} [Field F] [Fintype α] [DecidableEq α]
    (pts : α → F) (a : α) :
    (lagrangeBasis pts a).natDegree ≤ Fintype.card α - 1 := by
  unfold lagrangeBasis
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have h1 : ∀ b ∈ Finset.univ.filter (· ≠ a),
      (Polynomial.C ((pts a - pts b)⁻¹) * (Polynomial.X - Polynomial.C (pts b))).natDegree ≤ 1 := by
    intro b _
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hsum := Finset.sum_le_sum h1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hcard : (Finset.univ.filter (· ≠ a)).card = Fintype.card α - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  omega

private theorem lagrangeBasis_eval_self {F α : Type} [Field F] [Fintype α] [DecidableEq α]
    {pts : α → F} (hpts : Function.Injective pts) (a : α) :
    (lagrangeBasis pts a).eval (pts a) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  have hne : b ≠ a := (Finset.mem_filter.mp hb).2
  have hsub : pts a - pts b ≠ 0 := sub_ne_zero.mpr (hpts.ne hne.symm)
  simp [inv_mul_cancel₀ hsub]

private theorem lagrangeBasis_eval_ne {F α : Type} [Field F] [Fintype α] [DecidableEq α]
    (pts : α → F) {a a' : α} (hne : a' ≠ a) :
    (lagrangeBasis pts a).eval (pts a') = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) ?_
  simp

/-- Univariate Lagrange curve `F → F^{n / 2}` interpolating all `2 ^ (n / 2)` Boolean prefix
assignments at injective points `pts : (Fin (n / 2) → Bool) → F`. -/
noncomputable def halfCurve {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (pts : (Fin (n / 2) → Bool) → F) (i : Fin (n / 2)) : Polynomial F :=
  ∑ a : Fin (n / 2) → Bool,
    Polynomial.C (if a i then (1 : F) else 0) * lagrangeBasis pts a

/-- Every coordinate of `halfCurve pts` has degree `≤ 2 ^ (n / 2) - 1`. -/
theorem halfCurve_natDegree_le {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (pts : (Fin (n / 2) → Bool) → F) (i : Fin (n / 2)) :
    (halfCurve pts i).natDegree ≤ 2 ^ (n / 2) - 1 := by
  unfold halfCurve
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  have hcard : Fintype.card (Fin (n / 2) → Bool) = 2 ^ (n / 2) := by
    simp
  simpa only [hcard] using lagrangeBasis_natDegree_le pts a

/-- Evaluating `halfCurve pts` at `pts a` yields `boolToRing a`. -/
theorem halfCurve_eval {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    {pts : (Fin (n / 2) → Bool) → F} (hpts : Function.Injective pts)
    (a : Fin (n / 2) → Bool) (i : Fin (n / 2)) :
    (halfCurve pts i).eval (pts a) = boolToRing a i := by
  unfold halfCurve boolToRing
  rw [Polynomial.eval_finsetSum]
  have hsingle : ∀ a' ∈ (Finset.univ : Finset (Fin (n / 2) → Bool)), a' ≠ a →
      (Polynomial.C (if a' i then (1 : F) else 0) * lagrangeBasis pts a').eval (pts a) = 0 := by
    intro a' _ hne
    rw [Polynomial.eval_mul, lagrangeBasis_eval_ne pts hne.symm, mul_zero]
  rw [Finset.sum_eq_single a hsingle (fun h => absurd (Finset.mem_univ a) h)]
  rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval_self hpts a, mul_one]

/-- Univariate polynomial substitution of a curve `γ : Fin (n / 2) → Polynomial F` and fixed
Boolean suffix `σ₂` into a literal `l : Lit n`. -/
noncomputable def arithLitPoly {F : Type} [Field F] {n : ℕ}
    (γ : Fin (n / 2) → Polynomial F) (σ₂ : Fin (n - n / 2) → Bool) (l : Lit n) : Polynomial F :=
  if hl : l.var.val < n / 2 then
    if l.val then γ ⟨l.var.val, hl⟩ else 1 - γ ⟨l.var.val, hl⟩
  else
    Polynomial.C (if (l.val == σ₂ ⟨l.var.val - n / 2, by omega⟩) then 1 else 0)

/-- Univariate polynomial substitution into a clause `c : Clause n`. -/
noncomputable def arithClausePoly {F : Type} [Field F] {n : ℕ}
    (γ : Fin (n / 2) → Polynomial F) (σ₂ : Fin (n - n / 2) → Bool) (c : Clause n) : Polynomial F :=
  1 - ∏ l ∈ c, (1 - arithLitPoly γ σ₂ l)

/-- Univariate polynomial substitution into a CNF formula `φ : CNF n`. -/
noncomputable def arithCNFPoly {F : Type} [Field F] {n : ℕ}
    (γ : Fin (n / 2) → Polynomial F) (σ₂ : Fin (n - n / 2) → Bool) (φ : CNF n) : Polynomial F :=
  ∏ c ∈ φ, arithClausePoly γ σ₂ c

/-- Univariate Williams sum polynomial `S(γ(T)) := ∑_{σ₂} P_φ(γ(T), σ₂)`. -/
noncomputable def sumHalfPoly {F : Type} [Field F] {n : ℕ}
    (γ : Fin (n / 2) → Polynomial F) (φ : CNF n) : Polynomial F :=
  ∑ σ₂ : Fin (n - n / 2) → Bool, arithCNFPoly γ σ₂ φ

private theorem arithLitPoly_eval {F : Type} [Field F] {n : ℕ}
    (γ : Fin (n / 2) → Polynomial F) (σ₂ : Fin (n - n / 2) → Bool) (l : Lit n) (t : F) :
    (arithLitPoly γ σ₂ l).eval t =
      arithLit (splitVec (fun i => (γ i).eval t) (boolToRing σ₂)) l := by
  unfold arithLitPoly arithLit splitVec boolToRing
  split_ifs with hl hval heq <;> simp_all

private theorem arithClausePoly_eval {F : Type} [Field F] {n : ℕ}
    (γ : Fin (n / 2) → Polynomial F) (σ₂ : Fin (n - n / 2) → Bool) (c : Clause n) (t : F) :
    (arithClausePoly γ σ₂ c).eval t =
      arithClause (splitVec (fun i => (γ i).eval t) (boolToRing σ₂)) c := by
  unfold arithClausePoly arithClause
  rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_one, arithLitPoly_eval]

private theorem arithCNFPoly_eval {F : Type} [Field F] {n : ℕ}
    (γ : Fin (n / 2) → Polynomial F) (σ₂ : Fin (n - n / 2) → Bool) (φ : CNF n) (t : F) :
    (arithCNFPoly γ σ₂ φ).eval t =
      arithCNF (splitVec (fun i => (γ i).eval t) (boolToRing σ₂)) φ := by
  unfold arithCNFPoly arithCNF
  rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun c _ => arithClausePoly_eval γ σ₂ c t

/-- **Williams Sum-Polynomial Degree Bound (`sumHalfPoly_natDegree_le`):**
For every `k`-CNF `φ` over `n` variables, `sumHalfPoly (halfCurve pts) φ` has univariate degree at
most `2 ^ (n / 2) * (k * φ.card)`. -/
theorem sumHalfPoly_natDegree_le {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (pts : (Fin (n / 2) → Bool) → F) (φ : CNF n) (hk : IsKCNF k φ) :
    (sumHalfPoly (halfCurve pts) φ).natDegree ≤ 2 ^ (n / 2) * (k * φ.card) := by
  let D := 2 ^ (n / 2) - 1
  have hlit : ∀ (σ₂ : Fin (n - n / 2) → Bool) (l : Lit n),
      (arithLitPoly (halfCurve pts) σ₂ l).natDegree ≤ D := by
    intro σ₂ l
    unfold arithLitPoly
    split_ifs with hl hb
    · exact halfCurve_natDegree_le pts _
    · exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (by simp) (halfCurve_natDegree_le pts _))
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le _)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le _)
  have hcl : ∀ (σ₂ : Fin (n - n / 2) → Bool) (c : Clause n),
      (arithClausePoly (halfCurve pts) σ₂ c).natDegree ≤ c.card * D := by
    intro σ₂ c
    unfold arithClausePoly
    refine le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (by simp) (le_trans (Polynomial.natDegree_prod_le _ _) ?_))
    have hterm : ∀ l ∈ c, (1 - arithLitPoly (halfCurve pts) σ₂ l).natDegree ≤ D := fun l _ =>
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (hlit σ₂ l))
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hterm
  have hcnf : ∀ (σ₂ : Fin (n - n / 2) → Bool),
      (arithCNFPoly (halfCurve pts) σ₂ φ).natDegree ≤ φ.card * (k * D) := by
    intro σ₂
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hterm : ∀ c ∈ φ, (arithClausePoly (halfCurve pts) σ₂ c).natDegree ≤ k * D := fun c hc => by
      have hc' : c.card ≤ k := hk c hc
      exact le_trans (hcl σ₂ c) (Nat.mul_le_mul_right D hc')
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hterm
  unfold sumHalfPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ₂ _ => ?_
  calc
    (arithCNFPoly (halfCurve pts) σ₂ φ).natDegree ≤ φ.card * (k * D) := hcnf σ₂
    _ ≤ φ.card * (k * 2 ^ (n / 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = 2 ^ (n / 2) * (k * φ.card) := by ring

/-- At every curve node `pts y`, `sumHalfPoly (halfCurve pts) φ` evaluates exactly to
`countSuffixSols φ y` cast into `F`. -/
theorem sumHalfPoly_eval_node {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    {pts : (Fin (n / 2) → Bool) → F} (hpts : Function.Injective pts)
    (φ : CNF n) (y : Fin (n / 2) → Bool) :
    (sumHalfPoly (halfCurve pts) φ).eval (pts y) = (countSuffixSols φ y : F) := by
  classical
  unfold sumHalfPoly countSuffixSols
  rw [Polynomial.eval_finsetSum]
  have hterm : ∀ σ₂ : Fin (n - n / 2) → Bool,
      (arithCNFPoly (halfCurve pts) σ₂ φ).eval (pts y) =
        if cnfHolds (splitVec y σ₂) φ then (1 : F) else 0 := by
    intro σ₂
    rw [arithCNFPoly_eval]
    have hfun : (fun i : Fin (n / 2) => (halfCurve pts i).eval (pts y)) = boolToRing y :=
      funext (halfCurve_eval hpts y)
    rw [hfun, splitVec_boolToRing, arithCNF_boolToRing]
  rw [Finset.sum_congr rfl fun σ₂ _ => hterm σ₂]
  simp

/-- **Correctness over `ZMod p` with Non-Wraparound Guard (`2 ^ (n - n / 2) < p`):**
For any prime `p > 2 ^ (n - n / 2)`, `φ` is satisfiable iff `sumHalfPoly (halfCurve pts) φ` is
nonzero on at least one curve point `pts y`. -/
theorem sumHalfPoly_nonzero_iff_satisfiable {n p : ℕ} [Fact (Nat.Prime p)]
    (hp : 2 ^ (n - n / 2) < p)
    {pts : (Fin (n / 2) → Bool) → ZMod p} (hpts : Function.Injective pts) (φ : CNF n) :
    Satisfiable φ ↔ ∃ y : Fin (n / 2) → Bool,
      (sumHalfPoly (halfCurve pts) φ).eval (pts y) ≠ 0 := by
  rw [satisfiable_iff_exists_countSuffixSols_pos]
  refine exists_congr fun y => ?_
  rw [sumHalfPoly_eval_node hpts φ y]
  have hle : countSuffixSols φ y ≤ 2 ^ (n - n / 2) := countSuffixSols_le φ y
  have hlt : countSuffixSols φ y < p := lt_of_le_of_lt hle hp
  constructor
  · intro hpos hzero
    rw [ZMod.natCast_eq_zero_iff] at hzero
    exact absurd (Nat.le_of_dvd hpos hzero) (not_le_of_gt hlt)
  · intro hne
    by_contra hz
    have heq0 : countSuffixSols φ y = 0 := Nat.eq_zero_of_not_pos hz
    rw [heq0, Nat.cast_zero] at hne
    exact hne rfl

/-- Canonical injective enumeration `Fin K → ZMod p` whenever `K ≤ p`. -/
noncomputable def halfNodePts (n p : ℕ) : (Fin (n / 2) → Bool) → ZMod p :=
  fun y => ((Fintype.equivFin (Fin (n / 2) → Bool) y).val : ZMod p)

/-- `halfNodePts n p` is injective whenever `2 ^ (n / 2) ≤ p`. -/
theorem halfNodePts_injective {n p : ℕ} (hp : 2 ^ (n / 2) ≤ p) :
    Function.Injective (halfNodePts n p) := by
  intro y₁ y₂ heq
  let e := Fintype.equivFin (Fin (n / 2) → Bool)
  have hlt1 : (e y₁).val < p := lt_of_lt_of_le (e y₁).isLt (by simpa using hp)
  have hlt2 : (e y₂).val < p := lt_of_lt_of_le (e y₂).isLt (by simpa using hp)
  have hval : (e y₁).val = (e y₂).val := by
    have hz : (((e y₁).val : ℕ) : ZMod p) = (((e y₂).val : ℕ) : ZMod p) := heq
    have hm1 := ZMod.val_natCast (n := p) (e y₁).val
    have hm2 := ZMod.val_natCast (n := p) (e y₂).val
    calc
      (e y₁).val = (e y₁).val % p := (Nat.mod_eq_of_lt hlt1).symm
      _ = (((e y₁).val : ℕ) : ZMod p).val := hm1.symm
      _ = (((e y₂).val : ℕ) : ZMod p).val := congrArg ZMod.val hz
      _ = (e y₂).val % p := hm2
      _ = (e y₂).val := Nat.mod_eq_of_lt hlt2
  exact e.injective (Fin.ext hval)

/-- **Williams '16 `O*(2 ^ (n / 2))` Curve-Batch `MA` `k`-SAT Protocol
(`williams16_ma_kSAT_completeness_and_soundness`):**
For any `k`-CNF `φ` on `n` variables and any prime `p` satisfying `2 ^ (n - n / 2) < p`,
`2 ^ (n / 2) ≤ p`, and `3 * (2 ^ (n / 2) * (k * φ.card)) ≤ p`, the curve-batch verifier achieves:
- **Completeness `1`** if `Satisfiable φ` (using `Q = sumHalfPoly`);
- **Soundness `≤ 1/3`** if `¬ Satisfiable φ` for EVERY Merlin polynomial `Q` of degree
  `≤ 2 ^ (n / 2) * (k * φ.card)` claiming `∃ y, Q.eval (pts y) ≠ 0`. -/
theorem williams16_ma_kSAT_completeness_and_soundness {n k p : ℕ} [Fact (Nat.Prime p)]
    (φ : CNF n) (hk : IsKCNF k φ)
    (hp_count : 2 ^ (n - n / 2) < p)
    (hp_sz : 3 * (2 ^ (n / 2) * (k * φ.card)) ≤ p)
    (hp_half : 2 ^ (n / 2) ≤ p) :
    let P_true := sumHalfPoly (halfCurve (halfNodePts n p)) φ
    let pts := halfNodePts n p
    (Satisfiable φ →
      acceptProb Finset.univ P_true P_true = 1 ∧ ∃ y, P_true.eval (pts y) ≠ 0) ∧
    (¬ Satisfiable φ →
      ∀ Q : Polynomial (ZMod p), Q.natDegree ≤ 2 ^ (n / 2) * (k * φ.card) →
        (∃ y, Q.eval (pts y) ≠ 0) →
        acceptProb (Finset.univ : Finset (ZMod p)) Q P_true ≤ 1 / 3) := by
  intro P_true pts
  have hpts : Function.Injective pts := halfNodePts_injective hp_half
  have hP_deg : P_true.natDegree ≤ 2 ^ (n / 2) * (k * φ.card) :=
    sumHalfPoly_natDegree_le pts φ hk
  have hcardE : (Finset.univ : Finset (ZMod p)).card = p := by simp [ZMod.card]
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  refine ⟨?_, ?_⟩
  · intro hsat
    refine ⟨(maBatch_completeness Finset.univ (by simpa [hcardE] using hp_pos) P_true).2, ?_⟩
    exact (sumHalfPoly_nonzero_iff_satisfiable hp_count hpts φ).mp hsat
  · intro hunsat Q hQ_deg ⟨y, hy⟩
    have hP0 : P_true.eval (pts y) = 0 := by
      by_contra hnz
      exact hunsat ((sumHalfPoly_nonzero_iff_satisfiable hp_count hpts φ).mpr ⟨y, hnz⟩)
    have hne : Q ≠ P_true := fun heq => hy (by rw [heq, hP0])
    exact maBatch_soundness_third Finset.univ (by simpa [hcardE] using hp_pos)
      (by simpa [hcardE] using hp_sz) hne hQ_deg hP_deg

/-- Abstract `MA` complexity model over parameterized decision problems. -/
structure MAModel where
  -- `InMATime A num den` holds when problem `A` has an `MA` protocol with exponent `num / den`.
  InMATime : ParamProblem → ℕ → ℕ → Prop
  -- `InAMTime A num den` holds when problem `A` has an `AM` protocol with exponent `num / den`.
  InAMTime : ParamProblem → ℕ → ℕ → Prop
  -- `MA ⊆ AM` monotonicity: every `MA(2^{(num/den) n})` protocol is an `AM` protocol.
  ma_le_am : ∀ A num den, InMATime A num den → InAMTime A num den
  -- Realization of Williams' `O*(2^{n/2})` algebraic curve-batch verifier for `k`-SAT (`num=1, den=2`).
  curve_batch_sat_in_ma : ∀ k : ℕ, InMATime (kSAT k) 1 2
  -- Monotonicity of time exponents: `(num₁ / den₁) ≤ (num₂ / den₂)` implies `InMATime` inclusion.
  ma_mono : ∀ A n₁ d₁ n₂ d₂, 0 < d₁ → 0 < d₂ → n₁ * d₂ ≤ n₂ * d₁ →
    InMATime A n₁ d₁ → InMATime A n₂ d₂
  -- Monotonicity of `AM` time exponents.
  am_mono : ∀ A n₁ d₁ n₂ d₂, 0 < d₁ → 0 < d₂ → n₁ * d₂ ≤ n₂ * d₁ →
    InAMTime A n₁ d₁ → InAMTime A n₂ d₂

/-- `MA-SETH` inside an `MAModel`: for every `ε = 1 / b`, some `k` resists `O*(2^{(1 - 1/b) n})` `MA`. -/
def MASETH (M : MAModel) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ k : ℕ, ¬ M.InMATime (kSAT k) (b - 1) b

/-- `AM-SETH` inside an `MAModel`: for every `ε = 1 / b`, some `k` resists `O*(2^{(1 - 1/b) n})` `AM`. -/
def AMSETH (M : MAModel) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ k : ℕ, ¬ M.InAMTime (kSAT k) (b - 1) b

/-- **Williams '16 Refutation of `MA-SETH` and `AM-SETH` (`williams16_refutes_MASETH_and_AMSETH`):**
Every `MAModel` realizing the `O*(2^{n/2})` curve-batch `k`-SAT protocol refutes both `MASETH`
and `AMSETH` (specifically, taking `b = 3` gives `1/2 < 2/3 = 1 - 1/3`). -/
theorem williams16_refutes_MASETH_and_AMSETH (M : MAModel) :
    (∀ k : ℕ, M.InMATime (kSAT k) 1 2) ∧ ¬ MASETH M ∧ ¬ AMSETH M := by
  refine ⟨M.curve_batch_sat_in_ma, ?_, ?_⟩
  · intro hma
    obtain ⟨k, hk⟩ := hma 3 (by norm_num)
    exact hk (M.ma_mono (kSAT k) 1 2 2 3 (by norm_num) (by norm_num) (by norm_num)
      (M.curve_batch_sat_in_ma k))
  · intro ham
    obtain ⟨k, hk⟩ := ham 3 (by norm_num)
    have hma_k := M.ma_mono (kSAT k) 1 2 2 3 (by norm_num) (by norm_num) (by norm_num)
      (M.curve_batch_sat_in_ma k)
    exact hk (M.ma_le_am (kSAT k) 2 3 hma_k)

/-- **Deterministic-to-`MA` Batch Evaluation Bridge (`WilliamsPolynomialMethod`):**
Any `AdmitsPolynomialBatchSAT D_bound splitK T_poly` yields both a sound zero-error evaluator
via `fastZetaF2` (matching `IsCircuitSatisfiable`) and Williams' conditional `NEXP` lower bound
theorem `williams_polynomial_batch_implies_nexp_lower_bound`. -/
theorem admitsBatchSAT_to_maBatch_and_nexp_bridge
    {D_bound splitK T_poly : ℕ → ℕ}
    (B : AdmitsPolynomialBatchSAT D_bound splitK T_poly) :
    (∀ (n : ℕ) (D : OracleCircuit.Circuit),
      D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
      (IsCircuitSatisfiable n D ↔
        (fastZetaF2 (n - splitK n) (B.batchPoly n D)).any id = true)) ∧
    (∀ (S : ℕ → ℕ), WilliamsComplexitySystem →
      (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) →
      (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
      (∃ n₀ : ℕ, ∀ n ≥ n₀,
        (S n + (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n) →
      False) := by
  refine ⟨?_, ?_⟩
  · intro n D hwf hvc hlen
    let F := polynomialBatch_to_fasterThanBruteForceSAT B
    have hunsat := F.unsat_iff n D hwf hvc hlen
    let z := fastZetaF2 (n - splitK n) (B.batchPoly n D)
    have hall_iff : ¬ IsCircuitSatisfiable n D ↔ z.all (!·) = true := by
      refine ⟨fun hn => let ⟨_, _, hver⟩ := hunsat.mp hn; hver,
        fun ha => hunsat.mpr ⟨[], Nat.zero_le _, ha⟩⟩
    constructor
    · intro hsat
      by_contra hnot
      have hfalse : z.all (!·) = true := List.all_eq_true.mpr fun b hb => by
        cases b with
        | false => rfl
        | true => exact False.elim (hnot (List.any_eq_true.mpr ⟨true, hb, rfl⟩))
      exact (hall_iff.mpr hfalse) hsat
    · intro hany
      by_contra huns
      obtain ⟨b, hb, rfl⟩ := List.any_eq_true.mp hany
      exact absurd (List.all_eq_true.mp (hall_iff.mp huns) true hb) (by decide)
  · intro S sys hEasy hDefect hFaster
    exact williams_polynomial_batch_implies_nexp_lower_bound sys hEasy hDefect B hFaster

/-! ## Section 3: `UPIT ∈ NTIME[n^{2 - ε}] ⇒ ¬NSETH` (`Williams '16`) -/

/-- **Finite-Field Linear-Product Divisibility (`vanishes_on_finset_iff_prod_dvd`):**
A univariate polynomial `P : Polynomial F` vanishes at every `t ∈ S` iff the product
`∏ t ∈ S, (X - C t)` divides `P`. -/
theorem vanishes_on_finset_iff_prod_dvd {F : Type} [Field F] [DecidableEq F]
    (S : Finset F) (P : Polynomial F) :
    (∀ t ∈ S, P.eval t = 0) ↔ (∏ t ∈ S, (Polynomial.X - Polynomial.C t)) ∣ P := by
  by_cases hP : P = 0
  · subst hP
    simp
  · have hprod : (∏ t ∈ S, (Polynomial.X - Polynomial.C t)) =
        (S.val.map fun t => Polynomial.X - Polynomial.C t).prod := rfl
    rw [hprod, Multiset.prod_X_sub_C_dvd_iff_le_roots hP]
    constructor
    · intro hv
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ S.val
      · have hle1 : Multiset.count a S.val ≤ 1 := Multiset.nodup_iff_count_le_one.mp S.nodup a
        have hge1 : 1 ≤ Multiset.count a S.val := Multiset.one_le_count_iff_mem.mpr ha
        rw [Nat.le_antisymm hle1 hge1]
        exact Multiset.one_le_count_iff_mem.mpr
          ((Polynomial.mem_roots hP).mpr (hv a (Finset.mem_def.mpr ha)))
      · have hcount : Multiset.count a S.val = 0 := Multiset.count_eq_zero.mpr ha
        rw [hcount]
        exact Nat.zero_le _
    · intro hle t ht
      have hmem : t ∈ P.roots := Multiset.mem_of_le hle (Finset.mem_def.mp ht)
      exact (Polynomial.mem_roots hP).mp hmem

/-- **Exact `UNSAT ↔ UPIT` Divisibility Equivalence (`kUNSAT_iff_exists_quotient_poly`):**
For any prime `p > 2 ^ (n - n / 2)` with `2 ^ (n / 2) ≤ p`, a `k`-CNF `φ` is unsatisfiable iff
`sumHalfPoly (halfCurve (halfNodePts n p)) φ` vanishes on all `2 ^ (n / 2)` nodes, equivalently
iff there exists a quotient polynomial `H : Polynomial (ZMod p)` with
`sumHalfPoly (halfCurve (halfNodePts n p)) φ = H * ∏ y, (X - C (halfNodePts n p y))`. -/
theorem kUNSAT_iff_exists_quotient_poly {n k p : ℕ} [Fact (Nat.Prime p)]
    (hp_count : 2 ^ (n - n / 2) < p) (hp_half : 2 ^ (n / 2) ≤ p)
    (φ : CNF n) (_hk : IsKCNF k φ) :
    ¬ Satisfiable φ ↔
      ∃ H : Polynomial (ZMod p),
        sumHalfPoly (halfCurve (halfNodePts n p)) φ -
          H * ∏ y : Fin (n / 2) → Bool, (Polynomial.X - Polynomial.C (halfNodePts n p y)) = 0 := by
  have hpts : Function.Injective (halfNodePts n p) := halfNodePts_injective hp_half
  rw [sumHalfPoly_nonzero_iff_satisfiable hp_count hpts φ]
  push Not
  let S : Finset (ZMod p) := Finset.univ.image (halfNodePts n p)
  have hprod : (∏ t ∈ S, (Polynomial.X - Polynomial.C t)) =
      ∏ y : Fin (n / 2) → Bool, (Polynomial.X - Polynomial.C (halfNodePts n p y)) :=
    Finset.prod_image fun a _ b _ h => hpts h
  have hvan : (∀ y : Fin (n / 2) → Bool,
      (sumHalfPoly (halfCurve (halfNodePts n p)) φ).eval (halfNodePts n p y) = 0) ↔
      (∀ t ∈ S, (sumHalfPoly (halfCurve (halfNodePts n p)) φ).eval t = 0) := by
    constructor
    · intro hy t ht
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
      exact hy y
    · intro hS y
      exact hS _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
  rw [hvan, vanishes_on_finset_iff_prod_dvd S _, hprod]
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨H, ?_⟩
    rw [hH, mul_comm, sub_self]
  · rintro ⟨H, hH⟩
    exact ⟨H, by rw [mul_comm]; exact sub_eq_zero.mp hH⟩

/-- Syntactic univariate polynomial arithmetic expression AST over `ℤ` for `UPIT`. -/
inductive UPITExpr : Type
  | const : ℤ → UPITExpr
  | varX : UPITExpr
  | add : UPITExpr → UPITExpr → UPITExpr
  | sub : UPITExpr → UPITExpr → UPITExpr
  | mul : UPITExpr → UPITExpr → UPITExpr
  deriving DecidableEq, Repr

/-- Node count / syntactic formula size of a `UPITExpr`. -/
def UPITExpr.size : UPITExpr → ℕ
  | .const _ => 1
  | .varX => 1
  | .add a b => a.size + b.size + 1
  | .sub a b => a.size + b.size + 1
  | .mul a b => a.size + b.size + 1

/-- Semantic univariate polynomial in `ℤ[X]` represented by a `UPITExpr`. -/
noncomputable def UPITExpr.toPoly : UPITExpr → Polynomial ℤ
  | .const c => Polynomial.C c
  | .varX => Polynomial.X
  | .add a b => a.toPoly + b.toPoly
  | .sub a b => a.toPoly - b.toPoly
  | .mul a b => a.toPoly * b.toPoly

/-- Pointwise evaluation of a `UPITExpr` at `x : ℤ`. -/
def UPITExpr.eval (x : ℤ) : UPITExpr → ℤ
  | .const c => c
  | .varX => x
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x

/-- Pointwise evaluation matches `Polynomial.eval x e.toPoly`. -/
theorem UPITExpr.eval_eq_toPoly_eval (x : ℤ) (e : UPITExpr) :
    e.eval x = e.toPoly.eval x := by
  induction e with
  | const c => simp [UPITExpr.eval, UPITExpr.toPoly]
  | varX => simp [UPITExpr.eval, UPITExpr.toPoly]
  | add a b iha ihb => simp [UPITExpr.eval, UPITExpr.toPoly, iha, ihb]
  | sub a b iha ihb => simp [UPITExpr.eval, UPITExpr.toPoly, iha, ihb]
  | mul a b iha ihb => simp [UPITExpr.eval, UPITExpr.toPoly, iha, ihb]

/-- **Univariate Polynomial Identity Testing (`probUPIT`):**
Accepts `e : UPITExpr` iff `e` computes the zero polynomial in `ℤ[X]`. -/
def probUPIT (e : UPITExpr) : Prop := e.toPoly = 0

/-- Constructive witness of a non-trivial vanishing quadratic binomial identity
`(X - 1)(X + 1) - (X^2 - 1) = 0`. -/
def upitSampleZeroExpr : UPITExpr :=
  .sub (.mul (.sub .varX (.const 1)) (.add .varX (.const 1)))
    (.sub (.mul .varX .varX) (.const 1))

/-- The sample `UPITExpr` evaluates to `0` everywhere and solves `probUPIT`. -/
theorem upitSampleZeroExpr_is_zero :
    probUPIT upitSampleZeroExpr ∧ ∀ x : ℤ, upitSampleZeroExpr.eval x = 0 := by
  refine ⟨?_, fun x => by simp [upitSampleZeroExpr, UPITExpr.eval]; ring⟩
  simp only [probUPIT, upitSampleZeroExpr, UPITExpr.toPoly, map_one]
  ring

/-- Complemented `k`-UNSAT parameterized problem (`¬ Satisfiable x.2.1` on `k`-CNFs). -/
abbrev kUNSAT (k : ℕ) : ParamProblem where
  Inst := Σ n : ℕ, {φ : CNF n // IsKCNF k φ}
  param x := x.1
  size x := x.2.1.card + x.1
  Yes x := ¬ Satisfiable x.2.1

/-- Abstract nondeterministic exponential-time model capturing `NSETH` (`CGIMPS '16`) and
`UPIT ∈ NTIME[N^{2 - ε}]`. -/
structure NTimeModel where
  -- `InNTimeSAT A num den` holds when parameterized problem `A` is in `NTIME[2^{(num/den) n} poly]`.
  InNTimeSAT : ParamProblem → ℕ → ℕ → Prop
  -- `UPITInSubQuad ε_den` holds when `probUPIT` is decided in `NTIME[N^{(2 * ε_den - 1) / ε_den}]`,
  -- i.e., `NTIME[N^{2 - 1 / ε_den}]`.
  UPITInSubQuad : ℕ → Prop
  -- **Williams '16 Half-Variable `UNSAT → UPIT` Nondeterministic Compression:**
  -- If `UPIT ∈ NTIME[N^{(2q - 1) / q}]`, then guessing the quotient witness `H(X)` of the
  -- `O*(2^{n/2})`-sized `UPITExpr` puts `k`-`UNSAT` into `NTIME[2^{(2q - 1) / (2q) * n} poly]` for every `k`.
  upit_to_kunsat_compression :
    ∀ q : ℕ, 1 ≤ q → UPITInSubQuad q →
      ∀ k : ℕ, InNTimeSAT (kUNSAT k) (2 * q - 1) (2 * q)
  -- Monotonicity of nondeterministic exponential time exponents.
  ntime_mono : ∀ (P : ParamProblem) n₁ d₁ n₂ d₂, 0 < d₁ → 0 < d₂ → n₁ * d₂ ≤ n₂ * d₁ →
    InNTimeSAT P n₁ d₁ → InNTimeSAT P n₂ d₂

/-- **Nondeterministic SETH (`NSETH`, `CGIMPS '16`):**
For every `ε = 1 / b`, some `k` has `k`-`UNSAT` outside `NTIME[2^{(1 - 1/b) n} poly]`. -/
def NSETH (M : NTimeModel) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ k : ℕ, ¬ M.InNTimeSAT (kUNSAT k) (b - 1) b

/-- **`UPIT ∈ NTIME[N^{2 - ε}] ⇒ ¬ NSETH` (`upit_subquad_ntime_refutes_nseth`):**
If `probUPIT` lies in `NTIME[N^{2 - 1 / q}]` (`q ≥ 1`), then `k`-`UNSAT` lies in
`NTIME[2^{(1 - 1 / (2q)) n} poly]` for every `k` (since `(2q - 1) / (2q) = 1 - 1 / (2q)`),
directly refuting `NSETH` at `b = 2 * q`. -/
theorem upit_subquad_ntime_refutes_nseth (M : NTimeModel) {q : ℕ} (hq : 1 ≤ q)
    (hupit : M.UPITInSubQuad q) :
    (∀ k : ℕ, M.InNTimeSAT (kUNSAT k) (2 * q - 1) (2 * q)) ∧ ¬ NSETH M := by
  have hall : ∀ k : ℕ, M.InNTimeSAT (kUNSAT k) (2 * q - 1) (2 * q) :=
    M.upit_to_kunsat_compression q hq hupit
  refine ⟨hall, fun hnseth => ?_⟩
  obtain ⟨k, hk⟩ := hnseth (2 * q) (by omega)
  exact hk (hall k)

end PNP.Williams16MASETHBatchEvalAndUPITCore
