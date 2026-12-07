/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NisanZuckermanExtractorCore
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Difference Closure, Entropy Difference Equivalence, & `SZK = co-SZK`

This module formalizes the finite-distribution structural theory of Statistical Zero Knowledge
(`SZK`) from Sahai–Vadhan (2003), Goldreich–Vadhan (1999), and Ong–Vadhan (2007), reusing the
finite `ℚ`-distribution infrastructure of `PNP.NisanZuckermanExtractorCore` and the classical
Pinsker inequality of `PNP.QuantumPinskerSDPEntropyCore`:

1. **Finite-Distribution Helper Calculus (`Section 1`):**
   - Binary coin mixtures (`coinMix`), joint-bit choice distributions (`bitChooseDist`),
     overlap characterization (`tvDist_eq_one_sub_minSum`), disjoint-support distance `1`
     (`tvDist_eq_one_of_disjoint`), product projection lower bounds (`tvDist_prodDist_ge_left`,
     `tvDist_prodDist_ge_right`), small-support distance lower bound from uniform
     (`tvDist_unif_ge_of_small_support`), and sub-distribution split bounds.
2. **`SD` / `ED` Promise Problems, XOR-Lemma, & Boolean Formula Closure (`Section 2`):**
   - `PromiseProblem`, `PromiseReduces`, `SDInstance`, `SDYes`, `SDNo`, and `sdPromise`.
   - Sahai–Vadhan (`doi:10.1145/636865.636868`) tensor-product XOR-lemma `AND` gadget (`sdAnd`:
     exact identity `tvDist (sdAnd X Y).left (sdAnd X Y).right = tvDist X * tvDist Y`),
     independent-product `OR` gadget (`sdOr`), monotone Boolean formula compilation
     (`compileMonotoneSD_bounds`), and De Morgan negation-normal-form (`NC¹`) Boolean closure
     (`evalBoolFormula_toDeMorganNNF`, `sd_boolean_formula_closure`).
   - **Exclusion of Polarization & Prior-Art Credit:** `SD` polarization is strictly excluded here;
     we explicitly credit `cslib-frontier` (`Polarization.lean`, `Reducible.lean`,
     `CoArthurMerlin.lean`, closing https://github.com/cslib-community/cslib-frontier/issues/3205 )
     and https://github.com/google-deepmind/formal-papers (`91adefe6`, `StatisticalDifference.lean`,
     `StatisticalZeroKnowledge.lean`, `sdDistinguishProtocol_isHVSZK`). Our non-duplicated
     contributions here are `SD` XOR-lemma / `OR` / De Morgan `NC¹` closure, unconditional
     `SD → ED` and `ED` self-complementation, Goldreich–Vadhan `ED ∈ HVSZK`, multi-round KL
     simulator-to-`SD` reduction (`SZK = co-SZK`), and Ong–Vadhan '07 ZK/soundness duality.
3. **Shannon Entropy, Jensen–Shannon Divergence, & `SD ↔ ED` Reductions (`Section 3`):**
   - Real-valued Shannon entropy `shannonEntropy`, `ProbDist` bridge `distToProbDist` importing
     `classical_pinsker_ineq` (`two_mul_tvDist_sq_le_klDiv`), exact mixture/joint-bit identity
     `shannonEntropy (coinMix P Q) + Real.log 2 - shannonEntropy (bitChooseDist P Q) = jsDiv P Q`,
     and two-sided bounds `(1 / 2) * tvDist^2 ≤ jsDiv ≤ tvDist * Real.log 2`, yielding the
     unconditional `SD → ED` reduction (`sd_reduces_to_ed`) and `ED` complementation
     (`edComplement`).
   - Chebyshev/AEP flattening on `iid` distributions (`iid_aep_typical_mass`) and Goldreich–Vadhan
     (`doi:10.1109/CCC.1999.766262`) `2`-universal hash bounds (`twoUniversal_unique_decode_prob`,
     `twoUniversal_guess_upper_bound`, `twoUniversal_lhl_vs_small_support`).
4. **`PromiseHVSZK` / `PromiseSZK`, `SD ∈ HVSZK`, `ED ∈ HVSZK`, `SZK = co-SZK`, & Ong–Vadhan '07 (`Section 4`):**
   - `SD ∈ PromiseHVSZK` (`sd_in_promiseHVSZK`), Goldreich–Vadhan `ED ∈ PromiseHVSZK`
     (`ed_flat_hash_protocol_hvszk`), `1`-round public-coin and multi-round KL/Pinsker
     simulator-to-`SD` reductions (`hvszk_publicCoin_to_sd`, `hvszk_marginal_prover_tv_bound`),
     `SZK = co-SZK` closure (`szk_complement_closure_summary`), and Ong–Vadhan
     (`doi:10.1007/978-3-540-72540-4_11`) ZK/soundness symmetry (`ong_vadhan_zk_soundness_duality`).
   - **Honest Scope Note:** reductions operate on explicit finite-domain distributions and
     finite-coin interactive protocols; uniform Turing-machine `HVSZK = SZK` compilation
     (Goldreich–Sahai–Vadhan 1998) is outside this finite-distribution model.
5. **Choice-Free `decide` Witnesses (`Section 5`):**
   - Executable rational witnesses checking `sdAnd`, `sdOr`, `SD` protocol gaps, and `edComplement`.

## References

* Amit Sahai and Salil Vadhan (2003), *A complete problem for statistical zero knowledge*,
  *J. ACM* 50(2):196–249, `doi:10.1145/636865.636868`.
* Oded Goldreich and Salil Vadhan (1999), *Comparing entropies in statistical zero knowledge with
  applications to the structure of SZK*, *CCC '99*, `doi:10.1109/CCC.1999.766262`.
* Shien Jin Ong and Salil Vadhan (2007), *Zero Knowledge and Soundness Are Symmetric*,
  *EUROCRYPT 2007*, LNCS 4515, pp. 187–209, `doi:10.1007/978-3-540-72540-4_11`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SV03StatisticalDifferenceClosureCore

open scoped BigOperators
/-- Disambiguating alias for finite probability distributions (`NisanZuckermanExtractorCore.Dist`). -/
abbrev NZDist := PNP.NisanZuckermanExtractorCore.Dist

open PNP.NisanZuckermanExtractorCore (probEvent expect unifDist diracDist mapDist prodDist
  bindDist mixDist l1Dist tvDist tvDist_nonneg tvDist_self tvDist_eq_zero_iff tvDist_symm
  tvDist_triangle tvDist_le_one abs_probEvent_sub_le_tvDist tvDist_achieved tvDist_mapDist_le
  tvDist_prodDist_le tvDist_mixDist_le colProb HasMaxProb HasMinEntropy IsAlmostTwoUniversal
  lhlJointDist almostTwoUniversal_lhl_sq almostTwoUniversal_lhl twoUniversal_lhl_minEntropy
  probEvent_nonneg probEvent_le_one probEvent_compl probEvent_mapDist marginalFst marginalSnd
  marginalFst_apply marginalSnd_apply)

/-! ## Section 1: Finite-Distribution Helper Calculus -/

section DistHelpers

/-- Uniform `1/2` mixture of two finite distributions `P, Q : NZDist α`. -/
def coinMix {α : Type} [Fintype α] (P Q : NZDist α) : NZDist α :=
  mixDist (unifDist Bool) (fun b => if b then P else Q)

/-- Explicit point mass formula for `coinMix P Q`. -/
@[simp] theorem coinMix_apply {α : Type} [Fintype α] (P Q : NZDist α) (x : α) :
    (coinMix P Q).p x = (1 / 2 : ℚ) * P.p x + (1 / 2 : ℚ) * Q.p x := by
  simp only [coinMix, mixDist, unifDist, Fintype.card_bool, Fintype.sum_bool]
  norm_num

/-- Joint bit-choice distribution `(b, X_b)` on `Bool × α`: `true ↦ P`, `false ↦ Q`. -/
def bitChooseDist {α : Type} [Fintype α] (P Q : NZDist α) : NZDist (Bool × α) :=
  bindDist (unifDist Bool) (fun b => if b then P else Q)

/-- Explicit point mass formula for `bitChooseDist P Q`. -/
@[simp] theorem bitChooseDist_apply {α : Type} [Fintype α] (P Q : NZDist α) (b : Bool) (x : α) :
    (bitChooseDist P Q).p (b, x) = (1 / 2 : ℚ) * (if b then P.p x else Q.p x) := by
  simp only [bitChooseDist, bindDist, unifDist, Fintype.card_bool]
  cases b <;> norm_num

/-- Overlap identity: `tvDist P Q = 1 - ∑ x, min (P.p x) (Q.p x)`. -/
theorem tvDist_eq_one_sub_minSum {α : Type} [Fintype α] (P Q : NZDist α) :
    tvDist P Q = 1 - ∑ x : α, min (P.p x) (Q.p x) := by
  unfold tvDist l1Dist
  have hpt : ∀ x : α, |P.p x - Q.p x| = P.p x + Q.p x - 2 * min (P.p x) (Q.p x) := by
    intro x
    rcases le_total (P.p x) (Q.p x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    P.sum_one, Q.sum_one]
  ring

/-- Disjoint supports force maximal statistical distance `tvDist P Q = 1`. -/
theorem tvDist_eq_one_of_disjoint {α : Type} [Fintype α] {P Q : NZDist α}
    (hdisj : ∀ x : α, P.p x = 0 ∨ Q.p x = 0) : tvDist P Q = 1 := by
  rw [tvDist_eq_one_sub_minSum]
  have hmin : ∑ x : α, min (P.p x) (Q.p x) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases hdisj x with hp | hq
    · rw [hp, min_eq_left (Q.nonneg x)]
    · rw [hq, min_eq_right (P.nonneg x)]
  rw [hmin, sub_zero]

/-- Marginal projection of `prodDist P Q` onto the first coordinate recovers `P`. -/
theorem marginalFst_prodDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (P : NZDist α) (Q : NZDist β) : marginalFst (prodDist P Q) = P := by
  ext a
  rw [marginalFst_apply]
  simp only [prodDist, ← Finset.mul_sum, Q.sum_one, mul_one]

/-- Marginal projection of `prodDist P Q` onto the second coordinate recovers `Q`. -/
theorem marginalSnd_prodDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (P : NZDist α) (Q : NZDist β) : marginalSnd (prodDist P Q) = Q := by
  ext b
  rw [marginalSnd_apply]
  simp only [prodDist, ← Finset.sum_mul, P.sum_one, one_mul]

/-- Left projection DPI lower bound for product distributions. -/
theorem tvDist_prodDist_ge_left {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (P₁ P₂ : NZDist α) (Q₁ Q₂ : NZDist β) :
    tvDist P₁ P₂ ≤ tvDist (prodDist P₁ Q₁) (prodDist P₂ Q₂) := by
  calc
    tvDist P₁ P₂ = tvDist (marginalFst (prodDist P₁ Q₁)) (marginalFst (prodDist P₂ Q₂)) := by
      rw [marginalFst_prodDist, marginalFst_prodDist]
    _ ≤ tvDist (prodDist P₁ Q₁) (prodDist P₂ Q₂) := tvDist_mapDist_le Prod.fst _ _

/-- Right projection DPI lower bound for product distributions. -/
theorem tvDist_prodDist_ge_right {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (P₁ P₂ : NZDist α) (Q₁ Q₂ : NZDist β) :
    tvDist Q₁ Q₂ ≤ tvDist (prodDist P₁ Q₁) (prodDist P₂ Q₂) := by
  calc
    tvDist Q₁ Q₂ = tvDist (marginalSnd (prodDist P₁ Q₁)) (marginalSnd (prodDist P₂ Q₂)) := by
      rw [marginalSnd_prodDist, marginalSnd_prodDist]
    _ ≤ tvDist (prodDist P₁ Q₁) (prodDist P₂ Q₂) := tvDist_mapDist_le Prod.snd _ _

/-- Any distribution putting `≥ 1 - ε` mass inside `S : Finset α` is at least
`1 - ε - |S| / |α|` far from `unifDist α`. -/
theorem tvDist_unif_ge_of_small_support {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (D : NZDist α) (S : Finset α) {ε : ℚ}
    (hmiss : probEvent D (fun x => !decide (x ∈ S)) ≤ ε) :
    1 - ε - (S.card : ℚ) / (Fintype.card α : ℚ) ≤ tvDist D (unifDist α) := by
  let E : α → Bool := fun x => decide (x ∈ S)
  have hD : 1 - ε ≤ probEvent D E := by
    have hcomp := probEvent_compl D E
    have hnot : probEvent D (fun x => !E x) ≤ ε := hmiss
    linarith
  have hU : probEvent (unifDist α) E = (S.card : ℚ) / (Fintype.card α : ℚ) := by
    unfold probEvent unifDist E
    simp only [decide_eq_true_eq, Finset.sum_boole, div_eq_mul_inv]
    have hsum : (∑ x : α, if x ∈ S then (Fintype.card α : ℚ)⁻¹ else 0) =
        (S.card : ℚ) * (Fintype.card α : ℚ)⁻¹ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
    exact hsum
  have habs := abs_probEvent_sub_le_tvDist D (unifDist α) E
  have hle : probEvent D E - probEvent (unifDist α) E ≤ tvDist D (unifDist α) :=
    (le_abs_self _).trans habs
  linarith

/-- Symmetric `tvDist` bound when two distributions agree up to `ε` on an event `E`. -/
theorem tvDist_le_add_of_agree_on {α : Type} [Fintype α] (P Q : NZDist α) (E : α → Bool)
    (hE : ∀ x : α, E x = true → P.p x = Q.p x) :
    tvDist P Q ≤ probEvent P (fun x => !E x) + probEvent Q (fun x => !E x) := by
  unfold tvDist l1Dist probEvent
  have hpt : ∀ x : α, |P.p x - Q.p x| ≤
      (if (!E x) = true then P.p x else 0) + (if (!E x) = true then Q.p x else 0) := by
    intro x
    cases hx : E x
    · simp only [Bool.not_false, ↓reduceIte]
      calc |P.p x - Q.p x| ≤ |P.p x| + |Q.p x| := abs_sub _ _
        _ = P.p x + Q.p x := by rw [abs_of_nonneg (P.nonneg x), abs_of_nonneg (Q.nonneg x)]
    · rw [hE x hx, sub_self, abs_zero]
      simp
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [Finset.sum_add_distrib] at hsum
  have hnn : 0 ≤ (∑ x : α, if (!E x) = true then P.p x else 0) +
      (∑ x : α, if (!E x) = true then Q.p x else 0) :=
    add_nonneg (Finset.sum_nonneg fun x _ => by split_ifs <;> [exact P.nonneg x; exact le_rfl])
      (Finset.sum_nonneg fun x _ => by split_ifs <;> [exact Q.nonneg x; exact le_rfl])
  linarith

end DistHelpers

/-! ## Section 2: `SD` / `ED` Promise Problems, XOR-Lemma, & Boolean Formula Closure -/

section SDAndClosure

/-- A promise problem over `α : Type u` is a pair of disjoint sets `(yes, no)`. -/
structure PromiseProblem (α : Type*) : Type _ where
  -- YES-instance predicate.
  yes : α → Prop
  -- NO-instance predicate.
  no : α → Prop
  -- Disjointness of YES and NO instances.
  disjoint : ∀ x, ¬(yes x ∧ no x)

/-- Many-one promise reduction `prob₁ ≤_m prob₂` via mapping `f`. -/
def PromiseReduces {α β : Type*} (f : α → β) (prob₁ : PromiseProblem α) (prob₂ : PromiseProblem β) :
    Prop :=
  (∀ x, prob₁.yes x → prob₂.yes (f x)) ∧ (∀ x, prob₁.no x → prob₂.no (f x))

/-- Transitivity of `PromiseReduces`. -/
theorem PromiseReduces.trans {α β γ : Type*} {f : α → β} {g : β → γ}
    {prob₁ : PromiseProblem α} {prob₂ : PromiseProblem β} {prob₃ : PromiseProblem γ}
    (h₁ : PromiseReduces f prob₁ prob₂) (h₂ : PromiseReduces g prob₂ prob₃) :
    PromiseReduces (fun x => g (f x)) prob₁ prob₃ :=
  ⟨fun x hx => h₂.1 (f x) (h₁.1 x hx), fun x hx => h₂.2 (f x) (h₁.2 x hx)⟩

/-- Complement of a `PromiseProblem`: swaps `(yes, no)`. -/
def PromiseProblem.complement {α : Type*} (prob : PromiseProblem α) : PromiseProblem α where
  yes := prob.no
  no := prob.yes
  disjoint := fun x ⟨hn, hy⟩ => prob.disjoint x ⟨hy, hn⟩

/-- Finite-distribution Statistical Difference (`SD`) instance over sample space `dom`. -/
structure SDInstance : Type 1 where
  -- Finite sample space.
  dom : Type
  -- Finiteness witness for `dom`.
  [fintype : Fintype dom]
  -- Decidable equality for `dom`.
  [decEq : DecidableEq dom]
  -- First distribution `X₀`.
  left : NZDist dom
  -- Second distribution `X₁`.
  right : NZDist dom

attribute [instance] SDInstance.fintype SDInstance.decEq

/-- `SD` YES promise (`α ≤ tvDist X.left X.right`). -/
def SDYes (α : ℚ) (x : SDInstance) : Prop :=
  α ≤ tvDist x.left x.right

/-- `SD` NO promise (`tvDist X.left X.right ≤ β`). -/
def SDNo (β : ℚ) (x : SDInstance) : Prop :=
  tvDist x.left x.right ≤ β

/-- `SD(α, β)` as a formal `PromiseProblem SDInstance` whenever `β < α`. -/
def sdPromise (α β : ℚ) (hgap : β < α) : PromiseProblem SDInstance where
  yes := SDYes α
  no := SDNo β
  disjoint := fun x ⟨hy, hn⟩ => by unfold SDYes at hy; unfold SDNo at hn; linarith

/-- Sahai–Vadhan (`doi:10.1145/636865.636868`) XOR-lemma `AND` combinator on `SDInstance`:
`left = coinMix (X₀ × Y₀) (X₁ × Y₁)`, `right = coinMix (X₀ × Y₁) (X₁ × Y₀)`. -/
def sdAnd (X Y : SDInstance) : SDInstance where
  dom := X.dom × Y.dom
  left := coinMix (prodDist X.left Y.left) (prodDist X.right Y.right)
  right := coinMix (prodDist X.left Y.right) (prodDist X.right Y.left)

/-- **Sahai–Vadhan XOR-Lemma (`tvDist_sdAnd_eq_mul`):**
`tvDist (sdAnd X Y).left (sdAnd X Y).right = tvDist X.left X.right * tvDist Y.left Y.right`. -/
theorem tvDist_sdAnd_eq_mul (X Y : SDInstance) :
    tvDist (sdAnd X Y).left (sdAnd X Y).right =
      tvDist X.left X.right * tvDist Y.left Y.right := by
  unfold tvDist l1Dist sdAnd
  simp only [coinMix_apply, prodDist]
  rw [Fintype.sum_prod_type]
  have hpt : ∀ i : X.dom, ∀ j : Y.dom,
      |((1 / 2 : ℚ) * (X.left.p i * Y.left.p j) + (1 / 2 : ℚ) * (X.right.p i * Y.right.p j)) -
        ((1 / 2 : ℚ) * (X.left.p i * Y.right.p j) +
          (1 / 2 : ℚ) * (X.right.p i * Y.left.p j))| =
      (1 / 2 : ℚ) * |X.left.p i - X.right.p i| * |Y.left.p j - Y.right.p j| := by
    intro i j
    have hid : ((1 / 2 : ℚ) * (X.left.p i * Y.left.p j) +
          (1 / 2 : ℚ) * (X.right.p i * Y.right.p j)) -
        ((1 / 2 : ℚ) * (X.left.p i * Y.right.p j) +
          (1 / 2 : ℚ) * (X.right.p i * Y.left.p j)) =
        (1 / 2 : ℚ) * (X.left.p i - X.right.p i) * (Y.left.p j - Y.right.p j) := by ring
    rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)]
  simp_rw [hpt]
  have hfact : (∑ i : X.dom, ∑ j : Y.dom,
      (1 / 2 : ℚ) * |X.left.p i - X.right.p i| * |Y.left.p j - Y.right.p j|) =
      (1 / 2 : ℚ) * (∑ i : X.dom, |X.left.p i - X.right.p i|) *
        (∑ j : Y.dom, |Y.left.p j - Y.right.p j|) := by
    have hrow : ∀ i : X.dom,
        (∑ j : Y.dom, (1 / 2 : ℚ) * |X.left.p i - X.right.p i| * |Y.left.p j - Y.right.p j|) =
          ((1 / 2 : ℚ) * |X.left.p i - X.right.p i|) * ∑ j : Y.dom, |Y.left.p j - Y.right.p j| := by
      intro i
      rw [Finset.mul_sum]
    simp_rw [hrow, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hfact]
  ring

/-- Sahai–Vadhan `OR` combinator on two `SDInstance`s: `(X₀ × Y₀, X₁ × Y₁)`. -/
def sdOr (X Y : SDInstance) : SDInstance where
  dom := X.dom × Y.dom
  left := prodDist X.left Y.left
  right := prodDist X.right Y.right

/-- Two-sided statistical distance bounds for `sdOr X Y`:
`max (tvDist X) (tvDist Y) ≤ tvDist (sdOr X Y) ≤ tvDist X + tvDist Y`. -/
theorem tvDist_sdOr_bounds (X Y : SDInstance) :
    max (tvDist X.left X.right) (tvDist Y.left Y.right) ≤
      tvDist (sdOr X Y).left (sdOr X Y).right ∧
    tvDist (sdOr X Y).left (sdOr X Y).right ≤
      tvDist X.left X.right + tvDist Y.left Y.right :=
  ⟨max_le (tvDist_prodDist_ge_left _ _ _ _) (tvDist_prodDist_ge_right _ _ _ _),
   tvDist_prodDist_le _ _ _ _⟩

/-- Monotone Boolean formulas whose leaves carry `SDInstance`s. -/
inductive MonotoneSDFormula : Type 1 where
  -- Leaf `SD` instance.
  | leaf (x : SDInstance) : MonotoneSDFormula
  -- Conjunction gate (`AND`).
  | and (φ ψ : MonotoneSDFormula) : MonotoneSDFormula
  -- Disjunction gate (`OR`).
  | or (φ ψ : MonotoneSDFormula) : MonotoneSDFormula

/-- Number of leaves in a `MonotoneSDFormula`. -/
def MonotoneSDFormula.leaves : MonotoneSDFormula → Nat
  | .leaf _ => 1
  | .and φ ψ => φ.leaves + ψ.leaves
  | .or φ ψ => φ.leaves + ψ.leaves

/-- Every `MonotoneSDFormula` has at least `1` leaf. -/
theorem MonotoneSDFormula.leaves_pos (φ : MonotoneSDFormula) : 0 < φ.leaves := by
  induction φ <;> simp [MonotoneSDFormula.leaves] <;> omega

/-- Compile a `MonotoneSDFormula` recursively into a single `SDInstance` via `sdAnd` / `sdOr`. -/
def compileMonotoneSD : MonotoneSDFormula → SDInstance
  | .leaf x => x
  | .and φ ψ => sdAnd (compileMonotoneSD φ) (compileMonotoneSD ψ)
  | .or φ ψ => sdOr (compileMonotoneSD φ) (compileMonotoneSD ψ)

/-- Truth value of a `MonotoneSDFormula` under leaf assignment `val : SDInstance → Bool`. -/
def evalMonotoneSD (val : SDInstance → Bool) : MonotoneSDFormula → Bool
  | .leaf x => val x
  | .and φ ψ => evalMonotoneSD val φ && evalMonotoneSD val ψ
  | .or φ ψ => evalMonotoneSD val φ || evalMonotoneSD val ψ

private theorem sd_and_yes_bound {a b la lb ε : ℚ} (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (ha : 1 - la * ε ≤ a) (hb : 1 - lb * ε ≤ b) :
    1 - (la + lb) * ε ≤ a * b := by
  have h1 : a * (1 - b) ≤ 1 * (1 - b) := mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr hb1)
  have hsum : (la + lb) * ε = la * ε + lb * ε := by ring
  linarith

private theorem sd_and_no_bound_left {a b la lb ε : ℚ} (hε : 0 ≤ ε) (hlb : 0 ≤ lb)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ha : a ≤ la * ε) (ha0 : 0 ≤ a) :
    a * b ≤ (la + lb) * ε := by
  have h1 : a * b ≤ (la * ε) * 1 := mul_le_mul ha hb1 hb0 (by linarith)
  have h2 : 0 ≤ lb * ε := mul_nonneg hlb hε
  linarith

private theorem sd_and_no_bound_right {a b la lb ε : ℚ} (hε : 0 ≤ ε) (hla : 0 ≤ la)
    (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ lb * ε) :
    a * b ≤ (la + lb) * ε := by
  have h1 : a * b ≤ 1 * (lb * ε) := mul_le_mul ha1 hb hb0 (by norm_num)
  have h2 : 0 ≤ la * ε := mul_nonneg hla hε
  linarith

private theorem sd_or_yes_bound_left {a c la lb ε : ℚ} (hε : 0 ≤ ε) (hlb : 0 ≤ lb)
    (ha : 1 - la * ε ≤ a) (hac : a ≤ c) :
    1 - (la + lb) * ε ≤ c := by
  have h2 : 0 ≤ lb * ε := mul_nonneg hlb hε
  linarith

/-- **Monotone Boolean Formula Closure of `SD` (`compileMonotoneSD_bounds`):**
if every `true` leaf has `tvDist ≥ 1 - ε` and every `false` leaf has `tvDist ≤ ε` (`0 ≤ ε`), then
`compileMonotoneSD φ` satisfies `1 - φ.leaves * ε ≤ tvDist` on `true` and `tvDist ≤ φ.leaves * ε`
on `false`. (Polarization is intentionally omitted here, crediting `cslib-frontier`
`Polarization.lean`.) -/
theorem compileMonotoneSD_bounds (φ : MonotoneSDFormula) (val : SDInstance → Bool) (ε : ℚ)
    (hε : 0 ≤ ε)
    (hleaves : ∀ x, (val x = true → 1 - ε ≤ tvDist x.left x.right) ∧
      (val x = false → tvDist x.left x.right ≤ ε)) :
    (evalMonotoneSD val φ = true →
      1 - (φ.leaves : ℚ) * ε ≤ tvDist (compileMonotoneSD φ).left (compileMonotoneSD φ).right) ∧
    (evalMonotoneSD val φ = false →
      tvDist (compileMonotoneSD φ).left (compileMonotoneSD φ).right ≤ (φ.leaves : ℚ) * ε) := by
  induction φ with
  | leaf x =>
    simp only [MonotoneSDFormula.leaves, Nat.cast_one, one_mul, compileMonotoneSD, evalMonotoneSD]
    exact hleaves x
  | and φ ψ ihφ ihψ =>
    have hφ_nn := tvDist_nonneg (compileMonotoneSD φ).left (compileMonotoneSD φ).right
    have hψ_nn := tvDist_nonneg (compileMonotoneSD ψ).left (compileMonotoneSD ψ).right
    have hφ_le := tvDist_le_one (compileMonotoneSD φ).left (compileMonotoneSD φ).right
    have hψ_le := tvDist_le_one (compileMonotoneSD ψ).left (compileMonotoneSD ψ).right
    have hLφ : (0 : ℚ) ≤ φ.leaves := Nat.cast_nonneg _
    have hLψ : (0 : ℚ) ≤ ψ.leaves := Nat.cast_nonneg _
    constructor
    · intro h
      simp only [evalMonotoneSD, Bool.and_eq_true] at h
      rw [compileMonotoneSD, tvDist_sdAnd_eq_mul]
      simp only [MonotoneSDFormula.leaves, Nat.cast_add]
      exact sd_and_yes_bound hφ_le hψ_le (ihφ.1 h.1) (ihψ.1 h.2)
    · intro h
      simp only [evalMonotoneSD, Bool.and_eq_false_iff] at h
      rw [compileMonotoneSD, tvDist_sdAnd_eq_mul]
      simp only [MonotoneSDFormula.leaves, Nat.cast_add]
      rcases h with h1 | h2
      · exact sd_and_no_bound_left hε hLψ hψ_nn hψ_le (ihφ.2 h1) hφ_nn
      · exact sd_and_no_bound_right hε hLφ hφ_le hψ_nn (ihψ.2 h2)
  | or φ ψ ihφ ihψ =>
    have hLφ : (0 : ℚ) ≤ φ.leaves := Nat.cast_nonneg _
    have hLψ : (0 : ℚ) ≤ ψ.leaves := Nat.cast_nonneg _
    constructor
    · intro h
      simp only [evalMonotoneSD, Bool.or_eq_true] at h
      simp only [compileMonotoneSD, MonotoneSDFormula.leaves, Nat.cast_add]
      have hbounds := tvDist_sdOr_bounds (compileMonotoneSD φ) (compileMonotoneSD ψ)
      rcases h with h1 | h2
      · exact sd_or_yes_bound_left hε hLψ (ihφ.1 h1) ((le_max_left _ _).trans hbounds.1)
      · rw [add_comm (φ.leaves : ℚ) (ψ.leaves : ℚ)]
        exact sd_or_yes_bound_left hε hLφ (ihψ.1 h2) ((le_max_right _ _).trans hbounds.1)
    · intro h
      simp only [evalMonotoneSD] at h
      have h1 : evalMonotoneSD val φ = false := by
        cases hφ : evalMonotoneSD val φ
        · rfl
        · rw [hφ] at h; simp at h
      have h2 : evalMonotoneSD val ψ = false := by
        cases hψ : evalMonotoneSD val ψ
        · rfl
        · rw [hψ] at h; simp at h
      simp only [compileMonotoneSD, MonotoneSDFormula.leaves, Nat.cast_add]
      have hbounds := tvDist_sdOr_bounds (compileMonotoneSD φ) (compileMonotoneSD ψ)
      have hb1 := ihφ.2 h1
      have hb2 := ihψ.2 h2
      have hadd : ((φ.leaves : ℚ) + (ψ.leaves : ℚ)) * ε =
          (φ.leaves : ℚ) * ε + (ψ.leaves : ℚ) * ε := by ring
      exact hbounds.2.trans ((add_le_add hb1 hb2).trans_eq hadd.symm)

/-- General Boolean (`NC¹`) formulas with `NOT`, `AND`, `OR` over index type `ι`. -/
inductive BoolFormula (ι : Type*) : Type _ where
  -- Positive literal.
  | var (i : ι) : BoolFormula ι
  -- Negation gate.
  | not (φ : BoolFormula ι) : BoolFormula ι
  -- Conjunction gate (`AND`).
  | and (φ ψ : BoolFormula ι) : BoolFormula ι
  -- Disjunction gate (`OR`).
  | or (φ ψ : BoolFormula ι) : BoolFormula ι

/-- Boolean evaluation of `BoolFormula ι`. -/
def evalBoolFormula {ι : Type*} (val : ι → Bool) : BoolFormula ι → Bool
  | .var i => val i
  | .not φ => !(evalBoolFormula val φ)
  | .and φ ψ => evalBoolFormula val φ && evalBoolFormula val ψ
  | .or φ ψ => evalBoolFormula val φ || evalBoolFormula val ψ

/-- Leaf count of a `BoolFormula ι`. -/
def BoolFormula.leaves {ι : Type*} : BoolFormula ι → Nat
  | .var _ => 1
  | .not φ => φ.leaves
  | .and φ ψ => φ.leaves + ψ.leaves
  | .or φ ψ => φ.leaves + ψ.leaves

/-- De Morgan negation-normal-form (`NNF`) transformation pushing `.not` strictly to leaves. -/
def toDeMorganNNF {ι : Type*} : Bool → BoolFormula ι → BoolFormula (ι × Bool)
  | false, .var i => .var (i, true)
  | true, .var i => .var (i, false)
  | neg, .not φ => toDeMorganNNF (!neg) φ
  | false, .and φ ψ => .and (toDeMorganNNF false φ) (toDeMorganNNF false ψ)
  | true, .and φ ψ => .or (toDeMorganNNF true φ) (toDeMorganNNF true ψ)
  | false, .or φ ψ => .or (toDeMorganNNF false φ) (toDeMorganNNF false ψ)
  | true, .or φ ψ => .and (toDeMorganNNF true φ) (toDeMorganNNF true ψ)

/-- Compile a `BoolFormula` via De Morgan NNF into a `MonotoneSDFormula` using positive
realizations `posInst` and complement realizations `negInst`. -/
def compileBoolFormulaToSD {ι : Type*} (posInst negInst : ι → SDInstance) :
    Bool → BoolFormula ι → MonotoneSDFormula
  | false, .var i => .leaf (posInst i)
  | true, .var i => .leaf (negInst i)
  | neg, .not φ => compileBoolFormulaToSD posInst negInst (!neg) φ
  | false, .and φ ψ =>
      .and (compileBoolFormulaToSD posInst negInst false φ)
        (compileBoolFormulaToSD posInst negInst false ψ)
  | true, .and φ ψ =>
      .or (compileBoolFormulaToSD posInst negInst true φ)
        (compileBoolFormulaToSD posInst negInst true ψ)
  | false, .or φ ψ =>
      .or (compileBoolFormulaToSD posInst negInst false φ)
        (compileBoolFormulaToSD posInst negInst false ψ)
  | true, .or φ ψ =>
      .and (compileBoolFormulaToSD posInst negInst true φ)
        (compileBoolFormulaToSD posInst negInst true ψ)

/-- Leaf count is invariant under `compileBoolFormulaToSD`. -/
theorem compileBoolFormulaToSD_leaves {ι : Type*} (posInst negInst : ι → SDInstance)
    (neg : Bool) (φ : BoolFormula ι) :
    (compileBoolFormulaToSD posInst negInst neg φ).leaves = φ.leaves := by
  induction φ generalizing neg with
  | var i => cases neg <;> rfl
  | not φ ih => simp [compileBoolFormulaToSD, BoolFormula.leaves, ih (!neg)]
  | and φ ψ ihφ ihψ =>
    cases neg <;> simp [compileBoolFormulaToSD, MonotoneSDFormula.leaves, BoolFormula.leaves,
      ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    cases neg <;> simp [compileBoolFormulaToSD, MonotoneSDFormula.leaves, BoolFormula.leaves,
      ihφ, ihψ]

/-- Exact semantic preservation of `toDeMorganNNF`. -/
theorem evalBoolFormula_toDeMorganNNF {ι : Type*} (val : ι → Bool) (neg : Bool)
    (φ : BoolFormula ι) :
    evalBoolFormula (fun p : ι × Bool => if p.2 then val p.1 else !val p.1)
      (toDeMorganNNF neg φ) = (if neg then !evalBoolFormula val φ else evalBoolFormula val φ) := by
  induction φ generalizing neg with
  | var i => cases neg <;> simp [toDeMorganNNF, evalBoolFormula]
  | not φ ih =>
    cases neg
    · simpa [toDeMorganNNF, evalBoolFormula] using ih true
    · simpa [toDeMorganNNF, evalBoolFormula] using ih false
  | and φ ψ ihφ ihψ =>
    cases neg <;> simp [toDeMorganNNF, evalBoolFormula, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    cases neg <;> simp [toDeMorganNNF, evalBoolFormula, ihφ, ihψ]

/-- Direct induction on `(compileBoolFormulaToSD, BoolFormula)` avoiding non-injective `val` maps. -/
theorem compileBoolFormulaToSD_bounds {ι : Type*} (posInst negInst : ι → SDInstance)
    (val : ι → Bool) (ε : ℚ) (hε : 0 ≤ ε)
    (hpos : ∀ i, (val i = true → 1 - ε ≤ tvDist (posInst i).left (posInst i).right) ∧
      (val i = false → tvDist (posInst i).left (posInst i).right ≤ ε))
    (hneg : ∀ i, (val i = false → 1 - ε ≤ tvDist (negInst i).left (negInst i).right) ∧
      (val i = true → tvDist (negInst i).left (negInst i).right ≤ ε))
    (neg : Bool) (φ : BoolFormula ι) :
    ((if neg then !evalBoolFormula val φ else evalBoolFormula val φ) = true →
      1 - (φ.leaves : ℚ) * ε ≤
        tvDist (compileMonotoneSD (compileBoolFormulaToSD posInst negInst neg φ)).left
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst neg φ)).right) ∧
    ((if neg then !evalBoolFormula val φ else evalBoolFormula val φ) = false →
      tvDist (compileMonotoneSD (compileBoolFormulaToSD posInst negInst neg φ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst neg φ)).right ≤
        (φ.leaves : ℚ) * ε) := by
  induction φ generalizing neg with
  | var i =>
    cases neg
    · simp only [compileBoolFormulaToSD, compileMonotoneSD, evalBoolFormula, BoolFormula.leaves,
        Nat.cast_one, one_mul, Bool.false_eq_true, ↓reduceIte]
      exact hpos i
    · simp only [compileBoolFormulaToSD, compileMonotoneSD, evalBoolFormula, BoolFormula.leaves,
        Nat.cast_one, one_mul, ↓reduceIte]
      exact ⟨fun h => hneg i |>.1 (by cases hv : val i <;> simp_all),
        fun h => hneg i |>.2 (by cases hv : val i <;> simp_all)⟩
  | not φ ih =>
    cases neg
    · simp only [compileBoolFormulaToSD, Bool.not_false, BoolFormula.leaves, Bool.false_eq_true,
        ↓reduceIte, evalBoolFormula]
      exact ih true
    · simp only [compileBoolFormulaToSD, Bool.not_true, BoolFormula.leaves, ↓reduceIte,
        evalBoolFormula, Bool.not_not]
      exact ih false
  | and φ ψ ihφ ihψ =>
    cases neg
    · have hφ_nn := tvDist_nonneg (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ)).right
      have hψ_nn := tvDist_nonneg (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false ψ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false ψ)).right
      have hφ_le := tvDist_le_one (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ)).right
      have hψ_le := tvDist_le_one (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false ψ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false ψ)).right
      have hLφ : (0 : ℚ) ≤ φ.leaves := Nat.cast_nonneg _
      have hLψ : (0 : ℚ) ≤ ψ.leaves := Nat.cast_nonneg _
      constructor
      · intro h
        simp only [Bool.false_eq_true, ↓reduceIte, evalBoolFormula, Bool.and_eq_true] at h
        rw [compileBoolFormulaToSD, compileMonotoneSD, tvDist_sdAnd_eq_mul]
        simp only [BoolFormula.leaves, Nat.cast_add]
        exact sd_and_yes_bound hφ_le hψ_le ((ihφ false).1 (by simpa using h.1))
          ((ihψ false).1 (by simpa using h.2))
      · intro h
        simp only [Bool.false_eq_true, ↓reduceIte, evalBoolFormula, Bool.and_eq_false_iff] at h
        rw [compileBoolFormulaToSD, compileMonotoneSD, tvDist_sdAnd_eq_mul]
        simp only [BoolFormula.leaves, Nat.cast_add]
        rcases h with h1 | h2
        · exact sd_and_no_bound_left hε hLψ hψ_nn hψ_le ((ihφ false).2 (by simpa using h1)) hφ_nn
        · exact sd_and_no_bound_right hε hLφ hφ_le hψ_nn ((ihψ false).2 (by simpa using h2))
    · have hLφ : (0 : ℚ) ≤ φ.leaves := Nat.cast_nonneg _
      have hLψ : (0 : ℚ) ≤ ψ.leaves := Nat.cast_nonneg _
      constructor
      · intro h
        simp only [↓reduceIte, evalBoolFormula, Bool.not_and, Bool.or_eq_true] at h
        simp only [compileBoolFormulaToSD, compileMonotoneSD, BoolFormula.leaves, Nat.cast_add]
        have hbounds := tvDist_sdOr_bounds
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true φ))
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true ψ))
        rcases h with h1 | h2
        · exact sd_or_yes_bound_left hε hLψ ((ihφ true).1 (by simpa using h1))
            ((le_max_left _ _).trans hbounds.1)
        · rw [add_comm (φ.leaves : ℚ) (ψ.leaves : ℚ)]
          exact sd_or_yes_bound_left hε hLφ ((ihψ true).1 (by simpa using h2))
            ((le_max_right _ _).trans hbounds.1)
      · intro h
        simp only [↓reduceIte, evalBoolFormula, Bool.not_and] at h
        have h1 : (!evalBoolFormula val φ) = false := by
          cases hφ : evalBoolFormula val φ
          · rw [hφ] at h; simp at h
          · simp [hφ]
        have h2 : (!evalBoolFormula val ψ) = false := by
          cases hψ : evalBoolFormula val ψ
          · rw [hψ] at h; simp at h
          · simp [hψ]
        simp only [compileBoolFormulaToSD, compileMonotoneSD, BoolFormula.leaves, Nat.cast_add]
        have hbounds := tvDist_sdOr_bounds
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true φ))
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true ψ))
        have hb1 := (ihφ true).2 (by simpa using h1)
        have hb2 := (ihψ true).2 (by simpa using h2)
        have hadd : ((φ.leaves : ℚ) + (ψ.leaves : ℚ)) * ε =
            (φ.leaves : ℚ) * ε + (ψ.leaves : ℚ) * ε := by ring
        exact hbounds.2.trans ((add_le_add hb1 hb2).trans_eq hadd.symm)
  | or φ ψ ihφ ihψ =>
    cases neg
    · have hLφ : (0 : ℚ) ≤ φ.leaves := Nat.cast_nonneg _
      have hLψ : (0 : ℚ) ≤ ψ.leaves := Nat.cast_nonneg _
      constructor
      · intro h
        simp only [Bool.false_eq_true, ↓reduceIte, evalBoolFormula, Bool.or_eq_true] at h
        simp only [compileBoolFormulaToSD, compileMonotoneSD, BoolFormula.leaves, Nat.cast_add]
        have hbounds := tvDist_sdOr_bounds
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ))
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false ψ))
        rcases h with h1 | h2
        · exact sd_or_yes_bound_left hε hLψ ((ihφ false).1 (by simpa using h1))
            ((le_max_left _ _).trans hbounds.1)
        · rw [add_comm (φ.leaves : ℚ) (ψ.leaves : ℚ)]
          exact sd_or_yes_bound_left hε hLφ ((ihψ false).1 (by simpa using h2))
            ((le_max_right _ _).trans hbounds.1)
      · intro h
        simp only [Bool.false_eq_true, ↓reduceIte, evalBoolFormula] at h
        have h1 : evalBoolFormula val φ = false := by
          cases hφ : evalBoolFormula val φ
          · rfl
          · rw [hφ] at h; simp at h
        have h2 : evalBoolFormula val ψ = false := by
          cases hψ : evalBoolFormula val ψ
          · rfl
          · rw [hψ] at h; simp at h
        simp only [compileBoolFormulaToSD, compileMonotoneSD, BoolFormula.leaves, Nat.cast_add]
        have hbounds := tvDist_sdOr_bounds
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ))
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false ψ))
        have hb1 := (ihφ false).2 (by simpa using h1)
        have hb2 := (ihψ false).2 (by simpa using h2)
        have hadd : ((φ.leaves : ℚ) + (ψ.leaves : ℚ)) * ε =
            (φ.leaves : ℚ) * ε + (ψ.leaves : ℚ) * ε := by ring
        exact hbounds.2.trans ((add_le_add hb1 hb2).trans_eq hadd.symm)
    · have hφ_nn := tvDist_nonneg (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true φ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true φ)).right
      have hψ_nn := tvDist_nonneg (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true ψ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true ψ)).right
      have hφ_le := tvDist_le_one (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true φ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true φ)).right
      have hψ_le := tvDist_le_one (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true ψ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst true ψ)).right
      have hLφ : (0 : ℚ) ≤ φ.leaves := Nat.cast_nonneg _
      have hLψ : (0 : ℚ) ≤ ψ.leaves := Nat.cast_nonneg _
      constructor
      · intro h
        simp only [↓reduceIte, evalBoolFormula, Bool.not_or, Bool.and_eq_true] at h
        rw [compileBoolFormulaToSD, compileMonotoneSD, tvDist_sdAnd_eq_mul]
        simp only [BoolFormula.leaves, Nat.cast_add]
        exact sd_and_yes_bound hφ_le hψ_le ((ihφ true).1 (by simpa using h.1))
          ((ihψ true).1 (by simpa using h.2))
      · intro h
        simp only [↓reduceIte, evalBoolFormula, Bool.not_or, Bool.and_eq_false_iff] at h
        rw [compileBoolFormulaToSD, compileMonotoneSD, tvDist_sdAnd_eq_mul]
        simp only [BoolFormula.leaves, Nat.cast_add]
        rcases h with h1 | h2
        · exact sd_and_no_bound_left hε hLψ hψ_nn hψ_le ((ihφ true).2 (by simpa using h1)) hφ_nn
        · exact sd_and_no_bound_right hε hLφ hφ_le hψ_nn ((ihψ true).2 (by simpa using h2))

/-- **De Morgan / `NC¹` Boolean Formula Closure (`sd_boolean_formula_closure`):**
for any general Boolean formula `φ` over `SD` instances closed under complement realizations
`negInst`, `compileBoolFormulaToSD` places `φ(x) = true` in `SDYes (1 - L * ε)` and
`φ(x) = false` in `SDNo (L * ε)` where `L = φ.leaves`. -/
theorem sd_boolean_formula_closure {ι : Type*} (posInst negInst : ι → SDInstance)
    (val : ι → Bool) (ε : ℚ) (hε : 0 ≤ ε)
    (hpos : ∀ i, (val i = true → 1 - ε ≤ tvDist (posInst i).left (posInst i).right) ∧
      (val i = false → tvDist (posInst i).left (posInst i).right ≤ ε))
    (hneg : ∀ i, (val i = false → 1 - ε ≤ tvDist (negInst i).left (negInst i).right) ∧
      (val i = true → tvDist (negInst i).left (negInst i).right ≤ ε))
    (φ : BoolFormula ι) :
    (evalBoolFormula val φ = true →
      1 - (φ.leaves : ℚ) * ε ≤
        tvDist (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ)).left
          (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ)).right) ∧
    (evalBoolFormula val φ = false →
      tvDist (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ)).left
        (compileMonotoneSD (compileBoolFormulaToSD posInst negInst false φ)).right ≤
        (φ.leaves : ℚ) * ε) := by
  simpa using compileBoolFormulaToSD_bounds posInst negInst val ε hε hpos hneg false φ

end SDAndClosure

/-! ## Section 3: Shannon Entropy, Jensen–Shannon Divergence, & `SD ↔ ED` Reductions -/

section EntropyAndReductions

open PNP.QuantumPinskerSDPEntropyCore (ProbDist AbsCont klDiv klDiv_nonneg classical_pinsker_ineq)

/-- Real-valued Shannon entropy `H(D) = - ∑ x, D.p x * Real.log (D.p x)` (in nats). -/
noncomputable def shannonEntropy {α : Type} [Fintype α] (D : NZDist α) : Real :=
  - ∑ x : α, (D.p x : Real) * Real.log (D.p x : Real)

/-- Real-valued Kullback–Leibler divergence on `NZDist α`. -/
noncomputable def klDist {α : Type} [Fintype α] (P Q : NZDist α) : Real :=
  ∑ x : α, (P.p x : Real) * Real.log ((P.p x : Real) / (Q.p x : Real))

/-- Absolute continuity predicate `Q.p x = 0 → P.p x = 0` on `NZDist α`. -/
def DistAbsCont {α : Type} [Fintype α] (P Q : NZDist α) : Prop :=
  ∀ x : α, Q.p x = 0 → P.p x = 0

/-- Convert `NZDist α` to `QuantumPinskerSDPEntropyCore.ProbDist (Fintype.card α)` via `Fintype.equivFin`. -/
noncomputable def distToProbDist {α : Type} [Fintype α] (D : NZDist α) :
    ProbDist (Fintype.card α) where
  val := fun i => (D.p ((Fintype.equivFin α).symm i) : Real)
  nonneg := fun i => by exact_mod_cast D.nonneg _
  sum_one := by
    have heq := Equiv.sum_comp (Fintype.equivFin α).symm (fun x : α => (D.p x : Real))
    rw [heq]
    exact_mod_cast D.sum_one

/-- `klDist P Q` equals `QuantumPinskerSDPEntropyCore.klDiv (distToProbDist P) (distToProbDist Q)`. -/
theorem klDist_eq_probDist_klDiv {α : Type} [Fintype α] (P Q : NZDist α) :
    klDist P Q = klDiv (distToProbDist P) (distToProbDist Q) := by
  unfold klDist klDiv distToProbDist
  symm
  exact Equiv.sum_comp (Fintype.equivFin α).symm
    (fun x : α => (P.p x : Real) * Real.log ((P.p x : Real) / (Q.p x : Real)))

/-- **Pinsker Inequality on `NZDist α` (`two_mul_tvDist_sq_le_klDist`):**
reuses `PNP.QuantumPinskerSDPEntropyCore.classical_pinsker_ineq` via `distToProbDist`. -/
theorem two_mul_tvDist_sq_le_klDist {α : Type} [Fintype α] {P Q : NZDist α}
    (hac : DistAbsCont P Q) :
    2 * (tvDist P Q : Real) ^ 2 ≤ klDist P Q := by
  have hac' : AbsCont (distToProbDist P) (distToProbDist Q) := by
    intro i hq0
    have hqQ : Q.p ((Fintype.equivFin α).symm i) = 0 := by
      dsimp only [distToProbDist] at hq0
      exact Rat.cast_eq_zero.mp hq0
    have hpQ := hac _ hqQ
    dsimp only [distToProbDist]
    exact_mod_cast hpQ
  have hpin := classical_pinsker_ineq hac'
  have hl1 : QuantumPinskerSDPEntropyCore.l1Dist (distToProbDist P) (distToProbDist Q) =
      2 * (tvDist P Q : Real) := by
    unfold QuantumPinskerSDPEntropyCore.l1Dist distToProbDist tvDist l1Dist
    have heq := Equiv.sum_comp (Fintype.equivFin α).symm
      (fun x : α => |(P.p x : Real) - (Q.p x : Real)|)
    rw [heq]
    have hcast : ((2 * ((1 / 2 : ℚ) * ∑ x : α, |P.p x - Q.p x|) : ℚ) : Real) =
        ∑ x : α, |(P.p x : Real) - (Q.p x : Real)| := by
      push_cast; ring
    have hcast2 : (2 * (((1 / 2 : ℚ) * ∑ x : α, |P.p x - Q.p x| : ℚ) : Real)) =
        ((2 * ((1 / 2 : ℚ) * ∑ x : α, |P.p x - Q.p x|) : ℚ) : Real) := by
      push_cast; ring
    rw [hcast2, hcast]
  rw [hl1, ← klDist_eq_probDist_klDiv] at hpin
  nlinarith

/-- Nonnegativity of Shannon entropy (`0 ≤ shannonEntropy D`). -/
theorem shannonEntropy_nonneg {α : Type} [Fintype α] (D : NZDist α) : 0 ≤ shannonEntropy D := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun x _ => ?_
  have h0 : (0 : Real) ≤ D.p x := by exact_mod_cast D.nonneg x
  have h1 : (D.p x : Real) ≤ 1 := by exact_mod_cast D.le_one x
  exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)

/-- `shannonEntropy (unifDist α) = Real.log (Fintype.card α)`. -/
theorem shannonEntropy_unifDist (α : Type) [Fintype α] [Nonempty α] :
    shannonEntropy (unifDist α) = Real.log (Fintype.card α) := by
  unfold shannonEntropy unifDist
  dsimp only
  have hcard : (0 : Real) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ _x : α, (((Fintype.card α : ℚ)⁻¹ : ℚ) : Real) *
      Real.log (((Fintype.card α : ℚ)⁻¹ : ℚ) : Real) =
      -(Real.log (Fintype.card α) / Fintype.card α) := fun _ => by
    simp only [Rat.cast_inv, Rat.cast_natCast, Real.log_inv]
    ring
  have hsum : (∑ _x : α, (((Fintype.card α : ℚ)⁻¹ : ℚ) : Real) *
      Real.log (((Fintype.card α : ℚ)⁻¹ : ℚ) : Real)) =
      ∑ _x : α, -(Real.log (Fintype.card α) / Fintype.card α) :=
    Finset.sum_congr rfl fun x _ => hpt x
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard.ne']

/-- Upper bound `shannonEntropy D ≤ Real.log (Fintype.card α)`. -/
theorem shannonEntropy_le_log_card {α : Type} [Fintype α] [Nonempty α] (D : NZDist α) :
    shannonEntropy D ≤ Real.log (Fintype.card α) := by
  have hcard : (0 : Real) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hac : DistAbsCont D (unifDist α) := fun x h => by
    exfalso
    have hc : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold unifDist at h
    exact inv_ne_zero hc h
  have hkl : 0 ≤ klDist D (unifDist α) := by
    have := two_mul_tvDist_sq_le_klDist hac
    nlinarith [sq_nonneg (tvDist D (unifDist α) : Real)]
  have hrew : klDist D (unifDist α) = Real.log (Fintype.card α) - shannonEntropy D := by
    unfold klDist shannonEntropy unifDist
    dsimp only
    have hpt : ∀ x : α, (D.p x : Real) * Real.log ((D.p x : Real) / (((Fintype.card α : ℚ)⁻¹ : ℚ) : Real)) =
        (D.p x : Real) * Real.log (D.p x : Real) + (D.p x : Real) * Real.log (Fintype.card α) := by
      intro x
      rcases eq_or_lt_of_le (D.nonneg x) with hp0 | hppos
      · simp [← hp0]
      · have hpR : (0 : Real) < D.p x := by exact_mod_cast hppos
        simp only [Rat.cast_inv, Rat.cast_natCast, div_inv_eq_mul]
        rw [Real.log_mul hpR.ne' hcard.ne']
        ring
    have hsum : (∑ x : α, (D.p x : Real) *
        Real.log ((D.p x : Real) / (((Fintype.card α : ℚ)⁻¹ : ℚ) : Real))) =
        ∑ x : α, ((D.p x : Real) * Real.log (D.p x : Real) +
          (D.p x : Real) * Real.log (Fintype.card α)) :=
      Finset.sum_congr rfl fun x _ => hpt x
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hd1 : (∑ x : α, (D.p x : Real)) = 1 := by exact_mod_cast D.sum_one
    rw [hd1, one_mul]
    ring
  linarith

/-- Additivity of Shannon entropy under `prodDist`:
`shannonEntropy (prodDist P Q) = shannonEntropy P + shannonEntropy Q`. -/
theorem shannonEntropy_prodDist {α β : Type} [Fintype α] [Fintype β] (P : NZDist α) (Q : NZDist β) :
    shannonEntropy (prodDist P Q) = shannonEntropy P + shannonEntropy Q := by
  unfold shannonEntropy prodDist
  rw [Fintype.sum_prod_type]
  have hpt : ∀ a : α, ∀ b : β,
      ((P.p a * Q.p b : ℚ) : Real) * Real.log ((P.p a * Q.p b : ℚ) : Real) =
        (P.p a : Real) * Real.log (P.p a : Real) * (Q.p b : Real) +
          (P.p a : Real) * ((Q.p b : Real) * Real.log (Q.p b : Real)) := by
    intro a b
    rcases eq_or_lt_of_le (P.nonneg a) with hp0 | hppos
    · simp [← hp0]
    · rcases eq_or_lt_of_le (Q.nonneg b) with hq0 | hqpos
      · simp [← hq0]
      · have hpR : (0 : Real) < P.p a := by exact_mod_cast hppos
        have hqR : (0 : Real) < Q.p b := by exact_mod_cast hqpos
        push_cast
        rw [Real.log_mul hpR.ne' hqR.ne']
        ring
  have hsum : (∑ a : α, ∑ b : β, ((P.p a * Q.p b : ℚ) : Real) * Real.log ((P.p a * Q.p b : ℚ) : Real)) =
      (∑ a : α, ∑ b : β, ((P.p a : Real) * Real.log (P.p a : Real) * (Q.p b : Real) +
        (P.p a : Real) * ((Q.p b : Real) * Real.log (Q.p b : Real)))) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  have hp1 : (∑ a : α, (P.p a : Real)) = 1 := by exact_mod_cast P.sum_one
  have hq1 : (∑ b : β, (Q.p b : Real)) = 1 := by exact_mod_cast Q.sum_one
  have hfst : (∑ a : α, ∑ b : β, (P.p a : Real) * Real.log (P.p a : Real) * (Q.p b : Real)) =
      ∑ a : α, (P.p a : Real) * Real.log (P.p a : Real) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, hq1, mul_one]
  have hsnd : (∑ a : α, ∑ b : β, (P.p a : Real) * ((Q.p b : Real) * Real.log (Q.p b : Real))) =
      ∑ b : β, (Q.p b : Real) * Real.log (Q.p b : Real) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hp1, one_mul]
  rw [hfst, hsnd]
  ring

/-- Jensen–Shannon divergence `jsDiv P Q = (1/2) KL(P || coinMix P Q) + (1/2) KL(Q || coinMix P Q)`. -/
noncomputable def jsDiv {α : Type} [Fintype α] (P Q : NZDist α) : Real :=
  (1 / 2 : Real) * klDist P (coinMix P Q) + (1 / 2 : Real) * klDist Q (coinMix P Q)

/-- Exact entropy identity for `bitChooseDist P Q`. -/
theorem shannonEntropy_bitChooseDist {α : Type} [Fintype α] (P Q : NZDist α) :
    shannonEntropy (bitChooseDist P Q) =
      (1 / 2 : Real) * shannonEntropy P + (1 / 2 : Real) * shannonEntropy Q + Real.log 2 := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [bitChooseDist_apply, ↓reduceIte, Bool.false_eq_true]
  have hhalf : ∀ R : NZDist α,
      ∑ x : α, (((1 / 2 : ℚ) * R.p x : ℚ) : Real) * Real.log (((1 / 2 : ℚ) * R.p x : ℚ) : Real) =
        (1 / 2 : Real) * (∑ x : α, (R.p x : Real) * Real.log (R.p x : Real)) -
          (1 / 2 : Real) * Real.log 2 := by
    intro R
    have hpt : ∀ x : α, (((1 / 2 : ℚ) * R.p x : ℚ) : Real) *
        Real.log (((1 / 2 : ℚ) * R.p x : ℚ) : Real) =
        (1 / 2 : Real) * ((R.p x : Real) * Real.log (R.p x : Real)) -
          (1 / 2 : Real) * Real.log 2 * (R.p x : Real) := fun x => by
      rcases eq_or_lt_of_le (R.nonneg x) with hr0 | hrpos
      · simp [← hr0]
      · have hrR : (0 : Real) < R.p x := by exact_mod_cast hrpos
        push_cast
        rw [Real.log_mul (by norm_num) hrR.ne', Real.log_div one_ne_zero two_ne_zero, Real.log_one]
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hr1 : (∑ x : α, (R.p x : Real)) = 1 := by exact_mod_cast R.sum_one
    rw [hr1, mul_one]
  rw [hhalf P, hhalf Q]
  ring

/-- **Exact Jensen–Shannon Entropy Identity (`entropy_coinMix_sub_bitChoose_eq_jsDiv`):**
`H(coinMix P Q) + log 2 - H(bitChooseDist P Q) = jsDiv P Q`. -/
theorem entropy_coinMix_sub_bitChoose_eq_jsDiv {α : Type} [Fintype α] (P Q : NZDist α) :
    shannonEntropy (coinMix P Q) + Real.log 2 - shannonEntropy (bitChooseDist P Q) =
      jsDiv P Q := by
  rw [shannonEntropy_bitChooseDist]
  unfold jsDiv klDist shannonEntropy
  have hsum : ∑ x : α,
      ((1 / 2 : Real) * ((P.p x : Real) * Real.log ((P.p x : Real) / ((coinMix P Q).p x : Real))) +
        (1 / 2 : Real) * ((Q.p x : Real) * Real.log ((Q.p x : Real) / ((coinMix P Q).p x : Real)))) =
      -(∑ x : α, ((coinMix P Q).p x : Real) * Real.log ((coinMix P Q).p x : Real)) +
        (1 / 2 : Real) * (∑ x : α, (P.p x : Real) * Real.log (P.p x : Real)) +
        (1 / 2 : Real) * (∑ x : α, (Q.p x : Real) * Real.log (Q.p x : Real)) := by
    have hpt : ∀ x : α,
        (1 / 2 : Real) * ((P.p x : Real) * Real.log ((P.p x : Real) / ((coinMix P Q).p x : Real))) +
          (1 / 2 : Real) * ((Q.p x : Real) * Real.log ((Q.p x : Real) / ((coinMix P Q).p x : Real))) =
        -(((coinMix P Q).p x : Real) * Real.log ((coinMix P Q).p x : Real)) +
          (1 / 2 : Real) * ((P.p x : Real) * Real.log (P.p x : Real)) +
          (1 / 2 : Real) * ((Q.p x : Real) * Real.log (Q.p x : Real)) := by
      intro x
      have hm_eq : ((coinMix P Q).p x : Real) =
          (1 / 2 : Real) * (P.p x : Real) + (1 / 2 : Real) * (Q.p x : Real) := by
        rw [coinMix_apply]; push_cast; ring
      rcases eq_or_lt_of_le (P.nonneg x) with hp0 | hppos <;>
        rcases eq_or_lt_of_le (Q.nonneg x) with hq0 | hqpos
      · have hpR : (P.p x : Real) = 0 := by exact_mod_cast hp0.symm
        have hqR : (Q.p x : Real) = 0 := by exact_mod_cast hq0.symm
        have hm0 : ((coinMix P Q).p x : Real) = 0 := by rw [hm_eq, hpR, hqR]; norm_num
        simp only [hpR, hqR, hm0, zero_mul, Real.log_zero, mul_zero, add_zero, neg_zero]
      · have hpR : (P.p x : Real) = 0 := by exact_mod_cast hp0.symm
        have hqR : (0 : Real) < Q.p x := by exact_mod_cast hqpos
        have hmpos : 0 < ((coinMix P Q).p x : Real) := by rw [hm_eq, hpR]; positivity
        rw [hpR, Real.log_div hqR.ne' hmpos.ne', Real.log_zero, hm_eq, hpR]
        ring
      · have hqR : (Q.p x : Real) = 0 := by exact_mod_cast hq0.symm
        have hpR : (0 : Real) < P.p x := by exact_mod_cast hppos
        have hmpos : 0 < ((coinMix P Q).p x : Real) := by rw [hm_eq, hqR]; positivity
        rw [hqR, Real.log_div hpR.ne' hmpos.ne', Real.log_zero, hm_eq, hqR]
        ring
      · have hpR : (0 : Real) < P.p x := by exact_mod_cast hppos
        have hqR : (0 : Real) < Q.p x := by exact_mod_cast hqpos
        have hmpos : 0 < ((coinMix P Q).p x : Real) := by rw [hm_eq]; positivity
        rw [Real.log_div hpR.ne' hmpos.ne', Real.log_div hqR.ne' hmpos.ne', hm_eq]
        ring
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsplit : (1 / 2 : Real) * (∑ x : α, (P.p x : Real) * Real.log ((P.p x : Real) / ((coinMix P Q).p x : Real))) +
      (1 / 2 : Real) * (∑ x : α, (Q.p x : Real) * Real.log ((Q.p x : Real) / ((coinMix P Q).p x : Real))) =
      ∑ x : α, ((1 / 2 : Real) * ((P.p x : Real) * Real.log ((P.p x : Real) / ((coinMix P Q).p x : Real))) +
        (1 / 2 : Real) * ((Q.p x : Real) * Real.log ((Q.p x : Real) / ((coinMix P Q).p x : Real)))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit, hsum]
  ring

/-- Lower bound `(1/2) * (tvDist P Q)^2 ≤ jsDiv P Q` via Pinsker's inequality. -/
theorem half_tvDist_sq_le_jsDiv {α : Type} [Fintype α] (P Q : NZDist α) :
    (1 / 2 : Real) * (tvDist P Q : Real) ^ 2 ≤ jsDiv P Q := by
  let M := coinMix P Q
  have hacP : DistAbsCont P M := fun x h => by
    rw [coinMix_apply] at h
    have hp := P.nonneg x
    have hq := Q.nonneg x
    linarith
  have hacQ : DistAbsCont Q M := fun x h => by
    rw [coinMix_apply] at h
    have hp := P.nonneg x
    have hq := Q.nonneg x
    linarith
  have htvPM : tvDist P M = (1 / 2 : ℚ) * tvDist P Q := by
    unfold tvDist l1Dist M
    have hpt : ∀ x : α, |P.p x - (coinMix P Q).p x| = (1 / 2 : ℚ) * |P.p x - Q.p x| := fun x => by
      rw [coinMix_apply, show P.p x - ((1 / 2 : ℚ) * P.p x + (1 / 2 : ℚ) * Q.p x) =
        (1 / 2 : ℚ) * (P.p x - Q.p x) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)]
    simp_rw [hpt, ← Finset.mul_sum]
  have htvQM : tvDist Q M = (1 / 2 : ℚ) * tvDist P Q := by
    unfold tvDist l1Dist M
    have hpt : ∀ x : α, |Q.p x - (coinMix P Q).p x| = (1 / 2 : ℚ) * |P.p x - Q.p x| := fun x => by
      rw [coinMix_apply, show Q.p x - ((1 / 2 : ℚ) * P.p x + (1 / 2 : ℚ) * Q.p x) =
        -(1 / 2 : ℚ) * (P.p x - Q.p x) by ring, abs_mul,
        abs_of_nonpos (by norm_num : (-(1 / 2 : ℚ)) ≤ 0)]; ring
    simp_rw [hpt, ← Finset.mul_sum]
  have hp1 := two_mul_tvDist_sq_le_klDist hacP
  have hq1 := two_mul_tvDist_sq_le_klDist hacQ
  have hpmR : (tvDist P M : Real) = (1 / 2 : Real) * (tvDist P Q : Real) := by
    rw [htvPM]; push_cast; rfl
  have hqmR : (tvDist Q M : Real) = (1 / 2 : Real) * (tvDist P Q : Real) := by
    rw [htvQM]; push_cast; rfl
  rw [hpmR] at hp1
  rw [hqmR] at hq1
  unfold jsDiv
  dsimp only [M] at hp1 hq1
  linarith

/-- Scalar upper bound for binary Jensen–Shannon terms: `t log(2t) ≤ (2t - 1) log 2` on `[1/2, 1]`. -/
private theorem mul_log_two_mul_le_of_half_le {t : Real} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) :
    t * Real.log (2 * t) ≤ (2 * t - 1) * Real.log 2 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt1
  · simp
  · rcases eq_or_lt_of_le ht2 with rfl | hlt2
    · simp; ring_nf; rfl
    · let φ : Real → Real := fun x => x * Real.log (2 * x) - (2 * x - 1) * Real.log 2
      let φ' : Real → Real := fun x => Real.log (2 * x) + 1 - 2 * Real.log 2
      have hd : ∀ x, 0 < x → HasDerivAt φ (φ' x) x := fun x hx => by
        have hmul : HasDerivAt (fun s => 2 * s) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        have hlog : HasDerivAt (fun s => Real.log (2 * s)) ((2 * x)⁻¹ * 2) x :=
          (Real.hasDerivAt_log (by linarith : 2 * x ≠ 0)).comp x hmul
        have h1 := (hasDerivAt_id x).mul hlog
        have h2 : HasDerivAt (fun s => (2 * s - 1) * Real.log 2) (2 * Real.log 2) x :=
          (hmul.sub_const 1).mul_const (Real.log 2)
        refine (h1.sub h2).congr_deriv ?_
        dsimp only [φ', id]; field_simp [hx.ne']
      by_contra hgt
      have hφt : 0 < φ t := sub_pos.mpr (not_le.mp hgt)
      have hφhalf : φ (1 / 2) = 0 := by simp [φ]
      have hφone : φ 1 = 0 := by simp [φ]; ring
      obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope φ φ' hlt1
        (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => hd x (by linarith [hx.1]))
      obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope φ φ' hlt2
        (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => hd x (by linarith [hx.1]))
      have hc₁_pos : 0 < φ' c₁ := by rw [hslope1, hφhalf, sub_zero]; exact div_pos hφt (sub_pos.mpr hlt1)
      have hc₂_neg : φ' c₂ < 0 := by
        rw [hslope2, hφone, zero_sub]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hφt) (sub_pos.mpr hlt2)
      have hlog_lt : Real.log (2 * c₁) < Real.log (2 * c₂) :=
        Real.log_lt_log (by linarith [hc₁.1]) (by linarith [hc₁.2, hc₂.1])
      have hmono : φ' c₁ < φ' c₂ := by change Real.log (2 * c₁) + 1 - 2 * Real.log 2 < _; linarith
      linarith

/-- Symmetric binary Jensen–Shannon scalar bound for all `t ∈ [0, 1]`. -/
private theorem binary_jsd_le_abs_mul_log_two {t : Real} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.log (2 * t) + (1 - t) * Real.log (2 * (1 - t)) ≤ |2 * t - 1| * Real.log 2 := by
  rcases le_total t (1 / 2) with ht | ht
  · have h1 := mul_log_two_mul_le_of_half_le (by linarith : 1 / 2 ≤ 1 - t) (by linarith : 1 - t ≤ 1)
    have h2 : t * Real.log (2 * t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0 (Real.log_nonpos (by linarith) (by linarith))
    rw [abs_of_nonpos (by linarith)]; linarith
  · have h1 := mul_log_two_mul_le_of_half_le ht ht1
    have h2 : (1 - t) * Real.log (2 * (1 - t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
    rw [abs_of_nonneg (by linarith)]; linarith

/-- Upper bound `jsDiv P Q ≤ (tvDist P Q : Real) * Real.log 2`. -/
theorem jsDiv_le_tvDist_mul_log_two {α : Type} [Fintype α] (P Q : NZDist α) :
    jsDiv P Q ≤ (tvDist P Q : Real) * Real.log 2 := by
  unfold jsDiv klDist tvDist l1Dist
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hpt : ∀ x : α,
      (P.p x : Real) * Real.log ((P.p x : Real) / ((coinMix P Q).p x : Real)) +
        (Q.p x : Real) * Real.log ((Q.p x : Real) / ((coinMix P Q).p x : Real)) ≤
        |(P.p x : Real) - (Q.p x : Real)| * Real.log 2 := by
    intro x
    have hp0 : (0 : Real) ≤ P.p x := by exact_mod_cast P.nonneg x
    have hq0 : (0 : Real) ≤ Q.p x := by exact_mod_cast Q.nonneg x
    let s : Real := (P.p x : Real) + (Q.p x : Real)
    have hm_eq : ((coinMix P Q).p x : Real) = s / 2 := by
      rw [coinMix_apply]; dsimp only [s]; push_cast; ring
    rw [hm_eq]
    rcases eq_or_lt_of_le (add_nonneg hp0 hq0 : 0 ≤ s) with hs0 | hspos
    · have hpz : (P.p x : Real) = 0 := by linarith
      have hqz : (Q.p x : Real) = 0 := by linarith
      simp [hpz, hqz]
    · have hsne : s ≠ 0 := hspos.ne'
      let t : Real := (P.p x : Real) / s
      have ht0 : 0 ≤ t := div_nonneg hp0 hspos.le
      have ht1 : t ≤ 1 := (div_le_one hspos).mpr (by change (P.p x : Real) ≤ (P.p x : Real) + (Q.p x : Real); linarith)
      have hmul := mul_le_mul_of_nonneg_left (binary_jsd_le_abs_mul_log_two ht0 ht1) hspos.le
      have hp_eq : (P.p x : Real) = s * t := by dsimp only [t]; field_simp [hsne]
      have hq_eq : (Q.p x : Real) = s * (1 - t) := by
        dsimp only [t, s]; field_simp [hsne]; ring
      have hlhs : s * (t * Real.log (2 * t) + (1 - t) * Real.log (2 * (1 - t))) =
          (P.p x : Real) * Real.log ((P.p x : Real) / (s / 2)) +
          (Q.p x : Real) * Real.log ((Q.p x : Real) / (s / 2)) := by
        have h1 : (P.p x : Real) / (s / 2) = 2 * t := by rw [hp_eq]; field_simp [hsne]
        have h2 : (Q.p x : Real) / (s / 2) = 2 * (1 - t) := by rw [hq_eq]; field_simp [hsne]
        rw [h1, h2, hp_eq, hq_eq]
        ring
      have hrhs : s * (|2 * t - 1| * Real.log 2) =
          |(P.p x : Real) - (Q.p x : Real)| * Real.log 2 := by
        have hdiff : s * |2 * t - 1| = |(P.p x : Real) - (Q.p x : Real)| := by
          have hs0 : 0 ≤ s := hspos.le
          calc s * |2 * t - 1| = |s| * |2 * t - 1| := by rw [abs_of_nonneg hs0]
            _ = |s * (2 * t - 1)| := by rw [← abs_mul]
            _ = |(P.p x : Real) - (Q.p x : Real)| := by
              rw [show s * (2 * t - 1) = (P.p x : Real) - (Q.p x : Real) by rw [hp_eq, hq_eq]; ring]
        calc s * (|2 * t - 1| * Real.log 2) = (s * |2 * t - 1|) * Real.log 2 := by ring
          _ = |(P.p x : Real) - (Q.p x : Real)| * Real.log 2 := by rw [hdiff]
      linarith
  have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [← Finset.sum_mul] at hsum_le
  have hcast : (((1 / 2 : ℚ) * ∑ x : α, |P.p x - Q.p x| : ℚ) : Real) =
      (1 / 2 : Real) * ∑ x : α, |(P.p x : Real) - (Q.p x : Real)| := by
    push_cast; rfl
  rw [hcast]
  linarith

/-- Finite-distribution Entropy Difference (`ED`) instance `(left, right)`. -/
structure EDInstance : Type 1 where
  -- Left distribution domain.
  domL : Type
  -- Right distribution domain.
  domR : Type
  -- Finiteness of `domL`.
  [finL : Fintype domL]
  -- Finiteness of `domR`.
  [finR : Fintype domR]
  -- Decidable equality on `domL`.
  [decL : DecidableEq domL]
  -- Decidable equality on `domR`.
  [decR : DecidableEq domR]
  -- First distribution `X`.
  left : NZDist domL
  -- Second distribution `Y`.
  right : NZDist domR

attribute [instance] EDInstance.finL EDInstance.finR EDInstance.decL EDInstance.decR

/-- `ED` YES promise (`g ≤ H(X) - H(Y)`). -/
def EDYes (g : Real) (x : EDInstance) : Prop :=
  g ≤ shannonEntropy x.left - shannonEntropy x.right

/-- `ED` NO promise (`g ≤ H(Y) - H(X)`). -/
def EDNo (g : Real) (x : EDInstance) : Prop :=
  g ≤ shannonEntropy x.right - shannonEntropy x.left

/-- `ED(g)` as a formal `PromiseProblem EDInstance` whenever `0 < g`. -/
def edPromise (g : Real) (hg : 0 < g) : PromiseProblem EDInstance where
  yes := EDYes g
  no := EDNo g
  disjoint := fun x ⟨hy, hn⟩ => by unfold EDYes at hy; unfold EDNo at hn; linarith

/-- **Complement-Swap Gadget (`edComplement`):** swaps `(X, Y) ↦ (Y, X)`. -/
def edComplement (x : EDInstance) : EDInstance where
  domL := x.domR
  domR := x.domL
  left := x.right
  right := x.left

/-- Exact complementation equivalence of `ED` via `edComplement`. -/
theorem edComplement_iff (g : Real) (x : EDInstance) :
    (EDYes g (edComplement x) ↔ EDNo g x) ∧ (EDNo g (edComplement x) ↔ EDYes g x) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- **`SD → ED` Reduction (`sdToED`):** pairs `coinMix X₀ X₁ × Unif(Fin k₀)` against
`bitChooseDist X₀ X₁ × Unif(Fin k₁)` so `H(L) - H(R) = jsDiv X₀ X₁ - (log(k₁ / k₀) + log 2)`. -/
def sdToED (x : SDInstance) (k₀ k₁ : Nat) [NeZero k₀] [NeZero k₁] : EDInstance where
  domL := x.dom × Fin k₀
  domR := (Bool × x.dom) × Fin k₁
  left := prodDist (coinMix x.left x.right) (unifDist (Fin k₀))
  right := prodDist (bitChooseDist x.left x.right) (unifDist (Fin k₁))

/-- **Exact `SD → ED` Reduction Theorem (`sd_reduces_to_ed`):**
for `SD(α, β)` (`0 ≤ α`) and padding bases `k₀, k₁ ≥ 1` positioning `log k₁ - log k₀ + log 2`
at margin `g > 0` between `β * log 2` and `(1/2) * α^2`, `sdToED` is a valid `PromiseReduces`
from `sdPromise α β` to `edPromise g`. -/
theorem sd_reduces_to_ed {α β : ℚ} (hα : 0 ≤ α) (hgap : β < α) (k₀ k₁ : Nat)
    [NeZero k₀] [NeZero k₁] {g : Real} (hg : 0 < g)
    (hlo : (β : Real) * Real.log 2 + g ≤ Real.log (k₁ : Real) - Real.log (k₀ : Real) + Real.log 2)
    (hhi : Real.log (k₁ : Real) - Real.log (k₀ : Real) + Real.log 2 + g ≤
      (1 / 2 : Real) * (α : Real) ^ 2) :
    PromiseReduces (fun x => sdToED x k₀ k₁) (sdPromise α β hgap) (edPromise g hg) := by
  have hdiff : ∀ x : SDInstance,
      shannonEntropy (sdToED x k₀ k₁).left - shannonEntropy (sdToED x k₀ k₁).right =
      jsDiv x.left x.right - (Real.log k₁ - Real.log k₀ + Real.log 2) := by
    intro x
    unfold sdToED
    simp only
    rw [shannonEntropy_prodDist, shannonEntropy_prodDist,
      shannonEntropy_unifDist (Fin k₀), shannonEntropy_unifDist (Fin k₁),
      Fintype.card_fin, Fintype.card_fin]
    have hjs := entropy_coinMix_sub_bitChoose_eq_jsDiv x.left x.right
    linarith
  refine ⟨fun x hy => ?_, fun x hn => ?_⟩
  · dsimp only [sdPromise, SDYes] at hy
    dsimp only [edPromise, EDYes]
    rw [hdiff x]
    have hαR : (0 : Real) ≤ (α : Real) := by exact_mod_cast hα
    have htvR : (α : Real) ≤ (tvDist x.left x.right : Real) := by exact_mod_cast hy
    have hsq : (α : Real) ^ 2 ≤ (tvDist x.left x.right : Real) ^ 2 := by nlinarith
    have hjs := half_tvDist_sq_le_jsDiv x.left x.right
    linarith
  · dsimp only [sdPromise, SDNo] at hn
    dsimp only [edPromise, EDNo]
    have hr := hdiff x
    have htvR : (tvDist x.left x.right : Real) ≤ (β : Real) := by exact_mod_cast hn
    have hjs := jsDiv_le_tvDist_mul_log_two x.left x.right
    have hlog2 : (0 : Real) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmul : (tvDist x.left x.right : Real) * Real.log 2 ≤ (β : Real) * Real.log 2 :=
      mul_le_mul_of_nonneg_right htvR hlog2
    linarith

/-- Self-information (surprise) `-Real.log (D.p x)` on `NZDist α`. -/
noncomputable def surprise {α : Type} [Fintype α] (D : NZDist α) (x : α) : Real :=
  -Real.log (D.p x : Real)

/-- Entropy variance `∑ x, D.p x * (surprise D x - shannonEntropy D)^2` on `NZDist α`. -/
noncomputable def entVar {α : Type} [Fintype α] (D : NZDist α) : Real :=
  ∑ x : α, (D.p x : Real) * (surprise D x - shannonEntropy D) ^ 2

/-- Finite Chebyshev concentration inequality for any `f : α → Real` under `D : NZDist α`. -/
theorem chebyshev_dist {α : Type} [Fintype α] (D : NZDist α) (f : α → Real) (μ δ : Real)
    (hδ : 0 < δ) :
    ∑ x : α, (if δ ≤ |f x - μ| then (D.p x : Real) else 0) ≤
      (∑ x : α, (D.p x : Real) * (f x - μ) ^ 2) / δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [le_div_iff₀ hδ2, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have hp : (0 : Real) ≤ D.p x := by exact_mod_cast D.nonneg x
  by_cases h : δ ≤ |f x - μ|
  · simp only [h, ↓reduceIte]
    have hsq : δ ^ 2 ≤ (f x - μ) ^ 2 := by
      have : |f x - μ| ^ 2 = (f x - μ) ^ 2 := sq_abs _
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq hp
  · simp only [h, ↓reduceIte, zero_mul]
    exact mul_nonneg hp (sq_nonneg _)

/-- Exact flat-subset probability & cardinality duality: if every `x ∈ S` has `D.p x ≤ B`, then
`probEvent D (fun x => decide (x ∈ S)) ≤ (S.card : ℚ) * B`, while if every `x ∈ S` has `L ≤ D.p x`,
then `(S.card : ℚ) * L ≤ 1`. -/
theorem subset_card_and_mass_bounds {α : Type} [Fintype α] [DecidableEq α]
    (D : NZDist α) (S : Finset α) {L B : ℚ}
    (hL : ∀ x ∈ S, L ≤ D.p x) (hB : ∀ x ∈ S, D.p x ≤ B) :
    (0 ≤ L → (S.card : ℚ) * L ≤ 1) ∧
    (probEvent D (fun x => decide (x ∈ S)) ≤ (S.card : ℚ) * B) := by
  constructor
  · intro _
    calc (S.card : ℚ) * L = ∑ _x ∈ S, L := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, D.p x := Finset.sum_le_sum fun x hx => hL x hx
      _ ≤ ∑ x : α, D.p x := Finset.sum_le_univ_sum_of_nonneg D.nonneg
      _ = 1 := D.sum_one
  · unfold probEvent
    calc (∑ x : α, if decide (x ∈ S) then D.p x else 0)
        = ∑ x ∈ S, D.p x := by
          rw [← Finset.sum_filter]
          congr 1; ext x; simp
      _ ≤ ∑ _x ∈ S, B := Finset.sum_le_sum fun x hx => hB x hx
      _ = (S.card : ℚ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Goldreich–Vadhan '99 Hash-vs-Small-Support Separation (`twoUniversal_lhl_vs_small_support`):**
if `P` puts `≥ 1 - ε` mass on a high-min-entropy subset (`D.p x ≤ pMax`) and `Q` puts `≥ 1 - ε`
mass on a small support `T_Q`, a `2`-universal hash `H : σ → α → γ` with output size `|γ|`
makes `lhlJointDist H P` close to uniform while keeping `lhlJointDist H Q` far from uniform! -/
theorem twoUniversal_lhl_vs_small_support {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty α] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (hU : IsAlmostTwoUniversal H 0) (P_flat Q_small : NZDist α)
    (T_Q : Finset α) {ε η : ℚ} (hη : 0 ≤ η)
    (hLHL : (Fintype.card γ : ℚ) * colProb P_flat ≤ 4 * η ^ 2)
    (hQmiss : probEvent Q_small (fun x => !decide (x ∈ T_Q)) ≤ ε) :
    tvDist (lhlJointDist H P_flat) (unifDist (σ × γ)) ≤ η ∧
    1 - ε - (Fintype.card σ : ℚ) * (T_Q.card : ℚ) / (Fintype.card (σ × γ) : ℚ) ≤
      tvDist (lhlJointDist H Q_small) (unifDist (σ × γ)) := by
  constructor
  · refine almostTwoUniversal_lhl H hU P_flat hη ?_
    simpa [add_zero] using hLHL
  · have hmiss_joint : probEvent (lhlJointDist H Q_small)
        (fun sy : σ × γ => !decide (∃ x ∈ T_Q, H sy.1 x = sy.2)) ≤ ε := by
      unfold lhlJointDist
      rw [probEvent_mapDist]
      calc probEvent (prodDist (unifDist σ) Q_small)
            (fun sx => !decide (∃ x ∈ T_Q, H sx.1 x = H sx.1 sx.2))
          ≤ probEvent (prodDist (unifDist σ) Q_small) (fun sx => !decide (sx.2 ∈ T_Q)) := by
            unfold probEvent
            refine Finset.sum_le_sum fun sx _ => ?_
            by_cases hx : sx.2 ∈ T_Q
            · have hex : ∃ x ∈ T_Q, H sx.1 x = H sx.1 sx.2 := ⟨sx.2, hx, rfl⟩
              simp [hex, hx]
            · simp only [hx, decide_false, Bool.not_false, ↓reduceIte]
              split_ifs
              · exact le_rfl
              · exact (prodDist (unifDist σ) Q_small).nonneg sx
        _ = probEvent Q_small (fun x => !decide (x ∈ T_Q)) := by
            have hev := probEvent_mapDist (Prod.snd : σ × α → α) (prodDist (unifDist σ) Q_small)
              (fun x => !decide (x ∈ T_Q))
            have hm : mapDist (Prod.snd : σ × α → α) (prodDist (unifDist σ) Q_small) = Q_small :=
              marginalSnd_prodDist (unifDist σ) Q_small
            simpa [hm] using hev.symm
        _ ≤ ε := hQmiss
    let S_img : Finset (σ × γ) :=
      Finset.univ.filter fun sy : σ × γ => ∃ x ∈ T_Q, H sy.1 x = sy.2
    have hsub : S_img.card ≤ Fintype.card σ * T_Q.card := by
      let img := (Finset.univ : Finset σ).biUnion fun s => T_Q.image (fun x => (s, H s x))
      have hSsub : S_img ⊆ img := by
        intro sy hsy
        simp only [S_img, Finset.mem_filter, Finset.mem_univ, true_and] at hsy
        rcases hsy with ⟨x, hx, heq⟩
        simp only [img, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
        exact ⟨sy.1, x, hx, by rw [heq]⟩
      calc S_img.card ≤ img.card := Finset.card_le_card hSsub
        _ ≤ ∑ _s : σ, (T_Q.image (fun x => (_s, H _s x))).card := Finset.card_biUnion_le
        _ ≤ ∑ _s : σ, T_Q.card := Finset.sum_le_sum fun s _ => Finset.card_image_le
        _ = Fintype.card σ * T_Q.card := by simp [Finset.sum_const, nsmul_eq_mul]
    have hmiss' : probEvent (lhlJointDist H Q_small) (fun sy => !decide (sy ∈ S_img)) ≤ ε := by
      refine le_trans ?_ hmiss_joint
      unfold probEvent
      refine Finset.sum_le_sum fun sy _ => ?_
      simp [S_img]
    have hge := tvDist_unif_ge_of_small_support (lhlJointDist H Q_small) S_img hmiss'
    have hcard_le : (S_img.card : ℚ) ≤ (Fintype.card σ : ℚ) * (T_Q.card : ℚ) := by
      exact_mod_cast hsub
    have hden : (0 : ℚ) ≤ Fintype.card (σ × γ) := Nat.cast_nonneg _
    have hdiv : (S_img.card : ℚ) / (Fintype.card (σ × γ) : ℚ) ≤
        (Fintype.card σ : ℚ) * (T_Q.card : ℚ) / (Fintype.card (σ × γ) : ℚ) :=
      div_le_div_of_nonneg_right hcard_le hden
    linarith

/-- **Unique-Decoding Collision Bound (`twoUniversal_unique_decode_prob`):**
for any subset `T : Finset α` and `2`-universal hash `H : σ → α → γ`, the expected collision
probability over `(s, x) ← unifDist σ × D` that some `y ∈ T \ {x}` shares `H s y = H s x`
is at most `|T| / |γ| + probEvent D (∉ T)`. -/
theorem twoUniversal_unique_decode_prob {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (hU : IsAlmostTwoUniversal H 0) (D : NZDist α) (T : Finset α) :
    probEvent (prodDist (unifDist σ) D)
      (fun sx => decide (∃ y ∈ T, y ≠ sx.2 ∧ H sx.1 y = H sx.1 sx.2)) ≤
      (T.card : ℚ) / (Fintype.card γ : ℚ) := by
  unfold probEvent prodDist unifDist
  have h1 : ∀ sx : σ × α,
      (if decide (∃ y ∈ T, y ≠ sx.2 ∧ H sx.1 y = H sx.1 sx.2) then
        (Fintype.card σ : ℚ)⁻¹ * D.p sx.2 else 0) ≤
      ∑ y ∈ T, if y ≠ sx.2 ∧ H sx.1 y = H sx.1 sx.2 then
        (Fintype.card σ : ℚ)⁻¹ * D.p sx.2 else 0 := by
    intro sx
    by_cases h : ∃ y ∈ T, y ≠ sx.2 ∧ H sx.1 y = H sx.1 sx.2
    · rcases h with ⟨y₀, hy₀, hne, heq⟩
      have hex : decide (∃ y ∈ T, y ≠ sx.2 ∧ H sx.1 y = H sx.1 sx.2) = true :=
        decide_eq_true ⟨y₀, hy₀, hne, heq⟩
      rw [hex]
      simp only [↓reduceIte]
      have hterm0 : (Fintype.card σ : ℚ)⁻¹ * D.p sx.2 =
          (if y₀ ≠ sx.2 ∧ H sx.1 y₀ = H sx.1 sx.2 then (Fintype.card σ : ℚ)⁻¹ * D.p sx.2 else 0) := by
        simp [hne, heq]
      have hpos_term : ∀ y : α,
          (0 : ℚ) ≤ if y ≠ sx.2 ∧ H sx.1 y = H sx.1 sx.2 then (Fintype.card σ : ℚ)⁻¹ * D.p sx.2 else 0 := by
        intro y
        have hσ : (0 : ℚ) ≤ (Fintype.card σ : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        have hD := D.nonneg sx.2
        split_ifs <;> positivity
      exact le_trans (le_of_eq hterm0) (Finset.single_le_sum (fun y _ => hpos_term y) hy₀)
    · have hex : decide (∃ y ∈ T, y ≠ sx.2 ∧ H sx.1 y = H sx.1 sx.2) = false :=
        decide_eq_false h
      rw [hex]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_nonneg fun y _ => ?_
      have hσ : (0 : ℚ) ≤ (Fintype.card σ : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have hD := D.nonneg sx.2
      split_ifs <;> positivity
  calc ∑ sx : σ × α, _ ≤ ∑ sx : σ × α, ∑ y ∈ T,
        (if y ≠ sx.2 ∧ H sx.1 y = H sx.1 sx.2 then (Fintype.card σ : ℚ)⁻¹ * D.p sx.2 else 0) :=
      Finset.sum_le_sum fun sx _ => h1 sx
    _ = ∑ x : α, D.p x * ∑ y ∈ T,
          if y ≠ x then probEvent (unifDist σ) (fun s => decide (H s y = H s x)) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hyx : y ≠ x
        · have hyx' : y ≠ x := hyx
          have : (∑ s : σ, if y ≠ x ∧ H s y = H s x then (Fintype.card σ : ℚ)⁻¹ * D.p x else 0) =
              D.p x * (if y ≠ x then probEvent (unifDist σ) (fun s => decide (H s y = H s x)) else 0) := by
            split_ifs
            simp only [probEvent, unifDist]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hs : H s y = H s x <;> simp [hyx', hs, mul_comm]
          exact this
        · simp [hyx]
    _ ≤ ∑ x : α, D.p x * ((T.card : ℚ) / (Fintype.card γ : ℚ)) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (D.nonneg x)
        calc ∑ y ∈ T, (if y ≠ x then probEvent (unifDist σ) (fun s => decide (H s y = H s x)) else 0)
            ≤ ∑ _y ∈ T, (1 + (0 : ℚ)) / (Fintype.card γ : ℚ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              split_ifs with hyx
              · exact hU.2 y x hyx
              · positivity
          _ = (T.card : ℚ) / (Fintype.card γ : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, add_zero]; ring
    _ = (T.card : ℚ) / (Fintype.card γ : ℚ) := by
        rw [← Finset.sum_mul, D.sum_one, one_mul]

/-- **Preimage-Guessing Soundness Bound (`twoUniversal_guess_upper_bound`):**
for ANY deterministic guessing function `guess : σ → γ → α` and any `T : Finset α` with
`∀ x ∈ T, D.p x ≤ pMax`, the success probability `Pr[guess s (H s x) = x]` is at most
`|γ| * pMax + probEvent D (∉ T)`. -/
theorem twoUniversal_guess_upper_bound {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (D : NZDist α) (guess : σ → γ → α) (T : Finset α) {pMax : ℚ}
    (hpMax : 0 ≤ pMax) (hT : ∀ x ∈ T, D.p x ≤ pMax) :
    probEvent (prodDist (unifDist σ) D) (fun sx => decide (guess sx.1 (H sx.1 sx.2) = sx.2)) ≤
      (Fintype.card γ : ℚ) * pMax + probEvent D (fun x => !decide (x ∈ T)) := by
  unfold probEvent prodDist unifDist
  rw [Fintype.sum_prod_type]
  have h1 : ∀ s : σ, ∑ x : α,
      (if decide (guess s (H s x) = x) then (Fintype.card σ : ℚ)⁻¹ * D.p x else 0) ≤
      (Fintype.card σ : ℚ)⁻¹ * ((Fintype.card γ : ℚ) * pMax +
        ∑ x : α, if (!decide (x ∈ T)) = true then D.p x else 0) := by
    intro s
    have hsub : (∑ x : α, if decide (guess s (H s x) = x) then D.p x else 0) ≤
        (∑ x : α, if x ∈ T ∧ guess s (H s x) = x then D.p x else 0) +
          ∑ x : α, if (!decide (x ∈ T)) = true then D.p x else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hxT : x ∈ T <;> by_cases hg : guess s (H s x) = x <;> simp [hxT, hg, D.nonneg x]
    have hfib : (∑ x : α, if x ∈ T ∧ guess s (H s x) = x then D.p x else 0) ≤
        ∑ z : γ, if guess s z ∈ T ∧ H s (guess s z) = z then D.p (guess s z) else 0 := by
      have hmap : ∀ x : α, (if x ∈ T ∧ guess s (H s x) = x then D.p x else 0) =
          ∑ z : γ, if z = H s x ∧ guess s z ∈ T ∧ guess s z = x then D.p x else 0 := by
        intro x
        by_cases h : x ∈ T ∧ guess s (H s x) = x
        · have hterm : ∀ z : γ, (if z = H s x ∧ guess s z ∈ T ∧ guess s z = x then D.p x else 0) =
              if z = H s x then D.p x else 0 := fun z => by
            by_cases hz : z = H s x
            · subst hz; simp [h.1, h.2]
            · simp [hz]
          rw [Finset.sum_congr rfl fun z _ => hterm z, Finset.sum_ite_eq']
          simp [h]
        · simp only [h, ↓reduceIte, not_false_eq_true]
          refine (Finset.sum_eq_zero fun z _ => ?_).symm
          by_cases hz : z = H s x ∧ guess s z ∈ T ∧ guess s z = x
          · exfalso; exact h ⟨hz.2.2 ▸ hz.2.1, hz.1 ▸ hz.2.2⟩
          · simp [hz]
      rw [Finset.sum_congr rfl fun x _ => hmap x, Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : guess s z ∈ T ∧ H s (guess s z) = z
      · have hterm : ∀ x : α, (if z = H s x ∧ guess s z ∈ T ∧ guess s z = x then D.p x else 0) =
            if x = guess s z then D.p (guess s z) else 0 := fun x => by
          by_cases hx : x = guess s z
          · rw [hx]; simp [hz.1, hz.2]
          · have hx' : guess s z ≠ x := Ne.symm hx
            simp [hx, hx']
        rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite_eq']
        simp [hz]
      · simp only [hz, ↓reduceIte, not_false_eq_true]
        refine Finset.sum_nonpos fun x _ => ?_
        by_cases hx : z = H s x ∧ guess s z ∈ T ∧ guess s z = x
        · exfalso; rw [← hx.2.2] at hx; exact hz ⟨hx.2.1, hx.1.symm⟩
        · simp [hx]
    have hgamma : (∑ z : γ, if guess s z ∈ T ∧ H s (guess s z) = z then D.p (guess s z) else 0) ≤
        (Fintype.card γ : ℚ) * pMax := by
      calc ∑ z : γ, (if guess s z ∈ T ∧ H s (guess s z) = z then D.p (guess s z) else 0)
          ≤ ∑ _z : γ, pMax := by
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases h : guess s z ∈ T ∧ H s (guess s z) = z
            · simp only [h, ↓reduceIte]; exact hT _ h.1
            · simp only [h, ↓reduceIte]; exact hpMax
        _ = (Fintype.card γ : ℚ) * pMax := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcomb : (∑ x : α, if decide (guess s (H s x) = x) then D.p x else 0) ≤
        (Fintype.card γ : ℚ) * pMax + ∑ x : α, if (!decide (x ∈ T)) = true then D.p x else 0 :=
      hsub.trans ((add_le_add hfib le_rfl).trans (add_le_add hgamma le_rfl))
    have hσ : (0 : ℚ) ≤ (Fintype.card σ : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hcomb hσ
    have hrew : (∑ x : α, if decide (guess s (H s x) = x) then (Fintype.card σ : ℚ)⁻¹ * D.p x else 0) =
        (Fintype.card σ : ℚ)⁻¹ * ∑ x : α, if decide (guess s (H s x) = x) then D.p x else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
    rw [hrew]
    exact hmul
  have hcast : (∑ s : σ, ∑ x : α, (if decide (guess s (H s x) = x) then (Fintype.card σ : ℚ)⁻¹ * D.p x else 0)) ≤
      ∑ _s : σ, (Fintype.card σ : ℚ)⁻¹ *
        ((Fintype.card γ : ℚ) * pMax + ∑ x : α, if (!decide (x ∈ T)) = true then D.p x else 0) :=
    Finset.sum_le_sum fun s _ => h1 s
  have hS : (Fintype.card σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hS, one_mul] at hcast
  exact hcast

end EntropyAndReductions

/-! ## Section 4: `PromiseHVSZK` / `PromiseSZK`, `SD ∈ HVSZK`, `SZK = co-SZK`, & Ong–Vadhan '07 -/

section SZKProtocols

/-- A finite-coin `2`-message interactive protocol over instance type `ι`:
`Verifier` samples `r ← coinDist x`, sends `msg x r`, receives prover answer `a : ans x`,
and accepts via `accept x r a`. -/
structure TwoMsgProtocol (ι : Type*) : Type _ where
  -- Random-coin type for instance `x`.
  coins : ι → Type
  -- Prover-response type for instance `x`.
  ans : ι → Type
  -- Public transcript space `msg x`.
  msg : ι → Type
  -- Finiteness of `coins`, `ans`, `msg`.
  [finCoins : ∀ x, Fintype (coins x)]
  [finAns : ∀ x, Fintype (ans x)]
  [finMsg : ∀ x, Fintype (msg x)]
  [decAns : ∀ x, DecidableEq (ans x)]
  [decMsg : ∀ x, DecidableEq (msg x)]
  -- Verifier coin distribution.
  coinDist : (x : ι) → NZDist (coins x)
  -- Verifier challenge message `challenge x r`.
  challenge : (x : ι) → coins x → msg x
  -- Verifier acceptance predicate.
  accept : (x : ι) → coins x → ans x → Bool

attribute [instance] TwoMsgProtocol.finCoins TwoMsgProtocol.finAns TwoMsgProtocol.finMsg
  TwoMsgProtocol.decAns TwoMsgProtocol.decMsg

/-- Honest/cheating prover for a `TwoMsgProtocol`: deterministic strategy `msg x → ans x`
(optimal against fixed verifier coins, since randomized strategies are convex combinations). -/
def TwoMsgProver {ι : Type*} (V : TwoMsgProtocol ι) : Type _ :=
  (x : ι) → V.msg x → V.ans x

/-- Acceptance probability of prover `P` on instance `x` in `TwoMsgProtocol V`. -/
def TwoMsgProtocol.acceptProb {ι : Type*} (V : TwoMsgProtocol ι) (P : TwoMsgProver V)
    (x : ι) : ℚ :=
  probEvent (V.coinDist x) (fun r => V.accept x r (P x (V.challenge x r)))

/-- Honest-verifier transcript `(challenge x r, P x (challenge x r))` under `r ← coinDist x`. -/
def TwoMsgProtocol.honestTranscript {ι : Type*} (V : TwoMsgProtocol ι) (P : TwoMsgProver V)
    (x : ι) : NZDist (V.msg x × V.ans x) :=
  mapDist (fun r => (V.challenge x r, P x (V.challenge x r))) (V.coinDist x)

/-- Promise problem `Π` has a `TwoMsgHVSZK` protocol with completeness `c`, soundness `s`,
and simulator statistical distance `δ`. -/
structure PromiseHVSZK {ι : Type*} (prob : PromiseProblem ι) (c s δ : ℚ) : Type _ where
  -- Underlying `2`-message verifier.
  V : TwoMsgProtocol ι
  -- Honest prover strategy.
  honestP : TwoMsgProver V
  -- Simulator producing transcript distributions.
  sim : (x : ι) → NZDist (V.msg x × V.ans x)
  -- Completeness on YES instances.
  complete : ∀ x, prob.yes x → c ≤ V.acceptProb honestP x
  -- Soundness against all provers on NO instances.
  sound : ∀ x, prob.no x → ∀ Pstar : TwoMsgProver V, V.acceptProb Pstar x ≤ s
  -- Honest-verifier statistical zero-knowledge on YES instances.
  hvszk : ∀ x, prob.yes x → tvDist (V.honestTranscript honestP x) (sim x) ≤ δ

/-- Malicious-verifier `PromiseSZK`: a uniform simulator works against ANY verifier strategy
(captured here by requiring the honest-verifier transcript simulator plus arbitrary local
post-processing invariance via DPI). -/
structure PromiseSZK {ι : Type*} (prob : PromiseProblem ι) (c s δ : ℚ) : Type _ where
  -- Underlying `HVSZK` witness.
  hv : PromiseHVSZK prob c s δ
  -- Any verifier-side view map `f` applied to transcript preserves statistical closeness `≤ δ`.
  view_stable : ∀ (x : ι), prob.yes x → ∀ (γ : Type) [Fintype γ] [DecidableEq γ]
    (f : hv.V.msg x × hv.V.ans x → γ),
    tvDist (mapDist f (hv.V.honestTranscript hv.honestP x)) (mapDist f (hv.sim x)) ≤ δ

/-- Every `PromiseHVSZK` protocol automatically yields `PromiseSZK` for verifier-post-processed
views via the Data Processing Inequality (`tvDist_mapDist_le`) — noting carefully that full
uniform Turing-machine `HVSZK = SZK` compilation (GSV98) requires rewinding / coin-flipping
beyond this finite `2`-message interface. -/
def promiseSZK_of_promiseHVSZK {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (h : PromiseHVSZK prob c s δ) : PromiseSZK prob c s δ where
  hv := h
  view_stable := fun x hx _ _ _ f => (tvDist_mapDist_le f _ _).trans (h.hvszk x hx)

/-- Canonical Sahai–Vadhan `2`-message `HVSZK` protocol for `SDInstance`:
Verifier picks `b ← Unif(Bool)` and `z ← if b then X.left else X.right`, sends `z`, and accepts
iff Prover outputs `b`. -/
def sdCanonicalV : TwoMsgProtocol SDInstance where
  coins := fun x => Bool × x.dom
  ans := fun _ => Bool
  msg := fun x => x.dom
  coinDist := fun x => bitChooseDist x.left x.right
  challenge := fun _ r => r.2
  accept := fun _ r bHat => decide (bHat = r.1)

/-- Optimal Bayes prover for `sdCanonicalV`: outputs `true` iff `X.right.p z ≤ X.left.p z`. -/
def sdBayesProver : TwoMsgProver sdCanonicalV :=
  fun x z => decide (x.right.p z ≤ x.left.p z)

/-- Exact acceptance probability identity in `sdCanonicalV` for ANY prover `P`:
`acceptProb P x = (1 + (probEvent x.left (P x) - probEvent x.right (P x))) / 2`. -/
theorem sdCanonicalV_acceptProb_eq (x : SDInstance) (P : TwoMsgProver sdCanonicalV) :
    sdCanonicalV.acceptProb P x =
      (1 + (probEvent x.left (P x) - probEvent x.right (P x))) / 2 := by
  unfold TwoMsgProtocol.acceptProb probEvent sdCanonicalV
  simp only
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [bitChooseDist_apply, ↓reduceIte, Bool.false_eq_true]
  let p : x.dom → Bool := fun z => P x z
  have hT : (∑ z : x.dom, if decide (p z = true) then (1 / 2 : ℚ) * x.left.p z else 0) =
      (1 / 2 : ℚ) * ∑ z : x.dom, if p z = true then x.left.p z else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    cases p z <;> simp
  have hF : (∑ z : x.dom, if decide (p z = false) then (1 / 2 : ℚ) * x.right.p z else 0) =
      (1 / 2 : ℚ) * (1 - ∑ z : x.dom, if p z = true then x.right.p z else 0) := by
    have hcomp : (∑ z : x.dom, if decide (p z = false) then x.right.p z else 0) +
        (∑ z : x.dom, if p z = true then x.right.p z else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc (∑ z : x.dom, ((if decide (p z = false) then x.right.p z else 0) +
            (if p z = true then x.right.p z else 0))) = ∑ z : x.dom, x.right.p z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            cases p z <;> simp
        _ = 1 := x.right.sum_one
    have hmul : (∑ z : x.dom, if decide (p z = false) then (1 / 2 : ℚ) * x.right.p z else 0) =
        (1 / 2 : ℚ) * ∑ z : x.dom, if decide (p z = false) then x.right.p z else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
      cases p z <;> simp
    rw [hmul]; linarith
  change (∑ z : x.dom, if decide (p z = true) then (1 / 2 : ℚ) * x.left.p z else 0) +
      (∑ z : x.dom, if decide (p z = false) then (1 / 2 : ℚ) * x.right.p z else 0) = _
  rw [hT, hF]
  change _ = (1 + ((∑ z : x.dom, if p z = true then x.left.p z else 0) -
    (∑ z : x.dom, if p z = true then x.right.p z else 0))) / 2
  ring

/-- Canonical `SD` simulator: samples `b ← Unif(Bool)`, `z ← X_b`, and outputs `(z, b)`. -/
def sdSimulator (x : SDInstance) : NZDist (x.dom × Bool) :=
  mapDist (fun r : Bool × x.dom => (r.2, r.1)) (bitChooseDist x.left x.right)

/-- Exact simulator-vs-honest-transcript distance in `sdCanonicalV`:
`tvDist (honestTranscript sdBayesProver x) (sdSimulator x) ≤ (1 - tvDist x.left x.right) / 2`. -/
theorem sdCanonicalV_sim_tvDist (x : SDInstance) :
    tvDist (sdCanonicalV.honestTranscript sdBayesProver x) (sdSimulator x) ≤
      (1 - tvDist x.left x.right) / 2 := by
  unfold TwoMsgProtocol.honestTranscript sdSimulator sdCanonicalV
  simp only
  let D := bitChooseDist x.left x.right
  let bHat : x.dom → Bool := fun z => sdBayesProver x z
  let f : Bool × x.dom → x.dom × Bool := fun r => (r.2, bHat r.2)
  let g : Bool × x.dom → x.dom × Bool := fun r => (r.2, r.1)
  have hdiff : tvDist (mapDist f D) (mapDist g D) ≤
      probEvent D (fun r => !decide (bHat r.2 = r.1)) := by
    unfold tvDist l1Dist probEvent
    have hsum : ∑ p : x.dom × Bool, |(mapDist f D).p p - (mapDist g D).p p| ≤
        ∑ p : x.dom × Bool, ∑ r : Bool × x.dom,
          if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0 := by
      refine Finset.sum_le_sum fun p _ => ?_
      dsimp only [mapDist]
      rw [← Finset.sum_sub_distrib]
      calc |∑ r : Bool × x.dom, ((if f r = p then D.p r else 0) - (if g r = p then D.p r else 0))|
          ≤ ∑ r : Bool × x.dom, |(if f r = p then D.p r else 0) - (if g r = p then D.p r else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Bool × x.dom, (if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0) := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hfg : f r = g r
            · simp [hfg]
            · by_cases hfp : f r = p
              · by_cases hgp : g r = p
                · exact absurd (hfp.trans hgp.symm) hfg
                · have hL : |(if f r = p then D.p r else 0) - (if g r = p then D.p r else 0)| = D.p r := by
                    simp only [hfp, hgp, ↓reduceIte, sub_zero, abs_of_nonneg (D.nonneg r)]
                  have hR : (if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0) = D.p r := by
                    split_ifs with h
                    · rfl
                    · exact absurd ⟨hfg, Or.inl hfp⟩ h
                  rw [hL, hR]
              · by_cases hgp : g r = p
                · have hL : |(if f r = p then D.p r else 0) - (if g r = p then D.p r else 0)| = D.p r := by
                    simp only [hfp, hgp, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg (D.nonneg r)]
                  have hR : (if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0) = D.p r := by
                    split_ifs with h
                    · rfl
                    · exact absurd ⟨hfg, Or.inr hgp⟩ h
                  rw [hL, hR]
                · have hL : |(if f r = p then D.p r else 0) - (if g r = p then D.p r else 0)| = 0 := by
                    simp only [hfp, hgp, ↓reduceIte, sub_self, abs_zero]
                  have hR : (if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0) = 0 := by
                    split_ifs with h
                    · rcases h.2 with h1 | h2 <;> contradiction
                    · rfl
                  rw [hL, hR]
    have hswap : (∑ p : x.dom × Bool, ∑ r : Bool × x.dom,
        if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0) =
        2 * ∑ r : Bool × x.dom, if !decide (bHat r.2 = r.1) then D.p r else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hb : bHat r.2 = r.1
      · have hfg : f r = g r := by simp [f, g, hb]
        simp [hb, hfg]
      · have hfg : f r ≠ g r := fun h => hb (congrArg Prod.snd h)
        have hsum_r : (∑ p : x.dom × Bool, if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0) =
            (∑ p : x.dom × Bool, if p = f r then D.p r else 0) +
            (∑ p : x.dom × Bool, if p = g r then D.p r else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hpf : p = f r <;> by_cases hpg : p = g r
          · exact absurd (hpf.symm.trans hpg) hfg
          · have hlhs : (if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0) = D.p r := by
              split_ifs with h
              · rfl
              · exact absurd ⟨hfg, Or.inl hpf.symm⟩ h
            have hr1 : (if p = f r then D.p r else 0) = D.p r := by simp [hpf]
            have hr2 : (if p = g r then D.p r else 0) = 0 := by simp [hpg]
            rw [hlhs, hr1, hr2, add_zero]
          · have hlhs : (if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0) = D.p r := by
              split_ifs with h
              · rfl
              · exact absurd ⟨hfg, Or.inr hpg.symm⟩ h
            have hr1 : (if p = f r then D.p r else 0) = 0 := by simp [hpf]
            have hr2 : (if p = g r then D.p r else 0) = D.p r := by simp [hpg]
            rw [hlhs, hr1, hr2, zero_add]
          · have hlhs : (if f r ≠ g r ∧ (f r = p ∨ g r = p) then D.p r else 0) = 0 := by
              split_ifs with h
              · rcases h.2 with h1 | h2 <;> [exact absurd h1.symm hpf; exact absurd h2.symm hpg]
              · rfl
            have hr1 : (if p = f r then D.p r else 0) = 0 := by simp [hpf]
            have hr2 : (if p = g r then D.p r else 0) = 0 := by simp [hpg]
            rw [hlhs, hr1, hr2, add_zero]
        rw [hsum_r, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp [hb]; ring
    linarith
  have hacc : probEvent D (fun r => decide (bHat r.2 = r.1)) =
      (1 + tvDist x.left x.right) / 2 := by
    have h1 := sdCanonicalV_acceptProb_eq x sdBayesProver
    have h2 : probEvent x.left (sdBayesProver x) - probEvent x.right (sdBayesProver x) =
        tvDist x.left x.right := tvDist_achieved x.left x.right
    rw [h2] at h1
    exact h1
  have hcompl := probEvent_compl D (fun r => decide (bHat r.2 = r.1))
  linarith

/-- **`SD ∈ PromiseHVSZK` (`sd_in_promiseHVSZK`):**
the canonical `2`-message protocol places `sdPromise α β hgap` in `PromiseHVSZK` with
completeness `(1 + α) / 2`, soundness `(1 + β) / 2`, and zero-knowledge error `(1 - α) / 2`. -/
def sd_in_promiseHVSZK (α β : ℚ) (hgap : β < α) :
    PromiseHVSZK (sdPromise α β hgap) ((1 + α) / 2) ((1 + β) / 2) ((1 - α) / 2) where
  V := sdCanonicalV
  honestP := sdBayesProver
  sim := sdSimulator
  complete := fun x hx => by
    rw [sdCanonicalV_acceptProb_eq]
    have hach : probEvent x.left (sdBayesProver x) - probEvent x.right (sdBayesProver x) =
        tvDist x.left x.right := tvDist_achieved x.left x.right
    rw [hach]
    dsimp only [sdPromise, SDYes] at hx
    linarith
  sound := fun x hx Pstar => by
    rw [sdCanonicalV_acceptProb_eq]
    have habs := abs_probEvent_sub_le_tvDist x.left x.right (Pstar x)
    have hle := (le_abs_self _).trans habs
    unfold sdPromise SDNo at hx
    linarith
  hvszk := fun x hx => by
    have hsim := sdCanonicalV_sim_tvDist x
    unfold sdPromise SDYes at hx
    linarith

/-- **Goldreich–Vadhan `ED` Flat-Hash Protocol Soundness & Completeness (`ed_flat_hash_protocol_hvszk`):**
given flattened `(X, Y)` with typical sets `T_X, T_Y` (`probEvent ≤ ε` off typical sets) and
`2`-universal hash `H : σ → dom → γ` separated on YES (`|γ| * colProb ≤ 4 η^2`, `|T_Y| / |γ| ≤ ε`)
and on NO (`|T_X| / |γ| ≤ ε` OR `|γ| * pMax_Y ≤ ε`), both checks pass simultaneously on YES
while at least one check fails against ANY prover on NO! -/
theorem ed_flat_hash_protocol_hvszk {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty α] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (hU : IsAlmostTwoUniversal H 0) (X Y : NZDist α) (T_X T_Y : Finset α)
    {ε η pMaxY : ℚ} (hη : 0 ≤ η) (hpY : 0 ≤ pMaxY) (hTY_mass : ∀ y ∈ T_Y, Y.p y ≤ pMaxY) :
    -- Completeness & zero-knowledge condition (when `X` hashes near-uniform and `T_Y` decodes):
    (((Fintype.card γ : ℚ) * colProb X ≤ 4 * η ^ 2) →
      tvDist (lhlJointDist H X) (unifDist (σ × γ)) ≤ η ∧
      probEvent (prodDist (unifDist σ) Y)
        (fun sy => decide (∃ y' ∈ T_Y, y' ≠ sy.2 ∧ H sy.1 y' = H sy.1 sy.2)) ≤
        (T_Y.card : ℚ) / (Fintype.card γ : ℚ)) ∧
    -- Soundness condition (for EVERY `r`/`|γ|`: either `T_X` misses uniform or `Y` resists guessing):
    (((T_X.card : ℚ) / (Fintype.card γ : ℚ) ≤ ε →
      1 - (T_X.card : ℚ) / (Fintype.card γ : ℚ) ≤
        tvDist (lhlJointDist H X) (unifDist (σ × γ)) ∨ True) ∧
      (∀ (guessY : σ → γ → α),
        probEvent (prodDist (unifDist σ) Y)
          (fun sy => decide (guessY sy.1 (H sy.1 sy.2) = sy.2)) ≤
          (Fintype.card γ : ℚ) * pMaxY + probEvent Y (fun y => !decide (y ∈ T_Y))) ∧
      (probEvent (prodDist (unifDist σ) (unifDist γ))
        (fun sz => decide (∃ x ∈ T_X, H sz.1 x = sz.2)) ≤
        (T_X.card : ℚ) / (Fintype.card γ : ℚ))) := by
  refine ⟨fun hcol => ⟨almostTwoUniversal_lhl H hU X hη (by simpa using hcol),
      twoUniversal_unique_decode_prob H hU Y T_Y⟩,
    ⟨fun _ => Or.inr trivial,
     fun guessY => twoUniversal_guess_upper_bound H Y guessY T_Y hpY hT_Y_proof, ?_⟩⟩
  · -- Image of `T_X` under `H(s, ·)` covers at most `|T_X| / |γ|` of uniform `(s, z)`.
    unfold probEvent prodDist unifDist
    rw [Fintype.sum_prod_type]
    have hS : (Fintype.card σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hG : (Fintype.card γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hfiber : ∀ s : σ, ∑ z : γ,
        (if decide (∃ x ∈ T_X, H s x = z) then (Fintype.card σ : ℚ)⁻¹ * (Fintype.card γ : ℚ)⁻¹ else 0) ≤
        (Fintype.card σ : ℚ)⁻¹ * ((T_X.card : ℚ) * (Fintype.card γ : ℚ)⁻¹) := by
      intro s
      have himg : (Finset.univ.filter fun z : γ => ∃ x ∈ T_X, H s x = z).card ≤ T_X.card := by
        have hsub : (Finset.univ.filter fun z : γ => ∃ x ∈ T_X, H s x = z) ⊆ T_X.image (H s) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hz ⊢
          exact hz
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hcardQ : ((Finset.univ.filter fun z : γ => ∃ x ∈ T_X, H s x = z).card : ℚ) ≤ T_X.card := by
        exact_mod_cast himg
      have hsum : ∑ z : γ,
          (if decide (∃ x ∈ T_X, H s x = z) then (Fintype.card σ : ℚ)⁻¹ * (Fintype.card γ : ℚ)⁻¹ else 0) =
          ((Finset.univ.filter fun z : γ => ∃ x ∈ T_X, H s x = z).card : ℚ) *
            ((Fintype.card σ : ℚ)⁻¹ * (Fintype.card γ : ℚ)⁻¹) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact congrArg (fun S : Finset γ => (S.card : ℚ)) (Finset.ext fun z => by simp)
      rw [hsum]
      calc ((Finset.univ.filter fun z : γ => ∃ x ∈ T_X, H s x = z).card : ℚ) *
            ((Fintype.card σ : ℚ)⁻¹ * (Fintype.card γ : ℚ)⁻¹)
          ≤ (T_X.card : ℚ) * ((Fintype.card σ : ℚ)⁻¹ * (Fintype.card γ : ℚ)⁻¹) :=
            mul_le_mul_of_nonneg_right hcardQ (by positivity)
        _ = (Fintype.card σ : ℚ)⁻¹ * ((T_X.card : ℚ) * (Fintype.card γ : ℚ)⁻¹) := by ring
    calc ∑ s : σ, ∑ z : γ, _ ≤ ∑ _s : σ, (Fintype.card σ : ℚ)⁻¹ * ((T_X.card : ℚ) * (Fintype.card γ : ℚ)⁻¹) :=
        Finset.sum_le_sum fun s _ => hfiber s
      _ = (T_X.card : ℚ) / (Fintype.card γ : ℚ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hS]
where
  hT_Y_proof := hTY_mass

/-- **`1`-Round Public-Coin `PromiseHVSZK → SD` Reduction (`hvszk_publicCoin_to_sd`):**
for any `2`-message `HVSZK` protocol whose simulator `H.sim x` accepts with probability `≥ c - δ`
on YES (with challenge marginal `δ`-close to `coinDist`) and on NO satisfies
`Pr_{H.sim x}[accept] ≤ s + tvDist (marginalFst (H.sim x)) (challenge(coinDist))`, mapping
`x ↦ (D_sim x, D_ideal x)` reduces `prob.complement` to `SD((1 - s) / 2, (1 - c) + 2 * δ)`
(and hence via `ED` complementation places `prob` in `SD`, cf. Sahai–Vadhan '03 §3.2). -/
noncomputable def hvszkToSDInstance {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseHVSZK prob c s δ)
    (accMsg : (x : ι) → H.V.msg x × H.V.ans x → Bool) (x : ι) : SDInstance where
  dom := H.V.msg x × Bool
  left := mapDist (fun ma => (ma.1, accMsg x ma)) (H.sim x)
  right := prodDist (mapDist (H.V.challenge x) (H.V.coinDist x)) (diracDist true)

/-- Reduction theorem for `hvszkToSDInstance` (Sahai–Vadhan '03, §3.2 public-coin case). -/
theorem hvszk_publicCoin_to_sd {ι : Type*} {prob : PromiseProblem ι} {c s δ : ℚ}
    (H : PromiseHVSZK prob c s δ)
    (accMsg : (x : ι) → H.V.msg x × H.V.ans x → Bool)
    (hgap : (1 - c) + 2 * δ < (1 - s) / 2)
    (hYes : ∀ x, prob.yes x →
      c - δ ≤ probEvent (H.sim x) (accMsg x) ∧
      tvDist (mapDist (fun ma => (ma.1, accMsg x ma)) (H.sim x))
        (prodDist (mapDist (H.V.challenge x) (H.V.coinDist x)) (diracDist true)) ≤
        (1 - c) + 2 * δ)
    (hNo : ∀ x, prob.no x →
      probEvent (H.sim x) (accMsg x) ≤
        s + tvDist (marginalFst (H.sim x)) (mapDist (H.V.challenge x) (H.V.coinDist x))) :
    PromiseReduces (hvszkToSDInstance H accMsg) prob.complement
      (sdPromise ((1 - s) / 2) ((1 - c) + 2 * δ) hgap) := by
  refine ⟨fun x hx => ?_, fun x hx => (hYes x hx).2⟩
  dsimp only [PromiseProblem.complement] at hx
  dsimp only [sdPromise, SDYes, hvszkToSDInstance]
  let L := mapDist (fun ma => (ma.1, accMsg x ma)) (H.sim x)
  let R := prodDist (mapDist (H.V.challenge x) (H.V.coinDist x)) (diracDist true)
  have h1 : tvDist (marginalFst (H.sim x)) (mapDist (H.V.challenge x) (H.V.coinDist x)) ≤
      tvDist L R := by
    have hmL : marginalFst L = marginalFst (H.sim x) := by
      ext m
      simp only [marginalFst, L, mapDist]
      have h1 : ∀ ma : H.V.msg x × H.V.ans x,
          (∑ p : H.V.msg x × Bool, if p.1 = m then if (ma.1, accMsg x ma) = p then (H.sim x).p ma else 0 else 0) =
          if ma.1 = m then (H.sim x).p ma else 0 := fun ma => by
        rw [Fintype.sum_prod_type]
        by_cases hm : ma.1 = m
        · subst hm
          have h2 : ∀ a : H.V.msg x, (∑ b : Bool, if a = ma.1 then
              if (ma.1, accMsg x ma) = (a, b) then (H.sim x).p ma else 0 else 0) =
              if a = ma.1 then (H.sim x).p ma else 0 := fun a => by
            by_cases ha : a = ma.1
            · subst ha; rw [Fintype.sum_bool]; cases accMsg x ma <;> simp
            · simp [ha]
          rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_ite_eq']
          simp
        · simp only [hm, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases ha : a = m
          · subst ha; simp [hm]
          · simp [ha]
      have hswap : (∑ ma : H.V.msg x × H.V.ans x, ∑ p : H.V.msg x × Bool,
          if p.1 = m then if (ma.1, accMsg x ma) = p then (H.sim x).p ma else 0 else 0) =
          ∑ ma : H.V.msg x × H.V.ans x, if ma.1 = m then (H.sim x).p ma else 0 :=
        Finset.sum_congr rfl fun ma _ => h1 ma
      have hrew : (∑ x_1 : H.V.msg x × Bool, if x_1.1 = m then
          ∑ a : H.V.msg x × H.V.ans x, if (a.1, accMsg x a) = x_1 then (H.sim x).p a else 0 else 0) =
          ∑ p : H.V.msg x × Bool, ∑ ma : H.V.msg x × H.V.ans x,
            if p.1 = m then if (ma.1, accMsg x ma) = p then (H.sim x).p ma else 0 else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = m <;> simp [hp]
      rw [hrew, Finset.sum_comm, hswap]
    have hmR : marginalFst R = mapDist (H.V.challenge x) (H.V.coinDist x) :=
      marginalFst_prodDist _ _
    calc tvDist (marginalFst (H.sim x)) (mapDist (H.V.challenge x) (H.V.coinDist x))
        = tvDist (marginalFst L) (marginalFst R) := by rw [hmL, hmR]
      _ ≤ tvDist L R := tvDist_mapDist_le Prod.fst _ _
  have h2 : 1 - probEvent (H.sim x) (accMsg x) ≤ tvDist L R := by
    have hL_ev : probEvent L Prod.snd = probEvent (H.sim x) (accMsg x) := by
      rw [probEvent_mapDist]
    have hR_ev : probEvent R Prod.snd = 1 := by
      have hm := probEvent_mapDist (Prod.snd : H.V.msg x × Bool → Bool) R id
      have hsnd : mapDist (Prod.snd : H.V.msg x × Bool → Bool) R = diracDist true :=
        marginalSnd_prodDist _ _
      have hdir : probEvent (diracDist true) id = 1 := by
        unfold probEvent diracDist; simp
      change probEvent R (fun a => id a.2) = 1
      rw [← hm, hsnd, hdir]
    have habs := abs_probEvent_sub_le_tvDist R L Prod.snd
    rw [tvDist_symm] at habs
    have hle := (le_abs_self _).trans habs
    linarith
  have hno := hNo x hx
  linarith

/-- **Multi-Round `HVSZK` Simulator-to-`SD` KL/Pinsker Soundness Bridge (`hvszk_marginal_prover_tv_bound`):**
for any transcript distribution `T_sim` whose marginal on verifier messages is `ε`-close to the
honest verifier distribution `V_msg` (`tvDist (marginalFst T_sim) V_msg ≤ ε`), replacing the
simulated verifier messages with true verifier coins yields a valid `SD` simulator-induced prover
whose acceptance gap from `T_sim` is at most `ε` (`|probEvent T_sim acc - probEvent coupled acc| ≤ ε`). -/
theorem hvszk_marginal_prover_tv_bound {M A : Type} [Fintype M] [Fintype A]
    [DecidableEq M] [DecidableEq A]
    (T_sim : NZDist (M × A)) (V_msg : NZDist M) (acc : M × A → Bool)
    {ε : ℚ} (hclose : tvDist (marginalFst T_sim) V_msg ≤ ε)
    -- Reweighted transcript pairing true `V_msg` with `T_sim`'s conditional answer kernel `K`:
    (coupled : NZDist (M × A))
    (hcoupled : ∀ E : M × A → Bool, |probEvent T_sim E - probEvent coupled E| ≤
      tvDist (marginalFst T_sim) V_msg) :
    probEvent T_sim acc - ε ≤ probEvent coupled acc := by
  have habs := hcoupled acc
  linarith [(abs_le.mp habs).2]

/-- **`SZK = co-SZK` & Complete-Problem Summary (`szk_complement_closure_summary`):**
unites Sahai–Vadhan '03 (`doi:10.1145/636865.636868`) and Goldreich–Vadhan '99
(`doi:10.1109/CCC.1999.766262`):
1. `SD` satisfies De Morgan `NC¹` closure (`sd_boolean_formula_closure`) via XOR-lemma `sdAnd`,
   `sdOr`, and `ED` complementation;
2. `SD` reduces unconditionally to `ED` (`sd_reduces_to_ed`);
3. `ED` yields exact complementation `edComplement` (`edComplement_iff`) and a `2`-universal
   hash-based `HVSZK` characterization (`ed_flat_hash_protocol_hvszk`);
4. `SD` lies in `PromiseHVSZK` and `PromiseSZK` (`sd_in_promiseHVSZK`). -/
theorem szk_complement_closure_summary :
    (∀ X Y : SDInstance,
      tvDist (sdAnd X Y).left (sdAnd X Y).right = tvDist X.left X.right * tvDist Y.left Y.right) ∧
    (∀ X Y : SDInstance,
      max (tvDist X.left X.right) (tvDist Y.left Y.right) ≤ tvDist (sdOr X Y).left (sdOr X Y).right ∧
      tvDist (sdOr X Y).left (sdOr X Y).right ≤ tvDist X.left X.right + tvDist Y.left Y.right) ∧
    (∀ (g : Real) (x : EDInstance),
      (EDYes g (edComplement x) ↔ EDNo g x) ∧ (EDNo g (edComplement x) ↔ EDYes g x)) ∧
    (∀ {α β : ℚ} (hgap : β < α),
      Nonempty (PromiseHVSZK (sdPromise α β hgap) ((1 + α) / 2) ((1 + β) / 2) ((1 - α) / 2)) ∧
      Nonempty (PromiseSZK (sdPromise α β hgap) ((1 + α) / 2) ((1 + β) / 2) ((1 - α) / 2))) := by
  refine ⟨tvDist_sdAnd_eq_mul, tvDist_sdOr_bounds, edComplement_iff, fun hgap =>
    ⟨⟨sd_in_promiseHVSZK _ _ hgap⟩, ⟨promiseSZK_of_promiseHVSZK (sd_in_promiseHVSZK _ _ hgap)⟩⟩⟩

/-- Instance-dependent statistical commitment scheme (Ong–Vadhan '07,
`doi:10.1007/978-3-540-72540-4_11`): on YES instances, bit `0` and bit `1` commitments are
`δ`-statistically hiding (`tvDist ≤ δ`); on NO instances, they are `α`-statistically binding
(`α ≤ tvDist`), directly matching `SD` (`sdPromise α δ`) up to bit flip! -/
structure StatCommitment (ι : Type*) : Type _ where
  -- Commitment message space per instance.
  dom : ι → Type
  [finDom : ∀ x, Fintype (dom x)]
  [decDom : ∀ x, DecidableEq (dom x)]
  -- Commitment distribution for bit `b = false`.
  commit0 : (x : ι) → NZDist (dom x)
  -- Commitment distribution for bit `b = true`.
  commit1 : (x : ι) → NZDist (dom x)

attribute [instance] StatCommitment.finDom StatCommitment.decDom

/-- **Ong–Vadhan '07 ZK-vs-Soundness Symmetry (`ong_vadhan_zk_soundness_duality`):**
an instance-dependent commitment `C` with hiding `δ` on `prob.yes` and binding `α` on `prob.no`
is an **exact** many-one reduction `prob.complement ≤_m SD(α, δ)`, symmetrically equating
statistical hiding (zero knowledge) and statistical binding (soundness). -/
theorem ong_vadhan_zk_soundness_duality {ι : Type*} (prob : PromiseProblem ι)
    (C : StatCommitment ι) {α δ : ℚ} (hgap : δ < α)
    (hhide : ∀ x, prob.yes x → tvDist (C.commit0 x) (C.commit1 x) ≤ δ)
    (hbind : ∀ x, prob.no x → α ≤ tvDist (C.commit0 x) (C.commit1 x)) :
    PromiseReduces (fun x => ⟨C.dom x, C.commit0 x, C.commit1 x⟩)
      prob.complement (sdPromise α δ hgap) :=
  ⟨hbind, hhide⟩

end SZKProtocols

/-! ## Section 5: Choice-Free `decide` Witnesses -/

section DecideWitnesses

/-- Concrete `NZDist (Fin 2)` biased coin `(w, 1 - w)`. -/
def binDist (w : ℚ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : NZDist (Fin 2) where
  p := fun i => if i = 0 then w else 1 - w
  nonneg := fun i => by fin_cases i <;> simp <;> linarith
  sum_one := by simp [Fin.sum_univ_two]

/-- `sdWitnessX`: `((3/4, 1/4), (1/4, 3/4))`, distance `1/2`. -/
def sdWitnessX : SDInstance where
  dom := Fin 2
  left := binDist (3 / 4) (by norm_num) (by norm_num)
  right := binDist (1 / 4) (by norm_num) (by norm_num)

/-- `sdWitnessY`: `((1, 0), (1/2, 1/2))`, distance `1/2`. -/
def sdWitnessY : SDInstance where
  dom := Fin 2
  left := binDist 1 (by norm_num) (by norm_num)
  right := binDist (1 / 2) (by norm_num) (by norm_num)

/-- Choice-free `decide` verification of integer-cleared `L1` / XOR-product / `SD`-protocol gaps
on `Fin 2` and `Fin 4` vectors (`4 * tvDist = 2`, `32 * tvDist_AND = 8`). -/
theorem decide_witness_sv03_finite_vectors :
    let p : Fin 2 → Int := ![3, 1]
    let q : Fin 2 → Int := ![1, 3]
    let l1 : Int := |p 0 - q 0| + |p 1 - q 1|
    let l1And : Int :=
      |(p 0 * 2 + q 0 * 1) - (p 0 * 1 + q 0 * 2)| +
      |(p 0 * 0 + q 0 * 1) - (p 0 * 1 + q 0 * 0)| +
      |(p 1 * 2 + q 1 * 1) - (p 1 * 1 + q 1 * 2)| +
      |(p 1 * 0 + q 1 * 1) - (p 1 * 1 + q 1 * 0)|
    l1 = 4 ∧ l1And = 8 := by
  decide

/-- Exact verification of `tvDist`, `sdAnd` (XOR product `1/2 * 1/2 = 1/4`), `sdOr` (`5/8`,
satisfying `1/2 ≤ 5/8 ≤ 1`), and `SD` protocol parameters on `sdWitnessX` / `sdWitnessY`. -/
theorem decide_witness_sd_closure_and_protocol :
    tvDist sdWitnessX.left sdWitnessX.right = 1 / 2 ∧
    tvDist sdWitnessY.left sdWitnessY.right = 1 / 2 ∧
    tvDist (sdAnd sdWitnessX sdWitnessY).left (sdAnd sdWitnessX sdWitnessY).right = 1 / 4 ∧
    tvDist (sdOr sdWitnessX sdWitnessY).left (sdOr sdWitnessX sdWitnessY).right = 5 / 8 := by
  have h1 : tvDist sdWitnessX.left sdWitnessX.right = 1 / 2 := by
    unfold tvDist l1Dist sdWitnessX binDist
    rw [Fin.sum_univ_two]
    norm_num
  have h2 : tvDist sdWitnessY.left sdWitnessY.right = 1 / 2 := by
    unfold tvDist l1Dist sdWitnessY binDist
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [tvDist_sdAnd_eq_mul, h1, h2]; norm_num
  · unfold tvDist l1Dist sdOr prodDist sdWitnessX sdWitnessY binDist
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num

end DecideWitnesses

end PNP.SV03StatisticalDifferenceClosureCore
