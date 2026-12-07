/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AGHTPositivstellensatzResLinCore
import PNP.PartialDerivMatrixRankBounds
import PNP.ConstDepthMultilinearCircuitCore
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# AGHT's Functional Lower Bound Method, Cauchy All-Partition Full Rank, & `τ`-Conjecture Reduction

This module establishes the three algebraic–analytic bridges from AGHT (*Semialgebraic
Proofs, IPS Lower Bounds, and the τ-Conjecture: Can a Natural Number Be Negative?*, *STOC 2020*,
pp. 54–67, `doi:10.1145/3357713.3384245`; *SIAM J. Comput.* 53(3):648–700, 2024,
`doi:10.1137/20m1374523`):

1. **Functional Lower Bound Method for `IPS_LIN` vs. `Pos_C` & Multilinear Equivalence
   (`Section 1`):**
   - `aght_functional_lb_ips_lin`: every `LinearIPSProof F [f]` for Boolean-nonvanishing
     `f : AlgCircuit F n` yields an explicit multiplier computing `(f(boolVec a))⁻¹` on `{0, 1}^n`
     with identical `evalMatrix` to `invBoolPoly f`.
   - `IsMultilinearMvPoly` and `multilinear_eq_of_eq_on_bool`: any two multilinear polynomials
     agreeing everywhere on `{0, 1}^n` (`boolVec a`) are identical in `MvPolynomial (Fin n) F`;
     instantiated for `invBoolPoly` (`invBoolPoly_isMultilinear`), `MultilinearFormula.toMvPoly`
     (`multilinearFormula_toMvPoly_isMultilinear`), and `MultilinAC0Circuit.eval`
     (`multilinAC0Circuit_eval_isMultilinear`).
   - `aght_functional_lb_pos_c`: in any `StaticPosProof F [f] []` (`Pos_C`) over an ordered
     field `F`, the multiplier `g` satisfies `-(g(boolVec a)) * f(boolVec a) ≥ 1` on `{0, 1}^n`
     and reverses sign strictly whenever `f` switches sign, despite arbitrary sum-of-squares terms.

2. **Cauchy Determinant Nonsingularity & All-Partition Full Rank of Binary Subset-Sum Inverse
   (`Section 2`):**
   - `cauchy_matrix_full_rank`: full rank `N` of `(a_i + b_j)⁻¹` for injective `a, b`.
   - `partMatrix_rank_eq_evalMatrix_rank`: for every multilinear `P : MvPolynomial (Fin (2 * m)) F`
     and every balanced bipartition `(Y, Z)` (`|Y| = |Z| = m`), `(partMatrix Y Z P).rank` equals
     `(evalMatrix (orderOfBalancedPartition Y Z ...) (t := m) P).rank` via `zetaMat`–`mobiusMat`
     congruence (`rank_zeta_congruence`).
   - `binary_subset_sum_inv_full_eval_rank`: `invBoolPoly (binarySubsetSumAxiom ℚ (2 * m))` has
     exact full rank `2 ^ m` across **every** balanced bipartition `(Y, Z)`, hence satisfies
     `HasAllPartitionFullRank id some` over `ℚ`.

3. **Shub–Smale `τ`-Conjecture, Descartes' Rule of Signs, & Real-Root Lower Bounds (`Section 3`):**
   - `ConstFreeSLP` DAG straight-line programs (`τ`-complexity `S.length`), formalizing
     `ShubSmaleTauConjecture` specifically for **integer roots** in `ℤ` (avoiding the Chebyshev
     `T_{2^n}` real-root counterexample for arbitrary SLPs), alongside conditional
     `RealTauBound` and unconditional `k`-sparse polynomials.
   - `descartes_sparse_real_roots_le`: proves via Mathlib's `Polynomial.roots_countP_pos_le_signVariations`
     that every nonzero `P : Polynomial F` over an ordered field satisfies
     `P.roots.toFinset.card ≤ 2 * P.support.card - 1`.
   - `shubSmale_tau_implies_ips_lb`, `aght_real_tau_implies_ips_lb`,
     `aght_pos_sign_alternation_real_roots`, and unconditional `descartes_sparse_ips_lin_lb` /
     `descartes_sparse_pos_lb`: even with unbounded squares `∑ c_k s_k²`, `R + 1` sign-alternating
     roots of `A` force `R ≤ g.roots.toFinset.card` in `Pos_C` over `ℝ` via Bolzano's IVT.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AGHTIPSAndTauConjectureCore

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.IdealProofSystem
open PNP.ROABPAndEvalDimension
open PNP.AlgebraicNaturalProofsCore (HasFactorRank Matrix.rank_le_of_hasFactorRank)
open PNP.FunctionalLowerBoundMethodIPS
open PNP.SubsetSumROABPIPSLowerBound
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.ConstDepthMultilinearCircuitCore
open PNP.AGHTPositivstellensatzResLinCore

/-! ## Section 1: Functional Lower Bound Method & Multilinear Boolean Interpolation -/

/-- Evaluation of `C.toMvPoly` over `F` equals `C.eval x`. -/
theorem algCircuit_eval_toMvPoly {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) (x : Fin n → R) :
    MvPolynomial.eval x C.toMvPoly = C.eval x :=
  C.eval₂Hom_toMvPoly (RingHom.id R) x

/-- **AGHT Functional Lower Bound for `IPS_LIN` (`aght_functional_lb_ips_lin`):**
If `f : AlgCircuit F n` never vanishes on `{0, 1}^n`, then any `LinearIPSProof F [f]` yields a
primary multiplier `g` agreeing everywhere on `{0, 1}^n` with `(f(boolVec a))⁻¹` and having
exact `evalMatrix` equality with `invBoolPoly f` under every variable ordering and cut. -/
theorem aght_functional_lb_ips_lin {F : Type} [Field F] {n : Nat}
    {f : AlgCircuit F n} (hnonvan : ∀ a : Fin n → Bool, f.eval (boolVec a) ≠ 0)
    (π : LinearIPSProof F [f]) :
    let g := π.axMults[0]'(by rw [π.axLen]; simp)
    (∀ a : Fin n → Bool, g.eval (boolVec a) = (f.eval (boolVec a))⁻¹) ∧
    ∀ (σ : VarOrder n) (t : Nat),
      evalMatrix σ (t := t) g.toMvPoly = evalMatrix σ (t := t) (invBoolPoly f) := by
  intro g
  refine ⟨fun a => fstw_linear_ips_single_axiom_bool_eval hnonvan π a, fun σ t => ?_⟩
  apply evalMatrix_eq_of_bool_agree
  intro a
  rw [algCircuit_eval_toMvPoly, invBoolPoly_eval_boolVec,
    fstw_linear_ips_single_axiom_bool_eval hnonvan π a]

/-- Syntactic/degree-`1`-per-variable multilinearity predicate on `MvPolynomial (Fin n) R`:
every exponent in every monomial of `P.support` is at most `1`. -/
def IsMultilinearMvPoly {n : Nat} {R : Type} [CommSemiring R]
    (P : MvPolynomial (Fin n) R) : Prop :=
  ∀ ν ∈ P.support, ∀ i : Fin n, ν i ≤ 1

/-- Every constant polynomial is multilinear. -/
theorem isMultilinearMvPoly_C {n : Nat} {R : Type} [CommSemiring R] (c : R) :
    IsMultilinearMvPoly (MvPolynomial.C c : MvPolynomial (Fin n) R) := by
  intro ν hν i
  have hc := MvPolynomial.mem_support_iff.mp hν
  have h0 : ν = 0 := by
    by_contra hne
    rw [MvPolynomial.coeff_C] at hc
    exact hc (ite_eq_right (Ne.symm hne))
  subst h0
  simp

/-- Every single variable `X v` is multilinear. -/
theorem isMultilinearMvPoly_X {n : Nat} {R : Type} [CommSemiring R] (v : Fin n) :
    IsMultilinearMvPoly (MvPolynomial.X v : MvPolynomial (Fin n) R) := by
  intro ν hν i
  have hc := MvPolynomial.mem_support_iff.mp hν
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hc
  have hsingle : Finsupp.single v 1 = ν := by
    by_contra hne
    exact hc (ite_eq_right hne)
  subst hsingle
  rw [Finsupp.single_apply]
  split_ifs <;> omega

/-- Multilinearity is closed under addition. -/
theorem isMultilinearMvPoly_add {n : Nat} {R : Type} [CommSemiring R]
    {P Q : MvPolynomial (Fin n) R} (hP : IsMultilinearMvPoly P) (hQ : IsMultilinearMvPoly Q) :
    IsMultilinearMvPoly (P + Q) := by
  classical
  intro ν hν i
  rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
  · exact hP ν h1 i
  · exact hQ ν h2 i

/-- Multilinearity is closed under scalar multiplication. -/
theorem isMultilinearMvPoly_smul {n : Nat} {R : Type} [CommSemiring R] (c : R)
    {P : MvPolynomial (Fin n) R} (hP : IsMultilinearMvPoly P) :
    IsMultilinearMvPoly (c • P) := by
  intro ν hν i
  exact hP ν (MvPolynomial.support_smul hν) i

/-- Multilinearity is closed under negation and subtraction. -/
theorem isMultilinearMvPoly_sub {n : Nat} {R : Type} [CommRing R]
    {P Q : MvPolynomial (Fin n) R} (hP : IsMultilinearMvPoly P) (hQ : IsMultilinearMvPoly Q) :
    IsMultilinearMvPoly (P - Q) := by
  rw [sub_eq_add_neg]
  refine isMultilinearMvPoly_add hP fun ν hν i => hQ ν ?_ i
  rwa [MvPolynomial.support_neg] at hν

/-- Multilinearity is closed under finite list sums. -/
theorem isMultilinearMvPoly_list_sum {n : Nat} {R : Type} [CommSemiring R] :
    ∀ (Ps : List (MvPolynomial (Fin n) R)),
      (∀ P ∈ Ps, IsMultilinearMvPoly P) → IsMultilinearMvPoly Ps.sum
  | [], _ => by simpa using isMultilinearMvPoly_C (n := n) (0 : R)
  | P :: Ps, h => by
      simp only [List.sum_cons]
      exact isMultilinearMvPoly_add (h P List.mem_cons_self)
        (isMultilinearMvPoly_list_sum Ps fun Q hQ => h Q (List.mem_cons_of_mem P hQ))

/-- Multilinearity is closed under finite indexed sums. -/
theorem isMultilinearMvPoly_finset_sum {n : Nat} {R ι : Type} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R)
    (hf : ∀ x ∈ s, IsMultilinearMvPoly (f x)) :
    IsMultilinearMvPoly (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isMultilinearMvPoly_C (n := n) (0 : R)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isMultilinearMvPoly_add (hf a (Finset.mem_insert_self a s))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- Multiplication of two multilinear polynomials supported on disjoint variable sets `V, W`
is multilinear. -/
theorem isMultilinearMvPoly_mul_of_disjoint {n : Nat} {R : Type} [CommSemiring R]
    {P Q : MvPolynomial (Fin n) R} {V W : Finset (Fin n)}
    (hPV : DependsOnlyOn P V) (hQW : DependsOnlyOn Q W) (hdisj : Disjoint V W)
    (hP : IsMultilinearMvPoly P) (hQ : IsMultilinearMvPoly Q) :
    IsMultilinearMvPoly (P * Q) := by
  classical
  intro ν hν i
  have hcoeff : (P * Q).coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
  rw [MvPolynomial.coeff_mul] at hcoeff
  obtain ⟨⟨a, b⟩, hab, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  have ha_supp : a ∈ P.support := MvPolynomial.mem_support_iff.mpr fun h0 => hprod (by simp [h0])
  have hb_supp : b ∈ Q.support := MvPolynomial.mem_support_iff.mpr fun h0 => hprod (by simp [h0])
  have hsum : a + b = ν := Finset.mem_antidiagonal.mp hab
  have ha_le : a i ≤ 1 := hP a ha_supp i
  have hb_le : b i ≤ 1 := hQ b hb_supp i
  have h_either_zero : a i = 0 ∨ b i = 0 := by
    by_cases ha0 : a i = 0
    · exact Or.inl ha0
    · right
      have hiV : i ∈ V := hPV a ha_supp i ha0
      have hiW : i ∉ W := Finset.disjoint_left.mp hdisj hiV
      by_contra hb0
      exact hiW (hQW b hb_supp i hb0)
  rw [← hsum, Finsupp.add_apply]
  rcases h_either_zero with ha0 | hb0 <;> omega

/-- Every canonical Boolean indicator polynomial `boolIndicator a` is multilinear. -/
theorem boolIndicator_isMultilinear {F : Type} [CommRing F] {n : Nat} (a : Fin n → Bool) :
    IsMultilinearMvPoly (boolIndicator (F := F) a) := by
  unfold boolIndicator
  have hsub : ∀ s : Finset (Fin n),
      DependsOnlyOn (∏ i ∈ s, if a i then (MvPolynomial.X i : MvPolynomial (Fin n) F)
        else 1 - MvPolynomial.X i) s ∧
      IsMultilinearMvPoly (∏ i ∈ s, if a i then (MvPolynomial.X i : MvPolynomial (Fin n) F)
        else 1 - MvPolynomial.X i) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
        simp only [Finset.prod_empty]
        exact ⟨dependsOnlyOn_C 1 ∅, isMultilinearMvPoly_C 1⟩
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        have hdep_i : DependsOnlyOn (if a i then (MvPolynomial.X i : MvPolynomial (Fin n) F)
            else 1 - MvPolynomial.X i) {i} := by
          cases a i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [sub_eq_add_neg, ← neg_one_smul F (MvPolynomial.X i)]
            exact dependsOnlyOn_add (dependsOnlyOn_C 1 {i})
              (dependsOnlyOn_smul (-1 : F) (dependsOnlyOn_X (Finset.mem_singleton_self i)))
          · simp only [↓reduceIte]
            exact dependsOnlyOn_X (Finset.mem_singleton_self i)
        have hml_i : IsMultilinearMvPoly (if a i then (MvPolynomial.X i : MvPolynomial (Fin n) F)
            else 1 - MvPolynomial.X i) := by
          cases a i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact isMultilinearMvPoly_sub (isMultilinearMvPoly_C 1) (isMultilinearMvPoly_X i)
          · simp only [↓reduceIte]
            exact isMultilinearMvPoly_X i
        have hdisj : Disjoint ({i} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr hi
        exact ⟨dependsOnlyOn_mul hdep_i ih.1,
          isMultilinearMvPoly_mul_of_disjoint hdep_i ih.1 hdisj hml_i ih.2⟩
  exact (hsub Finset.univ).2

/-- `invBoolPoly f` is always multilinear (`IsMultilinearMvPoly`). -/
theorem invBoolPoly_isMultilinear {F : Type} [Field F] {n : Nat} (f : AlgCircuit F n) :
    IsMultilinearMvPoly (invBoolPoly f) := by
  unfold invBoolPoly
  refine isMultilinearMvPoly_finset_sum Finset.univ _ fun a _ => ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  exact isMultilinearMvPoly_smul _ (boolIndicator_isMultilinear a)

private theorem isMultilinear_eq_subsetMono {n : Nat} {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin n) R} (hP : IsMultilinearMvPoly P) {ν : Fin n →₀ Nat}
    (hν : ν ∈ P.support) : ν = subsetMono ν.support := by
  ext i
  rw [subsetMono_apply]
  have hle := hP ν hν i
  by_cases hi : i ∈ ν.support
  · have hnz : ν i ≠ 0 := Finsupp.mem_support_iff.mp hi
    simp only [hi, ↓reduceIte]
    omega
  · have hz : ν i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hi, hz]

private theorem eval_boolVec_eq_sum_powerset {n : Nat} {R : Type} [CommRing R]
    {P : MvPolynomial (Fin n) R} (hP : IsMultilinearMvPoly P) (S : Finset (Fin n)) :
    MvPolynomial.eval (boolVec (F := R) fun i => decide (i ∈ S)) P =
      ∑ T ∈ S.powerset, P.coeff (subsetMono T) := by
  classical
  rw [MvPolynomial.eval_eq]
  have hsub : P.support ⊆ (S.powerset).image subsetMono ∪
      (P.support.filter fun ν => ¬ ν.support ⊆ S) := by
    intro ν hν
    by_cases hνS : ν.support ⊆ S
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ν.support, Finset.mem_powerset.mpr hνS,
        (isMultilinear_eq_subsetMono hP hν).symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hν, hνS⟩)
  rw [Finset.sum_subset hsub (fun ν _ hnot => by
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
  have hdisj : Disjoint (S.powerset.image subsetMono)
      (P.support.filter fun ν => ¬ ν.support ⊆ S) := by
    rw [Finset.disjoint_left]
    intro ν h1 h2
    obtain ⟨T, hTS, rfl⟩ := Finset.mem_image.mp h1
    have hns := (Finset.mem_filter.mp h2).2
    apply hns
    intro i hi
    rw [Finsupp.mem_support_iff, subsetMono_apply] at hi
    by_cases hiT : i ∈ T
    · exact Finset.mem_powerset.mp hTS hiT
    · simp [hiT] at hi
  rw [Finset.sum_union hdisj]
  have hzero : (∑ ν ∈ P.support.filter (fun ν => ¬ ν.support ⊆ S),
      P.coeff ν * ∏ i ∈ ν.support, (boolVec (F := R) fun j => decide (j ∈ S)) i ^ ν i) = 0 := by
    apply Finset.sum_eq_zero
    intro ν hν
    have hns := (Finset.mem_filter.mp hν).2
    obtain ⟨i, hiν, hiS⟩ := Finset.not_subset.mp hns
    have hpow0 : (boolVec (F := R) fun j => decide (j ∈ S)) i ^ ν i = 0 := by
      have hne : ν i ≠ 0 := Finsupp.mem_support_iff.mp hiν
      have hbv : (boolVec (F := R) fun j => decide (j ∈ S)) i = 0 := by simp [boolVec, hiS]
      rw [hbv, zero_pow hne]
    rw [Finset.prod_eq_zero hiν hpow0, mul_zero]
  rw [hzero, add_zero]
  rw [Finset.sum_image (fun T₁ _ T₂ _ h => by
    ext i
    have hi := Finsupp.ext_iff.mp h i
    simp only [subsetMono_apply] at hi
    by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp_all)]
  apply Finset.sum_congr rfl
  intro T hTS
  have hTsub : T ⊆ S := Finset.mem_powerset.mp hTS
  have hprod1 : (∏ i ∈ (subsetMono T).support,
      (boolVec (F := R) fun j => decide (j ∈ S)) i ^ (subsetMono T) i) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [Finsupp.mem_support_iff, subsetMono_apply] at hi
    have hiT : i ∈ T := by by_contra hn; simp [hn] at hi
    have hiS : i ∈ S := hTsub hiT
    have hpow : (subsetMono T) i = 1 := by simp [subsetMono_apply, hiT]
    simp [boolVec, hiS, hpow]
  rw [hprod1, mul_one]

/-- **Uniqueness of Multilinear Polynomials on `{0, 1}^n` (`multilinear_eq_of_eq_on_bool`):**
Two multilinear polynomials `P, Q : MvPolynomial (Fin n) R` over any commutative ring `R` that agree
everywhere on `{0, 1}^n` (`boolVec a`) are identical in `MvPolynomial (Fin n) R`. -/
theorem multilinear_eq_of_eq_on_bool {n : Nat} {R : Type} [CommRing R]
    {P Q : MvPolynomial (Fin n) R} (hP : IsMultilinearMvPoly P) (hQ : IsMultilinearMvPoly Q)
    (hagree : ∀ a : Fin n → Bool,
      MvPolynomial.eval (boolVec (F := R) a) P = MvPolynomial.eval (boolVec (F := R) a) Q) :
    P = Q := by
  classical
  have hcoeff_sub : ∀ (k : Nat) (S : Finset (Fin n)), S.card ≤ k →
      P.coeff (subsetMono S) = Q.coeff (subsetMono S) := by
    intro k
    induction k with
    | zero =>
        intro S hS0
        have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS0)
        subst hS
        have hev := hagree (fun _ => false)
        have ha : (fun i : Fin n => decide (i ∈ (∅ : Finset (Fin n)))) = (fun _ => false) := rfl
        have hP0 := eval_boolVec_eq_sum_powerset hP (∅ : Finset (Fin n))
        have hQ0 := eval_boolVec_eq_sum_powerset hQ (∅ : Finset (Fin n))
        simp only [Finset.powerset_empty, Finset.sum_singleton] at hP0 hQ0
        rw [ha] at hP0 hQ0
        rw [hP0, hQ0] at hev
        exact hev
    | succ k ih =>
        intro S hSk
        have hev := hagree (fun i => decide (i ∈ S))
        rw [eval_boolVec_eq_sum_powerset hP S, eval_boolVec_eq_sum_powerset hQ S] at hev
        have hSmem : S ∈ S.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
        rw [← Finset.add_sum_erase S.powerset _ hSmem,
          ← Finset.add_sum_erase S.powerset _ hSmem] at hev
        have hrest : (∑ T ∈ S.powerset.erase S, P.coeff (subsetMono T)) =
            ∑ T ∈ S.powerset.erase S, Q.coeff (subsetMono T) := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.mem_erase, Finset.mem_powerset] at hT
          have hss : T ⊂ S := lt_of_le_of_ne hT.2 hT.1
          have hcard : T.card < S.card := Finset.card_lt_card hss
          exact ih T (by omega)
        rw [hrest] at hev
        exact add_right_cancel hev
  ext ν
  by_cases h1 : ∀ i : Fin n, ν i ≤ 1
  · have hν : ν = subsetMono ν.support := by
      ext i
      rw [subsetMono_apply]
      have hle := h1 i
      by_cases hi : i ∈ ν.support
      · have hnz : ν i ≠ 0 := Finsupp.mem_support_iff.mp hi
        simp only [hi, ↓reduceIte]
        omega
      · have hz : ν i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [hi, hz]
    rw [hν]
    exact hcoeff_sub ν.support.card ν.support le_rfl
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    have hp0 : P.coeff ν = 0 := by
      by_contra hne
      have := hP ν (MvPolynomial.mem_support_iff.mpr hne) i
      omega
    have hq0 : Q.coeff ν = 0 := by
      by_contra hne
      have := hQ ν (MvPolynomial.mem_support_iff.mpr hne) i
      omega
    rw [hp0, hq0]

private theorem rawMLFormula_toMvPoly_isMultilinear {F : Type} [CommSemiring F] {n : Nat} :
    ∀ raw : RawMLFormula F n, raw.IsSyntacticMultilinear → IsMultilinearMvPoly raw.toMvPoly
  | .const c, _ => isMultilinearMvPoly_C c
  | .var i, _ => isMultilinearMvPoly_X i
  | .smul c a, h => by
      rw [RawMLFormula.toMvPoly_smul, ← MvPolynomial.smul_eq_C_mul]
      exact isMultilinearMvPoly_smul c (rawMLFormula_toMvPoly_isMultilinear a h)
  | .add a b, h =>
      isMultilinearMvPoly_add
        (rawMLFormula_toMvPoly_isMultilinear a h.1)
        (rawMLFormula_toMvPoly_isMultilinear b h.2)
  | .mul a b, h =>
      isMultilinearMvPoly_mul_of_disjoint (RawMLFormula.toMvPoly_dependsOnlyOn a)
        (RawMLFormula.toMvPoly_dependsOnlyOn b) h.2.2
        (rawMLFormula_toMvPoly_isMultilinear a h.1)
        (rawMLFormula_toMvPoly_isMultilinear b h.2.1)

/-- Every `MultilinearFormula` evaluates formally to a multilinear `MvPolynomial`. -/
theorem multilinearFormula_toMvPoly_isMultilinear {F : Type} [CommSemiring F] {n : Nat}
    (Φ : MultilinearFormula F n) : IsMultilinearMvPoly Φ.toMvPoly :=
  rawMLFormula_toMvPoly_isMultilinear Φ.raw Φ.multilinear

private theorem local_mem_foldr_union_iff {α β : Type} [DecidableEq β] (f : α → Finset β) :
    ∀ (xs : List α) (x : β), x ∈ xs.foldr (fun u acc => f u ∪ acc) ∅ ↔ ∃ u ∈ xs, x ∈ f u
  | [], _ => by simp
  | a :: as, x => by
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
        local_mem_foldr_union_iff f as x]

private theorem disjoint_foldr_of_pairwise {α β : Type} [DecidableEq β] (f : α → Finset β) :
    ∀ (u : α) (us : List α),
      ((u :: us).map f).Pairwise Disjoint →
      Disjoint (f u) (us.foldr (fun w acc => f w ∪ acc) ∅) := by
  intro u us hpd
  obtain ⟨hhead, _⟩ := List.pairwise_cons.mp (by simpa only [List.map_cons] using hpd)
  rw [Finset.disjoint_left]
  intro x hxu hxus
  obtain ⟨w, hw, hxw⟩ := (local_mem_foldr_union_iff f us x).mp hxus
  exact Finset.disjoint_left.mp (hhead (f w) (List.mem_map.mpr ⟨w, hw, rfl⟩)) hxu hxw

/-- Every `MultilinAC0Circuit` evaluates formally to a multilinear `MvPolynomial`. -/
theorem multilinAC0Circuit_eval_isMultilinear {F : Type} [CommSemiring F] {N : Nat}
    (C : MultilinAC0Circuit F N) : IsMultilinearMvPoly C.eval := by
  suffices h : ∀ k (g : Fin C.numGates), C.depth g ≤ k → IsMultilinearMvPoly (C.evalGate g) from
    h (C.depth C.output) C.output le_rfl
  intro k
  induction k with
  | zero =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c => rw [C.evalGate_const hg]; exact isMultilinearMvPoly_C c
      | var v => rw [C.evalGate_var hg]; exact isMultilinearMvPoly_X v
      | sum ts =>
          rw [C.evalGate_sum hg]
          rw [hg] at hv
          cases ts with
          | nil => simpa using isMultilinearMvPoly_C (n := N) (0 : F)
          | cons p _ => have := (hv p List.mem_cons_self).1; omega
      | prod c fs =>
          rw [C.evalGate_prod hg]
          rw [hg] at hv
          cases fs with
          | nil => simpa using isMultilinearMvPoly_C (n := N) c
          | cons u _ => have := (hv.2.2 u List.mem_cons_self).1; omega
  | succ k ih =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c => rw [C.evalGate_const hg]; exact isMultilinearMvPoly_C c
      | var v => rw [C.evalGate_var hg]; exact isMultilinearMvPoly_X v
      | sum ts =>
          rw [C.evalGate_sum hg]
          rw [hg] at hv
          refine isMultilinearMvPoly_list_sum _ fun P hP => ?_
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
          rw [← MvPolynomial.smul_eq_C_mul]
          exact isMultilinearMvPoly_smul p.1 (ih p.2 (by have := (hv p hp).1; omega))
      | prod c fs =>
          rw [C.evalGate_prod hg]
          rw [hg] at hv
          rw [← MvPolynomial.smul_eq_C_mul]
          refine isMultilinearMvPoly_smul c ?_
          have haux : ∀ (us : List (Fin C.numGates)),
              (us.map C.vars).Pairwise Disjoint →
              (∀ u ∈ us, C.depth u < C.depth g) →
              DependsOnlyOn (us.map C.evalGate).prod
                (us.foldr (fun u acc => C.vars u ∪ acc) ∅) ∧
              IsMultilinearMvPoly (us.map C.evalGate).prod := by
            intro us hpd hus
            induction us with
            | nil =>
                simp only [List.map_nil, List.prod_nil, List.foldr_nil]
                exact ⟨dependsOnlyOn_C 1 ∅, isMultilinearMvPoly_C 1⟩
            | cons u us ihu =>
                have hpd' := hpd
                obtain ⟨_, huspd⟩ := List.pairwise_cons.mp hpd
                have htail := ihu huspd fun w hw => hus w (List.mem_cons_of_mem u hw)
                have hdisj : Disjoint (C.vars u) (us.foldr (fun w acc => C.vars w ∪ acc) ∅) :=
                  disjoint_foldr_of_pairwise C.vars u us hpd'
                have hdep_u := C.evalGate_dependsOnlyOn u
                have hml_u := ih u (by have := hus u List.mem_cons_self; omega)
                simp only [List.map_cons, List.prod_cons, List.foldr_cons]
                exact ⟨dependsOnlyOn_mul hdep_u htail.1,
                  isMultilinearMvPoly_mul_of_disjoint hdep_u htail.1 hdisj hml_u htail.2⟩
          exact (haux fs hv.2.1 fun u hu => (hv.2.2 u hu).1).2

/-- **AGHT Functional Identity & Sign-Inversion Lemma for `Pos_C` (`aght_functional_lb_pos_c`):**
For any `StaticPosProof F [f] []` over an ordered field `F`:
1. On every Boolean assignment `boolVec a`, `-(g.eval (boolVec a)) * f.eval (boolVec a) ≥ 1`;
2. Whenever `f(boolVec a) > 0`, `g(boolVec a) ≤ -(f(boolVec a))⁻¹ < 0`; whenever `f(boolVec a) < 0`,
   `g(boolVec a) > 0` (`-(f(boolVec a))⁻¹ < g(boolVec a)`), regardless of arbitrary square terms. -/
theorem aght_functional_lb_pos_c {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} {f : AlgCircuit F n} (π : StaticPosProof F [f] []) :
    let g := π.axMults[0]'(by rw [π.axLen]; simp)
    (∀ a : Fin n → Bool,
      (-(g.eval (boolVec a))) * f.eval (boolVec a) =
        1 + (π.sqTerms.map fun t => t.1 * (t.2.eval (boolVec a)) ^ 2).sum +
          (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval (boolVec a)) ^ 2).sum) ∧
    (∀ a : Fin n → Bool, 1 ≤ (-(g.eval (boolVec a))) * f.eval (boolVec a)) ∧
    (∀ a : Fin n → Bool, 0 < f.eval (boolVec a) →
      (f.eval (boolVec a))⁻¹ ≤ -g.eval (boolVec a) ∧ g.eval (boolVec a) < 0) ∧
    (∀ a : Fin n → Bool, f.eval (boolVec a) < 0 → 0 < g.eval (boolVec a)) := by
  intro g
  have heq : ∀ a : Fin n → Bool,
      (-(g.eval (boolVec a))) * f.eval (boolVec a) =
        1 + (π.sqTerms.map fun t => t.1 * (t.2.eval (boolVec a)) ^ 2).sum +
          (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval (boolVec a)) ^ 2).sum := by
    intro a
    have hid := π.identity (RingHom.id F) (boolVec a)
    have hfin1 : List.finRange ([f] : List (AlgCircuit F n)).length = [⟨0, by simp⟩] := by
      simp [List.finRange_succ]
    have hbool : ((List.finRange n).map fun i =>
        (π.boolMults i).evalHom (RingHom.id F) (boolVec a) *
          (boolVec (F := F) a i ^ 2 - boolVec (F := F) a i)).sum = 0 := by
      apply List.sum_eq_zero; intro s hs; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      have hbi : boolVec (F := F) a i ^ 2 - boolVec (F := F) a i = 0 := by
        cases a i <;> simp [boolVec]
      rw [hbi, mul_zero]
    let emptyAxs : List (AlgCircuit F n) := []
    have hineq : (π.ineqSqTerms.map fun u =>
        u.1 * (u.2.1.map fun l =>
          (emptyAxs[l.val]'l.isLt).evalHom (RingHom.id F) (boolVec a)).prod *
          (u.2.2.evalHom (RingHom.id F) (boolVec a)) ^ 2).sum =
        (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval (boolVec a)) ^ 2).sum := by
      congr 1; apply List.map_congr_left; intro u _
      have hnil : u.2.1 = [] := by
        cases h : u.2.1 with
        | nil => rfl
        | cons l _ => exact Fin.elim0 l
      simp [hnil, AlgCircuit.eval]
    rw [hfin1, hbool, add_zero] at hid
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.getElem_cons_zero, RingHom.id_apply] at hid
    dsimp only [emptyAxs] at hineq
    rw [hineq] at hid
    change g.eval (boolVec a) * f.eval (boolVec a) +
        (π.sqTerms.map fun t => t.1 * (t.2.eval (boolVec a)) ^ 2).sum +
        (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval (boolVec a)) ^ 2).sum = -1 at hid
    linarith
  have hge1 : ∀ a : Fin n → Bool, 1 ≤ (-(g.eval (boolVec a))) * f.eval (boolVec a) := by
    intro a
    rw [heq a]
    have hs1 : 0 ≤ (π.sqTerms.map fun t => t.1 * (t.2.eval (boolVec a)) ^ 2).sum := by
      apply List.sum_nonneg; intro s hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact mul_nonneg (π.sqNonneg t ht) (sq_nonneg _)
    have hs2 : 0 ≤ (π.ineqSqTerms.map fun u => u.1 * (u.2.2.eval (boolVec a)) ^ 2).sum := by
      apply List.sum_nonneg; intro s hs; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      exact mul_nonneg (π.ineqSqNonneg u hu) (sq_nonneg _)
    linarith
  refine ⟨heq, hge1, fun a hfpos => ?_, fun a hfneg => ?_⟩
  · have h1 := hge1 a
    have hinv : (f.eval (boolVec a))⁻¹ ≤ -g.eval (boolVec a) := by
      have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hfpos))
      rwa [one_mul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hfpos), mul_one] at this
    have hinvpos : 0 < (f.eval (boolVec a))⁻¹ := inv_pos.mpr hfpos
    exact ⟨hinv, by linarith⟩
  · have h1 := hge1 a
    have hneg : 0 < -f.eval (boolVec a) := neg_pos.mpr hfneg
    have hprod : 0 < g.eval (boolVec a) * (-f.eval (boolVec a)) := by
      have : g.eval (boolVec a) * (-f.eval (boolVec a)) = (-(g.eval (boolVec a))) * f.eval (boolVec a) := by
        ring
      linarith
    exact pos_of_mul_pos_left hprod (le_of_lt hneg)

/-! ## Section 2: Cauchy Nonsingularity & All-Partition Full Rank of Binary Subset-Sum Inverse -/

/-- Full rank and nonzero determinant for Cauchy matrices `(a i + b j)⁻¹` over any field `F`. -/
theorem cauchy_matrix_full_rank {F : Type} [Field F] {N : Nat} (a b : Fin N → F)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i + b j ≠ 0) :
    (cauchyMatrix a b).det ≠ 0 ∧ (cauchyMatrix a b).rank = N :=
  ⟨cauchyMatrix_det_ne_zero a b ha hb hab, cauchyMatrix_rank_eq a b ha hb hab⟩

/-- Canonical `VarOrder (2 * m)` placing `Y` (`|Y| = m`) in the prefix `[0 .. m - 1]` and
`Z` (`|Z| = m`) in the suffix `[m .. 2 * m - 1]`. -/
noncomputable def orderOfBalancedPartition {m : Nat} (Y Z : Finset (Fin (2 * m)))
    (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ) (hY : Y.card = m) (hZ : Z.card = m) :
    VarOrder (2 * m) :=
  let eY : Fin m ≃ ↥Y := (Y.orderIsoOfFin hY).toEquiv
  let eZ : Fin m ≃ ↥Z := (Z.orderIsoOfFin hZ).toEquiv
  let posToVar : Fin (2 * m) → Fin (2 * m) := fun k =>
    if hk : k.val < m then (eY ⟨k.val, hk⟩).1 else (eZ ⟨k.val - m, by omega⟩).1
  let varToPos : Fin (2 * m) → Fin (2 * m) := fun x =>
    if hx : x ∈ Y then ⟨(eY.symm ⟨x, hx⟩).val, by omega⟩
    else
      have hxZ : x ∈ Z := by
        have hmem : x ∈ Y ∪ Z := hcov ▸ Finset.mem_univ x
        exact (Finset.mem_union.mp hmem).resolve_left hx
      ⟨m + (eZ.symm ⟨x, hxZ⟩).val, by omega⟩
  { posToVar := posToVar
    varToPos := varToPos
    left_inv := fun k => by
      dsimp only [posToVar, varToPos]
      by_cases hk : k.val < m
      · have hy : (eY ⟨k.val, hk⟩).1 ∈ Y := (eY ⟨k.val, hk⟩).2
        simp only [hk, ↓reduceDIte, hy]
        apply Fin.ext
        simp only [Subtype.coe_eta, eY.symm_apply_apply]
      · have hz : (eZ ⟨k.val - m, by omega⟩).1 ∈ Z := (eZ ⟨k.val - m, by omega⟩).2
        have hny : (eZ ⟨k.val - m, by omega⟩).1 ∉ Y := Finset.disjoint_right.mp hdisj hz
        simp only [hk, ↓reduceDIte, hny]
        apply Fin.ext
        simp only [Subtype.coe_eta, eZ.symm_apply_apply]
        omega
    right_inv := fun x => by
      dsimp only [posToVar, varToPos]
      by_cases hx : x ∈ Y
      · have hk : (eY.symm ⟨x, hx⟩).val < m := (eY.symm ⟨x, hx⟩).isLt
        simp only [hx, ↓reduceDIte, hk]
        have hfin : (⟨(eY.symm ⟨x, hx⟩).val, hk⟩ : Fin m) = eY.symm ⟨x, hx⟩ := Fin.ext rfl
        rw [hfin, eY.apply_symm_apply]
      · have hnot : ¬ m + (eZ.symm ⟨x, by
            have hmem : x ∈ Y ∪ Z := hcov ▸ Finset.mem_univ x
            exact (Finset.mem_union.mp hmem).resolve_left hx⟩).val < m := by omega
        simp only [hx, ↓reduceDIte, hnot]
        have hfin : (⟨m + (eZ.symm ⟨x, by
            have hmem : x ∈ Y ∪ Z := hcov ▸ Finset.mem_univ x
            exact (Finset.mem_union.mp hmem).resolve_left hx⟩).val - m, by omega⟩ : Fin m) =
            eZ.symm ⟨x, by
              have hmem : x ∈ Y ∪ Z := hcov ▸ Finset.mem_univ x
              exact (Finset.mem_union.mp hmem).resolve_left hx⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, eZ.apply_symm_apply] }

private theorem sum_pow2_bit_div_mod :
    ∀ (k : Nat) (f : Fin k → Bool) (j : Fin k),
      ((∑ i : Fin k, if f i then 2 ^ i.val else 0) / 2 ^ j.val) % 2 =
        if f j then 1 else 0
  | 0, _, j => Fin.elim0 j
  | k + 1, f, j => by
      rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin k, if f i.succ then 2 ^ i.succ.val else 0) =
          2 * ∑ i : Fin k, if f i.succ then 2 ^ i.val else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        split_ifs <;> simp [Nat.pow_succ']
      simp only [Fin.val_zero, Nat.pow_zero, htail]
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one]
        cases f 0 <;> simp [Nat.add_mul_mod_self_left]
      · simp only [Fin.val_succ, Nat.pow_succ']
        rw [← Nat.div_div_eq_div_mul]
        have h01 : (if f 0 then 1 else 0) < 2 := by split_ifs <;> omega
        have hdiv2 : ((if f 0 then 1 else 0) +
            2 * ∑ i : Fin k, if f i.succ then 2 ^ i.val else 0) / 2 =
            ∑ i : Fin k, if f i.succ then 2 ^ i.val else 0 := by
          rw [Nat.add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h01, Nat.add_zero]
        rw [hdiv2]
        exact sum_pow2_bit_div_mod k (fun i => f i.succ) j'

private theorem finPow2_bitMem_injective :
    ∀ (m : Nat) {a b : Fin (2 ^ m)},
      (∀ i : Fin m, bitMem m i a = bitMem m i b) → a = b
  | 0, a, b, _ => by apply Fin.ext; omega
  | m + 1, a, b, h => by
      have h0 := h 0
      simp only [bitMem, Fin.val_zero, Nat.pow_zero, Nat.div_one, decide_eq_decide] at h0
      have hmod : a.val % 2 = b.val % 2 := by
        have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := Nat.mod_two_eq_zero_or_one a.val
        have hb2 : b.val % 2 = 0 ∨ b.val % 2 = 1 := Nat.mod_two_eq_zero_or_one b.val
        omega
      let a' : Fin (2 ^ m) := ⟨a.val / 2, by
        have ha : a.val < 2 * 2 ^ m := by rw [← Nat.pow_succ']; exact a.isLt
        omega⟩
      let b' : Fin (2 ^ m) := ⟨b.val / 2, by
        have hb : b.val < 2 * 2 ^ m := by rw [← Nat.pow_succ']; exact b.isLt
        omega⟩
      have htail : a' = b' := finPow2_bitMem_injective m fun j => by
        have hj := h j.succ
        simp only [bitMem, Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hj ⊢
        exact hj
      have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val htail
      apply Fin.ext
      omega

private noncomputable def finPow2EquivBool (m : Nat) : Fin (2 ^ m) ≃ (Fin m → Bool) where
  toFun a i := bitMem m i a
  invFun f :=
    ⟨∑ i : Fin m, if f i then 2 ^ i.val else 0, by
      have hsum : (∑ i : Fin m, if f i then 2 ^ i.val else 0) ≤ ∑ i : Fin m, 2 ^ i.val :=
        Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
      have hpow : ∀ k : Nat, (∑ i : Fin k, 2 ^ i.val) + 1 = 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [Fin.sum_univ_succ]
            have htail : (∑ i : Fin k, 2 ^ i.succ.val) = 2 * ∑ i : Fin k, 2 ^ i.val := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
              simp [Nat.pow_succ']
            simp only [Fin.val_zero, Nat.pow_zero, htail, Nat.pow_succ']
            omega
      have := hpow m; omega⟩
  left_inv a := by
    apply finPow2_bitMem_injective m
    intro i
    change decide ((∑ j : Fin m, if bitMem m j a then 2 ^ j.val else 0) / 2 ^ i.val % 2 = 1) =
      bitMem m i a
    rw [sum_pow2_bit_div_mod m (fun j => bitMem m j a) i]
    cases bitMem m i a <;> decide
  right_inv f := by
    funext j
    dsimp only [bitMem]
    rw [sum_pow2_bit_div_mod m f j]
    cases f j <;> simp

private noncomputable def subsetEquivBoolFun {N m : Nat} {W : Finset (Fin N)}
    (e : Fin m ≃ ↥W) : ↥(W.powerset) ≃ (Fin m → Bool) where
  toFun S k := decide ((e k).1 ∈ S.1)
  invFun f := ⟨(Finset.univ.filter fun k => f k).image (fun k => (e k).1),
    Finset.mem_powerset.mpr fun x hx => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e k).2⟩
  left_inv S := by
    apply Subtype.ext; ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hx
      have hxW : x ∈ W := Finset.mem_powerset.mp S.2 hx
      refine ⟨e.symm ⟨x, hxW⟩, ?_, ?_⟩
      · simp only [Equiv.apply_symm_apply]; exact hx
      · simp
  right_inv f := by
    funext k
    dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k', hk', heq⟩
      have hsub : e k' = e k := Subtype.ext heq
      have hkk' : k' = k := e.injective hsub
      subst hkk'; exact hk'
    · intro hk; exact ⟨k, hk, rfl⟩

private theorem maskSubset_eq_true_iff {m : Nat} (A S : Fin (2 ^ m)) :
    maskSubset m A S = true ↔ ∀ i : Fin m, bitMem m i A = true → bitMem m i S = true := by
  unfold maskSubset
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := h i (List.mem_finRange i)
    simp [hi] at this
    exact this
  · intro h i _
    cases ha : bitMem m i A
    · simp
    · simp [h i ha]

private theorem subsetEquivBoolFun_mem_iff {N m : Nat} {W : Finset (Fin N)}
    (e : Fin m ≃ ↥W) (b : Fin m → Bool) (k : Fin m) :
    (e k).1 ∈ ((subsetEquivBoolFun e).symm b).1 ↔ b k = true := by
  change (e k).1 ∈ (Finset.univ.filter fun j => b j).image (fun j => (e j).1) ↔ b k = true
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, heq⟩
    have hj' : j = k := e.injective (Subtype.ext heq)
    subst hj'; exact hj
  · intro hk; exact ⟨k, hk, rfl⟩

private theorem subsetEquivBoolFun_subset_iff {N m : Nat} {W : Finset (Fin N)}
    (e : Fin m ≃ ↥W) (b₁ b₂ : Fin m → Bool) :
    ((subsetEquivBoolFun e).symm b₁).1 ⊆ ((subsetEquivBoolFun e).symm b₂).1 ↔
      ∀ k : Fin m, b₁ k = true → b₂ k = true := by
  constructor
  · intro hsub k hk
    have hmem : (e k).1 ∈ ((subsetEquivBoolFun e).symm b₁).1 :=
      (subsetEquivBoolFun_mem_iff e b₁ k).mpr hk
    exact (subsetEquivBoolFun_mem_iff e b₂ k).mp (hsub hmem)
  · intro h x hx
    change x ∈ (Finset.univ.filter fun j => b₁ j).image (fun j => (e j).1) at hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact (subsetEquivBoolFun_mem_iff e b₂ k).mpr (h k hk)

private theorem orderOfBalancedPartition_varToPos_Y {m : Nat} {Y Z : Finset (Fin (2 * m))}
    (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ) (hY : Y.card = m) (hZ : Z.card = m)
    {i : Fin (2 * m)} (hiY : i ∈ Y) :
    (orderOfBalancedPartition Y Z hdisj hcov hY hZ).varToPos i =
      ⟨((Y.orderIsoOfFin hY).toEquiv.symm ⟨i, hiY⟩).val,
        Nat.lt_trans ((Y.orderIsoOfFin hY).toEquiv.symm ⟨i, hiY⟩).isLt
          (by have := ((Y.orderIsoOfFin hY).toEquiv.symm ⟨i, hiY⟩).isLt; omega)⟩ := by
  simp [orderOfBalancedPartition, hiY]

private theorem orderOfBalancedPartition_varToPos_Z {m : Nat} {Y Z : Finset (Fin (2 * m))}
    (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ) (hY : Y.card = m) (hZ : Z.card = m)
    {i : Fin (2 * m)} (hiY : i ∉ Y) (hiZ : i ∈ Z) :
    (orderOfBalancedPartition Y Z hdisj hcov hY hZ).varToPos i =
      ⟨m + ((Z.orderIsoOfFin hZ).toEquiv.symm ⟨i, hiZ⟩).val, by
        have hlt := ((Z.orderIsoOfFin hZ).toEquiv.symm ⟨i, hiZ⟩).isLt
        omega⟩ := by
  simp [orderOfBalancedPartition, hiY]

private theorem combineSplitAssign_orderOfBalancedPartition {m : Nat} {F : Type} [Zero F] [One F]
    {Y Z : Finset (Fin (2 * m))} (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ)
    (hY : Y.card = m) (hZ : Z.card = m) (u v : Fin (2 ^ m)) :
    let σ := orderOfBalancedPartition Y Z hdisj hcov hY hZ
    let eY : Fin m ≃ ↥Y := (Y.orderIsoOfFin hY).toEquiv
    let eZ : Fin m ≃ ↥Z := (Z.orderIsoOfFin hZ).toEquiv
    let eRow : Fin (2 ^ m) ≃ ↥(Y.powerset) := (finPow2EquivBool m).trans (subsetEquivBoolFun eY).symm
    let eCol : Fin (2 ^ m) ≃ ↥(Z.powerset) := (finPow2EquivBool m).trans (subsetEquivBoolFun eZ).symm
    let hcast : 2 ^ (2 * m - m) = 2 ^ m := congrArg (2 ^ ·) (by omega)
    let eSuffix : Fin (2 ^ (2 * m - m)) ≃ Fin (2 ^ m) := finCongr hcast
    combineSplitAssign (F := F) σ u (eSuffix.symm v) =
      boolVec (F := F) (fun i => decide (i ∈ (eRow u).1 ∪ (eCol v).1)) := by
  intro σ eY eZ eRow eCol hcast eSuffix
  funext i
  dsimp only [combineSplitAssign, boolVec]
  by_cases hiY : i ∈ Y
  · let k : Fin m := eY.symm ⟨i, hiY⟩
    have hk_lt : k.val < m := k.isLt
    rw [orderOfBalancedPartition_varToPos_Y hdisj hcov hY hZ hiY]
    have hlt : (⟨k.val, Nat.lt_trans hk_lt (by omega)⟩ : Fin (2 * m)).val < m := hk_lt
    change (if (⟨k.val, Nat.lt_trans hk_lt (by omega)⟩ : Fin (2 * m)).val < m then
        if (u.val / 2 ^ (⟨k.val, Nat.lt_trans hk_lt (by omega)⟩ : Fin (2 * m)).val) % 2 = 1 then
          (1 : F) else 0
      else _) = if decide (i ∈ (eRow u).1 ∪ (eCol v).1) = true then 1 else 0
    simp only [hlt, ↓reduceIte]
    have hi_eq : i = (eY k).1 := (congrArg Subtype.val (eY.apply_symm_apply ⟨i, hiY⟩)).symm
    have hnotinZ : i ∉ (eCol v).1 := fun hmem =>
      Finset.disjoint_left.mp hdisj hiY (Finset.mem_powerset.mp (eCol v).2 hmem)
    have hmem_iff : i ∈ (eRow u).1 ↔ bitMem m k u = true := by
      rw [hi_eq]
      exact subsetEquivBoolFun_mem_iff eY (finPow2EquivBool m u) k
    have hbit_iff : (u.val / 2 ^ k.val) % 2 = 1 ↔ i ∈ (eRow u).1 ∪ (eCol v).1 := by
      rw [Finset.mem_union, hmem_iff]
      simp [hnotinZ, bitMem]
    by_cases hu : (u.val / 2 ^ k.val) % 2 = 1
    · have hu' : i ∈ (eRow u).1 ∪ (eCol v).1 := hbit_iff.mp hu
      simp [hu, hu']
    · have hu' : i ∉ (eRow u).1 ∪ (eCol v).1 := fun hm => hu (hbit_iff.mpr hm)
      simp [hu, hu']
  · have hiZ : i ∈ Z := (Finset.mem_union.mp (hcov ▸ Finset.mem_univ i)).resolve_left hiY
    let k : Fin m := eZ.symm ⟨i, hiZ⟩
    have hk_lt : k.val < m := k.isLt
    rw [orderOfBalancedPartition_varToPos_Z hdisj hcov hY hZ hiY hiZ]
    have hnot : ¬ (⟨m + k.val, by omega⟩ : Fin (2 * m)).val < m := by
      dsimp; omega
    change (if (⟨m + k.val, by omega⟩ : Fin (2 * m)).val < m then _ else
      if ((eSuffix.symm v).val / 2 ^ ((⟨m + k.val, by omega⟩ : Fin (2 * m)).val - m)) % 2 = 1 then
        (1 : F) else 0) = if decide (i ∈ (eRow u).1 ∪ (eCol v).1) = true then 1 else 0
    simp only [hnot, ↓reduceIte]
    have hi_eq : i = (eZ k).1 := (congrArg Subtype.val (eZ.apply_symm_apply ⟨i, hiZ⟩)).symm
    have hnotinY : i ∉ (eRow u).1 := fun hmem =>
      hiY (Finset.mem_powerset.mp (eRow u).2 hmem)
    have hmem_iff : i ∈ (eCol v).1 ↔ bitMem m k v = true := by
      rw [hi_eq]
      exact subsetEquivBoolFun_mem_iff eZ (finPow2EquivBool m v) k
    have hsub_val : (m + k.val) - m = k.val := by omega
    have hv_val : (eSuffix.symm v).val = v.val := rfl
    have hbit_iff : (v.val / 2 ^ k.val) % 2 = 1 ↔ i ∈ (eRow u).1 ∪ (eCol v).1 := by
      rw [Finset.mem_union, hmem_iff]
      simp [hnotinY, bitMem]
    simp only [hv_val, hsub_val]
    by_cases hv : (v.val / 2 ^ k.val) % 2 = 1
    · have hv' : i ∈ (eRow u).1 ∪ (eCol v).1 := hbit_iff.mp hv
      simp [hv, hv']
    · have hv' : i ∉ (eRow u).1 ∪ (eCol v).1 := fun hm => hv (hbit_iff.mpr hm)
      simp [hv, hv']

/-- **Exact Partition-Matrix vs. Evaluation-Matrix Rank Equivalence
(`partMatrix_rank_eq_evalMatrix_rank`):**
For every multilinear polynomial `P : MvPolynomial (Fin (2 * m)) F` over any field `F` and every
balanced bipartition `(Y, Z)` (`|Y| = |Z| = m`), the partial-derivative matrix rank
`(partMatrix Y Z P).rank` equals the evaluation-matrix rank `(evalMatrix σ (t := m) P).rank` under
`σ := orderOfBalancedPartition Y Z ...`, via the invertible Möbius–Zeta congruence
`evalMatrix = zetaMat * D * zetaMatᵀ`. -/
theorem partMatrix_rank_eq_evalMatrix_rank {m : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin (2 * m))} (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ)
    (hY : Y.card = m) (hZ : Z.card = m)
    {P : MvPolynomial (Fin (2 * m)) F} (hP : IsMultilinearMvPoly P) :
    (partMatrix Y Z P).rank =
      (evalMatrix (orderOfBalancedPartition Y Z hdisj hcov hY hZ) (t := m) P).rank := by
  classical
  let σ := orderOfBalancedPartition Y Z hdisj hcov hY hZ
  let eY : Fin m ≃ ↥Y := (Y.orderIsoOfFin hY).toEquiv
  let eZ : Fin m ≃ ↥Z := (Z.orderIsoOfFin hZ).toEquiv
  let eRow : Fin (2 ^ m) ≃ ↥(Y.powerset) := (finPow2EquivBool m).trans (subsetEquivBoolFun eY).symm
  let eCol : Fin (2 ^ m) ≃ ↥(Z.powerset) := (finPow2EquivBool m).trans (subsetEquivBoolFun eZ).symm
  let D : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F := (partMatrix Y Z P).submatrix eRow eCol
  let hcast : 2 ^ (2 * m - m) = 2 ^ m := congrArg (2 ^ ·) (by omega)
  let eSuffix : Fin (2 ^ (2 * m - m)) ≃ Fin (2 ^ m) := finCongr hcast
  let E := (evalMatrix σ (t := m) P).submatrix (Equiv.refl (Fin (2 ^ m))) eSuffix.symm
  have hEq : E = zetaMat m F * D * (zetaMat m F)ᵀ := by
    ext u v
    dsimp only [E, Matrix.submatrix_apply, Equiv.refl_apply, evalMatrix, Matrix.of_apply]
    rw [combineSplitAssign_orderOfBalancedPartition hdisj hcov hY hZ u v,
      eval_boolVec_eq_sum_powerset hP ((eRow u).1 ∪ (eCol v).1)]
    have hmask_row : ∀ A : Fin (2 ^ m), maskSubset m A u = true ↔ (eRow A).1 ⊆ (eRow u).1 :=
      fun A => (maskSubset_eq_true_iff A u).trans (subsetEquivBoolFun_subset_iff eY _ _).symm
    have hmask_col : ∀ B : Fin (2 ^ m), maskSubset m B v = true ↔ (eCol B).1 ⊆ (eCol v).1 :=
      fun B => (maskSubset_eq_true_iff B v).trans (subsetEquivBoolFun_subset_iff eZ _ _).symm
    have hrhs : (zetaMat m F * D * (zetaMat m F)ᵀ) u v =
        ∑ p : Fin (2 ^ m) × Fin (2 ^ m),
          if (eRow p.1).1 ⊆ (eRow u).1 ∧ (eCol p.2).1 ⊆ (eCol v).1 then
            P.coeff (subsetMono ((eRow p.1).1 ∪ (eCol p.2).1))
          else 0 := by
      have h1 : (zetaMat m F * D * (zetaMat m F)ᵀ) u v =
          ∑ B : Fin (2 ^ m), ∑ A : Fin (2 ^ m),
            if (eRow A).1 ⊆ (eRow u).1 ∧ (eCol B).1 ⊆ (eCol v).1 then
              P.coeff (subsetMono ((eRow A).1 ∪ (eCol B).1))
            else 0 := by
        simp only [Matrix.mul_apply, zetaMat, Matrix.of_apply, Matrix.transpose_apply, D,
          Matrix.submatrix_apply, partMatrix]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases hA : maskSubset m A u = true <;> by_cases hB : maskSubset m B v = true
        · have hA' := (hmask_row A).mp hA
          have hB' := (hmask_col B).mp hB
          simp [hA, hB, hA', hB']
        · have hB' : ¬ (eCol B).1 ⊆ (eCol v).1 := fun h => hB ((hmask_col B).mpr h)
          simp [hA, hB, hB']
        · have hA' : ¬ (eRow A).1 ⊆ (eRow u).1 := fun h => hA ((hmask_row A).mpr h)
          simp [hA, hB, hA']
        · have hA' : ¬ (eRow A).1 ⊆ (eRow u).1 := fun h => hA ((hmask_row A).mpr h)
          simp [hA, hB, hA']
      rw [h1, Finset.sum_comm]
      exact (Fintype.sum_prod_type (fun p : Fin (2 ^ m) × Fin (2 ^ m) =>
        if (eRow p.1).1 ⊆ (eRow u).1 ∧ (eCol p.2).1 ⊆ (eCol v).1 then
          P.coeff (subsetMono ((eRow p.1).1 ∪ (eCol p.2).1))
        else 0)).symm
    rw [hrhs]
    let S₀ := (eRow u).1
    let T₀ := (eCol v).1
    have hS₀Y : S₀ ⊆ Y := Finset.mem_powerset.mp (eRow u).2
    have hT₀Z : T₀ ⊆ Z := Finset.mem_powerset.mp (eCol v).2
    have hrhs' : (∑ p : Fin (2 ^ m) × Fin (2 ^ m),
        if (eRow p.1).1 ⊆ S₀ ∧ (eCol p.2).1 ⊆ T₀ then
          P.coeff (subsetMono ((eRow p.1).1 ∪ (eCol p.2).1))
        else 0) =
        ∑ S ∈ S₀.powerset, ∑ T ∈ T₀.powerset, P.coeff (subsetMono (S ∪ T)) := by
      have h_eq0 : (∑ p : Fin (2 ^ m) × Fin (2 ^ m),
          if (eRow p.1).1 ⊆ S₀ ∧ (eCol p.2).1 ⊆ T₀ then
            P.coeff (subsetMono ((eRow p.1).1 ∪ (eCol p.2).1))
          else 0) =
          ∑ x : ↥(Y.powerset) × ↥(Z.powerset),
            if x.1.1 ⊆ S₀ ∧ x.2.1 ⊆ T₀ then P.coeff (subsetMono (x.1.1 ∪ x.2.1)) else 0 :=
        Fintype.sum_equiv (Equiv.prodCongr eRow eCol)
          (fun p : Fin (2 ^ m) × Fin (2 ^ m) =>
            if (eRow p.1).1 ⊆ S₀ ∧ (eCol p.2).1 ⊆ T₀ then
              P.coeff (subsetMono ((eRow p.1).1 ∪ (eCol p.2).1))
            else 0)
          (fun x : ↥(Y.powerset) × ↥(Z.powerset) =>
            if x.1.1 ⊆ S₀ ∧ x.2.1 ⊆ T₀ then P.coeff (subsetMono (x.1.1 ∪ x.2.1)) else 0)
          (fun _ => rfl)
      rw [h_eq0]
      have h_eq : (∑ x : ↥(Y.powerset) × ↥(Z.powerset),
          if x.1.1 ⊆ S₀ ∧ x.2.1 ⊆ T₀ then P.coeff (subsetMono (x.1.1 ∪ x.2.1)) else 0) =
          ∑ S ∈ Y.powerset, ∑ T ∈ Z.powerset,
            if S ⊆ S₀ ∧ T ⊆ T₀ then P.coeff (subsetMono (S ∪ T)) else 0 := by
        rw [Fintype.sum_prod_type]
        rw [← Finset.sum_coe_sort Y.powerset]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_coe_sort Z.powerset]
      rw [h_eq]
      have hsub1 : S₀.powerset ⊆ Y.powerset := Finset.powerset_mono.mpr hS₀Y
      have hsub2 : T₀.powerset ⊆ Z.powerset := Finset.powerset_mono.mpr hT₀Z
      rw [← Finset.sum_subset hsub1]
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hSS : S ⊆ S₀ := Finset.mem_powerset.mp hS
        rw [← Finset.sum_subset hsub2]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have hTT : T ⊆ T₀ := Finset.mem_powerset.mp hT
          simp [hSS, hTT]
        · intro T _ hT
          have hnT : ¬ T ⊆ T₀ := fun h => hT (Finset.mem_powerset.mpr h)
          simp [hnT]
      · intro S _ hS
        have hnS : ¬ S ⊆ S₀ := fun h => hS (Finset.mem_powerset.mpr h)
        refine Finset.sum_eq_zero fun T _ => ?_
        simp [hnS]
    rw [hrhs']
    let eST : ↥(S₀.powerset) × ↥(T₀.powerset) ≃ ↥((S₀ ∪ T₀).powerset) :=
      { toFun p := ⟨p.1.1 ∪ p.2.1,
          Finset.mem_powerset.mpr (Finset.union_subset_union
            (Finset.mem_powerset.mp p.1.2) (Finset.mem_powerset.mp p.2.2))⟩
        invFun W :=
          ⟨⟨W.1 ∩ Y, Finset.mem_powerset.mpr fun x hx => by
            obtain ⟨hxW, hxY⟩ := Finset.mem_inter.mp hx
            have hxu := Finset.mem_powerset.mp W.2 hxW
            rcases Finset.mem_union.mp hxu with hxS | hxT
            · exact hxS
            · exact False.elim (Finset.disjoint_left.mp hdisj hxY (hT₀Z hxT))⟩,
           ⟨W.1 ∩ Z, Finset.mem_powerset.mpr fun x hx => by
            obtain ⟨hxW, hxZ⟩ := Finset.mem_inter.mp hx
            have hxu := Finset.mem_powerset.mp W.2 hxW
            rcases Finset.mem_union.mp hxu with hxS | hxT
            · exact False.elim (Finset.disjoint_left.mp hdisj (hS₀Y hxS) hxZ)
            · exact hxT⟩⟩
        left_inv p := by
          apply Prod.ext <;> apply Subtype.ext <;> ext x
          · have hp1Y : p.1.1 ⊆ Y := (Finset.mem_powerset.mp p.1.2).trans hS₀Y
            have hp2Z : p.2.1 ⊆ Z := (Finset.mem_powerset.mp p.2.2).trans hT₀Z
            simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hxY⟩ => h.resolve_right fun hx2 =>
              Finset.disjoint_left.mp hdisj hxY (hp2Z hx2), fun hx1 => ⟨Or.inl hx1, hp1Y hx1⟩⟩
          · have hp1Y : p.1.1 ⊆ Y := (Finset.mem_powerset.mp p.1.2).trans hS₀Y
            have hp2Z : p.2.1 ⊆ Z := (Finset.mem_powerset.mp p.2.2).trans hT₀Z
            simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hxZ⟩ => h.resolve_left fun hx1 =>
              Finset.disjoint_left.mp hdisj (hp1Y hx1) hxZ, fun hx2 => ⟨Or.inr hx2, hp2Z hx2⟩⟩
        right_inv W := by
          apply Subtype.ext; ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x) with hxY | hxZ
            · exact Or.inl ⟨hx, hxY⟩
            · exact Or.inr ⟨hx, hxZ⟩ }
    have hsum_lhs : (∑ W ∈ (S₀ ∪ T₀).powerset, P.coeff (subsetMono W)) =
        ∑ W : ↥((S₀ ∪ T₀).powerset), P.coeff (subsetMono W.1) := (Finset.sum_coe_sort _ _).symm
    have hsum_rhs : (∑ S ∈ S₀.powerset, ∑ T ∈ T₀.powerset, P.coeff (subsetMono (S ∪ T))) =
        ∑ p : ↥(S₀.powerset) × ↥(T₀.powerset), P.coeff (subsetMono (p.1.1 ∪ p.2.1)) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort S₀.powerset]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_coe_sort T₀.powerset]
    rw [hsum_lhs, hsum_rhs, ← Fintype.sum_equiv eST
      (fun p : ↥(S₀.powerset) × ↥(T₀.powerset) => P.coeff (subsetMono (p.1.1 ∪ p.2.1)))
      (fun W : ↥((S₀ ∪ T₀).powerset) => P.coeff (subsetMono W.1)) (fun _ => rfl)]
  have hD_rank : D.rank = (partMatrix Y Z P).rank :=
    matrix_rank_submatrix_equiv (partMatrix Y Z P) eRow eCol
  have hE_rank : E.rank = (evalMatrix σ (t := m) P).rank :=
    matrix_rank_submatrix_equiv (evalMatrix σ (t := m) P) (Equiv.refl (Fin (2 ^ m))) eSuffix.symm
  rw [← hE_rank, ← hD_rank, hEq, rank_zeta_congruence D]

private theorem sum_range_pow2_lt (k : Nat) : ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ']
      omega

private theorem finset_pow2_sum_injective :
    ∀ (k : Nat) {T₁ T₂ : Finset Nat},
      T₁ ⊆ Finset.range k → T₂ ⊆ Finset.range k →
      (∑ i ∈ T₁, 2 ^ i) = ∑ i ∈ T₂, 2 ^ i → T₁ = T₂
  | 0, T₁, T₂, h1, h2, _ => by
      have ht1 : T₁ = ∅ := Finset.subset_empty.mp (by simpa using h1)
      have ht2 : T₂ = ∅ := Finset.subset_empty.mp (by simpa using h2)
      rw [ht1, ht2]
  | k + 1, T₁, T₂, h1, h2, hsum => by
      have hsub_lt : ∀ T : Finset Nat, T ⊆ Finset.range (k + 1) →
          T.erase k ⊆ Finset.range k := fun T hT i hi => by
        obtain ⟨hne, hiT⟩ := Finset.mem_erase.mp hi
        have hir := Finset.mem_range.mp (hT hiT)
        exact Finset.mem_range.mpr (by omega)
      have hsum_erase_lt : ∀ T : Finset Nat, T ⊆ Finset.range (k + 1) →
          ∑ i ∈ T.erase k, 2 ^ i < 2 ^ k := fun T hT =>
        lt_of_le_of_lt
          (Finset.sum_le_sum_of_subset (hsub_lt T hT)) (sum_range_pow2_lt k)
      by_cases hk1 : k ∈ T₁ <;> by_cases hk2 : k ∈ T₂
      · rw [← Finset.add_sum_erase T₁ _ hk1, ← Finset.add_sum_erase T₂ _ hk2] at hsum
        have heq := finset_pow2_sum_injective k (hsub_lt T₁ h1) (hsub_lt T₂ h2) (by omega)
        rw [← Finset.insert_erase hk1, ← Finset.insert_erase hk2, heq]
      · exfalso
        have hl : 2 ^ k ≤ ∑ i ∈ T₁, 2 ^ i := by
          rw [← Finset.add_sum_erase T₁ _ hk1]; omega
        have hr : ∑ i ∈ T₂, 2 ^ i < 2 ^ k := by
          have : T₂.erase k = T₂ := Finset.erase_eq_of_notMem hk2
          rw [← this]; exact hsum_erase_lt T₂ h2
        omega
      · exfalso
        have hr : 2 ^ k ≤ ∑ i ∈ T₂, 2 ^ i := by
          rw [← Finset.add_sum_erase T₂ _ hk2]; omega
        have hl : ∑ i ∈ T₁, 2 ^ i < 2 ^ k := by
          have : T₁.erase k = T₁ := Finset.erase_eq_of_notMem hk1
          rw [← this]; exact hsum_erase_lt T₁ h1
        omega
      · exact finset_pow2_sum_injective k
          (by rw [← Finset.erase_eq_of_notMem hk1]; exact hsub_lt T₁ h1)
          (by rw [← Finset.erase_eq_of_notMem hk2]; exact hsub_lt T₂ h2) hsum

private theorem subset_pow2_rat_inj_on_pos {N m : Nat} (pos : Fin m → Fin N)
    (hpos : Function.Injective pos) (f g : Fin m → Bool)
    (h : (∑ k : Fin m, (2 : ℚ) ^ (pos k).val * (if f k then 1 else 0)) =
      ∑ k : Fin m, (2 : ℚ) ^ (pos k).val * (if g k then 1 else 0)) : f = g := by
  let imgNat (b : Fin m → Bool) : Finset Nat :=
    (Finset.univ.filter fun k => b k).image fun k => (pos k).val
  have hcast : ∀ b : Fin m → Bool,
      ((∑ k : Fin m, if b k then 2 ^ (pos k).val else 0 : Nat) : ℚ) =
        ∑ k : Fin m, (2 : ℚ) ^ (pos k).val * (if b k then 1 else 0) := fun b => by
    push_cast; simp [mul_ite]
  have hnat : (∑ k : Fin m, if f k then 2 ^ (pos k).val else 0) =
      ∑ k : Fin m, if g k then 2 ^ (pos k).val else 0 :=
    Nat.cast_injective ((hcast f).trans (h.trans (hcast g).symm))
  have himg_sum : ∀ b : Fin m → Bool,
      (∑ k : Fin m, if b k then 2 ^ (pos k).val else 0) = ∑ i ∈ imgNat b, 2 ^ i := fun b => by
    dsimp only [imgNat]
    rw [Finset.sum_image (fun a _ b' _ hab => hpos (Fin.ext hab)), Finset.sum_filter]
  have himg_sub : ∀ b : Fin m → Bool, imgNat b ⊆ Finset.range N := fun b i hi => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (pos k).isLt
  have himg_eq : imgNat f = imgNat g :=
    finset_pow2_sum_injective N (himg_sub f) (himg_sub g)
      ((himg_sum f).symm.trans (hnat.trans (himg_sum g)))
  funext k
  have hiff : f k = true ↔ g k = true := by
    have hk_mem : ∀ b : Fin m → Bool, (pos k).val ∈ imgNat b ↔ b k = true := fun b => by
      simp only [imgNat, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k', hk', heq⟩ => (hpos (Fin.ext heq)) ▸ hk', fun hk => ⟨k, hk, rfl⟩⟩
    rw [← hk_mem f, himg_eq, hk_mem g]
  cases hf : f k <;> cases hg : g k <;> simp_all

private theorem eval₂_C_X_eq_self {n : Nat} {F : Type} [CommSemiring F]
    (P : MvPolynomial (Fin n) F) : MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X P = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- **All-Partition Full Cauchy Rank of Binary Subset-Sum Inverse
(`binary_subset_sum_inv_full_eval_rank`):**
Over `ℚ`, for every `m : Nat` and every balanced bipartition `(Y, Z)` (`|Y| = |Z| = m`), the
multilinear inverse polynomial `P := invBoolPoly (binarySubsetSumAxiom ℚ (2 * m))` has exact full
evaluation-matrix rank `2 ^ m`, exact full partial-derivative matrix rank `2 ^ m`, and therefore
satisfies `HasAllPartitionFullRank id some (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))`. -/
theorem binary_subset_sum_inv_full_eval_rank (m : Nat) :
    (∀ (Y Z : Finset (Fin (2 * m))) (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ)
      (hY : Y.card = m) (hZ : Z.card = m),
      (evalMatrix (orderOfBalancedPartition Y Z hdisj hcov hY hZ) (t := m)
        (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).rank = 2 ^ m ∧
      (partMatrix Y Z (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).rank = 2 ^ m) ∧
    HasAllPartitionFullRank (id : Fin (2 * m) → Fin (2 * m)) some
      (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m))) := by
  have hpart : ∀ {Y Z : Finset (Fin (2 * m))} (hdisj : Disjoint Y Z)
      (hcov : Y ∪ Z = Finset.univ) (hY : Y.card = m) (hZ : Z.card = m),
      (evalMatrix (orderOfBalancedPartition Y Z hdisj hcov hY hZ) (t := m)
        (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).rank = 2 ^ m ∧
      (partMatrix Y Z (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).rank = 2 ^ m := by
    intro Y Z hdisj hcov hY hZ
    classical
    let σ := orderOfBalancedPartition Y Z hdisj hcov hY hZ
    let eY : Fin m ≃ ↥Y := (Y.orderIsoOfFin hY).toEquiv
    let eZ : Fin m ≃ ↥Z := (Z.orderIsoOfFin hZ).toEquiv
    let eRow : Fin (2 ^ m) ≃ ↥(Y.powerset) :=
      (finPow2EquivBool m).trans (subsetEquivBoolFun eY).symm
    let eCol : Fin (2 ^ m) ≃ ↥(Z.powerset) :=
      (finPow2EquivBool m).trans (subsetEquivBoolFun eZ).symm
    let hcast : 2 ^ (2 * m - m) = 2 ^ m := congrArg (2 ^ ·) (by omega)
    let eSuffix : Fin (2 ^ (2 * m - m)) ≃ Fin (2 ^ m) := finCongr hcast
    let E := (evalMatrix σ (t := m)
      (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).submatrix
        (Equiv.refl (Fin (2 ^ m))) eSuffix.symm
    let a : Fin (2 ^ m) → ℚ := fun u =>
      (1 / 2 : ℚ) + ∑ k : Fin m, (2 : ℚ) ^ (eY k).1.val * (if bitMem m k u then 1 else 0)
    let b : Fin (2 ^ m) → ℚ := fun v =>
      (1 / 2 : ℚ) + ∑ k : Fin m, (2 : ℚ) ^ (eZ k).1.val * (if bitMem m k v then 1 else 0)
    have hE_cauchy : E = cauchyMatrix a b := by
      ext u v
      dsimp only [E, cauchyMatrix, Matrix.submatrix_apply, Equiv.refl_apply, evalMatrix,
        Matrix.of_apply]
      rw [combineSplitAssign_orderOfBalancedPartition hdisj hcov hY hZ u v,
        invBoolPoly_eval_boolVec]
      change ((binarySubsetSumAxiom ℚ (2 * m)).evalHom (RingHom.id ℚ)
        (boolVec (F := ℚ) fun i => decide (i ∈ (eRow u).1 ∪ (eCol v).1)))⁻¹ = (a u + b v)⁻¹
      rw [binarySubsetSumAxiom_evalHom]
      have hsplit : (∑ i : Fin (2 * m), (2 : ℚ) ^ i.val *
          boolVec (F := ℚ) (fun j => decide (j ∈ (eRow u).1 ∪ (eCol v).1)) i) =
          (∑ i ∈ Y, (2 : ℚ) ^ i.val *
            boolVec (F := ℚ) (fun j => decide (j ∈ (eRow u).1 ∪ (eCol v).1)) i) +
          (∑ i ∈ Z, (2 : ℚ) ^ i.val *
            boolVec (F := ℚ) (fun j => decide (j ∈ (eRow u).1 ∪ (eCol v).1)) i) := by
        rw [← Finset.sum_union hdisj, hcov]
      rw [hsplit]
      have hYsum : (∑ i ∈ Y, (2 : ℚ) ^ i.val *
          boolVec (F := ℚ) (fun j => decide (j ∈ (eRow u).1 ∪ (eCol v).1)) i) =
          ∑ k : Fin m, (2 : ℚ) ^ (eY k).1.val * (if bitMem m k u then 1 else 0) := by
        rw [← Finset.sum_coe_sort Y, ← Equiv.sum_comp eY]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnotZ : (eY k).1 ∉ (eCol v).1 := fun hm =>
          Finset.disjoint_left.mp hdisj (eY k).2 (Finset.mem_powerset.mp (eCol v).2 hm)
        have hmem_iff : (eY k).1 ∈ (eRow u).1 ↔ bitMem m k u = true :=
          subsetEquivBoolFun_mem_iff eY (finPow2EquivBool m u) k
        simp only [boolVec, Finset.mem_union, hnotZ, or_false]
        by_cases hk : bitMem m k u = true
        · have hk' := hmem_iff.mpr hk
          simp [hk, hk']
        · have hk' : (eY k).1 ∉ (eRow u).1 := fun hm => hk (hmem_iff.mp hm)
          simp [hk, hk']
      have hZsum : (∑ i ∈ Z, (2 : ℚ) ^ i.val *
          boolVec (F := ℚ) (fun j => decide (j ∈ (eRow u).1 ∪ (eCol v).1)) i) =
          ∑ k : Fin m, (2 : ℚ) ^ (eZ k).1.val * (if bitMem m k v then 1 else 0) := by
        rw [← Finset.sum_coe_sort Z, ← Equiv.sum_comp eZ]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnotY : (eZ k).1 ∉ (eRow u).1 := fun hm =>
          Finset.disjoint_right.mp hdisj (eZ k).2 (Finset.mem_powerset.mp (eRow u).2 hm)
        have hmem_iff : (eZ k).1 ∈ (eCol v).1 ↔ bitMem m k v = true :=
          subsetEquivBoolFun_mem_iff eZ (finPow2EquivBool m v) k
        simp only [boolVec, Finset.mem_union, hnotY, false_or]
        by_cases hk : bitMem m k v = true
        · have hk' := hmem_iff.mpr hk
          simp [hk, hk']
        · have hk' : (eZ k).1 ∉ (eCol v).1 := fun hm => hk (hmem_iff.mp hm)
          simp [hk, hk']
      rw [hYsum, hZsum]
      congr 1
      dsimp only [a, b]
      ring
    have ha_inj : Function.Injective a := fun u₁ u₂ hu => by
      have hsum : (∑ k : Fin m, (2 : ℚ) ^ (eY k).1.val * (if bitMem m k u₁ then 1 else 0)) =
          ∑ k : Fin m, (2 : ℚ) ^ (eY k).1.val * (if bitMem m k u₂ then 1 else 0) := by
        dsimp only [a] at hu; linarith
      have hpos : Function.Injective (fun k : Fin m => (eY k).1) := fun k₁ k₂ h =>
        eY.injective (Subtype.ext h)
      have hbool := subset_pow2_rat_inj_on_pos (fun k => (eY k).1) hpos
        (fun k => bitMem m k u₁) (fun k => bitMem m k u₂) hsum
      exact finPow2_bitMem_injective m (congrFun hbool)
    have hb_inj : Function.Injective b := fun v₁ v₂ hv => by
      have hsum : (∑ k : Fin m, (2 : ℚ) ^ (eZ k).1.val * (if bitMem m k v₁ then 1 else 0)) =
          ∑ k : Fin m, (2 : ℚ) ^ (eZ k).1.val * (if bitMem m k v₂ then 1 else 0) := by
        dsimp only [b] at hv; linarith
      have hpos : Function.Injective (fun k : Fin m => (eZ k).1) := fun k₁ k₂ h =>
        eZ.injective (Subtype.ext h)
      have hbool := subset_pow2_rat_inj_on_pos (fun k => (eZ k).1) hpos
        (fun k => bitMem m k v₁) (fun k => bitMem m k v₂) hsum
      exact finPow2_bitMem_injective m (congrFun hbool)
    have hab_ne : ∀ u v : Fin (2 ^ m), a u + b v ≠ 0 := fun u v => by
      have ha_nn : (1 / 2 : ℚ) ≤ a u := by
        have hs : 0 ≤ ∑ k : Fin m, (2 : ℚ) ^ (eY k).1.val * (if bitMem m k u then 1 else 0) :=
          Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
        dsimp only [a]; linarith
      have hb_nn : (1 / 2 : ℚ) ≤ b v := by
        have hs : 0 ≤ ∑ k : Fin m, (2 : ℚ) ^ (eZ k).1.val * (if bitMem m k v then 1 else 0) :=
          Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
        dsimp only [b]; linarith
      linarith
    have hE_rank : E.rank = 2 ^ m := by
      rw [hE_cauchy]
      exact cauchyMatrix_rank_eq a b ha_inj hb_inj hab_ne
    have heval_rank : (evalMatrix σ (t := m)
        (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).rank = 2 ^ m := by
      rw [← matrix_rank_submatrix_equiv (evalMatrix σ (t := m)
        (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))) (Equiv.refl (Fin (2 ^ m))) eSuffix.symm]
      exact hE_rank
    have hpart_rank : (partMatrix Y Z (invBoolPoly (binarySubsetSumAxiom ℚ (2 * m)))).rank = 2 ^ m := by
      rw [partMatrix_rank_eq_evalMatrix_rank hdisj hcov hY hZ (invBoolPoly_isMultilinear _)]
      exact heval_rank
    exact ⟨heval_rank, hpart_rank⟩
  refine ⟨fun Y Z hdisj hcov hY hZ => hpart hdisj hcov hY hZ, ?_⟩
  refine ⟨fun _ => rfl, fun _ _ h => (Option.some.inj h).symm, ?_⟩
  intro Y Z hdisj hcov hY hZ
  refine ⟨fun _ => 0, ?_⟩
  have hps : projSubst (some : Fin (2 * m) → Option (Fin (2 * m))) (fun _ => (0 : ℚ)) =
      MvPolynomial.X := by
    funext v; rfl
  rw [hps, eval₂_C_X_eq_self]
  exact (hpart hdisj hcov hY hZ).2

/-! ## Section 3: Shub–Smale `τ`-Conjecture, Descartes' Rule of Signs, & Real-Root Lower Bounds -/

/-- Arithmetic operation kind inside a constant-free straight-line program. -/
inductive ConstFreeSLPKind where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Single arithmetic step inside a constant-free straight-line program. -/
structure ConstFreeSLPStep where
  -- Operation kind (`add`, `sub`, or `mul`).
  kind : ConstFreeSLPKind
  -- Index of the left input wire.
  lhs : Nat
  -- Index of the right input wire.
  rhs : Nat
  deriving DecidableEq, Repr

/-- Evaluate wire `idx` of a list of `ConstFreeSLPStep` instructions over `ℤ[X]`, where wire `0`
holds `1`, wire `1` holds `X`, and wire `k + 2` evaluates `ops[k]` whenever well-founded. -/
noncomputable def evalConstFreeWire (ops : List ConstFreeSLPStep) (idx : Nat) : Polynomial ℤ :=
  if idx = 0 then 1
  else if idx = 1 then Polynomial.X
  else
    let k := idx - 2
    if hk : k < ops.length then
      let st := ops[k]'hk
      if hwf : st.lhs < k + 2 ∧ st.rhs < k + 2 then
        let _ := hwf
        let a := evalConstFreeWire ops st.lhs
        let b := evalConstFreeWire ops st.rhs
        match st.kind with
        | .add => a + b
        | .sub => a - b
        | .mul => a * b
      else 0
    else 0
termination_by idx
decreasing_by
  · exact Nat.lt_of_lt_of_le hwf.1 (by omega)
  · exact Nat.lt_of_lt_of_le hwf.2 (by omega)

/-- Constant-free straight-line program (`τ`-complexity `ops.length`) computing a univariate integer
polynomial in `ℤ[X]` from `{1, X}` using binary `+`, `-`, `*`. -/
structure ConstFreeSLP where
  -- Sequence of arithmetic instructions (`step k` occupies wire `k + 2`).
  ops : List ConstFreeSLPStep
  -- Output wire index (`outIdx < ops.length + 2`).
  outIdx : Nat
  -- Well-formedness: every instruction at step `k` only references wires `< k + 2`.
  valid_ops : ∀ k (hk : k < ops.length),
    (ops[k]'hk).lhs < k + 2 ∧ (ops[k]'hk).rhs < k + 2
  -- Well-formedness: the output wire lies within the wire array.
  valid_out : outIdx < ops.length + 2

/-- Number of arithmetic steps (`τ`-complexity) of `S`. -/
def ConstFreeSLP.size (S : ConstFreeSLP) : Nat := S.ops.length

/-- Univariate integer polynomial computed at `S.outIdx`. -/
noncomputable def ConstFreeSLP.evalPoly (S : ConstFreeSLP) : Polynomial ℤ :=
  evalConstFreeWire S.ops S.outIdx

private def shiftConstFreeIdx (shift idx : Nat) : Nat :=
  if idx < 2 then idx else shift + idx

private def shiftConstFreeStep (shift : Nat) (st : ConstFreeSLPStep) : ConstFreeSLPStep :=
  ⟨st.kind, shiftConstFreeIdx shift st.lhs, shiftConstFreeIdx shift st.rhs⟩

private theorem shiftConstFreeIdx_lt {shift idx bound : Nat} (h : idx < bound + 2) :
    shiftConstFreeIdx shift idx < shift + bound + 2 := by
  unfold shiftConstFreeIdx
  split_ifs <;> omega

private theorem evalConstFreeWire_succ2 (ops : List ConstFreeSLPStep) (k : Nat)
    (hk : k < ops.length)
    (hwf : (ops[k]'hk).lhs < k + 2 ∧ (ops[k]'hk).rhs < k + 2) :
    evalConstFreeWire ops (k + 2) =
      let st := ops[k]'hk
      let a := evalConstFreeWire ops st.lhs
      let b := evalConstFreeWire ops st.rhs
      match st.kind with
      | .add => a + b
      | .sub => a - b
      | .mul => a * b := by
  rw [evalConstFreeWire]
  have hn0 : k + 2 ≠ 0 := by omega
  have hn1 : k + 2 ≠ 1 := by omega
  simp only [hn0, hn1, ↓reduceIte, Nat.add_sub_cancel, hk, hwf, ↓reduceDIte, and_self]

private theorem evalConstFreeWire_append_left (ops extra : List ConstFreeSLPStep)
    (hvalid : ∀ k (hk : k < ops.length),
      (ops[k]'hk).lhs < k + 2 ∧ (ops[k]'hk).rhs < k + 2) :
    ∀ idx, idx < ops.length + 2 →
      evalConstFreeWire (ops ++ extra) idx = evalConstFreeWire ops idx := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | _ idx ih =>
      intro hlt
      rcases idx with _ | _ | k
      · simp [evalConstFreeWire]
      · simp [evalConstFreeWire]
      · have hk : k < ops.length := by omega
        let app := ops ++ extra
        have hka : k < app.length := by rw [List.length_append]; omega
        have hwf := hvalid k hk
        have hget : app[k]'hka = ops[k]'hk := List.getElem_append_left hk
        have hwf_app : (app[k]'hka).lhs < k + 2 ∧ (app[k]'hka).rhs < k + 2 := by
          rw [hget]; exact hwf
        rw [evalConstFreeWire_succ2 app k hka hwf_app, evalConstFreeWire_succ2 ops k hk hwf]
        simp only [hget]
        rw [ih _ (Nat.lt_of_lt_of_le hwf.1 (by omega)) (by omega),
          ih _ (Nat.lt_of_lt_of_le hwf.2 (by omega)) (by omega)]

private theorem evalConstFreeWire_append_shift (ops₁ ops₂ : List ConstFreeSLPStep)
    (hvalid₂ : ∀ k (hk : k < ops₂.length),
      (ops₂[k]'hk).lhs < k + 2 ∧ (ops₂[k]'hk).rhs < k + 2) :
    ∀ idx, idx < ops₂.length + 2 →
      evalConstFreeWire (ops₁ ++ ops₂.map (shiftConstFreeStep ops₁.length))
        (shiftConstFreeIdx ops₁.length idx) = evalConstFreeWire ops₂ idx := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | _ idx ih =>
      intro hlt
      rcases idx with _ | _ | k
      · simp [shiftConstFreeIdx, evalConstFreeWire]
      · simp [shiftConstFreeIdx, evalConstFreeWire]
      · have hk : k < ops₂.length := by omega
        have hnot2 : ¬ (k + 2 < 2) := by omega
        have hshift_eq : shiftConstFreeIdx ops₁.length (k + 2) = (ops₁.length + k) + 2 := by
          simp [shiftConstFreeIdx, hnot2]; omega
        rw [hshift_eq]
        let app := ops₁ ++ ops₂.map (shiftConstFreeStep ops₁.length)
        have hk_app : ops₁.length + k < app.length := by
          rw [List.length_append, List.length_map]; omega
        have hget : app[ops₁.length + k]'hk_app =
            shiftConstFreeStep ops₁.length (ops₂[k]'hk) := by
          dsimp only [app]
          have hle : ops₁.length ≤ ops₁.length + k := Nat.le_add_right _ _
          rw [List.getElem_append_right hle]
          simp [List.getElem_map]
        have hwf₂ := hvalid₂ k hk
        have hwf_app : (app[ops₁.length + k]'hk_app).lhs < (ops₁.length + k) + 2 ∧
            (app[ops₁.length + k]'hk_app).rhs < (ops₁.length + k) + 2 := by
          rw [hget]
          exact ⟨shiftConstFreeIdx_lt hwf₂.1, shiftConstFreeIdx_lt hwf₂.2⟩
        rw [evalConstFreeWire_succ2 app (ops₁.length + k) hk_app hwf_app,
          evalConstFreeWire_succ2 ops₂ k hk hwf₂]
        simp only [hget, shiftConstFreeStep]
        rw [ih _ (Nat.lt_of_lt_of_le hwf₂.1 (by omega)) (by omega),
          ih _ (Nat.lt_of_lt_of_le hwf₂.2 (by omega)) (by omega)]

/-- Combine two `ConstFreeSLP` programs by `+`, `-`, or `*` with size `S₁.size + S₂.size + 1`. -/
def ConstFreeSLP.combine (kind : ConstFreeSLPKind) (S₁ S₂ : ConstFreeSLP) : ConstFreeSLP :=
  let ops := S₁.ops ++ S₂.ops.map (shiftConstFreeStep S₁.ops.length) ++
    [⟨kind, S₁.outIdx, shiftConstFreeIdx S₁.ops.length S₂.outIdx⟩]
  { ops := ops
    outIdx := S₁.ops.length + S₂.ops.length + 2
    valid_ops := fun k hk => by
      by_cases h1 : k < S₁.ops.length
      · have hget : ops[k]'hk = S₁.ops[k]'h1 := by
          dsimp only [ops]
          have h12 : k < (S₁.ops ++ S₂.ops.map (shiftConstFreeStep S₁.ops.length)).length := by
            rw [List.length_append, List.length_map]; omega
          rw [List.getElem_append_left h12, List.getElem_append_left h1]
        rw [hget]; exact S₁.valid_ops k h1
      · by_cases h2 : k < S₁.ops.length + S₂.ops.length
        · have hk2 : k - S₁.ops.length < S₂.ops.length := by omega
          have hget : ops[k]'hk =
              shiftConstFreeStep S₁.ops.length (S₂.ops[k - S₁.ops.length]'hk2) := by
            dsimp only [ops]
            have hk_app : k < (S₁.ops ++ S₂.ops.map (shiftConstFreeStep S₁.ops.length)).length := by
              rw [List.length_append, List.length_map]; exact h2
            rw [List.getElem_append_left hk_app, List.getElem_append_right (Nat.le_of_not_lt h1),
              List.getElem_map]
          rw [hget]
          have hwf₂ := S₂.valid_ops (k - S₁.ops.length) hk2
          constructor
          · exact Nat.lt_of_lt_of_le (shiftConstFreeIdx_lt hwf₂.1) (by omega)
          · exact Nat.lt_of_lt_of_le (shiftConstFreeIdx_lt hwf₂.2) (by omega)
        · have hkeq : k = S₁.ops.length + S₂.ops.length := by
            dsimp only [ops] at hk
            rw [List.length_append, List.length_append, List.length_map, List.length_singleton] at hk
            omega
          have hget : ops[k]'hk = ⟨kind, S₁.outIdx, shiftConstFreeIdx S₁.ops.length S₂.outIdx⟩ := by
            dsimp only [ops]
            rw [List.getElem_append_right (by rw [List.length_append, List.length_map]; omega)]
            simp [hkeq, List.length_append, List.length_map]
          rw [hget]
          have hlt1 : S₁.outIdx < k + 2 := Nat.lt_of_lt_of_le S₁.valid_out (by omega)
          have hlt2 : shiftConstFreeIdx S₁.ops.length S₂.outIdx < k + 2 := by
            have hs := shiftConstFreeIdx_lt (shift := S₁.ops.length) S₂.valid_out
            omega
          exact ⟨hlt1, hlt2⟩
    valid_out := by
      simp only [ops, List.length_append, List.length_map, List.length_singleton]
      omega }

/-- Evaluation and size specification for `ConstFreeSLP.combine`. -/
theorem ConstFreeSLP.combine_spec (kind : ConstFreeSLPKind) (S₁ S₂ : ConstFreeSLP) :
    (S₁.combine kind S₂).size = S₁.size + S₂.size + 1 ∧
    (S₁.combine kind S₂).evalPoly = match kind with
      | .add => S₁.evalPoly + S₂.evalPoly
      | .sub => S₁.evalPoly - S₂.evalPoly
      | .mul => S₁.evalPoly * S₂.evalPoly := by
  constructor
  · simp only [ConstFreeSLP.combine, ConstFreeSLP.size, List.length_append, List.length_map,
      List.length_singleton]
  · unfold ConstFreeSLP.evalPoly
    dsimp only [ConstFreeSLP.combine]
    let prefixOps := S₁.ops ++ S₂.ops.map (shiftConstFreeStep S₁.ops.length)
    let tailSt : ConstFreeSLPStep := ⟨kind, S₁.outIdx, shiftConstFreeIdx S₁.ops.length S₂.outIdx⟩
    let fullOps := prefixOps ++ [tailSt]
    have hpre_len : prefixOps.length = S₁.ops.length + S₂.ops.length := by
      simp [prefixOps, List.length_append, List.length_map]
    have hvalid_pre : ∀ k (hk : k < prefixOps.length),
        (prefixOps[k]'hk).lhs < k + 2 ∧ (prefixOps[k]'hk).rhs < k + 2 := by
      intro k hk
      by_cases h1 : k < S₁.ops.length
      · rw [List.getElem_append_left h1]; exact S₁.valid_ops k h1
      · have hk2 : k - S₁.ops.length < S₂.ops.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_map]
        have hwf₂ := S₂.valid_ops _ hk2
        exact ⟨Nat.lt_of_lt_of_le (shiftConstFreeIdx_lt hwf₂.1) (by omega),
          Nat.lt_of_lt_of_le (shiftConstFreeIdx_lt hwf₂.2) (by omega)⟩
    have hlhs : evalConstFreeWire fullOps S₁.outIdx = evalConstFreeWire S₁.ops S₁.outIdx := by
      dsimp only [fullOps]
      rw [evalConstFreeWire_append_left prefixOps _ hvalid_pre _
        (by rw [hpre_len]; have := S₁.valid_out; omega)]
      exact evalConstFreeWire_append_left S₁.ops _ S₁.valid_ops _ S₁.valid_out
    have hrhs : evalConstFreeWire fullOps (shiftConstFreeIdx S₁.ops.length S₂.outIdx) =
        evalConstFreeWire S₂.ops S₂.outIdx := by
      dsimp only [fullOps]
      rw [evalConstFreeWire_append_left prefixOps _ hvalid_pre _
        (by rw [hpre_len]; exact shiftConstFreeIdx_lt S₂.valid_out)]
      exact evalConstFreeWire_append_shift S₁.ops S₂.ops S₂.valid_ops S₂.outIdx S₂.valid_out
    have hk_out : S₁.ops.length + S₂.ops.length < fullOps.length := by
      dsimp only [fullOps]; rw [List.length_append, hpre_len]; simp
    have hget_out : fullOps[S₁.ops.length + S₂.ops.length]'hk_out = tailSt := by
      dsimp only [fullOps]
      have hge : prefixOps.length ≤ S₁.ops.length + S₂.ops.length := by rw [hpre_len]
      rw [List.getElem_append_right hge]
      have hsub : S₁.ops.length + S₂.ops.length - prefixOps.length = 0 := by rw [hpre_len, Nat.sub_self]
      simp [hsub]
    have hwf_out : (fullOps[S₁.ops.length + S₂.ops.length]'hk_out).lhs <
        (S₁.ops.length + S₂.ops.length) + 2 ∧
        (fullOps[S₁.ops.length + S₂.ops.length]'hk_out).rhs <
          (S₁.ops.length + S₂.ops.length) + 2 := by
      rw [hget_out]
      exact ⟨Nat.lt_of_lt_of_le S₁.valid_out (by omega), shiftConstFreeIdx_lt S₂.valid_out⟩
    change evalConstFreeWire fullOps (S₁.ops.length + S₂.ops.length + 2) = _
    rw [evalConstFreeWire_succ2 fullOps (S₁.ops.length + S₂.ops.length) hk_out hwf_out]
    simp only [hget_out, tailSt]
    rw [hlhs, hrhs]

/-- Constant-free SLP computing `1 + X`. -/
def ConstFreeSLP.oneAddX : ConstFreeSLP where
  ops := [⟨.add, 0, 1⟩]
  outIdx := 2
  valid_ops := fun k hk => by
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0; simp
  valid_out := by decide

/-- Size `1` and polynomial specification `1 + X` for `ConstFreeSLP.oneAddX`. -/
theorem ConstFreeSLP.oneAddX_spec :
    ConstFreeSLP.oneAddX.size = 1 ∧
    ConstFreeSLP.oneAddX.evalPoly = 1 + Polynomial.X := by
  refine ⟨rfl, ?_⟩
  unfold ConstFreeSLP.evalPoly ConstFreeSLP.oneAddX evalConstFreeWire
  simp [evalConstFreeWire]

private def remapZeroIdx : Nat → Nat
  | 0 => 0
  | 1 => 2
  | k + 2 => k + 3

private def remapZeroStep (st : ConstFreeSLPStep) : ConstFreeSLPStep :=
  ⟨st.kind, remapZeroIdx st.lhs, remapZeroIdx st.rhs⟩

private theorem remapZeroIdx_lt {idx bound : Nat} (h : idx < bound + 2) :
    remapZeroIdx idx < bound + 3 := by
  rcases idx with _ | _ | k <;> (simp [remapZeroIdx]; try omega)

private theorem evalConstFreeWire_remapZero (ops : List ConstFreeSLPStep)
    (hvalid : ∀ k (hk : k < ops.length),
      (ops[k]'hk).lhs < k + 2 ∧ (ops[k]'hk).rhs < k + 2) :
    ∀ idx, idx < ops.length + 2 →
      evalConstFreeWire (⟨.sub, 0, 0⟩ :: ops.map remapZeroStep) (remapZeroIdx idx) =
        Polynomial.C ((evalConstFreeWire ops idx).eval 0) := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | _ idx ih =>
      intro hlt
      rcases idx with _ | _ | k
      · simp [remapZeroIdx, evalConstFreeWire]
      · simp [remapZeroIdx, evalConstFreeWire]
      · have hk : k < ops.length := by omega
        let ops' := ⟨.sub, 0, 0⟩ :: ops.map remapZeroStep
        have hk' : k + 1 < ops'.length := by
          simp only [ops', List.length_cons, List.length_map]; omega
        have hget : ops'[k + 1]'hk' = remapZeroStep (ops[k]'hk) := by
          simp [ops', List.getElem_cons_succ, List.getElem_map]
        have hwf := hvalid k hk
        have hwf' : (ops'[k + 1]'hk').lhs < (k + 1) + 2 ∧
            (ops'[k + 1]'hk').rhs < (k + 1) + 2 := by
          rw [hget]
          exact ⟨remapZeroIdx_lt hwf.1, remapZeroIdx_lt hwf.2⟩
        have hr : remapZeroIdx (k + 2) = (k + 1) + 2 := rfl
        change evalConstFreeWire ops' (remapZeroIdx (k + 2)) =
          Polynomial.C ((evalConstFreeWire ops (k + 2)).eval 0)
        rw [hr, evalConstFreeWire_succ2 ops' (k + 1) hk' hwf',
          evalConstFreeWire_succ2 ops k hk hwf]
        simp only [hget, remapZeroStep]
        have ih1 := ih (ops[k]'hk).lhs (Nat.lt_of_lt_of_le hwf.1 (by omega)) (by omega)
        have ih2 := ih (ops[k]'hk).rhs (Nat.lt_of_lt_of_le hwf.2 (by omega)) (by omega)
        rw [ih1, ih2]
        cases (ops[k]'hk).kind <;> simp [map_add, map_sub, map_mul]

/-- Constant-free SLP computing the constant polynomial `C (S.evalPoly.eval 0)` using `S.size + 1`
steps (replacing wire `X` with `1 - 1 = 0`). -/
def ConstFreeSLP.evalAtZero (S : ConstFreeSLP) : ConstFreeSLP where
  ops := ⟨.sub, 0, 0⟩ :: S.ops.map remapZeroStep
  outIdx := remapZeroIdx S.outIdx
  valid_ops := fun k hk => by
    cases k with
    | zero => simp [List.getElem_cons_zero]
    | succ k' =>
        have hk' : k' < S.ops.length := by
          simp only [List.length_cons, List.length_map] at hk; omega
        simp only [List.getElem_cons_succ, List.getElem_map]
        have hwf := S.valid_ops k' hk'
        exact ⟨remapZeroIdx_lt hwf.1, remapZeroIdx_lt hwf.2⟩
  valid_out := by
    simp only [List.length_cons, List.length_map]
    exact remapZeroIdx_lt S.valid_out

/-- Exact size `S.size + 1` and evaluation `Polynomial.C (S.evalPoly.eval 0)` of `S.evalAtZero`. -/
theorem ConstFreeSLP.evalAtZero_spec (S : ConstFreeSLP) :
    S.evalAtZero.size = S.size + 1 ∧
    S.evalAtZero.evalPoly = Polynomial.C (S.evalPoly.eval 0) := by
  refine ⟨by simp [ConstFreeSLP.evalAtZero, ConstFreeSLP.size], ?_⟩
  exact evalConstFreeWire_remapZero S.ops S.valid_ops S.outIdx S.valid_out

/-- **Shub–Smale `τ`-Conjecture (`ShubSmaleTauConjecture`):**
There exists a universal exponent `c ≥ 1` such that every nonzero integer polynomial `S.evalPoly`
computed by a constant-free straight-line program `S : ConstFreeSLP` has at most `(S.size + 1) ^ c`
distinct integer roots in `ℤ`. -/
def ShubSmaleTauConjecture : Prop :=
  ∃ c : Nat, 1 ≤ c ∧ ∀ (S : ConstFreeSLP),
    S.evalPoly ≠ 0 → S.evalPoly.roots.toFinset.card ≤ (S.size + 1) ^ c

/-- Conditional **Real `τ`-Bound (`RealTauBound B C`):**
Every nonzero polynomial `P : Polynomial ℝ` of complexity `C P s` has at most `B s` distinct real
roots in `ℝ` (satisfied unconditionally for `k`-sparse polynomials by `descartes_sparse_real_roots_le`). -/
def RealTauBound (B : Nat → Nat) (C : Polynomial ℝ → Nat → Prop) : Prop :=
  ∀ (P : Polynomial ℝ) (s : Nat), P ≠ 0 → C P s → P.roots.toFinset.card ≤ B s

private theorem signVariations_lt_card_support {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ (k : Nat) (P : Polynomial F), P.support.card ≤ k → P ≠ 0 →
      P.signVariations + 1 ≤ P.support.card
  | 0, P, hk, hP => by
      exfalso
      have h0 : P.support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      exact hP (Polynomial.support_eq_empty.mp h0)
  | k + 1, P, hk, hP => by
      by_cases he : P.eraseLead = 0
      · have hsnz : SignType.sign P.leadingCoeff ≠ 0 := by simp [hP]
        rw [Polynomial.signVariations_eq_eraseLead_add_ite hP]
        simp only [he, Polynomial.signVariations_zero, Polynomial.leadingCoeff_zero, sign_zero,
          neg_zero, hsnz, ↓reduceIte, add_zero]
        have hpos : 0 < P.support.card := Finset.card_pos.mpr
          ⟨P.natDegree, Polynomial.natDegree_mem_support_of_nonzero hP⟩
        exact Nat.succ_le_of_lt hpos
      · have hcard : P.eraseLead.support.card + 1 = P.support.card :=
          Polynomial.card_support_eraseLead_add_one hP
        have ih := signVariations_lt_card_support k P.eraseLead (by omega) he
        have hstep : P.signVariations ≤ P.eraseLead.signVariations + 1 :=
          Polynomial.signVariations_le_eraseLead_succ P
        omega

private theorem comp_neg_X_coeff {F : Type} [CommRing F] (P : Polynomial F) (k : Nat) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : F) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' generalizing k with
  | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp k, hq k, mul_add]
  | monomial d a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, neg_pow]
      have hneg : ((-1 : Polynomial F) ^ d) = Polynomial.C ((-1 : F) ^ d) := by
        simp
      have hpow : Polynomial.C a * (Polynomial.C ((-1 : F) ^ d) * Polynomial.X ^ d) =
          Polynomial.monomial d ((-1 : F) ^ d * a) := by
        rw [← mul_assoc, ← map_mul, mul_comm a, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hneg, hpow, Polynomial.coeff_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial]
      split_ifs with h
      · subst h; rfl
      · simp

private theorem comp_neg_X_support {F : Type} [CommRing F] (P : Polynomial F) :
    (P.comp (-Polynomial.X)).support = P.support := by
  ext k
  simp only [Polynomial.mem_support_iff, comp_neg_X_coeff]
  constructor
  · intro h hc; exact h (by rw [hc, mul_zero])
  · intro h hc
    have hmul : (-1 : F) ^ k * ((-1 : F) ^ k * P.coeff k) = 0 := by rw [hc, mul_zero]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
    exact h hmul

private theorem multiset_toFinset_filter_card_le_countP {α : Type} [DecidableEq α]
    (s : Multiset α) (p : α → Prop) [DecidablePred p] :
    (s.toFinset.filter p).card ≤ s.countP p := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.toFinset_cons, Multiset.countP_cons]
      by_cases ha : a ∈ s.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        exact le_trans ih (Nat.le_add_right _ _)
      · rw [Finset.filter_insert]
        by_cases hp : p a
        · simp only [hp, ↓reduceIte]
          rw [Finset.card_insert_of_notMem (by simp [ha])]
          exact Nat.add_le_add_right ih 1
        · simp only [hp, ↓reduceIte]
          exact le_trans ih (Nat.le_add_right _ _)

/-- **Descartes' Sparse Real-Root Bound (`descartes_sparse_real_roots_le`):**
Over any ordered field `F`, every nonzero `k`-sparse univariate polynomial `P : Polynomial F`
(`k = P.support.card`) has at most `2 * P.support.card - 1` distinct roots in `F`
(proved directly via Mathlib's `Polynomial.roots_countP_pos_le_signVariations`). -/
theorem descartes_sparse_real_roots_le {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {P : Polynomial F} (hP : P ≠ 0) :
    P.roots.toFinset.card ≤ 2 * P.support.card - 1 := by
  classical
  let Spos := P.roots.toFinset.filter (fun x : F => 0 < x)
  let Sneg := P.roots.toFinset.filter (fun x : F => x < 0)
  let Szero := P.roots.toFinset.filter (fun x : F => x = 0)
  have hcov : P.roots.toFinset ⊆ Spos ∪ Sneg ∪ Szero := by
    intro x hx
    rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hx, hxlt⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hx, hxgt⟩))
  have hcard_cov : P.roots.toFinset.card ≤ Spos.card + Sneg.card + Szero.card := by
    calc P.roots.toFinset.card
        ≤ (Spos ∪ Sneg ∪ Szero).card := Finset.card_le_card hcov
      _ ≤ (Spos ∪ Sneg).card + Szero.card := Finset.card_union_le _ _
      _ ≤ Spos.card + Sneg.card + Szero.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hpos_le : Spos.card ≤ P.support.card - 1 := by
    have h1 : Spos.card ≤ P.roots.countP (fun x : F => 0 < x) :=
      multiset_toFinset_filter_card_le_countP P.roots (fun x : F => 0 < x)
    have h2 : P.roots.countP (fun x : F => 0 < x) ≤ P.signVariations := by
      simpa using Polynomial.roots_countP_pos_le_signVariations P
    have h3 := signVariations_lt_card_support P.support.card P le_rfl hP
    omega
  let Q : Polynomial F := P.comp (-Polynomial.X)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hsup : Q.support = ∅ := by rw [hQ0, Polynomial.support_zero]
    rw [comp_neg_X_support] at hsup
    exact hP (Polynomial.support_eq_empty.mp hsup)
  have hneg_le : Sneg.card ≤ P.support.card - 1 := by
    let Qpos := Q.roots.toFinset.filter (fun x : F => 0 < x)
    have himg : Sneg.image (fun x : F => -x) ⊆ Qpos := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hx_root, hx_lt⟩ := Finset.mem_filter.mp hx
      have hPx : P.eval x = 0 := (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp hx_root)
      have hQeval : Q.eval (-x) = 0 := by simp [Q, Polynomial.eval_comp, hPx]
      exact Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hQeval), neg_pos.mpr hx_lt⟩
    have hcard_neg : Sneg.card ≤ Qpos.card := by
      rw [← Finset.card_image_of_injective Sneg neg_injective]
      exact Finset.card_le_card himg
    have hQpos_le : Qpos.card ≤ Q.support.card - 1 := by
      have h1 : Qpos.card ≤ Q.roots.countP (fun x : F => 0 < x) :=
        multiset_toFinset_filter_card_le_countP Q.roots (fun x : F => 0 < x)
      have h2 : Q.roots.countP (fun x : F => 0 < x) ≤ Q.signVariations := by
        simpa using Polynomial.roots_countP_pos_le_signVariations Q
      have h3 := signVariations_lt_card_support Q.support.card Q le_rfl hQ_ne
      omega
    rw [comp_neg_X_support] at hQpos_le
    exact le_trans hcard_neg hQpos_le
  have hzero_le : Szero.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  have hsupp_pos : 1 ≤ P.support.card := Finset.card_pos.mpr
    ⟨P.natDegree, Polynomial.natDegree_mem_support_of_nonzero hP⟩
  omega

/-- Embed a single-variable `MvPolynomial (Fin 1) R` into `Polynomial R`. -/
noncomputable def mvPolyToPoly {R : Type} [CommSemiring R] (P : MvPolynomial (Fin 1) R) :
    Polynomial R :=
  MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) P

/-- Evaluation of `mvPolyToPoly P` at `t : R` equals `MvPolynomial.eval (fun _ => t) P`. -/
theorem mvPolyToPoly_eval {R : Type} [CommSemiring R] (P : MvPolynomial (Fin 1) R) (t : R) :
    (mvPolyToPoly P).eval t = MvPolynomial.eval (fun _ => t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyToPoly]
  | add p q hp hq =>
      simp only [mvPolyToPoly, MvPolynomial.eval₂_add, Polynomial.eval_add,
        MvPolynomial.eval_add] at hp hq ⊢
      rw [hp, hq]
  | mul_X p i hp =>
      simp only [mvPolyToPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
        Polynomial.eval_X, MvPolynomial.eval_mul, MvPolynomial.eval_X] at hp ⊢
      rw [hp]

/-- **Unconditional Sparse Lower Bound for Real/Integer Inverse Interpolation
(`descartes_sparse_ips_lin_lb`):**
Over any ordered field `F`, if a univariate polynomial `P : Polynomial F` agrees with `(1 + k)⁻¹`
at every `k < M` (for example, as a univariate value-based `IPS_LIN` multiplier for
`binarySubsetSumAxiom` on `0, ..., 2^n - 1`), then `M ≤ 2 * P.support.card + 1` unconditionally by
Descartes' Rule of Signs. -/
theorem descartes_sparse_ips_lin_lb {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {M : Nat} {P : Polynomial F} (hinv : ∀ k : Nat, k < M → (1 + (k : F)) * P.eval (k : F) = 1) :
    M ≤ 2 * P.support.card + 1 := by
  classical
  let Q : Polynomial F := (1 + Polynomial.X) * P - 1
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-1 : F)) h0
    simp [Q] at hev
  have hQ_roots : ∀ k : Nat, k < M → (k : F) ∈ Q.roots.toFinset := fun k hk => by
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr ?_)
    simp [Q, hinv k hk]
  have hM_le : M ≤ Q.roots.toFinset.card := by
    have hinj : Function.Injective (Nat.cast : Nat → F) := Nat.cast_injective
    have himg : (Finset.range M).image (Nat.cast : Nat → F) ⊆ Q.roots.toFinset := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact hQ_roots k (Finset.mem_range.mp hk)
    calc M = (Finset.range M).card := (Finset.card_range M).symm
      _ = ((Finset.range M).image (Nat.cast : Nat → F)).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card himg
  have hpos_only : M - 1 ≤ Q.support.card - 1 := by
    let Spos := Q.roots.toFinset.filter (fun x : F => 0 < x)
    have hinj : Function.Injective (Nat.cast : Nat → F) := Nat.cast_injective
    have himg : (Finset.Ico 1 M).image (Nat.cast : Nat → F) ⊆ Spos := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hk1, hkM⟩ := Finset.mem_Ico.mp hk
      exact Finset.mem_filter.mpr ⟨hQ_roots k hkM, Nat.cast_pos.mpr hk1⟩
    have hIco : M - 1 ≤ Spos.card := by
      calc M - 1 = (Finset.Ico 1 M).card := (Nat.card_Ico 1 M).symm
        _ = ((Finset.Ico 1 M).image (Nat.cast : Nat → F)).card :=
          (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Spos.card := Finset.card_le_card himg
    have h1 : Spos.card ≤ Q.roots.countP (fun x : F => 0 < x) :=
      multiset_toFinset_filter_card_le_countP Q.roots (fun x : F => 0 < x)
    have h2 : Q.roots.countP (fun x : F => 0 < x) ≤ Q.signVariations := by
      simpa using Polynomial.roots_countP_pos_le_signVariations Q
    have h3 := signVariations_lt_card_support Q.support.card Q le_rfl hQ_ne
    omega
  have hsupp_xp : (Polynomial.X * P).support.card ≤ P.support.card := by
    have himg : (Polynomial.X * P).support ⊆ P.support.image (· + 1) := by
      intro k hk
      rw [Polynomial.mem_support_iff] at hk
      rcases k with _ | k'
      · simp at hk
      · rw [Polynomial.coeff_X_mul] at hk
        exact Finset.mem_image.mpr ⟨k', Polynomial.mem_support_iff.mpr hk, rfl⟩
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  have hsupp_Q : Q.support.card ≤ 2 * P.support.card + 1 := by
    have hsub1 : Q.support ⊆ ((1 + Polynomial.X) * P).support ∪ ({0} : Finset Nat) := by
      intro k hk
      have hk' : k ∈ (((1 + Polynomial.X) * P) + (-1 : Polynomial F)).support := by
        simpa [Q, sub_eq_add_neg] using hk
      rcases Finset.mem_union.mp (Polynomial.support_add hk') with h1 | h2
      · exact Finset.mem_union_left _ h1
      · rw [Polynomial.support_neg] at h2
        have hk0 : k = 0 := by
          rw [Polynomial.mem_support_iff, Polynomial.coeff_one] at h2
          by_contra hne; simp [hne] at h2
        subst hk0; exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
    have hsub2 : ((1 + Polynomial.X) * P).support ⊆ P.support ∪ (Polynomial.X * P).support := by
      rw [add_mul, one_mul]
      exact Polynomial.support_add
    calc Q.support.card
        ≤ (((1 + Polynomial.X) * P).support ∪ ({0} : Finset Nat)).card := Finset.card_le_card hsub1
      _ ≤ ((1 + Polynomial.X) * P).support.card + 1 :=
        (Finset.card_union_le _ _).trans (by simp)
      _ ≤ (P.support ∪ (Polynomial.X * P).support).card + 1 :=
        Nat.add_le_add_right (Finset.card_le_card hsub2) 1
      _ ≤ P.support.card + (Polynomial.X * P).support.card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ 2 * P.support.card + 1 := by omega
  have hQ_supp_pos : 1 ≤ Q.support.card := Finset.card_pos.mpr
    ⟨Q.natDegree, Polynomial.natDegree_mem_support_of_nonzero hQ_ne⟩
  omega

/-- **Conditional `τ`-Bound Reduction for Real Inverse Interpolation
(`aght_real_tau_implies_ips_lb`):**
Any `RealTauBound B C` for the class `C` implies that any `P : Polynomial ℝ` inverting `1 + k`
at all `k < M` (`M = 2 ^ n` for `binarySubsetSumAxiom`) forces `M ≤ B s` whenever `C Q s` holds for
`Q = (1 + X) * P - 1`. In particular, for a value-factored `LinearIPSProof ℝ [binarySubsetSumAxiom ℝ n]`,
`2 ^ n ≤ B s`. -/
theorem aght_real_tau_implies_ips_lb {B : Nat → Nat} {C : Polynomial ℝ → Nat → Prop}
    (htau : RealTauBound B C) {n s : Nat}
    (π : LinearIPSProof ℝ [binarySubsetSumAxiom ℝ n]) {P : Polynomial ℝ}
    (hfactor : ∀ a : Fin n → Bool,
      (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a) =
        P.eval (∑ i : Fin n, (2 : ℝ) ^ i.val * boolVec (F := ℝ) a i))
    (hCQ : C ((1 + Polynomial.X) * P - 1) s) :
    2 ^ n ≤ B s := by
  let Q : Polynomial ℝ := (1 + Polynomial.X) * P - 1
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-1 : ℝ)) h0
    simp [Q] at hev
  have hnonvan : ∀ a : Fin n → Bool, (binarySubsetSumAxiom ℝ n).eval (boolVec a) ≠ 0 := by
    intro a
    change (binarySubsetSumAxiom ℝ n).evalHom (RingHom.id ℝ) (boolVec a) ≠ 0
    rw [binarySubsetSumAxiom_evalHom]
    have hnn : 0 ≤ ∑ i : Fin n, (2 : ℝ) ^ i.val * boolVec (F := ℝ) a i :=
      Finset.sum_nonneg fun i _ => by simp only [boolVec]; split_ifs <;> positivity
    linarith
  have hlin := aght_functional_lb_ips_lin hnonvan π
  have hinv : ∀ k : Nat, k < 2 ^ n → (1 + (k : ℝ)) * P.eval (k : ℝ) = 1 := by
    intro k hk
    let mFin : Fin (2 ^ n) := ⟨k, hk⟩
    let a : Fin n → Bool := finPow2EquivBool n mFin
    have ha_sum : (∑ i : Fin n, (2 : ℝ) ^ i.val * boolVec (F := ℝ) a i) = (k : ℝ) := by
      have ha_nat : (∑ i : Fin n, if a i then 2 ^ i.val else 0) = k := by
        change ((finPow2EquivBool n).symm a).val = k
        rw [(finPow2EquivBool n).symm_apply_apply mFin]
      have hq : ((∑ i : Fin n, if a i then 2 ^ i.val else 0 : Nat) : ℝ) = (k : ℝ) :=
        congrArg Nat.cast ha_nat
      push_cast at hq
      simpa only [boolVec, mul_ite, mul_one, mul_zero] using hq
    have hg_eq := hlin.1 a
    have hf_eval : (binarySubsetSumAxiom ℝ n).eval (boolVec a) = 1 + (k : ℝ) := by
      change (binarySubsetSumAxiom ℝ n).evalHom (RingHom.id ℝ) (boolVec a) = 1 + (k : ℝ)
      rw [binarySubsetSumAxiom_evalHom, ha_sum]
    have hfac := hfactor a
    rw [ha_sum] at hfac
    rw [← hfac, hg_eq, hf_eval]
    exact mul_inv_cancel₀ (by positivity)
  have hM_le : 2 ^ n ≤ Q.roots.toFinset.card := by
    have hinj : Function.Injective (Nat.cast : Nat → ℝ) := Nat.cast_injective
    have himg : (Finset.range (2 ^ n)).image (Nat.cast : Nat → ℝ) ⊆ Q.roots.toFinset := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr ?_)
      simp [Q, hinv k (Finset.mem_range.mp hk)]
    calc 2 ^ n = (Finset.range (2 ^ n)).card := (Finset.card_range _).symm
      _ = ((Finset.range (2 ^ n)).image (Nat.cast : Nat → ℝ)).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card himg
  exact le_trans hM_le (htau Q s hQ_ne hCQ)

/-- **Shub–Smale `τ`-Conjecture Reduction for Value-Factored `IPS_LIN`
(`shubSmale_tau_implies_ips_lb`):**
Suppose a `LinearIPSProof ℚ [binarySubsetSumAxiom ℚ n]` factors on `{0, 1}^n` through a scaled
constant-free SLP `(D : ℚ)⁻¹ * S.evalPoly(∑ 2^i x_i)` (`D ≠ 0`). Notice that the denominator `D`
is determined solely by `S.evalPoly.eval 0` (avoiding any uncounted constant-complexity loophole):
`Q := (1 + X) * S.evalPoly - C (S.evalPoly.eval 0)` has `ConstFreeSLP` size
`2 * S.size + 4` and vanishes on `{0, ..., 2 ^ n - 1}`, forcing `2 ^ n ≤ (2 * S.size + 5) ^ c`
under `ShubSmaleTauConjecture`. -/
theorem shubSmale_tau_implies_ips_lb (htau : ShubSmaleTauConjecture) {n : Nat}
    (π : LinearIPSProof ℚ [binarySubsetSumAxiom ℚ n])
    (S : ConstFreeSLP) (D : ℚ) (hD : D ≠ 0)
    (hfactor : ∀ a : Fin n → Bool,
      (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a) =
        ((S.evalPoly.eval (∑ i : Fin n, (2 : ℤ) ^ i.val * (if a i then (1 : ℤ) else 0)) : ℤ) : ℚ) /
          D) :
    ∃ c : Nat, 1 ≤ c ∧ 2 ^ n ≤ (2 * S.size + 5) ^ c := by
  obtain ⟨c, hc1, hbound⟩ := htau
  refine ⟨c, hc1, ?_⟩
  let Sprod := ConstFreeSLP.oneAddX.combine .mul S
  let Szero := S.evalAtZero
  let SQ := Sprod.combine .sub Szero
  have hSprod : Sprod.size = 1 + S.size + 1 ∧
      Sprod.evalPoly = (1 + Polynomial.X) * S.evalPoly := by
    have hs := ConstFreeSLP.oneAddX.combine_spec .mul S
    rw [ConstFreeSLP.oneAddX_spec.1, ConstFreeSLP.oneAddX_spec.2] at hs
    exact hs
  have hSzero := S.evalAtZero_spec
  have hSQ := Sprod.combine_spec .sub Szero
  have hSQ_size : SQ.size = 2 * S.size + 4 := by
    rw [hSQ.1, hSprod.1, hSzero.1]; omega
  have hSQ_eval : SQ.evalPoly = (1 + Polynomial.X) * S.evalPoly - Polynomial.C (S.evalPoly.eval 0) := by
    rw [hSQ.2, hSprod.2, hSzero.2]
  have hnonvan : ∀ a : Fin n → Bool, (binarySubsetSumAxiom ℚ n).eval (boolVec a) ≠ 0 := by
    intro a
    change (binarySubsetSumAxiom ℚ n).evalHom (RingHom.id ℚ) (boolVec a) ≠ 0
    rw [binarySubsetSumAxiom_evalHom]
    have hnn : 0 ≤ ∑ i : Fin n, (2 : ℚ) ^ i.val * boolVec (F := ℚ) a i :=
      Finset.sum_nonneg fun i _ => by simp only [boolVec]; split_ifs <;> positivity
    linarith
  have hlin := aght_functional_lb_ips_lin hnonvan π
  have hmult : ∀ k : Nat, k < 2 ^ n →
      (((1 + (k : ℤ)) * S.evalPoly.eval (k : ℤ) : ℤ) : ℚ) = D := by
    intro k hk
    let mFin : Fin (2 ^ n) := ⟨k, hk⟩
    let a : Fin n → Bool := finPow2EquivBool n mFin
    have ha_nat : (∑ i : Fin n, if a i then 2 ^ i.val else 0) = k := by
      change ((finPow2EquivBool n).symm a).val = k
      rw [(finPow2EquivBool n).symm_apply_apply mFin]
    have ha_int : (∑ i : Fin n, (2 : ℤ) ^ i.val * (if a i then (1 : ℤ) else 0)) = (k : ℤ) := by
      have hz : ((∑ i : Fin n, if a i then 2 ^ i.val else 0 : Nat) : ℤ) = (k : ℤ) :=
        congrArg Nat.cast ha_nat
      push_cast at hz
      simpa only [mul_ite, mul_one, mul_zero] using hz
    have ha_rat : (∑ i : Fin n, (2 : ℚ) ^ i.val * boolVec (F := ℚ) a i) = (k : ℚ) := by
      have hq : ((∑ i : Fin n, if a i then 2 ^ i.val else 0 : Nat) : ℚ) = (k : ℚ) :=
        congrArg Nat.cast ha_nat
      push_cast at hq
      simpa only [boolVec, mul_ite, mul_one, mul_zero] using hq
    have hg_eq := hlin.1 a
    have hf_eval : (binarySubsetSumAxiom ℚ n).eval (boolVec a) = 1 + (k : ℚ) := by
      change (binarySubsetSumAxiom ℚ n).evalHom (RingHom.id ℚ) (boolVec a) = 1 + (k : ℚ)
      rw [binarySubsetSumAxiom_evalHom, ha_rat]
    have hfac := hfactor a
    rw [ha_int] at hfac
    have hprod1 : (1 + (k : ℚ)) * (((S.evalPoly.eval (k : ℤ) : ℤ) : ℚ) / D) = 1 := by
      rw [← hfac, hg_eq, hf_eval]
      exact mul_inv_cancel₀ (by positivity)
    have hprod2 : ((1 + (k : ℚ)) * ((S.evalPoly.eval (k : ℤ) : ℤ) : ℚ)) / D = 1 := by
      simpa [mul_div_assoc] using hprod1
    have hprod3 : (1 + (k : ℚ)) * ((S.evalPoly.eval (k : ℤ) : ℤ) : ℚ) = D :=
      (div_eq_one_iff_eq hD).mp hprod2
    push_cast
    exact hprod3
  have hzero_D : ((S.evalPoly.eval 0 : ℤ) : ℚ) = D := by
    have h0 := hmult 0 (Nat.two_pow_pos n)
    simpa using h0
  have hS0_ne : S.evalPoly.eval 0 ≠ 0 := by
    intro h0
    have : (0 : ℚ) = D := by rw [← hzero_D, h0, Int.cast_zero]
    exact hD this.symm
  have hSQ_ne : SQ.evalPoly ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-1 : ℤ)) h0
    rw [hSQ_eval] at hev
    simp at hev
    exact hS0_ne hev
  have hM_le : 2 ^ n ≤ SQ.evalPoly.roots.toFinset.card := by
    classical
    have hinj : Function.Injective (Nat.cast : Nat → ℤ) := Nat.cast_injective
    have himg : (Finset.range (2 ^ n)).image (Nat.cast : Nat → ℤ) ⊆ SQ.evalPoly.roots.toFinset := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hSQ_ne).mpr ?_)
      have hqk := hmult k (Finset.mem_range.mp hk)
      have hz_eq : (1 + (k : ℤ)) * S.evalPoly.eval (k : ℤ) = S.evalPoly.eval 0 := by
        exact Int.cast_injective (α := ℚ) (hqk.trans hzero_D.symm)
      rw [hSQ_eval]
      simp [hz_eq]
    calc 2 ^ n = (Finset.range (2 ^ n)).card := (Finset.card_range _).symm
      _ = ((Finset.range (2 ^ n)).image (Nat.cast : Nat → ℤ)).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ SQ.evalPoly.roots.toFinset.card := Finset.card_le_card himg
  have hb := hbound SQ hSQ_ne
  rw [hSQ_size] at hb
  have hsum : 2 * S.size + 4 + 1 = 2 * S.size + 5 := by omega
  rw [hsum] at hb
  exact le_trans hM_le hb

/-- **AGHT `Pos_C` Sign-Alternation Real-Root Theorem (`aght_pos_sign_alternation_real_roots`):**
Even in the presence of arbitrary sum-of-squares circuits `∑ c_k s_k²`, any univariate
`StaticPosProof ℝ (f :: axs) []` without spurious `t² - t = 0` term (`∀ t, (π.boolMults 0).eval (fun _ => t) = 0`)
such that every extra domain axiom `a ∈ axs` vanishes at `R + 1` strictly increasing real nodes
`t₀ < t₁ < ... < t_R` where `f` strictly alternates sign (`(-1)^i f(t_i) > 0`) forces the primary
multiplier `g` to strictly alternate sign as well, and therefore (by Bolzano's Intermediate Value
Theorem) to have at least `R` distinct real roots (`R ≤ (mvPolyToPoly g.toMvPoly).roots.toFinset.card`). -/
theorem aght_pos_sign_alternation_real_roots
    (f : AlgCircuit ℝ 1) (axs : List (AlgCircuit ℝ 1))
    (π : StaticPosProof ℝ (f :: axs) [])
    (hbool0 : ∀ t : ℝ, (π.boolMults 0).eval (fun _ => t) = 0)
    (R : Nat) (t : Fin (R + 1) → ℝ)
    (ht_strict : ∀ i : Fin R, t ⟨i.val, by omega⟩ < t ⟨i.val + 1, by omega⟩)
    (haxs_zero : ∀ a ∈ axs, ∀ i : Fin (R + 1), a.eval (fun _ => t i) = 0)
    (hf_alt : ∀ i : Fin (R + 1),
      if i.val % 2 = 0 then 0 < f.eval (fun _ => t i) else f.eval (fun _ => t i) < 0) :
    let g := π.axMults[0]'(by rw [π.axLen]; simp)
    mvPolyToPoly g.toMvPoly ≠ 0 ∧
    R ≤ (mvPolyToPoly g.toMvPoly).roots.toFinset.card := by
  classical
  intro g
  let allAxs := f :: axs
  let am := π.axMults
  let gPoly : Polynomial ℝ := mvPolyToPoly g.toMvPoly
  have hg_mul : ∀ i : Fin (R + 1), g.eval (fun _ => t i) * f.eval (fun _ => t i) ≤ -1 := by
    intro i
    have hid := π.identity (RingHom.id ℝ) (fun _ => t i)
    have hax_sum : ((List.finRange allAxs.length).map fun j =>
        ((am[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom (RingHom.id ℝ) (fun _ => t i)) *
        (allAxs[j.val]'j.isLt).evalHom (RingHom.id ℝ) (fun _ => t i)).sum =
        g.eval (fun _ => t i) * f.eval (fun _ => t i) := by
      change ((List.finRange (axs.length + 1)).map fun j =>
        ((am[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom (RingHom.id ℝ) (fun _ => t i)) *
        (allAxs[j.val]'j.isLt).evalHom (RingHom.id ℝ) (fun _ => t i)).sum =
        g.eval (fun _ => t i) * f.eval (fun _ => t i)
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      have hhead : ((am[0]'(by rw [π.axLen]; simp [allAxs])).evalHom (RingHom.id ℝ) (fun _ => t i)) *
          (allAxs[0]'(by simp [allAxs])).evalHom (RingHom.id ℝ) (fun _ => t i) =
          g.eval (fun _ => t i) * f.eval (fun _ => t i) := by
        rfl
      have hrest : ((List.finRange axs.length).map fun j' : Fin axs.length =>
          ((am[j'.succ.val]'(by rw [π.axLen]; simp [allAxs])).evalHom (RingHom.id ℝ) (fun _ => t i)) *
          (allAxs[j'.succ.val]'j'.succ.isLt).evalHom (RingHom.id ℝ) (fun _ => t i)).sum = 0 := by
        apply List.sum_eq_zero
        intro s hs
        obtain ⟨j', _, rfl⟩ := List.mem_map.mp hs
        have ha : (axs[j'.val]'j'.isLt).eval (fun _ => t i) = 0 :=
          haxs_zero _ (List.getElem_mem _) i
        change _ * (axs[j'.val]'j'.isLt).eval (fun _ => t i) = 0
        rw [ha, mul_zero]
      change ((am[0]'(by rw [π.axLen]; simp [allAxs])).evalHom (RingHom.id ℝ) (fun _ => t i)) *
          (allAxs[0]'(by simp [allAxs])).evalHom (RingHom.id ℝ) (fun _ => t i) +
          ((List.finRange axs.length).map fun j' : Fin axs.length =>
          ((am[j'.succ.val]'(by rw [π.axLen]; simp [allAxs])).evalHom (RingHom.id ℝ) (fun _ => t i)) *
          (allAxs[j'.succ.val]'j'.succ.isLt).evalHom (RingHom.id ℝ) (fun _ => t i)).sum =
          g.eval (fun _ => t i) * f.eval (fun _ => t i)
      rw [hhead, hrest, add_zero]
    have hbool_sum : ((List.finRange 1).map fun j =>
        (π.boolMults j).evalHom (RingHom.id ℝ) (fun _ => t i) *
          ((fun _ : Fin 1 => t i) j ^ 2 - (fun _ : Fin 1 => t i) j)).sum = 0 := by
      simp [List.finRange_succ, show (π.boolMults 0).evalHom (RingHom.id ℝ) (fun _ => t i) = 0
        from hbool0 (t i)]
    have hsq_nonneg : 0 ≤ (π.sqTerms.map fun p =>
        (RingHom.id ℝ) p.1 * (p.2.evalHom (RingHom.id ℝ) (fun _ => t i)) ^ 2).sum := by
      apply List.sum_nonneg
      intro s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      simp only [RingHom.id_apply]
      exact mul_nonneg (π.sqNonneg p hp) (sq_nonneg _)
    let emptyIneqs : List (AlgCircuit ℝ 1) := []
    have hineq_nonneg : 0 ≤ (π.ineqSqTerms.map fun u =>
        (RingHom.id ℝ) u.1 * (u.2.1.map fun l =>
          (emptyIneqs[l.val]'l.isLt).evalHom (RingHom.id ℝ) (fun _ => t i)).prod *
          (u.2.2.evalHom (RingHom.id ℝ) (fun _ => t i)) ^ 2).sum := by
      apply List.sum_nonneg
      intro s hs
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      have hnil : u.2.1 = [] := by
        cases h : u.2.1 with
        | nil => rfl
        | cons l _ => exact Fin.elim0 l
      simp only [RingHom.id_apply, hnil, List.map_nil, List.prod_nil, mul_one]
      exact mul_nonneg (π.ineqSqNonneg u hu) (sq_nonneg _)
    dsimp only [emptyIneqs] at hineq_nonneg
    dsimp only [allAxs, am] at hax_sum
    rw [hax_sum, hbool_sum, add_zero] at hid
    linarith
  have hg_sign : ∀ i : Fin (R + 1),
      if i.val % 2 = 0 then gPoly.eval (t i) < 0 else 0 < gPoly.eval (t i) := by
    intro i
    have hev : gPoly.eval (t i) = g.eval (fun _ => t i) := by
      dsimp only [gPoly]
      rw [mvPolyToPoly_eval, algCircuit_eval_toMvPoly]
    rw [hev]
    have hmul := hg_mul i
    have hf := hf_alt i
    split_ifs with he
    · simp only [he, ↓reduceIte] at hf
      nlinarith
    · simp only [he, ↓reduceIte] at hf
      nlinarith
  have hg_ne : gPoly ≠ 0 := by
    intro h0
    have hsign0 := hg_sign ⟨0, Nat.zero_lt_succ R⟩
    simp only [Nat.zero_mod, ↓reduceIte] at hsign0
    rw [h0, Polynomial.eval_zero] at hsign0
    exact lt_irrefl _ hsign0
  have hroot_exists : ∀ i : Fin R,
      ∃ r : ℝ, t ⟨i.val, by omega⟩ < r ∧ r < t ⟨i.val + 1, by omega⟩ ∧ gPoly.eval r = 0 := by
    intro i
    let a := t ⟨i.val, by omega⟩
    let b := t ⟨i.val + 1, by omega⟩
    have hab : a < b := ht_strict i
    have hcont : ContinuousOn (fun x : ℝ => gPoly.eval x) (Set.Icc a b) :=
      gPoly.continuous.continuousOn
    have ha_sign : gPoly.eval a < 0 ∨ 0 < gPoly.eval a := by
      have h0 := hg_sign ⟨i.val, by omega⟩
      dsimp only [a]
      split_ifs at h0
      · exact Or.inl h0
      · exact Or.inr h0
    by_cases he : i.val % 2 = 0
    · have hsucc_odd : (i.val + 1) % 2 ≠ 0 := by omega
      have ha_lt : gPoly.eval a < 0 := by
        have h0 := hg_sign ⟨i.val, by omega⟩
        simp only [he, ↓reduceIte] at h0
        exact h0
      have hb_gt : 0 < gPoly.eval b := by
        have h0 := hg_sign ⟨i.val + 1, by omega⟩
        simp only [hsucc_odd, ↓reduceIte] at h0
        exact h0
      have h0_mem : (0 : ℝ) ∈ Set.Icc (gPoly.eval a) (gPoly.eval b) :=
        ⟨le_of_lt ha_lt, le_of_lt hb_gt⟩
      have hivt := (isPreconnected_Icc (a := a) (b := b)).intermediate_value
        (Set.left_mem_Icc.mpr (le_of_lt hab)) (Set.right_mem_Icc.mpr (le_of_lt hab)) hcont h0_mem
      obtain ⟨r, hr_mem, hr_eq⟩ := hivt
      have hr_gt : a < r := lt_of_le_of_ne hr_mem.1 fun h => by
        rw [← h] at hr_eq; exact absurd hr_eq (ne_of_lt ha_lt)
      have hr_lt : r < b := lt_of_le_of_ne hr_mem.2 fun h => by
        rw [h] at hr_eq; exact absurd hr_eq (ne_of_gt hb_gt)
      exact ⟨r, hr_gt, hr_lt, hr_eq⟩
    · have hsucc_even : (i.val + 1) % 2 = 0 := by omega
      have ha_gt : 0 < gPoly.eval a := by
        have h0 := hg_sign ⟨i.val, by omega⟩
        simp only [he, ↓reduceIte] at h0
        exact h0
      have hb_lt : gPoly.eval b < 0 := by
        have h0 := hg_sign ⟨i.val + 1, by omega⟩
        simp only [hsucc_even, ↓reduceIte] at h0
        exact h0
      have hcont_neg : ContinuousOn (fun x : ℝ => (-gPoly).eval x) (Set.Icc a b) :=
        (-gPoly).continuous.continuousOn
      have h0_mem : (0 : ℝ) ∈ Set.Icc ((-gPoly).eval a) ((-gPoly).eval b) :=
        ⟨by simp; exact le_of_lt ha_gt, by simp; exact le_of_lt hb_lt⟩
      have hivt := (isPreconnected_Icc (a := a) (b := b)).intermediate_value
        (Set.left_mem_Icc.mpr (le_of_lt hab)) (Set.right_mem_Icc.mpr (le_of_lt hab)) hcont_neg h0_mem
      obtain ⟨r, hr_mem, hr_eq⟩ := hivt
      have hr_eq0 : gPoly.eval r = 0 := by
        simp only [Polynomial.eval_neg, neg_eq_zero] at hr_eq; exact hr_eq
      have hr_gt : a < r := lt_of_le_of_ne hr_mem.1 fun h => by
        rw [← h] at hr_eq0; exact absurd hr_eq0 (ne_of_gt ha_gt)
      have hr_lt : r < b := lt_of_le_of_ne hr_mem.2 fun h => by
        rw [h] at hr_eq0; exact absurd hr_eq0 (ne_of_lt hb_lt)
      exact ⟨r, hr_gt, hr_lt, hr_eq0⟩
  have ht_mono : ∀ p q : Nat, (hp : p < R + 1) → (hq : q < R + 1) → p ≤ q →
      t ⟨p, hp⟩ ≤ t ⟨q, hq⟩ := by
    intro p q hp hq hpq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    clear hpq
    induction d with
    | zero => simp
    | succ d ih =>
        have hstep : t ⟨p + d, by omega⟩ < t ⟨p + d + 1, by omega⟩ :=
          ht_strict ⟨p + d, by omega⟩
        exact le_trans (ih (by omega)) (le_of_lt hstep)
  let rootsFn : Fin R → ℝ := fun i => Classical.choose (hroot_exists i)
  have hroots_inj : Function.Injective rootsFn := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hi := Classical.choose_spec (hroot_exists i)
      have hj := Classical.choose_spec (hroot_exists j)
      have hle := ht_mono (i.val + 1) j.val (by omega) (by omega) hlt
      have : rootsFn i < rootsFn j := lt_of_lt_of_le hi.2.1 (le_trans hle (le_of_lt hj.1))
      rw [hij] at this
      exact lt_irrefl _ this
    · have hi := Classical.choose_spec (hroot_exists i)
      have hj := Classical.choose_spec (hroot_exists j)
      have hle := ht_mono (j.val + 1) i.val (by omega) (by omega) hgt
      have : rootsFn j < rootsFn i := lt_of_lt_of_le hj.2.1 (le_trans hle (le_of_lt hi.1))
      rw [hij] at this
      exact lt_irrefl _ this
  have himg : Finset.univ.image rootsFn ⊆ gPoly.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hg_ne).mpr (Classical.choose_spec (hroot_exists i)).2.2)
  refine ⟨hg_ne, ?_⟩
  calc R = (Finset.univ : Finset (Fin R)).card := (Fintype.card_fin R).symm
    _ = (Finset.univ.image rootsFn).card := (Finset.card_image_of_injective _ hroots_inj).symm
    _ ≤ gPoly.roots.toFinset.card := Finset.card_le_card himg

/-- **Unconditional Sparse Lower Bound for `Pos_C` under Sign Alternation (`descartes_sparse_pos_lb`):**
Under the hypotheses of `aght_pos_sign_alternation_real_roots`, Descartes' Rule of Signs forces
`R ≤ 2 * (mvPolyToPoly g.toMvPoly).support.card - 1` unconditionally even with arbitrary sums of
squares `∑ c_k s_k²`. Under any conditional `RealTauBound B C`, `R ≤ B s` follows symmetrically. -/
theorem descartes_sparse_pos_lb
    (f : AlgCircuit ℝ 1) (axs : List (AlgCircuit ℝ 1))
    (π : StaticPosProof ℝ (f :: axs) [])
    (hbool0 : ∀ t : ℝ, (π.boolMults 0).eval (fun _ => t) = 0)
    (R : Nat) (t : Fin (R + 1) → ℝ)
    (ht_strict : ∀ i : Fin R, t ⟨i.val, by omega⟩ < t ⟨i.val + 1, by omega⟩)
    (haxs_zero : ∀ a ∈ axs, ∀ i : Fin (R + 1), a.eval (fun _ => t i) = 0)
    (hf_alt : ∀ i : Fin (R + 1),
      if i.val % 2 = 0 then 0 < f.eval (fun _ => t i) else f.eval (fun _ => t i) < 0) :
    let g := π.axMults[0]'(by rw [π.axLen]; simp)
    R ≤ 2 * (mvPolyToPoly g.toMvPoly).support.card - 1 := by
  intro g
  have h := aght_pos_sign_alternation_real_roots f axs π hbool0 R t ht_strict haxs_zero hf_alt
  exact le_trans h.2 (descartes_sparse_real_roots_le h.1)

end PNP.AGHTIPSAndTauConjectureCore
