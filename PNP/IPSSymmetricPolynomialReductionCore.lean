/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicProofCore
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# IPS (1999) Subset-Sum / Knapsack Polynomial System & Exact Symmetric `R`-Operator

This module develops the foundational algebraic machinery for Impagliazzo–Pudlák–Sgall's
(*Computational Complexity* 8(2):127–144, 1999) Polynomial Calculus degree analysis of the
Boolean Subset-Sum / Knapsack polynomial system over arbitrary fields `F`:

1. **Subset-Sum / Knapsack Polynomial Systems (`knapsackPolySys`, `knapsackLinSys`,
   `knapsackPCRPolySys`):**
   - Formalizes `x_i ^ 2 - x_i = 0` (`i : Fin n`) together with `∑_{i : Fin n} x_i - k = 0`
     over any commutative ring `F`, along with its twin-variable `PCR` encoding
     `knapsackPCRPolySys F n k`.
   - Characterizes satisfiability over `F^n`: a common root exists if and only if
     `∃ m : Nat, m ≤ n ∧ (m : F) = k` (`knapsackPolySys_sat_iff`), giving unsatisfiability
     whenever `KnapsackUnsatParam F n k` holds (including `k = n + 1` and `k = m + 1/2` over
     any `[CharZero F]`, and `k = n + 1` over `ZMod p` for prime `p > n + 1`).

2. **Boolean-Lattice `sl_2` Operators (`upOpF`, `downOpF`) & Hard-Lefschetz Injectivity:**
   - Represents multilinear polynomials via `MlVec F n := Finset (Fin n) → F` with canonical
     `F`-linear projection `mlProj` (annihilating every `x_i ^ 2 - x_i`) and lift `mlLift`.
   - Proves the exact `[downOpF, upOpF]` commutation relation `(downOpF ∘ upOpF - upOpF ∘ downOpF) f S
     = (n - 2 |S|) f S` and its iterated generalization `downOpF_iterate_upOpF_comm` over any
     commutative ring.
   - Deduces `upOpF_pow_injective` and `upOpF_injective_of_two_mul_lt` whenever
     `KnapsackCharCondition F n` holds (`∀ m, 1 ≤ m → m ≤ n → (m : F) ≠ 0`, i.e., `char F = 0`
     or `char F > n`).

3. **Exact IPS Degree-`d` `R`-Operator (`ipsSymReduce`) & Linear-Closure Invariance:**
   - Defines the degree-`d` Knapsack ideal slice `ipsIdealSubspace F n k d` and proves the exact
     graded intersection theorem `ipsIdealSubspace_inf_degSpace`:
     `M_d ∩ V_{d - 1} = M_{d - 1}` for all `d` with `2 * d ≤ n + 1` (i.e., `d ≤ ⌈n / 2⌉`),
     yielding `1 ∉ M_d`.
   - Constructs a nested graded complement chain `C_0 ≤ C_1 ≤ ... ≤ C_d` (`1 ∈ C_0`) and the
     idempotent `F`-linear normal-form operator `ipsSymReduce F n k d : MvPolynomial (Fin n) F →ₗ[F]
     MvPolynomial (Fin n) F` preserving `1`, annihilating all Boolean and Knapsack axioms,
     preserving degree `≤ r` for every `r ≤ d`, and satisfying the exact IPS Theorem 2.1 closure
     invariant `ips_linear_closure_invariant`:
     `ipsSymReduce F n k d (X i * p) = ipsSymReduce F n k d (X i * ipsSymReduce F n k d p)`
     whenever `p.totalDegree < d`.

4. **Symmetric Falling-Factorial Linear Functional (`ipsSymEval`):**
   - Defines `ipsSymEval F n k : MvPolynomial (Fin n) F →ₗ[F] F` sending `x_S ↦ (k)_{|S|} / (n)_{|S|}`,
     proves exact annihilation of `x_i ^ 2 - x_i` and all `p * (∑ x_i - k)` with `p.totalDegree < n`,
     and shows `ipsSymEval` factors through `ipsSymReduce F n k d`.

## References

- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall, *Lower bounds for the polynomial calculus
  and the Gröbner basis algorithm*, Computational Complexity 8(2):127–144, 1999
  (`doi:10.1007/s000370050024`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IPSSymmetricPolynomialReductionCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.AlgebraicProofCore

/-! ## Section 1: IPS Subset-Sum / Knapsack Polynomial Systems & Unsatisfiability -/

/-- Sum of all `n` variables `∑_{i : Fin n} X i` in `MvPolynomial (Fin n) F`. -/
noncomputable def knapsackSumPoly (F : Type) [CommRing F] (n : Nat) :
    MvPolynomial (Fin n) F :=
  ∑ i : Fin n, MvPolynomial.X i

/-- The Knapsack linear polynomial `∑_{i : Fin n} X i - C k` over `F`. -/
noncomputable def knapsackLinPoly (F : Type) [CommRing F] (n : Nat) (k : F) :
    MvPolynomial (Fin n) F :=
  knapsackSumPoly F n - MvPolynomial.C k

/-- Explicit list of Boolean axioms `[X 0 ^ 2 - X 0, ..., X (n - 1) ^ 2 - X (n - 1)]`. -/
noncomputable def knapsackBoolAxioms (F : Type) [CommRing F] (n : Nat) :
    List (MvPolynomial (Fin n) F) :=
  (List.finRange n).map fun i => MvPolynomial.X i ^ 2 - MvPolynomial.X i

/-- Minimal Knapsack axiom list `[∑ X i - k]` (Boolean axioms supplied by `PCStep.boolStep`). -/
noncomputable def knapsackLinSys (F : Type) [CommRing F] (n : Nat) (k : F) :
    List (MvPolynomial (Fin n) F) :=
  [knapsackLinPoly F n k]

/-- Full IPS Knapsack / Subset-Sum polynomial system `[∑ X i - k] ++ [X i ^ 2 - X i]`. -/
noncomputable def knapsackPolySys (F : Type) [CommRing F] (n : Nat) (k : F) :
    List (MvPolynomial (Fin n) F) :=
  knapsackLinPoly F n k :: knapsackBoolAxioms F n

/-- Twin-variable `PCR` Knapsack polynomial axiom `∑_{i : Fin n} X (pcrVar i true) - C k`. -/
noncomputable def knapsackPCRLinPoly (F : Type) [CommRing F] (n : Nat) (k : F) :
    MvPolynomial (Fin (2 * n)) F :=
  (∑ i : Fin n, MvPolynomial.X (pcrVar i true)) - MvPolynomial.C k

/-- Full twin-variable `PCR` Knapsack polynomial system over `Fin (2 * n)`: the Knapsack sum
axiom on positive variables together with twin complementary axioms `x_i + x̄_i - 1` and
Boolean axioms `X idx ^ 2 - X idx`. -/
noncomputable def knapsackPCRPolySys (F : Type) [CommRing F] (n : Nat) (k : F) :
    List (MvPolynomial (Fin (2 * n)) F) :=
  knapsackPCRLinPoly F n k ::
    ((List.finRange n).map (twinBoolAx F) ++ knapsackBoolAxioms F (2 * n))

/-- Parameter condition ensuring `∑_{i < n} x_i = k` has no `{0, 1}^n` solution over `F`:
`k` is not the image in `F` of any integer `m ∈ {0, 1, ..., n}`. -/
def KnapsackUnsatParam (F : Type) [CommRing F] (n : Nat) (k : F) : Prop :=
  ∀ m : Nat, m ≤ n → (m : F) ≠ k

/-- Field-characteristic condition ensuring `1, 2, ..., n` are all nonzero in `F`
(holds for every `[CharZero F]` and for `ZMod p` whenever prime `p > n`). -/
def KnapsackCharCondition (F : Type) [CommRing F] (n : Nat) : Prop :=
  ∀ m : Nat, 1 ≤ m → m ≤ n → (m : F) ≠ 0

/-- Every `CharZero` field satisfies `KnapsackCharCondition F n` for every `n`. -/
theorem knapsackCharCondition_charZero (F : Type) [Field F] [CharZero F] (n : Nat) :
    KnapsackCharCondition F n := by
  intro m hm1 _
  exact Nat.cast_ne_zero.mpr (by omega)

/-- For prime `p > n`, `ZMod p` satisfies `KnapsackCharCondition (ZMod p) n`. -/
theorem knapsackCharCondition_zmod {p n : Nat} [Fact (Nat.Prime p)] (hnp : n < p) :
    KnapsackCharCondition (ZMod p) n := by
  intro m hm1 hmn heq
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp heq
  have hle : p ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Over any `CharZero` field `F`, `k = (n + 1 : F)` satisfies `KnapsackUnsatParam F n k`. -/
theorem knapsackUnsatParam_charZero_succ (F : Type) [Field F] [CharZero F] (n : Nat) :
    KnapsackUnsatParam F n ((n + 1 : Nat) : F) := by
  intro m hm heq
  have hnat : m = n + 1 := Nat.cast_injective heq
  omega

/-- Over any `CharZero` field `F`, any half-integer `k = (r : F) + (2 : F)⁻¹` satisfies
`KnapsackUnsatParam F n k`. -/
theorem knapsackUnsatParam_charZero_half (F : Type) [Field F] [CharZero F] (n r : Nat) :
    KnapsackUnsatParam F n ((r : F) + (2 : F)⁻¹) := by
  intro m _ heq
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have hmul : (2 : F) * (m : F) = (2 : F) * ((r : F) + (2 : F)⁻¹) := congrArg (2 * ·) heq
  have hinv : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have hsimp : ((2 * m : Nat) : F) = ((2 * r + 1 : Nat) : F) := by
    push_cast
    rw [hmul, mul_add, hinv]
  have hnat : 2 * m = 2 * r + 1 := Nat.cast_injective hsimp
  omega

/-- Over `ZMod p` for prime `p` with `n + 1 < p`, `k = ((n + 1 : Nat) : ZMod p)` satisfies
`KnapsackUnsatParam (ZMod p) n k`. -/
theorem knapsackUnsatParam_zmod_succ {p n : Nat} [Fact (Nat.Prime p)] (hnp : n + 1 < p) :
    KnapsackUnsatParam (ZMod p) n ((n + 1 : Nat) : ZMod p) := by
  intro m hm heq
  have hsub : (((n + 1 - m : Nat) : ZMod p)) = 0 := by
    rw [Nat.cast_sub (by omega), sub_eq_zero]
    exact heq.symm
  have hdvd : p ∣ n + 1 - m := (ZMod.natCast_eq_zero_iff (n + 1 - m) p).mp hsub
  have hle : p ≤ n + 1 - m := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem totalDegree_neg_eq {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by
    ext m
    simp [MvPolynomial.mem_support_iff]
  dsimp only [MvPolynomial.totalDegree]
  rw [hsupp]

/-- `knapsackLinPoly F n k` has total degree at most `1`. -/
theorem polyDeg_knapsackLinPoly_le (F : Type) [CommRing F] (n : Nat) (k : F) :
    polyDeg (knapsackLinPoly F n k) ≤ 1 := by
  dsimp only [knapsackLinPoly, knapsackSumPoly, polyDeg]
  rw [sub_eq_add_neg]
  have hadd := MvPolynomial.totalDegree_add
    (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F)) (-MvPolynomial.C k)
  have hneg : (-MvPolynomial.C k : MvPolynomial (Fin n) F).totalDegree = 0 := by
    rw [← map_neg, MvPolynomial.totalDegree_C]
  have hsum : (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F)).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    apply Finset.sup_le
    intro i _
    exact polyDeg_X_le (R := F) i
  omega

/-- Every polynomial in `knapsackPolySys F n k` has total degree at most `2`. -/
theorem polyDeg_mem_knapsackPolySys_le (F : Type) [CommRing F] (n : Nat) (k : F)
    {f : MvPolynomial (Fin n) F} (hf : f ∈ knapsackPolySys F n k) :
    polyDeg f ≤ 2 := by
  rcases List.mem_cons.mp hf with rfl | hbool
  · exact le_trans (polyDeg_knapsackLinPoly_le F n k) (by omega)
  · rcases List.mem_map.mp hbool with ⟨i, _, rfl⟩
    dsimp only [polyDeg]
    rw [sub_eq_add_neg]
    have hadd := MvPolynomial.totalDegree_add
      (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) F) (-MvPolynomial.X i)
    have hpow := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin n) F) 2
    have hx := polyDeg_X_le (R := F) i
    dsimp only [polyDeg] at hx
    have hneg : (-MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
      rw [totalDegree_neg_eq]
      exact hx
    omega

/-- Exact satisfiability characterization of `knapsackPolySys F n k` over any field `F`:
a common zero `x : Fin n → F` exists iff `k` equals `(m : F)` for some `m ≤ n`. -/
theorem knapsackPolySys_sat_iff (F : Type) [Field F] (n : Nat) (k : F) :
    (∃ x : Fin n → F, ∀ f ∈ knapsackPolySys F n k, MvPolynomial.eval x f = 0) ↔
      ∃ m : Nat, m ≤ n ∧ (m : F) = k := by
  constructor
  · rintro ⟨x, hx⟩
    have hbool : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
      intro i
      have hmem : (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) F) ∈
          knapsackPolySys F n k :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      have hev := hx _ hmem
      simp only [map_sub, map_pow, MvPolynomial.eval_X] at hev
      have hfac : x i * (x i - 1) = 0 := by
        calc
          x i * (x i - 1) = x i ^ 2 - x i := by ring
          _ = 0 := hev
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    let S : Finset (Fin n) := Finset.univ.filter fun i => x i = 1
    refine ⟨S.card, by simpa using Finset.card_le_univ S, ?_⟩
    have hlin := hx _ List.mem_cons_self
    simp only [knapsackLinPoly, knapsackSumPoly, map_sub, map_sum, MvPolynomial.eval_X,
      MvPolynomial.eval_C, sub_eq_zero] at hlin
    have hsum_eq : ∑ i : Fin n, x i = (S.card : F) := by
      calc
        ∑ i : Fin n, x i = ∑ i : Fin n, (if i ∈ S then (1 : F) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hbool i with h0 | h1
          · by_cases h10 : (1 : F) = 0
            · exact absurd h10 one_ne_zero
            · simp [S, h0, h10]
          · simp [S, h1]
        _ = (S.card : F) := by simp
    rw [← hsum_eq, hlin]
  · rintro ⟨m, hmn, rfl⟩
    let x : Fin n → F := fun i => if i.val < m then 1 else 0
    refine ⟨x, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hbool
    · simp only [knapsackLinPoly, knapsackSumPoly, map_sub, map_sum, MvPolynomial.eval_X,
        MvPolynomial.eval_C, sub_eq_zero, x]
      let T : Finset (Fin n) := Finset.univ.filter fun i => i.val < m
      have hcard : T.card = m := by
        have hbij : T.card = (Finset.range m).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h
            exact Fin.ext h
          · intro j hj
            have hjm : j < m := Finset.mem_range.mp hj
            exact ⟨⟨j, Nat.lt_of_lt_of_le hjm hmn⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
        simpa using hbij
      calc
        ∑ i : Fin n, (if i.val < m then (1 : F) else 0) = (T.card : F) := by
          simp [T]
        _ = (m : F) := by rw [hcard]
    · rcases List.mem_map.mp hbool with ⟨i, _, rfl⟩
      simp only [map_sub, map_pow, MvPolynomial.eval_X, x]
      split_ifs <;> ring

/-- Whenever `KnapsackUnsatParam F n k` holds, `knapsackPolySys F n k` has no common zero
in `F^n`. -/
theorem knapsackPolySys_unsat {F : Type} [Field F] {n : Nat} {k : F}
    (hk : KnapsackUnsatParam F n k) :
    ¬ ∃ x : Fin n → F, ∀ f ∈ knapsackPolySys F n k, MvPolynomial.eval x f = 0 := by
  rw [knapsackPolySys_sat_iff]
  rintro ⟨m, hm, heq⟩
  exact hk m hm heq

/-- Under `pcrToPcHom F n`, `knapsackPCRLinPoly F n k` maps to `knapsackLinPoly F n k`. -/
theorem pcrToPcHom_knapsackPCRLinPoly (F : Type) [CommRing F] (n : Nat) (k : F) :
    pcrToPcHom F n (knapsackPCRLinPoly F n k) = knapsackLinPoly F n k := by
  dsimp only [knapsackPCRLinPoly, knapsackLinPoly, knapsackSumPoly]
  rw [map_sub, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [pcrToPcHom]
  · simp [pcrToPcHom]

/-- Under `pcrToPcHom F n`, every `twinBoolAx F i` maps to `0`. -/
theorem pcrToPcHom_twinBoolAx (F : Type) [CommRing F] {n : Nat} (i : Fin n) :
    pcrToPcHom F n (twinBoolAx F i) = 0 := by
  dsimp only [twinBoolAx]
  simp only [map_sub, map_add, map_one, pcrToPcHom, MvPolynomial.aeval_X,
    pcrPol_pcrVar, pcrUnvar_pcrVar, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Whenever `KnapsackUnsatParam F n k` holds, `knapsackPCRPolySys F n k` has no common zero
in `F^{2n}`. -/
theorem knapsackPCRPolySys_unsat {F : Type} [Field F] {n : Nat} {k : F}
    (hk : KnapsackUnsatParam F n k) :
    ¬ ∃ y : Fin (2 * n) → F, ∀ f ∈ knapsackPCRPolySys F n k, MvPolynomial.eval y f = 0 := by
  rintro ⟨y, hy⟩
  apply knapsackPolySys_unsat hk
  refine ⟨fun i => y (pcrVar i true), fun f hf => ?_⟩
  rcases List.mem_cons.mp hf with rfl | hbool
  · have hlin := hy _ List.mem_cons_self
    simpa [knapsackPCRLinPoly, knapsackLinPoly, knapsackSumPoly] using hlin
  · rcases List.mem_map.mp hbool with ⟨i, _, rfl⟩
    have hmem : (MvPolynomial.X (pcrVar i true) ^ 2 - MvPolynomial.X (pcrVar i true) :
        MvPolynomial (Fin (2 * n)) F) ∈ knapsackPCRPolySys F n k :=
      List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨pcrVar i true, List.mem_finRange _, rfl⟩))
    simpa using hy _ hmem

/-! ## Section 2: Multilinear Vector Space, `mlProj`/`mlLift`, and Boolean-Lattice `sl_2` Operators -/

/-- Multilinear polynomial coefficient vector over `Finset (Fin n)` with coefficients in `F`. -/
abbrev MlVec (F : Type) (n : Nat) : Type := Finset (Fin n) → F

/-- Indicator basis vector `x_S` in `MlVec F n`. -/
def mlBasis {F : Type} [CommRing F] {n : Nat} (S : Finset (Fin n)) : MlVec F n :=
  fun T => if T = S then 1 else 0

/-- Evaluation of `mlBasis S` at `T`. -/
@[simp] theorem mlBasis_apply {F : Type} [CommRing F] {n : Nat} (S T : Finset (Fin n)) :
    mlBasis (F := F) S T = if T = S then 1 else 0 := rfl

/-- Monomial multiplication by variable `X i` in the multilinear quotient `MlVec F n`:
`(mlMulVarF i f) T = if i ∈ T then f T + f (T.erase i) else 0`. -/
def mlMulVarF {F : Type} [CommRing F] {n : Nat} (i : Fin n) :
    MlVec F n →ₗ[F] MlVec F n where
  toFun f T := if i ∈ T then f T + f (T.erase i) else 0
  map_add' f g := by
    funext T
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext T
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Action of `mlMulVarF i` on basis vector `mlBasis S`: maps `x_S` to `x_{insert i S}`. -/
theorem mlMulVarF_mlBasis {F : Type} [CommRing F] {n : Nat} (i : Fin n) (S : Finset (Fin n)) :
    mlMulVarF (F := F) i (mlBasis S) = mlBasis (insert i S) := by
  funext T
  dsimp only [mlMulVarF, LinearMap.coe_mk, AddHom.coe_mk, mlBasis]
  by_cases hiT : i ∈ T
  · simp only [hiT, ↓reduceIte]
    by_cases hTS : T = insert i S
    · subst hTS
      by_cases hiS : i ∈ S
      · have heq : insert i S = S := Finset.insert_eq_of_mem hiS
        have hne : S.erase i ≠ S := by
          intro h
          have hmem : i ∈ S.erase i := by rw [h]; exact hiS
          exact (Finset.notMem_erase i S) hmem
        simp only [heq, hne, ↓reduceIte, add_zero]
      · have hne : insert i S ≠ S := by
          intro h
          exact hiS (h ▸ Finset.mem_insert_self i S)
        have her : (insert i S).erase i = S := Finset.erase_insert hiS
        simp only [hne, her, ↓reduceIte, zero_add]
    · have h1 : T ≠ S := by
        intro h
        subst h
        exact hTS (Finset.insert_eq_of_mem hiT).symm
      have h2 : T.erase i ≠ S := by
        intro h
        exact hTS (by rw [← h, Finset.insert_erase hiT])
      simp [hTS, h1, h2]
  · simp only [hiT, ↓reduceIte]
    have hne : T ≠ insert i S := fun h => hiT (h ▸ Finset.mem_insert_self i S)
    simp [hne]

/-- Canonical `F`-linear multilinear projection `MvPolynomial (Fin n) F →ₗ[F] MlVec F n`
clamping every positive exponent to `1`. -/
noncomputable def mlProj (F : Type) [CommRing F] {n : Nat} :
    MvPolynomial (Fin n) F →ₗ[F] MlVec F n where
  toFun p S := ∑ μ ∈ p.support with μ.support = S, p.coeff μ
  map_add' p q := by
    funext S
    dsimp only [Pi.add_apply]
    let U := p.support ∪ q.support
    have hpq : ∑ μ ∈ (p + q).support with μ.support = S, (p + q).coeff μ =
        ∑ μ ∈ U with μ.support = S, (p + q).coeff μ := by
      refine Finset.sum_subset (Finset.filter_subset_filter _ MvPolynomial.support_add) ?_
      intro μ hμ hnot
      have hns : μ ∉ (p + q).support := fun hs =>
        hnot (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp hμ).2⟩)
      exact MvPolynomial.notMem_support_iff.mp hns
    have hp : ∑ μ ∈ p.support with μ.support = S, p.coeff μ =
        ∑ μ ∈ U with μ.support = S, p.coeff μ := by
      refine Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left) ?_
      intro μ hμ hnot
      have hns : μ ∉ p.support := fun hs =>
        hnot (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp hμ).2⟩)
      exact MvPolynomial.notMem_support_iff.mp hns
    have hq : ∑ μ ∈ q.support with μ.support = S, q.coeff μ =
        ∑ μ ∈ U with μ.support = S, q.coeff μ := by
      refine Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_right) ?_
      intro μ hμ hnot
      have hns : μ ∉ q.support := fun hs =>
        hnot (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp hμ).2⟩)
      exact MvPolynomial.notMem_support_iff.mp hns
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c p := by
    funext S
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsub : ∑ μ ∈ (c • p).support with μ.support = S, (c • p).coeff μ =
        ∑ μ ∈ p.support with μ.support = S, (c • p).coeff μ := by
      refine Finset.sum_subset (Finset.filter_subset_filter _ MvPolynomial.support_smul) ?_
      intro μ hμ hnot
      have hns : μ ∉ (c • p).support := fun hs =>
        hnot (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp hμ).2⟩)
      exact MvPolynomial.notMem_support_iff.mp hns
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]

/-- Action of `mlProj` on a single monomial `MvPolynomial.monomial μ c`. -/
@[simp] theorem mlProj_monomial {F : Type} [CommRing F] {n : Nat}
    (μ : Fin n →₀ Nat) (c : F) :
    mlProj F (MvPolynomial.monomial μ c) = c • mlBasis μ.support := by
  funext S
  dsimp only [mlProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, mlBasis]
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.monomial μ c).support = {μ} := by
      ext ν
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hc, eq_comm]
    rw [hsupp]
    by_cases hS : S = μ.support
    · subst hS
      simp [MvPolynomial.coeff_monomial]
    · have hne : μ.support ≠ S := Ne.symm hS
      simp [hS, hne]

/-- `mlProj F 1 = mlBasis ∅`. -/
@[simp] theorem mlProj_one (F : Type) [CommRing F] {n : Nat} :
    mlProj F (1 : MvPolynomial (Fin n) F) = mlBasis ∅ := by
  have h1 : (1 : MvPolynomial (Fin n) F) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, mlProj_monomial, one_smul, Finsupp.support_zero]

/-- `mlProj F (MvPolynomial.C c) = c • mlBasis ∅`. -/
@[simp] theorem mlProj_C (F : Type) [CommRing F] {n : Nat} (c : F) :
    mlProj F (MvPolynomial.C c : MvPolynomial (Fin n) F) = c • mlBasis ∅ := by
  rw [MvPolynomial.C_eq_smul_one, map_smul, mlProj_one]

/-- `mlProj F (MvPolynomial.X i) = mlBasis {i}`. -/
@[simp] theorem mlProj_X (F : Type) [CommRing F] {n : Nat} (i : Fin n) :
    mlProj F (MvPolynomial.X i : MvPolynomial (Fin n) F) = mlBasis {i} := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  rw [hX, mlProj_monomial, one_smul]
  have hs : (Finsupp.single i 1).support = {i} := by
    ext j
    simp [Finsupp.single_apply, eq_comm]
  rw [hs]

/-- `mlProj F (X i * p) = mlMulVarF i (mlProj F p)`. -/
theorem mlProj_mul_X (F : Type) [CommRing F] {n : Nat} (i : Fin n)
    (p : MvPolynomial (Fin n) F) :
    mlProj F (MvPolynomial.X i * p) = mlMulVarF i (mlProj F p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial μ c =>
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F) =
          MvPolynomial.monomial (Finsupp.single i 1) 1 := by
        rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
      rw [hX, MvPolynomial.monomial_mul_monomial, one_mul, mlProj_monomial, mlProj_monomial,
        map_smul, mlMulVarF_mlBasis]
      have hsupp : (Finsupp.single i 1 + μ).support = insert i μ.support := by
        ext j
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
          Finset.mem_insert]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      rw [hsupp]
  | add p q ihp ihq =>
      rw [mul_add, map_add, map_add, map_add, ihp, ihq]

/-- `mlProj F` annihilates every Boolean axiom `X i ^ 2 - X i`. -/
@[simp] theorem mlProj_boolAx (F : Type) [CommRing F] {n : Nat} (i : Fin n) :
    mlProj F (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) F) = 0 := by
  rw [map_sub, sq, mlProj_mul_X, mlProj_X, mlMulVarF_mlBasis, Finset.insert_eq_of_mem
    (Finset.mem_singleton_self i), sub_self]

/-- `mlProj F` annihilates every multiple `q * (X i ^ 2 - X i)`. -/
theorem mlProj_mul_boolAx (F : Type) [CommRing F] {n : Nat}
    (q : MvPolynomial (Fin n) F) (i : Fin n) :
    mlProj F (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
  have h1 : q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
      MvPolynomial.X i * (MvPolynomial.X i * q) - MvPolynomial.X i * q := by ring
  rw [h1, map_sub, mlProj_mul_X, mlProj_mul_X]
  funext T
  dsimp only [Pi.sub_apply, mlMulVarF, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases hiT : i ∈ T
  · simp [hiT, Finset.notMem_erase]
  · simp [hiT]

/-- If `p.totalDegree ≤ d`, then `mlProj F p` is supported on subsets of size `≤ d`. -/
theorem mlProj_eq_zero_of_totalDegree_lt {F : Type} [CommRing F] {n d : Nat}
    {p : MvPolynomial (Fin n) F} (hdeg : p.totalDegree ≤ d) {S : Finset (Fin n)}
    (hS : d < S.card) : mlProj F p S = 0 := by
  dsimp only [mlProj, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro μ hμ
  obtain ⟨hsupp, heq⟩ := Finset.mem_filter.mp hμ
  have hle_sum : μ.support.card ≤ μ.sum fun _ e => e := by
    calc
      μ.support.card = ∑ _ ∈ μ.support, (1 : Nat) := by simp
      _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
      _ = μ.sum fun _ e => e := rfl
  have hsum_le : (μ.sum fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hsupp
  rw [heq] at hle_sum
  omega

/-- Monomial product `∏ i ∈ S, X i` for a finite variable subset `S : Finset (Fin n)`. -/
noncomputable def subsetMono (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    MvPolynomial (Fin n) F :=
  ∏ i ∈ S, MvPolynomial.X i

/-- `subsetMono F S` equals `MvPolynomial.monomial (indicator S) 1`. -/
theorem subsetMono_eq_monomial (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    subsetMono F S = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i =>
      if i ∈ S then 1 else 0) 1 := by
  induction S using Finset.induction with
  | empty =>
      simp only [subsetMono, Finset.prod_empty]
      have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin n => (0 : Nat)) = 0 := by
        ext i; simp
      simpa using (congrArg (fun m => MvPolynomial.monomial m (1 : F)) h0).symm
  | @insert a s ha ih =>
      rw [subsetMono, Finset.prod_insert ha, ← subsetMono, ih]
      have hX : (MvPolynomial.X a : MvPolynomial (Fin n) F) =
          MvPolynomial.monomial (Finsupp.single a 1) 1 := by
        rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]
      rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
      apply congrArg (fun m => MvPolynomial.monomial m (1 : F))
      ext i
      simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
      change (if a = i then 1 else 0) + (if i ∈ s then 1 else 0) =
        if i = a ∨ i ∈ s then 1 else 0
      by_cases hia : a = i
      · subst hia; simp [ha]
      · have hne : i ≠ a := Ne.symm hia
        simp [hia, hne]

/-- `mlProj F (subsetMono F S) = mlBasis S`. -/
@[simp] theorem mlProj_subsetMono (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    mlProj F (subsetMono F S) = mlBasis S := by
  rw [subsetMono_eq_monomial, mlProj_monomial, one_smul]
  congr 1
  ext i
  simp

/-- `subsetMono F S` has total degree at most `S.card`. -/
theorem totalDegree_subsetMono_le (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    (subsetMono F S).totalDegree ≤ S.card := by
  rw [subsetMono_eq_monomial]
  refine le_trans (MvPolynomial.totalDegree_monomial_le _ (1 : F)) ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp

/-- Canonical `F`-linear lift `MlVec F n →ₗ[F] MvPolynomial (Fin n) F` sending `f` to
`∑ S, C (f S) * ∏ i ∈ S, X i`. -/
noncomputable def mlLift (F : Type) [CommRing F] {n : Nat} :
    MlVec F n →ₗ[F] MvPolynomial (Fin n) F where
  toFun f := ∑ S : Finset (Fin n), MvPolynomial.C (f S) * subsetMono F S
  map_add' f g := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, Finset.mul_sum, mul_assoc]

/-- `mlLift F (mlBasis S) = subsetMono F S`. -/
@[simp] theorem mlLift_mlBasis (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    mlLift F (mlBasis S) = subsetMono F S := by
  dsimp only [mlLift, LinearMap.coe_mk, AddHom.coe_mk, mlBasis]
  have h : (∑ T : Finset (Fin n),
      MvPolynomial.C (if T = S then (1 : F) else 0) * subsetMono F T) =
      ∑ T : Finset (Fin n), if T = S then subsetMono F S else 0 := by
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T = S
    · subst hT; simp
    · simp [hT]
  rw [h, Finset.sum_ite_eq']
  simp

/-- `mlLift F (mlBasis ∅) = 1`. -/
@[simp] theorem mlLift_mlBasis_empty (F : Type) [CommRing F] {n : Nat} :
    mlLift F (mlBasis (∅ : Finset (Fin n))) = 1 := by
  rw [mlLift_mlBasis, subsetMono, Finset.prod_empty]

/-- Right-inverse identity `mlProj F (mlLift F f) = f`. -/
@[simp] theorem mlProj_mlLift (F : Type) [CommRing F] {n : Nat} (f : MlVec F n) :
    mlProj F (mlLift F f) = f := by
  dsimp only [mlLift, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  funext T
  simp only [Finset.sum_apply]
  have h : ∀ S : Finset (Fin n),
      mlProj F (MvPolynomial.C (f S) * subsetMono F S) T = if S = T then f T else 0 := by
    intro S
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, mlProj_subsetMono]
    dsimp only [Pi.smul_apply, smul_eq_mul, mlBasis]
    by_cases hST : S = T
    · subst hST; simp
    · have hne : T ≠ S := Ne.symm hST
      simp [hST, hne]
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  simp

/-- If `f : MlVec F n` vanishes above cardinality `d`, then `(mlLift F f).totalDegree ≤ d`. -/
theorem totalDegree_mlLift_le {F : Type} [CommRing F] {n d : Nat} {f : MlVec F n}
    (hf : ∀ S : Finset (Fin n), d < S.card → f S = 0) :
    (mlLift F f).totalDegree ≤ d := by
  dsimp only [mlLift, LinearMap.coe_mk, AddHom.coe_mk]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro S _
  by_cases hS : S.card ≤ d
  · have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (f S)) (subsetMono F S)
    have hC : (MvPolynomial.C (f S) : MvPolynomial (Fin n) F).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hs := totalDegree_subsetMono_le F S
    omega
  · have hfz : f S = 0 := hf S (by omega)
    simp [hfz]

/-- Up-operator `U : MlVec F n →ₗ[F] MlVec F n` on the Boolean lattice:
`(upOpF f) T = ∑ i ∈ T, f (T.erase i)`, corresponding to `x_S ↦ ∑_{j ∉ S} x_{S ∪ {j}}`. -/
def upOpF {F : Type} [CommRing F] {n : Nat} : MlVec F n →ₗ[F] MlVec F n where
  toFun f T := ∑ i ∈ T, f (T.erase i)
  map_add' f g := by
    funext T
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    funext T
    simp [Finset.mul_sum]

/-- Down-operator `D : MlVec F n →ₗ[F] MlVec F n` on the Boolean lattice:
`(downOpF f) S = ∑ j ∈ Finset.univ \ S, f (insert j S)`, corresponding to
`x_T ↦ ∑_{i ∈ T} x_{T \ {i}}`. -/
def downOpF {F : Type} [CommRing F] {n : Nat} : MlVec F n →ₗ[F] MlVec F n where
  toFun f S := ∑ j ∈ Finset.univ \ S, f (insert j S)
  map_add' f g := by
    funext S
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    funext S
    change ∑ j ∈ Finset.univ \ S, c * f (insert j S) = c * ∑ j ∈ Finset.univ \ S, f (insert j S)
    rw [Finset.mul_sum]

/-- Homogeneity predicate on `MlVec F n`: `f` is supported exclusively on subsets of size `t`. -/
def IsHomogMlVec {F : Type} [CommRing F] {n : Nat} (t : Nat) (f : MlVec F n) : Prop :=
  ∀ S : Finset (Fin n), S.card ≠ t → f S = 0

/-- `upOpF` maps degree-`t` homogeneous vectors to degree-`(t + 1)` homogeneous vectors. -/
theorem isHomogMlVec_upOpF {F : Type} [CommRing F] {n t : Nat} {f : MlVec F n}
    (hf : IsHomogMlVec t f) : IsHomogMlVec (t + 1) (upOpF f) := by
  intro T hT
  dsimp only [upOpF, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i hi
  apply hf
  have hc := Finset.card_erase_of_mem hi
  have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨i, hi⟩
  omega

/-- Iterated `upOpF^[r]` maps degree-`t` homogeneous vectors to degree-`(t + r)` homogeneous
vectors. -/
theorem isHomogMlVec_iterate_upOpF {F : Type} [CommRing F] {n t : Nat} :
    ∀ (r : Nat) {f : MlVec F n}, IsHomogMlVec t f → IsHomogMlVec (t + r) (upOpF^[r] f)
  | 0, _, hf => by simpa using hf
  | r + 1, _, hf => by
      rw [Function.iterate_succ_apply', show t + (r + 1) = (t + r) + 1 by omega]
      exact isHomogMlVec_upOpF (isHomogMlVec_iterate_upOpF r hf)

/-- `downOpF` maps degree-`(t + 1)` homogeneous vectors to degree-`t` homogeneous vectors. -/
theorem isHomogMlVec_downOpF {F : Type} [CommRing F] {n t : Nat} {f : MlVec F n}
    (hf : IsHomogMlVec (t + 1) f) : IsHomogMlVec t (downOpF f) := by
  intro S hS
  dsimp only [downOpF, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro j hj
  have hnj : j ∉ S := (Finset.mem_sdiff.mp hj).2
  apply hf
  rw [Finset.card_insert_of_notMem hnj]
  omega

/-- Exact `sl_2` commutation identity on the Boolean lattice over any commutative ring `F`:
`(downOpF (upOpF f) - upOpF (downOpF f)) S = ((n : F) - 2 * (S.card : F)) * f S`. -/
theorem downOpF_upOpF_comm {F : Type} [CommRing F] {n : Nat}
    (f : MlVec F n) (S : Finset (Fin n)) :
    downOpF (upOpF f) S - upOpF (downOpF f) S = ((n : F) - 2 * (S.card : F)) * f S := by
  have hDU : downOpF (upOpF f) S =
      ((n - S.card : Nat) : F) * f S +
        ∑ j ∈ Finset.univ \ S, ∑ i ∈ S, f (insert j (S.erase i)) := by
    dsimp only [downOpF, upOpF, LinearMap.coe_mk, AddHom.coe_mk]
    have hstep : ∀ j ∈ Finset.univ \ S,
        ∑ i ∈ insert j S, f ((insert j S).erase i) =
          f S + ∑ i ∈ S, f (insert j (S.erase i)) := by
      intro j hj
      have hnj : j ∉ S := (Finset.mem_sdiff.mp hj).2
      rw [Finset.sum_insert hnj, Finset.erase_insert hnj]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ j := fun h => hnj (h ▸ hi)
      rw [Finset.erase_insert_of_ne (Ne.symm hne)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hUD : upOpF (downOpF f) S =
      (S.card : F) * f S +
        ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, f (insert j (S.erase i)) := by
    dsimp only [downOpF, upOpF, LinearMap.coe_mk, AddHom.coe_mk]
    have hstep : ∀ i ∈ S,
        ∑ j ∈ Finset.univ \ S.erase i, f (insert j (S.erase i)) =
          f S + ∑ j ∈ Finset.univ \ S, f (insert j (S.erase i)) := by
      intro i hi
      have hsplit : Finset.univ \ S.erase i = insert i (Finset.univ \ S) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_insert, not_and, not_not]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hji]
      have hni : i ∉ Finset.univ \ S := by simp [hi]
      rw [hsplit, Finset.sum_insert hni, Finset.insert_erase hi]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hDU, hUD, Finset.sum_comm]
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [Nat.cast_sub hle]
  ring

/-- Iterated `sl_2` commutation identity on degree-`t` homogeneous vectors over any commutative
ring `F`:
`(downOpF (upOpF^[r + 1] f) - upOpF^[r + 1] (downOpF f)) S =
  ((r + 1 : F) * ((n : F) - 2 * (t : F) - (r : F))) * (upOpF^[r] f) S`. -/
theorem downOpF_iterate_upOpF_comm {F : Type} [CommRing F] {n t : Nat} :
    ∀ (r : Nat) {f : MlVec F n}, IsHomogMlVec t f → ∀ S : Finset (Fin n),
      downOpF (upOpF^[r + 1] f) S - upOpF^[r + 1] (downOpF f) S =
        (((r + 1 : Nat) : F) * ((n : F) - 2 * (t : F) - (r : F))) * (upOpF^[r] f) S
  | 0, f, hf, S => by
      simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero,
        sub_zero, Nat.cast_one, one_mul]
      rw [downOpF_upOpF_comm f S]
      by_cases hcard : S.card = t
      · rw [hcard]
      · rw [hf S hcard, mul_zero, mul_zero]
  | r + 1, f, hf, S => by
      have hcomm1 := downOpF_upOpF_comm (upOpF^[r + 1] f) S
      have ih := downOpF_iterate_upOpF_comm r hf
      have hhom : IsHomogMlVec (t + (r + 1)) (upOpF^[r + 1] f) :=
        isHomogMlVec_iterate_upOpF (r + 1) hf
      have h1 : downOpF (upOpF^[r + 2] f) S - upOpF (downOpF (upOpF^[r + 1] f)) S =
          ((n : F) - 2 * ((t + (r + 1) : Nat) : F)) * (upOpF^[r + 1] f) S := by
        rw [Function.iterate_succ_apply' upOpF (r + 1) f, hcomm1]
        by_cases hcard : S.card = t + (r + 1)
        · rw [hcard]
        · rw [hhom S hcard, mul_zero, mul_zero]
      have h2 : upOpF (downOpF (upOpF^[r + 1] f)) S - upOpF^[r + 2] (downOpF f) S =
          (((r + 1 : Nat) : F) * ((n : F) - 2 * (t : F) - (r : F))) * (upOpF^[r + 1] f) S := by
        rw [Function.iterate_succ_apply' upOpF (r + 1) (downOpF f)]
        have hlin : upOpF (downOpF (upOpF^[r + 1] f)) S - upOpF (upOpF^[r + 1] (downOpF f)) S =
            upOpF (downOpF (upOpF^[r + 1] f) - upOpF^[r + 1] (downOpF f)) S := by
          rw [map_sub]; rfl
        rw [hlin]
        have hfun : downOpF (upOpF^[r + 1] f) - upOpF^[r + 1] (downOpF f) =
            ((((r + 1 : Nat) : F) * ((n : F) - 2 * (t : F) - (r : F)))) • (upOpF^[r] f) := by
          funext T
          exact ih T
        rw [hfun, map_smul, ← Function.iterate_succ_apply' upOpF r f]
        rfl
      have hsum : downOpF (upOpF^[r + 2] f) S - upOpF^[r + 2] (downOpF f) S =
          (downOpF (upOpF^[r + 2] f) S - upOpF (downOpF (upOpF^[r + 1] f)) S) +
          (upOpF (downOpF (upOpF^[r + 1] f)) S - upOpF^[r + 2] (downOpF f) S) := by ring
      rw [hsum, h1, h2]
      push_cast
      ring

/-- Iterated `upOpF^[r]` applied to `mlBasis ∅` equals `(r! : F)` on every subset of size `r`. -/
theorem iterate_upOpF_mlBasis_empty {F : Type} [CommRing F] {n : Nat} :
    ∀ (r : Nat) (T : Finset (Fin n)),
      upOpF^[r] (mlBasis (F := F) ∅) T = if T.card = r then (r.factorial : F) else 0
  | 0, T => by
      simp only [Function.iterate_zero, id_eq, mlBasis, Nat.factorial_zero, Nat.cast_one]
      by_cases hT : T = ∅
      · subst hT; simp
      · have hc : T.card ≠ 0 := by intro h; exact hT (Finset.card_eq_zero.mp h)
        simp [hT, hc]
  | r + 1, T => by
      rw [Function.iterate_succ_apply']
      change ∑ i ∈ T, upOpF^[r] (mlBasis (F := F) ∅) (T.erase i) =
        if T.card = r + 1 then ((r + 1).factorial : F) else 0
      have hterm : ∀ i ∈ T,
          upOpF^[r] (mlBasis (F := F) ∅) (T.erase i) =
            if T.card = r + 1 then (r.factorial : F) else 0 := by
        intro i hi
        rw [iterate_upOpF_mlBasis_empty r (T.erase i), Finset.card_erase_of_mem hi]
        have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨i, hi⟩
        by_cases hT : T.card = r + 1
        · have hsub : T.card - 1 = r := by omega
          simp [hT, hsub]
        · have hsub : T.card - 1 ≠ r := by omega
          simp [hT, hsub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      by_cases hT : T.card = r + 1
      · simp only [hT, ↓reduceIte]
        rw [Nat.factorial_succ]
        push_cast; ring
      · simp [hT]

/-- Hard-Lefschetz / Gottlieb injectivity of `upOpF^[r]` on degree-`t` homogeneous vectors
whenever `2 * t + r ≤ n` and `KnapsackCharCondition F n` holds (`1, ..., n` nonzero in `F`). -/
theorem upOpF_pow_injective {F : Type} [Field F] {n : Nat}
    (hchar : KnapsackCharCondition F n) :
    ∀ (t r : Nat), 2 * t + r ≤ n →
      ∀ f : MlVec F n, IsHomogMlVec t f → upOpF^[r] f = 0 → f = 0 := by
  intro t
  induction t with
  | zero =>
      intro r hr f hf hzero
      have hf_eq : f = (f ∅) • mlBasis (F := F) ∅ := by
        funext S
        dsimp only [Pi.smul_apply, smul_eq_mul, mlBasis]
        by_cases hS : S = ∅
        · subst hS; simp
        · have hc : S.card ≠ 0 := fun h => hS (Finset.card_eq_zero.mp h)
          simp [hS, hf S hc]
      have hscale : ∀ (k : Nat) (c : F) (g : MlVec F n), upOpF^[k] (c • g) = c • upOpF^[k] g := by
        intro k c g
        induction k with
        | zero => rfl
        | succ k' ihk => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, map_smul]
      rw [hf_eq, hscale] at hzero
      let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < r
      have hTcard : T.card = r := by
        have hbij : T.card = (Finset.range r).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro j hj
            have hjr : j < r := Finset.mem_range.mp hj
            exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr⟩, rfl⟩
        simpa using hbij
      have hev := congrFun hzero T
      simp only [Pi.smul_apply, smul_eq_mul, iterate_upOpF_mlBasis_empty, hTcard, ↓reduceIte,
        Pi.zero_apply] at hev
      have hfact_ne : ∀ m : Nat, m ≤ n → ((m.factorial : Nat) : F) ≠ 0 := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m' ihm =>
            intro hm
            rw [Nat.factorial_succ, Nat.cast_mul]
            exact mul_ne_zero (hchar (m' + 1) (by omega) hm) (ihm (by omega))
      have hc0 : f ∅ = 0 := (mul_eq_zero.mp hev).resolve_right (hfact_ne r (by omega))
      rw [hf_eq, hc0, zero_smul]
  | succ t' iht =>
      intro r
      induction r with
      | zero =>
          intro _ f _ hzero
          simpa using hzero
      | succ r' ihr =>
          intro hr f hf hzero
          have hcomm := downOpF_iterate_upOpF_comm r' hf
          have hU_Df : upOpF^[r' + 2] (downOpF f) = 0 := by
            have hstep : upOpF^[r' + 1] (downOpF f) =
                -((((r' + 1 : Nat) : F) * ((n : F) - 2 * ((t' + 1 : Nat) : F) - (r' : F))) •
                  upOpF^[r'] f) := by
              funext S
              have hS := hcomm S
              rw [hzero, map_zero] at hS
              dsimp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hS ⊢
              rw [zero_sub] at hS
              exact neg_eq_iff_eq_neg.mp hS
            rw [Function.iterate_succ_apply' upOpF (r' + 1) (downOpF f), hstep, map_neg, map_smul,
              ← Function.iterate_succ_apply' upOpF r' f, hzero, smul_zero, neg_zero]
          have hDf_zero : downOpF f = 0 :=
            iht (r' + 2) (by omega) (downOpF f) (isHomogMlVec_downOpF hf) hU_Df
          have hscalar_ne :
              (((r' + 1 : Nat) : F) * ((n : F) - 2 * ((t' + 1 : Nat) : F) - (r' : F))) ≠ 0 := by
            have h1 : ((r' + 1 : Nat) : F) ≠ 0 := hchar (r' + 1) (by omega) (by omega)
            have hgap_pos : 1 ≤ n - (2 * (t' + 1) + r') := by omega
            have hgap_le : n - (2 * (t' + 1) + r') ≤ n := Nat.sub_le _ _
            have h2_nat : ((n - (2 * (t' + 1) + r') : Nat) : F) ≠ 0 :=
              hchar _ hgap_pos hgap_le
            have h2_eq : ((n - (2 * (t' + 1) + r') : Nat) : F) =
                (n : F) - 2 * ((t' + 1 : Nat) : F) - (r' : F) := by
              rw [Nat.cast_sub (by omega)]
              push_cast
              ring
            rw [← h2_eq]
            exact mul_ne_zero h1 h2_nat
          have hUr'_zero : upOpF^[r'] f = 0 := by
            funext S
            have hS := hcomm S
            rw [hzero, hDf_zero, map_zero, show upOpF^[r' + 1] (0 : MlVec F n) = 0 by
              clear hS hcomm hU_Df hDf_zero hzero hf hr
              induction (r' + 1) with
              | zero => rfl
              | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]] at hS
            simp only [Pi.zero_apply, sub_zero] at hS
            exact (mul_eq_zero.mp hS.symm).resolve_left hscalar_ne
          exact ihr (by omega) f hf hUr'_zero

/-- Injectivity of `upOpF` on homogeneous degree-`s` vectors whenever `2 * s < n`
and `KnapsackCharCondition F n` holds. -/
theorem upOpF_injective_of_two_mul_lt {F : Type} [Field F] {n s : Nat}
    (hchar : KnapsackCharCondition F n) (hs : 2 * s < n)
    {f : MlVec F n} (hf : IsHomogMlVec s f) (hzero : upOpF f = 0) : f = 0 :=
  upOpF_pow_injective hchar s 1 (by omega) f hf (by simpa using hzero)

/-! ## Section 3: IPS Graded Knapsack Ideal Slice & Exact Degree-`d` `R`-Operator -/

/-- Subspace `V_d` of `MlVec F n` consisting of multilinear vectors of degree `≤ d`. -/
def mlDegSpace (F : Type) [CommRing F] (n d : Nat) : Submodule F (MlVec F n) where
  carrier := { f | ∀ S : Finset (Fin n), d < S.card → f S = 0 }
  zero_mem' _ _ := rfl
  add_mem' hf hg S hS := by
    dsimp only [Pi.add_apply]
    rw [hf S hS, hg S hS, add_zero]
  smul_mem' c _ hf S hS := by
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [hf S hS, mul_zero]

/-- Monotonicity of the degree filtration `V_r ≤ V_d` for `r ≤ d`. -/
theorem mlDegSpace_mono (F : Type) [CommRing F] (n : Nat) {r d : Nat} (hrd : r ≤ d) :
    mlDegSpace F n r ≤ mlDegSpace F n d :=
  fun _ hf S hS => hf S (Nat.lt_of_le_of_lt hrd hS)

/-- `mlBasis ∅ ∈ mlDegSpace F n d` for every `d`. -/
theorem mlBasis_empty_mem_mlDegSpace (F : Type) [CommRing F] (n d : Nat) :
    mlBasis (F := F) (∅ : Finset (Fin n)) ∈ mlDegSpace F n d := by
  intro S hS
  have hne : S ≠ ∅ := by
    intro h; subst h; simp at hS
  simp [mlBasis, hne]

/-- Multilinear multiplication by the Knapsack axiom `∑ X i - C k` in `MlVec F n`:
`(mlMulKnapsack F n k f) S = (upOpF f) S + ((S.card : F) - k) * f S`. -/
def mlMulKnapsack (F : Type) [CommRing F] (n : Nat) (k : F) :
    MlVec F n →ₗ[F] MlVec F n where
  toFun f S := upOpF f S + ((S.card : F) - k) * f S
  map_add' f g := by
    funext S
    simp only [map_add, Pi.add_apply]
    ring
  map_smul' c f := by
    funext S
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `mlProj F (p * knapsackLinPoly F n k) = mlMulKnapsack F n k (mlProj F p)`. -/
theorem mlProj_mul_knapsackLinPoly (F : Type) [CommRing F] {n : Nat} (k : F)
    (p : MvPolynomial (Fin n) F) :
    mlProj F (p * knapsackLinPoly F n k) = mlMulKnapsack F n k (mlProj F p) := by
  dsimp only [knapsackLinPoly, knapsackSumPoly]
  rw [mul_sub, Finset.mul_sum, map_sub, map_sum]
  funext S
  have hsum : (∑ i : Fin n, mlProj F (p * MvPolynomial.X i)) S =
      upOpF (mlProj F p) S + (S.card : F) * mlProj F p S := by
    simp only [Finset.sum_apply]
    have hterm : ∀ i : Fin n,
        mlProj F (p * MvPolynomial.X i) S =
          if i ∈ S then mlProj F p S + mlProj F p (S.erase i) else 0 := by
      intro i
      rw [mul_comm, mlProj_mul_X]
      rfl
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [upOpF, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hC : mlProj F (p * MvPolynomial.C k) S = k * mlProj F p S := by
    rw [mul_comm, ← MvPolynomial.smul_eq_C_mul, map_smul]
    rfl
  dsimp only [Pi.sub_apply, mlMulKnapsack, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsum, hC]
  ring

/-- `mlMulKnapsack F n k` commutes with `mlMulVarF i` on `MlVec F n`. -/
theorem mlMulVarF_mlMulKnapsack_comm (F : Type) [CommRing F] {n : Nat} (k : F)
    (i : Fin n) (f : MlVec F n) :
    mlMulVarF i (mlMulKnapsack F n k f) = mlMulKnapsack F n k (mlMulVarF i f) := by
  have h1 : mlMulVarF i (mlMulKnapsack F n k f) =
      mlProj F (MvPolynomial.X i * (mlLift F f * knapsackLinPoly F n k)) := by
    rw [mlProj_mul_X, mlProj_mul_knapsackLinPoly, mlProj_mlLift]
  have h2 : mlMulKnapsack F n k (mlMulVarF i f) =
      mlProj F ((MvPolynomial.X i * mlLift F f) * knapsackLinPoly F n k) := by
    rw [mlProj_mul_knapsackLinPoly, mlProj_mul_X, mlProj_mlLift]
  rw [h1, h2, mul_assoc]

/-- `mlMulKnapsack` increases degree by at most `1`: maps `V_r` into `V_{r + 1}`. -/
theorem mlMulKnapsack_mem_mlDegSpace {F : Type} [CommRing F] {n r : Nat} (k : F)
    {f : MlVec F n} (hf : f ∈ mlDegSpace F n r) :
    mlMulKnapsack F n k f ∈ mlDegSpace F n (r + 1) := by
  intro S hS
  change ∑ i ∈ S, f (S.erase i) + ((S.card : F) - k) * f S = 0
  have hfS : f S = 0 := hf S (by omega)
  have hsum : ∑ i ∈ S, f (S.erase i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply hf
    have hcard := Finset.card_erase_of_mem hi
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hi⟩
    omega
  rw [hsum, hfS, mul_zero, add_zero]

/-- `mlMulVarF i` increases degree by at most `1`: maps `V_r` into `V_{r + 1}`. -/
theorem mlMulVarF_mem_mlDegSpace {F : Type} [CommRing F] {n r : Nat} (i : Fin n)
    {f : MlVec F n} (hf : f ∈ mlDegSpace F n r) :
    mlMulVarF i f ∈ mlDegSpace F n (r + 1) := by
  intro S hS
  dsimp only [mlMulVarF, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hiS
  · have h1 : f S = 0 := hf S (by omega)
    have h2 : f (S.erase i) = 0 := by
      apply hf
      have hc := Finset.card_erase_of_mem hiS
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hiS⟩
      omega
    rw [h1, h2, add_zero]
  · rfl

/-- The degree-`d` Knapsack ideal slice `M_d ≤ V_d`:
`M_0 = ⊥` and `M_{r + 1} = mlMulKnapsack F n k '' V_r`. -/
def ipsIdealSubspace (F : Type) [CommRing F] (n : Nat) (k : F) :
    Nat → Submodule F (MlVec F n)
  | 0 => ⊥
  | r + 1 => (mlDegSpace F n r).map (mlMulKnapsack F n k)

/-- `M_d ≤ V_d` for every `d : Nat`. -/
theorem ipsIdealSubspace_le_mlDegSpace (F : Type) [CommRing F] (n : Nat) (k : F) :
    ∀ d : Nat, ipsIdealSubspace F n k d ≤ mlDegSpace F n d
  | 0 => bot_le
  | r + 1 => by
      rintro _ ⟨f, hf, rfl⟩
      exact mlMulKnapsack_mem_mlDegSpace k hf

/-- Monotonicity `M_r ≤ M_d` for `r ≤ d`. -/
theorem ipsIdealSubspace_mono (F : Type) [CommRing F] (n : Nat) (k : F) {r d : Nat}
    (hrd : r ≤ d) : ipsIdealSubspace F n k r ≤ ipsIdealSubspace F n k d := by
  cases r with
  | zero => exact bot_le
  | succ r' =>
      cases d with
      | zero => omega
      | succ d' =>
          exact Submodule.map_mono (mlDegSpace_mono F n (by omega))

/-- Multiplication by variable `X i` maps `M_r` into `M_{r + 1}`. -/
theorem mlMulVarF_mem_ipsIdealSubspace {F : Type} [CommRing F] {n r : Nat} {k : F}
    (i : Fin n) {g : MlVec F n} (hg : g ∈ ipsIdealSubspace F n k r) :
    mlMulVarF i g ∈ ipsIdealSubspace F n k (r + 1) := by
  cases r with
  | zero =>
      rw [ipsIdealSubspace, Submodule.mem_bot] at hg
      subst hg
      rw [map_zero]
      exact Submodule.zero_mem _
  | succ r' =>
      rcases hg with ⟨f, hf, rfl⟩
      refine ⟨mlMulVarF i f, mlMulVarF_mem_mlDegSpace i hf, ?_⟩
      exact (mlMulVarF_mlMulKnapsack_comm F k i f).symm

/-- **IPS Graded Intersection Theorem (`ipsIdealSubspace_inf_degSpace`):**
Whenever `KnapsackCharCondition F n` holds and `2 * (r + 1) ≤ n + 1` (i.e., `r + 1 ≤ ⌈n / 2⌉`),
`M_{r + 1} ⊓ V_r = M_r`. -/
theorem ipsIdealSubspace_inf_degSpace {F : Type} [Field F] {n r : Nat} (k : F)
    (hchar : KnapsackCharCondition F n) (hr : 2 * (r + 1) ≤ n + 1) :
    ipsIdealSubspace F n k (r + 1) ⊓ mlDegSpace F n r = ipsIdealSubspace F n k r := by
  apply le_antisymm
  · rintro g ⟨⟨h, hh_deg, rfl⟩, hg_deg⟩
    let hTop : MlVec F n := fun S => if S.card = r then h S else 0
    have hTop_hom : IsHomogMlVec r hTop := by
      intro S hS
      simp [hTop, hS]
    have hU_top_zero : upOpF hTop = 0 := by
      funext T
      by_cases hT : T.card = r + 1
      · have hgT : mlMulKnapsack F n k h T = 0 := hg_deg T (by omega)
        have hhT : h T = 0 := hh_deg T (by omega)
        change ∑ i ∈ T, h (T.erase i) + ((T.card : F) - k) * h T = 0 at hgT
        change ∑ i ∈ T, hTop (T.erase i) = 0
        rw [hhT, mul_zero, add_zero] at hgT
        rw [← hgT]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hc : (T.erase i).card = r := by
          rw [Finset.card_erase_of_mem hi]; omega
        simp [hTop, hc]
      · exact isHomogMlVec_upOpF hTop_hom T hT
    have hTop_zero : hTop = 0 :=
      upOpF_injective_of_two_mul_lt hchar (by omega) hTop_hom hU_top_zero
    cases r with
    | zero =>
        have hh0 : h = 0 := by
          funext S
          by_cases hS : S.card = 0
          · have h0 := congrFun hTop_zero S
            simp only [hTop, hS, ↓reduceIte, Pi.zero_apply] at h0
            exact h0
          · exact hh_deg S (by omega)
        rw [hh0, map_zero]
        exact Submodule.zero_mem _
    | succ r' =>
        have hh_lower : h ∈ mlDegSpace F n r' := by
          intro S hS
          by_cases hSc : S.card = r' + 1
          · have h0 := congrFun hTop_zero S
            simp only [hTop, hSc, ↓reduceIte, Pi.zero_apply] at h0
            exact h0
          · exact hh_deg S (by omega)
        exact ⟨h, hh_lower, rfl⟩
  · exact le_inf (ipsIdealSubspace_mono F n k (Nat.le_succ r))
      (ipsIdealSubspace_le_mlDegSpace F n k r)

/-- For every `d` with `2 * d ≤ n + 1` and `KnapsackCharCondition F n`, the constant polynomial
`1` (`mlBasis ∅`) does not lie in `ipsIdealSubspace F n k d`. -/
theorem mlOne_notMem_ipsIdealSubspace {F : Type} [Field F] {n : Nat} (k : F)
    (hchar : KnapsackCharCondition F n) :
    ∀ d : Nat, 2 * d ≤ n + 1 → mlBasis (F := F) (∅ : Finset (Fin n)) ∉ ipsIdealSubspace F n k d
  | 0, _, hmem => by
      rw [ipsIdealSubspace, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem ∅
      simp [mlBasis] at h0
  | r + 1, hd, hmem => by
      have hinf : mlBasis (F := F) (∅ : Finset (Fin n)) ∈
          ipsIdealSubspace F n k (r + 1) ⊓ mlDegSpace F n r :=
        ⟨hmem, mlBasis_empty_mem_mlDegSpace F n r⟩
      rw [ipsIdealSubspace_inf_degSpace k hchar hd] at hinf
      exact mlOne_notMem_ipsIdealSubspace k hchar r (by omega) hinf

/-- Inductive graded complement chain `C_r ≤ V_r` satisfying `C_0 = V_0` (`mlBasis ∅ ∈ C_0`),
`C_r ≤ C_{r + 1}`, and `IsCompl (M_r) (C_r)` inside `V_r` for all `2 * r ≤ n + 1`. -/
noncomputable def ipsComplChain (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) :
    (d : Nat) → 2 * d ≤ n + 1 →
      { C : Submodule F (MlVec F n) //
          C ≤ mlDegSpace F n d ∧
          mlBasis (F := F) (∅ : Finset (Fin n)) ∈ C ∧
          ipsIdealSubspace F n k d ⊓ C = ⊥ ∧
          ipsIdealSubspace F n k d ⊔ C = mlDegSpace F n d }
  | 0, _ =>
      ⟨mlDegSpace F n 0, le_rfl, mlBasis_empty_mem_mlDegSpace F n 0,
        by simp [ipsIdealSubspace], by simp [ipsIdealSubspace]⟩
  | r + 1, hd =>
      let prev := ipsComplChain F n k hchar r (by omega)
      let M : Submodule F (MlVec F n) := ipsIdealSubspace F n k (r + 1)
      let V : Submodule F (MlVec F n) := mlDegSpace F n (r + 1)
      let MC : Submodule F (MlVec F n) := M ⊔ prev.1
      let MC_in_V : Submodule F V := MC.comap V.subtype
      let B_in_V : Submodule F V := Classical.choose (Submodule.exists_isCompl MC_in_V)
      let hB_compl : IsCompl MC_in_V B_in_V :=
        Classical.choose_spec (Submodule.exists_isCompl MC_in_V)
      let B : Submodule F (MlVec F n) := B_in_V.map V.subtype
      let C : Submodule F (MlVec F n) := prev.1 ⊔ B
      have hMC_le_V : MC ≤ V :=
        sup_le (ipsIdealSubspace_le_mlDegSpace F n k (r + 1))
          (le_trans prev.2.1 (mlDegSpace_mono F n (Nat.le_succ r)))
      have hB_le_V : B ≤ V := by
        rintro _ ⟨⟨x, hx⟩, _, rfl⟩
        exact hx
      have hC_le_V : C ≤ V :=
        sup_le (le_trans prev.2.1 (mlDegSpace_mono F n (Nat.le_succ r))) hB_le_V
      have hMC_inf_B : MC ⊓ B = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hxMC, ⟨⟨y, hyV⟩, hyB, rfl⟩⟩
        have hy_mem : (⟨y, hyV⟩ : V) ∈ MC_in_V ⊓ B_in_V := ⟨hxMC, hyB⟩
        rw [hB_compl.inf_eq_bot, Submodule.mem_bot] at hy_mem
        exact congrArg Subtype.val hy_mem
      have hMC_sup_B : MC ⊔ B = V := by
        apply le_antisymm (sup_le hMC_le_V hB_le_V)
        intro x hxV
        have htop : (⟨x, hxV⟩ : V) ∈ MC_in_V ⊔ B_in_V := by
          rw [hB_compl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp htop with ⟨⟨u, huV⟩, huMC, ⟨v, hvV⟩, hvB, huv⟩
        have hx_eq : u + v = x := congrArg Subtype.val huv
        rw [← hx_eq]
        exact Submodule.add_mem_sup huMC ⟨⟨v, hvV⟩, hvB, rfl⟩
      have hM_inf_prev : M ⊓ prev.1 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hxM, hxP⟩
        have hxVr : x ∈ mlDegSpace F n r := prev.2.1 hxP
        have hxMr : x ∈ ipsIdealSubspace F n k r := by
          rw [← ipsIdealSubspace_inf_degSpace k hchar hd]
          exact ⟨hxM, hxVr⟩
        have hxbot : x ∈ ipsIdealSubspace F n k r ⊓ prev.1 := ⟨hxMr, hxP⟩
        rw [prev.2.2.2.1, Submodule.mem_bot] at hxbot
        exact hxbot
      have hM_inf_C : M ⊓ C = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hxM, hxC⟩
        rcases Submodule.mem_sup.mp hxC with ⟨p, hp, b, hb, rfl⟩
        have hb_MC : b ∈ MC := by
          have : p + b - p ∈ MC := Submodule.sub_mem MC
            (Submodule.mem_sup_left hxM) (Submodule.mem_sup_right hp)
          simpa using this
        have hb0 : b = 0 := by
          have hb_bot : b ∈ MC ⊓ B := ⟨hb_MC, hb⟩
          rw [hMC_inf_B, Submodule.mem_bot] at hb_bot
          exact hb_bot
        subst hb0
        rw [add_zero] at hxM ⊢
        have hp_bot : p ∈ M ⊓ prev.1 := ⟨hxM, hp⟩
        rw [hM_inf_prev, Submodule.mem_bot] at hp_bot
        exact hp_bot
      have hM_sup_C : M ⊔ C = V := by
        calc
          M ⊔ C = M ⊔ (prev.1 ⊔ B) := rfl
          _ = (M ⊔ prev.1) ⊔ B := (sup_assoc _ _ _).symm
          _ = MC ⊔ B := rfl
          _ = V := hMC_sup_B
      ⟨C, hC_le_V, Submodule.mem_sup_left prev.2.2.1, hM_inf_C, hM_sup_C⟩

/-- Monotonicity of the graded complement chain: `C_r ≤ C_d` for `r ≤ d` (`2 * d ≤ n + 1`). -/
theorem ipsComplChain_mono (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) :
    ∀ {r d : Nat} (hrd : r ≤ d) (hd : 2 * d ≤ n + 1),
      (ipsComplChain F n k hchar r (by omega)).1 ≤ (ipsComplChain F n k hchar d hd).1 := by
  intro r d hrd hd
  induction d with
  | zero =>
      have hr0 : r = 0 := Nat.le_zero.mp hrd
      subst hr0; exact le_rfl
  | succ d' ih =>
      rcases Nat.eq_or_lt_of_le hrd with rfl | hlt
      · exact le_rfl
      · have hle : r ≤ d' := Nat.lt_succ_iff.mp hlt
        exact le_trans (ih hle (by omega)) le_sup_left

/-- Truncation `MlVec F n →ₗ[F] MlVec F n` zeroing all subsets of cardinality `> d`. -/
def mlTrunc (F : Type) [CommRing F] (n d : Nat) : MlVec F n →ₗ[F] MlVec F n where
  toFun f S := if S.card ≤ d then f S else 0
  map_add' f g := by
    funext S
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext S
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- `mlTrunc F n d f` always lies in `mlDegSpace F n d`. -/
theorem mlTrunc_mem_mlDegSpace (F : Type) [CommRing F] (n d : Nat) (f : MlVec F n) :
    mlTrunc F n d f ∈ mlDegSpace F n d := by
  intro S hS
  have hnot : ¬ S.card ≤ d := by omega
  simp [mlTrunc, hnot]

/-- `mlTrunc F n d` acts as the identity on `mlDegSpace F n d`. -/
theorem mlTrunc_eq_self {F : Type} [CommRing F] {n d : Nat} {f : MlVec F n}
    (hf : f ∈ mlDegSpace F n d) : mlTrunc F n d f = f := by
  funext S
  dsimp only [mlTrunc, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hS
  · rfl
  · exact (hf S (by omega)).symm

private theorem ipsVecProj_exists_decomp (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1)
    (v : mlDegSpace F n d) :
    ∃ c : MlVec F n,
      c ∈ (ipsComplChain F n k hchar d hd).1 ∧ v.1 - c ∈ ipsIdealSubspace F n k d := by
  have hx : v.1 ∈ ipsIdealSubspace F n k d ⊔ (ipsComplChain F n k hchar d hd).1 := by
    rw [(ipsComplChain F n k hchar d hd).2.2.2.2]
    exact v.2
  rcases Submodule.mem_sup.mp hx with ⟨m, hm, c, hc, hmc⟩
  refine ⟨c, hc, ?_⟩
  have hsub : v.1 - c = m := by rw [← hmc]; abel
  rw [hsub]
  exact hm

private theorem ipsVecProj_unique_decomp (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1)
    {x c₁ c₂ : MlVec F n}
    (hc₁ : c₁ ∈ (ipsComplChain F n k hchar d hd).1)
    (hm₁ : x - c₁ ∈ ipsIdealSubspace F n k d)
    (hc₂ : c₂ ∈ (ipsComplChain F n k hchar d hd).1)
    (hm₂ : x - c₂ ∈ ipsIdealSubspace F n k d) : c₁ = c₂ := by
  have hC : c₁ - c₂ ∈ (ipsComplChain F n k hchar d hd).1 := Submodule.sub_mem _ hc₁ hc₂
  have hM : c₁ - c₂ ∈ ipsIdealSubspace F n k d := by
    have heq : c₁ - c₂ = (x - c₂) - (x - c₁) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hm₂ hm₁
  have hbot : c₁ - c₂ ∈ ipsIdealSubspace F n k d ⊓ (ipsComplChain F n k hchar d hd).1 := ⟨hM, hC⟩
  rw [(ipsComplChain F n k hchar d hd).2.2.2.1, Submodule.mem_bot] at hbot
  exact sub_eq_zero.mp hbot

/-- Linear projection `V_d →ₗ[F] MlVec F n` onto the graded complement `C_d` along `M_d`. -/
noncomputable def ipsVecProj (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1) :
    mlDegSpace F n d →ₗ[F] MlVec F n where
  toFun v := Classical.choose (ipsVecProj_exists_decomp F n k hchar d hd v)
  map_add' u v := by
    have hu := Classical.choose_spec (ipsVecProj_exists_decomp F n k hchar d hd u)
    have hv := Classical.choose_spec (ipsVecProj_exists_decomp F n k hchar d hd v)
    have huv := Classical.choose_spec (ipsVecProj_exists_decomp F n k hchar d hd (u + v))
    refine ipsVecProj_unique_decomp F n k hchar d hd huv.1 huv.2
      (Submodule.add_mem _ hu.1 hv.1) ?_
    have heq : (u + v).1 - (Classical.choose (ipsVecProj_exists_decomp F n k hchar d hd u) +
        Classical.choose (ipsVecProj_exists_decomp F n k hchar d hd v)) =
        (u.1 - Classical.choose (ipsVecProj_exists_decomp F n k hchar d hd u)) +
        (v.1 - Classical.choose (ipsVecProj_exists_decomp F n k hchar d hd v)) := by
      change (u.1 + v.1) - _ = _; abel
    rw [heq]
    exact Submodule.add_mem _ hu.2 hv.2
  map_smul' a v := by
    have hv := Classical.choose_spec (ipsVecProj_exists_decomp F n k hchar d hd v)
    have hav := Classical.choose_spec (ipsVecProj_exists_decomp F n k hchar d hd (a • v))
    refine ipsVecProj_unique_decomp F n k hchar d hd hav.1 hav.2
      (Submodule.smul_mem _ a hv.1) ?_
    have heq : (a • v).1 - a • Classical.choose (ipsVecProj_exists_decomp F n k hchar d hd v) =
        a • (v.1 - Classical.choose (ipsVecProj_exists_decomp F n k hchar d hd v)) := by
      change a • v.1 - _ = _; rw [smul_sub]
    simp only [RingHom.id_apply]
    rw [heq]
    exact Submodule.smul_mem _ a hv.2

/-- Characteristic decomposition property of `ipsVecProj`: for every `v ∈ V_d`,
`ipsVecProj v ∈ C_d` and `v - ipsVecProj v ∈ M_d`. -/
theorem ipsVecProj_spec (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1)
    (v : mlDegSpace F n d) :
    ipsVecProj F n k hchar d hd v ∈ (ipsComplChain F n k hchar d hd).1 ∧
    v.1 - ipsVecProj F n k hchar d hd v ∈ ipsIdealSubspace F n k d :=
  Classical.choose_spec (ipsVecProj_exists_decomp F n k hchar d hd v)

/-- Uniqueness of `ipsVecProj`: if `c ∈ C_d` and `v - c ∈ M_d`, then `ipsVecProj v = c`. -/
theorem ipsVecProj_eq_of_decomp (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1)
    (v : mlDegSpace F n d) {c : MlVec F n}
    (hc : c ∈ (ipsComplChain F n k hchar d hd).1)
    (hvm : v.1 - c ∈ ipsIdealSubspace F n k d) :
    ipsVecProj F n k hchar d hd v = c := by
  obtain ⟨hpC, hpM⟩ := ipsVecProj_spec F n k hchar d hd v
  have hdiff_C : ipsVecProj F n k hchar d hd v - c ∈ (ipsComplChain F n k hchar d hd).1 :=
    Submodule.sub_mem _ hpC hc
  have hdiff_M : ipsVecProj F n k hchar d hd v - c ∈ ipsIdealSubspace F n k d := by
    have heq : ipsVecProj F n k hchar d hd v - c =
        (v.1 - c) - (v.1 - ipsVecProj F n k hchar d hd v) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hvm hpM
  have hbot : ipsVecProj F n k hchar d hd v - c ∈
      ipsIdealSubspace F n k d ⊓ (ipsComplChain F n k hchar d hd).1 := ⟨hdiff_M, hdiff_C⟩
  rw [(ipsComplChain F n k hchar d hd).2.2.2.1, Submodule.mem_bot] at hbot
  exact sub_eq_zero.mp hbot

/-- Graded-degree preservation of `ipsVecProj`: for every `r ≤ d` and `v ∈ V_r`,
`ipsVecProj v ∈ C_r ≤ V_r`. -/
theorem ipsVecProj_mem_lower_compl (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) {r d : Nat} (hrd : r ≤ d) (hd : 2 * d ≤ n + 1)
    (v : mlDegSpace F n d) (hvr : v.1 ∈ mlDegSpace F n r) :
    ipsVecProj F n k hchar d hd v ∈ (ipsComplChain F n k hchar r (by omega)).1 := by
  have hsup : v.1 ∈ ipsIdealSubspace F n k r ⊔ (ipsComplChain F n k hchar r (by omega)).1 := by
    rw [(ipsComplChain F n k hchar r (by omega)).2.2.2.2]; exact hvr
  rcases Submodule.mem_sup.mp hsup with ⟨m, hm, c, hc, hmc⟩
  have hproj_eq : ipsVecProj F n k hchar d hd v = c := by
    refine ipsVecProj_eq_of_decomp F n k hchar d hd v
      (ipsComplChain_mono F n k hchar hrd hd hc) ?_
    have hsub : v.1 - c = m := by rw [← hmc]; abel
    rw [hsub]
    exact ipsIdealSubspace_mono F n k hrd hm
  rw [hproj_eq]
  exact hc

/-- **Exact IPS Degree-`d` `R`-Operator (`ipsSymReduce F n k d`):**
the `F`-linear normal-form operator `MvPolynomial (Fin n) F →ₗ[F] MvPolynomial (Fin n) F`
mapping any polynomial `p` by clamping to `MlVec F n`, truncating to degree `≤ d`, projecting
onto the graded complement `C_d` along `M_d`, and lifting back to a multilinear polynomial. -/
noncomputable def ipsSymReduce (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1) :
    MvPolynomial (Fin n) F →ₗ[F] MvPolynomial (Fin n) F :=
  let toVd : MlVec F n →ₗ[F] mlDegSpace F n d :=
    { toFun := fun f => ⟨mlTrunc F n d f, mlTrunc_mem_mlDegSpace F n d f⟩
      map_add' := fun f g => Subtype.ext (map_add (mlTrunc F n d) f g)
      map_smul' := fun c f => Subtype.ext (map_smul (mlTrunc F n d) c f) }
  (mlLift F).comp ((ipsVecProj F n k hchar d hd).comp (toVd.comp (mlProj F)))

/-- `ipsSymReduce F n k d` fixes `1`. -/
theorem ipsSymReduce_one (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1) :
    ipsSymReduce F n k hchar d hd 1 = 1 := by
  dsimp only [ipsSymReduce, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mlProj_one]
  have htr : mlTrunc F n d (mlBasis (F := F) (∅ : Finset (Fin n))) = mlBasis ∅ :=
    mlTrunc_eq_self (mlBasis_empty_mem_mlDegSpace F n d)
  have hproj : ipsVecProj F n k hchar d hd
      ⟨mlTrunc F n d (mlBasis ∅), mlTrunc_mem_mlDegSpace F n d _⟩ = mlBasis ∅ := by
    refine ipsVecProj_eq_of_decomp F n k hchar d hd _
      (ipsComplChain F n k hchar d hd).2.2.1 ?_
    change mlTrunc F n d (mlBasis (F := F) ∅) - mlBasis ∅ ∈ ipsIdealSubspace F n k d
    rw [htr, sub_self]
    exact Submodule.zero_mem _
  rw [hproj, mlLift_mlBasis_empty]

/-- `ipsSymReduce F n k d` annihilates every Boolean axiom `X i ^ 2 - X i`. -/
theorem ipsSymReduce_boolAx (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1) (i : Fin n) :
    ipsSymReduce F n k hchar d hd (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0 := by
  dsimp only [ipsSymReduce, LinearMap.comp_apply]
  rw [mlProj_boolAx, map_zero, map_zero, map_zero]

/-- `ipsSymReduce F n k d` annihilates every polynomial `p` of degree `≤ d` iff
`mlProj F p ∈ ipsIdealSubspace F n k d`. -/
theorem ipsSymReduce_eq_zero_iff (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1)
    {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ d) :
    ipsSymReduce F n k hchar d hd p = 0 ↔ mlProj F p ∈ ipsIdealSubspace F n k d := by
  have hpV : mlProj F p ∈ mlDegSpace F n d := fun S hS => mlProj_eq_zero_of_totalDegree_lt hp hS
  have htr : mlTrunc F n d (mlProj F p) = mlProj F p := mlTrunc_eq_self hpV
  let v : mlDegSpace F n d := ⟨mlTrunc F n d (mlProj F p), mlTrunc_mem_mlDegSpace F n d _⟩
  constructor
  · intro hzero
    have hproj0 : ipsVecProj F n k hchar d hd v = 0 := by
      have := congrArg (mlProj F) hzero
      simpa [ipsSymReduce, v] using this
    obtain ⟨_, hdiff⟩ := ipsVecProj_spec F n k hchar d hd v
    rw [hproj0, sub_zero] at hdiff
    simpa [v, htr] using hdiff
  · intro hmem
    have hproj0 : ipsVecProj F n k hchar d hd v = 0 := by
      refine ipsVecProj_eq_of_decomp F n k hchar d hd v (Submodule.zero_mem _) ?_
      simpa [v, htr] using hmem
    change mlLift F (ipsVecProj F n k hchar d hd v) = 0
    rw [hproj0, map_zero]

/-- `ipsSymReduce F n k d` annihilates the Knapsack axiom `knapsackLinPoly F n k` for `1 ≤ d`. -/
theorem ipsSymReduce_knapsackLinPoly (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) {d : Nat} (hd1 : 1 ≤ d) (hd : 2 * d ≤ n + 1) :
    ipsSymReduce F n k hchar d hd (knapsackLinPoly F n k) = 0 := by
  rw [ipsSymReduce_eq_zero_iff F n k hchar d hd
    (le_trans (polyDeg_knapsackLinPoly_le F n k) hd1)]
  have hmem1 : mlProj F (knapsackLinPoly F n k) ∈ ipsIdealSubspace F n k 1 := by
    refine ⟨mlBasis ∅, mlBasis_empty_mem_mlDegSpace F n 0, ?_⟩
    have := mlProj_mul_knapsackLinPoly F k (1 : MvPolynomial (Fin n) F)
    simpa [one_mul, mlProj_one] using this.symm
  exact ipsIdealSubspace_mono F n k hd1 hmem1

/-- Degree preservation: if `p.totalDegree ≤ r` with `r ≤ d`, then
`(ipsSymReduce F n k d p).totalDegree ≤ r`. -/
theorem ipsSymReduce_deg_le (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) {r d : Nat} (hrd : r ≤ d) (hd : 2 * d ≤ n + 1)
    {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ r) :
    (ipsSymReduce F n k hchar d hd p).totalDegree ≤ r := by
  have hpVr : mlProj F p ∈ mlDegSpace F n r := fun S hS => mlProj_eq_zero_of_totalDegree_lt hp hS
  have hpVd : mlProj F p ∈ mlDegSpace F n d := mlDegSpace_mono F n hrd hpVr
  have htr : mlTrunc F n d (mlProj F p) = mlProj F p := mlTrunc_eq_self hpVd
  let v : mlDegSpace F n d := ⟨mlTrunc F n d (mlProj F p), mlTrunc_mem_mlDegSpace F n d _⟩
  have hmemC : ipsVecProj F n k hchar d hd v ∈ (ipsComplChain F n k hchar r (by omega)).1 :=
    ipsVecProj_mem_lower_compl F n k hchar hrd hd v (by simpa [v, htr] using hpVr)
  have hmemVr : ipsVecProj F n k hchar d hd v ∈ mlDegSpace F n r :=
    (ipsComplChain F n k hchar r (by omega)).2.1 hmemC
  exact totalDegree_mlLift_le hmemVr

/-- Idempotence: `ipsSymReduce F n k d (ipsSymReduce F n k d p) = ipsSymReduce F n k d p`. -/
theorem ipsSymReduce_idemp (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1)
    (p : MvPolynomial (Fin n) F) :
    ipsSymReduce F n k hchar d hd (ipsSymReduce F n k hchar d hd p) =
      ipsSymReduce F n k hchar d hd p := by
  let v : mlDegSpace F n d := ⟨mlTrunc F n d (mlProj F p), mlTrunc_mem_mlDegSpace F n d _⟩
  let q := ipsVecProj F n k hchar d hd v
  obtain ⟨hqC, _⟩ := ipsVecProj_spec F n k hchar d hd v
  have hqV : q ∈ mlDegSpace F n d := (ipsComplChain F n k hchar d hd).2.1 hqC
  have hproj_q : ipsVecProj F n k hchar d hd ⟨mlTrunc F n d q, mlTrunc_mem_mlDegSpace F n d q⟩ =
      q := by
    refine ipsVecProj_eq_of_decomp F n k hchar d hd _ hqC ?_
    change mlTrunc F n d q - q ∈ ipsIdealSubspace F n k d
    rw [mlTrunc_eq_self hqV, sub_self]
    exact Submodule.zero_mem _
  have harg : (⟨mlTrunc F n d (mlProj F (mlLift F q)),
      mlTrunc_mem_mlDegSpace F n d _⟩ : mlDegSpace F n d) =
      ⟨mlTrunc F n d q, mlTrunc_mem_mlDegSpace F n d q⟩ := by
    apply Subtype.ext
    rw [mlProj_mlLift]
  change mlLift F (ipsVecProj F n k hchar d hd
    ⟨mlTrunc F n d (mlProj F (mlLift F q)), mlTrunc_mem_mlDegSpace F n d _⟩) = mlLift F q
  rw [harg, hproj_q]

/-- **IPS (1999) Theorem 2.1 Core Linear-Closure Invariant (`ips_linear_closure_invariant`):**
for any polynomial `p` of degree strictly less than `d` (`2 * d ≤ n + 1`) and any variable
`X i`, reducing `X i * p` equals reducing `X i * ipsSymReduce F n k d p`. -/
theorem ips_linear_closure_invariant (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1)
    (i : Fin n) {p : MvPolynomial (Fin n) F} (hp : p.totalDegree < d) :
    ipsSymReduce F n k hchar d hd (MvPolynomial.X i * p) =
      ipsSymReduce F n k hchar d hd (MvPolynomial.X i * ipsSymReduce F n k hchar d hd p) := by
  cases d with
  | zero => exact absurd hp (Nat.not_lt_zero _)
  | succ r =>
      have hp_le_r : p.totalDegree ≤ r := Nat.lt_succ_iff.mp hp
      have hRp_le_r : (ipsSymReduce F n k hchar (r + 1) hd p).totalDegree ≤ r :=
        ipsSymReduce_deg_le F n k hchar (Nat.le_succ r) hd hp_le_r
      have hsub_deg : (MvPolynomial.X i * (p - ipsSymReduce F n k hchar (r + 1) hd p)).totalDegree ≤
          r + 1 := by
        have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X i)
          (p - ipsSymReduce F n k hchar (r + 1) hd p)
        have hx := polyDeg_X_le (R := F) i
        dsimp only [polyDeg] at hx
        have hsd : (p - ipsSymReduce F n k hchar (r + 1) hd p).totalDegree ≤ r := by
          rw [sub_eq_add_neg]
          have ha := MvPolynomial.totalDegree_add p (-ipsSymReduce F n k hchar (r + 1) hd p)
          rw [totalDegree_neg_eq] at ha
          omega
        omega
      rw [← sub_eq_zero, ← map_sub, ← mul_sub,
        ipsSymReduce_eq_zero_iff F n k hchar (r + 1) hd hsub_deg, mlProj_mul_X]
      apply mlMulVarF_mem_ipsIdealSubspace i
      rw [← ipsIdealSubspace_inf_degSpace k hchar hd]
      have hdiff_deg : p - ipsSymReduce F n k hchar (r + 1) hd p ∈
          { q : MvPolynomial (Fin n) F | q.totalDegree ≤ r } := by
        change (p - ipsSymReduce F n k hchar (r + 1) hd p).totalDegree ≤ r
        rw [sub_eq_add_neg]
        have ha := MvPolynomial.totalDegree_add p (-ipsSymReduce F n k hchar (r + 1) hd p)
        rw [totalDegree_neg_eq] at ha
        omega
      refine ⟨?_, fun S hS => mlProj_eq_zero_of_totalDegree_lt hdiff_deg hS⟩
      change mlProj F (p - ipsSymReduce F n k hchar (r + 1) hd p) ∈ ipsIdealSubspace F n k (r + 1)
      rw [← ipsSymReduce_eq_zero_iff F n k hchar (r + 1) hd (Nat.le_trans hdiff_deg (Nat.le_succ r)),
        map_sub, ipsSymReduce_idemp, sub_self]

/-- Corollary of `ips_linear_closure_invariant`: if `p.totalDegree < d` and `ipsSymReduce p = 0`,
then `ipsSymReduce (X i * p) = 0`. -/
theorem ipsSymReduce_mul_X_eq_zero (F : Type) [Field F] (n : Nat) (k : F)
    (hchar : KnapsackCharCondition F n) (d : Nat) (hd : 2 * d ≤ n + 1)
    (i : Fin n) {p : MvPolynomial (Fin n) F} (hp : p.totalDegree < d)
    (h0 : ipsSymReduce F n k hchar d hd p = 0) :
    ipsSymReduce F n k hchar d hd (MvPolynomial.X i * p) = 0 := by
  rw [ips_linear_closure_invariant F n k hchar d hd i hp, h0, mul_zero, map_zero]

/-! ## Section 4: Symmetric Falling-Factorial Linear Functional `ipsSymEval` -/

/-- Falling factorial `∏_{j = 0}^{s - 1} (x - j)` in any commutative ring `F`. -/
def fallingFactF (F : Type) [CommRing F] (x : F) : Nat → F
  | 0 => 1
  | s + 1 => fallingFactF F x s * (x - (s : F))

/-- `fallingFactF F x 0 = 1`. -/
@[simp] theorem fallingFactF_zero (F : Type) [CommRing F] (x : F) :
    fallingFactF F x 0 = 1 := rfl

/-- `fallingFactF F (n : F) s ≠ 0` for all `s ≤ n` under `KnapsackCharCondition F n`. -/
theorem fallingFactF_nat_ne_zero {F : Type} [Field F] {n : Nat}
    (hchar : KnapsackCharCondition F n) :
    ∀ s : Nat, s ≤ n → fallingFactF F (n : F) s ≠ 0
  | 0, _ => one_ne_zero
  | s + 1, hs => by
      dsimp only [fallingFactF]
      refine mul_ne_zero (fallingFactF_nat_ne_zero hchar s (by omega)) ?_
      have hne : ((n - s : Nat) : F) ≠ 0 := hchar (n - s) (by omega) (Nat.sub_le _ _)
      rwa [Nat.cast_sub (by omega)] at hne

/-- Symmetric linear functional on `MlVec F n` sending `mlBasis S` (`|S| = s`) to
`fallingFactF F k s * (fallingFactF F (n : F) s)⁻¹`. -/
noncomputable def ipsSymVecEval (F : Type) [Field F] (n : Nat) (k : F) :
    MlVec F n →ₗ[F] F where
  toFun f := ∑ S : Finset (Fin n),
    f S * (fallingFactF F k S.card * (fallingFactF F (n : F) S.card)⁻¹)
  map_add' f g := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Exact IPS / Grigoriev symmetric linear functional `MvPolynomial (Fin n) F →ₗ[F] F`. -/
noncomputable def ipsSymEval (F : Type) [Field F] (n : Nat) (k : F) :
    MvPolynomial (Fin n) F →ₗ[F] F :=
  (ipsSymVecEval F n k).comp (mlProj F)

/-- `ipsSymEval F n k 1 = 1`. -/
@[simp] theorem ipsSymEval_one (F : Type) [Field F] (n : Nat) (k : F) :
    ipsSymEval F n k 1 = 1 := by
  dsimp only [ipsSymEval, LinearMap.comp_apply, ipsSymVecEval, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mlProj_one]
  have h : (∑ S : Finset (Fin n),
      mlBasis (F := F) ∅ S * (fallingFactF F k S.card * (fallingFactF F (n : F) S.card)⁻¹)) =
      ∑ S : Finset (Fin n), if S = ∅ then (1 : F) else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp [mlBasis]
    · simp [mlBasis, hS]
  rw [h, Finset.sum_ite_eq']
  simp

/-- `ipsSymEval F n k` annihilates every Boolean ideal multiple `q * (X i ^ 2 - X i)`. -/
theorem ipsSymEval_mul_boolAx (F : Type) [Field F] {n : Nat} (k : F)
    (q : MvPolynomial (Fin n) F) (i : Fin n) :
    ipsSymEval F n k (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
  dsimp only [ipsSymEval, LinearMap.comp_apply]
  rw [mlProj_mul_boolAx, map_zero]

/-- `ipsSymVecEval F n k` annihilates `mlMulKnapsack F n k f` for every `f` supported on
subsets of size `< n` whenever `KnapsackCharCondition F n` holds. -/
theorem ipsSymVecEval_mlMulKnapsack {F : Type} [Field F] {n : Nat} (k : F)
    (hchar : KnapsackCharCondition F n) {f : MlVec F n}
    (hf : ∀ S : Finset (Fin n), n ≤ S.card → f S = 0) :
    ipsSymVecEval F n k (mlMulKnapsack F n k f) = 0 := by
  let w : Nat → F := fun s => fallingFactF F k s * (fallingFactF F (n : F) s)⁻¹
  change ∑ T : Finset (Fin n),
      ((∑ i ∈ T, f (T.erase i)) + ((T.card : F) - k) * f T) * w T.card = 0
  have hsplit : (∑ T : Finset (Fin n),
      ((∑ i ∈ T, f (T.erase i)) + ((T.card : F) - k) * f T) * w T.card) =
      (∑ T : Finset (Fin n), (∑ i ∈ T, f (T.erase i)) * w T.card) +
      (∑ T : Finset (Fin n), ((T.card : F) - k) * f T * w T.card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hsplit]
  have hdouble : (∑ T : Finset (Fin n), (∑ i ∈ T, f (T.erase i)) * w T.card) =
      ∑ S : Finset (Fin n), ((n - S.card : Nat) : F) * f S * w (S.card + 1) := by
    have h1 : (∑ T : Finset (Fin n), (∑ i ∈ T, f (T.erase i)) * w T.card) =
        ∑ T : Finset (Fin n), ∑ i : Fin n,
          if i ∈ T then f (T.erase i) * w T.card else 0 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, Finset.sum_comm]
    have h2 : (∑ S : Finset (Fin n), ((n - S.card : Nat) : F) * f S * w (S.card + 1)) =
        ∑ i : Fin n, ∑ S : Finset (Fin n),
          if i ∉ S then f S * w (S.card + 1) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter]
      have hflt : Finset.univ.filter (fun i : Fin n => i ∉ S) = Finset.univ \ S := by
        ext i; simp
      rw [hflt, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
      ring
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlhs : (∑ T : Finset (Fin n), if i ∈ T then f (T.erase i) * w T.card else 0) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T),
          f (T.erase i) * w T.card := by
      rw [← Finset.sum_filter]
    have hrhs : (∑ S : Finset (Fin n), if i ∉ S then f S * w (S.card + 1) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
          f S * w (S.card + 1) := by
      rw [← Finset.sum_filter]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun T _ => T.erase i) ?_ ?_ ?_ ?_
    · intro T _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i T⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hi1 : i ∈ T₁ := (Finset.mem_filter.mp hT₁).2
      have hi2 : i ∈ T₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
    · intro S hS
      have hni : i ∉ S := (Finset.mem_filter.mp hS).2
      exact ⟨insert i S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i S⟩,
        Finset.erase_insert hni⟩
    · intro T hT
      have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
      rw [Finset.card_erase_add_one hiT]
  rw [hdouble, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S _
  by_cases hSn : S.card < n
  · have hns_ne : (n : F) - (S.card : F) ≠ 0 := by
      have h := hchar (n - S.card) (by omega) (Nat.sub_le _ _)
      rwa [Nat.cast_sub (by omega)] at h
    have hff_n_ne : fallingFactF F (n : F) S.card ≠ 0 :=
      fallingFactF_nat_ne_zero hchar S.card (by omega)
    have hw_step : ((n - S.card : Nat) : F) * w (S.card + 1) = (k - (S.card : F)) * w S.card := by
      dsimp only [w, fallingFactF]
      rw [Nat.cast_sub (by omega), mul_inv]
      field_simp [hns_ne, hff_n_ne]
    calc
      ((n - S.card : Nat) : F) * f S * w (S.card + 1) + ((S.card : F) - k) * f S * w S.card
          = f S * (((n - S.card : Nat) : F) * w (S.card + 1)) +
              ((S.card : F) - k) * f S * w S.card := by ring
      _ = f S * ((k - (S.card : F)) * w S.card) + ((S.card : F) - k) * f S * w S.card := by
            rw [hw_step]
      _ = 0 := by ring
  · have hfS : f S = 0 := hf S (by omega)
    rw [hfS]
    ring

/-- `ipsSymEval F n k` annihilates `p * knapsackLinPoly F n k` for every `p` of degree `< n`
whenever `KnapsackCharCondition F n` holds. -/
theorem ipsSymEval_mul_knapsackLinPoly {F : Type} [Field F] {n : Nat} (k : F)
    (hchar : KnapsackCharCondition F n) {p : MvPolynomial (Fin n) F}
    (hp : p.totalDegree < n) :
    ipsSymEval F n k (p * knapsackLinPoly F n k) = 0 := by
  dsimp only [ipsSymEval, LinearMap.comp_apply]
  rw [mlProj_mul_knapsackLinPoly]
  apply ipsSymVecEval_mlMulKnapsack k hchar
  intro S hS
  exact mlProj_eq_zero_of_totalDegree_lt (d := n - 1) (by omega) (by omega)

/-- `ipsSymEval F n k` factors through `ipsSymReduce F n k d` on all polynomials of degree `≤ d`
whenever `2 * d ≤ n + 1` and `d ≤ n` (or `d = 0`). -/
theorem ipsSymEval_ipsSymReduce {F : Type} [Field F] {n : Nat} (k : F)
    (hchar : KnapsackCharCondition F n) {d : Nat} (hd : 2 * d ≤ n + 1)
    {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ d) :
    ipsSymEval F n k (ipsSymReduce F n k hchar d hd p) = ipsSymEval F n k p := by
  have hsub_deg : (p - ipsSymReduce F n k hchar d hd p).totalDegree ≤ d := by
    rw [sub_eq_add_neg]
    have ha := MvPolynomial.totalDegree_add p (-ipsSymReduce F n k hchar d hd p)
    have hr := ipsSymReduce_deg_le F n k hchar le_rfl hd hp
    rw [totalDegree_neg_eq] at ha
    omega
  have hmem : mlProj F (p - ipsSymReduce F n k hchar d hd p) ∈ ipsIdealSubspace F n k d := by
    rw [← ipsSymReduce_eq_zero_iff F n k hchar d hd hsub_deg, map_sub, ipsSymReduce_idemp,
      sub_self]
  have hzero : ipsSymEval F n k (p - ipsSymReduce F n k hchar d hd p) = 0 := by
    dsimp only [ipsSymEval, LinearMap.comp_apply]
    cases d with
    | zero =>
        rw [ipsIdealSubspace, Submodule.mem_bot] at hmem
        rw [hmem, map_zero]
    | succ r =>
        rcases hmem with ⟨f, hf, heq⟩
        rw [← heq]
        apply ipsSymVecEval_mlMulKnapsack k hchar
        intro S hS
        exact hf S (by omega)
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

end PNP.IPSSymmetricPolynomialReductionCore
